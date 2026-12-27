import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s20662 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353654616164) (lf 90117) (lf 90117)) (node (lf 15369347237) (lf 1026937269984690260) (lf 15369347237) (lf 15369347237)) (lf 114362968260804) (lf 2023655)) (node (node (lf 1400971) (lf 7822320292945868685340) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 6493929528659879837704) (lf 7449600047) (lf 7449600047)) (lf 117112082825364) (lf 3490077)) (node (node (lf 10134659219) (lf 1026915281094344748) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 8781442889593360089100) (lf 34638576050203) (lf 34638576050203)) (lf 7181475939) (lf 3277151)) (node (node (lf 18143888236557) (lf 1026940568519524416) (lf 18143888236557) (lf 18143888236557)) (lf 125908377247941) (lf 109412288176133265261412394) (lf 900814492802809900))) (node (node (node (lf 1204359) (lf 94566053412888) (lf 1204359) (lf 1204359)) (node (lf 2617548809) (lf 117655798153302) (lf 2617548809) (lf 2617548809)) (lf 14027448523) (lf 2023647)) (node (node (lf 7527046286980775231620) (lf 981870488190664732) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362477585) (lf 828753600028393480) (lf 4362477585) (lf 4362477585)) (lf 1753300) (lf 3359031)) (node (node (lf 117108525670547) (lf 954863184077553718) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094009373) (lf 7674566193072293806102) (lf 4094009373) (lf 4094009373)) (lf 15369781444) (lf 3162479)) (node (node (lf 2080595991) (lf 7822338331533634011208) (lf 2080595991) (lf 2080595991)) (lf 127008023060679) (lf 7584194605) (lf 900822189384204346))) (node (node (node (lf 9463472261) (lf 125351037239320) (lf 9463472261) (lf 9463472261)) (node (lf 129204361732267) (lf 128650377511008) (lf 129204361732267) (lf 129204361732267)) (lf 101553310987325458780586000) (lf 3383707)) (node (node (lf 1695883) (lf 819749698234925100) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 7674728314962298044424) (lf 12282388627) (lf 12282388627)) (lf 120410617757850) (lf 3522881)) (node (node (lf 118209782145171) (lf 100063612108854) (lf 118209782145171) (lf 118209782145171)) (node (lf 11806208975238779502624) (lf 6494019613846566944800) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 135805189808295) (lf 3473785)) (node (node (lf 1318945) (lf 8634112164368642523208) (lf 1318945) (lf 1318945)) (lf 13490512069) (lf 7584210993) (lf 918844284475113544))) (node (node (node (lf 1237127) (lf 774704905868115996) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 1071944680097038368) (lf 97318390292621) (lf 97318390292621)) (lf 14295916739) (lf 3211543)) (node (node (lf 5436088337) (lf 918828889500385324) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957927) (lf 8191020978444014092300) (lf 101717107957927) (lf 101717107957927)) (lf 52232909938767) (lf 3178833)) (node (node (lf 87421711769747) (lf 1035930176393625658) (lf 87421711769747) (lf 87421711769747)) (node (lf 1613893) (lf 7453340380972290916390) (lf 1613893) (lf 1613893)) (lf 843849) (lf 102263641554968)) (node (node (lf 11208532131) (lf 112157703012428) (lf 11208532131) (lf 11208532131)) (lf 8634004080183119200394) (lf 2023651) (lf 1035947767908483083)))) (node (node (node (node (lf 286731) (lf 126451891093515) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 1026937270790029396) (lf 1368103) (lf 1368103)) (lf 114362968211596) (lf 16577781943)) (node (node (lf 42334217805837) (lf 7822338307344378200092) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468655) (lf 5903651732698609958920) (lf 16040468655) (lf 16040468655)) (lf 14430134471) (lf 3211559)) (node (node (lf 10403111059) (lf 1053936878321745964) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276699) (lf 6272586620770541846548) (lf 105015911276699) (lf 105015911276699)) (lf 15369789635) (lf 3408225)) (node (node (lf 85837127663781805736280076) (lf 128649974775872) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 7822338331541218279556) (lf 131407411765419) (lf 94567060471852))) (node (node (node (lf 1335435) (lf 102262634922008) (lf 1335435) (lf 1335435)) (node (lf 319497) (lf 8486529214475047567450) (lf 319497) (lf 319497)) (lf 13893198023) (lf 1827007)) (node (node (lf 385035) (lf 1053928081825988636) (lf 385035) (lf 385035)) (node (lf 11879694508) (lf 828755799051681800) (lf 11879694508) (lf 11879694508)) (lf 1794139) (lf 3359035)) (node (node (lf 14295474325) (lf 963870383332311094) (lf 14295474325) (lf 14295474325)) (node (lf 35738356244511) (lf 7453367393773962166294) (lf 35738356244511) (lf 35738356244511)) (lf 15369535652) (lf 3342703)) (node (node (lf 6375596055) (lf 918844283200045128) (lf 6375596055) (lf 6375596055)) (lf 8486466157489704943750) (lf 1957999) (lf 102263910498362))) (node (node (node (lf 10000375941) (lf 1053967664244621336) (lf 10000375941) (lf 10000375941)) (node (lf 129205167055019) (lf 1035953266674679908) (lf 129205167055019) (lf 129205167055019)) (lf 114912724066449) (lf 3178765)) (node (node (lf 1433759) (lf 837764096744439852) (lf 1433759) (lf 1433759)) (node (lf 12416606357) (lf 5682263784414951669772) (lf 12416606357) (lf 12416606357)) (lf 6241869901) (lf 3211591)) (node (node (lf 963870386419851398) (lf 900822186498523194) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 5033730115) (lf 891813892027105312) (lf 5033730115) (lf 5033730115)) (lf 1108012517094375590) (lf 3219847)) (node (node (lf 53330676293661) (lf 1053952272021405768) (lf 53330676293661) (lf 53330676293661)) (lf 13490495625) (lf 958563) (lf 109960223457352))) (node (node (node (lf 79791760533807327459983364) (lf 837755296893321244) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95119165653132) (lf 909823889604427824) (lf 95119165653132) (lf 95119165653132)) (lf 14430134419) (lf 3326231)) (node (node (lf 11879456909) (lf 954857687056285740) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669479) (lf 7453160222693544607756) (lf 135802102669479) (lf 135802102669479)) (lf 122610245099727) (lf 3391829)) (node (node (lf 120407060603027) (lf 102262635364410) (lf 120407060603027) (lf 120407060603027)) (node (lf 112713432342723) (lf 7010555475006696325162) (lf 112713432342723) (lf 112713432342723)) (lf 8121000009) (lf 9060483096)) (node (node (lf 11476983971) (lf 1026932872743518284) (lf 11476983971) (lf 11476983971)) (lf 1679437) (lf 1859763) (lf 119855828107354)))) (node (node (node (node (lf 548899) (lf 128652189565034) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 1053958868554301524) (lf 127005875298467) (lf 127005875298467)) (lf 6376005711) (lf 1007707)) (node (node (lf 95118293082253) (lf 918820093944234012) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 6493974564656153624584) (lf 12819226791) (lf 12819226791)) (lf 16577650887) (lf 3195179)) (node (node (lf 14161240211) (lf 100063074844726) (lf 14161240211) (lf 14161240211)) (node (lf 104466155389082) (lf 7305658332095684329492) (lf 104466155389082) (lf 104466155389082)) (lf 15504007331) (lf 3514795)) (node (node (lf 87971467575444) (lf 1053967664244621376) (lf 87971467575444) (lf 87971467575444)) (lf 98530627489893313900199942) (lf 130857655943338) (lf 94567329038380))) (node (node (node (lf 1597603) (lf 8053587992) (lf 1597603) (lf 1597603)) (node (lf 401417) (lf 1035947769116541018) (lf 401417) (lf 401417)) (lf 16040714439) (lf 135255903944894)) (node (node (lf 81605370723245044590002182) (lf 1026906484464451612) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 7010555456314998652936) (lf 1466419) (lf 1466419)) (lf 104576584825608357357895706) (lf 3522875)) (node (node (lf 47830836387863) (lf 100063611977782) (lf 47830836387863) (lf 47830836387863)) (node (lf 11732412989545260630046) (lf 8781587010278994346006) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 6912794663) (lf 3359091)) (node (node (lf 12819112095) (lf 981894677446475848) (lf 12819112095) (lf 12819112095)) (lf 40136939708425) (lf 13503516619794991923246) (lf 9060483136))) (node (node (node (lf 13221666949) (lf 126451891093528) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695816810634) (lf 1053968764158951526) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 114912791167120) (lf 3211535)) (node (node (lf 1187857) (lf 900814489917128748) (lf 1187857) (lf 1187857)) (node (lf 12349489300) (lf 6272559594774731063308) (lf 12349489300) (lf 12349489300)) (lf 6510321693) (lf 3342663)) (node (node (lf 18143619751945) (lf 954865383637680186) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161584323) (lf 7674737335355692335136) (lf 14161584323) (lf 14161584323)) (lf 8121016421) (lf 3441021)) (node (node (lf 88521290514576) (lf 8634031101774372962380) (lf 88521290514576) (lf 88521290514576)) (lf 99739700883462732043010058) (lf 974931) (lf 116557293027412))) (node (node (node (lf 109960827576454) (lf 900805692213428252) (lf 109960827576454) (lf 109960827576454)) (node (lf 3288719399) (lf 6124949611188743929864) (lf 3288719399) (lf 3288719399)) (lf 1744981) (lf 3195163)) (node (node (lf 14026940553) (lf 8634058105779951190060) (lf 14026940553) (lf 14026940553)) (node (lf 135802505322663) (lf 6272613637970259607564) (lf 135802505322663) (lf 135802505322663)) (lf 14967038111) (lf 3359063)) (node (node (lf 120409073868947) (lf 981896874993221696) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907840311491) (lf 7674755358550294872112) (lf 125907840311491) (lf 125907840311491)) (lf 991345) (lf 9060614168)) (node (node (lf 15235113123) (lf 1035940072535146572) (lf 15235113123) (lf 15235113123)) (lf 44535388872717) (lf 958565) (lf 126450683084811)))) (node (node (node (node (lf 1204357) (lf 1035913683047514136) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 8634103164865969160278) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 7449731147) (lf 1007677)) (node (node (lf 112711552966797) (lf 954848890426392604) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477615) (lf 6493992579054663139336) (lf 4362477615) (lf 4362477615)) (lf 122609976533143) (lf 3391789)) (node (node (lf 46731190542357) (lf 900819988549009462) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124077) (lf 7674755343157132083220) (lf 4094124077) (lf 4094124077)) (lf 1876069) (lf 3506533)) (node (node (lf 1302559) (lf 126451891093568) (lf 1302559) (lf 1302559)) (lf 98531217821735768159698950) (lf 7315742797) (lf 981884783385329718))) (node (node (node (lf 2483101701) (lf 116556286296088) (lf 2483101701) (lf 2483101701)) (node (lf 58827831861283) (lf 125351842578528) (lf 58827831861283) (lf 58827831861283)) (lf 53331750395977) (lf 3350935)) (node (node (lf 1433745) (lf 1053928082765594652) (lf 1433745) (lf 1433745)) (node (lf 1466531) (lf 936849886690279432) (lf 1466531) (lf 1466531)) (lf 120410684874907) (lf 3375425)) (node (node (lf 84023517546408279848181766) (lf 1035927977370370102) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 860289795624386718) (lf 8781370839695903424538) (lf 860289795624386718) (lf 860289795624386718)) (lf 127008828350631) (lf 3375481)) (node (node (lf 14966579355) (lf 8486529204579442917448) (lf 14966579355) (lf 14966579355)) (lf 5436416069) (lf 16040911055) (lf 128651921014848))) (node (node (node (lf 188423) (lf 6862963500321660567580) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651620) (lf 720652914045222924) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6107603027) (lf 3326223)) (node (node (lf 2214731785) (lf 7822338316140471222316) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 7231790286609372577804) (lf 34638307581975) (lf 34638307581975)) (lf 1826911) (lf 3440973)) (node (node (lf 50031738724379) (lf 102262635233338) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 6494019617145101828134) (lf 15235342531) (lf 15235342531)) (lf 7584145481) (lf 3383707)) (node (node (lf 10805821584) (lf 981896875395989580) (lf 10805821584) (lf 10805821584)) (lf 129206375243971) (lf 1007667) (lf 116557293224020))) (node (node (node (lf 352267) (lf 1035913683047809052) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 6124985639985762959368) (lf 4228243499) (lf 4228243499)) (lf 14295916741) (lf 3326235)) (node (node (lf 7674638256168252833928) (lf 94566053838892) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076626847213796245654) (lf 6494019602851450667020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1585320401457348640) (lf 3440987)) (node (node (lf 8043618171440365453450) (lf 116555749425216) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 112713432342661) (lf 61030076801099) (lf 1035913683047514123)) (node (node (lf 11611185315) (lf 963886876006727764) (lf 11611185315) (lf 11611185315)) (lf 114912724082885) (lf 8121147479) (lf 1035953265466703883))))) (node (node (node (node (node (lf 155653) (lf 125353654681700) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 1035944469373648980) (lf 125905692565637) (lf 125905692565637)) (lf 936861435992506508) (lf 2023639)) (node (node (lf 1663115) (lf 900805693824106524) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 7010438362724686807048) (lf 11879702699) (lf 11879702699)) (lf 1761367) (lf 3522845)) (node (node (lf 10403094675) (lf 8634112148975479734316) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665770) (lf 7674701295563557027852) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 7181492323) (lf 3318163)) (node (node (lf 15944730714125) (lf 119854284357696) (lf 15944730714125) (lf 15944730714125)) (lf 117111747289221) (lf 109412288167125515646877738) (lf 954857688062918700))) (node (node (node (lf 1335431) (lf 100063074762776) (lf 1335431) (lf 1335431)) (node (lf 319525) (lf 1053962166686449754) (lf 319525) (lf 319525)) (lf 14027448519) (lf 2023615)) (node (node (lf 253969) (lf 981870488727535644) (lf 253969) (lf 253969)) (node (lf 7583834161) (lf 7231871349203642138632) (lf 7583834161) (lf 7583834161)) (lf 14363033800) (lf 3408183)) (node (node (lf 14295408787) (lf 954863184614424630) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 7010510428015306260502) (lf 1564735) (lf 1564735)) (lf 15369781412) (lf 3260783)) (node (node (lf 4228112411) (lf 918844281589432392) (lf 4228112411) (lf 4228112411)) (lf 7896134315035445444742) (lf 7315693645) (lf 1035930175722176523))) (node (node (node (lf 10000343173) (lf 126450683084824) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431523) (lf 128650914381920) (lf 102815948431523) (lf 102815948431523)) (lf 101553901283135817486237712) (lf 3178761)) (node (node (lf 1302663) (lf 837764092986343468) (lf 1302663) (lf 1302663)) (node (lf 12550824099) (lf 7453376393276635529224) (lf 12550824099) (lf 12550824099)) (lf 999919527894007962) (lf 3547567)) (node (node (lf 118209782210711) (lf 900822184887844922) (lf 118209782210711) (lf 118209782210711)) (node (lf 1441187618913386528) (lf 828759099197227040) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 1108016365720846534) (lf 3506553)) (node (node (lf 35736342732825) (lf 1035937872975020104) (lf 35736342732825) (lf 35736342732825)) (lf 14027399367) (lf 62129856716849) (lf 981894679258415176))) (node (node (node (lf 1368199) (lf 7527091322972686172188) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 1071950177655177258) (lf 95119232770189) (lf 95119232770189)) (lf 14295916691) (lf 3227927)) (node (node (lf 5436219409) (lf 918828890037256236) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091751) (lf 8781316788803793485836) (lf 105015777091751) (lf 105015777091751)) (lf 105784551419033653416149022) (lf 3244369)) (node (node (lf 102815008792731) (lf 1035930176930496570) (lf 102815008792731) (lf 102815008792731)) (node (lf 46734412161093) (lf 7305793449980110340134) (lf 46734412161093) (lf 46734412161093)) (lf 8121098341) (lf 112159246352408)) (node (node (lf 11476967587) (lf 112158239883340) (lf 11476967587) (lf 11476967587)) (lf 8634058124478226456714) (lf 2023635) (lf 1035947770391609434)))) (node (node (node (node (lf 548875) (lf 128651921064042) (lf 548875) (lf 548875)) (node (lf 3691307043) (lf 1026937271326900308) (lf 3691307043) (lf 3691307043)) (lf 1695823) (lf 16577650871)) (node (node (lf 80999653353768227677749252) (lf 918820092333621276) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 7010456377123196321800) (lf 11745452199) (lf 11745452199)) (lf 14430134423) (lf 3227943)) (node (node (lf 12013723795) (lf 1053936878858616876) (lf 12013723795) (lf 12013723795)) (node (lf 105015911211163) (lf 6272613642368306118676) (lf 105015911211163) (lf 105015911211163)) (lf 15369789603) (lf 3440993)) (node (node (lf 85837127663781805736230924) (lf 7516979264) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 8412634141899923931268) (lf 129207851638955) (lf 1035922479140667403))) (node (node (node (lf 1597579) (lf 125351036977176) (lf 1597579) (lf 1597579)) (node (lf 3288637449) (lf 8634103167064992415834) (lf 3288637449) (lf 3288637449)) (lf 14966972619) (lf 16577847519)) (node (node (lf 385031) (lf 85769423945756) (lf 385031) (lf 385031)) (node (lf 97318457409680) (lf 7010528434717234380808) (lf 97318457409680) (lf 97318457409680)) (lf 52232909840411) (lf 3391803)) (node (node (lf 14295408773) (lf 8412697182392592056374) (lf 14295408773) (lf 14295408773)) (node (lf 35738356211759) (lf 7674728322658879438870) (lf 35738356211759) (lf 35738356211759)) (lf 1892455) (lf 3408241)) (node (node (lf 6375858207) (lf 954873078608461896) (lf 6375858207) (lf 6375858207)) (lf 1646665) (lf 62129856929895) (lf 116557292929088))) (node (node (node (lf 11074117765) (lf 125351842578456) (lf 11074117765) (lf 11074117765)) (node (lf 129205167022243) (lf 1053967664647323748) (lf 129205167022243) (lf 129205167022243)) (lf 114912791199944) (lf 3195149)) (node (node (lf 1695903) (lf 900814488306450476) (lf 1695903) (lf 1695903)) (node (lf 12013838485) (lf 5903624713299868942348) (lf 12013838485) (lf 12013838485)) (lf 6241869853) (lf 3227975)) (node (node (lf 18143619768341) (lf 900822187572265018) (lf 18143619768341) (lf 18143619768341)) (node (lf 5033746499) (lf 7674701306558673305632) (lf 5033746499) (lf 5033746499)) (lf 1108016365720617126) (lf 3375485)) (node (node (lf 53330676293657) (lf 109959216758856) (lf 53330676293657) (lf 53330676293657)) (lf 14027399305) (lf 958547) (lf 1035940071326973963))) (node (node (node (lf 79174032212100) (lf 7527109337371195686940) (lf 79174032212100) (lf 79174032212100)) (node (lf 96768634421388) (lf 936845487368699952) (lf 96768634421388) (lf 96768634421388)) (lf 14698569923) (lf 3424537)) (node (node (lf 14026940557) (lf 963864885774172204) (lf 14026940557) (lf 14026940557)) (node (lf 135802102669463) (lf 7674521151578461880332) (lf 135802102669463) (lf 135802102669463)) (lf 14967070935) (lf 3424597)) (node (node (lf 120409073885339) (lf 109957605818432) (lf 120409073885339) (lf 120409073885339)) (node (lf 117111478853827) (lf 7305703380186586021930) (lf 117111478853827) (lf 117111478853827)) (lf 991333) (lf 125353386082328)) (node (node (lf 12013854883) (lf 1026932873280389196) (lf 12013854883) (lf 12013854883)) (lf 44535388921925) (lf 1728691) (lf 119856096542810)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060679792) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 1053958869091172436) (lf 127005875364007) (lf 127005875364007)) (lf 7449747535) (lf 1007675)) (node (node (lf 112710479126669) (lf 954848889352650780) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 7305631303900850290696) (lf 16040452263) (lf 16040452263)) (lf 14430036119) (lf 3260715)) (node (node (lf 7748434236364146507923) (lf 100063611715638) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816283967642) (lf 8781442893991406600212) (lf 102816283967642) (lf 102816283967642)) (lf 15772442819) (lf 3375461)) (node (node (lf 87971467575436) (lf 125351842578496) (lf 87971467575436) (lf 87971467575436)) (lf 98531217785703672605851654) (lf 129207784521898) (lf 94567060668460))) (node (node (node (lf 7158066364012550996100) (lf 1053952271081603096) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1053962167089184858) (lf 1400875) (lf 1400875)) (lf 16040845519) (lf 3195139)) (node (node (lf 1187979) (lf 1026906485001322524) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 7305703361494888349704) (lf 3959873587) (lf 3959873587)) (lf 104576584816600607743361050) (lf 3277119)) (node (node (lf 47832447000599) (lf 8634103147273783115830) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325111) (lf 6125039693076896153626) (lf 12819325111) (lf 12819325111)) (lf 61029808136231) (lf 3391859)) (node (node (lf 14966595743) (lf 981894677983346760) (lf 14966595743) (lf 14966595743)) (lf 5436416071) (lf 16040943847) (lf 125353386082368))) (node (node (node (lf 13221798021) (lf 128650377510936) (lf 13221798021) (lf 13221798021)) (node (lf 8633913990596238000266) (lf 1053968764695822438) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 114912656949392) (lf 3244303)) (node (node (lf 1140957193) (lf 8633977040986658373676) (lf 1140957193) (lf 1140957193)) (node (lf 11946721428) (lf 6493920523659648335884) (lf 11946721428) (lf 11946721428)) (lf 6241820749) (lf 3195211)) (node (node (lf 1261025489527685128) (lf 8634058113476532584506) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 15235326147) (lf 8781559994178788212768) (lf 15235326147) (lf 15235326147)) (lf 6913040457) (lf 3473789)) (node (node (lf 88521290514576) (lf 954875278705459276) (lf 88521290514576) (lf 88521290514576)) (lf 99740291233317385855918090) (lf 974899) (lf 1035944471588290644))) (node (node (node (lf 1138699) (lf 918820090991345692) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 6493884492663606050824) (lf 4228259887) (lf 4228259887)) (lf 12544308438262509879364) (lf 3244315)) (node (node (lf 11879587985) (lf 981879284283686956) (lf 11879587985) (lf 11879587985)) (node (lf 135801968320663) (lf 7674566187574735667212) (lf 135801968320663) (lf 135801968320663)) (lf 1004422578034032798) (lf 3424599)) (node (node (lf 6862900449933387776138) (lf 1026932871938015296) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125908377182403) (lf 936857586492899398) (lf 125908377182403) (lf 125908377182403)) (lf 925769) (lf 9060679704)) (node (node (lf 8338730055520019054755) (lf 1053954470507790412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 100344827939109294114947140) (lf 958549) (lf 9060614240)))) (node (node (node (node (lf 1335429) (lf 1053928081825431576) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652230) (lf 1026938370301657174) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 6375989319) (lf 892989)) (node (node (lf 6346382602072256233604) (lf 954848890963263516) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477613) (lf 7305649318299359805448) (lf 4362477613) (lf 4362477613)) (lf 9076798001593970114710) (lf 3457325)) (node (node (lf 10182728842672787832836) (lf 900819989085880374) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4094124061) (lf 7674539171474529533974) (lf 4094124061) (lf 4094124061)) (lf 6778560549) (lf 3359083)) (node (node (lf 2214846491) (lf 128650377510976) (lf 2214846491) (lf 2214846491)) (lf 118210990497987) (lf 7315742765) (lf 1035927976698888203))) (node (node (node (lf 4630585349) (lf 1026940568519524376) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 125352379449440) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 62127843418185) (lf 3482023)) (node (node (lf 1695889) (lf 85769960947740) (lf 1695889) (lf 1695889)) (node (lf 1466515) (lf 7305766411889671651336) (lf 1466515) (lf 1466515)) (lf 122060489244874) (lf 3408193)) (node (node (lf 84023517546408279781031942) (lf 1035927977907241014) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356162593) (lf 7010510430214329516058) (lf 35738356162593) (lf 35738356162593)) (lf 135805726941383) (lf 3408249)) (node (node (lf 12819095703) (lf 8634103157169387765832) (lf 12819095703) (lf 12819095703)) (lf 44535120437257) (lf 16040911023) (lf 9060614208))) (node (node (node (lf 319495) (lf 774704902110019612) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651596) (lf 720652914447876108) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 6107619411) (lf 3195157)) (node (node (lf 3288473609) (lf 8412634126500250615852) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 7305577262904345001996) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 53332690034775) (lf 3457357)) (node (node (lf 85231410240267290920763402) (lf 8486529196882861523002) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 7010528451209908797478) (lf 14161633475) (lf 14161633475)) (lf 925799) (lf 126452897726475)) (node (node (lf 10805805200) (lf 981896876469731404) (lf 10805805200) (lf 10805805200)) (lf 129207314784459) (lf 811091) (lf 1035945568885194763))) (node (node (node (lf 614411) (lf 1053928081825726492) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 6493920521460625080328) (lf 7449468971) (lf 7449468971)) (lf 14295916693) (lf 3375389)) (node (node (lf 1204243) (lf 8486529189186280128556) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 7453250294686092181516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1585320401457250336) (lf 3473755)) (node (node (lf 8043618172539877081226) (lf 116556286296128) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 125908377215173) (lf 61030076604459) (lf 85771236016156)) (node (node (lf 125905692565667) (lf 981901273442500692) (lf 125905692565667) (lf 125905692565667)) (lf 114912724082829) (lf 8121147447) (lf 125351842578439))))) (node (node (node (node (node (lf 548869) (lf 1053968763756265483) (lf 548869) (lf 548869)) (node (lf 15369281669) (lf 116555749523540) (lf 15369281669) (lf 15369281669)) (lf 114362968260748) (lf 2023607)) (node (node (lf 1155085) (lf 900805694897848348) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 7305586267904576503816) (lf 11879702695) (lf 11879702695)) (lf 52232641372183) (lf 3178785)) (node (node (lf 12013707411) (lf 1035922479812231212) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 8781587004781436207116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15504023779) (lf 3342687)) (node (node (lf 18143888187405) (lf 119854821228608) (lf 18143888187405) (lf 18143888187405)) (lf 125907840311429) (lf 131407411962059) (lf 963864887317676076))) (node (node (node (lf 1597575) (lf 100063611633688) (lf 1597575) (lf 1597575)) (node (lf 3288653833) (lf 119854284406874) (lf 3288653833) (lf 3288653833)) (lf 14966989007) (lf 1958111)) (node (node (lf 385041) (lf 1026906483659112476) (lf 385041) (lf 385041)) (node (lf 91882494649641645491191824) (lf 7305658325498614562824) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1753288) (lf 3424567)) (node (node (lf 10537312389) (lf 8412679167994082541622) (lf 10537312389) (lf 10537312389)) (node (lf 35738356244535) (lf 7674638250666331865110) (lf 35738356244535) (lf 35738356244535)) (lf 125909249589412) (lf 3285391)) (node (node (lf 6375596059) (lf 8412634141893413404744) (lf 6375596059) (lf 6375596059)) (lf 8486430125394151096454) (lf 7315693613) (lf 1053944576715079738))) (node (node (node (lf 11074084997) (lf 128649974775832) (lf 11074084997) (lf 11074084997)) (node (lf 129204227498147) (lf 8053981280) (lf 129204227498147) (lf 129204227498147)) (lf 101553901350691461298454544) (lf 3227913)) (node (node (lf 1433735) (lf 7379535393577343860780) (lf 1433735) (lf 1433735)) (node (lf 12550824083) (lf 7674737322161552801800) (lf 12550824083) (lf 12550824083)) (lf 6510321755) (lf 3195205)) (node (node (lf 819742003734659206) (lf 102262098100282) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1597507) (lf 7674638256163890004000) (lf 1597507) (lf 1597507)) (lf 1108016365720846502) (lf 3539321)) (node (node (lf 53328528777241) (lf 1035937873511891016) (lf 53328528777241) (lf 53328528777241)) (lf 13490512009) (lf 7583965233) (lf 1035937872303685643))) (node (node (node (lf 1630343) (lf 819740901605031964) (lf 1630343) (lf 1630343)) (node (lf 96768634470564) (lf 101166881873968) (lf 96768634470564) (lf 96768634470564)) (lf 14698602707) (lf 3277079)) (node (node (lf 9731940489) (lf 8634031084182186917932) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091735) (lf 5903633720499123699724) (lf 105015777091735) (lf 105015777091735)) (lf 12913153249393756454942) (lf 3342673)) (node (node (lf 120407194837147) (lf 1053944574903140410) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042086981) (lf 7674737338654227218470) (lf 55531042086981) (lf 55531042086981)) (lf 7584129097) (lf 117656804573208)) (node (node (lf 12013838499) (lf 8486529206778466173004) (lf 12013838499) (lf 12013838499)) (lf 8634058123378647646346) (lf 2023603) (lf 1053962168632688730)))) (node (node (node (node (lf 286739) (lf 128652189499498) (lf 286739) (lf 286739)) (node (lf 6912663591) (lf 1035944470044786772) (lf 6912663591) (lf 6912663591)) (lf 5436465227) (lf 206716307161204)) (node (node (lf 81000833945388945089052676) (lf 8412634117704157593628) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 7305604282303086018568) (lf 12819226795) (lf 12819226795)) (lf 14967038151) (lf 3260711)) (node (node (lf 14161207443) (lf 94566053969964) (lf 14161207443) (lf 14161207443)) (node (lf 104466155454634) (lf 6493974571253223391252) (lf 104466155454634) (lf 104466155454634)) (lf 15772475619) (lf 3473761)) (node (node (lf 88521223397517) (lf 8053850176) (lf 88521223397517) (lf 88521223397517)) (lf 8412670170696942895236) (lf 130857656139978) (lf 1053936879865249836))) (node (node (node (lf 1335443) (lf 128649974513688) (lf 1335443) (lf 1335443)) (node (lf 401445) (lf 1026940569324912730) (lf 401445) (lf 401445)) (lf 16040714443) (lf 16577847487)) (node (node (lf 385055) (lf 85769960816668) (lf 385055) (lf 385055)) (node (lf 11879694480) (lf 7305676339897124077576) (lf 11879694480) (lf 11879694480)) (lf 104576584825608357357961290) (lf 3473723)) (node (node (lf 954848892909928580) (lf 981884782378696758) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356211743) (lf 7674737329858134196246) (lf 35738356211743) (lf 35738356211743)) (lf 7449927751) (lf 3457393)) (node (node (lf 10805829787) (lf 954873079682203720) (lf 10805829787) (lf 10805829787)) (lf 44535120453701) (lf 110620845065368920025317422) (lf 117656804573248))) (node (node (node (lf 13221601413) (lf 125352379449368) (lf 13221601413) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 1053967665184194660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 941365585509941392) (lf 3244301)) (node (node (lf 1695919) (lf 94565516705836) (lf 1695919) (lf 1695919)) (node (lf 12416491669) (lf 6051198665889813790732) (lf 12416491669) (lf 12416491669)) (lf 6510321749) (lf 3260743)) (node (node (lf 13745439023113) (lf 900822188109135930) (lf 13745439023113) (lf 13745439023113)) (node (lf 13356277955) (lf 7674728328156437577760) (lf 13356277955) (lf 13356277955)) (lf 9076870067985174806694) (lf 3391869)) (node (node (lf 87045020344130017658339344) (lf 8043735291414593568844) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 936859236700815496) (lf 1007735) (lf 112159515082828))) (node (node (node (lf 900799099506311300) (lf 837755300114546716) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 5460866824533992112136) (lf 1433647) (lf 1433647)) (lf 14698569875) (lf 3490073)) (node (node (lf 10805715081) (lf 963864886311043116) (lf 10805715081) (lf 10805715081)) (node (lf 100617327796375) (lf 6272586616372495335436) (lf 100617327796375) (lf 100617327796375)) (lf 122610245099679) (lf 3473749)) (node (node (lf 102815008776339) (lf 109958679560256) (lf 102815008776339) (lf 102815008776339)) (node (lf 125907571876035) (lf 7453277332776530870314) (lf 125907571876035) (lf 125907571876035)) (lf 827465) (lf 126452897726488)) (node (node (lf 15235080355) (lf 8634112166567665778764) (lf 15235080355) (lf 15235080355)) (lf 44535388921869) (lf 135255098540210) (lf 125353386082400)))) (node (node (node (node (lf 1106053) (lf 9329115248) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 116556286525524) (lf 819750800901554310) (lf 819750800901554310)) (lf 5302214727) (lf 1007725)) (node (node (lf 112710479093893) (lf 8412670146501176623132) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040583343) (lf 7674566185375712411656) (lf 16040583343) (lf 16040583343)) (lf 122609976631495) (lf 3309867)) (node (node (lf 1220629) (lf 900819987475267638) (lf 1220629) (lf 1220629)) (node (lf 855786745484361882) (lf 7674728321559367811092) (lf 855786745484361882) (lf 855786745484361882)) (lf 15772442787) (lf 3424613)) (node (node (lf 86321998758028) (lf 125352379449408) (lf 86321998758028) (lf 86321998758028)) (lf 98531217821732469624815622) (lf 7584194667) (lf 94567329103916))) (node (node (node (lf 1089541) (lf 1026932871938015256) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 1053962167626055770) (lf 58827831877675) (lf 58827831877675)) (lf 1712209) (lf 3227907)) (node (node (lf 1187975) (lf 1035913684256079900) (lf 1187975) (lf 1187975)) (node (lf 1499315) (lf 882806691161735176) (lf 1499315) (lf 1499315)) (lf 122610245066907) (lf 3309887)) (node (node (lf 84022336846697872777953286) (lf 1026920778115612726) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819325087) (lf 6272613645666841002010) (lf 12819325087) (lf 12819325087)) (lf 131407143526599) (lf 3506547)) (node (node (lf 10671579287) (lf 109958679756872) (lf 10671579287) (lf 10671579287)) (lf 44535120453641) (lf 16040943823) (lf 126452897726528))) (node (node (node (lf 1105927) (lf 128650914381848) (lf 1105927) (lf 1105927)) (node (lf 8633913991695749628042) (lf 126451891175526) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1728595) (lf 3260687)) (node (node (lf 2214731789) (lf 900814490990870572) (lf 2214731789) (lf 2214731789)) (node (lf 12349374612) (lf 828743704692031500) (lf 12349374612) (lf 12349374612)) (lf 6241820701) (lf 3260747)) (node (node (lf 1261025489527668744) (lf 981886981401952314) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 13624729795) (lf 8781587015776552484896) (lf 13624729795) (lf 13624729795)) (lf 843877) (lf 3506557)) (node (node (lf 10805821596) (lf 954875279242330188) (lf 10805821596) (lf 10805821596)) (lf 99740291233317385788735498) (lf 1007715) (lf 1035944469373550603))) (node (node (node (lf 106507) (lf 981870486714056732) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 7010393326728413020168) (lf 7449485359) (lf 7449485359)) (lf 12544308438262509879316) (lf 3277083)) (node (node (lf 14027071633) (lf 981879284820557868) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651925158) (lf 6494001588452941152268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53332689952801) (lf 3359067)) (node (node (lf 8043492070650799079562) (lf 112157702848576) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111747322053) (lf 7674737355146901635140) (lf 117111747322053) (lf 117111747322053)) (lf 991305) (lf 9329115160)) (node (node (lf 1351717) (lf 1053954471044661324) (lf 1351717) (lf 1351717)) (lf 100344827939109294114947084) (lf 2023543) (lf 9060679776)))) (node (node (node (node (lf 1597573) (lf 85769960259608) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 1026938370838528086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7449731143) (lf 761917)) (node (node (lf 7526974222789667537028) (lf 963856090218020892) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583703085) (lf 7674584199774221926408) (lf 7583703085) (lf 7583703085)) (lf 14430150857) (lf 3522861)) (node (node (lf 10182981046450943836164) (lf 918834387058524214) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362575917) (lf 6493974572352735019030) (lf 4362575917) (lf 4362575917)) (lf 107598678076771388835266596) (lf 3391851)) (node (node (lf 2214846487) (lf 128650914381888) (lf 2214846487) (lf 2214846487)) (lf 127007083520195) (lf 7584194661) (lf 1053942377423388726))) (node (node (node (lf 1409392645) (lf 119854284357656) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 126451354222688) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 62128917192781) (lf 3514795)) (node (node (lf 1302667) (lf 7379517379178834346028) (lf 1302667) (lf 1302667)) (node (lf 12550856883) (lf 7453340364479616499720) (lf 12550856883) (lf 12550856883)) (lf 122060489244826) (lf 3440961)) (node (node (lf 100615985488019) (lf 1053942375879884854) (lf 100615985488019) (lf 100615985488019)) (node (lf 1441187619047702576) (lf 6494019610548032061466) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 135805726941351) (lf 3424633)) (node (node (lf 14966579351) (lf 1026930673720262728) (lf 14966579351) (lf 14966579351)) (lf 4899512329) (lf 1076488969238724782) (lf 9060679744))) (node (node (node (lf 581639) (lf 7379472334386467536924) (lf 581639) (lf 581639)) (node (lf 90673421238059478307602444) (lf 909811795379175450) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14430150867) (lf 3227925)) (node (node (lf 5435957257) (lf 8486421102795223040044) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 7453151215494289850380) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 53332690001999) (lf 3490125)) (node (node (lf 85232590831888008332066826) (lf 1026922977138868282) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 828759099599880230) (lf 15235375299) (lf 15235375299)) (lf 8121016393) (lf 9329115143)) (node (node (lf 2617548835) (lf 981896877006602316) (lf 2617548835) (lf 2617548835)) (lf 129207314768067) (lf 679987) (lf 117656804786262))) (node (node (node (lf 1155211) (lf 85769423683612) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 7305577260705321746440) (lf 4228243495) (lf 4228243495)) (lf 117112149942421) (lf 3391773)) (node (node (lf 1543675923) (lf 8634103141776224976940) (lf 1543675923) (lf 1543675923)) (node (lf 1515702) (lf 828759097855049740) (lf 1515702) (lf 1515702)) (lf 1585320401323032608) (lf 3490139)) (node (node (lf 1286173) (lf 117655261069376) (lf 1286173) (lf 1286173)) (lf 117111478853765) (lf 109412288176133265261609034) (lf 85771236081692)) (node (node (lf 15369281699) (lf 8634058127770183745620) (lf 15369281699) (lf 15369281699)) (lf 112713566560397) (lf 7986798647) (lf 125353386180708))))) (node (node (node (node (node (lf 155659) (lf 126451354222603) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 116556286394452) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 112713499443340) (lf 16577781975)) (node (node (lf 42333143932933) (lf 900805695434719260) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819243183) (lf 7674521149379438624776) (lf 12819243183) (lf 12819243183)) (lf 12618104422856248672278) (lf 3244321)) (node (node (lf 14161191059) (lf 1035922480349102124) (lf 14161191059) (lf 14161191059)) (node (lf 94905178115550791936065562) (lf 6493929535256949604372) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 15772459235) (lf 3375457)) (node (node (lf 85837127663781805736280084) (lf 125351037239360) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 125908377182341) (lf 131407411962027) (lf 981879285827190828))) (node (node (node (lf 1204363) (lf 900822184887795736) (lf 1204363) (lf 1204363)) (node (lf 401447) (lf 119854821277786) (lf 401447) (lf 401447)) (lf 16040730831) (lf 1958079)) (node (node (lf 647185) (lf 1035913683048071196) (lf 647185) (lf 647185)) (node (lf 97318457409680) (lf 6494019600652427411464) (lf 97318457409680) (lf 97318457409680)) (lf 1736904) (lf 3522871)) (node (node (lf 117108525670533) (lf 8486466144289054965814) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356244527) (lf 7674701301061115166742) (lf 35738356244527) (lf 35738356244527)) (lf 125909249589412) (lf 3309935)) (node (node (lf 4228112407) (lf 918844282663174216) (lf 4228112407) (lf 4228112407)) (lf 8486466154191170060422) (lf 7315497005) (lf 102263910432826))) (node (node (node (lf 13221568645) (lf 8053850136) (lf 13221568645) (lf 13221568645)) (node (lf 129205167038635) (lf 1035953266137808996) (lf 129205167038635) (lf 129205167038635)) (lf 114912858317001) (lf 3260681)) (node (node (lf 1695879) (lf 837764096207568940) (lf 1695879) (lf 1695879)) (node (lf 12416606373) (lf 5534689831825006821388) (lf 12416606373) (lf 12416606373)) (lf 6241869909) (lf 3162439)) (node (node (lf 963857191810515078) (lf 102262634971194) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4765294659) (lf 8781442900588476366880) (lf 4765294659) (lf 4765294659)) (lf 1071983720075411622) (lf 3187075)) (node (node (lf 53328528777233) (lf 1053952271484534856) (lf 53328528777233) (lf 53328528777233)) (lf 14027399365) (lf 13577312605488510795824) (lf 1053952273296474184))) (node (node (node (lf 4899151881) (lf 819740902141902876) (lf 4899151881) (lf 4899151881)) (node (lf 96768634470540) (lf 101166881923120) (lf 96768634470540) (lf 96768634470540)) (lf 14430134467) (lf 3293463)) (node (node (lf 10805715085) (lf 954857686519414828) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 7231799293808627335180) (lf 101717107859607) (lf 101717107859607)) (lf 12913153249393488019486) (lf 3375445)) (node (node (lf 102814874558611) (lf 1053944575440011322) (lf 102814874558611) (lf 102814874558611)) (node (lf 97926681079912863791333380) (lf 828759099868315690) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 925797) (lf 119855827861528)) (node (node (lf 15235063971) (lf 8634103159368411021388) (lf 15235063971) (lf 15235063971)) (lf 8634058124478159274122) (lf 1859795) (lf 119856096477274)))) (node (node (node (node (lf 548883) (lf 128651921129578) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 1035944470581657684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5436465223) (lf 1007723)) (node (node (lf 81000834017453136398098442) (lf 918820093407363100) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452267) (lf 6125039683181291503624) (lf 16040452267) (lf 16040452267)) (lf 14967038103) (lf 3309863)) (node (node (lf 12013756563) (lf 837769593765707830) (lf 12013756563) (lf 12013756563)) (node (lf 104466155454618) (lf 6494001592850987663380) (lf 104466155454618) (lf 104466155454618)) (lf 15504007363) (lf 3490145)) (node (node (lf 720662262378037388) (lf 1035953265466703936) (lf 720662262378037388) (lf 720662262378037388)) (lf 8412670172895966150788) (lf 130857656139946) (lf 94567060602924))) (node (node (node (lf 1597587) (lf 7516717080) (lf 1597587) (lf 1597587)) (node (lf 303113) (lf 1026940569861783642) (lf 303113) (lf 303113)) (lf 14966972615) (lf 16040845503)) (node (node (lf 647215) (lf 8486529180390187106332) (lf 647215) (lf 647215)) (node (lf 11879678096) (lf 828759097586614280) (lf 11879678096) (lf 11879678096)) (lf 104576584825608357357961242) (lf 3506491)) (node (node (lf 1237015) (lf 100063075106870) (lf 1237015) (lf 1237015)) (node (lf 96111964126363120197550110) (lf 7674755344256643710998) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 7449927719) (lf 3482023)) (node (node (lf 10805829783) (lf 8634040106774604464200) (lf 10805829783) (lf 10805829783)) (lf 4899528773) (lf 13503521126143398363182) (lf 119855827861568))) (node (node (node (lf 11074183301) (lf 126451354222616) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 125352379547748) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 114912791199888) (lf 3162383)) (node (node (lf 7600842271574581133446) (lf 94566053576748) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12349489316) (lf 6124985642184786214924) (lf 12349489316) (lf 12349489316)) (lf 6510321741) (lf 3293511)) (node (node (lf 18143619768329) (lf 918836586618650682) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624713411) (lf 8781532972581023940640) (lf 13624713411) (lf 13624713411)) (lf 7584145509) (lf 3416479)) (node (node (lf 87046200935750735069642768) (lf 954875277631717452) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 58829979623499) (lf 974947) (lf 981901276059746388))) (node (node (node (lf 109960357789828) (lf 837755300651417628) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288719403) (lf 5903588682303826657288) (lf 3288719403) (lf 3288719403)) (lf 8043744303020015894674) (lf 3522841)) (node (node (lf 11879456905) (lf 8412697176895033917484) (lf 11879456905) (lf 11879456905)) (node (lf 105015642742935) (lf 7453178237092054122508) (lf 105015642742935) (lf 105015642742935)) (lf 14967038159) (lf 3490133)) (node (node (lf 120409073901723) (lf 109959216431168) (lf 120409073901723) (lf 120409073901723)) (node (lf 117111747289283) (lf 7674638261661448142890) (lf 117111747289283) (lf 117111747289283)) (lf 8121098313) (lf 126450682494987)) (node (node (lf 12013887651) (lf 1035940071998275660) (lf 12013887651) (lf 12013887651)) (lf 42336231399437) (lf 991349) (lf 126452897726560)))) (node (node (node (node (lf 1138821) (lf 1026906483658555416) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 8486529212276024311894) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6375989323) (lf 1007709)) (node (node (lf 112711552835717) (lf 8486457122796149047324) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450033) (lf 6125057697579801018376) (lf 1450033) (lf 1450033)) (lf 122609976631447) (lf 3375405)) (node (node (lf 15944596496403) (lf 8633977046484216512566) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362575931) (lf 7674737328758622568468) (lf 4362575931) (lf 4362575931)) (lf 8634112179769926238370) (lf 3457381)) (node (node (lf 87971467526284) (lf 126451354222656) (lf 87971467526284) (lf 87971467526284)) (lf 98531217821735768226848774) (lf 7315742821) (lf 954863185621057590))) (node (node (node (lf 872488965) (lf 112158239719448) (lf 872488965) (lf 872488965)) (node (lf 58827831894059) (lf 119854821408858) (lf 58827831894059) (lf 58827831894059)) (lf 53331750412361) (lf 3318163)) (node (node (lf 1302673) (lf 1053928082228723740) (lf 1302673) (lf 1302673)) (node (lf 1532083) (lf 891813890416492552) (lf 1532083) (lf 1532083)) (lf 122610245001371) (lf 3350935)) (node (node (lf 84023517438318590189256710) (lf 1026920778652483638) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819292319) (lf 7453205266386399789082) (lf 12819292319) (lf 12819292319)) (lf 131407143526567) (lf 3252619)) (node (node (lf 12819095707) (lf 109959216627784) (lf 12819095707) (lf 12819095707)) (lf 4899528713) (lf 16040943791) (lf 126450682822667))) (node (node (node (lf 73735) (lf 8053981208) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 128650914431082) (lf 1417261) (lf 1417261)) (lf 5839167571) (lf 3293455)) (node (node (lf 3288473613) (lf 900814491527741484) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 7010429357724455305228) (lf 1499191) (lf 1499191)) (lf 6241755165) (lf 3342667)) (node (node (lf 1269787) (lf 102262098362426) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 6494001601647080685604) (lf 14161600707) (lf 14161600707)) (lf 8121098343) (lf 3539325)) (node (node (lf 88521290514576) (lf 963882477960216652) (lf 88521290514576) (lf 88521290514576)) (lf 120410282221763) (lf 1007699) (lf 116557293158484))) (node (node (node (lf 221195) (lf 1026906483658850332) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 7305541231908302716936) (lf 3154468903) (lf 3154468903)) (lf 12544308438262509764628) (lf 3293467)) (node (node (lf 14027202705) (lf 94565516967980) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 7010510422517748121612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1585320401457348688) (lf 3391835)) (node (node (lf 8043618172539944263818) (lf 112158239719488) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 125907840344261) (lf 1925227) (lf 900805696709787676)) (node (node (lf 6778363941) (lf 112158240014412) (lf 6778363941) (lf 6778363941)) (lf 100344827939109294114897932) (lf 8121147495) (lf 9329115232)))) (node (node (node (node (lf 1138823) (lf 94565516541976) (lf 1138823) (lf 1138823)) (node (lf 3288653861) (lf 1035945570093285462) (lf 3288653861) (lf 3288653861)) (lf 7449862223) (lf 14020074998952721350716)) (node (node (lf 7527046280383705464964) (lf 8412697168098940895260) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 6494001586253917896712) (lf 62126769446957) (lf 62126769446957)) (lf 14363033800) (lf 3178801)) (node (node (lf 10537312403) (lf 918834387595395126) (lf 10537312403) (lf 10537312403)) (node (lf 4362575901) (lf 828750302432985110) (lf 4362575901) (lf 4362575901)) (lf 125909316706469) (lf 3457387)) (node (node (lf 4228128799) (lf 8053981248) (lf 4228128799) (lf 4228128799)) (lf 127007486189767) (lf 7584194637) (lf 100064887242806))) (node (node (node (lf 4630683653) (lf 119854821228568) (lf 4630683653) (lf 4630683653)) (node (lf 102816082665643) (lf 126451891093600) (lf 102816082665643) (lf 102816082665643)) (lf 62128917192777) (lf 3547567)) (node (node (lf 1433739) (lf 819749697698054188) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 7305793433487435923464) (lf 12282388643) (lf 12282388643)) (lf 122060489179290) (lf 3506497)) (node (node (lf 118208171532435) (lf 1053942376416755766) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441187619047702560) (lf 6494001599448057430048) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 131407143297191) (lf 3449251)) (node (node (lf 14966841503) (lf 1026930674257133640) (lf 14966841503) (lf 14966841503)) (lf 5436416009) (lf 7584211025) (lf 9329115200))) (node (node (node (lf 1122439) (lf 774704905331245084) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 936836691275677728) (lf 97318390292645) (lf 97318390292645)) (lf 14698586323) (lf 3162391)) (node (node (lf 3288604689) (lf 8633995055385167888428) (lf 3288604689) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 7674512144379207122956) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 53332690001951) (lf 3539277)) (node (node (lf 85232590957989897410068490) (lf 1026922977675739194) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8338874188302428700867) (lf 7305766428382346068006) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 991335) (lf 94567060045848)) (node (node (lf 2886000675) (lf 1026932871938179148) (lf 2886000675) (lf 2886000675)) (lf 8043708269824413548682) (lf 111830139851395718072385586) (lf 119855827910746))) (node (node (node (lf 1269899) (lf 85769960554524) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 7674512142180183867400) (lf 7449468967) (lf 7449468967)) (lf 14295802005) (lf 3440925)) (node (node (lf 1812127763) (lf 1026915280557473836) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 7674638245168773726220) (lf 1531963) (lf 1531963)) (lf 1859683) (lf 3539291)) (node (node (lf 18143888236565) (lf 117655797940288) (lf 18143888236565) (lf 18143888236565)) (lf 125907571875973) (lf 109412288176133265261609002) (lf 900814492534374444)) (node (node (lf 11611185285) (lf 981901275053113428) (lf 11611185285) (lf 11611185285)) (lf 114912724033677) (lf 7986667575) (lf 125351842578443))))))
set_option maxRecDepth 524288 in
private def p20662 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x184c18343058c260c12239c5f308e51c9e5c0885e8e4b0c745bb46f38e7e1bca352c73f0d4919ae39f866a8e431d3c3a646998e9e1a6233ec74f0cf9004e39b80128cbb1cdc32e47118e8e3082361c7470e411b0636186c08d631b0c358469d8d861a72341c6c30d0519be361866e8e1f1c4438746fd8e221bf2377c7110ddd1b7638886dc8d031c44340471f8e5e1c7a36dc72f0db51c5e39787168e371d6438d46b78d6e1ca2382c6b70e091b9635b86e48e071c0c39347018e4a1c02319c7490c651b163a486c48c3f1d5c30f47518eaa187a3a6c74d0c3d1d2e3a5861e8e6b1d4c30f46358ea2187a2efc7350bbd004e31a80128c6718cc0094c4f8602068c13c832e97e303fc02c8bf0981f018c6074c178c22305a5e7c081179d2f2e0408bca979b02045e643df81060f7a050c07d0141027e03e809e842b018c10a43e181060f821f2c08307c90876031821c8433018c10c421780c6085a10dc063043509560408254849b0204126424f8102093a5cac0811729094e0408252874b01941d2414580c205120a4c061029101c602f8070813b01f404e409b80fa026a0a3c061028d01b602f806c971701fc5c5417580fe05d20b9c07f02e505e603f8178874f01941d343a380ca0e8a5d2c04517491a36030868c989b144c019469b8e5e1a6a359c04101ca2ea2270c4e10276199c35a833089c313843598330875301941d446b58e061ad236bc6b70dad312e0228bbe989303f40a58134988f01fc0dc8c22988b0f142a14c4383c2081a128c08104a1195602f804500d902c632a80b0988301145d54c3f81ee108c067473188ae1cc2611c0f70cc71094067465380ae02c402b86530e6e198c6118134987b01e46024c3b8d8e190a61cc05700f618e46164c378ce21b22612c34b184930d607b8bf68da71d243694bf781020a0c06743e381060f8a365c0b117ee04da327c0b10c9e194c3a387370c861b2c034800507210f9e04183e69867018c14280ce9863068c03b80ff05b23012616c40d00ae0d2c6164c2f80ae30b61da83928dc31b8422146598cb202c2615c2cd05ed30a623f84a6984f015c0a78136984b15ec1ea4c2385ae0852610c64f01611ace35980b0983f04a424047338e9e1ccc2ef4c1d89ea1112359c6550e4a1aca5f7c01301622fbc31946958e061a5260dc061037a123c0a346d18d6e1b42328c65101612e8605884451742193a60ccc1106852fce0f08bf284770c0411d4c17898a116c26d84ae8def018c37b4c1580f208ea609c31d05360d0a355c74f0d55304639e86bc981f0a1410a472d8c3e1cec3a7874c80d702dc061806a8c1b17bc22c84c70c1918f631e86ee8def0a14396445388a613e235cc74f0ded1aa635487590d711cf639f873c8caf195c05846e98e9e1ba2606c33d0c8319043544c0b884e033a604c06103760b940a24c0783be14cc107468b8e6e1a2a322c7370c8907360a781cc980b01640588bf70275300e3ac86a8972f03d40ec464b8e92192a398c5df0c3e2e5c39846918e921a4231cc6d1016218e432c4c018ca602c25ffc0b10726194c5fec7370d952fee1a58485073101ae021806a97eb2fd40584bf98e6e198a5fbc6630e6e194a5fac655176e04d232fc7470cbd2fce148806305c6085233ac7250ce92fc60d081348ce31d2433846c78e8e1b1a5f7c7490ca105de03f81768d1b04040a246658cca1c943464baf8cbe1d1c321465b8e92196a347c083175d18de31b868e8e3b1d3c38e4bed8d1e02c431b865697d7018c148872d83c20852037c05f00dd1a9e031829103c2085a31dc63b0e5905ee03f817a8c7f18fc3534be983d607b42f6460d88ea1bbc306863d8c7a1d0a5f3c4d1038a13e235cc6b9067d2f96049840897c705640c34be1856a0b425efc70f0c7a1afc19f4bdd976200ca320c6410d712f6e0f1804b040d2f6635c86a18eb21a825ebc5ef0c190b7609982dc97ab19fc375c73f0dd519b631e866c97a71bf438886ae8dcf1b9c37ac7590de91bc63ac86f097a300b40178516979f07c4147824e890f17fc0998486979b0a341264bcb8516093a5e4c38108012f1e1ed8400978b13dc229c73d0e7e1c2a225c44b0176114a5e1c019005e0e220f2c1e503c60c4a5e0c30f062602040f1828d049d125624c849502252efe02f80ef00d52e7e1aa8b9e977b020c214835507cd27964f28bbd0a9e158c4f84bbd93ee15444f749e593d627a42ab89e4977702ec06581d297731b345dbc7250cc92ed615b82ce9767030406380328e2b187c38a873f0ea12ec60f281e70bd92ebe21583e688df041c2374bad836613ca5d5c0ed1753017c03541db820204b20eac1db016e07525d3c42508a12e9602f80ef00d92e8e3638ba18e8e1b825cfc08308520f7a1fcc083069e0fe421083de973b119c23485eb17320b3a5cdc61f067a1d343a786ba973308140fe8032972f1d643a54251851e09425cac1e904992e4e30f869b0e5e1d4a5c8c61109920f3c2594b8f898a12ba5c6c5ef0bf218325c5c11102e92e262f385e30a92150c1498214970f17bc2fd860c970b2e1418b831f10d92e1643e831b12892e0e4bc831d11cd2e0618f83211199217e43e831d10bd2dfe230846300652df630982b3064a0c5c1814b7b898a184426d845b09592de62cf84cf07e52dde14f85a104b110ee21d843f13c5) (ReplayFast.packedGroup 6 0x1fc440488070242187418f8317063a1de43d1878b056e049c3e5809904060b4c13481150252047c09282430faa00cc3b781cb04b613f421a843f08120da43e2425b8e121c2c37482458e7a11d42e88bd684071edc090831d0f16201c40482011915049e3f881210c3618744038c890db61c3421e87b70ede072c27e4121900e1fc403d807502421ab436d812704061f2c21e859f07e9080e12d87f9024e1edc3f881210d5e1a0436f8779180620242f788070eb601cc03b807b00ea080c3a585a10b2a1e2c402809905621f841ed865d080e2bbc1228371070a05a401942b184b61fe43db87f102421abc34086df0ef21bf403b807b0d0631f43ea8381183d080e03b807b0c22184c30787e10f46080c402425b824e1edc3f881210d5e1a0436f87790d5a1c7c36d8c03101217bc403807700f6167463f874b1912201430886130f961f843d1820387b605ac52e4127900e20243f884cf099a1f2c3ea81270702322a093c7f1098a1f8426687d508be1edc09086af0d021b7c60f8778824301dc03c81270ff204841588307056e1e8a093c8090ac6201a090c7b70fe2160439d867d0dbe1de428b87e1040618843ad807304b6133c26687cb0faa117c1c084810bda049c09086998a161424019425b8f6e1fc42c0873b0cfa1b7c3bc87430e1e1a6440482030a2e1f8426c880700ea01e42b784f70f8a10d421e87cb06ee10245e38099100a1e2c2ca825a8dbf134464345819012080c28b87e109d62e343ed45178406188431284d9101217bc40387f100ee01ec03c8611098a1a0c25886fd0ea216842ce85950f161fe440285070bda163c15882471929080e03b807b0a2e1f8410187d518fa1be439e85808407145c3f082030e761602101c6830fe2131430888090bde201c3db875b00e601dc03d80790cfa1ae43908c870966305c2cf85a10b3a16543bc85dd0fb61f2c3c587f9100a026418386030702141c3d18527080e17b416282c304060f6401945818a2e1f8434187f1098a184440485ef100e2e1c3cd86050dbe17b437f87a3066618c418685a90b0e20142ca858119071c6c3a546ff80ee01e418385d317ad1b7e03b807905620af464a46838fe2131430888090bde201c3db807700f6115425986f90dfe1bf435c86eb0d061d443848c870b3e16842ce87790f961e2c3fc80990db21f5422e83810fb6102426d843509ed1b6623a8473022a0d840cb8409038210d427e451790121fc43db875b00e6145c4028c9f0dbe11542f3846508be1f6c3ea85f90db21f2c1ed84bf0b26163414785b5190619fc643877902ca033c04984050892127a641cc8110111b6640387f100f601d421e859f19061b641fa46df993e20242f788070fe21edc03d8075097612f41ed87cb087a167c1fa86df0db61a0c39a8c870c26326a64fc7f1099e13343e587d507b6327622f84ba8a2f1fc43db807700f215dc64e84cf09a213343e587790faa117c25d84bd07ae05ac3d18b7d060e1e6c15886050bda04a424082d30a3e079c28b4c9d900e165430788090bde01ec03c874b0e421c6c39d85830b9e2f5a2c0c07b00f216542c04c7d898e31f2608cc11067d326e3d1816b0ef1326609482d284b70a7c12d4c97980619ea64ac3070f45324e33f86830e7a324630f85cd17ad323e36d86fa991b0adc1864c8980f601d46444c7f80f601e463f4c8b8ac61fe2644c43d07e9321e03b8075063e06260e48188990b305c64086f899071bac239836106ca14843fc4c818e7a2f5a63fc5010b0531f622c84b298f7180c3184c79869a0f041d14c77809a027263ac301066131ce0d980f50cc51d2602c8485082e2ee409d4649807a016406a8c730e92197c3244c73830a022a638c50d0b190cbe139833b0cae1ad4197403b80760ec41c98c3b987601a2274c4e918df119425d4c6d836a04240b944b5896a2e2a2d6c5bf0a5a16b2635c1b5028931a610382b905a1319e0b98177022212ea626c5151899319614482ac8a7714d429d85ec98c701f40ca4c61879601c262fc35906ae17b2273c70109cd317621783a89813302462dc0191751316600b8ba898af141c2904c558602068c0ad4c53857a0c4a628c287037e308a624c12d020a0b3a61fc50d0b25197628385928c9b19743264c39879201ba618c4230745046e01f811a985f2ec41034c27890a04ea370c7110dc1309615b831298430bfc19c4c1d890614ac1d44c07808a2ea25fdc53117e30d1c1c94b8f83761a325c0c7150a392de630f8b778d820cfa1a9c35306a217b242fc7510e1e13da3acc6dd0ea1194e0a78bf089c3018c32941ab835613823abc415187108ee03c823a8eab104460e475380f630923a7c27d18611d3602e8c06882f105c5fd4749833a31223a3c065187d1cfe0ce8c268e6f103c617406980ae01a22c0c60f0b01160e30785828aff183c2bf457d8c1e15f2258c611096112b630884ac8a3b17c428e415b80ee056a0aec07702b9057e03b815e872b01741ca439380ba0e4a045c07501150e4602e8390873301741cc439780ba0e5a107c05b041d04ee02c813a826f016409b413980b204e209ac05902690f4603d83d087a701ec1e9408d80ea0232047c075011d1cbe21e8b7888ef17cc23b44758be611d211ec07904790f5603d83d48607184c18144b38c2212ca257c611095d1ca63088b8e860f)) (q (ReplayFast.packedGroup 6 0xd0c27e870f0d7d02361d98015875600541d783bf16c9015614f831d068500fe1de84a2802b017c0328061150a0abc53e8d1b1526067407e814b026e2fe43438661075600fc56280e11a2e073c0be818514ee017c03280b5002a026c12b805502362ab202ac0e100be01940308a85033a03f40a5813717f21a1c330869100c62a94061802100f209dc0ef86cb182a10dc17f81cf02e605fc546403f80be019454980c7016a113406a8055007a00fc53b83ff157d01561f4864b00be01940308a8501fa018c5528055011a29dc1ff8abf07f6046c5618aad069218ca08dc0b5002a026c031806500be2a9408d82611536087c559408d830a023208dc0b5002a098c04d40d587d2196c325805f00ca01845428a93029603f40be80d514ee0ffc08d8abe8c6701e40ef863281ab00f4046c0d501192ad62908a7f8bce120253ec48307561292157c3ab018e02d422882ae871b117424042af855e0e34032805f0fa71f4c55f83b915891f4e1d98ac0871b0ef41c644a3877e2dd21c6c065055e0edc031822916c50abe1d58ab50fa611fc00a82cd004a0e3415784d90a4611fc55c84a289cf139c36647d394fa1f4c1d583b700be031c05a845114fd29f61d987d380ca017c3e98b3f162e0efc53e4b3f875630a2588c23516f92ae603280610bce178424d4ab78c06126a55ac7d300be2ad455b83b715712ade1d98ab580be019455b83bf16e51f760e484fc8f5b1f743d6829f0f092a8e0b58cfa953b181468547f5898e3322157c2af0fea0eac252855d0ad21fbc68c87ec855f017c68b8b11055e29fc3e9c3ab075f031c05a8450855f2c4468b83ab018e02d4032805f055e114456242af95462c4468b82af0756031c05a805f08a20b3454e42af8756017c5888d1700c62a840128015075e14c455a847f093e0e3468c82af0fa517d63b98bd70aba17d43b68569167d2a8e58883ab075e088c5514d1f8a0a148a551c06300be30a45514ac1875e2b0268ec6d30d112c465888d1707560edc1de80c7016a0194614845116e92c461db806500c608a4588454b8ad21daa2a3c54b0bc2151a68dc0c3016a076268bc3bf1a2d1bae22e86ea9a33181c6844d1780ca0ecc02f80c3016a345c0ec8a929a2f0eac03283b300be129c0308a8508720ee455f8c2914fa052c3b987630ad20e043b54d1581321022652c1a11949344e26684f89a230194030805f07662a1201dc3470075343e107866502752d960328063076e08a45b24b3f9a121daa547cb3f151e089c5484b3f845208c459f4d0d94f608a45874d0b80c6018419982bd05f51dbe100876f059d342603280631a0f14142a44d059752340e00d82149a03191c36683b5072200140344cff8b12162c2a14bd997b20cfa0f9c5e70bd607ca67ec25519f70af41874c39808e30e267ccbb3074933de21883a48197032c05d81d899eb0d3c1ef4cf397d20852678c4ab02bd33be0d080ff027533b62338ceb86ba17b2674c277041d339e0d3813a8e3f10b42c2835d07c11bee38f86fa99cb1174671c60b0bd93386021806e8f17119425d878b093533761908cdc99bf141429047798a461484029877899bb169c04483f78e6a1b6c1fb47598576048c169472f899e1d64397457d8b56140c2be4cdb8132099a66cc36d06fe00ca61fc083010230fa66bc5230bd20b3a573c08300fe12fa1f6c3ed15d60fac57343ed87da0fbc5954cd586962fba669c0290429334621e885e999f17ac1684ccd94ba13e2660c4d30305177e37785de98b317bc0c14b0b80fa02046604b0980fa01fc094819495e302cc62c4183990218d20c0c08116122bc40c0818316152bc6584807d01022b440bf8af0848b13342f787510c6a1bbc1224ccb879e12b2662c08300fe331216ec5ff05b9332622c8474998f184c3ad4cc588be1302401c8150ace200a584c07d010201fc5768b35030a2c22661c07d04ce02cc1564cc1840209a2641c235190615fa0f8c613063207c231dc7350c76171a65fc5e905a532f630981f08d471aac3514cbb8e862e1a65cc451080932de041807f195d32d601380bd028932ce2b887a6824f049c31a4cb18eb611ca599c229166532be23284eb098532b614581e9042d2ebe5d7813486070a14654404d809a027a0f8c59b046a1d2c601830283df07bc0f885ec99572dec26d86b90e1213e2137c07904de195a654c1e1042d329e2998396994b03fc3654ca381e606c40674ca181e606cc0674c9f8506097c64dc1e3049932562b485631385322e2ab855d0aa226f2644c46506d1321e280851c98ff0fb41f58ad88e5b2e1c18e872c98770c7414f8b9a978f30ec1c84aef81ea039c56f4a5d8e1e1d42404c0fd01fe2b22365c0590d95201e0298032900b143c3fcc6090bd91fc620e852d07251f8606680bb042e006c036478b88521e2a3edc1b706161f561468338855f133427b87090dd20ebc23b42a9855e02e415447cb8132065a3e2c45708e91ede23284bc8f47040c0b9479b86ee14823c5c35507491de61a783888edf17a4293475b8dde1d4239ec4c509f11c3622f84808e17080416946ff856e0b4a375c38109011abe305849a8d5b182c17b46838e6a1c7c2c1461d8702149a30dc5070b1916061ed84ba8a2f1a043a8443f8e1213da1b4c16b09790ac6285803284071be4093c6eb08e904863ad80730f6e) (q (ReplayFast.packedGroup 6 0x11645c849cf8c22183c51149cd939e133c26289cc939f273c26489fa9adf35bc5e085228ff314143fc49a19342133c4d54c898a1614246ae4ab989d63222473c5e90a160c346ae8629157118ce31985950b36239a4fec6110c1e27f21c2c01d012a0e146534d6f8bd2142c6964d6d899a131c5134d6b85360cf26b4ca2708b2281a65cc07d010602cc0608cb88dcf131c3734d679ab20c326b1c4c513fd35466b38d5c9a3701fc0148d2c97cb03d45f2404d9aa20e1c1b98381056e04a463182d303fa013468d8d5c9aa30adc09482d10902117c6a882fc818f017c03280b5018e358a6b3c0c5049d359629281571781358e22783cc86230c3c18880811ab1358603f80810621357e22e8cc89abb356401981671a59356e6a081671a8234bc0b18146809b318c0cb8191009a059c05a80329ab30b0c162803298c701fc6314d5783b2064a6aac191032a039c0ec4d538c22183c51a4c918e8a3242653cca7080d354615e83330c0a350418681631aa2093c60881ee9aa30ccc15e830d1a5e033414785c9091e13ca697c2bd0666181469782fa9a9f0af42e483330c0a35361868a9b0bd934662f585c906660c341478d18982317ac2f3833318220c3268cc5eb1a320c32668c4cf19a1352e161850b0bd910fe26d843f16f5237e46f85991a93166c2ca88e091e323c4519859b11e523c62ca85a111e127ce4f9859b0b2a24326a3cd470b32166c4714d479216169c4fa4cf98a16141467c4d458b2a166c47b4d43842215242a284310745350615e8333061d34fe15e8333061934463088d109a7b1c8469dc6bb06850fd621e808907e927ce52b85a112150e36300838c91bf237c4f985a712111bce37c86f3090d237e2cf85a111bd15be69d85630ade26ea69dca4b0ad2271a47ecd3b0b42167447e4d3b949616944844d398092026a69bc14509352e862688ba09a6b1824699c5110bd934c66988a27099622b2698c4c509a2228a697c2af0619342e18e8d0a9a5b0c4c187828d049d34ae2298bd69a53181c2f64d279a4e224426788ac9a4f135c26889e293bf277c26784d11119277e4ef84d71149349622f8053009e1202691c29b1735346668c824e862b0af418a4d21898e0d943734d198a16304268bc4c7099a288a688c4591961341618e875093b3131c26984cd13b12b060778ac08e33341438c42b18a52148c1c282b09a17072c09b4ceb8d82304a658c5f31961279e02580a091b70d6c675488b8b2e222a449ca9b0a91168e44985a50b46237a449c8fd0b4e279a445c59b0b32236a444c88b1a16222426788929a17134426b89ce9117134c26684d5111534260e48b789a0b1bbc23b4d0186460cf267dc1c90bb533c6236817109791d6e3ad847699d3181c2a14cdd86aa10a41f04b0586b604445d983e696032c142e28b009993180c2f648418392070c4204ca787ce1084204482b905621da40dc1c910352f4e2b1856513910c1e5e98306983317e40c146b9805a00bc12a80cd07cd10fe35c843e8df703c403646d9805a05ea224c449019d1a0e23380328bb730645eb45c9866617222e5c73b0e861ba438786d88b93181431845838bb617242e585830df612ca2edc74b0d061bd42ed454d8c021532651c37719bd325617b8c93836a04240ba45178c02150a0c5c5170315322e07b82ac990f00cc1628c7588d217b2373c45918fa1b9c2394c6b88d205043574c2981c61b82383c6f50e0d30460f1852697c730445c346838c1e1a0a5e7c595149d2f2e14182ac905707144154ba18392061a5cac5f919012dd60f4828b04a92dce0e4899e83af06b40eb4b6594ae16745264b6389ae337259fc5ef19252b1606e8d008e9306a43a44ac384f231d22d6c41d0b591d5e06e87568cc3165c33043af86360eba560c2851a0906960d28cf0957f107465345518aa232523aac287194508ee13c823a8ea703843aa474d882a1d4a13dc27b0e99105e02e841694fb07ac53e4ab78b2e321a2bec5950af92ace26687c4954b042463544b5837212d254dc587179d2a561458b948bb7176c2594a9382d612f42f583128c7b18f45c64a8783c20852542c2850435193e327800100162f1a53ec2e1043129de0f0821894bb141c29149bf8bd60be24dcc2b7061d0e561a3839492b710b414785890b791da60ef8ce88ec713ac3db46c38dd211d2343c5630aae256a330c365190d196e32d86610b3e16744f346618cb6292c2d189f28cb716542cc859713d118ce47285a1142115662b285590ade29222fac6090a0a150a2a5c5710ab6271227dc0ef055913de189825f1781128e2b98571137d11362a785650ac6271221bc9bf191626e21ffc1e3040d0fee22f84bc877b06e43d143af89962f8a1c6c5ed06a60d262888032855f07a45e542618a260f642c6421f81e607620e7c285042d023613980e30b8a2e8200ac06100be023400a83ab076e0ebc6888a86811b023415783ab094a129c08a838c811b023415781cf043e05341d580c7016a017c68d84511529087e1d584a7039e02341d5806500c211e43b484a50bea1d0c387821f09f5073e15781150756052c25284a70ee6073c375854a839f073c157814b0bea1d0c38783ab094e11e4252808d00ca01843b184cf09ee087e26c8ab6839f0abc0a5876882ff1804684413794ba13f208dc4a909e503f636185ae81ab) (ReplayFast.packedGroup 6 0x1c8437786fd0d761bcc51784590f1a2874301878f137232340ab823318fa35cc30685790c76293a3c7c31d0646348a3c6c2b71566305c08a815717820b4a379c2b702d62ae45e08a1d0acb0b4c08a8ab28a9f15ac2508ab90a9e273c3018a07144e35a46b68565148614042cb88f90be226344dc8c8d02ae08cc306c31d00461d2c37e871b095e1e3c2bf45658a9e281c2508ab9131a0c8c52185971ada23e44e785f1187629122a7c4a10f1a15ac3068c8d0de6243430182af0a9e159448388d70742224c2a346f38c1a323411989b902ae2ae46a9856714ae16942668ab90be2267c18e80230e961bf438d86f30b5231ec26c8d73146d18363068567121918362d283231572354c26685f10ace18344cf478d8ad61e323c7c4d90b5218c23c6c4a1157227fc26288e913fa1e342f8897b19d620e23c6c5a50b2e23923c4c567146d1e1e2b3899e8f0b0bf4168478385fa2ed21f9cc8f07e51dfe1d085468e5f02540cb4137887a04da31dc29f0c7613d41a1471d91fa16542cd859711fd1bce280857e8dcf18443078a328c1b0c7469145a38c22183c5154449885613ca223c447089110fe18e8d6a870b222c2d140c799d62122026c4cd0be60132042cc5f0751013641d88ef19d62602012c29319e5008e307859b1a09005600a816b056e2f045da8d4105f900560268015004628442b88a128047005406380230fca3612011c023002a031c4078d848047184400a8d170be6021454e878d10161e743dc85a10e590056063804d002a009401187cf1b090096063804d002a1f446c24023802a031c02680230fb23612011c4c50c66183c2f78d85153a1e0c3cb872d0f55005606380150046031c3ef8d848047008c3c38d848047133447885f30c1e36143f48a9d0f321cb43d740158c1e031c00a8d4500461e246c24023898e17cc06382b71a360e140428023004a1fcc3d88d51053e0c7421f40859b0a031a00ac0c7002a16542cd878f1b09005604280c7056e346c1c28d851ade008c012879302ae354423980150f0a1dfc473879a88e717e46424085818e183c15b8d1b070a36146b78023004a018c03281571aa232343138547010a0c743dd87bd0aae1ed2042c023070a00946a884c70be634443a5861f06c21bd434e85210a52329c60b88e703ea02143d6825c887f2e6c1918c8c818f10fc06384730ae22902239c43f018e01342398571140911ce21f80c708e615f62b88a2488e7013436d80c7087e273c2b88472892f119c5cc44738bde0adc46f89e111ee262c18e874b0dea27ec0ab8d41178224bc16985fb022a183221fc0c7087e15c42f788df009a1b6c5198a111212266c308831d0e5a276449e443f818e15c430780c70bde237c02686db107a183c06385ef056e360468d88df009a1b6c21f89d30fae2e0c1e78c890e421d2c39d86f516f627e466484551722055c6a08b87124110fe30780c70bde237c02686db087e23844ba831d0e5a276448e443f809a1b6c1e7843f103e0adc68d8d810f1e322446681cb195623ac6648b9d05fa122c697443f879e10fc417804d0db6237c063860f0bde0c7439689d9104510fe063860f056e360468d88df009a1b6c21f87bb191211cc6a08d2f1ab6055c66484970dce0d8468c4473856e0bf43798b9d199110fe2f788df009a1b6c67540c7818e01344e788df0db6291447c8a07131a17cc14f831d0e421d2c35d86f51ae2055c68089b8818f031c51a860f018e237c02686db13ba23d44ff8a37130a10f421f883e818f013436d80c70c22237c0268a571426242c4fa899d087a215421fc5f31a15031e02680c711d2031c0268839018e2444308804d0db625ec4ea829f079e10f44bd88df0552363467540c7887e208421f8911009a1b6c23980c7106d145e19182331919031e41883cf0be6184415b8d811a36237c18e872f0e960d8437a80c713f632246b244739222013436d844b08e615cc4d444738be6184415b8d811a36237c239843d12de1f2431d829f191216a42d582a913ae27145cf8516887f244415b8d811a36013436d8b71119e238c3c981cb079e10f464484fd087e1c2447686e90e3a23cc2be890696e317cc30882b71b02346c46f829d19d60aa44bb87bd079e11cc21e8c8912de10fc4bf8cc908ce2e741f28d5d05fa275c1e38c1093af0f3c21e8b709223013436d8911142925f62338cc89223184446f89f7121a361c4cf46f38be61bcc30889751b06275a379c4590c220f3c6c3891112fa136c3794d878536361a479c6070bda1154234846708ea2e6408a82d28c770a7c18e863a907b23cc41e8ceb1305361e2f9831d0e962e6c37a83231b0e27ea6c6ca691b1229aa675c31d039633ac30f4d8b88ce17b26c4c42107c5361e0ab89b89b0b0adc6b781671b02346c64485210a460dc45cc4d83863a136c0e58ccc9b03049410282d28de71bcc5bd4d7f88b6136c2434d7d86fe14926bdc4d313c135e621583e08e531c1c39449cd8a0a27326bbc54919d333a46bac29304292f16282852493b3184402686db1a82055c46f87511a221bf41b08d7309b234646a749cd874233a2376c6090742152236dc9d9139911ce22c83cf06c610e423983f30db61bb24e8cbc517ad236646c85a70b32239246cc9d10b3623626b9c4590e5135c64f18d69144e2e445214a2383220654073809e93f7)))) (q (q (ReplayFast.packedGroup 6 0xab403e808104cd200e05f80b301020a9c3ca823516b20b8c5b3475d89a20c6c30981c91a79035e32e8802811f32e41bb89d6810f021c40180bf0166023c578865d010230dc5858811102a1ea43ca829d046a2a9a047cb0b0555021e043808f1616200a047c0bf01660a9a043c087101a02fc05e8338810f200c32e808300fa01cc040807f15e21d743cf88110f7e358465a87a9151a0c945458aab14ea2af45588a83046e08d411c80d7082a0d2c0d080ff011e02c45f783cf0cea021c0ae4aad901a1ea2546c08100fe2ab455d8a8c8a372b3428d8ad8986f020403f8c52984b2ff41c9480d810201fc6124417882e30dc0d247a78f22203411a87a6983318042868c1895770c0455d4a7f870229fc30e4cab8c1e166426b8720994b180469941bd805e11ac26081bd0975323e44d84cd1159225626884cd11290c4618882431acd0c4601981710621197604080830cb907ee28581fb0c393226423843d106d321625b8bac98fb14342c74c75848e092c1034c6f8b66163a630c3250c260c5c5cd4c27820a00ca1dec4c1077a12ea12cc31904b130662d98542814301240504c1785720b3a4c8c2011a3d23864c880328a8b06e447040e58c0216cc2a2404180820392608c45b19951fb614782548bfb17f410687ec981b2df41928c0c980717cc26a87208aab1554524c55f0ad615c452345558aaa293c2ad8a488aab15542b38a548adb15b45274bf599a6033a10dc21b042e0ba45f444b1899212c25eac1ef04992f1e0f78bcc978700645e14a7b85660c120dec1b902e505460de8148829705440a58a7a978700bc1c5487981e2318240cc8a71032072c43c4bb383d20a2c10a4ba1950e01145cfc0b9175106466aa81af032120fe084883e972b03b40ec435588520d541d44b91883e16c25c1c3db09812dee0dd81488e7b136c39e4443881a110a5b8c4d11999207e0948be086bb179c25e84c106ba35e21efc42b07bd19ee1ee84ba8c970c6c39041898566134418d8189064a19ec601830487a3014c40f424989d631ba11fc249047e0052047c34b082a017403d81a10cb2194436b86910c960f4460a8159011d29f65f48218810b29f41d4808500620ba410c466381e2017c0df866296bb10541a58390960f06a4613415182a2053c5834ac58a0e163a561c4cd1a551fce301806500c21194275849a8fdf121439f47ed85660c9416d417f8fe605fc2b387ec82ff05fc3f9855b0fdd2ae621a83cc955f0a3c0f78cfc954314fc3d54a81863e2e82521c1a31585290604c8406835701640d54a3380b22fd2197c19f065d1cfe0a78ac5076a2edc39f800f00062f1a515c077194928960228bdc943301445e1812c93fb0a8c5cd49fb8996116408c847517aa0eba4fcc1c909a213e24f0c9e114ae167c4fa49e18b2a16644fb49d9808e01ba472c07f00fa23924ebc07d0106101a4d0c07f010613024c8c2bf0f7126062f185e502250396072809e926714241b98520829705440a58a80925714f42f649259342133426989a2923b18242a4479d870e1e72488c4cf0c19242e28581fb0a4524260d6817a91fb00cc0b3831091e7182c6c5471b840a1c6a473c1970326047c4734805856a201212cc23504b123be1b98461090123ae3038c7491cf01fc01946d98db20932472c0b3017a355a40fc083103d23860df830e9127047c0b481948e5b05a4396488b88ca338a41fc1b5028d20f60f1825290770adc1684839836e05ea40fc34f00650a361468254901f0be417a81bb028d202e3ec84978f72125a3f4c291042d1f960b08191035e044a3efc485194907c626681f08fb30ad467147d788da05a43eb8d7909811f5e25d84bd07c205a45d9416582ca12f238dcb990f5a1c6a3e8c609057e17b238dc11f05a115fe38d857e8f9f0be43e4c10d0bd91ee63058c748f63148c2f485090a160b4c3d7c11f00651eb615c82bb00651e761b9879c857f0afc16080328f570a4c10b479d82521e623cdc2d505a60ad417e47998eb20b4c15c80328f2f04a416a47938c1611a416085ec8f1f0804135478d81321012327c05d0c9d0e260288389056a0d4a39ac1430d5d041608281070bd91c6638c8b5d04522aba398c54b1386157c4e5472d88da12f238cc22704622a82389c5ef19811bce30385448aa7154c52a436586ca134c68846ef85fa0b3a34dc69b098e13244ea469b93fe134c4ee4335866a058c18746618bfe1cc231ac49b0742129a306c5ef1831168e0948784802b0adc00a45798c0e17b41a4c50f0691159669a80328a9f05ac187451788ba120424e8053071600c410340158a2e0052258cab7079e1c4c37a84b08a2f04a416882fd1a5e356c22e848f1a9d060e233850f1a51031e1b287190cc1008e2338804802b153c2bc8023002a01362b88a38804715e42a78023002a15c447f40238af200542a7863b099a17bc00a802313221c7402685a3018d01360b5804d1a821bbc65d8932809b0adc0b58ab91782159450c4023899a17bc00a860f0b361bcc18e8023066618146a08d3f02ae05ac1198183009a173c2e8860c804717bc307859b063a1cd434d80230dde18d439682b70f1a24ac22c8475022a0b4c0fa89350e4a145c61d478d95722e5449246f3802a15c44c9463b8ae228222bcc54f002a282c00a8901149a166c3078a3b099a17cc4ca831d0046) (ReplayFast.packedGroup 6 0x16c0cc80b70e7e29b40d98ad7036e2b2403b86b709ce30045fe8397075601c2273c6b707962b7c0d88acb03662b5c0df8ae109ea103c3cf8acf033209c45698aa10756139c1cb4aa187962b7c0d88acb081e038439f80bd14d91ade3cf8531159d06ce1e58adf03622b2c20780e10f3e2b3c13e8531001906c61e58adf081e1e7c56786b7035a06cc0d88a6d15922b8456b80dd090a1d3a1e5ca8914da0f2c5448a6d153f02dc0384a9984522b3a54bc3171819037e0f7825481b7037c06d8a8d959603b45364a8b8cc62b5a3cfc79f158e02dc0648a8b14da2ea400d869f04292a2e3cf8ac701922b541f582e7150d1e7e546879f15152a3605b80c9042a006c0f08ba907d629b23cfc79f016e0844097803515a608b46038acc8f3f02dc064879f042d2a2e5368a89816e032411882ad15a52a0e0058ad1073214ac6564a7595a6254e1188a6c8f4b08c456946cf85ae0852364c43107511b1637b83eb845e2b321b3c27305022b4c57180f7084e30ca01ac0ef050a085c5d48609158e03b45658953003a00d402280470a362b541718ad710f22b6456f83b901da2b2c070805901de01c41e28adb081e0d1c3d286c90d9a2ff436287010fce0d9c56883e907d633fc6bc83e515c212a427a848509c503b656a8a8315b61adc53a801701da017c6208acd045a1b3c5698adf050a2b046328c7305d218c2541c0ed078a01c235bcacf0d6e29e61138ad28d6f03b443c807115be0f1435b8ada94eb2b5414882e31a062eaa137c52b05162b441428ad305262b8c02c826d04de1c0c2e085ae801b069c02c82d900123004602868b001a083a004c0070012343a539c26d050a0a1c5678ad703be0b64538c20f0cca33ba4ebcae3083a107c20c8adb15c22b7463e84eb1779254e0ce819f158e0bbc56b485d817602dc05c80b3045e29b43f58811845a2b4a403c485100718bc57047c982161f22400c3c315bd1fde56a8bf315991fc62bb82548fd7017c07780ce82e70bfc0be81728fcf01e413c8c008fc709c413b8ad3186a2b423e6cad505ce2b3a3d4c353100d1e9e56a82e7158d1e961c987f10a5614c45718acf0f561e7e00d8ba881c7038c1d686e30b8a0c9a3cac3ad15b2011c1d5806e891303b41158a6c83d7006c01881ed03d60f1424483a3017601b22e1c41b0b862b82367c22f045a29b456986b78d6e0a2407682ac8d6f2b8c0468ad318961e6a222c0e30b8a111234fc2e715a9198e1718ad48b8710542078add15be020c33145ad844e2b3a152ccad15a103f61158acc811b09d42e180e3081e01741d98231044e08b45368ad5159e2b346208bf315962b5c0cf80fd0fe20d14005834b0cb202343708add0d6e13d41f485ad15c215dc6bc40fd81fa1a7c1168acd046229b456a8c411596089c5678bf315ae067c2e180e304ea0a9412b840f00ba1b3c5fe8703180216b403c8577055e2b4234fc231044e08b45368ad5159e2b346208bf315960cec56b40fd8a5a09d42e1840f01fa1a7a3c8c62f15c51df61118c4b15991dee2998347083a0e623bac091032d15fe307857e8d2f0b3c5f08491809e04b2244c491091217b20e6c0d9039915fe308861312a50fae1f58b1907de2b7a1f5c3f107d62b7209cc14f0271130e1a387f0895b10c4550853f00620ea223ac01d0749110e029838e864f0fac22140d5863e134406a4259862606dc1864239847229cc1138a70847308a41188af48407116410184ac83a7074c6864237821e05ca0e9c237044e29e2039c23900e6074c11c8073153108e6116822f04462a7a0e9c227152d063e18e831f10b9035e023806c817b03bc038407f88ba34a201bc31705660c9465e4029846a2d9a00bc07f05fe005c06b80bd006e00a411c81d30fce155c68f87e28053035c585807f05fe197405e8029006d005e00b807f806e20346594017817a005c17f80d70cba00dc58580298ae201fa00fc319046a0a7c6064017817a007c03e802b002e00a40c7825911ce1dea12cc571006d074e06b8b0b059a09620c7c2ff01ae197401b8027002e05f40968b0b055615c43c887a7064e1f3206bc0d703a600da0c0c11908e901fe03e807f031e1dec3d38180865308d4193c08300fa020403f808915f62bb41e781590f490aae1c089d6817b02f405981d884b319740598017175202fc1558037010215c43d38aa904622d9a0e9c5711001035e2b58037806e035c0e987ea8473331400f807d0056009c00b802911ce04b20e9ccc5010601fc2508489091a130a06bc0d711ca1df206bc0d70eea1fdc0e280bd016605f40e98259006e01f4040802900fe08e459a857b167220343d482350f2a099c1348c4b15122a845994259810601fc11c8b3681af035c408423982b22ab211bc22904622c3a07fc5e50bd2150a069c259046a15fc34b40878b4230ea01fc3b7007d01ce1148231045e2d5a01bc0d71022021c1148057018202fc05e801f0166020c03e8073010201fc3df832717ea1e7c40687a9196a0ce41928b5b16762bdc5b08b2316be08e411b80d3006e068407f841519a90c9e3df80d71022021c118822900ae02fc059808300fa01cc040802900fe200c18a87a9102a0a9c3ca823516b22db45b58af916d2085c1db84150696034c19483270a562ffa40ac0bf1029200e04382290462035c40880bf186e1ea440188158166)) (q (ReplayFast.packedGroup 6 0x3ec0178005050a0a1c1418acf15ae2b440d38079034a300406e8adf07860e8c1d284830a56339c09ac6650ed1001601c8ac7001e03ec010802700e2033c3a387eb01a203cc56f8a6d1596053c0ce813514662edc0008647000909e609c8ae30a7e085a11dc285036300b436741a597f21a2c09d8c1d0ed1068e602815d85ae08620a8c6770d6a1a540ef82d904760a6c62740e5844a2ea45364039807203945698285159e1df40cc40e592a600e405c8c5a80b714340724039804e016c01c810b84da2b3a02dc0bb00b62b5c01c8acf045229b46048ad4814f102c07d802d086210cc2168adb15c22b7425581a5069606c202dc039159e016c0848ac900ee042c00780fb005a0c8c0d180a70292057433a8279081610c4219842d0cb22b6c5708add0dae12ac0d2834b060205441ea4279807209de567802704db01c4113822915a61fac536415d814e05240848ac9034600e4567805b00ee0434085800f005e02c40ae8ae104da103c2068adb15ba126429d835484db00bc085810d014e042456481a300ee003c01c8acf00b605240588027004201c420580cf02ba2b8456f8c2301e22b4c11ec22514d9071e2c2862b0bd90576208841b15b614ec4008cf682930084013807101a20374067842715bd029e0848ac903460c8c01c8acf0216003c07d8021004e00b40388ae30292034406e80cf15be108c212842115b62b8456e85330956029c39186d517221d340a8c57704be2b42053c0dd15be1094570842115ba12ac05386750e020574272817d038e2eec565414995c6042456481a300722b3c02d8077001e08f41368c0117fa0524241849315b61dec55f8ad9075627641db8a6c829304245648077001e068c01c8acf00b609b432b87030c6e0544570852f064600e4567810b0212003c0168071172215dc12f8ad10ed20b5c0a4415184da00bc62e8adb15aa054401c8acf0a66016c0848ac900ee003c0d186570c6e0c8c086810b003200b416b82eb0ed2083c2f68ad103ba089c67e8acd15a6141c63a8c9e84db042c084841f083a10645708adb15ba12541aa423d8c022b8c0848ac903460c8c01c8acf00b601dc086810b001e03ec017802d0bda143412f8ad103be0c04136823d0af62b7413b80b10cea057c254868f0c6109de0858109005e008401380710816107c209841d07c22b8456f8adb088e1254618426d80ee003c07d86930d2219d4328815f083a10642548adb177a2b7212fc30f04a900e634f8038844314e42a085ec83630f5417f87f081572b7c07b801381e229d2007c0ab15c6003c2d9801304da02be01682168157004c136802d042a0a0456b8663002500e60168214801f004c136802d042a004c0078ae305022a2a007c01304da03ec0168039084e10c4219842d15be2b6c5708add0156087416b80ad001e2b1c2428b0717722d72007c02d002609b4055821d0212043417982ef15ae2abc00740ad876a1e5453640ab8b7200e6009826d0042009c0168071019e00e412a8ad104f22b5c42e87f68073009c1368021002600bc00c802d1ab200e4054c217014b14dc4954039805e009c01080191ab20bfc009826d01f600b4086846d02222b1c1f38ac915ba00e4295853f15b60c3c20b8802807308741998cfd0629004e136802f003200840138071159e09f4138827715ae2b4c56880130fd629b401c8d590616029427b822115990296567827d15ae09fc5718803159e09dc568827f15c6162456e857704fa2b5c01c830b15920bfc1388ad3004e004c010875515960f2c56f80af015a03ec27a84ab034a19e436b870507aa0f4c271834b18fe120c63c8ada80732b3c1388ad300e2009c13680130fd629b413e8ad700421d5456583cb15be09dc568827f15c602bc052802f005a09542c3833905821ee431783bf0b662b8408686c9158e1fbc56d4013959e09fc571842d15ba10c456d834b08662b8401083cb15be09dc568827115a609f456b80af015a02ac054826d01f600b42da824f04aa097c17f830b159a2b240ee84ab034a19cc33c80130e0a00e42728a6d09ea06c21e5c27f15c601c421387e2877f18b42c385ec854b09fc242853314e104e6209841d08322b7c56d8add01061d1a007c27915a1000e0d3805901ba053c00183bf0c861914363865f027204d42418007001e0f2c57184ad15b6103c39b87e70a560a921dfc0dd000b0efc0344003834e016406e8001000a000c01c8135159a19a45fc83030da214ac39b8adb0a7e2b8c1e5c413050230021a3cadb0a5a2b6c1a3840f07560e4c5fe86e30b7e1d4a0cfcad915b60d1c207805d01060eac06e807108560f2c57184e715962ae402f80ef0fd630cc5fb8287159e2b4456b8533033e30943f344e780e2087a1e5c42b086a01c414487eb0799088e14a84fa837f0a2460541bb8c5e2b5a0d9c223044e2b345d28ad281c318dc3b44071951229b40388adb078a2a7a06ec0dd01c22a320d8c0ed159506be0f1825f049d01c63cf8acf00e206661148a6c80e32a7c1e58adf081e01c456381b5159201dc0cc879f159e016c0d78acb01c206ec56b827d18022ff40d9407187962b7c207879f159e016c0cc81b115960384038848515c206fc0dc8ad71592202413e82d900ee30045198bfd029e29b454f81b387560f245fd8ad880e30f2c56f81b115960384207879f159e) (q (ReplayFast.packedGroup 6 0xe40168215006a023456940a780722b1c241800915c2002c00780fb005a029c27081a715ae00b40d840ab88563212053c00915c2004c564807100f62b7421584b709e501de0048ae10016004c5648039158e003c07d8021004e00b40388adf18e6109456580cf033a03c4536814f00ee120c27984b715ba01ec270407780122b840098ac9000a2b6c01c8ac7001e03ec365864f00f60ec456e8ad9096e0fe2005c021004e01c406880dd019e109456f4009805a0024567807705221b3c0048acf00ee0a4401c8ac70352001456d848500262b24088810f001e03ec0168b070cd21b440538c0500f201ec0058ad115ba0e64185852b16ea08742c582f10bd9029e01680aa80ef0024567802d00ee029c06d8ad3050a02ae05580ad8a56085a053cad7014e001456d80fb00722b1c03b8b070cd21b445fc8009159e06a424280131592043c02c800f005a30143f3800b15a20e64145852b043a181417b40a7800a2b6c07d8039158e01dc58386690da22fe40048acf0352121402c800f014e30143f38a82814f004c564811101b62b4c142821b0a5602aa03bc009159e08ec56980db05ae00e456381a9005a08641378214801302b41138ad3000a2b6c03b8ae30a66029c01c8ac70352121400780fb0156002460240ad85ae0bf456a40a7800a2b6c01c8ac701f60a0c1438ad115ae0b6409a8b0680ef089c5698039158e06a40028adb090a004c564800f01f601c4144814900ce301403b82d705b22b2c56b80f30672059c0e8406780262b24017802d00f201ec568806715b901de1138ad30512052401c8ac70352001456d8485001e03ec3658c05029e0b64536822315ad019e216858904aa05c41f34013814e019c5718013159e00e456381a100ee001456d800f01f6008401380710512052405680cf0fd603cc07b8a6d15962b7c0a7840f0fbe28cc13c8ae0815b019c5718039158e068403b800515b60164007840b085a10cc213865915ba2b8456f86d1069612140568390814f00e45638013159e029c16c8ad700ce189c57140a795a605440098acf000a2b6c0538ad70162170c11e40b195a6029c56b80db00ce2b8c01c8ac7034201dc0028adb001e03ec4038c04814f054406d806715c6004c5678039158e068403b800515b60164007802d00e20574328874f0162056c33886d30906121456882ff15c2029c12a85770b122b741a5811b07a905760028adb0042009c038840b081e033c56f80f10479054606d806715c6004c5678039158e06840028adb01f600bc0668295051e2b5c56882d906020544058815f082a12a456e85b707cd019e0098acf14f2019c066800515b6004c567853300722b1c0d080fb00e20a0c1438ad115ae077c539830105b20a94241827b15c21a24338811b02bd019e0028adb00262b3c2998039158e03ec010802700e2057403380d101ba02ac0678adf05b210942108ad715c22b74610841680cf004c5678a7900722b1c0098acf00ce0b6456b800515b610740d0800f00ee016432c86d10cae1c0c328867102ba14cc07d802f00e20ce417f85b102be15dc25484fb14da0ab464580bb15be0f9c6168adc80cf001456d841d00722b1c0d0800f00ee016432c86d10cae18dc0098acf0a6603ec519820f044e00440ee8ad307262b341d58067174a29b20aec00515b610740098acf0a6600e456381a100ee016400780fb0042009c03882d70156195c32c8c050c6e1b442428227041e2b84569801118460e4c1d98ade8157001456d8039158e03ec010802700e2034406e80cf15be10942108ae10e922b72009c02d0156004c06d81cf15a5004e0558013005a09fc1458291050a2b4456b8ad302ba02c213fc0ab015d004e0028adb0042009c038840b083a106c2078ae315c22b7c1498c230026033a055c02d01560a440d8c6630429056e01c8ac700ee068407d800f00b21944338832f02b62b2c0be81d4816300e45638077034203ec00780590ca219c462a830102fa0cbc0ea8aca81572b5c0ab800515b600e4010802700e209fc14980b10816103c05580ce816300e4002815704fe0a4c0a4852b158e068403b8adb00b2003c07d8021004e01c432b865901621ad43688bb703622c1c5708433019e02ac1d9839306962b74521833115a20bfc2c48b7484ff260407f85430bce044a13ec10f02220882002c005159e09f40cc400584fa29b400282d7005a303c3d2427d878a0064037427985b206ea0d2c039158e0084013807118a203dc56b8c3305b22b3a002c039158e016400780fb005e0014205842f0852108c2188ae115ba2b7c57181a900f6037432c8c050dca120c0d283a707560f0456c85bf064d0696002842f15c200e4563840b0352108c56f80dd001e10a456e807b00b2195c381843115c614ac2df85ae800b00640d2827915be001437d8a6c800b0014569827915be00bc0d283a308d2120c1d28039158e01c42468ae104fa053c5cb8aca84fb036c01c8ac7001e089456782210a7e043c5718ac9083e28aa002c27915be00bc0d283a5074600840138071000a03dc0df8bf713ad09e601781a5074609e42468ae084f3037401781a5074a14ac1d18469090600e4563800f01f606a42088c0500ee00245648acf021e08820d2c3c514da069456787a5005a01c4002828504f106961e28198800b00e45638059001e) (ReplayFast.packedGroup 6 0x8940028acd03c22b3a002c00d0172009c5368225042a2b3a000cad7001a02d40138a6d000a00ec567803500f201ec5688add03d2000456c83d1159a001c56f80f704562b4a003c00500f22b440f4807b15ba003405a83d1159a004c4084001806a001c00082d700222b1c0d3800d01a2009c536802b15a603dc0798adf15960eec0a78baf00d100d616b8011158e069c00680d1004e29b402b871118021a145fc803500261e9201ac011158e069c00680d1004e29b402b800500e22b7c57780f715962b4c329833b065e2b240b981cc802700340138a6d01e6004a008c00d007200d40138a6d00762b3c008860709162fa460787cd0077009c0cc403995a616b400280710d3e051201ac00500e2051a006c00d0057009c4a9400d801a2b4a009c00315950036006852b005500360138a6d001a018c54c400d802e009c536800500e200d4114822f159e2b3456a8c330dee07841748bf308160b8400687a915b200e456d803b0026087c5654039885e18c201ac01700e20a2406785b90057009c5368229045e2b3c1818acc804f00e4295806d004e011c569402780ce01b401c852b004e2b6c01a8ae3002e017c038840f076616b414980cf085a00ac56e86e306963092036c0390a56009c56d803515c6005c02f8005017203bc0788ad315be103c1d9806d159e14f41168acd15aa011454381e105c200cc05287a9068a0d6c56c839315ba2ff4071406d817602e400b826c8073005c0368acf007202e405d826c8073009c56d806d159e14c401a8ae3002e03b4565805f00e201dc2d68ad300160a2401c8adf019e2b7420783b308660d2c570839317461d4a03bc02715b601b45678531008e2b4c2e28066808f009c56d803515c6005c0768acb00be01c4005828900722b7c0678add01ba103c1d9843306962b841c984f517fa1b8c2208c7f008e2ea2036c03515c60a4c3d58ca900362b345d480ef102100d601a852d15b614bc567852b00da02e40f5821680db00d4295852d15b614bc56783c500da1f8423a4035806a019e43c8ade806b009c56d808d15a602f40138adb011a2b4c1d985bf01ba03b456583c915b200d41a38bfd15c21b8c0cf832715b9009e03380bb084610a456f8add004e2b4c03b839f174a035c56c840318fe2f1428d83b9134901de03383c503661f84567402780ce0a5c05d80cd044e08b45678acd004e0e7c32a4067802e017c002806715a6089c1168acf159a2b5402281e100660d5c1ac82c7044217b410c860b0109019e00b807101de30cc3be8ace807310b414487ea806b103c1d68bf0805703b4565840f08662b843ca84f50889009e569821703c208b45664021885e12341d4802b0f4a01c40088c328027053c3d34011950a03cc56580f715be000e56a82d705ce0b8c563800315ad003e2838526801b036456580dd15be01c45cb400b81ee06fa004c0170012018c56780c5081609b2004c01700e229d41448c22800b00bc0028adb00262b2408781110012102c20e841b082a2b8c5708add096e071c1f3400980122b84006800b0022004c564800515b600e456380190042003c5698c4715be009c565873f177e29b2013c00d001e2b4c07982ac801f00d42d6400d802200d4567800515b600e4563800f00ee009c5718533001a019c56b4077819a004401a8acf00122b840028adb00722b1c07d80a301ba036c56f8ad3034a0a24141813b15c62b44333853301c1009e0088035159e00e4563800f01f60a541478ad715a2069c16c8c3c802300d4567800915c2001456d80710906004406e80db00162b7c56980cd034a0a2414184f315c62b4429987691a3a01da008c039158e120c01a8acf00122b840098ac90042009c008819d159603b453680a7044a2b4c0658ca0814f02e40668bad02d2075a008c035159e029c56b801100cf0a1c53c40118022019c0548ae2802300e45638035159e004416b80a715ae004c5648059001e01c432886910416089c56987db06722b4417f8c1504ae0aa2008c0a715ae002457080110f21029e01c8ac7006a2b3c0048ae105b2029c0088ae3086600d413b4011814e00d4567800915c2004c564800515b600e45638059001e008429980a918022ff43458227041e2b4c00881dd188e0e4c5668adf076a312c53640a9800a2b6c01a8acf0a6616a40048ae100262b24017807900f604845688add085612dc1f3858b0a99029e0538ad3017200d4567801901c9029e01a8acf000a2b6c01c8ac700b2003c144828315c62b44299807917da1da201ac035014e0a1456980db00722b1c1488ad7034e09ba053c00915c200d41458ad105262b8c03c800f050a2b4c06d8039158e01641488ad7034e196436b8077019a03ec01680710346120c279407780262b240028adb095212dc3a68adc806b00245708013159204440878039158e003c07d802d0016029c01a8ae3014a019c10e82d7180a069c0dd4035814e01dc0028adb00722b1c07d802d006a29b41da80af0a560e5c3668bb7042a0b5c6738a8a814f01dc0048ae100262b240028adb00722b1c007802d0906029c09880a915c600d4536814f159602ac56e80ad0ead02a60098ac90222043c01680a8814f01dc0048ae10016004c5648111021e00e4563800f01f600b40538a6d01da2b2c0ce803515c60294033821d05ae28ca01ac00515b6))))) (q (q (q (ReplayFast.packedGroup 6 0x23cc470421583c2011402f82d1056a085405f829301fe0e743d641398bda03f6236846b006501ae4a0899f064a25a202ec05d17420bb416c8045175202e465480b303c2017c1688101027201aa02ec05d008a2ea405983c903c2017c16680fd04df2dfc24040fd8d6601145d4805f18962e8405980b9017632a402e8bf305c209bc07e81d183c209f430482f303a20a44651830184ce310a179c35b10090a4601983e1022214342f640fd84de2e8402e82e1008a2ea405c8ca901e202cc35983c903c2017c20180fd0942008c01981110ff20a444fb82f18ad627a2148c5710ace27aa13bc9e312ee2754448827713b909f61ce827d006509be5d0805d05c201145d480b9195202cc0f0805f04de02945bf82910066008c2504291808a2ea405c8ca904de02cc0f0805f1742017417080a516fe0b340e38793094109be02f8045175202cc05c8ca91742017417082cd038e182462241c78bce09ba0cdc4f30c6103f61f680fd03362ba202ec05d17420ad45d08045175202e465486090166017c17b81c70692040c16841c7808a2ea45d080b91952182405b80b31882078402f85ed05a204445bf8291025a11ac0e38d3f02f501765d08045175202e465480b303c2017c02e82b5014a2dfc16880e30941066e1f88b2e80bb2e840228ba9017232a430480f101a202ec05986b3189631041e483ab00be0bc407f854300ba0b44286850f06920bcc08f819a85e70fa41f683e116520fc457442f1974201145d480b91952182405981e100be14e41ce82bf05220b420cdcba1008a2ea405c8ca901e21acc62083c90bea102458f819b106a22340e189728337159c2b5822a80bb2bac03a8b2116622c945968b1b165609d402e819b0159074667f82af04be074406f831107cd08ee16b82570bea08ec2e08b010c922cc211dc2d704ae1acc5f08bf304760bbe4c9856b133d0bae1a78377158a0f82174cb9f042d01ae080806b028d0b661738ba0858311f423742a582e20a562368112846f06dc18482368523017c0218c268513117c236812c850f07144fd428182b209e2130c15904c109fe5ec85fc84f7098435185fc84f30c94354826084ef35cc38389f8837717a42f38141022501b60368291037509c62688d0884df044c1a4426d92b213444374261864a29ea0c2cc030e1217cc1b18439020e13f40c283f684bb09745a285c116a909762e285bf168d08f653085bf14bd08ee19d8b030c922c9a117c22f1096165c429422f8b3a1654424422d978612020dcc1b9131222a40e18844845729145b988ba84531e2c113c48f044b31b43db403b887a00ea101c4c7040506f61eb81bc83bb00b40ee422384c62f6a10ec2b5092d083e02f8a24841718442c141eb85821f3a0f4c5ef1921077e26883f483bb00643eb40c789a6031a0ebc50919f1074625c8b04839f0d341ab848080e312dc03841cd809e2f720e3c30b016e02e441c86d902061dd20dfc4b70d1d06ee2f189be837306e40e281cb10f506e640d882c81ab072406a41b3864a06820d8c5f1054634f20d4c36116c506962298b8c8347072c68941a185660b720cfc6051a820af41998c9480f317cc03c4199863e27f20c5c4d5023218f43e2417388be3494617416589da05920afc3210112135c5c9825c82bb16cc638415b8c0a203a0a8c50d0a2209520a7c1590636070c19283af192e29ea0a4c5eb08c2118c5cc800f08fa0b4a0a2c2b5101504e60118032826b184c1598732826313ac232858080af016402b8152824f1094202412188be0f6c1de848082370ddc294410f821e216c18b8858821f0c7418c886882170c8418d88c8820f17cc3ad40fd87da2ca200dc01b005a04b207bc125023e0d22077c6130c9503b64a481cb12850396027804b0329038e083868281c3148462b8509194d037615a88050ac9036e34c80d98402149a06bc2010f31034e0818174813b012404e40bd88da11ac5cc40b1864a2df43208340800b00142ac80b10ad2157452340b18ab2293c28c85590aa502be018824d04a60a3c13040ad8986107431c40ab805a0064103406f808a01ba054c61306363162053c6990a4901ee092807a8147049437f4095997e1492046c383090102162828d7c80fb0e84683407b83fe1bfa03cc4d50232049a03bc4f10e6901c60dc844880db178c2f582f680d31eac2c740678192085a023ca5914b6062a01dc4c90b320f3c1f98c108073092c66c8c56806b006408f8a22804f00cc28a824b004d00ae0958d250dfd009e1ed8592804307fc09582d28027323c26a84d1140d004605a8be501ea0f44202400d9ada358c50340098802101c075809a800f16842d5850301a5001621b8551089a272a001c07d012a23f2000c00d017602e4059810b00122b2c000800d0166009c5368071000a2b5c139836715a62b7c0018006801300340798ad3000209cc56b8271159e12243fb400180122b4c0138a6d044a2b3c0048ad30002009c536801101f90026000800d017602e405980f715be042c0048adb004e29b4208841315c22b8c29f80208013009c207841d08362b7c571800915c100460f0800d0172009c53682170f4a003405c807101ee04e456f8ae3081e14fc56d4001800200ec56780058cc6009c5368beb07d500060138a6d153200145698001000f009c3628a6c800b00040138a6d0456) (ReplayFast.packedGroup 6 0xb721d4c45d07050e9e30083490bd90196240806508c611841d2c1ff03f200ca114c4eb04510e8e30085b30c610e6627780ce842b08540ca41a1864a072c5ec81a084131d14360873b0d5625244da896b04122452128c5b304a10e5e11a8a96872b20fc0c840c7818e250c18e88c487272a940c8439181860bea1c6c01b05a509be0ba80d301561bfa02fc05f04dd04e602f813881fb017c07e41c780be071a148c05f0521073602f81cc8293017c0a4403980be00e206bc05f01ad029e02f80a6817b017c05e40db80be036a071c05f01c50d2602f83488707017c2bc40f780be03da06ec05f01b9000e02f800286d3017c3d4436780be0f42005c05f00150c4602f831086c7017c3e8435b80be1a621acc05f190d0d5602f88fc869b017c3d8421d80be08721a5c05f11cd0d1e02f871a828b017c0a2434580be1eb21a0c05f0f390cf602f8798857f017c15f433b80be111a19cc05f07190ac602f82b08663017c66c432f80be2e62193c05f1739033e02f80ce8067017c019431580be2dfa185c05f17110c26289897c86070bf441d43018b6617220d2c4db0349063e0c788710642232a114c60304510ba626a84cd11050b7e14f875c852f0b945bd423398ce12fa104c32516fa0cf41198297053e336c46841a79962174462c416f8a06177a076c09904d1031e18c83171195009e161824b061900160b782e9000a009c063850501da119415b8cc8818f001430789c71392155c4e040278c1e031a002c0050a0e009c174849f08ca13ac098877909750016174800509d605be013849e800b001430085b3041218c2099c05f01fa19ec019402785d20c04307802713920c0c307883305d205bc30b85d90b9a185430c81e90c7e069c30286030c02245c4d789c10266083416f43038c1e26ec30782e908be05bc240836101da173430a85d50dfe07d428e87170e822f5c4e4402780be0ba422f816f198a03b4013850711de356466484a4804f03b4174845f198a05bc2408027069e327427584a4804f017c1c58b8302e2009a180c02b01d9069e076805f08be120466281a711de0e1c6a58d59006617b40b8835c82df05bc25242ed80be31320b7c2e901da00ac02f876302de13ac6788c9d0c06331422f82b70af233b43c580330d1a07bc69f4209841225bc10482db8ae225b2104c2ed01da0adc1748623041214342f6846508be127a104c05f0c46082417680ed101a0adc1748a490a0e29740fe82050271082617680ed06660c8c2ec85cd0c32246c4e582a3067a1af435282db0412083402d89c485db183c4e3857113910a9e03d82a685d318444d886110ae226ca076c61312860ba430980ed104d0ba6309894b129a173430c82a30bb50b865ef84fc854f017c5498369048603f2149c50d18dd0856484819682ff017c09287ae820303cc5e540c58202051a061c7c9028d02d62eb86c280f3080466b406585260b4a031c12905263262030c45900f1017e03080b5018a0a9c02f406180c208543fe856b1025017e1748065018602d4031805f02fe07640e58a8e842b018c02f80c5016a0ab4170406180ca0a8c031805f018a02d4156807305d208540618061059a052c0ec8a8e85d30ba43b5856b0ee50ba610a82e905fa1dcc301806300c20ad417d832305da080468f855f0ed90bb617487730bde05fc3f98767098a1844032875f010e1dc2174c76500ca0854031806100be1dcc17e8b8d056a2a7430287450ec20bec3608317064610fc19e875f052e0b86100807285b304a425042938bd6120213ec09904d509d615b854e84bb04a46678480842b031405a806300be0ab438c40658f761ef42ab87b50c02019403185631a0e1eca101c375090103fe18c831b10c100962f485e50bd6152401280fe80a7014c63441d18b1a164c1478bd4834f0e0455a419d8a16078429140c78ade29345e98a56815b02b42b584a30aea26f2056c0ad0ada272a056c567094501be02c806e80eb315c63a405d8ae226b202cc045079201645d08ba9017232a416582cd078a312c304805d025e0bdc66f8c430d66099c60c833316e901660f08059008a0ba202cc21503c20f246258059086a0b1c5f98c4100ba011402f80751ac23234187828b1766055c13e82d70c122ea435980b70176074420181a70bea150c6218c750a1e095c47e8311015a18c426c84f3093a22240ce865b0dce031c1018899114222c445b888f04770f3c69042038bde0c7c62c874b0ea2174437a870f095e27e42be40ad976617d462186090a86143c18881e111fa31d421a840303ea27846a9863109b213cc24e8277015a322421e88ad131a281c6b4831f00f1069e29b80a505222dfc25040ad90ae28545278a57015a22ea0cec4350b8a09742df8b130c922c0203acba1042a078462582c7008a017c1098ba90d6602cc03a82910a0a0544180413b85360a8c48640f18be217cc50540c7905e25e44cd898312ea21f408c83cf040502b608c80c680b301d40228ba901e203440598ba105ae1acc625821503c20f241638bf3188214ac02e83ab00be120c1d082910a0a14dc1a48c4300b203ec0ce813b0cd21b440568b15072a2c5a056c257008a2ea40788ba105ae1acc625812f0c9208ec57f4075808a2ea405981e10792017c13784a080b301645a68af316aa2d2c5a88b4500ea09d40d380ac8523)) (q (ReplayFast.packedGroup 6 0x2494390861f18b21cec34e85fb05d61c9445e41a7802a031c0d5800507d214841048361099a069a174cd1f0159063e2ba81ab031e001401185ef05d21c8439d857105d72e1c48c42d785ae0c5c18e88c685af233418c8944857f11a41974209802a24544d18209170d0a96309860f12c906ae0d589c70b3623520d5c5950b42234a0c5c5711231041e15983068047008c0c5810703560dec3028017056a07f410283150bda1424054848083570dec04a4107820e062c011801705be0ad40fe820505ad041e011818b020e06ac16f425b8a3e096a14acb950082065a134c3710a4103a6134826501d2027210dccad0601013630283331a7e32b40264105820a04b20c5c1070941045e2af8a0c820f008c0838117093a0b7a08bc45d0a0a1f62083c023002e0cc41f58107056a0804118814508d20a940a0818b059a0bfc089815705d60c8c19982f7022e07a62af82be822f0fac14a81e904361ac408b857f18b2174c2fb83050ae22582175c0170046041c198823108d2050415a81fd040205140c582cd0226055c15282ff0a3e00bc1f582050c0a0bec65682170f5634fc05c80c918f6076426c84eb0d1e05dc0c3809f080210d417583d305ef0c7418b8571118d0bae31988f108b212bc37c8c810bee0afe1dc82f6820f129c011801707da0dfc083814106b6148a083c017094e0cc40118a5d05fe0fb41bf811b076e0fac083832306660d3410d82950ae22e1214acb7703d1086e2af8288820f005c25383310046297417f83ed06fe0db415f836102360edc1f586050bde1ab417d8cad0a4634fc2f3850b06b60d34169821b0f56045408180cd050a31ec1758caf04ca13642bf810f052a316408387090bee280c14484f887db14a40114331894e181401180170a0a0e843c98d0704220cc40a28bc487d715c41eac55f132d0ede2af83b714a216644f743d387a617344e889ce87a717bc62c875110be174437e84af0af90f461c08520879716842cf88dc878725d42d388cc877316542d08902876f16542cf89ec875b0eb450284cf13a50eb62668d7a874b15c42ba89c7129608d446a439f82062f021bcc55f1209025600b8525012a0676284819c86c7124c1e64301842e0a1413242ff8ae2157c50684cd14790bde528859b12090b7e2ba854b0abe270a02cc0590a490b5e18a87f8835714143048017178a0e1c1b98d430355035e05480d682ab24cc00b85210bce17840aa42bd8c1e1c846558d48854b141c3c94069995a01a214cc01706620d6c29042958dd21c8423b88d8851320640e181c91085096e23c85ec831717a42f0818a84630cbc2848144833b142c054418b85f20bdc0ce87e8821f043c0c5831b0642230a110c45d0935059623281648407117c1de41eb862a17b20d5c31506c5016602c83cc834720fc4dc40a9825602a20c5c31f021d061e0bf819682bf179c29c849a82ab07342404153873e151a097c60f18b1008e2b5802281bb169c0af40a9824600ca026c2bd01520c3a011c023009902a641f82fa812f0ccc55140238aaa15c404b80ad015212745048993099a02b41d0884b056a17bc00b8c19004604bc0a982d301ba07e40ff8317052200cc4ae81670375054e15a8017024a03dc1da821112390376525860f10960ad416980dd0ba207e40ff8291006606ec635815702d213645168729034504be525860f11fe1c7467540dd839613345618c5909b21c7463583a4815315c404b8a1b01ba2e344ae87430e8a19b438786c11326212c15a8017062e072c39e8343182628b411888ff02aa054c08a812f05a602a408bc169052903766a0815702d611cc51640a983fe07e40f54097809a02a415e80170ae222c40568a491326212c04b8a09066634fc6a0815701ba045c08a86ff03c6061c63a83150406196a0c3c02100561c7413785450745045e0e4831f150219fc340866b0d7e0554118834281bb35040ab8d3f03920c7c26887ff057a0bfc2f782d7002e2cfc0f481870d8219bc08a811706860cfc60986ff05320a8411888ff03c607fc0a98221062a04bc52580dd054a183c51681ab16e1025e0e4831f09a20af400b818b0232096c50d84fd17ce008c1d0843509b231ac1448333074634fc38e865b048600cc1bc809708110a26122860f0602292a0f5c0fd01b902a602683b7149202b405480170ae20ad40f5871d0cb60b7c24e802106ea0eb403282890246037216fc3b9015907ae05683b70ae2257418d861309a2183450d849d077106966358348824307ac40740a9815a01341dc8121078617bc1df81a513ca02a42ab86870b3e263c45782df11f502a64ae88b111fe291c2d385f701510f0e11083b88243277c26884c506ea048444f43bf80b62a5414941a5893a0dd409083bf0aae263c4578a29142e07240d243bf91620eb64ae8a1b075a28b2110c017056a0084524805b1832084418a8220877318ec1dc8a4918320e8425043bb912a135445243b9877229241db857112ba0efc51c83bb14590efe302822f0316286c27583a108ca089c24d43bb850e212a1dcc04d076e15c44ae8b850c26091408c884a876f15c445843b581c634a21d9c46707050ec6081812c80130f6400442e985d2220417484d113550ebe1ee858c860f08d4183425383de094a023c089008d0c1e1e7845b02b20c1c25943ad82b211ca16ec4870bba) (q (ReplayFast.packedGroup 6 0x99c2c586b8857f33244be82be8653143412e431183fa141412ec8eb076600ca02bcb0900ae0972013c02700290c2e4e589a9087a26da183c20101590a5e1ff808283470a5c0d140838b1e164404182ec860b014408242ff809e2ec42f681cd0a12081a178c7c70f821e843c0877706521f0a060c02f003a04b2059c44b016608ba02bc47f06de015a059c0b301821142167c23511d105be55984570be617fc159816e83b70b3c168804f03b507ee29c82f883171dbc100818b05a903ae53b82ce813729fc155838111de329c025805f03f6026c05d80eb07ce2f2216ec2dd12e2132c43942ef84fa03b414180de8233046438642dd89ae132443a41178a0a045a16bc0b904bd0b161c0870c81b72c2c10080db0e1623bc1c3834485870b0c121827386260964069422f845e0cbc139405780ae0b42160c04f07fd014e1588052857b141403f427b838609ea063c76f018e0b3a080c27d020203b2158c25d16120dcc0d542a786e60d12152cbeb17663232029c7970252014c12e42a189e20e620cec61d0556067453f427b90fa072c45540db8eb2036c29385e90041035e5858933121614a41c380d6831f063c420882b130d015e2f5805682bf17840af41a1862e068213ac31704f509ce11782b083030604031cb0900c509a65848306848b0d4416041dd805e0772117c50904d103c62f780f08023024c008421d856a1a5a0f5c5e7043900e6040803881630c5c05841df8b4e077a0a4c65d0291036e58580da83d3358418841ab868e0bda0c7c877102e072c452418b80a231220c0cb09068104d6028838e812b180404a412f86fa0dac3ac8305067a11f419c411986ea129204ac34903d5016665b84650705015e15c80a9011a0d12002c11900460bf403c8057025e008c17e8119000a005c2b882d7056e1e0c41d8bc11b020d1c08f816b06b601641f5831d06f10166134836d012a0e7402c835e825f15c43934119823215c41bf41198aaa15c411781190ad60dc45c387390de209cc6bf86a100ae005c516812f12ba04d40c0834c825f0c5c1774119800a015c2b88b870e7604bc01183a1004a005c09a8119069904d618f82ee825f15ac30383a1004617ec2f7895d06320c6c47f834d093a282409a812f145904d601286070dd21fd422c8115026a0b4c27f81f91aed060600a8275054e0c8c26c82dc8233005403d82fd0dde0b440fc8118825f13ac180411981ee0ed202cc5051b120f8c02c842d0a8d045e3008138816b01f46ba89cc80af15c40028023016a1274198811900ae02d400280170252045c32d871d06ea019208bc00500ae02d408c8129093a09cc19583710c1e316448884c505e20dd438681168233005c02b80b5000a0dec031c12900c61204102818e816b015c0028023002e02d41dc855506fe0cac2fd860f06e213345c3811918b21c742b580990b96115422b845904e628b430383a1112600942f6838301ee07fc16941198656183c1bf85fb0cb61c4c17841178ad628b205ac057000a045c65183ad016a264400a82a518b20a9400280230bde173c2fd8331127a22fc487818b1399045e16281170bf6183c05a82ff18b10256088832f00bb00c41ab830a80af015c02e800506f602540fe8205002e0c540d541178abe294202ec057016a008c15e805d10ca04bc45b405d80ae02d4011805d125e248449e88230c1e046412240b5800a02d41db81e90402046a05acca31322237a02ec5fb057a017408b838d170e046462c80b50e7501762fd82bd00ae0014651899105422e1c02e8c590e7628442eb86e903010a862fd805d10a5015e1bf832b0c1e17ec1a68057000a0eac1b884d1170e0bbc62c87430e8a12742b585990e1e1b0415082738ad6286a117c56b1095015e00283ab004617bc15e81d505fa15541b882ef06fe0cac1a681c9170e17ec3078be30bb61cec3a18c5904e60cb4250867d195619b4387822f07421b7c02b8be709fa2d2420d8c28877315ac5044085840a02121b8c56b14710cae2b58a4a85431fec3ff8a3906e207244fc833f0686137c26e832b05421b821d2c4b50bd90e362af884e869b15ac45842bd800a22241c6834d1946158c15e438d869a155c1c684cd09aa229a1c6ca0309a2225a162c02305890dfe011856b12690dc651c87dd11610d361a6889909a228121a6c4cd09aa22aa198c5f90bf624a2162c55f127105b61d0890b0a0a33a403e4163937232340b1823f019d04fe17e807882270b14234813f02da044a104c5f7041106ae0d58480846f08dc0db87a305a10c1e094825d05a20c161be836b06890c060b284650e5a34da17bc2cf05aa04941a242eb82fe0d1416842e9859e0b44055849085bf0ae41c642db8e2a2ada03ec60700f90af644a83bb1401001600282de841317e42fd89268357048c0aa418b8b52320a097c5fb025d01762f78bd7057a1cea002c005132202b2002c05d0046005c05680050252062c47782fd068d063e0fe83148317005c1a08bc4800b01742ba80ad031e00142b889a709ae2212002c5750412062c2fd81ab000a3162104c57111aa0c84442418b8aea008c0c541a7834e223c26488a0834f135c26589da831f14141e840c786e60ae4054403f807e1f4a02ec0ad1322031c2ba805c818f02b42828575031e0ba40fa82db004600541d28015018e06ac00285ef034e) (ReplayFast.packedGroup 6 0x3ae283814c814304541018013021e0df4050898d12fe251c4bd85f3198e2aca050c0a1040603ac00982a9021e03bc1c188ba84070014283814d0412043c444820307d60aa462c861314ce0e041a1420384120d7c1e1835f17ae1ce43a286a10d82053c609843f071e169c10141bd81120bf40de8784840707241b241bd8aaa011e1548cc50246080c00283b713e6068413d8047037a0cbc0ce4047822a02840238d27049a0a7c5324203998a080c0fe8a5c8313001449f899d031222e20aac2990ef1022625085550f0a12941bd8123011205540ce40898f0a0bf4252837b022a028462b808885bb0e1444d41b3875a233a0a7c8cd118e24142fe88be81130aa400283b71a8e043c1a682dd034e053c1518afd14ca022426481b28113228c04489dc820f03fc083437186e225a44a08a15056617cc0f84371876a233c4cc894706e226721dac9f300260aa415183af072f2994106438385520a8c1be888901de0eba1c0c2a314cd0d7e2af83ca83ef218414d81f684eb24c451f827512b10d0e14d88c686530014130c9990ab6267a106c005076e27cc02a822b03920e040cc414d87b60e6452e40ef86fa035450a806b12d229142f9814c81ab0df4151820d039203541a1835f087a1aec2f980ef129d083647c8931147e08344f141f790de219c1cb88b88313259c51a838314a503761a88189132a233c43f89770be207dc06e829d133d0626698832906a2043c0c485f10c3e015431f86b10392098443785fd10cd0ebe44d886f10ce17cc63043ad9182241c4648861070623d21c7c8f707a210fa106c20d01122bd21c2c9ff1246283c4a8838382b209d214bc0ab052d0dfe1e7855b13e10df61d688e30b3e24321b8c29d000d017e0fe820500be0dec252436f949e24041be899512be0dbc49b41c39166293c480837d109a070c14f8b40863f0c7c43f831b128d0d361a68836851324041c2837e803f0b3c1b884c7125a255400f8984825f3314386812f0949046622f8119198a329405441b9837216ac14440a3839221b2041c80d0dfe028c08f817f004e092c313808286432d942cb8bce810f0c840438382803f23d400f8a34859f2544491897b11d22854167836e83e325a4486806b148a07c452b4385870a265213dc38f119d06ce0878055010e1d2c1d786a10365093608783b500aa093413d43d192ae262c192892e877b17cc1678a62877717c45c041859a4e21fc4bb898d12f606144b7410792c622d450f8a31127627c4083890684c3258c45a8a3104c224ea1c2c95f064a24da105c385021e27ac526895f116628bc1be8159079e082a01bc995149a257c49b803712010df61be8a4c877327ac4af8a4f1476184c668418993d6257c4598937147628bc480808903110e662c9858d0b6e326a1b2c863064a21aa18bccdd06010b864f5884d126e28ec4af8a4f087a0c940e5831705c10d1e4fb8347142a0d9451b4281863e0e642f8828087330c7c1da8721073234ea116c45d093a08b202ac31916f2015403541b788ca13ac3b183bd0f4606dc38f8c7a871f23041c788f8829b184c1384001800229bc0a68ae485bb0c84467887f122625dc4bf894705ba2614083899c8367070c0d9404783aa349c19080468367219c44e81b310dd069e52b89f71282288448688bb034e28dc0838968850326540c78280876f184c3078966850328bc459895f050224da1dac847103a0ebc13840b1846a02c21d9c82910ae20844128831003e21521b5c36b13290e064ac832512610c7e18f831710dd0dce1b98a18808f011c467424d849a021e043838116f106864b48857133e250451081a1148909361d98054833709345e68a9b019203340cd43b387320eba02ac61f16f21b0402a88c9064a2302023c87f12ee0e34023414f919e232441088c110c2053c47a436b86d628ea1d7c829064a20921c0c38110410eb62d385a113ed052e0a58b0d1522053458e437386e602a21d5c2a71abd0bb6041808105da0ebc0194203840602a210ec2ed0066236c2c685930b6e09320cfc19f1a8205c410e4229893a08a20b1c01102c50026406812b001202a21ccc1cb038622b21c7c8c910420684476436b909a24dc4af81a1143907160e2838d039622b2190c32106d6233a069cd2d070e034a1b5c32106d50e3641881c510fd0e1e064824f04b101860308906870708ac5bc4381838621821bfca4f010e26521b7c29f152d0ca6194890d0b3a240218cc31906dd0a9e1c382a686fb257c11a890086db0db44a740fd95ce03f425e4379842a027c18ec0b702f50c6618c831d128d0dc650a84c7146d0dbe4648317119d0db64bb891f11c62c444fa42cf94260b3c4a84347933e0c5c4b440af8a2602bc1a3436b863e21821afca07142a10f44ea418982b20622185c43b06150c86190831d10fd07160e281c313190d36448894f123e27740a78976868b0adc1a280af069900261b7800886af2a945c7830e84070f7410143518c22184c4aa434d8bd20d141a3c3d90b25018645a8851141e28c419080608683057c12e43319176285451b896910ae0a1c52243298b42169452742eb85ee07e40ff82ea855730fc194410b88ba048c5d882ff0556081a07fc0ff021621ba0fdc2b5020a076c0fd403f866200fa19ec5730ac2295219cc45d183d0cc623f8a18865b04ac1d4432b87fa)))) (q (q (ReplayFast.packedGroup 6 0x1e0a02ac01d001a1bfc00682a5014201540f1805b056e01d469640a1801a0a9430082b70a0a07f42f6805b1a5a0e1c5c540798e16155203ac38704dd015e2f98a69142627fc1bf8a1480ab0adc189825904dd00e61e680ac805b0cf4398401d801a0bf45da801d004b08042aa401d801a0bf45da82b7107609cc0f1804f07fe034c283801d020a05242f6401d801a0bf45da883b056e09cc02783ff03c6034c00e82a901b601d401c8103061e18b430d8cf501762ea438c401d83c6013c406837300e9003600e800d005a029c12483d7026232dc17e805705d606ac0788005059e00941b7405381ca288a01ac169006900c62db85b5019d0076006802d00a6007402a803080bb07e40ff82c7027100c6029801d00f2017200ec02d001a239417e82eb006200bc00e807f826618941764079827e014e006802d00a601e4275816500aa0e8c3ea829280f3014c03c84a1001a00b4300812902e604ba03cc02d00a61804031c01f09410156301824909d60c5a029c555005a0bf4029800d11ca06ac250860309d60c041cd84a6806f159c52b4029857e0b4a012c56712d2250415981f0803f06041588063058e096a006c07f0afe00b400282fd003e180403c8025005203c4472800d00ba00dc04c82eb005e060c23380a1042900de19083b3006e02bc3c381cb00a902be2b38a4480bb001402e40a185960bba014c02d00f20bf46518cb901410096016801f00f2180403f80050afe0bf44f0869b015e03c4472802505ee0bac41e82a905120d1c0588029128d02c62b382e080bb06842b3836a804b143c02e85ed004a0e7405640af805a007c03c82fd11ca02860d584a1006202d4253407985fa014c0948b090b460bac0e78024803f007c2aa405785fa015a00fc02d00fe00142bf82fd056201e400f82cf13e60ecc2f9832900aa072c020c041148901fe053807f0aaa00b405380af11ca180c17e8507064e01e40d580a103a200c4017801d02a902be30182fd00a604a419c8b090b460bac1c981cf069e17a411086250b19029e01680a381461282050c0a1015e06aa051c2fd04d2129204dcc19008f001402340618ab60182023c331034e159c02388b2810b04d422182d2808f28ec5178a0b050e2132020c55b147d00b60168b85008e028c4a089691176267c522809b02ae05643b18a36805b028c0168085014600b4023804100fe0c841db831f036203fc044c49d015902162b3899480ff14342d980890de500b6051804100fe00b4651857312dd00b605180b100fe26742ca887f0f7e0edc18f8041008e25dc4c6843d01aa06144bd80b502da02142f9802d03fa233c0d480a681ab028c03f87bf0162010428280470c060eac06c80d501af0a74467407f814602c4020804701ae01fc08a80ee80ff141430e86eb059601fa06bc0a301620104023860313220a8c07780d58552349c4f083b70a0a0c7c22e807f04a60ae405a844b06162dbc53587210c3e1d4439586b10dba15cc2e3836d1392221c46b89b70af6077a058c1890081028e0c58040811316cc5d98c7c8083010403985548027004c1148d3080e70454035c20101ad0106020800500d624344a08969133e08ac52b829b016101ae020800500e6011c020800505520a8c07781f704520bf469883968083043c051804100d629544a08969133e08ac13f4041814601cc0518047008204c40d9829d1a62041c06a8089075d03560518047008204c40d9829d06a234c408380c705010106051804100e7156c4cc404181460a8c02381071a4e03741d782a9021e180c044846514fa03544f3804100e5022604480eb06a207242f9805481bb028c0238229018e0374044410786fa168409881b2814715c41ea810f014624e445f8865125e17dc14d8cfa814717ec5eb87390e8a1a84360814f071e10fc60983250145031e283865d0756315a023c107008e06640638991034e0c6c45d85671165031e0cc80c70026011c10180f103120edc19081b10c3e1b040b7899f00d608ac19f416f876e03c400981bd01fe25ec4ca891302de25fa07fc0f100260a8c1d7875d01fd080e0838991008d03fe498898d140e17cc07f40c783320c7c0cc8107018e011c0c48321076e080c2f88209117629144cf806b04e1082608381990ace080e063836a836321bc4ac826d12d2257c4a381c9036106f64ce88b901fe24fa0d3c9690ace257a0ccc047031700140c4c50d0b66163c5d9805a82df14041598660829b24344b488bb14ae267c51b823502b20a6c59e4107820e053415482fd03aa068413d83b3053a07145a14029919e267414e8028829b0014083c3bf008f041c0238555022b0bf40c54107808e031c2aa40db843229dc60b40c79616036c10082fd018d03fe192819881d70b744bd40a184022972044c08912b1026e0e482788113263451388ad02b209d2023c5550112011c05081f5058e0b2c10280eb000a0dc4162809a81d719741a240a18bd2148a023c089014207d416380eb000a011c1b840eb8142022415d82b90bd20e641b385208143022452e8047000a028408a80ef01d5028617e82d4808f17ac05089a1054e1c34164804681430014693818901fe069c2ad8106811315540de808905fa02843c240eb800a0edc4c68913133225fc4a3897b02de2672050c203014203ac13080ef80260b3c0fb85f30419) (ReplayFast.packedGroup 6 0x804044402980260034007802b00360024302802900fe011a015c009056a004c007800d040a005c188401b8012181415a82bd08ba00ac61740138012006c007800d002600fe30280288027006c006800f0026009601280ac8053119427582250c6900961d0809a80370024006800f056a3394288818300aa1e6a009c00d00120ad400782bd0a0a18143cd83051789003e009800f195202fc0f0800d00121a9c3d58c7b09d6181406481770aaa0ad41188145028230ac0dd400f804a004c00782df0435003e2aa8009004a004c00686050f36030400d800f042e1fa43d580b918f634e4275868f00c210146538377174d0096009800d00120ad467281ed042e02fc012802900d60222014c009001a0ad467281ed08ba00a4621802b825601d2014c009001a0ad46728509015201c2012c009056a003467281ed042e02fc3cd875902560d6c0444013805600942aa802b007e00a40048013056a129c294811b00a20ec400d804f01d20a34141825e809f006c3c78265013a0a3416b403f80be00ae009800d0012181415a803f009e0b3417a82f9046e123c24581410926076c1fd8c2f05fe127408580c7005500fe2aa80290012004c00682b5007e129c03c888b023606da03cc013005200fc253811b00c315fc46f800500c20cc201fc00d00120ad46728229024604ac24e819d06b6075c015cce105e202cc01f40298026155400680090c0a031c007401380120ad403c855500120aa4040800d0c0a0ad4014802b03aa129c046846509d6089c17d86af0646189c1e28005002627cc1db8a8f071a08ac04381b907790236004879b001a005c15a823101420512014c65d005102060408009001a0ad404640a18c0a06ec0a08177066e0bea046c70b01110206006845d00120ad4672879b03ce01c41038075811a145a038c00d08ba002415a8ce50a3e1202007c507060a003a006c00d0941017e035855480ab005c054400d801200340958123056a11ec02f8ca500a9017e2aa8009056a1814006847b0bda04ac0918037802e0d6a006c009001a34fc01b4055802e025201bc037094211e402a801700c9015601b85e700e21294250845f08c605e400481d5001a0aa402a8ca318de008c0a685670386265202ac0370942117c00680710526017c004846302f2015202fc4a100be1e6a038c79b0942155402fc01700bd01b62f382b5024201b410b40558552008c693820b0ace053201dc337027a0bea01bc4a109020024302803717d2129402a82b50bda13fc006836106ea0f1c01d850d014a1e6c0fa82d105c6196c31884d900e2008c18f83b707760c7c0ea818f149e08f41dc4071800a349a01dc605056a085c3d587e90172032406682850c6231dc279826702e60b4a01bc481001218143cd81f5094a015415a85ed06c20d4c61c8375078201d428680710a8e0f842dd8081055a02dc3128233006e001418f40378afe196c0118d27007617c416d8036810307540118a8f031e159c11540758aaa015625084a506f61202006c00d00120ad416981ff03c602040508009056a00341698075066618145f081a305f635040ab804d048e07fc0fa870b044602041d380a502e2172426c84a1090201541b080a3804600ec01b87890ace12c44fb403b8076293203ac00d00120ad416981e30e16181403a828d04aa2dd43f686310192033417d84f318da030c0a3835d005e2f4408c84a080eb002415a800d05a6078c0ff808100ea028618a84a080eb003400482b50c0a17b4120815100f1016e326811c801b002430282b5001a01341998d41107e0bec157802d8a1a0e941d1400d801a00ae41e879a801b2a540048605056a00342f3879b03c6326c5e680c90721003654a8605178e17b40f782fb0336162c63684c080130024006802b056e203437782fd005a080403a82ea805b003401582b7005a1bbc02d82fd023e0024301880d05fe179c193801518de1552016c02d00560034406800900b6090c15b817f12fa142403ac1830aa900ae0048603001a0adc015846509d601d41898171056e203417e8aa5176a20ec24d8c5f039900ae00682b7005601d6006805b056e0d5c03a824317660024301880d05fa2ed410081ff01c61554053863507620c3c317877f015900a6283802880ff14342d986f280eb0024301800d056e2034016831305fa2ed441d804f04e6040c1d8845f05fd00b60048603001a0bf415b880d176a20ec02781e301c60ffc2f682ff0a0e0e7a015c2730605002600682b7001200ac377854f02d60794072862901f900ae250802b00ea07e4016800d05fa20ec0538554805700b400682b700560bf4174402b801a00240168075056e00ac0b983ff0c460c32016c075040201fc0028009001a0adc5e0880d02e208140fe8117053200b203fc00d00ea08140fe8009101a0adc05e85070bda01fc3108cf080e704ec4cf813b01ad00260518008803b27dc5278a57146e08ec50a4009801a016c00e80af0012003415b805b014209ca00ec55500130074039800d056e016c139878303c6034c00484a080e316e40a94055861e18c40388545024e13ca00ec00d00b6015400e80af85861284053c2b7101a0084091809480b70c0c006403b943a28bc51d84db13d628745278a2f007628ea02ac01d001a0adc02a827300b6028616080758f06003202dc00d0142)) (q (ReplayFast.packedGroup 6 0x4941d38011020209f4076800f03260a0c15680590639004608f82b503f205fc1b482f31481003e04c810104fa03b40c98283191634543c684b9048900360038001001602640048605056a1e6c38587cb032a07e40d681d90172004407988930222336c01680de801700040048005056a002c0c1800f0026049407b817f074e084400b82310019005e0048005042207cc12886f28027002c007800500120ad40c18001000e18145f0879b0462006c0098465049213ac0b28059194a083c1b386350e5e0b940ec863101ea0072009c605042a008c02583370286004a005c00900020ad4302801700020b6400480010c0a0ad43cd8395001602ac10a802300960cdc009cc4305f5002e00080090c0a018a003c00111ca002c00380010026047c09480250002001c00582d90027002400280010c0a2f843cd805d03fe0d2428681dc80170004472800b000a000400980f70012001c4c882b5030605fc108800c8027002c0048001056a0014003879b03fe07e412e86050026060c0198469028218d427781bb02c2264404284a7091a00641e686b318820d2a00ccb970eea113a009c129003e008411683a8801700040058b090941002e2508007002607e40ff820103ea002400280010c0a0ad440f812900ca025418a836106a60e2c2f687e50a1a35541e081570016151c171863109b2028a005c007002608040028009056a18140ff81f9062a0004094806506a60e2c1e480950fca03ec238825702fa16e42dd80a5019e03440488775043e00a2003c0090002181415a8007006a002c00c8025800200140048605056a0164232888b049213ac092871f18f618d41728be08033002400082b50c0a001c00bc4a10017326400f8172800f005c0058007001f002400280010c0a0ad400c811f08d2003c3cd40078012001415a800b030618140008007004a03dc0bf8211001a084415a81830c0a0cbc03e83890a4d009600080250f35007629d8038801b1bb4056400b8012000415a86050942001e0948c99003e02ac01240058012000430282b5003a002c002880d0666350469f804d02ce32b411882f505f608fc11182cd032e032c60d85bd0b9100162aa8001001a0074004808f000a047c0034005801a0004004801d0402181400581f5056a00c4017802b1aaa044408481690bda147c070818d000900be0648ca9005d00c6006808f045d00be302803a801b00342aa402382f63552006c01d00120004006811f002e001e16681fd0402181415a823105fe056c0338030800b0014154807302962144410882910ae001c42a400d8002002400e82010016237c15481fd0c0a007c15a8d8100a600340b08109005e077414a83e50afe1b6c01b809f01ce02e465482fb0646008c18c807300ae052c5cd8830806f1b6c2bf88df055218140cb81c103b202e465482fb0646008c18c807300ae2e6c020899f026e25da018c0c500d900360128c630019002e00e80090002181415a800b101a0ccc6a083351a7e01341258167195a0c241b4823105f60d540bf8339044601140cb81d9094e03d41b1402d8c0a0ad401687cb013208540ca8161022207642f68be501e603d4195878c805b239430280ab042a024c0258c43052e189c01882fb036a0642015c6b3172a065a014c1d3047200f402d808a80170004004801d00161552012c053042a012c1bc400b8c0a0ad46c0820103fa141c00580690bda047c08682fb02220cdc6aa401d8aaa002400082b505a6049408f80370a45004e0048001056a3264250400f8ff230ba006c35b0271002e32e821c8003003c0048d3f101a3504199800d0c0a0ad40008103002600b4196819f025a0b34024800b05160b9c157801d02ea222c275815e803b02dc156826a8017000400780091a82040c00682b5101a004c196812d00a20124021819f059a181419982fb192606d4445846509d614142e480ad1a9a14d41e6800b04d5004e69f8d410666181415a8cad05f6324c44584eb0b920a3c2c3895b09d216f2000c009001e203400681d51a82055c69f83330c0a0ad437f81e300260bec656828b00de060c016824f035e08040ff826306b207a401983410a6e044c26c82a1037e03e404084a7078e0cec011801d04ee00042b3884c800307540e2814b000217045a783ef16a5004e69f8d410666181415a8c930212119427585c91a9a07fc124805912b5003e0148009056a00340078211007e004c0ff82ab16ea0094166802b0c0a011c09681fb18d613ac04d40478422084c15a8183198602a201fc04f001e0034004803f001200340078029004a00ac0278a950526011a027c009005200940078211001a0ad40c180548057181415a8505057a0414182820517890096004800f0052084400682b5004a2f843cd82e703fe013c1a084eb0055013e0148009056a00340078211004a1e6c0ff82ab16ea084c661402b84220d0414881c709e205da012c04f005600a4007800d00120ad4012888b09d60ba4173815e804b013c015800d004a003a027c009001e003415a87f90f36005c0f5402b8012003c0148211001a0ad4672845d0a721e6c03b801b03fe2f8440a82e70682071c27581768053004c01481ff001e003400482b5009e0e84015888b09d632dc0d2402b801a003c02783a10052004c100802b0135013e0148307002500ae00680130052) (q (ReplayFast.packedGroup 1 0x97425040039a82059c04b8333101a0054013815d07460bcc21583df0006061c0b18082800f00044728001000e00140048605056a002c04c800d023e) (ReplayFast.packedGroup 0 0x9056a00040028007101a350469f8167000601ec1218349012a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20662 : (runProg 6 (evenMask 217) (s20662,get4 s20662 0) p20662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h76 h84 h90 h94 h108 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s20662 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4684 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z908 90),(R Z5768 u112 112),(R u90 Z908 90),(R u90 Z908 90)⟩,(R (R Z1971 u110 110) u118 118),(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4992,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z6753,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2187 u110 110) u122 122),Z3456⟩,⟨⟨(R u65 Z415 65),(R Z5301 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,Z6991,Z1461,Z1461⟩,(R u57 Z2512 57),Z3754⟩,⟨⟨Z654,(R Z5626 u96 96),Z654,Z654⟩,Z1755,Z2743,Z4208⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4782 u76 76) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z973 20),(R (R Z5814 u120 120) u124 124),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u71 Z2007 71),(R u128 (R u127 Z3243 127) 128)⟩,⟨⟨Z298,(R Z5033 u120 120),Z298,Z298⟩,⟨(R u20 Z1199 20),(R Z6808 u28 28),(R u20 Z1199 20),(R u20 Z1199 20)⟩,(R (R (R u108 (R Z2291 u76 76) 108) u112 112) u124 124),Z3572⟩,⟨⟨Z473,(R Z5470 u120 120),Z473,Z473⟩,⟨(R u62 Z1520 62),Z7197,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3818⟩,⟨⟨(R u7 Z716 7),Z5653,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1799,(R u62 Z2787 62),Z4376⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4883 u76 76) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1053,(R (R Z5847 u112 112) u120 120),Z1053,Z1053⟩,Z2052,Z3341⟩,⟨⟨(R u71 Z326 71),(R Z5220 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),Z6858,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2346 u110 110) u125 125),Z3619⟩,⟨⟨Z535,(R (R Z5506 u120 120) u124 124),Z535,Z535⟩,⟨(R Z1630 u64 64),Z7423,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2659,Z3862⟩,⟨⟨Z758,Z5698,Z758,Z758⟩,(R u108 Z1846 108),(R u52 Z2885 52),Z4472⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4935 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,Z6345,Z1105,Z1105⟩,(R u121 Z2117 121),Z3424⟩,⟨⟨(R u7 Z343 7),(R Z5265 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1369,Z6898,Z1369,Z1369⟩,Z2412,Z3689⟩,⟨⟨Z626,(R Z5578 u120 120),Z626,Z626⟩,⟨Z1712,Z7599,Z1712,Z1712⟩,(R u52 (R u20 Z2676 20) 52),(R Z3994 u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R Z5735 u112 112) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1920,(R u121 Z2955 121),Z4631⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4703 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R Z5776 u120 120),Z917,Z917⟩,(R (R Z1976 u110 110) u118 118),(R u121 Z3059 121)⟩,⟨⟨Z267,Z5002,Z267,Z267⟩,⟨(R u71 Z1165 71),Z6764,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u108 Z2217 108),Z3500⟩,⟨⟨(R u65 Z424 65),(R Z5307 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1485,Z7056,Z1485,Z1485⟩,(R u121 Z2541 121),Z3759⟩,⟨⟨Z676,(R (R Z5634 u96 96) u112 112),Z676,Z676⟩,Z1760,Z2761,(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4824 u76 76) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u52 (R u20 Z980 20) 52),Z5823,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,(R u71 Z2016 71),(R u128 (R u127 Z3247 127) 128)⟩,⟨⟨(R u7 Z309 7),(R Z5038 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z6819 u28 28),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,Z2295,Z3589⟩,⟨⟨(R u90 Z485 90),(R Z5478 u120 120),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1556,Z7266,Z1556,Z1556⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3825⟩,⟨⟨(R u7 Z723 7),(R Z5661 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1817,Z2825,(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4890 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1064,(R Z5855 u124 124),Z1064,Z1064⟩,Z2069,Z3372⟩,⟨⟨(R u71 Z330 71),(R Z5233 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1317 90),Z6885,(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R u62 Z2356 62),Z3644⟩,⟨⟨(R Z544 u76 76),(R Z5525 u112 112),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u1 Z1666 1),(R Z7446 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2663 u116 116),Z3868⟩,⟨⟨Z774,(R Z5703 u124 124),Z774,Z774⟩,(R u108 Z1859 108),(R u57 Z2935 57),(R Z4506 u124 124)⟩⟩,⟨⟨⟨Z163,(R Z4966 u96 96),Z163,Z163⟩,⟨(R (R Z1127 u94 94) u118 118),Z6509,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u121 Z2125 121),Z3430⟩,⟨⟨(R u71 Z363 71),(R Z5275 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1376,Z6911,Z1376,Z1376⟩,Z2438,Z3708⟩,⟨⟨Z632,(R (R Z5584 u120 120) u124 124),Z632,Z632⟩,⟨Z1739,Z7634,Z1739,Z1739⟩,(R u52 Z2680 52),(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R u65 Z849 65),(R Z5740 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1924,(R u121 Z2962 121),(R Z4642 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4716 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,(R Z5783 u120 120),Z958,Z958⟩,(R u7 Z1986 7),(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z287,(R Z5010 u124 124),Z287,Z287⟩,⟨(R u71 Z1172 71),Z6782,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u108 Z2223 108),Z3519⟩,⟨⟨(R u65 Z431 65),(R (R Z5440 u96 96) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7100,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u121 Z2548 121),Z3763⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5639 u96 96),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1787,(R (R Z2769 u118 118) u125 125),(R Z4244 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4836 u76 76) u96 96) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 (R u20 Z989 20) 52),(R Z5830 u124 124),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,(R u71 Z2022 71),(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u7 Z317 7),(R Z5044 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,Z6830,Z1235,Z1235⟩,Z2319,Z3596⟩,⟨⟨Z500,(R (R Z5492 u112 112) u124 124),Z500,Z500⟩,⟨(R Z1579 u63 63),Z7286,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u52 Z2623 52),Z3833⟩,⟨⟨(R u71 Z739 71),(R Z5684 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1822,(R Z2851 u63 63),(R (R Z4442 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4896 u76 76) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1073,(R Z5863 u120 120),Z1073,Z1073⟩,(R (R Z2081 u112 112) u120 120),Z3384⟩,⟨⟨Z334,(R Z5251 u112 112),Z334,Z334⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z6889,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R u62 Z2364 62),Z3651⟩,⟨⟨Z557,(R Z5549 u124 124),Z557,Z557⟩,⟨(R u65 Z1694 65),Z7469,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u52 Z2668 52),Z3876⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5713,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,Z1893,(R u57 Z2940 57),(R Z4562 u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4979 u96 96),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),Z6718,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2136,Z3443⟩,⟨⟨(R u71 Z367 71),Z5288,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1385,Z6934,Z1385,Z1385⟩,(R u127 Z2446 127),Z3716⟩,⟨⟨Z644,(R Z5600 u96 96),Z644,Z644⟩,⟨Z1744,Z7718,Z1744,Z1744⟩,(R u52 (R u20 Z2684 20) 52),(R (R Z4038 u76 76) u120 120)⟩,⟨⟨(R u65 Z856 65),(R Z5745 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1937,(R u62 (R u57 Z2970 57) 62),(R Z4655 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4746 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),Z5803,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u7 Z1993 7),(R u62 Z3183 62)⟩,⟨⟨Z293,(R Z5018 u120 120),Z293,Z293⟩,⟨(R u20 Z1187 20),Z6795,(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2233,Z3528⟩,⟨⟨Z453,(R Z5451 u120 120),Z453,Z453⟩,⟨(R u62 Z1509 62),Z7158,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2560,Z3782⟩,⟨⟨Z705,(R (R Z5645 u96 96) u124 124),Z705,Z705⟩,Z1791,(R u62 Z2780 62),Z4338⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4866 u76 76) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1041,(R (R Z5840 u112 112) u120 120),Z1041,Z1041⟩,Z2041,Z3328⟩,⟨⟨(R u71 Z321 71),(R Z5052 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z6843 u28 28),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2339,Z3614⟩,⟨⟨Z518,(R Z5500 u120 120),Z518,Z518⟩,⟨(R Z1600 u96 96),Z7306,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2655,Z3858⟩,⟨⟨(R u71 Z746 71),Z5693,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u52 Z1830 52),(R u127 Z2868 127),(R Z4454 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4923,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1098,Z6041,Z1098,Z1098⟩,(R u57 Z2089 57),Z3390⟩,⟨⟨(R u7 Z339 7),Z5258,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,Z6893,Z1358,Z1358⟩,Z2401,Z3674⟩,⟨⟨Z609,(R (R Z5570 u112 112) u124 124),Z609,Z609⟩,⟨(R u65 Z1701 65),Z7567,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u52 Z2672 52),Z3881⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z5725 u112 112),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,Z1903,(R u57 Z2944 57),(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4986 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),Z6735,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u108 Z2164 108),Z3449⟩,⟨⟨Z386,(R (R Z5296 u112 112) u124 124),Z386,Z386⟩,⟨Z1391,Z6971,Z1391,Z1391⟩,(R (R Z2477 u44 44) u64 64),Z3737⟩,⟨⟨Z650,(R (R Z5614 u96 96) u120 120),Z650,Z650⟩,Z1751,Z2731,Z4103⟩,⟨⟨(R u90 Z895 90),(R Z5758 u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,Z1951,(R u57 Z3021 57),Z4675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4688 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,(R Z5769 u112 112),Z909,Z909⟩,(R Z1973 u118 118),(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4995 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),Z6755,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2189,Z3458⟩,⟨⟨(R u65 Z418 65),Z5303,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1469,Z7004,Z1469,Z1469⟩,(R u57 Z2518 57),Z3756⟩,⟨⟨Z657,(R (R Z5629 u96 96) u120 120),Z657,Z657⟩,Z1756,Z2744,Z4214⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4810 u76 76) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z5819 u112 112),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,(R u71 Z2010 71),(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R u7 Z304 7),(R Z5034 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u20 Z1200 20),Z6810,(R u20 Z1200 20),(R u20 Z1200 20)⟩,(R (R u108 (R Z2292 u76 76) 108) u124 124),Z3574⟩,⟨⟨(R u90 Z476 90),(R Z5471 u124 124),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1553,Z7218,Z1553,Z1553⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3822⟩,⟨⟨(R u7 Z719 7),(R Z5656 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1813,(R u62 Z2789 62),Z4403⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4884 u76 76) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1054,(R (R Z5848 u112 112) u124 124),Z1054,Z1054⟩,Z2053,Z3351⟩,⟨⟨(R u71 Z327 71),(R Z5222 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),Z6863,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2347 u125 125),Z3620⟩,⟨⟨Z538,(R Z5509 u96 96),Z538,Z538⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z7434 u28 28),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R Z2660 u116 116),Z3863⟩,⟨⟨Z770,(R Z5699 u120 120),Z770,Z770⟩,(R u108 Z1849 108),Z2888,Z4484⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4955,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,Z6489,Z1108,Z1108⟩,(R u121 Z2119 121),Z3425⟩,⟨⟨(R u7 Z344 7),(R Z5266 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1372,Z6900,Z1372,Z1372⟩,Z2423,Z3691⟩,⟨⟨Z628,(R Z5579 u124 124),Z628,Z628⟩,⟨Z1723,Z7605,Z1723,Z1723⟩,(R u52 Z2677 52),(R Z4006 u76 76)⟩,⟨⟨(R u65 Z843 65),(R (R Z5736 u112 112) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1921,(R u121 Z2956 121),Z4632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4710 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z919 20),(R Z5777 u124 124),(R u20 Z919 20),(R u20 Z919 20)⟩,Z1977,(R u121 Z3060 121)⟩,⟨⟨Z268,(R Z5005 u112 112),Z268,Z268⟩,⟨(R u71 Z1167 71),Z6770,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u108 Z2219 108),Z3501⟩,⟨⟨(R u65 Z427 65),(R Z5308 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1487,Z7070,Z1487,Z1487⟩,(R u121 Z2542 121),Z3760⟩,⟨⟨Z678,(R (R (R Z5635 u96 96) u112 112) u120 120),Z678,Z678⟩,Z1761,Z2764,Z4235⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4832 u76 76) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z982 20),Z5824,(R u20 Z982 20),(R u20 Z982 20)⟩,(R u71 Z2018 71),(R u127 Z3254 127)⟩,⟨⟨(R u7 Z312 7),(R (R Z5039 u112 112) u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6820,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2310,Z3591⟩,⟨⟨(R u90 Z486 90),Z5482,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1558,Z7267,Z1558,Z1558⟩,Z2613,Z3827⟩,⟨⟨(R u7 Z725 7),(R Z5665 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1818,Z2826,(R Z4430 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4891 u76 76) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1067,(R Z5857 u120 120),Z1067,Z1067⟩,(R (R Z2077 u112 112) u120 120),Z3373⟩,⟨⟨(R u71 Z331 71),(R Z5235 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1322 90),Z6886,(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R u62 Z2358 62),Z3645⟩,⟨⟨Z547,(R Z5529 u120 120),Z547,Z547⟩,⟨(R u1 Z1672 1),Z7456,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2664 u116 116),Z3873⟩,⟨⟨Z777,(R (R Z5705 u120 120) u124 124),Z777,Z777⟩,(R u108 Z1862 108),(R u57 Z2936 57),Z4535⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4968,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6513,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R u121 Z2126 121),Z3434⟩,⟨⟨(R u71 Z364 71),(R Z5282 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1377,Z6912,Z1377,Z1377⟩,(R u127 Z2439 127),Z3710⟩,⟨⟨Z635,(R (R Z5591 u96 96) u112 112),Z635,Z635⟩,⟨Z1740,Z7636,Z1740,Z1740⟩,(R u52 (R u20 Z2681 20) 52),(R Z4026 u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5741 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1925,(R u121 Z2963 121),(R Z4644 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4722 u120 120) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,(R Z5784 u124 124),Z961,Z961⟩,(R u7 Z1987 7),(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z288,(R Z5014 u112 112),Z288,Z288⟩,⟨(R u71 Z1174 71),Z6786,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u108 Z2224 108),Z3522⟩,⟨⟨Z436,(R (R Z5441 u96 96) u124 124),Z436,Z436⟩,⟨(R (R Z1498 u94 94) u125 125),Z7127,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u121 Z2550 121),Z3775⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5640 u96 96) u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1788,(R (R Z2770 u118 118) u125 125),(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4845 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z5832 u120 120),Z1023,Z1023⟩,(R u71 Z2023 71),Z3319⟩,⟨⟨(R u71 Z318 71),(R Z5045 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),Z6832,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2320,Z3610⟩,⟨⟨Z503,Z5495,Z503,Z503⟩,⟨(R u127 Z1592 127),Z7294,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2632,Z3835⟩,⟨⟨(R u71 Z740 71),(R Z5685 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u52 Z1824 52),(R u127 Z2862 127),(R Z4446 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4898 u76 76) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1074,(R Z5864 u124 124),Z1074,Z1074⟩,(R (R Z2082 u112 112) u120 120),Z3385⟩,⟨⟨(R u7 Z335 7),Z5254,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z6890,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,(R u62 Z2365 62),Z3663⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5562,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z1695 65),Z7478,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u52 Z2669 52),Z3877⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5714 u120 120),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,Z1895,(R u57 Z2941 57),Z4570⟩⟩,⟨⟨⟨Z194,(R Z4980 u96 96),Z194,Z194⟩,⟨(R u7 Z1137 7),Z6720,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2157 u44 44),Z3445⟩,⟨⟨(R u71 Z368 71),(R Z5289 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1387,Z6941,Z1387,Z1387⟩,(R Z2449 u112 112),Z3719⟩,⟨⟨Z646,(R Z5602 u96 96),Z646,Z646⟩,⟨Z1746,(R Z7749 u28 28),Z1746,Z1746⟩,(R u52 (R u20 Z2685 20) 52),(R (R Z4042 u76 76) u124 124)⟩,⟨⟨Z859,(R Z5747 u120 120),Z859,Z859⟩,Z1945,(R u62 (R u57 Z2971 57) 62),(R (R Z4662 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4747 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),(R Z5804 u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,(R u7 Z1995 7),(R u62 Z3192 62)⟩,⟨⟨Z294,(R Z5019 u124 124),Z294,Z294⟩,⟨(R u20 Z1193 20),Z6799,(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2241,Z3531⟩,⟨⟨(R Z461 u26 26),(R Z5452 u124 124),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u62 Z1510 62),Z7183,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u52 Z2576 52),Z3801⟩,⟨⟨(R u7 Z707 7),(R (R Z5647 u96 96) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1793,(R u62 Z2781 62),Z4351⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4877 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,(R (R Z5841 u112 112) u124 124),Z1044,Z1044⟩,Z2042,Z3335⟩,⟨⟨(R u71 Z322 71),(R (R Z5054 u120 120) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6849,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R (R Z2342 u110 110) u125 125),Z3615⟩,⟨⟨Z519,(R Z5501 u124 124),Z519,Z519⟩,⟨Z1614,Z7323,Z1614,Z1614⟩,Z2656,Z3859⟩,⟨⟨(R u71 Z748 71),Z5694,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1831,(R u127 Z2869 127),(R (R Z4458 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4924 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1100,Z6043,Z1100,Z1100⟩,(R u57 Z2095 57),Z3413⟩,⟨⟨(R u7 Z340 7),Z5262,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),Z6894,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2402,Z3675⟩,⟨⟨Z620,Z5572,Z620,Z620⟩,⟨(R u65 Z1703 65),Z7569,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u52 (R u20 Z2673 20) 52),Z3955⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5729 u120 120),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,Z1905,(R u57 Z2945 57),Z4603⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4987 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z6737,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u108 Z2166 108),Z3451⟩,⟨⟨Z387,Z5298,Z387,Z387⟩,⟨Z1393,Z6976,Z1393,Z1393⟩,(R (R Z2479 u44 44) u64 64),Z3738⟩,⟨⟨Z651,(R (R Z5615 u96 96) u124 124),Z651,Z651⟩,Z1752,Z2735,(R Z4112 u120 120)⟩,⟨⟨Z897,(R Z5761 u112 112),Z897,Z897⟩,Z1954,(R u57 Z3022 57),(R Z4681 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4695,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z910 90),(R (R Z5771 u112 112) u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,(R (R Z1974 u110 110) u118 118),(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z247,(R Z4999 u120 120),Z247,Z247⟩,⟨(R u71 Z1161 71),Z6757,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2207,Z3469⟩,⟨⟨(R u65 Z421 65),(R Z5304 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1470,Z7030,Z1470,Z1470⟩,(R u121 Z2535 121),Z3757⟩,⟨⟨Z663,(R (R Z5630 u96 96) u124 124),Z663,Z663⟩,Z1757,Z2757,Z4218⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4811 u76 76) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z976 20),(R (R Z5820 u112 112) u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u71 Z2012 71),(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨(R u7 Z305 7),(R Z5036 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1206,Z6811,Z1206,Z1206⟩,(R (R (R u108 (R Z2293 u76 76) 108) u112 112) u124 124),Z3575⟩,⟨⟨(R u90 Z483 90),Z5475,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1554,Z7243,Z1554,Z1554⟩,(R (R Z2610 u116 116) u122 122),Z3823⟩,⟨⟨(R u7 Z720 7),Z5657,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1814,(R u62 Z2790 62),Z4408⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4885 u76 76) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1056,(R (R (R Z5850 u112 112) u120 120) u124 124),Z1056,Z1056⟩,Z2055,Z3353⟩,⟨⟨(R u71 Z328 71),Z5223,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),Z6864,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u62 Z2351 62),Z3633⟩,⟨⟨(R Z540 u76 76),(R (R Z5518 u96 96) u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1659,Z7439,Z1659,Z1659⟩,(R Z2661 u116 116),Z3864⟩,⟨⟨Z771,(R Z5700 u124 124),Z771,Z771⟩,(R u108 Z1853 108),(R u52 Z2897 52),Z4495⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4963 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z6493 u28 28),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u121 Z2121 121),Z3427⟩,⟨⟨(R u71 Z361 71),Z5273,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1373,Z6902,Z1373,Z1373⟩,(R Z2425 u63 63),Z3696⟩,⟨⟨Z629,(R Z5581 u120 120),Z629,Z629⟩,⟨Z1729,Z7613,Z1729,Z1729⟩,(R u52 Z2678 52),(R Z4014 u76 76)⟩,⟨⟨(R u65 Z845 65),Z5738,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1922,(R u121 Z2957 121),Z4634⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4712 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z926 20),(R Z5780 u120 120),(R u20 Z926 20),(R u20 Z926 20)⟩,(R u7 Z1981 7),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨Z269,Z5006,Z269,Z269⟩,⟨(R u71 Z1169 71),Z6772,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u108 Z2220 108),Z3503⟩,⟨⟨(R u65 Z428 65),(R (R Z5310 u120 120) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7071,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u121 Z2544 121),Z3761⟩,⟨⟨Z680,(R (R (R Z5636 u96 96) u112 112) u124 124),Z680,Z680⟩,Z1762,(R (R Z2766 u118 118) u125 125),Z4238⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4834 u76 76) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z5825 u120 120),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,(R u71 Z2019 71),(R u127 Z3255 127)⟩,⟨⟨(R u7 Z314 7),(R (R Z5040 u112 112) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z6822,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,Z2316,Z3594⟩,⟨⟨(R Z488 u76 76),(R Z5486 u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1559,Z7273,Z1559,Z1559⟩,(R u52 Z2619 52),Z3829⟩,⟨⟨(R u71 Z733 71),(R Z5669 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1819,Z2848,(R Z4434 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4892 u76 76) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1070,(R Z5858 u124 124),Z1070,Z1070⟩,(R Z2078 u112 112),Z3375⟩,⟨⟨(R u71 Z332 71),(R (R Z5244 u96 96) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1328 90),Z6887,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u62 Z2360 62),Z3647⟩,⟨⟨Z548,(R Z5530 u124 124),Z548,Z548⟩,⟨(R u65 Z1689 65),Z7463,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2665,Z3874⟩,⟨⟨Z779,Z5709,Z779,Z779⟩,(R Z1867 u116 116),(R u57 Z2938 57),(R Z4544 u120 120)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4976 u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1129,Z6713,Z1129,Z1129⟩,(R u121 Z2128 121),Z3437⟩,⟨⟨(R u71 Z365 71),(R Z5283 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1381,Z6920,Z1381,Z1381⟩,Z2440,Z3712⟩,⟨⟨Z637,(R (R Z5595 u96 96) u120 120),Z637,Z637⟩,⟨Z1741,Z7637,Z1741,Z1741⟩,(R u52 (R u20 Z2682 20) 52),(R Z4030 u76 76)⟩,⟨⟨(R u65 Z853 65),Z5743,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1928,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4650 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4724 u120 120) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R (R Z5786 u120 120) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u7 Z1990 7),(R u62 Z3181 62)⟩,⟨⟨Z291,Z5015,Z291,Z291⟩,⟨(R u71 Z1175 71),Z6788,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2226,Z3524⟩,⟨⟨Z440,(R Z5447 u112 112),Z440,Z440⟩,⟨(R Z1499 u125 125),Z7147,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2551 121),Z3778⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5641 u96 96) u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1789,(R u62 Z2774 62),(R Z4248 u124 124)⟩⟩,⟨⟨⟨Z35,(R Z4853 u76 76),Z35,Z35⟩,⟨Z1032,(R Z5833 u124 124),Z1032,Z1032⟩,Z2030,Z3321⟩,⟨⟨(R u71 Z319 71),(R Z5049 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6840 u28 28),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2334,Z3611⟩,⟨⟨Z514,(R Z5496 u120 120),Z514,Z514⟩,⟨(R u127 Z1595 127),Z7295,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2651,Z3840⟩,⟨⟨(R u71 Z742 71),(R (R Z5690 u112 112) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1825,(R u127 Z2865 127),(R Z4450 u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z4899 u76 76) u124 124),Z88,Z88⟩,⟨Z1075,(R (R Z5866 u120 120) u124 124),Z1075,Z1075⟩,Z2083,Z3386⟩,⟨⟨(R u7 Z336 7),(R Z5255 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z6891 u28 28),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,(R u62 Z2367 62),Z3666⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5564 u124 124),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z1698 65),Z7482,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u52 (R u20 Z2670 20) 52),Z3878⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z5715 u124 124),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,Z1897,(R u57 Z2942 57),Z4571⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4983 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z6722,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2159 u44 44),Z3446⟩,⟨⟨(R u71 Z369 71),(R Z5290 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1389,Z6960,Z1389,Z1389⟩,Z2463,Z3733⟩,⟨⟨Z647,(R (R Z5605 u96 96) u120 120),Z647,Z647⟩,⟨Z1749,Z7798,Z1749,Z1749⟩,(R u52 (R u20 Z2686 20) 52),(R (R Z4044 u76 76) u124 124)⟩,⟨⟨Z864,(R Z5748 u124 124),Z864,Z864⟩,Z1948,Z3018,(R (R Z4666 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4749 u76 76) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R Z5805 u124 124),Z969,Z969⟩,(R u7 Z1996 7),(R u62 Z3193 62)⟩,⟨⟨Z295,(R Z5027 u124 124),Z295,Z295⟩,⟨(R u20 Z1195 20),Z6801,(R u20 Z1195 20),(R u20 Z1195 20)⟩,(R u108 Z2270 108),Z3534⟩,⟨⟨(R Z465 u26 26),(R Z5461 u120 120),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u62 Z1515 62),Z7191,(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2585,Z3803⟩,⟨⟨(R u7 Z710 7),(R (R Z5648 u96 96) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1794,(R u62 Z2783 62),Z4354⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4880 u76 76) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,(R (R Z5844 u112 112) u120 120),Z1049,Z1049⟩,Z2044,Z3337⟩,⟨⟨(R u71 Z324 71),Z5210,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1274 121),Z6850,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2344 u110 110) u125 125),Z3616⟩,⟨⟨Z531,(R Z5503 u120 120),Z531,Z531⟩,⟨(R (R Z1628 u28 28) u64 64),Z7332,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2657,Z3860⟩,⟨⟨(R u71 Z749 71),(R Z5695 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u52 Z1834 52),(R Z2874 u120 120),(R (R Z4462 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4925,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1102,Z6271,Z1102,Z1102⟩,(R u121 Z2112 121),Z3415⟩,⟨⟨(R u7 Z341 7),Z5263,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),Z6895,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2406,Z3677⟩,⟨⟨Z621,(R Z5574 u120 120),Z621,Z621⟩,⟨(R u65 Z1704 65),(R Z7578 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u52 Z2674 52),(R Z3966 u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z5730 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1914,(R u57 Z2947 57),(R Z4610 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4988 u96 96) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z6741,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2171,Z3452⟩,⟨⟨(R u1 Z389 1),Z5299,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R Z6982 u28 28),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,(R (R Z2480 u44 44) u64 64),Z3739⟩,⟨⟨Z652,(R (R Z5622 u96 96) u120 120),Z652,Z652⟩,Z1753,Z2740,(R Z4116 u124 124)⟩,⟨⟨(R u90 Z899 90),Z5764,(R u90 Z899 90),(R u90 Z899 90)⟩,Z1957,(R u57 Z3033 57),(R Z4682 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4699 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z913 u84 84),(R (R Z5772 u112 112) u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R Z1975 u110 110) u118 118),(R u121 Z3058 121)⟩,⟨⟨Z265,(R Z5000 u124 124),Z265,Z265⟩,⟨(R u71 Z1163 71),Z6759,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2212 u44 44),Z3471⟩,⟨⟨(R u65 Z422 65),(R Z5305 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1472,Z7042,Z1472,Z1472⟩,(R u121 Z2538 121),Z3758⟩,⟨⟨Z675,(R (R Z5632 u96 96) u112 112),Z675,Z675⟩,Z1758,Z2758,Z4222⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4814 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u52 (R u20 Z977 20) 52),(R (R Z5821 u112 112) u124 124),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,(R u71 Z2013 71),(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R u7 Z306 7),(R Z5037 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6818,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R (R (R u108 (R Z2294 u76 76) 108) u112 112) u124 124),Z3579⟩,⟨⟨Z484,Z5476,Z484,Z484⟩,⟨Z1555,Z7260,Z1555,Z1555⟩,(R (R Z2611 u118 118) u122 122),Z3824⟩,⟨⟨(R u7 Z722 7),(R Z5660 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1815,(R u62 Z2792 62),(R Z4412 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4887 u76 76) u112 112) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1058,(R Z5854 u120 120),Z1058,Z1058⟩,Z2057,Z3355⟩,⟨⟨(R u71 Z329 71),(R Z5232 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u90 Z1316 90),Z6884,(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R u62 Z2354 62),Z3642⟩,⟨⟨(R Z541 u76 76),(R (R Z5519 u96 96) u124 124),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u1 Z1663 1),Z7443,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2662 u116 116),Z3866⟩,⟨⟨Z773,(R Z5702 u120 120),Z773,Z773⟩,(R u108 Z1855 108),(R Z2902 u64 64),Z4500⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4964 u124 124),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z6495 u28 28),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u121 Z2123 121),Z3428⟩,⟨⟨(R u71 Z362 71),(R Z5274 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1375,Z6909,Z1375,Z1375⟩,(R Z2426 u63 63),Z3707⟩,⟨⟨Z631,(R Z5582 u124 124),Z631,Z631⟩,⟨Z1735,(R Z7633 u28 28),Z1735,Z1735⟩,(R u52 (R u20 Z2679 20) 52),(R Z4018 u76 76)⟩,⟨⟨(R u65 Z847 65),Z5739,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1923,(R u121 Z2961 121),(R Z4640 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4714 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,(R Z5781 u124 124),Z943,Z943⟩,(R u7 Z1984 7),(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z271,(R Z5009 u120 120),Z271,Z271⟩,⟨(R u71 Z1171 71),Z6780,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u108 Z2222 108),Z3505⟩,⟨⟨(R u65 Z430 65),(R Z5428 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7096,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u121 Z2547 121),Z3762⟩,⟨⟨(R Z699 u94 94),(R Z5638 u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1763,(R (R Z2767 u118 118) u125 125),(R Z4242 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4835 u76 76) u96 96) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z5826 u124 124),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,(R u71 Z2021 71),(R u127 Z3257 127)⟩,⟨⟨(R u7 Z316 7),Z5042,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z6829 u28 28),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,Z2318,Z3595⟩,⟨⟨Z493,(R (R Z5491 u112 112) u120 120),Z493,Z493⟩,⟨Z1574,Z7278,Z1574,Z1574⟩,(R u52 Z2620 52),Z3830⟩,⟨⟨(R u71 Z736 71),Z5676,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u52 Z1821 52),(R Z2850 u63 63),(R Z4438 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4895 u76 76) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1072,(R (R Z5860 u120 120) u124 124),Z1072,Z1072⟩,(R (R Z2080 u112 112) u120 120),Z3382⟩,⟨⟨(R u71 Z333 71),(R (R Z5245 u96 96) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z6888,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u62 Z2362 62),Z3649⟩,⟨⟨Z551,(R Z5540 u124 124),Z551,Z551⟩,⟨(R u65 Z1692 65),Z7467,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u52 Z2667 52),Z3875⟩,⟨⟨Z780,(R Z5710 u112 112),Z780,Z780⟩,Z1879,(R u57 Z2939 57),Z4558⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4977 u124 124),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),Z6716,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2131,Z3439⟩,⟨⟨(R u71 Z366 71),Z5286,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1384,Z6926,Z1384,Z1384⟩,(R u127 Z2444 127),Z3713⟩,⟨⟨Z641,(R (R Z5596 u96 96) u124 124),Z641,Z641⟩,⟨Z1743,Z7638,Z1743,Z1743⟩,(R u52 Z2683 52),(R Z4031 u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z5744 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1931,(R u62 (R u57 Z2966 57) 62),(R Z4654 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4745 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),Z5802,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u7 Z1992 7),(R u62 Z3182 62)⟩,⟨⟨Z292,Z5016,Z292,Z292⟩,⟨Z1182,Z6793,Z1182,Z1182⟩,Z2228,Z3527⟩,⟨⟨Z441,Z5450,Z441,Z441⟩,⟨(R u62 Z1504 62),Z7153,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2556,Z3780⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5644 u96 96) u120 120),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1790,(R u62 Z2777 62),Z4330⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4857 u76 76) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,(R (R Z5835 u120 120) u124 124),Z1038,Z1038⟩,Z2035,Z3326⟩,⟨⟨(R u71 Z320 71),(R Z5051 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z6841 u28 28),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,Z2336,Z3613⟩,⟨⟨Z515,(R Z5497 u124 124),Z515,Z515⟩,⟨(R u127 Z1598 127),Z7301,(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2652,Z3854⟩,⟨⟨(R u71 Z745 71),(R (R Z5691 u112 112) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u52 Z1828 52),(R u127 Z2866 127),(R Z4451 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4901 u76 76) u120 120) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R (R Z5869 u120 120) u124 124),Z1076,Z1076⟩,(R u57 Z2086 57),Z3388⟩,⟨⟨(R u7 Z337 7),(R Z5256 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,Z6892,Z1341,Z1341⟩,(R u62 Z2368 62),Z3670⟩,⟨⟨Z599,(R (R Z5569 u112 112) u120 120),Z599,Z599⟩,⟨(R u65 Z1700 65),Z7490,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u52 Z2671 52),Z3879⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z5722 u120 120),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,Z1902,(R u57 Z2943 57),(R Z4578 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4985 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z6724,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2162 u44 44),Z3447⟩,⟨⟨(R u71 Z370 71),(R (R Z5295 u112 112) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1390,Z6962,Z1390,Z1390⟩,(R (R Z2475 u44 44) u64 64),Z3735⟩,⟨⟨Z649,(R (R Z5606 u96 96) u124 124),Z649,Z649⟩,Z1750,Z2719,Z4076⟩,⟨⟨(R u20 Z877 20),(R (R Z5750 u120 120) u124 124),(R u20 Z877 20),(R u20 Z877 20)⟩,Z1950,(R u57 Z3020 57),(R (R Z4668 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4781 u76 76) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z971 20),(R Z5809 u124 124),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u7 Z1997 7),(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z296,Z5030,Z296,Z296⟩,⟨Z1197,Z6807,Z1197,Z1197⟩,(R (R (R u108 Z2289 108) u112 112) u124 124),Z3545⟩,⟨⟨(R u90 Z472 90),(R Z5462 u124 124),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1516 62),(R Z7192 u28 28),(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2596,Z3806⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5650 u96 96) u120 120) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1797,(R u62 Z2786 62),(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4881 u76 76) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1051,(R (R Z5845 u112 112) u124 124),Z1051,Z1051⟩,Z2047,Z3339⟩,⟨⟨(R u71 Z325 71),(R Z5219 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),Z6856,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2345 u110 110) u125 125),Z3618⟩,⟨⟨Z532,(R Z5504 u124 124),Z532,Z532⟩,⟨(R (R Z1629 u28 28) u64 64),Z7412,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,Z2658,Z3861⟩,⟨⟨(R u71 Z751 71),(R Z5696 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u52 Z1837 52),(R u52 Z2884 52),(R (R Z4464 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4934 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,Z6329,Z1103,Z1103⟩,(R u121 Z2115 121),Z3422⟩,⟨⟨(R u7 Z342 7),Z5264,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1365 u28 28),Z6896,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2408,Z3679⟩,⟨⟨Z625,(R Z5575 u124 124),Z625,Z625⟩,⟨Z1706,Z7598,Z1706,Z1706⟩,(R u52 (R u20 Z2675 20) 52),(R Z3982 u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5732 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1919,(R u57 Z2948 57),(R Z4622 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4989 u96 96) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),Z6743,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u108 Z2177 108),Z3454⟩,⟨⟨(R u1 Z398 1),(R Z5300 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,Z6987,Z1447,Z1447⟩,Z2507,Z3741⟩,⟨⟨Z653,(R (R Z5623 u96 96) u124 124),Z653,Z653⟩,Z1754,Z2741,Z4206⟩,⟨⟨(R u90 Z907 90),(R Z5766 u124 124),(R u90 Z907 90),(R u90 Z907 90)⟩,Z1963,(R u57 Z3034 57),(R Z4683 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20662 ok20662)
