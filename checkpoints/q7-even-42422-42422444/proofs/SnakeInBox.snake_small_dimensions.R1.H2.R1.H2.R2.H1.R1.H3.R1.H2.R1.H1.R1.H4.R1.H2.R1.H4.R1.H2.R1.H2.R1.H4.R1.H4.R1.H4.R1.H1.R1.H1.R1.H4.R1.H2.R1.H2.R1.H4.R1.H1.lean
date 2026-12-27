import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s41454 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424597) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 7896125292435443646508) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276495052932) (lf 9150612004428334268512) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 125909249589412) (lf 7674755349754201849888) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 112711552835717) (lf 963856091224653852) (lf 112711552835717) (lf 112711552835717)) (node (lf 1044936280432230536) (lf 9371909858729212428340) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1495239061920104460) (lf 6494019600652427411464) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856929895) (lf 909828291207708714) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12147957893) (lf 8264916047727113371672) (lf 12147957893) (lf 12147957893)) (node (lf 11216124826914795126800) (lf 8855464078357723643962) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916691) (lf 8560054939110678544396) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 7674728344649111994430) (lf 8523800679) (lf 8523800679))) (node (node (lf 981886983952629915) (lf 9150666008041444212760) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 32439015923739) (lf 9150548943038434689100) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701915) (lf 8781541974282720559126) (lf 69825498701915) (lf 69825498701915)) (lf 3178765))) (node (node (node (lf 1089541) (lf 3506533) (lf 1089541) (lf 1089541)) (node (lf 12148121765) (lf 8855464070661142249516) (lf 12148121765) (lf 12148121765)) (node (lf 1035941177349128326) (lf 9372063007504822370404) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608413863) (lf 7305703376888051138596) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433735) (lf 14227767307) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 8634112153373526245428) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449747535) (lf 7674701293364533772296) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994799) (lf 891813893100847152) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84023517438318590189256710) (lf 7896044216647034552344) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170915) (lf 117661971955796) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 7453367388276404027404) (lf 52232641372183) (lf 52232641372183)) (node (lf 9372063017957162926262) (lf 7453376426261984362564) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 6375612447) (lf 112160655638556) (lf 6375612447) (lf 6375612447)) (node (lf 1564735) (lf 8486511196778003169364) (lf 1564735) (lf 1564735)) (node (lf 140202699612375) (lf 7674611231267590848538) (lf 140202699612375) (lf 140202699612375)) (lf 3162395))) (node (node (node (lf 13221798021) (lf 3441009) (lf 13221798021) (lf 13221798021)) (node (lf 11745419427) (lf 9150422829054728552500) (lf 11745419427) (lf 11745419427)) (node (lf 5436383241) (lf 828744803935240200) (lf 5436383241) (lf 5436383241)) (node (lf 66527500755045) (lf 8781695104366632828964) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5436219409) (lf 17046683659) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292645) (lf 126456051843126) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 8560199052099731406856) (lf 16040845519) (lf 16040845519)) (node (lf 1657386792662138960) (lf 8191291214212866113584) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1253401) (lf 8855355973274968883224) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 139652339056726) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120967255) (lf 7305631311597431685142) (lf 8120967255) (lf 8120967255)) (node (lf 17114718431) (lf 8191291228506517274698) (lf 17114718431) (lf 17114718431))) (node (node (lf 14966841503) (lf 9150548916650155622428) (lf 14966841503) (lf 14966841503)) (node (lf 1144019321196298398) (lf 9371999948313946046548) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 6510223393) (lf 8560199061995336056858) (lf 6510223393) (lf 6510223393)) (lf 3309863))) (node (node (node (lf 684626317392527492) (lf 3416479) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15637880999) (lf 8855355988668131672116) (lf 15637880999) (lf 15637880999)) (node (lf 129207314784459) (lf 828750301493461000) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712081641) (lf 8560145025396877279270) (lf 16712081641) (lf 16712081641))) (node (node (lf 1466515) (lf 1144034160575987723) (lf 1466515) (lf 1466515)) (node (lf 4228243495) (lf 117660227125306) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353741) (lf 7453178237092054122508) (lf 132506252353741) (lf 132506252353741)) (node (lf 974931) (lf 936857586492899398) (lf 974931) (lf 974931))) (node (node (lf 1269787) (lf 8265123213309972791320) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 131956697071716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 855785094336987158) (lf 52232909840411) (lf 52232909840411)) (lf 3187075)) (node (node (lf 1008894837821505688) (lf 102266124582956) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1613893) (lf 9371981935014948159574) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 909828290536620064) (lf 15504007331) (lf 15504007331)) (lf 3424567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 8265096202707324796972) (lf 1351717) (lf 1351717)) (node (lf 5839118407) (lf 9150666047623862812768) (lf 5839118407) (lf 5839118407)) (node (lf 61029942616103) (lf 8191291205416773091360) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 918828891648401540) (lf 11543085067) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90067113590792198824411146) (lf 8855419039062914973748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 7674638242969750470664) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574799) (lf 7231979454286396899370) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295474309) (lf 98966247473176) (lf 14295474309) (lf 14295474309)) (node (lf 16174686383) (lf 9150639005135377612858) (lf 16174686383) (lf 16174686383)) (node (lf 14698569923) (lf 7453277316283856453644) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 7674737351848366751806) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888236557) (lf 8486276978811053899804) (lf 18143888236557) (lf 18143888236557)) (node (lf 102816351084699) (lf 9150611993433217990732) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451415) (lf 8781559988681230073878) (lf 69825364451415) (lf 69825364451415)) (lf 3293453))) (node (node (node (lf 2483134469) (lf 3457383) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 9150638997438796218412) (lf 15369412773) (lf 15369412773)) (node (lf 5436399685) (lf 9372026979807314968678) (lf 5436399685) (lf 5436399685)) (node (lf 135805726941383) (lf 909828290805055524) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695919) (lf 15033171975) (lf 1695919) (lf 1695919)) (node (lf 1053944578930204834) (lf 9150639001836842729524) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6375989319) (lf 7305793433487435923464) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452463) (lf 1044936280431722544) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118207768879251) (lf 116558433779736) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388627) (lf 126458065109076) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 7674755338759085572108) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130745) (lf 8560199085085080240196) (lf 16712130745) (lf 16712130745))) (node (node (lf 4228112407) (lf 123155772080156) (lf 4228112407) (lf 4228112407)) (node (lf 69823216672799) (lf 9371954912317672259668) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202699579599) (lf 909828290133966874) (lf 140202699579599) (lf 140202699579599)) (lf 3293467))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (node (lf 15503581351) (lf 117659824472116) (lf 15503581351) (lf 15503581351)) (node (lf 860241) (lf 7674521149379438624776) (lf 860241) (lf 860241)) (node (lf 8121032807) (lf 7453277330577507614758) (lf 8121032807) (lf 8121032807))) (node (node (lf 14026940557) (lf 1144026463994478603) (lf 14026940557) (lf 14026940557)) (node (lf 792728653582860428) (lf 9150539923744552026166) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750412365) (lf 8781587002582412951560) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194345) (lf 909831590682116158) (lf 16175194345) (lf 16175194345))) (node (node (lf 2214797321) (lf 8412670144302153367576) (lf 2214797321) (lf 2214797321)) (node (lf 11437512784544503578646) (lf 128657491050586) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120885273) (lf 6493992586751244533782) (lf 8120885273) (lf 8120885273)) (node (lf 140204310388927) (lf 8560289163674697580624) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10625473221738958618640) (lf 9150638988642703196188) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1597507) (lf 8412697199984778100822) (lf 1597507) (lf 1597507)) (node (lf 15101206689) (lf 7453223284083444187168) (lf 15101206689) (lf 15101206689)) (lf 3244331))) (node (node (node (lf 614411) (lf 3441023) (lf 614411) (lf 614411)) (node (lf 15637815461) (lf 8265096207105371308084) (lf 15637815461) (lf 15637815461)) (node (lf 129207314768067) (lf 7453205256490795139080) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545429098570) (lf 7674737338654227218470) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14161207443) (lf 1144037459110920203) (lf 14161207443) (lf 14161207443)) (node (lf 12819243183) (lf 126456320278586) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 7453205258689818394636) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1666396739890462770) (lf 936859785516154954) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 85232590957989897410068490) (lf 8412724187497681911832) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416639129) (lf 131956831289446) (lf 12416639129) (lf 12416639129)) (node (lf 1558295504352788506) (lf 999900282413105174) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3252619)) (node (node (lf 1335331) (lf 112161729380396) (lf 1335331) (lf 1335331)) (node (lf 6778691653) (lf 9372062999808240975958) (lf 6778691653) (lf 6778691653)) (node (lf 1876069) (lf 7453340377673756033056) (lf 1876069) (lf 1876069)) (lf 3277119)))) (node (node (node (node (lf 1597573) (lf 3211615) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 8486466138791496826924) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630151012419) (lf 8855473108646722584676) (lf 56630151012419) (lf 56630151012419)) (node (lf 108203214782563847118798886) (lf 8781695102167609573408) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 385041) (lf 963869285364187188) (lf 385041) (lf 385041)) (node (lf 96218878664867) (lf 8855446060660679245876) (lf 96218878664867) (lf 96218878664867)) (node (lf 936861435992506508) (lf 909828288926007304) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 110621361578709332567638062) (lf 7453367404769078444074) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 954848893111255172) (lf 8633886957998994522136) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 16174686353) (lf 117661435084876) (lf 16174686353) (lf 16174686353)) (node (lf 14295916741) (lf 891813890684928012) (lf 14295916741) (lf 14295916741)) (node (lf 16712130775) (lf 7674755366246876266558) (lf 16712130775) (lf 16712130775))) (node (node (lf 88521223397517) (lf 7822230220953321111580) (lf 88521223397517) (lf 88521223397517)) (node (lf 102816283967642) (lf 9150666036628746534988) (lf 102816283967642) (lf 102816283967642)) (node (lf 123710025195735) (lf 7305631313796454940698) (lf 123710025195735) (lf 123710025195735)) (lf 3260687))) (node (node (node (lf 1122437) (lf 3457387) (lf 1122437) (lf 1122437)) (node (lf 125905692565637) (lf 100067638165556) (lf 125905692565637) (lf 125905692565637)) (node (lf 663623) (lf 9372063014101892137072) (lf 663623) (lf 663623)) (node (lf 9076870068535266394310) (lf 7453340379872779288612) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731789) (lf 15435874315) (lf 2214731789) (lf 2214731789)) (node (lf 3288703019) (lf 9372062981116543303732) (lf 3288703019) (lf 3288703019)) (node (lf 14027448519) (lf 8560172030501967134728) (lf 14027448519) (lf 14027448519)) (node (lf 9372026984762365821102) (lf 8781505959779352690736) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 118208171532435) (lf 125354526933016) (lf 118208171532435) (lf 118208171532435)) (node (lf 1482805) (lf 139652204838996) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 8191291194421656813580) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 69826438225983) (lf 8781695121958818873412) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805829783) (lf 131951865233436) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309487) (lf 9150611997831264501844) (lf 105015911309487) (lf 105015911309487)) (node (lf 9371954918371161194654) (lf 8191210137324945391642) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3277089))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (node (lf 11879637157) (lf 126455917625396) (lf 11879637157) (lf 11879637157)) (node (lf 1663051) (lf 5903651732698609958920) (lf 1663051) (lf 1663051)) (node (lf 8121098345) (lf 909828290939273254) (lf 8121098345) (lf 8121098345))) (node (node (lf 11879587985) (lf 1144030862041055243) (lf 11879587985) (lf 11879587985)) (node (lf 96768634421388) (lf 9150548930943806783542) (lf 96768634421388) (lf 96768634421388)) (node (lf 62128917192783) (lf 6051207673089068548108) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194289) (lf 1071961177267748926) (lf 16175194289) (lf 16175194289))) (node (node (lf 88520954929289) (lf 9371900836136794882072) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015777091735) (lf 125359358771296) (lf 105015777091735) (lf 105015777091735)) (node (lf 991317) (lf 7305658333195195957270) (lf 991317) (lf 991317)) (lf 2089209)) (node (node (lf 88521357631641) (lf 7527082324569524437036) (lf 88521357631641) (lf 88521357631641)) (node (lf 14161584323) (lf 8412724221582542372950) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 7453250305681208459296) (lf 7181475939) (lf 7181475939)) (lf 3211569))) (node (node (node (lf 81000834017446539126980612) (lf 10201653272) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589961) (lf 8855392017465150701620) (lf 12416589961) (lf 12416589961)) (node (lf 1053962173263995074) (lf 6272631650169745866760) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 13355938164155175485482) (lf 8560199068592405823526) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 12147957907) (lf 85772107743256) (lf 12147957907) (lf 12147957907)) (node (lf 16040452267) (lf 139650460008506) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898653840) (lf 8560027917512914272268) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1859795) (lf 999913478834339920) (lf 1859795) (lf 1859795))) (node (node (lf 102814874558611) (lf 9371954879332323426328) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622837) (lf 136355146301546) (lf 16711622837) (lf 16711622837)) (node (lf 120410684874907) (lf 7453340372176197894166) (lf 120410684874907) (lf 120410684874907)) (lf 3449251)) (node (node (lf 3422904355) (lf 123156845821996) (lf 3422904355) (lf 3422904355)) (node (lf 125908377182403) (lf 9150593986731289870426) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603336999258325028) (lf 7305793446681575456800) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375437)))) (node (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (node (lf 15369281699) (lf 9150566939844758159404) (lf 15369281699) (lf 15369281699)) (node (lf 127007486173379) (lf 9150639028225121796196) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805726957799) (lf 7305676355290286866468) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1302673) (lf 12482723851) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 8634103146174271488052) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695823) (lf 1071957875511640072) (lf 1695823) (lf 1695823)) (node (lf 132507192090799) (lf 8560199070791429079082) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954862087519273092) (lf 8264961083723387158552) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 3959857203) (lf 128656551526476) (lf 3959857203) (lf 3959857203)) (node (lf 5839151127) (lf 1071957875780075532) (lf 5839151127) (lf 5839151127)) (node (lf 17114783927) (lf 8191291221909447508030) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302559) (lf 9371756723147742019612) (lf 1302559) (lf 1302559)) (node (lf 483357) (lf 8634040113371674230868) (lf 483357) (lf 483357)) (node (lf 140202833862871) (lf 828753601236353050) (lf 140202833862871) (lf 140202833862871)) (lf 3211543))) (node (node (node (lf 11074117765) (lf 3309935) (lf 11074117765) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 9371765743541136310324) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 581641) (lf 7305541231908302716936) (lf 581641) (lf 581641)) (node (lf 9076870068535266164902) (lf 7453376408669798318116) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288473609) (lf 16643981319) (lf 3288473609) (lf 3288473609)) (node (lf 3020251149) (lf 117659958689846) (lf 3020251149) (lf 3020251149)) (node (lf 14966972619) (lf 8560181037701221892104) (lf 14966972619) (lf 14966972619)) (node (lf 62129856913489) (lf 8191246178216592326704) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7895918115861830975622) (lf 139648178307096) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170917) (lf 126458199326806) (lf 12148170917) (lf 12148170917)) (node (lf 712789) (lf 7010456384819777716246) (lf 712789) (lf 712789)) (node (lf 1720444884026638398) (lf 8781587036667273412678) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12819095707) (lf 8486457122796149047324) (lf 12819095707) (lf 12819095707)) (node (lf 140200551866527) (lf 9150621005030519259220) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843297) (lf 7674737332057157451802) (lf 1843297) (lf 1843297)) (lf 3162407))) (node (node (node (lf 9739988966106397196292) (lf 3473785) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589991) (lf 139650057355316) (lf 12416589991) (lf 12416589991)) (node (lf 120410416455883) (lf 7305604282303086018568) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175145191) (lf 1071957877524906022) (lf 16175145191) (lf 16175145191))) (node (node (lf 1204243) (lf 1117010364392734806) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 9371981917422762115126) (lf 4228259887) (lf 4228259887)) (node (lf 7584096337) (lf 6272586616372495335436) (lf 7584096337) (lf 7584096337)) (node (lf 132506789224625) (lf 999906881764573252) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12416458905) (lf 8634040080386325397528) (lf 12416458905) (lf 12416458905)) (node (lf 7010591510958326464662) (lf 136354475212896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794649) (lf 7453250300183650320406) (lf 794649) (lf 794649)) (lf 2040033)) (node (node (lf 123705863938201) (lf 6863008545114027376684) (lf 123705863938201) (lf 123705863938201)) (node (lf 15235342531) (lf 9150593984532266614870) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 8781442900588476366880) (lf 15369789635) (lf 15369789635)) (lf 3391797))) (node (node (node (lf 112710479126669) (lf 1116976279532273688) (lf 112710479126669) (lf 112710479126669)) (node (lf 828759099600830600) (lf 8265105214304626065460) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921869) (lf 828753600028393480) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857655943338) (lf 7010555475006696325162) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14295670931) (lf 9150287705672744402968) (lf 14295670931) (lf 14295670931)) (node (lf 1450033) (lf 8265096210403906191418) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 7010528436916257636364) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 1071978769453793374) (lf 8523817079) (lf 8523817079))) (node (node (lf 120409073901723) (lf 9371972893730832941080) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 139654620758136) (lf 1531963) (lf 1531963)) (node (lf 120410617757850) (lf 7453376400973216923670) (lf 120410617757850) (lf 120410617757850)) (lf 3211529)) (node (node (lf 12013838499) (lf 131952938975276) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 9371981937213971415130) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474179749) (lf 7453376406470775062560) (lf 128108474179749) (lf 128108474179749)) (lf 3490125))))) (node (node (node (node (node (lf 286725) (lf 3473749) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 8265060173910305767468) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 9371972933313251541088) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127558718357668) (lf 8191264183819008819232) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 112711552966797) (lf 1008892087498440732) (lf 112711552966797) (lf 112711552966797)) (node (lf 1044936280432214152) (lf 8265123228703135580212) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1495237412451287052) (lf 7453250292487068925960) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826572574827) (lf 936849888971980842) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14295441541) (lf 8633850929201975492632) (lf 14295441541) (lf 14295441541)) (node (lf 1369155862660497424) (lf 9150611983537613340730) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14698602707) (lf 828759097855049740) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 8560172060188781084734) (lf 8523800663) (lf 8523800663))) (node (node (lf 981886983818403986) (lf 9372062965723380514840) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015911276715) (lf 9150593979034708475980) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701911) (lf 7674755344256643710998) (lf 69825498701911) (lf 69825498701911)) (lf 3195149))) (node (node (node (lf 872488965) (lf 3359079) (lf 872488965) (lf 872488965)) (node (lf 11611185285) (lf 9150611975841031946284) (lf 11611185285) (lf 11611185285)) (node (lf 1035945575395639430) (lf 9150639029324633423974) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407143526599) (lf 7453277329477995986980) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695879) (lf 14362402902) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 8855473082258443518004) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5302214727) (lf 8191210127429340741640) (lf 5302214727) (lf 5302214727)) (node (lf 140203773485263) (lf 909828291610361904) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 84023517546408279848181766) (lf 8633913979596758794264) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148170899) (lf 119860995244116) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631495) (lf 7453376395475658784780) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 7674737355146901635140) (lf 2039929) (lf 2039929))) (node (node (lf 2080595991) (lf 116558702215196) (lf 2080595991) (lf 2080595991)) (node (lf 34638576148511) (lf 8634085149367948017748) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245099679) (lf 7453277323980437848090) (lf 122610245099679) (lf 122610245099679)) (lf 3195163))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 12282290339) (lf 9371783757939645825076) (lf 12282290339) (lf 12282290339)) (node (lf 860229) (lf 7010438362724686807048) (lf 860229) (lf 860229)) (node (lf 7047274597) (lf 828755801064947750) (lf 7047274597) (lf 7047274597))) (node (node (lf 9731940489) (lf 981896874993221643) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292621) (lf 136351656640566) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297862) (lf 8781559980984648679432) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1657386792662138928) (lf 8781695110963702595632) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 18143619768329) (lf 9150503878454858579992) (lf 18143619768329) (lf 18143619768329)) (node (lf 65425170161703) (lf 123159932829786) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510272537) (lf 7453205264187376533526) (lf 6510272537) (lf 6510272537)) (node (lf 17114718399) (lf 8560226109981379395658) (lf 17114718399) (lf 17114718399))) (node (node (lf 8191210140627843104918) (lf 9150593952646429409308) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1144019321196232862) (lf 9150666041026793046100) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15101321425) (lf 8781559990880253329434) (lf 15101321425) (lf 15101321425)) (lf 3326247))) (node (node (node (lf 106507) (lf 3359103) (lf 106507) (lf 106507)) (node (lf 15637733513) (lf 9150503893848021368884) (lf 15637733513) (lf 15637733513)) (node (lf 120410416439491) (lf 7010483398720960593928) (lf 120410416439491) (lf 120410416439491)) (node (lf 1117024664621465828) (lf 8781505954281794551846) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1728659) (lf 1053965465221333003) (lf 1728659) (lf 1728659)) (node (lf 7449468967) (lf 119859250413626) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 8191048000041778364428) (lf 123709085556881) (lf 123709085556881)) (node (lf 974899) (lf 999907981276201030) (lf 974899) (lf 974899))) (node (node (lf 85231410240267290920763402) (lf 8412697165899917639704) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653868811560468630) (lf 136354743648356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275530) (lf 891813891356016662) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195139)) (node (node (lf 1008894837821505680) (lf 8486340038001930223660) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5167947843) (lf 9150639020528540401750) (lf 5167947843) (lf 5167947843)) (node (lf 15772442819) (lf 936849888300892192) (lf 15772442819) (lf 15772442819)) (lf 3522871)))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 9150539918246993887276) (lf 55528894341157) (lf 55528894341157)) (node (lf 6912860231) (lf 9372026976508780085344) (lf 6912860231) (lf 6912860231)) (node (lf 57731273252903) (lf 8560226086891635212320) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918828892453707908) (lf 918828891043889196) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 90068884478223274941366282) (lf 9150566944242804670516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 855785093397463048) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324327) (lf 7453340383171314171946) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14295670941) (lf 7822230218754297856024) (lf 14295670941) (lf 14295670941)) (node (lf 11879686289) (lf 9150666026733141884986) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 8560081960708442816524) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 8191246185913173721150) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214830107) (lf 9150359765465805717532) (lf 2214830107) (lf 2214830107)) (node (lf 104466155454634) (lf 9371972922318135263308) (lf 104466155454634) (lf 104466155454634)) (node (lf 69825364451407) (lf 8560289131788860375062) (lf 69825364451407) (lf 69825364451407)) (lf 3162383))) (node (node (node (lf 4630618117) (lf 3359083) (lf 4630618117) (lf 4630618117)) (node (lf 15369281669) (lf 9150666019036560490540) (lf 15369281669) (lf 15369281669)) (node (lf 581701) (lf 9372063008604333998182) (lf 581701) (lf 581701)) (node (lf 135805726941351) (lf 936849888569327652) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 927837191354318982) (lf 15033491552) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064422562) (lf 9371999930721760002100) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7449731143) (lf 7453367386077380771848) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762366017742) (lf 7231979457584931782704) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 100615985504407) (lf 117657945423896) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550824099) (lf 128657088397396) (lf 12550824099) (lf 12550824099)) (node (lf 1108007568553951430) (lf 8191264172823892541452) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712016057) (lf 8191291225207982391364) (lf 16712016057) (lf 16712016057))) (node (node (lf 6375596055) (lf 125354795368476) (lf 6375596055) (lf 6375596055)) (node (lf 11732412989545260630046) (lf 8486529211176512684116) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 140202699579551) (lf 936849887898239002) (lf 140202699579551) (lf 140202699579551)) (lf 3178785))) (node (node (node (lf 581639) (lf 3424627) (lf 581639) (lf 581639)) (node (lf 15503646887) (lf 119858847760436) (lf 15503646887) (lf 15503646887)) (node (lf 663561) (lf 8191029983444245594120) (lf 663561) (lf 663561)) (node (lf 66528037642341) (lf 855785095410728998) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805715081) (lf 963886877550231636) (lf 10805715081) (lf 10805715081)) (node (lf 96768634470564) (lf 8265105215404137693238) (lf 96768634470564) (lf 96768634470564)) (node (lf 62127843434573) (lf 8560289124092278980616) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074449) (lf 936853188446388286) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10805780631) (lf 8634031073187070640152) (lf 10805780631) (lf 10805780631)) (node (lf 105015777091763) (lf 131956025983066) (lf 105015777091763) (lf 105015777091763)) (node (lf 794709) (lf 7305649325995941199894) (lf 794709) (lf 794709)) (node (lf 140204310257855) (lf 8781650092559614853200) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 87046200935750735069642768) (lf 9150666010240467468316) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033730115) (lf 8486484176279750525014) (lf 5033730115) (lf 5033730115)) (node (lf 123709957996704) (lf 828753601639006240) (lf 123709957996704) (lf 123709957996704)) (lf 3260715))) (node (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 12416491657) (lf 8412670159695316156468) (lf 12416491657) (lf 12416491657)) (node (lf 981897982156300482) (lf 7674566185375712411656) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1630363545429098538) (lf 8191246172719034187814) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12013756563) (lf 1144039658134208523) (lf 12013756563) (lf 12013756563)) (node (lf 16040468655) (lf 128655343566906) (lf 16040468655) (lf 16040468655)) (node (lf 1080978823360118928) (lf 7010501415318493364236) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023651) (lf 999910180299456586) (lf 2023651) (lf 2023651))) (node (node (lf 87421711769747) (lf 8634085116382599184408) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622839) (lf 136354877866086) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 1044936278686892054) (lf 122610245066955) (lf 122610245066955)) (lf 3293443)) (node (node (lf 2617548835) (lf 116559775957036) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 8412724223781565628506) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 7674701306558673305632) (lf 57731139018789) (lf 57731139018789)) (lf 3309887)))) (node (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (node (lf 10773348927599370608644) (lf 8634040091381441675308) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 56630687883331) (lf 9150621013826612281444) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777123) (lf 828753601907441700) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 647185) (lf 1008905281637974068) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 9150593965840568942644) (lf 102816082665643) (lf 102816082665643)) (node (lf 114362968260748) (lf 936849886690279432) (lf 114362968260748) (lf 114362968260748)) (node (lf 132507192090855) (lf 7453376411968333201450) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 954862087519273106) (lf 9150395792063801491480) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1080961229026328720) (lf 119860458373196) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295908548) (lf 909828289194442764) (lf 14295908548) (lf 14295908548)) (node (lf 16712130743) (lf 8191264200311683235902) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361549) (lf 8264952078723155656732) (lf 10537361549) (lf 10537361549)) (node (lf 855786745484361882) (lf 9372062994310682837068) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025195727) (lf 7453205266386399789082) (lf 123710025195727) (lf 123710025195727)) (lf 3293455))) (node (node (node (lf 11074084997) (lf 3506539) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436549) (lf 7896026217641687826484) (lf 125906229436549) (lf 125906229436549)) (node (lf 7047094343) (lf 6051162634893771505672) (lf 7047094343) (lf 7047094343)) (node (lf 9076870068535266394278) (lf 8560145024297365651492) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473613) (lf 15704342539) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 8633913996089433210934) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 7453376393276635529224) (lf 14966989007) (lf 14966989007)) (node (lf 9372026984762097385646) (lf 7453367408067613327408) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 118209782145171) (lf 128653061865496) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557187621) (lf 119861129461846) (lf 3557187621) (lf 3557187621)) (node (lf 1108007568553853078) (lf 8781695091172493295628) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1720444884563640414) (lf 8560199086184591867974) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12819112095) (lf 136349911810076) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309471) (lf 9371972926716181774420) (lf 105015911309471) (lf 105015911309471)) (node (lf 9371954918371161129118) (lf 8560145018799807512602) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3178789))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (node (lf 12416508069) (lf 128654940913716) (lf 12416508069) (lf 12416508069)) (node (lf 58829979623499) (lf 828747002958528520) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789404901) (lf 936849888703545382) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14027071633) (lf 1008923973335646294) (lf 14027071633) (lf 14027071633)) (node (lf 1433647) (lf 9371909859828724056118) (lf 1433647) (lf 1433647)) (node (lf 6510223437) (lf 6272568601973985820684) (lf 6510223437) (lf 6510223437)) (node (lf 132507191877809) (lf 891820490707484740) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101715631349911) (lf 8043744270026546003992) (lf 101715631349911) (lf 101715631349911)) (node (lf 135802505339063) (lf 126458870415456) (lf 135802505339063) (lf 135802505339063)) (node (lf 696345) (lf 7453232285785140805654) (lf 696345) (lf 696345)) (lf 2089201)) (node (node (lf 123705863954589) (lf 8486313016404165951532) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235326147) (lf 8486511197877514797142) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 7453277327278972731424) (lf 7181492323) (lf 7181492323)) (lf 3260721))) (node (node (node (lf 81000834017453136398098442) (lf 10200743947) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15637881009) (lf 9150539922645040398388) (lf 15637881009) (lf 15637881009)) (node (lf 1053962173398212802) (lf 6493992579054663139336) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 131407411765419) (lf 8560289140584953397286) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14295441555) (lf 7822122132363240767512) (lf 14295441555) (lf 14295441555)) (node (lf 12819226791) (lf 7822338323837052616762) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 828753600296828940) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 1044949475108126800) (lf 1859763) (lf 1859763))) (node (node (lf 120407060603027) (lf 8634103130781108699160) (lf 120407060603027) (lf 120407060603027)) (node (lf 136901614280857) (lf 139653681234026) (lf 136901614280857) (lf 136901614280857)) (node (lf 122060489244874) (lf 8191210135125922136086) (lf 122060489244874) (lf 122060489244874)) (lf 3482023)) (node (node (lf 6644129827) (lf 125355869110316) (lf 6644129827) (lf 6644129827)) (node (lf 125908377247941) (lf 8486529214475047567450) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603338648727093284) (lf 7453367399271520305184) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3391821)))) (node (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 8486511174787770613804) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023044291) (lf 9371999957110039068772) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777095) (lf 7453250307880231714852) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1433745) (lf 13690830859) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 8855464075059188760628) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465227) (lf 7231979435594699227144) (lf 5436465227) (lf 5436465227)) (node (lf 132507192058063) (lf 8781559999676346351658) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1237015) (lf 9150404799263056248856) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 131955086458956) (lf 3959873587) (lf 3959873587)) (node (lf 6376054855) (lf 7231979437793722482700) (lf 6376054855) (lf 6376054855)) (node (lf 16577781975) (lf 8560226103384309628990) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214846491) (lf 100066027552796) (lf 2214846491) (lf 2214846491)) (node (lf 434221) (lf 8855401042256591503444) (lf 434221) (lf 434221)) (node (lf 123710025162911) (lf 7453232287984164061210) (lf 123710025162911) (lf 123710025162911)) (lf 3227927))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 102266661453876) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047012361) (lf 7453115184498247565320) (lf 7047012361) (lf 7047012361)) (node (lf 9076870067985174806694) (lf 8560181053094384680996) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957257) (lf 16644104312) (lf 5435957257) (lf 5435957257)) (node (lf 3288703013) (lf 119858981978166) (lf 3288703013) (lf 3288703013)) (node (lf 16040714443) (lf 8781541966586139164680) (lf 16040714443) (lf 16040714443)) (node (lf 62129856913457) (lf 7674755358550294872112) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7896026202252887867526) (lf 7896125281440327368728) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416622757) (lf 128657222615126) (lf 12416622757) (lf 12416622757)) (node (lf 8120885333) (lf 7453178242589612261398) (lf 8120885333) (lf 8120885333)) (node (lf 17114783983) (lf 8560289158177139441734) (lf 17114783983) (lf 17114783983))) (node (node (lf 14966579355) (lf 9150539909450900865052) (lf 14966579355) (lf 14966579355)) (node (lf 140200551833775) (lf 9371981933915436531796) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510338129) (lf 8560181047596826542106) (lf 6510338129) (lf 6510338129)) (lf 3211559))) (node (node (node (lf 9731907717) (lf 3539321) (lf 9731907717) (lf 9731907717)) (node (lf 11879637129) (lf 7822338320538517733428) (lf 11879637129) (lf 11879637129)) (node (lf 129206509478091) (lf 7453178234893030866952) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712016103) (lf 7231979452087373643814) (lf 16712016103) (lf 16712016103))) (node (node (lf 1812127763) (lf 1144031961552699403) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 9372062982216054931510) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298487312) (lf 828747003226963980) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16174948529) (lf 1044942878038360132) (lf 16174948529) (lf 16174948529))) (node (node (lf 12416393353) (lf 8855401009271242670104) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361651925158) (lf 139653010145376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967193) (lf 828759098526138390) (lf 8120967193) (lf 8120967193)) (lf 1974497)) (node (node (lf 123705863938193) (lf 100067101294636) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161633475) (lf 9371954913417183887446) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 855785095008075808) (lf 15369789603) (lf 15369789603)) (lf 3424565))) (node (node (node (lf 112711552868493) (lf 1143997877296545816) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044936280432230564) (lf 8412679166894570913844) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 42336231399437) (lf 7305658325498614562824) (lf 42336231399437) (lf 42336231399437)) (node (lf 129207784521898) (lf 7305703380186586021930) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10537345157) (lf 94568200896536) (lf 10537345157) (lf 10537345157)) (node (lf 62125695672337) (lf 9150539925943575281722) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430150867) (lf 7305676342096147333132) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 1071984267011932264) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073868947) (lf 9150620972045170425880) (lf 120409073868947) (lf 120409073868947)) (node (lf 3959775259) (lf 8855392030659290234956) (lf 3959775259) (lf 3959775259)) (node (lf 1826911) (lf 7674737329858134196246) (lf 1826911) (lf 1826911)) (lf 3227913)) (node (node (lf 15235063971) (lf 136350985551916) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276964839618) (lf 9372026973210245202010) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 127558718603460) (lf 7674737335355692335136) (lf 127558718603460) (lf 127558718603460)) (lf 3342673))))) (node (node (node (node (node (lf 155659) (lf 3490133) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 8855355984270085161004) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276964839556) (lf 8855473106447699329120) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1892455) (lf 8560199065293870940192) (lf 1892455) (lf 1892455))) (node (node (lf 774704907479523460) (lf 1116978478555529244) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1400875) (lf 8412697181293080428596) (lf 1400875) (lf 1400875)) (node (lf 1495239061920055308) (lf 7305703361494888349704) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826572574823) (lf 1044936280029069354) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14295670937) (lf 9150359763266782461976) (lf 14295670937) (lf 14295670937)) (node (lf 11879702701) (lf 8855473085556978401338) (lf 11879702701) (lf 11879702701)) (node (lf 14430134467) (lf 7010555458514021908492) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 8781532989073698357310) (lf 8523800631) (lf 8523800631))) (node (node (lf 981886983952621714) (lf 94568469331996) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015911276699) (lf 8486529206778466173004) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701903) (lf 8191264178321450680342) (lf 69825498701903) (lf 69825498701903)) (lf 3244301))) (node (node (node (lf 2483101701) (lf 3408231) (lf 2483101701) (lf 2483101701)) (node (lf 15369347237) (lf 8855473077860397006892) (lf 15369347237) (lf 15369347237)) (node (lf 1035945575865442438) (lf 9371999958209550696550) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407143526567) (lf 8560081973902582349860) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433759) (lf 14362001419) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 9150620987438333214772) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 6375989323) (lf 8560145008904202862600) (lf 6375989323) (lf 6375989323)) (node (lf 140203773485231) (lf 936849889374634032) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84023517546408279781031942) (lf 8855274908481676066840) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550856883) (lf 123159530176596) (lf 12550856883) (lf 12550856883)) (node (lf 118211661586583) (lf 7674737324360576057356) (lf 118211661586583) (lf 118211661586583)) (node (lf 206716307161192) (lf 8560181070686570725444) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 4228112411) (lf 117658213859356) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705591) (lf 8855446078252865290324) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612367) (lf 882806692369694746) (lf 140202699612367) (lf 140202699612367)) (lf 3244315))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 15503515811) (lf 112162266251316) (lf 15503515811) (lf 15503515811)) (node (lf 565257) (lf 7305586267904576503816) (lf 565257) (lf 565257)) (node (lf 66528037642343) (lf 7453250308979743342630) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10805715085) (lf 1008918473160097803) (lf 10805715085) (lf 10805715085)) (node (lf 95119232770189) (lf 9150503894947532996662) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 8191291192222633558024) (lf 1712209) (lf 1712209)) (node (lf 1657386792661942320) (lf 882809992917844030) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 2214797335) (lf 7896161310237346398232) (lf 2214797335) (lf 2214797335)) (node (lf 65425170161687) (lf 125358956118106) (lf 65425170161687) (lf 65425170161687)) (node (lf 991319) (lf 8560009908611962896406) (lf 991319) (lf 991319)) (node (lf 17114587327) (lf 8781587038866296668234) (lf 17114587327) (lf 17114587327))) (node (node (lf 1318945) (lf 8486529180390187106332) (lf 1318945) (lf 1318945)) (node (lf 1144019320927797406) (lf 9372026969911710318676) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123710025113761) (lf 8560226083593100328986) (lf 123710025113761) (lf 123710025113761)) (lf 3162411))) (node (node (node (lf 221195) (lf 3383707) (lf 221195) (lf 221195)) (node (lf 12416589989) (lf 7896161325630509187124) (lf 12416589989) (lf 12416589989)) (node (lf 129206509461699) (lf 7231844327605877866504) (lf 129206509461699) (lf 129206509461699)) (node (lf 1925227) (lf 7453367402570055188518) (lf 1925227) (lf 1925227))) (node (node (lf 10403111059) (lf 1080987063388209163) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 123157785346106) (lf 11879702699) (lf 11879702699)) (node (lf 132505178579089) (lf 8781343810401557757964) (lf 132505178579089) (lf 132505178579089)) (node (lf 811091) (lf 1044943977549987910) (lf 811091) (lf 811091))) (node (node (lf 85232590831888008332066826) (lf 9150566928849641881624) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416639157) (lf 139653278580836) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275482) (lf 909828289865531414) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3219847)) (node (node (lf 1008894837821472912) (lf 9150422824656682041388) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5704884293) (lf 9150666042126304673878) (lf 5704884293) (lf 5704884293)) (node (lf 15772442787) (lf 999900283084193824) (lf 15772442787) (lf 15772442787)) (lf 3211583)))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 10773132750418740527108) (lf 8043744281021662281772) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6912925767) (lf 9372063005305799114848) (lf 6912925767) (lf 6912925767)) (node (lf 61029808136231) (lf 8781587015776552484896) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 139275) (lf 12080701492) (lf 139275) (lf 139275)) (node (lf 90068884532267570048622602) (lf 9371927873127721943092) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724033677) (lf 882806691161735176) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438291535) (lf 8560145027595900534826) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14295670917) (lf 7896017195049270280216) (lf 14295670917) (lf 14295670917)) (node (lf 16174686381) (lf 9372062984415078187066) (lf 16174686381) (lf 16174686381)) (node (lf 8043744303020015894674) (lf 855785093665898508) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114800375) (lf 8560181067388035842110) (lf 17114800375) (lf 17114800375))) (node (node (lf 1946378253) (lf 9371720694350722990108) (lf 1946378253) (lf 1946378253)) (node (lf 104466155454618) (lf 8855473095452583051340) (lf 104466155454618) (lf 104466155454618)) (node (lf 105784551419033653416149022) (lf 8781695096670051434518) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211535))) (node (node (node (lf 4630814725) (lf 3391851) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499013) (lf 9372062976718496792620) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047012421) (lf 9150666053121420951658) (lf 7047012421) (lf 7047012421)) (node (lf 131407143297191) (lf 999900283352629284) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187857) (lf 15033171979) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 9150666023434607001652) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 7674728314962298044424) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762366017710) (lf 7453340386469849055280) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118208171548823) (lf 119856968712216) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824083) (lf 131955623329876) (lf 12550824083) (lf 12550824083)) (node (lf 999917328870719638) (lf 8560199054298754662412) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905708339384) (lf 8560226106682844512324) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 6375858207) (lf 126454307012636) (lf 6375858207) (lf 6375858207)) (node (lf 11732696719070832476190) (lf 8634103163766457532500) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 9371954918371161194702) (lf 999900282681540634) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3211553))) (node (node (node (lf 1122439) (lf 3539315) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 123157382692916) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047094281) (lf 8559964864919107715080) (lf 7047094281) (lf 7047094281)) (node (lf 7584161893) (lf 882806693175001126) (lf 7584161893) (lf 7584161893))) (node (node (lf 11879456905) (lf 1008922873824018516) (lf 11879456905) (lf 11879456905)) (node (lf 96768634470540) (lf 8412679167994082541622) (lf 96768634470540) (lf 96768634470540)) (node (lf 6510223439) (lf 8781695088973470040072) (lf 6510223439) (lf 6510223439)) (node (lf 132507192074417) (lf 999903583229689918) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10268893321) (lf 8855392002071987912728) (lf 10268893321) (lf 10268893321)) (node (lf 101717107957911) (lf 136354072559706) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120967253) (lf 7453223278585886048278) (lf 8120967253) (lf 8120967253)) (node (lf 140203773386943) (lf 8781695128555888640080) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10625756950164884652048) (lf 6715425585324827770924) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13356277955) (lf 8855419057754612645974) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 7453232291282698944544) (lf 1859683) (lf 1859683)) (lf 3309867))) (node (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637880997) (lf 8486457135990288580660) (lf 15637880997) (lf 15637880997)) (node (lf 1053955576194228418) (lf 8191075019440519381000) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1630363545428901930) (lf 7674755353052736733222) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14161240211) (lf 1144042956669141003) (lf 14161240211) (lf 14161240211)) (node (lf 11745452199) (lf 131953878499386) (lf 11745452199) (lf 11745452199)) (node (lf 8855446076609906966672) (lf 7305649320498383061004) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023635) (lf 1044946176573243466) (lf 2023635) (lf 2023635))) (node (node (lf 102815008792731) (lf 8855446045267516456984) (lf 102815008792731) (lf 102815008792731)) (node (lf 136901614297241) (lf 139653412798566) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245066907) (lf 1071957876451164182) (lf 122610245066907) (lf 122610245066907)) (lf 3318163)) (node (node (lf 2885984291) (lf 117659287601196) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 8486511200076538052698) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727339076) (lf 8191210140623480274976) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 11611185315) (lf 8855401020266358947884) (lf 11611185315) (lf 11611185315)) (node (lf 56630687948871) (lf 9371981942711529554020) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608643271) (lf 7453232293481722200100) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 81605370723245044590002182) (lf 1116991672695062580) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204361732267) (lf 9371954894725486215220) (lf 129204361732267) (lf 129204361732267)) (node (lf 112713499443340) (lf 999900281473581064) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203907735787) (lf 7674755355251759988778) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954862087250788484) (lf 9371756720948718764056) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1466419) (lf 123158993305676) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 936849886958714892) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 8560199081786545356862) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805813389) (lf 8486313007608072929308) (lf 10805813389) (lf 10805813389)) (node (lf 483381) (lf 8265105231896812109908) (lf 483381) (lf 483381)) (node (lf 123710025195679) (lf 7674566195271317061658) (lf 123710025195679) (lf 123710025195679)) (lf 3326223))) (node (node (node (lf 13221568645) (lf 3244399) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 8264961099116549947444) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436399625) (lf 6272523563778688778248) (lf 5436399625) (lf 5436399625)) (node (lf 8781695141208057757862) (lf 8781505953182282924068) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5435957261) (lf 16107233392) (lf 5435957261) (lf 5435957261)) (node (lf 3020251173) (lf 112162400469046) (lf 3020251173) (lf 3020251173)) (node (lf 16040730831) (lf 7674737322161552801800) (lf 16040730831) (lf 16040730831)) (node (lf 9372022478413690945710) (lf 7453376415266868084784) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 118209782210711) (lf 131951596797976) (lf 118209782210711) (lf 118209782210711)) (node (lf 169328347856932) (lf 123159664394326) (lf 169328347856932) (lf 169328347856932)) (node (lf 9076798001593970114710) (lf 5903651740395191353366) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884563640382) (lf 8191291226307494019142) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14966595743) (lf 139648446742556) (lf 14966595743) (lf 14966595743)) (node (lf 140200551866551) (lf 8634112170965712289876) (lf 140200551866551) (lf 140200551866551)) (node (lf 9371954918370892693662) (lf 7674728324857902694426) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3195173))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 11208532105) (lf 131953475846196) (lf 11208532105) (lf 11208532105)) (node (lf 99740291233317385855918090) (lf 7010456377123196321800) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136904835916005) (lf 999900283486847014) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14027202705) (lf 1053959967663112203) (lf 14027202705) (lf 14027202705)) (node (lf 3288719403) (lf 9150593966940080570422) (lf 3288719403) (lf 3288719403)) (node (lf 7583965261) (lf 6493929530858903093260) (lf 7583965261) (lf 7583965261)) (node (lf 16175145169) (lf 909834889216999492) (lf 16175145169) (lf 16175145169))) (node (node (lf 101715094462601) (lf 8265105198911463276568) (lf 101715094462601) (lf 101715094462601)) (node (lf 100617327796375) (lf 128657893703776) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120868889) (lf 8781397859094644441110) (lf 8120868889) (lf 8120868889)) (lf 2089185)) (node (node (lf 123705863954585) (lf 9150395803058917769260) (lf 123705863954585) (lf 123705863954585)) (node (lf 13624729795) (lf 8634085150467459645526) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 7674638256163890004000) (lf 15504023779) (lf 15504023779)) (lf 3309873))) (node (node (node (lf 112709673787525) (lf 963853892201398296) (lf 112709673787525) (lf 112709673787525)) (node (lf 15637815433) (lf 9371900851529957670964) (lf 15637815433) (lf 15637815433)) (node (lf 1679437) (lf 7305649318299359805448) (lf 1679437) (lf 1679437)) (node (lf 130857656139978) (lf 8781650069469870669862) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 12147990675) (lf 7895909108658213191704) (lf 12147990675) (lf 12147990675)) (node (lf 16040452263) (lf 8855355991966666555450) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 7453232280287582666764) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 1071971072872398928) (lf 1728691) (lf 1728691))) (node (node (lf 120409073885339) (lf 8855464059666025971736) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622809) (lf 136355548954736) (lf 16711622809) (lf 16711622809)) (node (lf 122060489244826) (lf 7305793441184017317910) (lf 122060489244826) (lf 122060489244826)) (lf 3547567)) (node (node (lf 11208532131) (lf 126455380754476) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 8634103167064992415834) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474425541) (lf 7674728328156437577760) (lf 128108474425541) (lf 128108474425541)) (lf 3440973)))) (node (node (node (node (lf 1597603) (lf 3424613) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 9150593961442522431532) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023109831) (lf 9150666049822886068324) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777063) (lf 8560054952304818077732) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695889) (lf 14227767303) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 9150611980239078457396) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465223) (lf 7305766411889671651336) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485287) (lf 8191291210914331230250) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 47832447000599) (lf 102264782405656) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282405043) (lf 136353133035596) (lf 12282405043) (lf 12282405043)) (node (lf 6376054807) (lf 7453340366678639755276) (lf 6376054807) (lf 6376054807)) (node (lf 16577781943) (lf 8781587032269226901566) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214846487) (lf 102265050841116) (lf 2214846487) (lf 2214846487)) (node (lf 434205) (lf 9150548947436481200212) (lf 434205) (lf 434205)) (node (lf 140202833862815) (lf 7674593216869081333786) (lf 140202833862815) (lf 140202833862815)) (lf 3277079))) (node (node (node (lf 1351813) (lf 3375473) (lf 1351813) (lf 1351813)) (node (lf 10847144912193109417990) (lf 7822257255745224917044) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 663621) (lf 7674476113383164837896) (lf 663621) (lf 663621)) (node (lf 1908841) (lf 7674755351953225105444) (lf 1908841) (lf 1908841))) (node (node (lf 3288604689) (lf 16643981323) (lf 3288604689) (lf 3288604689)) (node (lf 26941055082509) (lf 123157516910646) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 7674755336560062316552) (lf 14966972615) (lf 14966972615)) (node (lf 62129856716849) (lf 8191264192615101841456) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7896026205551489900678) (lf 8265060162915189489688) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101167217918116) (lf 131955757547606) (lf 101167217918116) (lf 101167217918116)) (node (lf 5839167513) (lf 828750302432985110) (lf 5839167513) (lf 5839167513)) (node (lf 17114783967) (lf 8781650087062056714310) (lf 17114783967) (lf 17114783967))) (node (node (lf 12819095703) (lf 9371900838335818137628) (lf 12819095703) (lf 12819095703)) (node (lf 860289795624386718) (lf 8855491114249139077204) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510338081) (lf 7674755346455666966554) (lf 6510338081) (lf 6510338081)) (lf 3227943))) (node (node (node (lf 10268778629) (lf 3187075) (lf 10268778629) (lf 10268778629)) (node (lf 15637815463) (lf 8043699249423435006004) (lf 15637815463) (lf 15637815463)) (node (lf 120410282221763) (lf 7674539163777948139528) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175145189) (lf 7305766428382346068006) (lf 16175145189) (lf 16175145189))) (node (node (lf 1237139) (lf 1008926169741606923) (lf 1237139) (lf 1237139)) (node (lf 3154468903) (lf 112162668904506) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 7010456379322219577356) (lf 123709085573325) (lf 123709085573325)) (node (lf 1085498367650955440) (lf 1071964475802632260) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 101715631349897) (lf 9150548914451132366872) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361651925142) (lf 126459138850916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 991257) (lf 7305703369191469744150) (lf 991257) (lf 991257)) (lf 139654621692128)) (node (node (lf 123705863905425) (lf 7896026213243641315372) (lf 123705863905425) (lf 123705863905425)) (node (lf 15235375299) (lf 9150611998930776129622) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 882806692772347936) (lf 15772475619) (lf 15772475619)) (lf 3473717))) (node (node (node (lf 95118293049477) (lf 10470088732) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044931881714614408) (lf 8855401024664405458996) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535388872717) (lf 7453232278088559411208) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071985919098699946) (lf 7453277332776530870314) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12147990681) (lf 7822194189957278826520) (lf 12147990681) (lf 12147990681)) (node (lf 1369121227842879504) (lf 8855446063959214129210) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698586323) (lf 7453250294686092181516) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 7305793463174249873470) (lf 8121147479) (lf 8121147479))) (node (node (lf 837756402579759250) (lf 9371981900930087698456) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638576115755) (lf 9150539935839179931724) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690034775) (lf 8191246163922941165590) (lf 53332690034775) (lf 53332690034775)) (lf 3260681)) (node (node (lf 11476983971) (lf 139649520484396) (lf 11476983971) (lf 11476983971)) (node (lf 954875284410613892) (lf 9372063002007264231514) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 127558718603428) (lf 8191246169420499304480) (lf 127558718603428) (lf 127558718603428)) (lf 3375445))))) (node (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 9150503889449974857772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302181955) (lf 9371981940512506298464) (lf 5302181955) (lf 5302181955)) (node (lf 61029942616135) (lf 8781559994178788212768) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 918820095555379332) (lf 11543830572) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 58827831877675) (lf 8634058110177997701172) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082885) (lf 7453277314084833198088) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856897103) (lf 1071957877793341482) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12147990661) (lf 9371720692151699734552) (lf 12147990661) (lf 12147990661)) (node (lf 132503030849709) (lf 9150620990736868098106) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 7305703363693911605260) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 7453376422963449479230) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286173) (lf 7822194192156302082076) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 8634103159368411021388) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909938767) (lf 8560199059796312801302) (lf 52232909938767) (lf 52232909938767)) (lf 3260685))) (node (node (node (lf 4630585349) (lf 3424615) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 9150620983040286703660) (lf 12148056197) (lf 12148056197)) (node (lf 8486466157489704943750) (lf 9150666050922397696102) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 127008828350631) (lf 891813892295540772) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695903) (lf 14630469643) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 8855491096656953032756) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7449731147) (lf 8781505937789120135176) (lf 7449731147) (lf 7449731147)) (node (lf 140203773452495) (lf 999900284157935664) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 100615582834835) (lf 112160387203096) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388643) (lf 125358553464916) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068487) (lf 8560181039900245147660) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130793) (lf 7674755369545411149892) (lf 16712130793) (lf 16712130793))) (node (node (lf 6375596059) (lf 119857237147676) (lf 6375596059) (lf 6375596059)) (node (lf 69823216672815) (lf 9150593983432754987092) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202699612319) (lf 891813891624452122) (lf 140202699612319) (lf 140202699612319)) (lf 3277083))) (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (node (lf 12282355879) (lf 116560312827956) (lf 12282355879) (lf 12282355879)) (node (lf 7046995977) (lf 7453160220494521352200) (lf 7046995977) (lf 7046995977)) (node (lf 7584161895) (lf 828759099599880230) (lf 7584161895) (lf 7584161895))) (node (node (lf 11879456909) (lf 1053954470104891403) (lf 11879456909) (lf 11879456909)) (node (lf 97318390243469) (lf 8265096208204882935862) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465229) (lf 8560226073697495678984) (lf 5436465229) (lf 5436465229)) (node (lf 1657386792259289136) (lf 891817192172601406) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1677910025) (lf 8265096191712208519192) (lf 1677910025) (lf 1677910025)) (node (lf 11437512784544503578662) (lf 126458467762266) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 712729) (lf 6272631657866327261206) (lf 712729) (lf 712729)) (node (lf 140204310388959) (lf 8781650089261079969866) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 53328528777241) (lf 9150611967044938924060) (lf 53328528777241) (lf 53328528777241)) (node (lf 9371806279240076607646) (lf 9372062998708729348180) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15101321377) (lf 8781587012478017601562) (lf 15101321377) (lf 15101321377)) (lf 3195179))) (node (node (node (lf 352267) (lf 3408255) (lf 352267) (lf 352267)) (node (lf 11879620745) (lf 8043735278220454035508) (lf 11879620745) (lf 11879620745)) (node (lf 129207314800843) (lf 7305631303900850290696) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076604459) (lf 7453376409769309945894) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013723795) (lf 1117015861950873696) (lf 12013723795) (lf 12013723795)) (node (lf 11879702695) (lf 125356808634426) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898670284) (lf 6272613637970259607564) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 811059) (lf 1071965575314260038) (lf 811059) (lf 811059))) (node (node (lf 85232590957989897477251082) (lf 9371927857734559154200) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 136901614297269) (lf 128658296356966) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558297154224209946) (lf 936849887629803542) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227907)) (node (node (lf 1008894837687255184) (lf 9371783753541599313964) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 6778626117) (lf 9372026971011221946454) (lf 6778626117) (lf 6778626117)) (node (lf 8634112179769926238370) (lf 1044936279357980704) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244351)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 10773348927599370608674) (lf 8265105209906579554348) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 47834057990211) (lf 8634112179761805312100) (lf 47834057990211) (lf 47834057990211)) (node (lf 108203214782563847118798918) (lf 8560289137286418513952) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 253969) (lf 12080021515) (lf 253969) (lf 253969)) (node (lf 90068884532267569981440010) (lf 8634085131775761973300) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362968260804) (lf 891813890416492552) (lf 114362968260804) (lf 114362968260804)) (node (lf 110620845065368920025317422) (lf 8781505956480817807402) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 810733705035399300) (lf 8264952076524132401176) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 132503030833297) (lf 116561923440716) (lf 132503030833297) (lf 132503030833297)) (node (lf 186922681647172) (lf 882806691430170636) (lf 186922681647172) (lf 186922681647172)) (node (lf 16712130791) (lf 8781541996272953114686) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805813403) (lf 98966515908636) (lf 10805813403) (lf 10805813403)) (node (lf 104466155389082) (lf 9150621000632472748108) (lf 104466155389082) (lf 104466155389082)) (node (lf 105785658228184424395685918) (lf 7010483408616565243930) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3244303))) (node (node (node (lf 9463472261) (lf 3441003) (lf 9463472261) (lf 9463472261)) (node (lf 125906229502117) (lf 6863008549512073887796) (lf 125906229502117) (lf 125906229502117)) (node (lf 4765294601) (lf 9372063010803357253738) (lf 4765294601) (lf 4765294601)) (node (lf 135805189808295) (lf 7231979450987862016036) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1140957193) (lf 15301640203) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131685) (lf 9372026952319524274228) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 8191237149027105013768) (lf 14027448523) (lf 14027448523)) (node (lf 8855513644349823500462) (lf 8560145030894435418160) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 118209782161559) (lf 123155503644696) (lf 118209782161559) (lf 118209782161559)) (node (lf 6863008549520194945170) (lf 136353669906516) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568553951382) (lf 8781559983183671934988) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2089087) (lf 8560289157077627813956) (lf 2089087) (lf 2089087))) (node (node (lf 10805829787) (lf 128653330300956) (lf 10805829787) (lf 10805829787)) (node (lf 96114251522628260181950494) (lf 8855464092651374805076) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 8265145767599913156766) (lf 7453340374375221149722) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3244321))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 125356405981236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 860169) (lf 8781325793804024987656) (lf 860169) (lf 860169)) (node (lf 8121032805) (lf 891813892429758502) (lf 8121032805) (lf 8121032805))) (node (node (lf 14026940553) (lf 1117009264881107028) (lf 14026940553) (lf 14026940553)) (node (lf 95119165653132) (lf 8855401025763917086774) (lf 95119165653132) (lf 95119165653132)) (node (lf 7583965263) (lf 5682272791614206427148) (lf 7583965263) (lf 7583965263)) (node (lf 16175194321) (lf 1044939579503476798) (lf 16175194321) (lf 16175194321))) (node (node (lf 12416393367) (lf 9150539907251877609496) (lf 12416393367) (lf 12416393367)) (node (lf 105015777091751) (lf 139652607492186) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510256153) (lf 828753600967917590) (lf 6510256153) (lf 6510256153)) (node (lf 1148553160883421374) (lf 8781695136252470034526) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10625756950164884619280) (lf 98967589650476) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13624713411) (lf 9150566962934502342742) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 8560036935707285307424) (lf 6913040483) (lf 6913040483)) (lf 3178801))) (node (node (node (lf 81000833945388945089052676) (lf 1105931) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15637717129) (lf 8634031088580233429044) (lf 15637717129) (lf 15637717129)) (node (lf 1053962173398221003) (lf 8560009900915381501960) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1630361895557480490) (lf 8191264187117543702566) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10537345171) (lf 1144046255204073483) (lf 10537345171) (lf 10537345171)) (node (lf 12819226795) (lf 136351925076026) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898670224) (lf 7453223273088327909388) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023603) (lf 1071967774337515594) (lf 2023603) (lf 2023603))) (node (node (lf 120407194837147) (lf 9150593950447406153752) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416622745) (lf 131957099724906) (lf 12416622745) (lf 12416622745)) (node (lf 122610245001371) (lf 7305766419586253045782) (lf 122610245001371) (lf 122610245001371)) (lf 3350935)) (node (node (lf 2886000675) (lf 119858310889516) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 8855446081551400173658) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727339044) (lf 8560145022098342395936) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3195211)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 12148056227) (lf 9150548925446248644652) (lf 12148056227) (lf 12148056227)) (node (lf 118211393151171) (lf 8855491123045232099428) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108608643239) (lf 7010528450110397169700) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1187975) (lf 12214255627) (lf 1187975) (lf 1187975)) (node (lf 102815948431523) (lf 8486529193584326639668) (lf 102815948431523) (lf 102815948431523)) (node (lf 114362968211596) (lf 1044936277747367944) (lf 114362968211596) (lf 114362968211596)) (node (lf 132507192090831) (lf 8191264189316566958122) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 954862087519223940) (lf 100065759117336) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 3691421747) (lf 125358016593996) (lf 3691421747) (lf 3691421747)) (node (lf 6376054867) (lf 1044936278015803404) (lf 6376054867) (lf 6376054867)) (node (lf 17114783959) (lf 8781560010671462629438) (lf 17114783959) (lf 17114783959))) (node (node (lf 87971467575436) (lf 9150395794262824747036) (lf 87971467575436) (lf 87971467575436)) (node (lf 483373) (lf 8412679184486756958292) (lf 483373) (lf 483373)) (node (lf 123710025162959) (lf 7453223280784909303834) (lf 123710025162959) (lf 123710025162959)) (lf 3162391))) (node (node (node (lf 1155205) (lf 3285391) (lf 1155205) (lf 1155205)) (node (lf 1368103) (lf 9150404814656219037748) (lf 1368103) (lf 1368103)) (node (lf 860231) (lf 6493884492663606050824) (lf 860231) (lf 860231)) (node (lf 9076843046387410583718) (lf 7453367401470543560740) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2214731785) (lf 16107044875) (lf 2214731785) (lf 2214731785)) (node (lf 24741897609229) (lf 116560447045686) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 8191246156226359771144) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 7674737344151785357360) (lf 1974385) (lf 1974385))) (node (node (lf 6715326495144419672198) (lf 136349643374616) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416622771) (lf 125358687682646) (lf 12416622771) (lf 12416622771)) (node (lf 6510272597) (lf 828747003898052630) (lf 6510272597) (lf 6510272597)) (node (lf 1720444884563509310) (lf 8560226107782356140102) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10671579287) (lf 8412670146501176623132) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866543) (lf 8855473099850629562452) (lf 140200551866543) (lf 140200551866543)) (node (lf 9371950412022486253726) (lf 8560172040397571784730) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3227941))) (node (node (node (lf 1677860873) (lf 3449251) (lf 1677860873) (lf 1677860873)) (node (lf 15637733541) (lf 136351522422836) (lf 15637733541) (lf 15637733541)) (node (lf 113813212455107) (lf 7231817306008113594376) (lf 113813212455107) (lf 113813212455107)) (node (lf 15638257893) (lf 1044936279760633894) (lf 15638257893) (lf 15638257893))) (node (node (lf 7674638256168252833928) (lf 1080981567373705302) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 9371954895824997842998) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 7453160222693544607756) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175145137) (lf 936856486981271620) (lf 16175145137) (lf 16175145137))) (node (node (lf 10805780617) (lf 8412679151501408124952) (lf 10805780617) (lf 10805780617)) (node (lf 135801968320663) (lf 131956428636256) (lf 135801968320663) (lf 135801968320663)) (node (lf 991329) (lf 6494019608349008805910) (lf 991329) (lf 991329)) (lf 2040049)) (node (node (lf 88521223381137) (lf 9371756731943835041836) (lf 88521223381137) (lf 88521223381137)) (node (lf 14161600707) (lf 8855446079352376918102) (lf 14161600707) (lf 14161600707)) (node (lf 15772459235) (lf 8560081971703559094304) (lf 15772459235) (lf 15772459235)) (lf 3375413))) (node (node (node (lf 95118293082253) (lf 1008889888475185176) (lf 95118293082253) (lf 95118293082253)) (node (lf 15637880969) (lf 8043744285419708792884) (lf 15637880969) (lf 15637880969)) (node (lf 44535388921925) (lf 7453223270889304653832) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857656139946) (lf 8781695105466144456742) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 14295474323) (lf 8264843990133075312664) (lf 14295474323) (lf 14295474323)) (node (lf 16040583343) (lf 7896161328929044070458) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 828755799320117260) (lf 6107603027) (lf 6107603027)) (node (lf 135255098540210) (lf 1044957171689521246) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 102815008776339) (lf 9150611964845915668504) (lf 102815008776339) (lf 102815008776339)) (node (lf 1116994424628740248) (lf 139654083887216) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 122060489179290) (lf 7453367393773962166294) (lf 122060489179290) (lf 122060489179290)) (lf 3178761)) (node (node (lf 11476967587) (lf 128654404042796) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 9371972930014716657754) (lf 125907840311429) (lf 125907840311429)) (node (lf 125909316706469) (lf 8560172043696106668064) (lf 125909316706469) (lf 125909316706469)) (lf 3457357)))) (node (node (node (node (lf 873787397950718084) (lf 3457381) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 8486529189186280128556) (lf 125906229436579) (lf 125906229436579)) (node (lf 963883583311200390) (lf 9372026978707803340900) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 135805324288199) (lf 7010555471708161441828) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1302663) (lf 14228185172) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 9371972909123995729972) (lf 129205167055019) (lf 129205167055019)) (node (lf 6376005711) (lf 7453340364479616499720) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994831) (lf 855785096081817648) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 84022336846697872777953286) (lf 7822257240352062128152) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550840499) (lf 139651667968076) (lf 12550840499) (lf 12550840499)) (node (lf 5839052823) (lf 8560145011103226118156) (lf 5839052823) (lf 5839052823)) (node (lf 16577650871) (lf 8781695118660283990078) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228128799) (lf 8264979100320919928860) (lf 4228128799) (lf 4228128799)) (node (lf 368669) (lf 9371909876321398472788) (lf 368669) (lf 368669)) (node (lf 122610245099727) (lf 7453250302382673575962) (lf 122610245099727) (lf 122610245099727)) (lf 3293463))) (node (node (node (lf 1613957) (lf 3408241) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 8264979113515059462196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047094341) (lf 6272568599774962565128) (lf 7047094341) (lf 7047094341)) (node (lf 62129454243941) (lf 8560199067492894195748) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5436088337) (lf 17046757502) (lf 5436088337) (lf 5436088337)) (node (lf 3288702989) (lf 125356540198966) (lf 3288702989) (lf 3288702989)) (node (lf 16040714439) (lf 8191264170624869285896) (lf 16040714439) (lf 16040714439)) (node (lf 62129454063665) (lf 8560199074089963962416) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7896026205551422750854) (lf 8412634115505134338072) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 136353804124246) (lf 1499191) (lf 1499191)) (node (lf 794711) (lf 7010483406417541988374) (lf 794711) (lf 794711)) (node (lf 17114783935) (lf 8781695123058330501190) (lf 17114783935) (lf 17114783935))) (node (node (lf 14966579351) (lf 8265105201110486532124) (lf 14966579351) (lf 14966579351)) (node (lf 1144019321196298414) (lf 9150639019429028773972) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332689952801) (lf 8191264180520473935898) (lf 53332689952801) (lf 53332689952801)) (lf 3260711))) (node (node (node (lf 10268844169) (lf 3219847) (lf 10268844169) (lf 10268844169)) (node (lf 12416508041) (lf 8265060178308352278580) (lf 12416508041) (lf 12416508041)) (node (lf 129206375243971) (lf 8559982879317617229832) (lf 129206375243971) (lf 129206375243971)) (node (lf 16712016101) (lf 7453340380972290916390) (lf 16712016101) (lf 16712016101))) (node (node (lf 1269907) (lf 1053962166686400523) (lf 1269907) (lf 1269907)) (node (lf 4228243499) (lf 116560715481146) (lf 4228243499) (lf 4228243499)) (node (lf 132505178595533) (lf 7305604284502109274124) (lf 132505178595533) (lf 132505178595533)) (node (lf 974947) (lf 909835988728627270) (lf 974947) (lf 974947))) (node (node (lf 828750302635278472) (lf 9371909843336049639448) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076626847213796245654) (lf 128658162139236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 7453277321781414592534) (lf 1794139) (lf 1794139)) (lf 3162371)) (node (node (lf 725166411895472272) (lf 9371765739143089799212) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 8338874188302428700867) (lf 9371972927815693402198) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 891813892027105312) (lf 15504007363) (lf 15504007363)) (lf 3359031))) (node (node (node (lf 112710479093893) (lf 10469212171) (lf 112710479093893) (lf 112710479093893)) (node (lf 1044936279761125512) (lf 9150548929844295155764) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1495239061920104516) (lf 7674593206973476683784) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1957999) (lf 8560081977201117233194) (lf 1957999) (lf 1957999))) (node (node (lf 14295474329) (lf 7895981166252251250712) (lf 14295474329) (lf 14295474329)) (node (lf 11216124826914795126800) (lf 8486529196882861523002) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916739) (lf 8191120057635816423436) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 7453367415764194721854) (lf 8121147447) (lf 8121147447))) (node (node (lf 981871590655615122) (lf 9150638986443679940632) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638576050203) (lf 8265105227498765598796) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034767) (lf 8560181045397803286550) (lf 53332690034767) (lf 53332690034767)) (lf 3293449)) (node (node (lf 12013854883) (lf 7822338316140471222316) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878448541828) (lf 8486529217773582450784) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1044961022799544484) (lf 8560181050895361425440) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p41454 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43d603282e10682357c6238d5919ae02e41bf81ef056643ce3e2828ea1e3034c27547eb902a1faa3f3c2e10092069484b87e71ff542067fd816921021f023f3c7bd109e1f9a877ce5121db0d046b24a0d8b062832875c85d0f4143a6427885f0f6e1ef43e882110476439e31f82fea1cb06ec86050e38036003420050e1836202aa86fc12d0a61400e801828e9eeb00d47ba50dd85e21ad286dc4bd0c75436615e80b31fed435e0a08060a1ab012411d50d3872e2672868c04d00c1433e060849f0129433632384f0a1971e4404a50c982aa0182863c15d00c143160c38162a117012484550c381aa12c405550c181aa42fe25980aaa06340c403850bd83d608e285dc309015540160279004a1730d047fd50b7830e077a85ac36906b520963078849104942ce0018058a1630b747fd47ef90be1fba857c2e5015542b618780aa8fab02543ea8120a157014417380aaa1530d0480650a7851e001c0b150a5804601c2851d0470f911d963b28094a14301140a18120a12b026484a509f855e0bf284ec78b0129426e7fe823aa11b423404a484990c221243745099874a2b8a848c0452121425e1bf83aaa12b12340435093879a107a848c02500b1423e0a180b705ae40327f9c0451fe54036022902d102a1f0411c800700064032816c0450efe1e7c816508d8f221fa641b87e8a117036c0d1806706fe0d040b1907920421e92844c8150f99420e0d280652105421e0fb82cca10b037482a50838756058c3f59081902a1ea2818d031012941fe3c68094a0fb41240e4507ba08e1e1283cc0db023d41de27c857d0ac941d617483c2970b2fcc2298b848513019c1445073872a2baa838d0210f5d41be41b87caa0db01b4835c7cd102a1e223fdc0c7058e40f23b7c76f0ff541a637c8724a0cf219c404c8611011419681087c890ab215c42a4fb58f2602523ffc8610ffd1f163e28fb505f9418e0f79039a0723fea830c7030b061cda82fc6411ed9407e062901e90c721944318fe6a0bb12d4055505b898216ca82cc0c30f29415e04c8ff0a0ab013c0de8351026d414e0ae80cb03bd41461459003812a400c3e3504f90ba1f12826c14300b1412e42787bca0931ebc823c84f0ef541162dc81cca087011c04a87d502492c165828395154541061e78496a04f1f1c81382fe8f07217c3c14ff59fea0bfa81fcf61103140f601c8084a077019c02481ef205e40e614590378f7640d642f87c6a067012481750318f1621743c04795805e02123b7c0950ede1e523c7c78f012940be0f7823a9f5b00c47d6502d80b2000408f502b80da0bf4814c783204f217c3e85025895e02aa811c7d501294086427879a8fab1e6c427878e8edb1db43ea501f832a3fc280ec85d0f2d1d860238760a037011c01280b702863fce02c80951fe61dda80cc8370f4d3ede7db82fca01340243dc50178346047a80ac85d0f71404e42f87a2a007217c3c647698f56072a3b2d0030f251d8606d80950f161e343c787610eca1da43d587a30f36072c0b2857d0241404606e8136a01f1e7441b87bea01b047c02c900b8f2e402642e8776a00f00bc802c15100c1400e11c90018eda1f027ffc867105b21844164ffd8f8202543b687929ff707bc11c4ff981ca06127fbc2fd1feb02543e78ff390ba1e2a7f8c0370109210e43586c30ee71dcc4214fef818601827f6c54511fd3d8e2978531097a16c21e0c6f91ec50efe1e080a5077d1f8e05383c28eeb1dd43f1420183fe080437b4feb825e0d7a7f4c079092d3f9e37c87369fcb214c3ecc8610fb13f8e0e083c3015216d27f0cfa3003d3f7e38287368fbf21943ef4fdd89f215927edc11d0691212e42586e89003215c400480790ca201a7ecc80710ca21423b8c7710fc20d227ebc6e91016215c4254fd5871a0e3c19582a49fa73f4437b47db90ae1f6a7e8c0190036179a7e7c07903b6065a7e6c2ed05493f2e1f9848e9f93118424744f18e661b0443188651079139e273809d09e13f1e006801b07f907e60fc81f707213f161c683911f8707dc7e0c2ef05493efe19c80e1021d3e161ea8f849f7b12dc1ea84729f7703740874fb99f62331c21b8cb49f6f1ee47dac85d0f9d3ece25e81bf0a5216ba7d8c449086232e27d7c05308421c6c20f4fad809a032c0ab80609f5720dc3ce4fa98842185630a861f0ded3e9e18f833c9f4b028c00f4fa383f207ec37b452d8e3614b402984b708413e8602984b7083d3e7e25c84729f3b1c3438885ac9f37032c0d8815103bd3e6626080aa9f2f1bac378852e9f2b12cc0da85ae9f271c3c39641e781ba04420f0c1e7013207827c8c5c51f1f12cc2774f8d814a078a7c5c0d106253e2638687150cc53e1e17586b29f0b12dc23545338a661bb42964f83896613bc04c85b29f0308a43014f7f836a077a7bec52f0a5a1c6c7bd4f73879e3dca7bdc4b10b63014c1e684208b5b16c405385ac9ef312c42774f77896616ca7bac04d019e01827b9c487095e11aa7b8c4b1083d08ce119821f003d3dbe0fe82a29edb1c942f78f6b90a6206e430881a9ed31bd4376836904960d7a7b3c4530ad13d963168f569ec71c9439a88511ec321944314f5f81da05fa7aec9b107322bb27adc39f13f13d6627f8501003d3d5e0fe82ed049d3d562be84f90ac53d4e2a2855716693d4659f853f16b12e0e26a84d91705) (q (ReplayFast.packedGroup 6 0x1f067648daf1f5a1e6e6f480db034601943dc802f018602f402690d70f351ee6157826b1c611e6e0f782d700920134145903b0f921f1c302884f10be1e6c3c68121012a145420a849921191e9e718826b1d911e763ce8da31c9239f46af87a580ca06941bf82e103de0d0414787c710be1f9484b479d85b21a243ce87a51b3e356467e8065034a036c1a087930f3f386c1358e808f2702cc024804d03d60af401482390f821ee440a885d0f261dac3c4879f0f9e02540048071024a0bfc1e4840f099614547498f711d291e9616c806703de1e9469d8cd706fe0a3c3e487c7109e217c3db87bd0fa2359415980b303de01241358d4d005240bc17f82110c7e09dc6c347a5868207bc033804905b21e9467082b320711e961a081ef00ce012416c837f220d1e7616c8e451b36354c67a8067034a0dfc06d82b3051a1f3440a87a902c606247d68dcc8d130134061802f06021a246cf8d5921ae0d042c3879d106e1efc16c8e81009209ac85e8e1a8d130b643448d3b068207bc03380491ff61ef442787c905160abc6cb826b1b511a260f7806700920b641bf828f0f921f1c427885f0f7a1f4434480bd217200bc061804d1aca431c6a1468980920b647fd90ef068209ac84f8d4c8b0f0694024834120f10c0601780c3009a39146cd8d5300ce0dfc0d28301018202f47368dcd0d12435c2c346899aa6036c1bf806701860b64147903d03da061c70a908304d643ba2c3c0db008e1f243e6884f102a1e6c3d4812102d2145428e855f1cde17147ca4301860205041a243e39c2a09ac7284345805e01347f743019aa6036c02381a51c8a0dfc03380c305b20f8c0c38795207a0ab43e487c70f9a213c42f88150f361e343e887e50f5241e4090809502d20d1427c85870ac6203c40b886d06020eb4344873287c7354c06d8047034a0dfc03382d902c61e943d3884f106e1e6c3e59079051e43bc0f6826b1c2908ee1f1823b1cbe3ab46d78e8b193e35c40a381a3017207bc03282d7009243dc01b81a3017207bc03282d70092061c0ca8de90f42424402c91031c62009c06480791dfe3c4421a844d1e0e3c541e685f907fd1e8606d81a300ca1ddc42e87a106f6058a881c0b921ea0a2c3e3885f0f1a1eb43e8809503960bfc24c85b9099a1adc2778f10a1eb02e402c80271dfe0ab4044848d21e943de881903b051618143e487c7109e217c3bd878d0fa2016404a82ff004e102c87b5103855a0abc7188039010a032487ac44b1e2142ce00e801b046a3f2c08b509380b2009c8498efea11b10947835063a19e16fc3c5885d0f56073a822c2ad203d410e032910284770f8c11d8e491c8a31f46cd8d5300ce0dfc0d280db208605a40b1904503163732822c1870abe02e4022806705b2031481e87c90f8e213c42f879b0f1a1f9482280951cde12640da8147024214542db904d8e5e0eb2822c7c710be1e343e4884f0f36441281ec067051e0a340f682ad207a3852203c7c90f8e213c42f879b0f1a101c0905043817201141bf806705b21e943d3884f106e1dec3e5828f051a000c156901f209a37323cbc147034a02e4022837f05b241e43cb885d0eee0114033902d102a1f34859828ea06f40dc82181250b161e7c3f583aea06f16242c3908d075d08ee1f1804905c240dc87783411a76357c6238d5900ca069405c837f03de0a3c3e487c70f9a213c42f88150ef61edc3de878d0f5a1f443f287a904760254302849920c6157c87a8d85221a350c18183ad05fa1adc344872f055a0abc6c48d4d0d6600e404d80a5010a16cc0c39044a21b03140da9109832a44060ac81dea1eb02e404a90cf0952360c6bc8f7b088a35da831c0b900ca05a40b380d90002061c02c8141006e043c198833b1a9a0abc106503785c2012481b8c5b1b46367c69d806703de06a48478ffb1b261ef442787c9203e0ab4145503785c201240329109034a0b848808e7c87c70f8c81b906321de43d47248e4518fa366c6a98cf505b2019c1bf80b9034a036c01182b3051a1f243e387cd109e217c40a879b0f1a1e240368187031237340ac91051cde07842e2844b1cd9441605c804505b202542c38147024143d61a090f51a75418e1f1906307c601940d291051c92391463e8d5319ea0b641bf804505660a343e4884f0f36051c83c5105834a019402482e1220a321c73e8d5f1a120dfc0f780db015e008c14787c90f8e213c42f87670f361ef43c68009024a08fc04a84118792104428a86050932442e75a842780a6109a882c2e100920194882910986fe07bc883c28f0f92213c3de8ffaa20b0b840d29101a202356287cc0d309dd101e2c3809487c7397c7568daf1d16327c6b88d1d00920b5c03281ef0172068c06d802305660a2c81d87c90f8e1f34302884f10be20543b3878d0fa21e24004809505fe01c41f1840721ef133c77f8f071ef63c4281bd0f9206e418e6cd8da319c2367c02482e100c60acc8315037a1f201940d290f7034a019417090371cfa357c1bf81ef01b6440e0b49081a0de0a3a81bc2e1034a40dc06d90812203320c05c90ff828e403287ec5b30b6a43ee2818578a1030b8402481a500ca0dfc840503785c201240328d5919ae0dfc7fd82b3206e0a3287cd0f91b360d0469d50f980ca069487a90f79c9239146a98cf505b20dfc06d82b302d20a34837d06f0f4d) (ReplayFast.packedGroup 6 0x203e40b880e900b205c40247f9902e1fe2418c845106120a642288288fef21143fb481f908a207a3b5c8650ed520ae432882a9047219441147ed8fda20ea40ac8151071204e41b88128f6320dc3d8476390be1d8a3dac85f0f691ba642686e88ed7211c37440098ed600223b3c76700111d8e3b180088ebf1d7c00447c1816e01143e04ebd86fe069416f83aa8fcf012485847d181b6011c80b47cd867600f40ac810e8f8f00ec84a47c58366414a3dcc03d1f7d1ea60298f708f2b033c7bc478d81a63e423bdc0511ec9093e028824e8843014c2104137809e04da09ec04f027904fe027813e8277013c09d4139809e04e2211c053084510960298424883f014c20f423b829e42120e6c3d51f4102560288f5680c308ec0e68e5f1d5a36bc74582d700ca07bc87b8de9017a018468e82b303120a2c3e688150f1201b401180290f4e327a030cead21ee37a46d7819b1d1601940308c9f012a053c76441558f8a0a2a04ac0dd006e02f40f782d70092013c09b8099037e3c4c04a82ad20ae061c0a480bd22061dec42787af0b7a072a04ac1ef05ae0124145903b0f8e181442f878d012a433c2548f111e0e3dec2228efe80c301840aa8ec880c300bc061804f00c10d0e3dc8ec88607013c80341cd8476013c3ca81cd0606368c6438e491cfa342403281a5008a0b841bf81ef015e0a3c3e387cd10be20543c687ad0f52025406e8ea30686374c0c48167029e04dc0df87e71d790d0e02781b102a604da181c2d921ee0c0c6cd8ce11b3e364c03182b303de4322181c1a5060601241a18c8319fa374405c8023031205243e0d07d00b10d0e02481a500ca0b64027837f03de0d0c06e828f026e1f243e387cd0132029c427885f102a1dec3c687d10f1240bc05c8095212e420481c800100b21f048625081817201940c39081218a0acc0c490a505fe11d426386b709d63802862c14919d14206024909100b20084011810f067633ba817c2d918d2431c61d47c1856642e2181c06505b2391463e8dcd19ea0dfc05c818900460acc3e041cd8f2a08ec0e68da3190e392473e8065034a0dfc02282e103de0a3c3e387cd10be20543c687ad0f523a8c1818dd3016e02540a780dd016e01940278137037e431475e818702ce1f9e2bf87a38292072a181c04f0362054c09b80d921e507363ca823b039a367c7228c8300ca069402487a31ba20c0c3dec14f1d011e462f1801e860703740278137029206fc74b80a7013202e418185bd039d0c0e05c82d90f5e1ec442788370ef61e443e98059219e0c0c0138e950d6e3a4424684ea8f4742043c5c1531d0116161368e98839b1e5411d9105039a16141a184d1829e36a21a1c1ef0092050403382d9034a0dfc14787c90f8e213c42f87bd0f1a1eb43e887e5029e378464880b7039e0c0c3f3902f012a0eb426885bd0686113c34384f08b0b053c72841cd809e161402481ef0f46316c6c980dd026e04ec6d481bf1b7e029c04c80dd006e067c05c806705b243140c3910d10be1f1c14582ad055e02246cb833b022a443c04a878b10ba1eac3e781cd060616e42df86b709de36f2887c4fb093e36f42468512a21b1eb4883c1490391431601b810f20ae0cec16547a383de012403382d9009e06941bf828f0f921f1c3e6884f10be20543de878d0fa21f943d480dd026e04ec0df87a3017202548178605014e02940d282d9075a0bf4181872f0d1a0ab435b90570d66061c7a3858b02cd1e8e0df80dd006e069416c8c69197e02f48678095075a32f4254858b1966059c292818702224254289458580ce0b640278c7d1b36373405c81a506fe037409b8099037e39bc2c2885f0f461f1c147903d000e43122c2c0450f1a1eb43f28095075a16140a481cea20b08ec87bc14b210143ce06290b7207142060d89011809e40423cec0c503bd1e5611d87951b46392473e82e103de1e7468480dd1ff6374c058818921720adc711826b1d453fee02781b102a204da3ced0811d451e5611d82d91ff61e546cf80650f3a374405e90d719fa062487b90f31d0143de01080331c360af481550f382aa013c06e813701320182874c26b1c35435e8408e80a14f01243e490e90f8d1e5616c806703de1e743ca90a719c2364c15990c985161f1c42f87d12119429e0f782d9214e344c6f090c781660acc0c490b8a12f425c1598d12a14f07bc85382b3055e42f61358ceea14f055416c806706fe0a3c3e3885f0fa21f2442787b7211a33a405990b90062429a85cc06706fe0a3c3e688150f1240e4000806ca11b0b6484650a7830e33a406e810f06620cec6e4802904191e563ca909fa10236a23cac1ef00ce012416c81a506fe0a3c3e387cd10be20543c687ad0f521e5481c816701b2420416c804f1bc2053405e81cd026e02540df857f1dd51e5606181870f2a0ab484090978f8e217c3e882d91bc2423605e82fca10300bc061804f219141e614587cd102a1e2485b806ca0db0acc1578ceea073019c0d2837f2102058a7fdce451b361e746e68f95817a0dfc16c8f951ca13fbe03387b10f5a20dc42f87cb0f46429a7cac06704d638540f682af21e51e7602781b102a204dc006879c8f8341b4146479d809e05440658060847708ec3ce8e5f1d5a36bc7458d7105ae01940f78fad1bd202f43e08d1d0566062414587cd102a1e2403680290f4d))) (q (ReplayFast.packedGroup 6 0x68c83f86870f16330a818c141206100ce01990d0a063032c7a8502f9a523ab471e46e980120504374834518d140b60a090168dd301840d9800902821e72004c00901661ba46748fad187540ae0ad879aa04f1a44661501b8b92078a80bc5c903c93ee677686091ccb1e2c777400983e60b54374800919d231a415985199cca1462733c1bd202100260f7804905aa019c7d68c3b0566211c14586050f924224810904b04720cfc87b8c470346036c0908fb50a2a105424c8cb3084e0f241e68009005632aa732c18d1d591ba60f980611cca31a473386e90a3207bc16a82af0516240c3e4904b0cf219ec11c87430de60cfc1c883be9ccf056c6f04e65836603140ca81df02ae056464847bd85aa409c14545198a323722374c2cb0a3309ac6f044cd8e9a0bdc1e243e38fce403c3e8438185ee02aa1a3c379077907ce2668dcd017a01841f18c7d03e633d41598189004601b43c28e51208e01640a1823b1aa507ce72880bd05aa0e8401b823b1aa607cc1578fb91c2907ce0a1819b1ef21ef470a81f30eee0164013844f089610e47328e711cda399c2fc848d051b0f341ff41f381b64074827884f051a0a2c3858519070207cc1a387750dd1401e064848d011140162fc8fbf879a10027dcc26d089e39c27c8c3770ea20efa7bcc1ed004a1f3e14590a300b10f8e2668dcd017a0b543e78cf5056606241f18ead805207b43f2c06d20d60a2a3e7c34502b639420aac067055e07b40aa44cd80c213347288cf50f9e38540d9823b02b209ac6a98c7d0fca034c736826d089a39c23f2c02301660acc0ef818700da1e14823814700b11f3e05982b305aa00a40f6828b0f9242243db8789041a0e7403647cd87a60f4437b47bda05a1f448448fab05161df400180588f27016480587d0899b1334728478b85ee1d0c1e244cd80c20c060d981590f3907263db87c880c3018418081c91b4639f475681ef05be0dfc1a1c33f0f2d07260e4830100c213341a18e8b1d0233f46e88d9f03121e2c70d81a5067e1e4c6418023109a1f046ac814101ba00f419d8197021d1e4e67e8dd11b3e0624874878b85ae13460598029057a3de2266c06106020d0c6cf81c919fa1344745833f0f16320c2668e808d97034c27444cd804602cc0d2806505ae01243c987bb20021e0c7da84990f3e386c266806f08ea131c74a80d309d213ac2e28e97089e12b474c86cb1d351e7e05990150f9e0b5c15e82fc8f270b5c19f823903d6386c266802301660b5c15f8f78899b061c266478b8f3e02cc16b802903d60af411c87bb0f0601b40c38f9a89a33a2c1ac8d59067e01940d280db09a2320c05982d721fd1dfe28a84248813012411c87bf20023eac7da81250932145400484090792107c74944d185ae09ac3c98e1a899b03743e64343860207bc16b81c900c20cfc1a18ce105660d8614587c920961f9a1a1c1ef05ae0d84147828b06fe0acc68e41c98602018419f87e506860c04030833f099a367c7458c83034a13446e8884d1ab21ef40a481c88d13061c04241c9867e21346ac8e8b01720b5c0e48239000607ac3e080591c36061c3bf8f910eda0ab484641c9867e21346ac8e8b01721efc80090150f621dfc3e781c9212242340c38e1b055a3e42268c0b905ae13443c582d701723efc268ce8b034a0cfc87f8d58899b0c0416b83430092018419f806703de1a242688c9f1b5e37a405c884d03361f9c6b887bb0f7e400402790350f621dfc7da828b09320abc71884cd028204bc84984391e0d133615680371f22061c0a480b91f72072c06484cd1e2113460f782d7067e1f9c3dd87bf206a1ec4147828b06fe0ab41578c5b1b26365c05c884d033e34ec2688f91030e441a7c8c0dd0072415c3dc810f02720cec38f835a8d130cfc0f782d70fce1eec81a904505150d0e1808061067e1f941808061067e1a241a190d68f3700bc8684343a13e07bc16b87e70f7640d4147828b06fe0d0a344c3011f5a018434483591ae23a2c3cd8dae8fcb3ab46d18e7d05be0dfc0f78797851e0d863e4904b04710d661ac86ef06c10c06030833f1b36397c7228e4906fe0b7c1808cf505660a343e587e91d790c066cd8e5f034a391416f837f1c92018419f830118fa1e5c6a9804f07561f9481a803701ba0a3c14681e9000e07b4156801f210638540c3903d011603247c8833b1ca13efe0d8879d832a1e727cac7cb0fd20eaa180cd9b1cbe391472480c306023e5401790051b993ee602290f49f6303048314fa9835a40da203c1ab080d1d860d3876082ab0b540aa4fa185be42e27c8c01121653de6031902a9ee3018c86c4f6580c640c27adc04921353d5e0298fa89ea300c48684865833a406a296c52d0a5d218616f903890bf18f47dc485d9ea63d4242bc0532185213e0ce90a0909b0674847484b80c64292423c2dd207521162258fb080b3011402c416380ca058a11cc049047101c603180708517019c145416580ca05920b4c06502d101b6031806c82cf01940b3423f809208fa11ec0490479049602381248243011c0904123808e048a08fc047023d1156034845480df018c037407380c601ca41dc4d708fd0a3e033828e851b019c14648399eb626c241bc8571095209e42b88268fc3215c3f0481d90ae20723f9c8610fe51d9e42787668f6f213c3db481790ba42723afc85d0ebd) (q (ReplayFast.packedGroup 6 0x161474a80d302b207942e2851d1d2d1616250849f1d36133474b436181660b5c13587c51c36061c0f582bd005201b43c287890f6e412c3b6821121aa0bfc31f82771d3107ce6cd81f31c890c0603087b906c239246d18e7d190e0c046e987cf0b0a3aec3e780b703360194426877f109f0194208c0db0821213606482dd03de012401080271d66123404482ad0516211c81a860520fe3dec2058eb488230b740f7804900b21ddc80e9015102e1d7c090841120651f3e0a1877e8b0b02dc0cd85850eff08ec6af458581b601942c280251c4611341368ebe8b0b0b740f7804900b21ddc80e9015102e1d7c0909033093212741e485150c0a442a209c4b109d10d863dc806106c239146cf8c8305ae019405c823b1ab2068c06d83011ba2104c70d844f0b09104e0a1804903d6424401288650eee1de43b18499203a40541e4812121aa14542098605084e3a4a1e3c7c92106408419f87d086c30d843e787b900c240ac1e38c5b047634ec0a1819d05621dfa1e3c36120561f3c03083c7029208ec01b819b01921e74426877f055a02140448187091a418c3ce80bd109e009c3d08058909f09b471b477f817a03240f7804905aa019c14588470f7a1f2481a86050d6e411c810907f00b212640008027081613ac2468d771e421dfc427484d84761056158819b017a07bc02482d500ce0a2c83788470f9240d46c38605204241fc06d884f0932145420a84251e650d861b080c50f720184835884d18b636f411d8d3b02861e7422690531b2d21361b080c520d61f3c03083c7033602b40f78049047638f40a18d83109a3534226826d1b0d424e1e683fca11f00741ff5071a0f21dda835c0091b250d863dc836118b6112c6de436186c20f1c0a08e3d9c7a09b4225844f1e850d863dc806120560d8462d823b1a76050c3ce8d97089e414e1368dc086c340ac3e78061078e066c05e81ef00920d8411d90530286360c426906384da3532426c2d500ce0abc426505384da38f63ce844b1c79213614587bd206a133c83f4361833607bc16a823b089e361c0a180db109a1e7419f8e3f0676414c1b0502b80c200241808d929f2316f428e81cb20e204823e7c1f31b351ee60ad83448ed3205c3b446e985ee1aca344c0f5042e007a1e3c009017a066c0f981ef00920b5403380610d12026c04c80c3019232f41e3814106a21ba47da908920d51ba624f84a1197e330c3a683c4878f00dc05e819b03de012416a8067078e0d1e7da900121120d1a1e3c23b188e036c0cd81ef05aa127c2508cbf19861d341e3814506a10f1e1e383790722411418f832d030e043a344c06103e6002411d8037017a066c0f7804905aa019c8158c4701b61ee40a08689197a1ba43c790210242147465f81c10966170c3a290fc8dd30d4411d8c4701b600dc0f782d50f9e0ab40428187208a0de41df87430e8a1ba23e7c49903de0b54423828b0f7a18143e486b70d0e4084661812105ee1acc28e87ce8d13019c1c085c11f6a205c84487ab0516072c15686888f730184004823b2056311c0a28f9086c300dc0f780850f720ab419f83609f2301840f98009047640ac62380db017a066c0f7804905aa019c1a89063030e41141bc908305160abc7c8506380c207cc815835120c53e4663b833b1f210e0624c849f093a128465f8cb3198607040298380a11b056c868508383361f243e59035204240643d8907f02ca072c24c855f0afe16e465f83bf03821d342d78cc30a2a12ac0908cb30a52311a840c49f19861f3e3a68cbe86a30cfc1a883e3188d1ba665f84ad1985063633d85d70bca08d2004c1f303de0b5400480b90dd21f3c67482b300460a2c844878903191f3e374800903e601843e7809b01a602e40f782d5210642047748d1305660a2c3de90890f1213544255081836602e416a823b20f21e0484082b3004606360c6806ca10b01640118d12a10706cc05c82d520f21ddc02c8023089634a283cc1ef202a413c1a3c239051e0cfc1a347cf8dd2002405c81f303de0b5403090790282056468982b300461f3a83cc1b303de415c83c8d13047642060a38cd6a0f307bc0d990570f3a33bc689826d089e34b2837c0b903de211c32387bca0af02e416a80670566008c83c46e98dd2415c6f0506b868e0a3a82bc6e900c2002482b823b028e350a831c037010a1ee416550578dd200240f980611bc21e746e4803901720b5411d8d430346036c82b82ad20c603242258e00a0c708ec6a180db03460124033808920c60704701851d02423eac3be90cb00b2127c0138e01091a37ca831c3e3067e036c0d181ef0092019c2258e01091a37cc01380590f161ddc703901d202a205c3af84ab024240cc24c83c91bf214543028426a0af07bc0248067108e0a2c30287c9206a408483f8121093210e428a84251bf1414e0c38f9106f241160b1906f051d1ee619d87b907223e42374c0090dd2018281ecfa3046940ee25f85b08dd306cc3748159032a40e6062901b2063112c774479d81720b541578f788dd306cc3ce4519832a077a004c1f305aa018400486e9206233a463482b301661462818c141206203040598c3b1a523dd46908d1303de0b54135906d19de0a2c01687c90f6e08442f5903784ee34b2818c1b303de012416a8067206230ec159884705161ef43e49035209608e419f90f7188e) (ReplayFast.packedGroup 6 0xa3c06c87c920961f042658ffa9c930b740f781871c7a327c1bf828f0f9240842c38c470362052c0ef4e3d9cca0b740f7837f051e1f248258f9b0f8309c42bfd0ef0fcd057642682dd03de019c02480090f8205746e08e3d193e31a41bf908b1fde0a3c62381cb0f9640d402785b9203241fc0b384990abe15fc65f81bf1f6602ac65982eb0956330a71ec0091ce221340048e65005e422c6e9851984e235920aec7c1109a057464f8c3b2116311c0d8814b0a3105763e0884d05ba07bc0ae8d1d06fe2184845828f01b2335c3e48ffb1c47412c265415d82ba0654711415d909a06540ae47c18012213416e81ef00ce01243e08e3d1b82392464f837f051e1f243e5903520421fa483f85870932311c02780ab037e32fc24f84ad197a330c369904d0efd39267248e7184e2344a724cdc1030e0b740f7806700924164156828b206a41fc7248e6584e23b22724c04d093202ac0f782dd030e4164156828b0f92412c01780870ff6392424682dd04e209d47148eed1daa17ac01681c89c9339240df82711dd6127c7744e498fce09c48764e3d8f82061c42682dd03de019c0248e23193e0dfc0d2828f0f9240d4810907f0b0e1264623804f21c1388e42682dd03de019c0248009009a388c68e837f034a0a3c3e49035204241fc2c3849921c2335a711c2dd03de4164156828b0f9240847cd82711d92161c6b24923834a068c6b847c1909a0b740f7800905d61f0464f837f051e1f241c786792042248c2c38c47029e32423e0c2dd03de1f0468e837f00620a3c3e490210b0e335c6e9c14d21a11f060c387c09b8306940cd8de89b47061c7f8415d85ba07bc024815d014a406a0aec0a503be0024175806702ba37043e08c9f1b46330a3e0c30520b105767888cbd06fe3e6c0ae835921de0e3c3e04dc180ce34746978da386fe069425090029abf02bc684c02300b133be05484e8990f03442e484e8909f001c3bb80590002000c430400786fe0b7c875904f109e001c147484d909a3942559c1b305d2031c16383130ea61f92432c2651c29213e1bf81a502c52136004802118fa113c1398e708fcb0f0c3e7c3c5064a0e423e0c679156500860108e508f7b0ba40e090c08f43070418041c983da0a2c0e482108f3b0334868478982220464070833c8eff1acc35885dd0cf51a1e34b80aa804309c4004c02100123a8a2c2c0dd027d132e19f87e6882b1e0c3d640098042002474044118f9a10021b0c4c108290c0617b8f9883e712f4294842480e7175c33d40618bba18da004c0211b520c040a081f303de0b5c03082b3051642243c480b300ce01240108009033606242c28fb506c201cc0158c911daa3dd477484cb0f790c060108da903e607bc16b806105660a2c84487890f961ec4059806700920084004819b0312072c7da836100e616e424c84750992324477480cf09d101860108da90042344c00481f3004201841808c910292066c2088d650efe06f401b80bd00ce0b5c024844b1dd21a1c0428089030e123476a802700b21ddc3be9015102e1ec43f390330932072c19f8fb90b721b54277468783de019c16b8049055a0a2c3de88470f9240d4825907f0fce1a1c19f8e648f3741240e5441188221dfe06490308ecf12f420f441181b600dc0cd80bd0ece0ab40428089030e1e8402c802708963b542468ee88603030c017830102824342180c301000200240f9802100c210440cd80bd05621d9e0f7806705ae012414587bd108e1f2481a86b70c0a408483f812109321a1c28e8eef1dd610563a686e886030084208802103e6002415883008823030c3cd814d1ac90c0602480bd00ce066c16b81ef051640d483f84990f92408406d81210ece145420783c9083e3b7a010c061060200847248da31cfa342403284151ba6066c058877f190e1f3c011823b0822357a3bfcd091c920b746d18dd3031202c43b6826b1c451db615b8eac882b39f46d18d091f5a321c05780230476357c0d18147109d0d8601180af0fc90086180806103e60b5c1b080bd0042367c67081ef05660a2c3e49047047634ec20a8c5b0046050c02c4415817a367c0f782d719c20acc145826b1b2e00a485382771b810086010841519fa1db40a1877e8edb008c0c4819b0f81105616b81ef082a008c2c244158476335c0a1879d19de09b420a4021817a008467e8c83031209ac3b680291c351ee623e806e8edb0b5c13b826b1d32386c0f582bd00da1e143c487b720961db410890e721a900860cd82d703de00843dc8001028a2194426818906f64112426d0bd017a0552010c2d700422134432c23b188d213605e823b19ae0acc0c48ead04d63532010c1ef05ae01243dc802110ca2134067908c90cb036c0cd8065017a30ec1598189051641141bc83c6909b07bc05e82d704d641b43de8277109a0624756902f0d7e38fa426cd2919de0abc3de86bf206d1ee60f780bd05ae161461d90bd03de0b5c157828b214e40da2c2c0bd03120acc3f2436183e60b5c180806106c2367c6708d9303de0acc05981b305161f2484490470f12161462d802300b2212c3de814109aa415c0698dbc8b0b09ac3e28d97030e3ab21b0c1f3060201840048cfd1ba20d846418585028e1dfa2c2c361190602cc16b85850eff08ec6ac4585804601643bb901d0366019402481a301b61e4c0908817067e)))) (q (q (ReplayFast.packedGroup 6 0x43ac3da87b1024213240b1816506f20ef40e081b31d2e37442be81ca8993061c04282ad073a08321e4c0071d02001c426818b0012367c74583c9099233f2265c187031237440a780d10362077a264c02300b21df43d881a505c242a46ac82651c36132419f814f01ba43dc09b8dd1037e06240e585bd1d2d0f2674583c91b3d13260f59091201208e21e4c0c705c206948548d59009e0194024826504e6386c74c81eb004a42443bb8779202a205c3da90d509321814304860b1d363a4c17580ab037e3a5c24f8e950da63dec74885eb04220e8e156831286f70c7419e418b800e0024641815d84e23a02003c84d0012001c0ae837b0316338401182dd03de01643bb904f0d1d062e1bd8da9018e0ba416e82651b2e42440c58777033241e20c5c2e905ba019c0248f7921220ab43bb8313102e41e40c581c11b7d0dee1d183c906f6066417482dd0f850e8e1e4837b09920e8c06381a703360ba42658e03009e1d843de84bd1c0210d46fc44c983320ba416e907121210f261bd819905d20b7483c8777212213221bdc69103de0b741e4837b051d1f0e83c877721091d8602781bd01551a463488777202a1f9c19f82dd03de413c14582ad051e0de406382e906261d4c1df4691a122016400084c9018e0ba416e81ef1c521fec1638269030e41141bc83130db61d4c1e183bf037a0cfc77483e3089a361a264c26504e6113c71f43a3956638a20aec007109a00240ae8daf09921a443b083a30eed1d866848ce08ebf17140f24691800e0574004884d0992338416e81ef07921a3e14582b71b2e09946d444c99b5e13240cf8d9307461ddc8488d97032a1fea1d1c2dd03de405482787e707460a3a264c4c91b2636a4347907d212209946cb468f818e0b740c387fb1b2e3de41568ff0899336a40638daf05ba42a469d819502a50576003884d0012057406380d1099234746f4818905ba1db471882651d9113266e082dd03de0dfc1e4828e878f053c08741538362054a1a3c1bf026d054e0a981de82bb001c4268009068e0f1c0d28dc102ba347401180590eee4054207c7e7067e43da0aec1a51b820b740ae901e878f00244268007068e0b740f7806700920f1c1e4828f06fe347401180590eee1de43be9015102e1e0c3d887e72066126419f90f71bd2062403781cb08ea16e42648f1109da1b4c36c8f170c123c521e4c2dd00ce01243e49035208e412c83f80592066126401380230816181469085b11a450f1e004884d000e0f1c1e48ec8880f0bac368831287930f1c1e482dd056a3de21e3c2dd03de019c024837f109e0a3c0c387c9206a1fec823904b20fe424402c90330932009c20586051c6e16c471c434785ba07bc1e38d7106fe213c14781870f92411c84880591a9a008c1a343c785ba248c80683411d92036c1e383c984ca38c21e3c2dd201a0d040f78067009200948488777203a405440b875f024240cc24c83c90a2a103c30284271e0d0d1e3fd8cd682bb0ab41638f791c61001e4268009000e057415c418b895a127c6e186d31b7905760ae8099019a031c06880d5187631a465e8189068e066c17482dd03de019c02480db208a0de41de83c3067e1f447d590cb094242020aec15d03160d1e623823b1921062e0c58c90860706243b6826518ed0c060d987a7030e44020c5c0db03460ba416e81ef00ce01241808c69031641141bc83c705160ab41898351077a070465f8761095a127c66186d31979062e180818b18d10c060d182e903661e9c0c3834703660e0480d8cbc82bb057418082dd04e2101c18145bf8bae17ea203c1891bc10c0616e827106023e6c0c383038eda099c714430183660b74180876d0f4e3722180c18702ae077a0aec30302ba0c0c02681bd05d202ac24c82dd080e066c0d38e0306021ef425e8e071c0237e430690330f861fb434786b904ea3812203c04d037a0ba43e2415d9ce209c4265804d05d20b740f78067009205742038d430f8a07046c28e650f1e3ed4865904b211220543d887e7051e0a2c0e5833f06f20ab42df83bf06263ba439786b70da61a446c44e658382361405382e9095a12a424f8d891af23ba436987950eaa1dfa203c2710996013417482dd03de019c0248de10f8a07047758761080e12b424f828b1dde3ba41568e498da60c4a3e2c0ab09320d1a0aec27109960ba416e81ef00ce01240c38da302ba0ab405381c10516211c3e490350c0a408483f85191b0a12b4254849f1b1235e477486d30f2a1d547c3451981b6048428e8eea880f1f2c80c80db080e0592265c19b0346350a181c4cb060639c21a3c2dd03de019c02483468997132c0c385190f4f06cc17482dd03de068c06d904506f20ef419f83e2899706cc17487c51aca0b740f780490346344c0aec04d00ce416405582ad09324142003c84d05ba07bc03380490012057406680c701a2035462d8c9f18d230ec6e08cbd06fe06247f79045051e001c0e58001206a1e0483f84c900dd0576004815d0573316c1388da882bb21340f7800902ba132c3d38e49193e0ae47d04e4985ba1db413382711c5137261338d4c8f4f0b740f78187031231a46f4803106fe0a3c3e490210f6e161c6a180dd029a099c0878dc9066200a415b820c89970b740f78e490996327c1bf908b051e311c3e48e2321ed132e16e876d0f4e0b740f7837f10c2) (q (ReplayFast.packedGroup 6 0x7bc0a081df03ca061c0ca85c5028e359487b833f1d92059c68982eb0da60e8c7d0402781a208fc0528199036206d401381471ae1009e13982dd03de01241bf818b051e1f2482587a51b0a361c25684a91b1235e481986d30c0a0c4c7bd82ad04ca35dc6a68027039108fe068902c82cf0b740f7804906fe06940c5828f0f921f2c82590190fd208fc0b383af0b161a347a343038012001c01080d102820c0c17481b309910e062f386f6860703440a08381080e06640d881b506063b22203c14103be061c76481ef009206940c5886101b2036c77487931aca127c09c85291dd50e0616e81ef0092019c2038199036206d41818f111e26127c7da908905160ab480f8d1d04ca0adc718430385ba07bc024837f03160a3c3e4904b06060e02203c0d105ba077c0c38195080e0b740f7837f10c20a3c06d87c92096103c66b876d04ca353224ec0db0ef9101e13285868703360c24f8d8486070d043f340918042001c0048761012231a46488c5b0606327c11d8145188d0c0e18182dd033607bc024814106fe062c3d2828f188e1f243e5904b0fd207bc16e80dd0702013c24c80d5015606fc65f84ad19861b4c3bf875509dd0e0605282eb026e330c19f823f0d1a0eba181cc91197a127464f82dd0702031c181438183360e02181c30318750e0616e81ef0092019c1c0907f1f6a40d4800828b055a09cc20390d519821824661449d833607bc02481410316127c24e8cbf19661e9462380dd037e14a409c40918012024400347c182823d423c9cec91dd23b7c24e818a81230504048476180420b740038141001203447d68c5b0f261d823d3c2e906251e4e16e81ef0092019c0cc81b3036206d464f8c47197e0dfc06d83410efb3ea4821476183be061c0ca8c3b0eda31dc1328c908d1f09c462d45879a3a1db47184343997a09c47744021800e008463e8343029237322bfc3d907ae1bda1a1c02118fa001c0a08343017602bc7368cf507c706543be43439ca20024003802118fa01146cd8141068633d42bf81870b0e397c11d83e28b0f0b7c3b688648aff03440a983e3828e354a1a1c0d1203e065428c82c71efe077c0f08e5f0b92385473781991cda07b424f818b80ce0b7c1bf9002812303347a840078012213400380ad0122062c6cf8343190602dc05d80af1ba23a5467e901f032a0b1c80d8e1b036606c40f58e8b1ab20d042c3900f04710d0e004815d0317001c04880ad109a07bc0c580b7017602bc1a18d931b7a338480f8195055a1724145901b03c21f240d981b102b2412c2bf8dae8687001c0c580af016e0244056884d00120d0c67483e31a3a344c0d9823b02b2335c0ef81870f4d0f8e0f7837f051e1f24810904b0b0e103c66b4343800e062c05d80b7011e0244056884d00121d843c98e011bc20ba40f7823b1a86036c1f1833f0d1e061c82283790db60ef41df8313014e1d541a147938366065428c90388ec3001c0c580bb016e21340f7809100121d846f48e0106fe0a3c3e490212096161c8198d431bc2053c1c786db04e624943238e048ec307bc80f8195055a0a2c3e4902120961f9c19f90f70ec21e4c3ded0ef1d911e4e0ac877d8b9207823b0cf110b0e360a347c2e904e63814223843b1be637e43e388568bd71f341fe4343810613b2180c4b10841062e004818b057107262f581c88317001c056884d0012062c1a1868f187602c46348c9104760c04623468f84e21a3c17480ad0366055c264c1e50eaa1f921a8c4fb0a250d0e1a18c91006e02b411d8c470a3231a405f8cbd01b60ba41328c7703de023c04880ad06a213248228379077a0efc05381c10e5e32fc04990212096048481985150a4218142128cb28993061c6d18087055a12341458cab0f9200b43db84c88a3306cc8844343806e02b46e980ad01220d0c138808f1bc2146405f8ee904e201343de82e903de359477580db07c6411419f8379077a0efc05387610f920a2c156875306251d86810904b024240cc28a85210c0a109476f4519809a09c405680910686378405f8ee90f7a07bc6d182ad05161f248108271011e14646b24343832a0d0a347cd1301623782049c093012202b43e4883505160ab418986b70da6409a2c7c8371016158a1e4cde1017e3ba21a1c1b304e207bc82c82ad05161f2482582750fce40cc19f8fb88317001c42680090686062c34783c9187602c463443c9806209c41e4418b868621340038093011e0244004876118d202fc65e8c9103de327c1bf828f0f96204c3e4904b031603740a787e720660cfc09b813b014a029c0df8cbf0b1e09cc660458f8a2a18143048cc30da61acc39785bd0b1d1d8601b82711d920f260f7809106fe0a3c3e4904b015a1f9c6e990ec868700244268007012202b41e48343192202440ab826704ea1d8468e8e311e2a02d401482b703923c442f58f751dfd1d860f7837f051e1f24825840f0f810d0e0f7809104e2327c0c5837f068643da1e4c1951c7a0f24648468f9a3a02c46f443c982a609c40c5c1ef193e311c1bf858720ca0a3a003c84d0012001c0c583c90d1e3a02348c4f70ac51a3e6cf823b1ab2068c06d868f19fa008c02c87770ef243ac3c1869100da0e5c0b14691830e06246e880d103664402347c23b1ab2036c0d182e9018e099401b8e1b03d6009484887930eee1de43be833f203a) (ReplayFast.packedGroup 6 0x7a7d0c14b02713e6e2b78f849f3300fc1ff428b88b20a2a7bfc19701be06127bcc83110191f5e41587d69ed7214c40d85ec9ec713ec7a3c71f0ded1b9e37383349e4317442f64f178a0615cc49185348fbb0f9c32785ec8dc7192c371881f0bde1b7c37387251fca0cd2371c7dd10b20cd437187249e2706cc6c94f118b023c1c37286e10cd23ffc3994f078b0234ec75a4eef88c21252775c7f9104121362fe85fb0082213275fc71f0a553af622d84929d771a0c2e888610cd13ad62c085629d67020c1664ead9dba32642178ee69d47390c72886671cb13a6e40e88409d3308841644d5b9ab6391c1a08e9e9d2f13543604e959ec21cd2749c7170b5d3a4633f87349c3f0e941e04d05856e0abc6824ceb99d60acc70f4e8b8ba217ba740c4530cd139f622985629ce3114c3374e6f89fa15e2309c6130ded39b63b986c08eeb0d243ba872490b7088416747718ee221a23bac77510b5399627784929cbf20dc4344e45825e13ec7b185129c7f080c10286f69c7b0cac71cc6f7040a0e423eac0db0fa938de03484a5102d380e2dd85c11c0538c60dc838702f938a638087349c47034470dc1b3015538560688e07836a02aa702c4bf084937ce17282c11bd307dc151486390c621426e9c64b1ba317cc6e6cf6b0e493726282852707b21bda6d1c04f1b45370e28187909b8317442f844a9895219aa6dfc6c31b5f1dcc42c4da9a0ce15926d1c0530a6536066bf8d810c1235426cfc03d0229366e04d81e482c7068c06d81629b2f41ec0364d9385de02aa627c0eb0309311e6278667188d1f5602387d49b13010400f4d878bbe361638e86f69b0701ec16642ffa0520bfa6bbc1b701ca04fa6b8c4bd0849248e25b89229ab3067481181229aa706e41c382ef077935363358d4387420a141c54d3b901e21b440688310d0619a436f873294870f0c1c287e486e71c4469d8373073a267457080ff15be14dc3ac8ae486e70dcc69d8a3a93cf290c1cd89e69a770dcc69d484390861cd269dc39507321c444c78a4901fe291c29b875914990dce377837301fa0cf469d8399072e08844c24d3b933a0e7c11089e09a47173c2f74d098c22208c40c4cbf84420cf2659c5030ae9046606f817c822704640068112993f1a0c39a4c838de217ea63ec2ef078931de2c9846c98b713f42894ab389821aca491c3d50841219631e88618bda101640e882e87f70fec0088404909f00ec245884d879e0ff241ac6f30c0120561f485ec8fdb118404847e98cfe1cca3f3c71f0a691f4638f835c8f2f1e5c33647cb906219ba3e4c6f10bfa17ec02083d107f91f1e1f986008f8b1c7c097835c8f870a6c1c8466d8d0619b23e0c5d70ce91e9623085728f2f20ac3f847938e3e04bc297479182ea15d23bec5db003d1db62c085668ecb0bbc1e1476187c217b23a5c5db0bb2007a369c4fd0ae51a3e18390ac8d1b076c0e980aa8c5308a419e4623853619da2c5c5d70bf9161e14d838a8adb1fdc4064519863e0e2a265c1f70549132603480630901131e0348067082912a642a882e8903135c240449d8e960e3220ac5d10cdd103e01e833c881313dc2b443e38e2e1d3a1e4c0c501550eb61e6841e874700ec043437f88de41042394343836a034c85f42c78bba19d215ccd2f0c1a348a147c02f010d0a2e2cf81ef8a0615ca0c0c1b701ca05f20b3c56d1ebd05762ee86b082a701b420a81ca8177053c09b40938dee3e8c00f85d90469024628185910ae5009e06f81af031e05f2010c3cd0a521d9a004c17d030203b42b940078012001c0108e4502ba320c01381491ba1015e05484ea804f3a040ae8c830282009c05d80af1d2a0f8c67e402782ba320c6cf805719fa008c0488d59047643dc2658e8b067e0b841328e1b03d608e401387bb09321e0c0378475098e321c74a409182ba051c641405781a2019480f81950a320b1c0a98e8b1c36356449182e103d6009406d83410811009e032804905c206943b24021800e009c02b8020811f06c40f2402180120ae404980270042001c0048091011e324401380ad0f82001a047c08f05ba07bc0a0827118d20514623823b01ba327c1bf828f0f961fa475e83ad067e1cbc09b80a5014e06fc65f873119861b4c3bf40918126009c00483c9012209c405f8cbc8127024c1d1412583660792049c02105ba07bc004868f012643dc11d8271067e059c64f40938516009c04780ad00420b740f78007028200247d68c4701b6049417481b303be061c3f290450e5e0de40498e230779049606d81ef193e049443081b5216d0a2e0138009051602fc1a143af897e0f7a092c2dd03de327c65f837f06820a3c82187c90f9640843f481250b120eba145c0270042001c004828b01223782145c14105160e8e7d68c908517023c05682dd03de09c46238cbd01b602d461d901f032a14641568c9f05163dfc1a087c9197e408428e8124812309c463440278012001c048802702920e8a203c083032d0e8e6f08273089e3812181c6d309dd08fe2f287908393188c31486f682cf0dfc3cb40278122008416e80070282002401381670362051c69d41679b5203440ef8187032a0994670876d1b2d009e00480d1000e050418180270366405a013c009000e00840488303004e059c0cc81b1036a3b2416e81ef0092019c1bf90ef1dd612746b2416781a2))) (q (ReplayFast.packedGroup 6 0xfac6e04f6b873a0e7c4ea48f391e6154447c4eb98e0e1bf43818c2a9d6f035406885ca9cd719343238651182539a621a88ba90bf39a442f48459cd221146634e698872414a5c7cbb907d62e3a02cc02300b139168078122851f030c1474e3b806203740a681109c6f0a641674d9789fa15d26bfc1bb023135f637b87cd1af7178400f4d79953a0e545814d75879a1ea26aec61b201135660fe8fcc80b302bc6cb80589aa303b42b881849a9712e42b785b29a83039482a4d278bc6117c33a4d0981ba0d3405d4c8999122c9429d8b58991314dc2a08b2e990b06f41e246ad83ea093a355c6ab01521ab263fc29b059531ee2e78d230d0a342263ac2c3189300ec0424c458a7a150c2a48ba691cf00d486848d98df6173c7b587248f6f183480c42118f0a1edc10847bb8f7608e246bc55f0b5d234e2b7817e919f143437b48cba08e13ba45fc75b09d522ee45d8441088e3cda45dcf23089a3c923cdc19d016e1e6a45acc6518d610a4633405180a6014438d8636912310cc467479b82861e6c02c4071857a01c23b7c5d50bf5136e3b784da910307ac11c48758d0a183a3bbc053009e1bc437585348db31bd437785348c73133c64784451da5133e21c842b1919010e2678043112218e443a88810af6368c02684310a361ddc81788d302b21b623bbcda30eed21d6029804d10be15ec6d1804f196a311465c85bb0a3a234c3bbc5cb0e56056446c855d10e918e6448857b1b46014c0278439089635ec0a3851d10ea0dd40ac88d90b96155c4694043917e10e4267857b1b46014c028804f0086232c6a84043899e18e445f88b51176028c04b8053009e010c46b8d5d088a113c05c82d71aea35fc36a826d0b9213ac6a58d41090e00940a481a11af2016471b877691af133c2bd8da3119522ee2bd8da300a6113c21c902f11ae234c45d85bd02b237fa46bc53f0a8a0dd447348b5917e133c2bd8da300a6013c82688b50872358c28e88ba916b22fc02984cf0af6368c027804d116922fe45f84ce919b10dc2218ca8917f15ec6d18053009e013445f8c451197147445148bf8af6368c28d88a29177028c04b84ef11a61adc2ab903511b11b662de8c6a8c73133c2bd8da30146025c029804f009a18e444886d9191e310436d84ef0b92057c8278c608db322442bd8da30146025c029804f009a413436c84ef116b10e46b1851d028e21d42e4815e9123014c82c88798872112c770463990f218e2440c053009a10e442f8431198d21e626780a30142025c36d827309de099418987590b920ab443c8439099e15ec6d184cf009e013428d843711b231bc6268551209e232c1b780ff11220e744404879812e028c275857b1b46014c027804d10f2311465c851d11ae194446c487988ea014c437848d089e014c0278dff1c7635fc69380b702860094848907b00e121be222844f1e4918e617c8053009a09cc422863910f232d231cc4370872331a267c63910de133a43dc2dd206521c638f8e4490df014c437843910e221e42e18eb9089e09cc79d487980a6414c139844b1d6d21be21c805300a221c44378e6b0b8631ea438cee30896170c770486f85ae21c405c844f028e112c43781a9215121be3ac87550142027c029886f078a21ec431836910f121ee1b4887a90e3014c0278d7d0896170c6bd486f9e12170c78544cf8c72014c027804d119a39a442f9059117631ec65a8c45197209b463a81eb0eb61d542e3827318ce32140a280bf10e222fc43784cf116922fe02680530142027c64e8369078921be16b819d00860d0411c886f1ff922ee82c8053009a217c4668051009e10c463f8c49198e147c3aa87590b8e09cc6358c89028a22fc45d80bd00861be483488511ec21ccc39b84ab10de3562431c86320d14166029804d20af323c2188c929cd318e42e188cc9beb0af47fa4c4b997210ac65848cd9b46312c451489382ea406a43bcdf1086a37d231cc6391e7a239c43b8551119921de31c8f3d11ce157443b80ff020a220e441839d112531ee029805118f639a2829c44b089e3cda827c1450a3e21d231cc5b91e7a18e2467c42d195922562ea85fc910b1bc437585308c73155c2a58559119e21e408280ff112a0e7444246358c721bac31a504d889e10e47725049885e3b5a823c6d50db60a02822c6f90e65410e23086749ab30d041708d58a083020c24b47d583461f5281cd031191d40de2e785eca06b198446b5031886a110476950278e260d9c8134f4f8e2240b263dc05300a20134218844b18f53cf679e8f4ea05f40bc2a3855911a540be43b853f10e940b6029804f09f614c27a7d02d1e9e312c0278053087235f27a7d02d1896051c7a7853f10ed3d3e1ba8f4e9897014c027804d1896147c65b415d8c6e057431c502d809e014c29988a29e9f013479e8c951e7a014c21c8ee29e7b028c04f8053009e1d442da85b30e22140c2984e75828a31026f2c1431bc939ce79e8e731cd6181c73a4f3d9e9e3cec3048f3c9e9f182c3068f4ea0573b8c3068ef8a0530c941e14835845e20d419e502780a2013c18e835ea047175431b4f5b85ae3d6a80fc6f10dea081a80ec2ab20370c941c6501985c6435280bc513022940367d28420a01312fc21050038d3e17743184ffb89163fbe1e7846a9fcb03140c880849f7314147d9c3dd0ded3ea604b83cf007e) (q (ReplayFast.packedGroup 6 0x11cc38a8017003600441ed83dd079e41048b983890ded45ce0cb811501a645c60e880aaa2df075c08a516da2ca44bc550511381061d6c88983ef22ce45ae0518472a227020c8209113095e17ec8b4c3dd08e5435e1da90d6a2cf0fbc1fb8473003e02740538171032e03bc0f25165a2be29ba8b1c0d3032d4586407886d0e65457e554854d151d45760b680aa8f971f2c861515b8e3614aa8acc7110a55435e38c874e9043174c38090d6900b2014410515789760bc453851558e2a18ea8a9d151055602a423983dd079e17ea8a8c20503ee17f2538c2ab003a11ca3e5c7cb22a242f2533ca6714e229ba8a8c551229f450452b514d8c8a2ef486cd0d910d1452e37886eb0a55450e2ea9142a2930d748a3c1b701ca05fa1a4c11b069145162a68a4ca287195c318411b823614ca8a0c39d136544fe32586c2a27b447452a513b89761ac2538ca7114e9418e831882ea2732a2c7888ab0a1db43b452690bd0a9a295a89bcfb908e544d61f0850ea267446c52c5131874205841c6512f8caa1754890476f8caa1dba896c161074220dc18a838ca25720b4894c83f0d81419e26c86c095432a3c5538aab14de2a1c55085812232419c5dec7010d0a1cca538ca711e2229a25dacbb517791f2e00587510f9611443ac911f224f427c529511fa23e293452c8a551e22292a892c3b306b9448e14082c104fd44863878630a23f267c88d839d134e3c444d8511d873a26c25dac6851769446e1ce89b4a21b1a0c3458c048f97002c3e5910c913f2d545b88b2b16e6227c5a4511989ee3ad244fc4f71d6a1be444f50c7803e0cb442fc5070ded1f2e25d845709be029c051830d0f95211642f88448f971d5c14b8fbd08a21b743a9875b218e125c040801f0cba1f2a884c58917a51f2e19682930f960e341e2885d0fcf141c09987e68f970a140b087cb221242f288bc58110c5431e24590c705a244560208400a2271b5424b51118c9e218a887c6ef0719443600584732153006c00881169fb30e744cd47cba13e0e744cf89a7136a26ac3e5876c913f3f643924883900e10223e5c5d10f962032005c88308ba1164041800b113e065c2ba850b21520b440fb803d21fd42a645182e501a20aac857800f03a2045244fc00b08b211740b9816f113d22ae2c2815e913f020c44f82d111460c2c85748a3802a0284155489f83ee088c87f400b8106116422e8175052e370c0cb857501c61bd41c690a9001604540ec889f115614dc45150a9803e388c854510b814a0792884c54b1499441e00a81f70d1e0b42882c3c502b20d7a86bd0d70ce1439e3408bba8c1f103430748839106439a338c5d30d1619c2881c1f70c01439e87390a121ce3e42880c41f0c7543fe15580a1003d43d632b85fca1cf15d437a8cb3071a439c87a8759217a0e744d9853b134943d614290f521fe0e744d7845113520e844da89b1134a41847ff866ca1ff1d4487650f58eae43b685e90e9873a26cc2a689a8a1cf15d437a838d074232cc142845121d243b4873875914a6296452a866d0d0620c443587350df21c0c53f50f390d64182877c83110d61cd2876c75521cd43a6659875b21cf42f45268537149143861fb90a784621802441c883214e430a86cc85520d1429e14b817b08b2117485190a5003e138c03d90a6a1af20dc41750c98d0a38a2859c1af0155426e1fb8496933f0e744d44883a166264c14b817b2166267c22c845d2136220c864509b852e05ec859899f08b2117424b8883214a426c00f50b3933e42ca867c2250c0142ce859854b1ff942e61128602880b10142f750b3852e05ec859845908ba433c27780972171433e22c84e521464292864d0a5217342b400f50b3a17242cc85850c785a217e436e50c5844a17f2861d0a11f2142fe0e38930a1730a5c0bd849708ba42e41fb90a3003d42e624b845908ba42e285eca47073a268a85cc4010016010470f90a4a147428c4464b998a7e2e6285bc52d10b90bb60fe82ed055542ce007800d055602940be50b181be045a856c0d52153088c16850a7892e426e0208e1f86160b424cfc45908ba020403d909a9327264c1ce8395133d28fe3418e1e932728fc1cc8992a14b0a4c0bc80aaa137426c850829302f202ac851c39d10f942861ce899d872a267284fc39d135d427617886b0a137426c0bd8f9094731be437f8a38a137223400f82971f23263c1cc8a3a82a702c40a94689844e1a22682c1a11f21062e0d2818a98f718fc63d48d98c82236243ac70110e933ae6828cea8f4702dc3d15097819e3d42734c4c51cd101c60148070912310ec448486f887221ba788c6831e211ee605a87b89c470ba47114d4b8376352a63ac0c718e93e860d88fa0a12b18fc69144cd83821332425c0af1095059e0dd81669edf0bb47b7508d806e021a845d07121060222844c65908414216237846d003a0f6c3c882a8a107003c0089081854a02a4236507f82ea15da83ec17520f315d437a8390a0e3026c04e82a5003a11b2837c4c120db0bc4055506b872a2262832c39b1111235603488d51eaa237a831c8550e4941660ba8d96a0ab0c941ad5053903a17ba827cebf21ed41363798636a08f1bd41af5035863e0e32819c4bb05e219cc357502f8b4232ca80cc3951211403e01e81169ffb2b7c1cc89a29ddb0e644d24e859dda3bec3338e849f9b) (ReplayFast.packedGroup 6 0x43a48c790bca3530a0c8cfc28f05a143a68c690e9233d469e1ee83cf234b19742fd50e98eb6463c87451a38baa194c2fe85fb04620f3c7d2846ca343175432985fca33f1d6c8ced14514ad466e285817b0ae94666257846ca32f01ac16851958e3618c28c9c3251b0d32266448a48a3230f5425b846ca31f05d42ba90790a160f6c14b846d0eb602740538fa500fa065c07d81e4a31b002c83e90eca31708941655189879e433a3e7c17f0f9d43b63ad90eca30f0c941d9838aa1db1d5c8765185872245ee1c581b902fd43fe34790ff043a0b2a8abc30d0599441e24486db059943fe347801f1af302041664a9b8d1e0b2c1668081042a007a076c3db01da3e942394a71890e12bc28984ff09fa11ca410c00b1042005c8838c0122a643fc53887c707e607dc53dcf590a2529c60058821180229c45559153030a441c8bd8083032e03fc0f287551556454c0c28083032e03fc53881e50eb6455c17680171f7a0a14228915d003a11cc257904107c214443ac904f1f5a461431a863d230e29ec1ca8aed15ce3aec5784a7b953620bc40e8f211af2151453d5187a0e6294a8c2c6631089413e8278532a2ff1c5c37b517ba2ca002a8bcc4af09dd29c604d809d14e145de04e8472a1ff08141ee90fea2db1c6c31d5165a18630064109107002e0a5c600915d9eb2144c1e7911f81ee007a600c2971042005c8838f5918023ade1f9851298030a5c4108eb7180142de2c4856298030a5c4108c01002e441c7ac8513079e007c06e90b698030a5c4108017220e3d64600912708a21d4488f4eb7802e441c7ac85131d6e0f3c239801f013a029c07981dea20f00441fa8081217f11cc257849698030a5c41082850eae3e24893801708a2144c1f08487079e11cc00f84bb01e6300420a882f103a3c84856c63d1f230c3436e4c019f223002852d0bf13553e462ab855d12d13006600855912ed3e2600883f5010211cc26f84969e0f029c1e24eb78a26121c2e54bc981be007c1e7851294cf160c5e4482189fa117422c85751042228c5338f07010605cc0b7810921fe07dc1488e3f220e0b440558faf019a035475b875d0e4e2112783cf0709fa15d441090a09e0f13f42ba88211f213ad6417881d1e412bf606f810e953f13f42ba8821030211743ad8757216d299e27e85751042116422e8a6702e605bc3aa8753153e0aac87f809b07ea13bc8204a9f8ea6020c451820503ee0a4471f87c705a202ac7d78f89019a2a1e06a884494cf13f42ba882108ba06043aa8751216d208622c845d02ea428c40ac17b052e429400f807b07ea42b424b47cb814e04da18cc12d0a65002e0058fbd0f96020c54f8eb51556454c0c2819722ca07640a58533063245d42288a6714d229943a8854114e50c660418aab22a606140cb916503b22054543907306321c8c3ae4319a2ae3ef4142845122da457481984f71e0e13dc57e83191042152c604912f18092bf62a58afca2db45e427b915d22da3c1e783917ca2db0e5457651659b3e0454168800f05ca0aaa8a9c01900360aac556c0a908e52aae05280a714e12aa61778a9983720f0a543c75522fe1d448b348158aa220543aa8285150e2a648a9865f14ad2a66041845115362a648bd80a501523dfc23981d91543006c008811495331d645454a878eb22aa240ad14522ae3ef4228881522a62a1c8b6865f15592a1e3a88a56902b455c1768fbd050a11448bb8815153620cc4078a59149644645264815950e2aac8b28a8f15322a8488c870f0c6a202c31d863d103a173440a5177850a11443a88aa922ee2a2a75aca9f1d6a460e5239175872a2b7a75aca9f0eb63ad48ba917f8a9a45f61ca8ae4a2eb3ad43ab9167872a2bba8aec39515e12fce3458bf2a0670e545714eb58aa21d5c52b4a9f8f96002c14284511d6a45748b3917d153e2cb4598866d105e21543289068953f45f48b3915d050a114481990d70eaa2a7c5968b2722ea2ada8bec55122cf4574228916722fa2cb45978b2316621d647888b24a2fb459c8b9c751165d459e8ae8293050a11448b98a9f22ce1d545a6917b16f219b45ba5173a2ba0a4c142845122e645e48bd91850cda10545b0517996962d145a7866d105a20fc3269178a2e70a4c14284510ea22d348bd866f0ba22d8a8aecb2b22fa0a4c00b854d16aa15548ae8932a2d715345aa515d810607640cb915d0b952a7e14b8083002e2a7a8b3c2970526020c00b875922ce41042578473003600441ed83dd22e617ec1c487270ded005e00b916aa2fb2cac2a58b550eb22dc280ec505003d3ad600587cb052e0a4c7de828508a2444c3a9917d22fe460c8c38551164e020c14285d10cde20cc418880f10d63ad43ad8b249d6b160475a876d1eaa41147f384f302c22c8434583a1032e2ca480e871b21ee14d28c3cb3108a245ec8c2c66f0ba22d928c1c757165e11448bd84150eae152c3ad8c00a2ff45fc8c0cb230eb615345a1517f8eae2d328becb2b0aa21d5c5b85139861a0b42556caad22722a4a8aec4af09c6457254fd167208212bc23983dd219d2a6e33785d1153e19b454d517b89ee020c228882f10662004407840902c2143c1f09041095e11cc00b801b002245ca8bcc6831d761b041f084c5208145de27b8a9d0ba219bc417880107d2143a8bac5d10c961bfc831866ea0670a4c04184bb2066))))) (q (q (q (ReplayFast.packedGroup 6 0x2a41ce80171f7a002c228882122ba006c0bf89b5136e26b48c983c5221e19c2410c815041611c4008801d073a005c005915d08de12ec2578fbd08a226a44d589b5134e420c2c091131359082e3a98821001620541ce8a2921d21d6c2ab820a9f230e6c4fa4a65a2ba0a5c8de420b8ba22d6c4f886f904162992514c5d100161d6c2288a291802441c4d489b5134e26dc2c089ad233a19fc32c8f9090431d6c3a9800b073a205441090e922de11448c6911923a2475c8ed85810736444c4fa4821801620844d550e9980246f2410d0e9104246b2556d1a7155a286a8efc3251ec5474e2f091d307161bb41e291d9849a18ea8e9c019065635f41c5871d0789468e2248443086e3c8a8b2c58917a1455e2459156a2371bcc1c550ff8a8a2f42874c3f3231a469c24b8473015202740538a1b010a00343e749979ed6265a54fc51307c237324c7c4fd0a2622361e78f98902b002c82c8815229d21f62ed82190bf9205643e800b131e2a7c82c845d08b228a427e90590aea466c446889f02f2205487f50a38baa194c2fd4a9f801613f482c857508b211740bc919b153e010c87f498f90fa002c82c911b131e28a40059059233611448518753135a26d4840882f10aa43a288dc39d001613f482c919b0aea1d6c8c8887d08a22234526889f0ea629648518a512226470c2c183a1149214ac28986ef07f20e2c14b8bc8a147468410e91a295371c6c37b487d90fa002c82c8a2910fa002c82c889e90fb428c22c845d001613f42ba8179233641648b2911b073a21f454d51bf864a46be1d8838aa237116422e888d1535428e005905921464504851800b0eb641644cf800b20b211443a9911b235e464427e839d136e26b42a0915b134946be1ce89aaa2731c746be50a394ae002c82c875314b2464427e857502f21144851888d148a293c89c91bf235e0e2c37786f3065619c436882cd006e2f228dfc5d108a20a1420a91bf105d44e64db8a50a1471d4c52c8325001613f48cd905908a2293c85189b714a21c748c986f708da178404e801f211a44c601e9138930f44c47f3400b8016261c59551c38d1642047ff8e28930f1d5c4c351b9864a1c4c37b4a1b94360a924c3c753130d463625791a708e544667de85d50ca6420c2fd84bb07de11ca4c3c75b130d418e1e2838a936f1be432090632101261e0059119130e46344db519d8cd23ffc822518d80160e6c8e989ea87270c941c9515f8152029c22b801f078a0cb41c54dcd9b9a3c824dbcfbd08a211bc23884bb07ba2c8c5988b2f164a16048898b290ce21c6c4db51198016291a889d0811ffe43b2005c7530015440e27b84f5179d42b6514889e9f9b0f6c2954a29873a470a44fd1b9131d19c632c863080171d5c3ad800b0ce2227a50dc5db2205227e8af8b550a9a0e6c5144671930e002c8e9845108de12bc25d90ad113d002e3ab875b130e3f340058fbd234e11cc25d847109be420c8ea84510ce22d348898b588ce3114488c854d16860e6c37c8a1b0ce2214c874c64920d119c62e984f7101220b4424840921d219c288cca4b149a44642c0854d101e2a9443690eca22744642c0880f10da2dac876c68b0e021cca005cfcd130e002c8c68470801743b44c391130016020c10e82ce94330e6c50c4fcd9f9a47648ce51dd873627ea8edc39b13e147661cd89f10a9a27ea8ebc39b13dd475652c91d1873627f27e6c98723a2474c228855116b22d8c5a691191016203440e8831082a0a147e68b1ca3a743b400591bca3a32de42a68b5aa37b0c3475950e9850a43a28a2c2a5071543ce38886f6a1d3058482fc31507211f3e0bf87cf071d29ae1d98d92932b0e7c4ca4a5b904621424c3c753130d26462e786fb20bd261e52d90e9228a261c85d90bc930f1d6c3ab8451228a46f44c890e91656261c6e18b25137b2cbc4dbc5411641261e4de8987136e26ec10585d10df229963278f6c932329bc4c88a7514d629a40ba8dc320fa15d453282850dea10541c68831074243ca3bec6030bfa0fdc3be50bba33611640ba907d0aea1bc437a8fc5071a1804177848b07ee0a940cb90bb002a3c4a8e7c6f31f89473619291cb8e3a0d7a8e4c5710ded471e05281dea28b45148748757238b27ec1cd8a56a28b45148de90e92386370c1cd853b13d945be1cd89f2a28b1d6c8a250bb80f245bc0cb4311862242ea85ac24b2169470e1cd89849dd7120c77585f0a20b3bac790498b8736262a52dd0e914b641f48de898f073641f44c24fb387b63eca841c653234218d412886dca103174c345866899134204841908b1ab242140ba8dc3032e02a405384631f4a15d47ea82030dda04547d0910494b743a46448a5b236f0e6c4f54a5ba1d242048db828508a2296c5378a6b0ba210543ab882f14e646fe40e87dc991346f48748757210246dc841908b050a114464491bf23830e6c4fb51bf873627a44f991bf130932264c781751b86065c64481d9022946fe1f5841502ea20bc2ba880109e6143a8ded0e923770e748dcc39f139d420600c801b210146de84191a708da3e9410281f707fa18028dac039010d46be8d783c4a367092c31d51b1861a0b2a8d7c09b01520c1c23682cd0022021a8d6c30d231546ae1ce8a4ca31f03240434fcd9f9a0c3410482ca8faf1f5c337518d87ba197442649b9873a26e2874d18d0eae) (q (ReplayFast.packedGroup 6 0x1c925d0c5571741443e8db8a46a2033ef4295509b80fe426a85dc01100fe0fdc85f4ba98aae2ea27a7c58109e12b562a58ad48eef05c40b681750bb617647d2877723e53b0637985db136d2a4e2ab8b2494e73b04549854b14e53b062ab855114d12b1e2a88ac69a6325bc2a5894e988b12cc22c848e95b342ec83f4a7f897216d24deca7f0a9626f2557d15115292a9e8f8838a952329fc2a58557129e31145ce4a7f9522154453f4a95a3d247ca548cb950a8a2e9a547c41f0c692a3600c8114951308648f94a8381a63fa253fc53917b1005e04b801681471be437f86fb15b1005e051801714bf13bc24749138bb60864300485d82e23f1215fc10b057e244c1f883f910ba13ec7a78711234e47ca42ec9130ea20afc1f989130eae29fc42e8a5f01fe222a489c10b122529fe27e905902ea15e425c8f9c9227217407f8a4d0aae156448942bf857e1d44085835114fd2a063288a5494ff217407f91a5152629fc2a189129403174c340866a857f316c15f49d18c6e18c412486b0857f042c15f488b8ab214fc48642bf9502222c42e83510eae2a0c52f8a7701fe2804273810915121364795842d088e3cd46628f85068a43440668f411a623b0423d82bf13a12a2653b8a9115121c3c7de9100951329845448aa708a64792540c85d11160d443ab8a8314be29dc50084e70cbe2a3c26c8f4894ef29dc546857d15012a4653e8a6115122a9c5578aa30afa473a547ca7d14c22a24557858909a63d2253bc5830b0229da541d1e70a251dde2d9877694bf2a0c53c8a5f151e2a545488453221d47a605082a4a34b4694487854914f146962ad85411219222e3ae85130de2469242ec88b0ea247a41fc83f11116217427d8717234e010c8f951f9a3e20e328fbc9050a86285a8fac4fb22fd47ce8f8801f02e226da6f6c55d0a8a25526f5cdeb1e3217046f64deb8b7a16ec6f551f186560cb400f51ef83ca065a3e5cfbd08de1f2c29a51e98a26222c3a891dd01fe13ec8ed85410ab624aa8f3c4ff0dea1bc43e38fc5032642fe85f8494a3b312548dec0c909dd3f2e37e86ff1595222e44584fd20b205d42bc84b90a263e761f98aad879e11b250cc6832089222e44591d0940316b47ce835091172ab44458a011f963e748ed91c1237a155c8ec8a1908a63c441cd8a2aa3b30e6c50351bd8aae479a7cec3f907e216b427d857b1f3a3cf407b801f234f0cac2ed86f69f97222c1a885ac940b114c7884a0187e63f2c8de8f82911747448f491db155a47648e091e723ae0fcc1cd8a051e22114c503888b234e14fc50051ed8ba61a2c6a68e28a3d3475c8ec91db155a479c1cd91c123d22814788845313d147ae32a872ca3d3125428986f10dea064c7e287c6a3cf1d5c8ee4a05940a114c502858109ce47962698f40a3c71c7412591e18baa195c31951d98aae476a8e9c5831665473e2299112a37b3f2c24a86d50bf6180c37981931f8942d638e90b4a34f0fe41f884fb14ce03dc8ce8711003e0cac37b519d8bb61754806518d8bf6473c301515f89e6144a8accdbf20d1455e34286450d81450631b8633225f12fc20f4aad955a12e46a585b3223302940e08fd4a203175432a9100955b416400b8aad08e20074008915c955b0fcc5388513092e064c556510f89f2162469d8562a20f16243995101a25e18dc25d82f50d6142de27c90b6a1d3196c7c95081864a0ed41c64f89850a3d5619283b5071538f638781751b8641f422e84590aea356484e86f1220135f632f872c980341f485d8c88955b1bc437a8fc50c012a9638a8d7c953b007c1958d7c9517103443a4a6789f6456251bc6510c9e305a4ccc18f02fd082e4cc8a3708e2004400e80170416002c8ae912694cb04dc29a49998416294c4cc8a6521d2002a532c20b238128de00590591333449c105c757041520562c08a6684171d6c3a9881514ca11c41e783dd07b611bc25d820b1f7a11444cc8a8b15262ac42c09113154a428c8c98671153a28dc377871b14fe3d54406880f106221b420a8d431fbd266640a8a6508e2004400e8017001645744cc4a658416295c4cc8aad001620547c4801714c92ab610591dc94531c744e9c5e10ded26661059140932b00dc0638084913f16242c08bd890cb26544e94821873e2662105c00b102a082c23883cf07b6144a105c753102a227c00c801d08e602a4053820b052e46f43e7420b902a227c00e84730976137c05380a90656003c005820b002e3ef422888211452296455683e1210221945284aad8656296400e84730976029c0548fbd092e300471e86ed0de22ab452850839ab20e2a71ec1931faa38f41e2871d14a128a65148a4e90cb474c2e882851ab210544328634a1031744840864110c12ab631d8aad1ab2418a600c45123860e840c98fd4955b1bc437691d89453007423984df06560fcc556849703260e4244fc00b102a005c44f8f891eb230048ab8512913f002c40a80171042227c51490831f824572841c4af09ca1b6c36a8473002208d407f837721a20a0a514c017064a29c44db817114513f0603f83f5092d28a6084801f079e064c24b49b787223f041c6489f802e0fcc8c691a7155a227c24b8473064a01fc8af489f87e646348d38aad092e11cc1c8807f02e23e92410c89f04171d4c3ad8815041611c41ee83db0022007423784bb014e) (ReplayFast.packedGroup 6 0x27e439989ee8a6f167c15f8161001614da2a1c5810b062f3229bc7570a8629d41cd8a1b0a6e1ccc5244543967a150c49a453794ea286c399853702162c82399c70320ee203c43687330d06150c4994a1b9666150c496459f8ea224e42a18b40857f167c15f80fd23c9167e15f800b0b3e1d4400582bf143628cc3ab8a6f07420e3418a8a750736276c4f689f913de27dc3828c0094df1d4400582bf143628cc3ab8a6e941b16045064a6fa45e470453a85d10d061ce44338869105a28441428391062a0e6c4ed89ed13de1c1427c88369467167c07e8a770eae29bc1d0838d062a28cc5258a53146229545248c018ba2486427c8e5e94df03f453b875714de294a519c7030e0a28ca537c5d1149628c452a8a490e0a3f7c34184f910ce20b4424905f1421286e15f87e181fa286a2cfc3250e2603fc6be42bf8b3e1bd418f832d06561f841d08fd50142026c05281e5032e0afc03f801f11170fb428947e1911629bc005859f064a0c543ab922f14ea4704341873910d21f841cd89db13da23ec3828fda92a716042c1895294eb16048e9488b8b3e0c7c4454a6f8b3e0c7c50dc75123a9167e2cf8fc5002e3004845459f8ea226dc1c882050eae167c8dc8c7d14da0a7404c83131ab2003c7e290d10e4e09f250ad0ef1421167e00589b7003a0064286810b0dda28544458a1b071a0e841c882850736167c433882d2382284434589f49437002c4db801d00321434085888b0ea2474250ac9b7072208146ac801d0cb64502508c5d10cd5167e8308a1521922842005c75102ea002c50d87111b86140c2d1859f0af229b48c8846d063e0c941968011079e485c1a8809b022a02240cb814b0a61286e0ba8a6f0dda1bd427e850b136e0e4450d800f1ab203f453a91190b6a31f404e836d01120d7c7d08196801705d43a8800b0e22370c28185a30af615e479e845d14da0c948f8807f242e03ec6cd819694db38e44db400b82ea1d4400b92310dea13f428489b7001e10040059119188a16d2005c1750ea248c437a84fd191203f41c683a10aee002c71e81750aee11442a591b714d932260ba875124621bd44db800f1f8a142c27e8c01022929d60ba8c890aed29be0ba87910af2446453f4a1b82ea0e447e2922914363e9c88c836718f929b653a8a6f238629b2918c1750af21e4422c91190b6948be1cd89f8a457152c4f55229951a26da913c40923df3de433445378a9e14dc49548058a1e201479051e5802e422a737c1751cdd4636229847ea11745bc5275085a382294a838d1d7149535f64db8391003235f2813c807103135f600e850d1c7d30061b88fa6952b14bc29884bd0b652a2626a847e857f065c01b8114802f005c54482bf16492a2600b8a89057e46345234017802e2a545448a4c95b302742da4a1b8aee42148459071014e47ba00bc01702ea0afc81391e515b2409c8f280170ea247940ba82bf1802446450d8c7d0dea1bbc1968579232212e423685b500220454298814f1af9480627b91350c0147f605384e8802f005c8fe875123c947f68c682bf164a2a5654a918d04523e9c1b791e98aaa24ba8c6ca95204e0afc1148fa706de156c49450278a9a2a56813831f152a2d62813c54b063e0afc54a8b2e9d8314148bf4aaf897211ba54ac3710c511dde11485fe80a3141437b4017802e01443ae91e50cba010c18f920102e2041c8fe85fb0bfa0fbc119421f88a20f842474051857e01445928051002e15445ac4051857e005c028854b16622c8c595821f08a62c3a10fc5811e22444c2ab8bb90ca62f0a028c2bf002e479418f81071d8205c42a58b3116462cac18f8b0f0b02114c88989bd0aae2ee42ea871b00a21bdc2829226802f197c544877721761d5c00b83ef043e29343bb90bb0eae005c1f7821f15120afc8c6421f955e0c7c28c8391037205c410f8fa70efa0d9c00a8a94843f087c81382328eef1ddc9148b148eef2a2415f847523d21ddc9158b2501fa48b629c855312a948ae23a9229857e2a248f4877701fa48462a592288eef0c7c08382bf1d8205b40b887772422489c00a9027a04e2a52914c53f0ab22512913c3fd046617fa908c50524212a5600f8a9501420f1428c52118e221ddc37b51e9949a46362a58a4695130cc48f2875123ca0afc8f48a8902ea30042bd8f3d231a4842544d1e923b647941cd91d1238227bc54489e908a63c44912c75713f12a2644390bb1511488e26b86c49d833b044db8fc5001e00741fe85fea4430dac3964017a176005c8fe85faa43f0db43964a89a3fa2a2263ec39118fa0e3250dc175057e0c9450d4a8d801e2a32411c823107948467609210a43b1a0460351e98cbe479256ccad90af63cf432f918da31a0fdc8f4521b85ca0e2a544c5fb0bfa0fbc5444d4d907e20f44168f610e661ce436f8d4ca4331a0c3828732a42f0f147ea5215897211b250dc391071a0bbc50d4c0182ea30042bb52138a064502908c84d0f9215e2907ca59140a2912906c2450c6d482e1b48feaa0bf0a1482f520989ee3d9a903c6830d81286e50d82a5240b003c00e83fca40700d413e52019d823f142fe4d858baa36128ffc65d0456180a8fec5db0bb247ca8fdc5a11b8547a676085fb0bfa0fbc0fc91f2a3cb47948f4855114ad47a62a891dca3cf010c8f851e5857e291c15f91b6a39f154c69844a98952))) (q (ReplayFast.packedGroup 6 0x1bd41ad4ac995aa2b2291dca93165e152c5ac4a938aa22a4a91ccbc70a9630324b0c1d90b95254e4a989610b1225524b3c967246f15f44af4ba5974a14e45eb52358e421bda919c03f07fa045418e87cca4632b7c1d28ab6a43b05bc2bc51e9969a16045ac518995c61624570517181c2038c37b4ad18df22b4289bc09d014e079288cc1b50b6943660eb9170a19706cc1e146cd8bae1b348624a9f81be065a366c5d70cf612ec11282cb0d9a2a7a83cc077032d40b634680ab00ee3dfa7edc50b0ae938f637d8be0953f17f416586571f0d24562eb829b0cee24540ba9079071e0bdc3a681c10fc9245654f891494c3134c5304a9f853629f60418225059d284e86c904493bb1d2437b494589de125a48ac29b0bae19ec33b84bb231211aa488ca9f0a762512481c68309e10ad6005875b12063f6c48a82b523d2042c488839b0a8a284a15ac9031fb6245482f91e902160ad42a2855d01fe23fa48ac9dd064a002c27d871f1ec604242898a6d205a38f41f69136856b0ad41cd854514f90ad61cd82b51229350e6a18c9e9f9f15145a04a6b8a8a2e6a4eec325001605d44ee8fcf072226dc1c684dd002a29aa54fcb210a9224a24eec175072226dc88c829d2195253e59789078aa624da29ec94f167e14f449b490380161d6c8f4905f1fb6042c54f890713ba157448149dd8df2193c2e889cf0e4a373442883e10a2613cc27d876b0a8a0c5c4ee49078aba03fc4834a9fa3d23f6c0858a9f073624462ae8910953f48c437c80ff0c9e487427d8a9ea463417c8ea49158aba03fc48a4fdba3d23f6c2a889ea9fb73f6c8f4908520be475415a839b14a93f6e07e8fdb23d248ae2a8855d11f93f6e8f4905f01fa3f6c4a5c5510aba252a7edc5510aba25447ed894c928b15442ae8944a4534874912c5450aba23fa90ec5450aba24361cd890ca42f151459051e9a42e47a288cc00b2232074c2e55217a21a27ec8868b7120be042c8868b2f01fa485c7ed85531301485e2a98982a41f1c6c319494f973a151c4a7520d8a620d1c29551af8ba21f7289bc5e702da063c0c98e3f235e44da905c6f90dfa2f9a337c2850cdd47ce0ba8578a3d344348e25137a0c244da63bc00b09fa05d44db801d18ed47960e9818f18f928165028f6698ef416463b85788cdf114433751dd813602641e251db879a108a8e9c5d10cd100ce140803304f547463218c26a3830ba41e251b78eb6002a6a1cd43142145be6cd833c8c1f1a04307515f8b22370a894c81b225144de2e58597226e124a568c7030e0a2b42886c759001543be04e85b6a197002c0ba89b71f9e005405584590b2641fa841c3b902da0e32833c4f709f22e72158c63f0d020ac2830c4e309ba02aa82fc755001541564b4854917a13de67bc8f66955f15042ad89568f972abc3e550278d06136432684f09fb71a0c32682b09fab13fc8a04f3d8e361bdc6bdc5df1af53ad62f0920c9b5316242b24a1b8aaa28224c3c3e122bd002e50d800b0216167a005c00b0a9a156c6d4839b130d3a5632590d91431261e47d80ff236d240e07f8902856b1a0c15a456590a621444048f61130e1592488c0ff122136a6005855b1b523a5407f89089d2b002c2a68da9148d38f66c38a2923e537060ba8dc11b85002e0058da923ba002c52b4e39876a1c645064dc18b4631f26d4c10b1435366e10b8227003d35f61e282f705e618d26a6c3170e0a20da644c71f2415300628285df15352f362828d8694ef153c4824a6f8afe14d215ac64b05630ac441f881b105a3a2c15a8a1094673ad45084a1b9436167c519854d1436002c8e24a33a21e286e07e8a1b146647a450d800b16b128ce5928a1b81fa286c005854d0a9e24da50dc0fd001624a42ad8b2e940b409c6e0447f8ada11fa41ece951079204e86588130b19002e502800b0b3d2836192908320a9281600580fd02162c942a9892e910f1c0c27c85891b521cda399c2570e59167e8ed8a4c8a6f117407d91f0880b443490e8c0a857f0c5c385883685770e6c512401794223ffc39c400b802e002c8b782bf149d002e00582bb080a0e6c91244058eae295215dc00b0216152c3ab8b2c80170aec3a8800b080a4754838859f18020e6c90744058ea2002c07e810b0a6e101450d459f93d228144fb44058b0229dc2028581063e29ba15dc0170576422c15d8017057f03f408589310a9e2c9a15dc757057621b43ab810b01fa0aec49a854f16590aee2cf82bf00160aec07e80ff20e248ac07e871118021604341839b141a0ac441e8d4d1ec20c9490c8a308577167c15f800b057623ec4f789f70b021ccc2a789ea8e671a0c4438a328577002c15f859f05761ccc2c08f3d0a962f34600c39b14a52f36341910f14670d4408483ed23e228ca15dc10b2456042c2cf800b1436160453b82bb080b153c49942bb8b3e002c15f810b1436160418f86831a9a1c44158863d06e21cb2158c5d10d860ac415d8405142129de18f8b2b14df1a0c519cd4d0c9a419a50dc54b1645167e3a889fd0b3e03f41cd8a58941b18f43f0c3750e59167e3a891d5021614de598854f12710afe15f81610eae002c29b80fd0b3e1f84436d22f14a91f8653a886d13da27bc3f089f690db29d4399839b1492294c3f0c70320ee1a0c8b047338736292a2cfc7e10a6f0afc0b087570016167c29b8a0d13da) (q (ReplayFast.packedGroup 6 0x4a729c0c7150d3a18ca93ec50324f9183e323860ea6ff02e405e80c118d5134616c84d0802b007400a800f154d4b4627d92bea08b1604822402f805e4b423c9c4fb0f254df601f8512a6f713e473e53798d0619aa8e4d1c907214dde2609360a5431774950537586ca0dea9b9c63f0d0a1c0427853718d260b1a9b7c2f125e136c60cd81a1033e36c29b6cec70c16392a11ec2e104792b563768ad4a6d71c6c75a932b003d2b065b68ae9074a2b029b4c2f105554d9e2588424a6cb19742c5536387ce17b2030c6b100c21aca108c029057a0844038536185ee1ac23e9c7b10fa539d60a48e74a6bf0064087535d81b604820b2c0db02c94d6e71f82a2a6b306e41c38008a6af12e47f753558abe05fa9a9c3d307fd34e60cf8d38a6a3035427543c781ba0f1a9a7c099014e13aa556c4af15594d1e0069346a69b06ec0be534b8082007c1f8932ca693019c0328cd8a68f006c1ff5345803a006c19787cc811f032c0474f77837e3dda3fdc7fb0586081a947c5d50caa17f2072c0e5251d3eee0188fbaa68700c408a53418196079299fc4b707aa109a99ecb5b1272071c4da533b879e485287ac5d521e94ce61a28278a66f11842bc5335829e4cce06e813aa66304bc0af532fa6564924920532d808208d292cc37104524962995c5df083618da72fc0f1003d29de37885750af20f7490a4a1d9cbe1cda47ec6f50dde14ba408c8111202153447e4a1b941629dc50e48118ab6286a2c6c58d02ca404c408532989aa0f9c74dc6c11d3617b2993c5dd0c6508de1d0823706b54c96414886aa64713548ab53218bae43d298fc4690ae53e560d683a71fed0df628385308513432481f909483e30df40f88f9505113fde060849f1fed4bf62e8881f10624bf42f7512ba25619a2880cf9f22014c760209284a63716840f7404f809e47e4072801e9fbf1ffc28747718e0a1dc47ef5319853e0a4c0055317832605fa98ac2a70546081433a47a38b7a06843d153138ce64272988c0c9095e1224043801108d54c3e2eb8676a61b1774311449d8dde1bb40ba849d0f214c2e1b483589bcb35a46f28c94a6133b443068ec6a60f114433a5305885e3cb2981cdaf0e494c0637986eb06bd4bfe63c860d191d348e40d882d1a464bf65088209050a0b2a97dc6230536446a63dc70118f54be6041849480e302cc0384fa181ba3e827d8c1a11f611f5603287d4a5ef0c341108282a5eb00fc7e38110a5e700fc1fe52f181a64172977c293071d4bb62c08fdea5d7026c04e86b0a5d3029405386b08127197404992e784524b96083925580864952049c75b01260c2432e887d24764b3c95952e38086007a970c9230602123a96fc13325bb14c493a852ea5b704cc1af52d986ba094c1b152d781be2f3a92dc12706bd47fe09787930dea1f4288fd24924b50c261fb91fe81430c2434c86dc8127197443e8093044a0c348d086030bfa0b4437986eb0bb2175c01d80770eb617ac0508013223d4b562ea92d38e3a092c8a052d181860222967c5d907e217ea966c6030bfa17641fe40938cba21f432e92b100864b2c7ac92cd0c0617ec37986eb01ee024a966d2b100864b2c1f8911ea5970fe48ff52c98bb608641218327040d4b1e37986eb06b94b161218206a58718ac37b52c189ee143a95fc71f025e14c295ec65d2342175412592b50456424a95dc1c107854ae62fe86f30dd64ade01f85eaa56b1c7431b52b38086447a958c75b24752b260678280958f2b1c56451518bb608742fe510ba2a20aaa5f8c09b22152f3e01f8114913f227c5e78bf08daf1b5c3014df39be60aac04d80a905e213a436e52af803e05c48fc52ad864a490275cc185013e007a028c71f00a138f675c8e3ca5570b3c168830705554aa60d98c7ca42f154490b52a78b2232ca8fbd1f714394a9622991c2a54710345f452a18d2619da42fc71b10bd3b760d98e79a4c2079270bcec51db21cc476e4cf9a4961b72675cceb1cf233e415e8e16a53f16cc6a5929d83820e3294dd2491e8d4a6625985b4a52f03f40f252138dda484a94ac635241e07327edc1731fb54a4e17282a69e8f140c7a34a8fa41e2a3a948c2e505d619da8fec09923f94a3e0db8138a51b01042fd47b980561ee2945c1f705514a260db80e5026d4a1e403876ca50b0f3c00f4af98aae154457c5283872e0e544eb528181520a8a93fc2ef055549f61ed846aa4f70d7c1ad81bd02711b362eb86cc958f155c56350ef813243ba93cca7f0af149de17b86b4a4eb12f4210525fa4be28b2939c5331379491e22e848e81433e9400f84e90142491a938c30120121b72936c50b02e649b4937d2150af149b62b9857508da05cc7d2526b82de15d2578c39715e108ce07a8232a4d31c7492486f6a4cf0f349284ded8aae37b2932c35f24c703a437b5261813602641e1525f985e0a1c586525d88661134647525b8e3e217a92cc5fd0de60cf292bc67b0d320a8a92ac5fd0bb2176c929c0f5003d49461908323003d49261939248a00f00ec803524f943a152c505524d814e1082925c09b013a1ad2366c6cd0ced4926194801ea48f1ad436e51cf95de0e945614bcf8b062f3a698c1370a652e9e8e78d310ab22e9a922cb090d162c1a29ec9110a79490e38f850706521bda91cd239175315445d452418e3e3faa91fc083092548f6097835895ab) (ReplayFast.packedGroup 6 0x35e61c48d7923e1516e387889504a6408aa2cc65f0fc1515e1268206a2931c648408325076a45226dfcdbf0e49515626086b0a8a71a141e054519a160ffaa27c6850e0220f2a26cc5b155a1b4aa25c4b51c354af695e90a28bff08642ff544985ea0a02613d437012a0e2a611cc23184e1a2c6164c238d061a146115447985630c43408c2ea88b11741f78494860712d418154438e3614c2992c1011cbd168e2d1926aa45b1a7416352118bba178415551398cba4312894c5cf177a4c9443a50518d0644a47904e9b8cf619d417886b2907b20f43604b958d0a3a6a4a3d211245a251c2a38b949a8f019c8284a1b9a8e286c6694da389fa1644953809126fa037c6d183cf155a14b42e590f70302413c1929139124551062ea8a9aa87f03440f2543da76e15faa1dc53101ba4832a1cc2a1040d50de179824e9ef306e41e2436786ce0dea334c4531ef219a2a1ac2091321342627d8513007e0ffc00d83d3079a14ac29881bf029e04dc6848f6293cb0e544f2543386362122748c5a10a061e9236fc5cd0dbe3a4433b5431847e19ea5bdc3e907ce2dea0e5c19d0395434e8698984a4cf0e7c4f8405380a6499a6abc03f154210026a3c06b1436351c15e8d56a85f15fc20f542d801e006408851c78136471aa15c019003a48143be8400a853041c07a8d7aa84f00fc20854258676367a81fd219207e3c82a11c0cb1e25508601b8196a83f090c920501d81c6407293bc5970b9612c4299518585364e9c48a9184a1bb437493b838aa20b0dc465f448587ce190c8828484a83b1d2c1178600a837037c0bf518f806e463aa0cc0c5211948f62bf84229fd71c6c1258feb247a04bc95686f50de614bc2989261097a070420d80ab24d20ba402e803d04f13fee33d82cf09763fea8e8c89f181939ae7358c1d0c9e19246084c1d9cd6474460e54178b2a49aa8e8c5e91cd64742a0ac01d05460aa41788d26a827192c1e045ff8e9617faa08c29b059d2fd626b86c08dcf206c3ec86e70bdd2fce5fb8bf317e9449627d84ff25a504ae095832522491a66349930c8d0f1a64343540f87d617b2552c4fb25a2144c08180f308364924552537b8bbe106c3184e6d89aa39b270ec22126e9381e26285ca9a17006c008810e9a0312e47034cf19c3a342c67882af1a012fee2c08bd697db15f45f34bcb9796160c5f64bef97de150c5fd4d3b88a634ec2b34e9b8c7e173c74d447f88a611fc9bd53538f824d4c33a4e7581aa3e3a69ece751a7950363a98092a81713ec75b54098d02191c3605407864a29faa01c71b280e500a6d4c4f91b51501e07f8deca80b11a433a54038e36500638789bca7ff0f8422892f894ff1e448f9929d14fd4ff632785f2a7f707042da53f9853619ea9fbceef07da4fd600f85e505424fce230867a812f025c54180d3263a124a9f8c48f27df12549f6c0c9010926660d780df13314c5e11290f49c370bdc70d4e7f81be4c5a712c91712720e9448e4e1d9c3a39fc15b8e249c3b0af41598e1c9c930bac72450918d561acc25d867aa01701fc957411f823e402c84853eb8a82153459053e9890e13aa9f3c05301554f962eb86009abb186c2d88d5d0cc60f6430053e3879a3572722c0d51c8943be3a690ee84730d0411c47478e8e1bda9f0c38d05554b0e313862f0ded417631292c29c8b0bac82e423d8682391411e53df9c7e0aaa931c5dd0ce618ca213c4bf084d039e0739262a7bb067c16c8816a7b715fc3d44d898f9a36222b5c4b90ad52ab62438aaca7b30abc42346138c32184a9ebcba727ab15442ae8557128d4e3e27d938ea7a70c349cd4a3ba7920e5c51d4abf957e0e9457351cf93b627841d289fc9a9324241ce88f08d5b1ab41414d3d98c2051c69e4cd5a39e2de2668cabd074a2b9250dca1b056e0abc66a4a1b99a20acc6a448119022286a9e8d2490fa14f3e09a93cd8e3e14ba9e5c4f90ac54f261cd839513c1304e80c891c971f2e3c60953c7833a147c09153c5807e045a993c693264d4f0e1c881b907154f060ea85ca82fb03ac0be53bf8312054a9dec435085232c29ddc2190b154886007801d080147be27d8a9aa09b08a48d0456388a647bc2b14c738dde1bcc3184c378efe19e245dc63d087622ea61ac713244130ce61a8c7318660abc61b4c7385660adc6394c478dde413261fcc47187d32061ff851298e306240e54c35986a31c415e8c80a70b1c542ee9384a773248c1808492a76f007400d832ea76b0d1416853b389f2114c15f882f0cd1274e38a89d291470b3c16888a3215d4ec600d8509269b15e49a68572a75f26c44da90c913594eb616182e9072206e40554ebb892e124c1f084511d754eae9d48297154d4ea600f817b23f14e9e2eb801b05360cb43118073072212ec0bd846aa14f0fe485353a5853631fc9d1c2cf2743031c043539f8bb608743e3539d87e6410453892f8a737088416553298c9a4ca283dc4bb0dd1212e83d884aa733122c1d15397903617ca9cac489019212bc27550d585ae43524b3c48d0745254e4a9896712e14e4e20e8532a7231c741b1538fa01214d29c6ce571ad60d0476744a98ba61a0432284a8a71701dc16852fd85f24bf22b5c3db0ad611ca9c4d171003d35fe2bc8d7f0ae54e1e14b8390a70b1a74318508f801e423a9c1c39b1201447e88f801ea0ff118483f529d8376)))) (q (q (ReplayFast.packedGroup 6 0x4ea23a5c0430e95431e02190c6a697010c9a54a7b808629ea9b5c04326d54dbe021936e954f010c55352f180864bc272fc0431cbd4abe02192aea1b3010c86c528580864a1294dc043253508ce0218232a4a3010c928506180864182924c043249140b6021902c8a6f010c29b4d9b8086366a8fcc04323f12a760218a9c8efb010c3be4bc980862f228aec04322b93c4e0218f12a15f010c8574e15808638526c9c0431b25388e0218e228d1f010c34743c980860f22346c0430d190d0e02183428d13010c34447a180861e82872c04321c9430602190c08157010c0554f5980863d62a7ac20929bd50c67908e8b07c20824a1854f382ea4202a78c5e31d8153be18f836f197d53b611f8622a9d74f0ca0d54e98e86188aa73c369229100260048576a9cb1b94a0754e381060b3a97ec77325fa1b0aa18d04125f2530c06a91789e5f092c9c04f29a70a3e149164db79e5e3ca42b08db6a7eb0fb41fa93f480eb010c99b817b0f4a11841c394310cf21e8427280750925446e14d911b27f14fde02193f707ea3bbaa70c6f523e5537e1b78fa686c30d841c39336a6b3130487e436188c24fcc33c85dd06c14c7e3d2907f0de24c7a3c8c04302ea1e4408394baa63f11849f993590aed007e02194ad263e007a9fac04307fe4cdc0bd93f4a9bb1bdc11fc043047d536e2848572a9b303c48b754d78d3a4c328b7c04322dd535602182171b36178ca5754d383c622aaa68c077295132ce65992891e2d17fe02185fea99f0a5c04194cf07a20f6c24a54cf8086038c00f411f808641f43c88297295902e605c811ea4a7010c0839252a99b010ca54829b27f219e437993c31c89532e06e813881cf039c09c460f8ba6183aa64c22f05a1531e2178dfaa98b157c23554b39e3e398c3058f0e878731fc1e14d73a96635caa61c08305a1530634086c0a97f19dc00554bd8b9e18fc2f654bb8dea52b4a5cc2a107214ef614d87c3071e1bcc19281c10f16188a982c4fd1ebd32e665c8cc7260a3cda9adcc231e3d39a633a867b05e24d6a65cce69277a32e257ac4d309b22bd2a2cc71128b13c5678f8f150cce3a32681d1a7218d30b68b885111fc107d62ed81f50bf9004e00d80130d124dd2317c6270c5e09140264c1985da0b2a51bca371832193461640b3816634540608d02816702cc05a8ea49c1f383c2e08f48a96f12dc93e81cca96b225420054b1a42e2cfc29c8b2e99c3018c0348ce0a23f19d4a5848858e3e14c444286f500a3014488f54b38a3a147c78554b185da0b32a57c6f7295b142c284801e9b9f38446ff860d1b9d52ae2eb8dd99bb23a6aa2fc5d30d02158a6dfd00f278a18026c7c72510a620b46df82af0cd512a637d84a89a734fe425d86229a6b517c52241a98aba15144ad41a58bca0a6433b419b8336068c0ce81a91b1d066e69a819b034a34fa69acd391a6952a614d82cca94f3e5c90754a58a3a4d728b2c099014e13ba601d165180538367068f96a71316f42dd8e0a809b01340189388a947140c29754738366078a8f8c1cd0c7530866158c310c7e30820bec3bf23e231f204fc17d28e6027c9d89250a88f03542774c239846511aa50c29b261d35be28d851d1add527e37786f30c6531262498c49091d527604190bea937190c2e79362a58b0a642f292c4a9330a641035497a85e18eaa4aceb70de21f1aa49c2990bca081aa48c4210a69523e27d92d128de0f34289548d896a13baa45c5d50c0152267b98674a90f12ec23553cf8b364f3aa42c28f0591401614a8678947b154451e4e0da4ea22126ecc6a1058d375602090048fa701942b084a510250bf610a8223003d073e05e82fd0fa6073a423c4fb1efa144a35fce61108e3a3211ec1a904791aee35f8dd50d76383235fc6bf0d723762a3fc50328fd520e2eb94818cbe4312a3fd47f0ae5060628185a1205e1c5c0c0852ea8bf0e744d04b55a8be2d52a3fc50319660604296547d851e09e2a3dc095049e0bd498754798bae44e285cc65d21712afe55f8b64a8ef1bbc37a93dea8eb1bcc37786f51c7e0bb49b48632a8e703ac0c149c1942e0e7c4e0547195a21c2c56d447f8afa134c23f4bfd913e2ff2a37c0f30206007a638c19b18e1512e069944aa25318fc894423985c208e29e3c145278d4ef621993bca76311749d8475f836a1d7a936c01924d9484e3789212856b17a415a430381aa0c0aa11c04d28454dee1ba90e8a6ef1c6c9bd4a3b855a28ea724c0d51c911d363a693769f7705347dd53818bba4e02047c151011d4cae38d932aa62712ec9894e3d8e4638f2a0cc19528314d2603193489ff313ec9be41b7836e3fe292cc65f24b1259e0648966a4673f1c9194df383ee37ca94fc4b9253d499619492649f9b0f547e6526d801a49b2909c509242537068fd8dc09c7b1be471e519d8bb24672514c327145103b62b880eca8db07346ba8492a0db19d433d84bf20d91ab63568280a8d703141d14fe1807a3f82638c0b118e14d760d1935ca8d3056c84b5467808e06a47da5465807a007c6cf823507e229ea9f4c03b079e122c1ff4df5895e4fa2682c0b31be90bfe0a28d0480db02cc17f806ca08f1bb48234f239e4610e4218842b19593c8e7918445087a32d2791cf23089632a281cd0391dc1518e37586f32479518608480f71af5517e49981c7135d517617c84c50d8d) (q (ReplayFast.packedGroup 6 0x1c649c790d7072a1944576556d81ce1d5495295751546262278bc5a11e2d48ce073875524864a9455183312a9655b49198225057548ce95280e70e3248cc1f792bd2b17141c96f556da54a55d4551956d044a2622ab6c12f06d2552c92192a52aea2a8c19880e70e3255b41fb83ef257a4f4492d83b505da428615d94e3214155b6952863d2571552e3a980e6931319244c45243a54a18f430185fb0de61764ac380e70e3204cc96c83b5044a4f225cdc3f12a952a8e92192a4944b194455140e78ca21924073424d8a02561a073c0e7049a2da2073c0e7254a18f42ea9243259e4b4a073c651254a4fac952824d2b16039c551863d0e3a175412590232ada4b4a073c651254a18f407385d7218a09345cd839b0c9228925cdd2a50c7a16fc2eb958b0e3a092c81183cd25a5039e0738555049a039cac585491735039e073824d2b112496a56857281cf562c12692a50c7a1c742ea824b23c6408c97592e9097e02ac175958d01ce0c94492558d8c7a1c7412590230baa0da492d827b2ada561a551c6491545562e32892a5049a490cac4c64916d1278e19291ec93130e6c1ca839d13c6002c4c455758e3e18f42eb858b0b7e55d4862887d2b0b561c98e8d8907a20c947344b058ca2192458242bb8ca2192415d8aa2a48718f42ea824b2656490cac255878456086497155858c7a43d443e822b25c5560e4169378ab03038c5e753618bb2176ca9a40e78e3a4ba49b080e7272155fe2ea957d8c7a17f2aa5c5d507f2552aa46d2eb291909363ad824caaf7037c1c65579812642b2abbc63d04fa0a0c1a792af05d955d62eb9242aae707042d94cf992ce33e29f5c22926e933e61d180c719f12e869f58b350a762c92126c24d174218f4952887d0e464f5c6f692cf25963d64ab8d2e325bf1c7c96f556f85a242b25d0d2a50c7a21f45d092cf28dd2e8612686490aa22e82ab6c3cd0bf555ae90a820aaad3259c36e55678c7a180c2fe83f90e95559631e956299070fcc6418eb6aac74b8c3a5956187de17ea95ec63d0efb180c1f7877ca14718b424b47c98bb23832316c4e509be02aa126d2a50c7a1c7485191a10baa0104316824d254a4af431687c92549557e04e80a703c518b695290a3234201042ea863d2abe18b496784fb24d1557e85191a100820fbc92480410baa0864028424da59e4504126954a8f93428c2ea863d07de4b4a316c71d07fa1f249959377083618b42954fd19fa245c2aaec64916b927d64fa839715d12e165c28c0eaab73f44921555987322ba2aabc30d18fd2b9e1cb8ae6aaab03f44f04c4995b23122997c00b0bc60142952c6490c9e4cbc5ae4979821627824b9c30d05363aca4b1c39f13e924fe4b9896312f24a9449f4c0389f614d25f5cc0317d5168e28185a2a62b4c5433c4d7f89fa35faaa9cf590ded5546378857295b3026456c554f89fa1bdaaa6d37d25c5552e7ac9268a1a70a5c16549e1a1a60e7c1cc89e0aa9300dc168554787620ecc0554bc9a6fa2f22a9ac10d2a695516a9e95418a260fb4a37553d89fe51baa21c5b5037615e27a3c6f10bbe32069be8c808c4f1bc431385348c5b18b43129443026a0d547a3905aa65f54ccaa0932f2a8a156c3ad953caa8b193c49855439ff20ffc1a852038082480a997c24b0e3a18f41b4932f00ba00f413f5541aa6654fe3ad8f52aa7b193c5a8553b93560e7c4f950ff8aae193c87f511d8c962954325911c9fd70da47f5418381be060a905c755241554ce3279532924b0e54492553995da0e5452a553783ba386aa9ac0f925c554ce3288b60949f293c4d5525b8652496a354c325071a03941b146a78d521a9c055552f82124acaa88d52f15cd452638c83b52a224522a98c39f143d293e1ce8a4eaa5f0e54527552d81ba0d7aa95d26524f554a61ce89c49537407454d55278a0a3cf2a92c2271f8a548e06f8110aa43117c9f8551f87d637328adc41b22b554762c894a2aa3714cc296841b12451dc608e85890ee1546634192fcaa2f1a7c35080aa8f370fec20083cf09250096012879aa0071a7c80184b7058d47c68f882c6aa2b0c940dd838c9867451c1b14a1b9436051c619551389f63cf2a88d4d51419015e04d8056aa1f0c1418580aaaa1b026c17a90d104f93e3604d8f8caa171c5434e874eaa133b9477984291db5077e04e80a703bd343e2d480aa88fb08fc33e4477aa1211f423c84771a1d11f676a847d1a25542668a8ee908f63b5aa2ed45d2081541e9a283feaa0b263c3695503848a407aa80d24d202153fe0de8534a9fb198ca7dc27f0f3a09eaa7cc6af0e9d53de4738278a9774edca17544985d65122892c6f12249525e37886f5292d010e02194ba985b010c616506f808641ba859c043216522160218884a95f010ca5754ad808652b2028c04300a1340e0218d02a91f010ca474fe180863f8217ec04305f951be021946e82fb010c0be506d808641b2a30c04328c1512e021944aa64b010c9924d79808635e2a32c04328c90c460218310954b010c552541d80865072680c0431a0150ae021942aa03b010c80e4d7b808635ea79ec0431e7950a602194289fd7010c7f5532f80864cba343c0430d0d402e021900aa04b010c8124d898086362298ec043263939160218e449c37010c70d53d180864f429d6c04327594eae02193aaa4d3010c93453a98086) (ReplayFast.packedGroup 6 0x54c63e68403807e100aa94d0692a3221629dac03f08012f2e18693b51795536638a94d8aa4b1bdc3e6851125e525462a8855d12a12bce1f483e715e5540e2a2892a9e7b13ec7fc80f91e7948c69188b309a0b018c6825293a52609eaa6ccd7b2aa5521618f80f92a253b062ef8ec0a5cf106c31d52cd863a1c741b2824b06be04cc5e68d9aa59715142a88b9ea57b014c79e4a818036106c54052b9883628ea952c5570aba24ba941c3b9076e02aa92ed5251f4d48be1b79251245d3e467c88a50a21309148844a6584924ba4a2a8a64a0ab14ec5934aaf955e4152919c18f0b9548be72f801922dd30a660f86411851467e1b794d8a2633ef42475109852e081a7c0cf811eb143fe3418c14a18f29441ce89ac9f030a5ca814f799ac2051c6454f2f896a1ac273ec1b90f15351e81a851902da4c640554ae9872a2ba267cc07d226132d63338d4699530c349e980950442467a0bcc179183215dc37a929c983305e42bc4bcb983209f20bbc01b001a2a9c8fc829302ee02aa5ddd29d18f92c1607b874a944b2f2c2c09108943f289450f4aff89ee39f24becbbb0aaa25f24b1c96313592a5e0dc811893cf0e5c57249d9a506279a4e6c9d9072e0e544e646898d1228ba2d1c5a30a063f6c5324a818a0a483251dc6f506464832517c33d020e49424fec1c1037a14ca4e7c00b138b4f2451d89ce937326d41cf89fc90cb21944f54649863e3e9c3248f791f8921961cb8ade8c930c7c7d384cb07150ba6174921a826304c432486512b1119260988865138a18f432492e7137128961cb8afe938b039c31e8969a7a60884186809505a209f413d836f068919263248865138a08a407c95668c9318f40988a250c92219411492b91f011926324864f12d1289643289c50c7a0c24114887d2aca17f419186f10dd6278406f8a6c938b1924327813112d354c44e2486592d204c4391864f0c9228bc5128a97281a193c3248a970c7a2c143248864945f1924328813116d204c4517864f0e465034aae4a2f92d228bc0988a810c7a2c16582830d21720894168875319f12c161f990b892d304c4328864912d215445db4a818c92193ca94496992d21c8ca0689b98c92193c0988b5c92d319240988a51026219242a889b8826304c498b8968826304c43288a81160a042c4364b058ca204c441c49ab87e20c84a9a4969aa6604c63ad89ab262e26ac098822102622a0407c8969063e0434a8990fe92d326ac098863d061a4f4c79782d105da22ee1a2827c826304c487f489191762244654843f196904c64b489ab150218f438d8b05042a04c4863946f08364cac227843704a6095464750c79356088c10a8a81061a1d4c07387230c7a0ddc863841b26560954367925d192610ec77050c789f61c6c31e91e720ba0724019809923ba4eac027905b180504c638d8b0504460854186875301ce1c8c31e93770dba0bf48f390c728de0ddc09891fd01be31f2098c63d15ce1c6c272862d006604c494e8626960b0c3407387230c7a0b2c1688297160a03fc8d0828f1a120a0a4c9cec70876322a4b4ca810aae25a44c951a189f655025fbcbf70afa2f7a4efc39b13bd26ae4d591a1045228be51789aa9603550c20d943a92d3155c2ae864f01fe25a2540cb01262e2a02885c00b13f327e41cb8aec95032a0458082292afd4136114889492c315ec262896095034134328922f150241365809317160241345808a2f8e461d4cabc49d9945e0e6c4ec50a18e461d6c4de4b978a8a15445cb49ab8c9e26ac5104f2f844253bc1b793d328ea0cf2582c34506ee0a0a580c64f13e7154459349ab93e646dc1cf89aa95cf026c124803294432b9c4f9498994420e5c580494986de0c7c7d38217044e03c46bd8a9a8d3715742a88948824f35ec31940e98d36107431a40e78c7a4a94073871901d2049c2eb85bf259e0fe492486f710fa3d62093d2a501d24fac093931701ce1d4c512863d044a180c1fc92cf22a24accac6412781ce1d5491992a5024e4fac4c44aa387e24aca093d2a501d24fac31e92cb259e21f495990ac81d3039c38c92a50c7a049c2eb8f2f0ea6162c2df90c510fa08a455183290dee03a485092d89547175cac24127a54a4fac09343bb81ca4b6215dc1df0b95049e073875524664a94aa58aa301ce2c141da83bb254a18f4885812705764af4167807d2599490e04e83128577049c952863d0c06039c58283b50776442c4f082bb061655d215dd4852485049e952863d01ce2c141da83bb2216049c919954b0226538c15d519fa33e09f2abac3a3059d2c1631e92a52466049caa585fd0c061bcc5e7957b16094af6aa592330575049e0738755024d42861da8b04824f48cc07392a50ea6049c551c225131326245124127a4664a940738aa30ea655f4a31812709ce4a9431e8603259a00d44224127a54a039c91987532afa28941b487190c7a4af4093925b258e091c1da910b214155b6185805f050548ce95285d501ce1c64551824b0c7a48cc2fd53d1a61e01cc351846aa71f45c408852338baa408c1e691409547552c55192a524664fac512524385060d3c13e523381ce1c6495295752466490c1fc83f124923d8c2ed85f70e9604ccaa5956d271e1d141b193d104be096416595772b1b0e7432889b0a71f2a8c95292332486552c07383f907e249247b1874b0266))) (q (ReplayFast.packedGroup 6 0x1d545b9922b16de1bfc0988b5f0e4a216442887731ec24c5c5b3915712c22ef25afc82911ee03fc5958b1916be0fac37f81310e4a214c40d8fdfa9ca3f7a29dc82911ee2cec07f853b165548ae3ad916b905223dc07f916b1655486610485ee9053486491589e1260623dc6c78828a607486491589e124564864a9d86ff11ee20a4098872510a6206ca7a8e8aa45749bc414521991ee48ac414c829215a20a4a8f88f72432273c414c829260650c4a05953f11ee20a498194312a3e04c4abf875528161bfcace8724aaff4c0c414943128162a4aa8cd317165150c6414813128621bfc5278dcd07c20d44a9f5431aa3e23dc09880ff28621d5437f872510b21544a8c8b26a863547c47b930302621bfc3928853105a206ca18957f2b4b17446e695a51d1555fe2a68b508a6f140c8f985371b8150c63928853103603fca188b26aa7b292c4d3c39d134d547e47b951f0eb626a2a8fc0ff27171d6c549530391ee4c0cae580fd020a1bfc098958d1342547c9c5953aa4331d5437f813123aa21b490c8724a6074c0c47b953d2b9653bcabf55cbaa7a4c0ca9fc551217954f6a9e93030dfe23dc09887232a7e5034392875502625676ace92190aa22cc2acec551165948664288f6110b21dcc34192192b332584360553fa60654fc2a88b0eaa7f4c0c37f813113e60f9c6e65303aa7a1d5447b80ff020a1bfc0988d3522661d6c89e93032b8954f6a9f953d0aae564a432c8650a9a279aa9fd53f2a7a23dcacc854d29de563aaccc1052b9554fea9e89a98aae26a2a9ec8f729bf03fc549538b9b1e278256ec39515b94156347938b0155363e11494de94f3155c2a28a7895ef151457b4aed8e465032493c0ff2b9251ba414c8292b9a485a424d39f2a7a3ada414c8292b3242b2414d599109254fc09893170dfe1c9442c88292b3a567c1ce89b10c1e26b2241c453090521264248b3715da4152424caed10923d4cacc95cf0eb6249c29d9590924f1bfc2e881311eda2cb44f58d8f0d02249aae7c6ff02621c9442c8aed1ea61d543ad85512a332cb4a8c8b3095db5734424caed2b3204c437f872510a6293c2e886ff109250ce524853b148d2bb67a988f72b322bb24c3c5d10bda261c3b54aed826242b437f872510a6216452785d11b9a0f8462d85130eaa13cc27f875b226650cca3795192b922bb2ae6c10511ed572ea778ffc90930c5c1ce8849217a13d44d255c986560a5ca75d4eb0721434e00e830d05fa434aae3c3ef24a1570eac390f4ab834c5c887559991ee27c607f921693cf279c4f8526f81fa23da6a4c4fd24de365a499c0ff11ed245e049875c91ef23dc2ae893291ef23dc2ae891691ef23dcacb4927923e2ca247bc8f70aba23ec1cd8909021623c247bd5970aba352449386ff02624a9447b822f26c256043aa959913560fc419e953504e61c94a6482cb10a251ac8c782971ec2172c712857b0e6e24e247bc55d0dfe04c4ae148f591ee150447a493b8a8a24ea8d5c54511e935262ae89271a9126a68d589a8921f042c9ea490b92161534487539d8aae243a493d5970aba1bfc09895c10eb624d439288590ee6570c9ce8755124e24e4ae2c6831d2d570e4988dcd07c20d44a8155c18aae24baadfc1c713e156f620d920c9f3f3e7c10555bb8f8e2c160848b04ab734104942923ea8bb5174a614fd99fb228c24edc9db14613f467e88110ab6f082419a55b5961e114c59155b389b25302ad8c3f9154556be56f828713d52c0638d84fb1601343e2d58d0eab5b425c2178c96ab570c3499c55a98cba25a2ad3c09504f1569610483e10cdd0b9e173824eab4724241cd88faab432924acfc39d1349244e30089130bb254ba99cc2cb05a2025499c559d949229443078a54a6c34d843e3559981f20434a0e5581a59e4544a9a50a5a14a2d42ab0c42307ae144a4e7c9cf2159467e18f919e8f9317543e4551587665452313c6eb0c4d51c637e9470a8b71444ac0542b8b364f023afc0d30ebd49b600d926ca7bb1764ab04ce180ca33827fdcffb0ced025e03c80969abb12fc6ae458d834e1632927c65528b53f36007942a85bf02f49ee41f185be07c2504ca09249d28be3888fcc8c1f1c1c3074233846628ba4edc39b13b504f69a7813c8cdf538c33792f8941315442ab8a08ab2b00fc3c4491f923e48acaaa891f1292041490b522b81fa53bc082957e97971784a9a491f923e27a60859596923f247ca8189e1063e3cf4915855113d128fe9669374923f1c8c48f93d7021656542ae891c923f565470e82212a062f2cacc891f0aa204c45958b2d156e1d5451f8b30923f15442ae891eab37155448e55999c3a1c6c27d80f9021a50ec95e8350ab2b540caca95978aa215744945595863e3cf2478c8f1073e23ea4cdc99b073e276aac9d267135156464f6839f1349247647883991239563e4d4839915c93bb67768ae093ef27dc1cb8aeaaa071574a81504d8cae4132ac6c9eb13d30e7c4d149a193420e7c4f449af93ee0e7c4d7558995ba0e644d0558595d60e644d7557f8aa23ff25e5c659179524862ae85451dda24824acc55d0a8a2562abec249060a09e2abdc07b1c3d55de0089575810200fc85f5063a786418aab2cf0d194a10bc781555d8e361bcc9739250aaa7088465f83212a821e24040954b85a254cc1675541a9c6530ca99c3050555) (q (ReplayFast.packedGroup 6 0x23c2a42c6f51356144a9fbd55d04c64dda9b5c09b049d4c0e32d875c934302a49214919934232fc11086f50dde0c8c9a692f712321e24008936b0dde1bd498193f7241a251a9fbc42324ea23f29b5d333202250ec0538421260743a49eb52f7844256ac32c92f69233268465f831f0dea0c84a9a8c0704421bbc9a683bf06461bcc0f08e69027616b4aef8d3d21d21cb471289532672567412e8deb260624629a6cf51068a49e606682d09cd350ec1ea841708363a6a4e1c9470e2250ea4d0c9a1128e49e411389a1138639a487482170e224d3492892e30a0e037c9fb936b28754fde63e80a7253a52429b5c4212012248c0549314a69b089cae85267813636b2926c17d249a27f2734c1e701ba1bd437786f3063e494409d8a3b07aa39a24e1d3d7134326843ab88f10ab2499c4e1526f9d9e3b1c2198eca98c30fb4a904b099612318292bd2570ce9268693c8217044e54d42f1801b1eb226844f0831f0dee49bc7a8809915b2007c940526f80363d6493784691832007c2da9299097a21e2937c01b2502029c8b295df0e1e109443c4c078036301a4d0d279042e089ca9a85e300363d6411489e1063e521437b87111cd6198c9378f51068a033c04c928127ee3bcc41c84d5134149be93c82170452089c4f0831f290a3d64a9a85e30dee1c443318c27050256749378512a50305fc63e4e67a512399c1c652799f4e27828e8c4252502571a87fc6632be653ea84ac6f317f24942614cc290c8a192c60a4815902a150a824d5170c6936b61519090980f11a49a649058292379a47cc8f9073e24120d5c1ab1b592ff637786f5038253fa5fcc45f0cf52fde25c867892fb26444be4beb903642525f0c68121fd2c2e93c857494cb40749b5871b2bfa29949bb4b07a0922602313c62715352896aed8143992e379c0a18d6a902b2c1c512863f102a2fda512ca2517f215f45f04b07960e18fc5f54b07944a301a44fc89f23a22ff42be8be8944f2c1c1cb8a2694572c2c51555ff9de610f476d55bd8afe14c2a2ac21b24a5456e00d871b2b792c0e17586ab28aa456a511ca23072e2c0aa93d5ff13752eb633195270d1127fe1f383e913fd2e1e5d683e5170d550e1a883cd2a85583622f8072ac170fa47625609a5be08fa310c2830c4209e2b03cc231df558166b38ecb0682394aafbd275084257dc2975603807e014ab00d289032d57fe9378400a20303d408383370e961bda660cfbd241a006c88047cb8f96006c23849c38ab215744e14cb1879a3eba656c5611981312e4229093137732c42278443089232b2466c5d720d921be43788cd189525b64dd896d085e110478449bb9e02326c21a8efc91e723cc2a9855d137557f62ee8a9aabf7248c80487c0abf33fbc74d4cc78bba47ba658ccb1088a10f46634cb19962112c79655018de21bac2ec87c92a0250eaafbc0a7202157d62478923112157ce1738282abe3042c1fd55ef80160a8428c55ed81520a9c10355eb89ce0734258849500f213baaf4c5e10c6a081c1788f2eabcf13fca9a496d993a10a46504941879e54d230ec61d04f124f64a0896d09aa24f2ae3c1cd2b8d57960e68e050f81578e4c0864d12ed57864ae89650b12260a4a0c4d309b22502aefcded206157762d695db92a63bda623c27504b6311aaecc45f245d575e27784b51a4e48baaeac6ed07bd574e0a38d4eaba3006c0884ee7aba218243058ee6aba3393c3038e58ab9f4f949428072ab9b1194055447d89d612d4812847cab9713ac9a78857096a18d2ae3ce050cf9567627383031a4d42468488676ab33073430d87c0ab0b0bc41514f87aafe3e1c84885e31f4955fe11f8676aa3f00fc9c754f587f62f52a72c01d083d2c265848de2a863384c67982b71c854c0e7668d6906823952937c3cd108948ce00d8011022148ae18f94aea2d712c4a23515382023e9c47b94c90596021c04d93de9973187c2bf8fa5285d22464488cb8943f191c3268a1e989721bc6254a17920a151c50b5135897a0eb286ac2532281415e08690d0a09325744c1947120731a0c41e4bd5a0722f548248c92a06340c42ac853f12b940c64b7854717b1377677a8ee90cce3a0a43cc87920ad368e1f984e6981707ac3cf90d497af139c79145438a862f5a5f7c5831dc52e7637983de90872ec45ce8bc70c9a1a0c381884294170e6457d4287850e282a4e3c9c707322c0a585c39716152fb62698b909397272c1cc8b0a97af2f5c605858917dd150e2a18bed17dd2f56818842919192c262208ddc83cf0cf401e81e693932c244e44b999732152c29c8bd497332e645d14b0987322c226c3c71f025e54726a4c74b24923d8a52dca5b0e49255e2ae854512ad2dbe1a88091254e16446d18aad2465087e40d882d1e42087c8e94b5f89fa35241e7857894ef361c6bd92689433530ca7182e527bd26be98d902f08ba05cc9714961a8c2477a499d4c31d66410491f81f700820f3c98e92af1fb6454a414c6832b32286229bc5371052154455b48f7845e20d419e81012b8d20a629b88f7126604147ec45378a6e20a44d7926f0a6e20a484245379052258429b88f729de56124b0c8290a6e449a29dc17514ed14de41486ff11ee04c49158b6f0a7603fc595896101fa294c392831710a6216483987d90ffe1dcc29b83351692082427b913528b92586414916b11ee) (ReplayFast.packedGroup 6 0x1bcc0828053218a44e498b883524b223dc91783cf079a027c3e08e9b096a027405384c1211a14ac168858504ea397c1df825b1ade3bb204fc101044223dc8248cbf06421bbc37a953322a5014e02d89e10442041465f83210dde040404f87570eb2066cabd8c29245e060c30e872d197e106435583210dde1bd411083bf00a6055c0a6827505960aac05280a9152a16bc2778b991bd61014768405380a60ebc7fe40538dde1bd4029873888331bbc37a841900a614c40a6873880a7014c491841714bd1ce629585310c433ddc43c461da1d2027a0c1c05b020227840cd922f197e027c08286ef0eae1bcc37a83bf2bb22fe4693829521d2060c74d8fbf014e1304295858508323bb46b78ecc883348c41d7c5391dd9096e6518f0b086a3c620cdc05b13c2088404f8759197e0c84080819b20920aac04d80a501524234451420d994e3c142208f1c8337016c08089e10442412465f86ef0de6041404f922f21d20a543ab83fb09ce1cb40c1867507aa3c8c147827505a1060e37986f50ce60ebc359409f877e3fb43ad809f0a6e33540c18c230d56198c7358f1e8307016c4f08221020a3fb465f81830eb6040491793b1013e14dc4e38cd506460c8437986ef077e066c10693f71392096c16594750c7a3b4414183e922062012141cbc30d062f1a12dc27504b6527a106c75b2afa0aac16582cf05f2083414190610b92057c09689c908320fa48818539100a19345f2441990862f0a141d527091e09747df863a841b3ef4942931112d9066e9d88537138e1bd4974936905960c145818e4522761ac4247841913923ff41f08c47108a440c31e8804813f016c08089e104423fb465f8183245e1d6c19086f32bb2349c04f86631d360b9c26084dd02ae172a04fc05b13c208840828fed197e060c3ad8101245e397c693867f0de62fe4aec93b1013e55ec37a83bf2a2e0754106819b050605340e1857b0b36170c3bd83e11ffa440c28787fd1ec21ce45bc42838c3a0a0a0cdd22f1a4e1d6c33f86f317f257649d886ef0dea0be4161849509260f847df84c50b8614ac0cd420d877e32fc0ea867f02020884917875b020a1bcc37a820d029a070c2bd859b0b861dec7df926f0cfe18f450992ca841b07540af812d037e4f0410682c3091a18841ef420d877e12547df92cb13260f020c1cfed0eb6060a0cdcffd2206143c40187730d8a3d720c1c9e100b604141df83fb1cbe060c29b8b89033607b63318e6b18461aac798419b997e0c84110810102820cc430290df1c5e0ab418293a10556346c744802903da08343d987b5202a1de443d8d5f1cb6096c64d418380b6278411081051cbe0fec7f685b9197e0c841df8101245e301c0c1819b172e397c1fd83bf138e3074762419b855a05043318e6b2ada0b9c7198db31e0642340ab814d005a347c6f7819b277d2e5e72f83fb077e2e5c86fc2d1051e463c310896c972f1bcc3778b97058e0f5431d825d18e52e5e1858e5f0d3e545c275942b278215ec5cb9111259541269d182ca9fdb016c082923a9abb198c735935a9763437c4de477b87be12446ae877b058609ea5c4cc1d17122ec2757c28f2b4d3a362c8947e980f48bca568c069cbf33542a8923085cf0a0c173827e98534ec472f4c218cf6561433a4b8987ca0fa45c44c1d87ce0fa45be49b98aaa2eba4bacc29184125061d08919aa7626e441c828912c523ce0e38b588c333a3475782b31a3d0ce60c181c301f20ce411f94fe867354d42f190492469016e30c8f510132016c19c8789044225d219cc9190c323eb47a880cf0b9602748ee805b0132026c8e38217045209bc12a95351eb2006c4458513067225041e683d304421d6c3ac85cb202230749408091138224747f688f29383151c2ae89c0983b37a4a48867b0efe16dc29b89c922da335460e8f14a38f0cf47d380f90dea1bbca4292510a26222c0299491241a16da8d5c4291e05282e219842d1e0125d64f0831f2a4631f248ec9752bc523ce9c6891a8c3324643ac88f3063e399c7d3822712321864088923301be31f41c6929d0366172cac4853c8c3324643ad88f301f23e9c10b831f1232089c7ac85131b1254d41e68941111608a465f8a0b123a0f8430c934f2502170ca824fed9fda0e7c8d546198b9621142bd863d0cc618641638537190f25fc4c08977123640fc4c14a0b91e63e9c11382171eb254d44458229063e32fc07c85131b120f344a08e671a7a24760ef91c70c9243c442286630c320b1a479c919190e1d6448e855d11e6154c5055521aa423892ac4c8fd1f2e14cc8b7885f060153fe0c18f85038641b2a35ccd518463b424bac6510c9e25d2643c9e1197e088437a8321021a54d4289888b00a653fc0ef946b05a2321c43c55218aba3352a7fc9e1197e1bd4377810d0a26014ca1d933325ef34f448e525d92ce4d3c72282d0a1ff26ac31450579cd6198c652cca508723c3223ed34f09d602a4151847c9233415c11090ff0f1200dc65f831f269a4bdc48c955309ce5654a7f8bd512464972a7fccbf063e0c84110957d29fd43fe82b8cbf04421bd418f934d25ee0c8448c810d2a6a521444590ff21d24ce418293a129ff0aac16750ff864243fc95c95dea923263c6bf52b98dde4ae292ec4772b11415e48c905713c20c7c92e5057923207844f0831f0c92399c04d90571a7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa1c1e783cd0daa124c03c861d01fa239a143c20d0c36014c00e82b1013e02241548537041e19743308659077e042c51182870eee0fa436a848f07aa3bf44b689f50c1a098c72d4777977e2ee43458bc6850f3c1474783e9050d186e00e8053041a0ac404f80890552083c32e86610cb257c430d461d8c3a1ad635a89f48e73491458646b593ee1a2c5788a2c8c3b3c3c78e8435194d186e29b83bf0216288c60e8f051d12497c4fa868b13ed0226008801b003a349c30e957f08d20222158c6590c350226151809b014a022447b420f8cc2042c72f420d813e08346938053003a181c10782b1077e264c7684287977e0a1c57d42b180a6027c1068d270a6e335492c801d0c0e083c158460784425502158cabf1582473c88582b113ed083e04f930326ee08340298d270a6e083c20c4585821626f220cc0fd2061083e2ef87fd0ef20f34af5848e841b161410783d9079a08343bb805302161de400e809f0c0e1ce435a83bf0552106449f8a1f131124fe273864d0c862e345bd8c0509a63c0220ccf031e3e3c545c383e9176a106239cc0fd1385181e10783d900a61de404f86748b0b083c029810b083643a44de420d80a6027c1078779079a042c2c283bf07ae007430382130e7203f44e189ff0ef203f4110934d24b2139c085954b032615e41068bf3140e282c2a9893e94172e146078c1518223c445ff4a0797562ecc3428bae93ff014c10783cd0216027c3bc85850c0e1ce407e8221269a270c27383bf041a582c4f3cb2b08321a0c59649c3a462154c712473980a6027c1078779079a181c00e82a900a6027c10992590216270c1df810b09ce03f451087391e0a3c0477f8e89127a156433385531745270e918854b13cd264e4fc89f70d0227d239ccaf3072e27fa303c3d90ce9161620d865b13790f7e30486071cb90f762ef95d50c61083e02983dd0216496410743dd80a657c44c983dd0e72027c029810b10f60cf4114858513861cb437686eb07bd16162ef85850c61270e29b8c2319aa00741df887b1e0a32fc19e8b8f055228ac51182091d1e0a2492f499380a6084c92c95f109ce0f7443d833d04de3c8a43dc6f51739084e085820f81fa4f5a001c20f0006084a35ac22101fa4d3417343dd87ba014c08583db10f50f7602983cf07ba1ce404f853719aa0efc27386b518463c3c78e84291e091ce604f85e30e7219d247bc185252e065a39cc8f70e72014c085872d0e2203f44a349499292282c77e843f1e11252678691ab1e3523de04f85e30e721ff41e7801d00a62f5c13780fd1ea24d34933487b81fa270a3fec65b22411ce61e78843013e014c39c84e70cc6066a39cc3cf0bc61ad635a86310eee161235ac4e70cae161431d82631e45161637787390679027e029809f0ef2161434483cd0ffa1ad4367848e8d6b0f34a46848e8b0b014c3448053013e1de400e83d90216161443d8757003a4da49e9853719aa00749b483cd002212fc1df809317123bfc74489bd0836492c35a841301120bac7808d1b1d5611e41598a0690f74dc492b861b844203f4ad54585813e014c25f858510f61aac358861b05d603f4573487b87b21de425f90e91d35210e11493e48ef30f54344409f80a61de404f88430d921b3c24980fd068a2112421c0530ef2027c3ae884321d21aaa421d2590ffa00fc0858401100b007400d83d318420884adc830329851ff697c87b58d12178ca0a8bf88ef316143ab805301fa161492c809f00a61ed4af8868900360044874872d0ef257523dac58524b2014caf885850cb61dec7a88bd68ef7026c04e86b28ef308fc355458580a603f42c2473989ce57c412d461d8bc6495a2d7c2eb0625161602983a582164f5a0c1d4490d66490c356409f80a603f4029810b013e251a02dc05b1681027e0298689013e3ecc19e83cf0e36060c367825b9e4609bc0cd418389761acc35580a508d2404482d8532813f014c3778a3b0216251a02dcab9074a2b82029c05b0202014ca77919f013e096c0c183cd27e110665e290e717810c6618c8431089632ea18cccc908723ce20eec05f03ba057a0c1c05b00a60c7c8cf801b04b6060c18c81050eb252c218cc09106324a020c1c25b013e014c02d919f020a53bc0c18419014a029c3248d27137a1d5c87486b28833006c18f92810a1215cc2da80a90982349c324418380a6016c080919f013e0414a7781830e2248ea18cd29d0631096e04f805300b6467c00d94ef063e0404aec845d0c9202949404183863e3ecc3e693f0813f060c3ad805b00a604140c1809f0eb20c7c8cf83d50036096ca5843af98964d44140425b81224a049a7942a813f060c3ad805b00a6363c08283fb013e467c00d831f10de017c0cd934f09d64a0425784b329b5066e8d1825b1e5a10c4792409f83061d640298fa704de016c6c7810507f6060c080919f0036007418f86631292027c9a79281115614240ee878d21e215cc05490248307060c3ab8fec8307016c02994ef233e363c082831f03063fb40cd83af07b2248c2bf8711084a02a404e80a720da19221d7c3fb0e5a1c44ac684e72346139c2a5853904b62dfc5d284d51e59096e21e842b1e6d066e7d38d8f233e0c7c137819b0afe1c44212809d014e534a0cdc10509ce53d20c1d0e90eb9027e1378cb91e45014e02d810113c232fc11086f50dde) (q (ReplayFast.packedGroup 6 0x19f663e838b2a460a9479e94e486730d14168833885770aec4dc433980620cdc4f085dd28722a6ca8188f886331774122949885db03543d3921b0625015e02b82a980a60dc4085836f144504ee0e682c680af014c02b87fb0632259c154885b0442247407c867d066e0434288813b05da4af46ba42ed85da57a4aa5413b923a0c640868053066e0aa411080f90ff619f41f0837106de04ec79e8d7b221228ec9a792812a0a15ec5b1833914ca321a154c3190ff6015c09d891d0cfa246c6ba805306e2259c262836f06764ccc50b824504b235644bb8cd505521afa4bbc053066e28ac1c5491b80a60cdc79e47fb80a6247402b89770ff6246a4e5c25927351fee11080f9066e04342888845079a0ffc79e8d7b2a6a4b0ca3687fb04f9272678a89c892ef19f448e805712ee246a4e0c0a9041e45124bbc05306760cdc08680f90a2221141e689771e7a35eca9a92c32bda107a4bbc3cd153a54d49618d7b1f5e081c14e924304f919f648e805700a60c644e589670cfa088416782d1052a0a6412c80d51476572a33ec3191396247402b80531382177419d8337021a03e42888cc712ee19f437b49c180a60dbc48e831f198e0dc409d88f9938223e2515c0530676477451087a71476282e122827c93970c6448e805700a60cdc663851112ee211218cc91d00ae014c1a883370631271e12294389373271c32689ca929f0b4412c9262923b014c1b8836f0276253a48dc05713750ce63268b7485772474328864f137104ee29b85dd00a60dc402b8a1f06de0cec19b82bb021a03e4663813b1236144437b8977108a259c50583bf0cfa0b3c16885c30b920a6412c80d5003e28ec19c467d8cfa285e50b827c8cfb17741228f6f0c564a1433e4a0b9236015c02982bb0a6e0cdc663851112ee21144b3833b2822282c12c8a179c9218d2505c053067614dc48d805705760cdc086851101f2177437b827d048a18ac942867492ef07340e482c69237014c19b85370576331c02b8319937621bc28984b10dda50ba15dc05306de565a02bc05304c209b450f836f06e20cdc5118977077e28b45808a0b0a6e335402b801d211e19243d4841f097a0aea02bc977077e014c1b8836f04da098419b8273144628b4505853719aa524407c8b010276043431e8cb90c920f84288891b0c260c648c782a91d32015c15542a98552286c50b4a0b9e8e282c5154a2d877e043407c863d145a14dc66a8f3d1af628ec00e8a5f14e21ea46bf864907c2246c532c547167d297e52f85110c261bdc30f831894bf316c8988648945b177451d8a0b840e0a644f0497780a60dc41b78a1f04da0984511810d01f20cdc6bd8977145a423ca1c8a0a945b28b408680f91af6544caf39535127e32e430983cf0cea0c649a792810b8651324bbc05306e20dbc50f826d04c20cdc5118a2d021a03e46bd95130c7a28ec00e820728720a745058511153a184c30f83e10632131424390611832246c2a38be517d22f748288be2923725fc4c089771306246caf0903e86330c6452f854717ca2fa43418be294bf25fc4c08683130528eeaf3888b2a6928b608680f91af614dca1c8a2babce54d449f8613144f0f3c33a4a23ab2e253a510d1dd041e13aa50fc05306e21d7230ccf150c31282e086831f01f2544c49f82450a26316c3769281014e4ba4a4b4419883227ea503d565140e326c21d8efc940f111c2168c9c93ff48cc9da49f78aba38924e1c3512bbd26269449011068e365c11f80a72bf125b69488312927f043453d46498c9224fa143c6ab0a6e0efc143493f9dfa10e464d48f7877e397c781842b1e191afe4bf891d160d186630c86be8c9311142158c9c8c5308a499043afa5323122174d55f21f10a7e8bc8494850f33546ae40898cc60b9a029c0890eb6014a04fcde7028a35aa029c2870c520c7c7d3805301fa399c04491e5045232fc04f85370c92026c7a887590cc639ac0a18936813f0a7c02986291f4e0c7c07e8089045232fc344810b050e1d643318e6b013e349c1748f5123ba3b3a174cfa7063e085c613822705020ba41d7429f81120a7c3ac861b00a50a7e314831f07420e2c14f80531f4e089c3448287042e309c07e808923ca08a465f810b0eb2198c735809f1a4e0fec1d790970eee54221d7ccbf0d5a0c4c04e83ae8eef37242e5462981121d6414386290d5614dc1df946a8c5302243ac8053021603f429e80530c520cf411380f5021608a41df8287175a39ac72f8ece8d6b164400f462980a603f4044875900a6042c29e805301fa014c37a86ef0de639a4344461d85ce53ec9b58f50813f0a1c04f461b821603f429e4419872e2bba143c05301fa0a1c029810b01121d6429e42b1821614f2143c053050e0cf407e8217044e03d4158868908362992158c053050e03d419e82270c5202243ac8bac850f014c07e805325721a22044c05301fa042c0448946842705d428484690af10226044831f00a61a2465f800b0bc60834109420f81523c1a106c50521e5060e18f838d1a8e064c0c780d6813f1dec7a881828113014c344820f041a027c0298089050e32fc9e9947512d10a1e029820d0eae024c04f820f011214dc66a83bf050e288c35a8f1f0c86289a143d377083102262f180890cea32fc4b483d518e5083e106809f077e014c3308659041e0ac404485370c36) (ReplayFast.packedGroup 6 0x14c293c37100ad0816a75820506210e7e49186d324ea37246b84311936e0924a0d42bb926e23cc4d940e9916a21dc22094c6804b014c1b7831f00060dc4074802519f21d6c1d3810b28522a6c548402581d2000c01291b681d3000c32c831f00a60dbc07482bb04420c341688345006e09f4315905d0c4a3e049c742bb804a014c1b8853700ad03a6001865900a60dbc18f852706e203a4110830d27a60e9c16886dd05261d6c1a28037231e09f4316929d0c4e577a074c0030eb603a2124c0a5054a4f0a074c0e90492014c1b783712bbd09260018659063e0094124932b1796483a074c05306de000c32c831f004a092431a852701d20c7ca1692331382107a074c659063e1c6c074932b241e529c37885e1253a29b418885b302f6366c971803104f90096029837106de000c9b8875b25420a849eb80f9021a579c94285128007014c1b886290a6e2dd402983710c520aec1cf83bf004a08a402983710c5214dc66a879118461aac71a86bf021617a419887a7055a4b9407a80030c7a09cc13082770f665324a618eb11cc6329c80a807d05ae2204a0e870507fa20f41e684351e1d1e46012805306e218a429b839f262e106235fc39f00a60dc4314853704710ea663e89fd07190e9e14b83a8873f014c3148537073e0dc40858b2f06de241a1cfc6290a6e014c1b889b30c5214dc02983710d7e2dac323839f0c5214dc029837116e21afc5b585d316f21a0c45e88b915860c7c4fd83a70752219c14295828d7f4134012462980a60dc43148b7500a61e44314c05306e21afc3cd80250c52210c2eb82290b1609cc1b7880302161fea401c5d7058e200c20c94c901ea530c427807d07fa1f0474d83d1014e130409b91010a661c82401c5d7083253244278e9b014e077ca8f90110eba49dc39047fb87f226ac1f883f3058e03e43fd479b80a60dbc42d805306e2009431480a30452162c31e872510a23d8435f884306de0cdc4f4803f0bae0b1c3cd80f907e20fcc3fdc51113121bdc390875d0a663a342cb95f88f37397c8649559275d1afe02983710d7e2dd435f80530f230dbc2ae89348d7f009442182290bae0c7c35f87770b1618f4314805306e20dbc3fd8b7900a60dc41b780250c52210c114858b0c7a1ddc2eb831f0d7e1fec5b589fb0d0a23dc3c8810b0f362d3459783ef24022c74736880291ef0e7c4d947fb8ff6216e2ae89388ff700fc18f87fb07820e841c680df25c60fc4acb47fb807e19fc34287c1250a03d44b147a78a6e10621d4c221063e418c18282ca874f47b48648bbd105a0ea41d3883f29823fdc361479b863e014c19d810701ea494c11f86be8f230c7c0ba8bbb0f211dde18f8221053631fc18290628d7f50e4150824120c519f635a87208c331c9442988392a762fac4b14527a51231f40de838c89a3178488444cb8a6e2d8a23ec4cb20c50aee29b8b78850f0a1c0a4814518850a1e63181471a7d09261248d5920c508e657783991365022e92985dd138d015e4d9839f13f5009602b805306e208e4143831f011614dc61186ab030e39ac3318a1f0b720dbc19d810723ca399c7208e111b1a0094666834504e243446998ec323ba13446ae4239943e022c029837100ae0dbc11c826b04be0d1433183370216041c7d6946921a21e6c04e91dd08fa54844a482bb084111f608380f5047e042c3cd86632872494c0cd82bb8eee109211cc08b00a60dc402b86630676042c08380f504724ed47e683fb07a6117c693867b1d361dec04a84b504fa56e42d74239811603d4083805306e2015c331823f13760aec437408b80a60dc402b8e6b0cc60dbc04585370d560a1c611831f08fa33341a2827104d6097c6998ec31c8239dc733803103d61e7c6c690d1047247746ae447d80ae014c1b8808b0a6e308c3558e6b0cc61114798844b08723d347bd8f3e858f248c81d86748577248c2588e9a8117014c1b880571cd6198c50f836f066e022c1a280311f5a51a48688099013a477415d89ff0a2203e411f85cb0dee1c8429385912502548478684311e350aee331819b1246108421284912a8648ca045c053066e0cec1b880570cc60dbc1638259012a0aec01b939b010a022c9f6877b2bea4fa433c42bb812a39ac33182cd19e20aec4ff803f01f211f44228619211e288461391cf20ad1866243823f0cf511f6491903b0cf10aee04a82bb08fa2114510838b239e281a23ec09508fa0d44a3195c688fb48cca168421067302a412742c780a60cdc19d837100ae39ac331836f04fa0b1c4ca803705860c149d090632122178c2f2953513fe4b8447b42c780a60dc402b8663067609f419b836f06720b3c14c82c713fe00fc07c9535047e4a141e686751d3612d442242c78cc60b1a19cc663058e27fc01f80f90672423c1ff83cd108a0bb406a847c8673318411f93b9150e25b2163c2bb10de26ec258935085771254491886e80af287c029836f06e2015c13b826b04be0aec1638031021643449759429241e14f2163c34500623eb419b9469021603d486881970b960b1caf88fcd1f52124a163cfe903363e6c16381c907ae484c291850c8577014c1b8836f143e015c13b827104d6097c19c834500620cdc868809b013202748ee92eb05a218d429b86050cfa335408c82a7057607344dc8618857714dc66a8f3d241e4a9c8b482bb1391))) (q (ReplayFast.packedGroup 6 0x4e6c04a88ba8113024470e8221090a022407e95ab0c611cee0488e1d044209ec04a939a8c63024470e80890442121419e810701fa0c840de861c81130244318830d0c6202441108485067a1bcc70e853700061cec0448101245e1194a8785ab025a23f2044c723012238741108111090a18c4182833d0642093c3a48789006202223a4c09104420444391810d29f91cee39d8749020a2e823a4c0911c3a0884242863106160cf419087491ea20b9a3a4c63104ea1cec0f08091090a387499982211f4e4bda39dc0911c3a132a318c4850122387411082d11d5e4e6a315c7c303265042242c4850122387429b8003044218ac19b810701ea53c411f925322fe0a644e5901e8c571c8c0488e1d000612143aa836f02162a42313c5a724d506f608881bc88cb11943518674890b024470e8537044212142ced3a5006e5042242c36f090a566c7fe448586de024470e85370006127449041c38e761cf439f8675038657320dec7230cc504460488e1d0a6e000c11088430b16175c0de936107de0fdc9179251197e09cca6494c3091604449c741bd8122088470e85370bae210c1639365000600fc0de833d21fe1bd43778321064651ec94287c10d46121407e925d0c4e543c2ce85ab0a55167639189bd0b3a4f02313c22128fa5322242c0911c3a14dc0018843037a43fc3918288837b024470e85370bae08842c58843000609cc19b94c92736549414c81bd109e044639d87c0812302449f580910452000c29b88430b16175c08883ef07ee49442428fa704c250e497180df22e21cfc1c6448581220444114936100061c8c4f080fd05131d549eb4111812208a429b93650bae162c421800302220c7c7d38d8f04e6098413b803f287206f47e392f50bd64a143aa87c109ce1a8c0c1c749030506f61f895348223024411485371086000c4f0810b240a3f1c083811082871f344674111ab9e4a1415186a50f81024624281bd0122196448f875300a61c7412593268123189c088871f090a0a247d3831d02863f1406f8227042e4b8c7dc81bd236e0c440488d890e4618ac08289c28c57050c0888289090a189c38f8fa7063a3f1406f8227042e4b8c2bf901d257e548a1d7c3af0ae5189e2428111037a0a243a98e3d1f4e085c113820901ce1ddc0828f5912ae144c1f08dd086b749841ad428992f20a221abc5cd0ec10a260de875b10c9050e3188627037a0444242814305121d6c6f64289844e085c18e871f00a20d7c2f181331b35050e3188627044e085c14481bd0222039c18e848504ae0954315810b1eb21e443ad953501f207842f18f630dee0d5c0a195dd081e007c2348c190d2e16d23c8c9790c5518c608286308eef42840de469f8d0e19da34dd5470719186612386188c5308fc028461995324aec2ba440f847e501497142898ea606f211bc0cf04f106f608881bd063a08dc38f9375042e0a2211bc2372a050a2607c810d25c61f3449f4237820a06f6088831d090a08dc38e824b123e177493281bd2a562f348b741bd923e092c38e85dd24ca0c741ad83a1239606f4073872301fa04049208289081e366ca6a857f137a4b2c30c863b0df219fc34f951721de54dc703883c881f0c741ad8fa720ea18a2144c755137908de08880e7063a1214391862b081e1aac3bb89110e3e08dc7d38a0d2ab645bc7e18fb90cc63a144a5423782221214207877712221c7c18e833d04121a6c4be89f913ea0a2411b8c7a8eef18ac088831d090a03f408095551f4e467c10b8311295a485c38f86bf8afe4afa30cc55114d5103e3158111090a38e4088831d090a103c30c89e11222044418e8485067a085c38c868900a215fc8a5859910c91866088848501fa040407886192aa918ae088831d090a18ac7d38217044e18c44888051203a178cb04463182220c7431584851f4e089c10b919f0bc6014490b462b82220c7424295551222189c10b822700a2178c34489e08c530d7c71d82788c4f4dd408843bb8e3238e484083b529e20eea312c4c11d3518667d3831d2291153e360821f898a087a088c0030eaa0444432810b0a9d127627d833701f2043424e454f8222278224ec23f22fd12161b2848512f21272269c36509971d54001449d86ca000c3aa836510ca121600187550223000c3a98110874f1d4c00143a58bc61c5434e857f22aa095c31841118222042c07e93d4855312740ba80430ded094e0868c612a6904464cd81111f4e089c10b82090dfe0c7cac9953b1072192c7b686190b9a2a6c2a0959082230dbc478855b2b25009613682532701000e001875b00a60dc40888b590222014c012836f121e563a088c05306e200941b78557126e2bbc1cc89b30a9e042c59740e999a22d6a012c003004a0aa4ad4805306e203a4001875b06de0e92074c0030eb60aa41108003061a0b4401b806b0eee14dc0298371074e00941b7831f022203e4a9a8625010e463c1478969013218f4940839f099603a4369857b16e22dac3138c0d1726134c2424627a1da1a2c691886681d3078429b83cf01d1189615483a704420444a9a83ed00a60dbc0f083710eee14dc001830d05a200944b483450daa123c9238fbd01d30aec074411185520884001830d05a200dc1d38777004a0c7c029836f06e248cca9181110bce0e348b8924d0e410aa6154805306de18942ae88f08c4b) (q (ReplayFast.packedGroup 6 0x3e9c1138229042e0c7c65f86890216022412d805304b201442f191b703cd096e0788091025603d47d38227042e0c7c07e8cbf0d12420c1dd813704b21c5c80e94f10afe002c2cc853484b3186c078412b81e202440958053063a4fac07e9375020e03d410b82590eae0aec3ac95f109ce014434483d904b50c8e12a835b21a10aee389873324f50966048812b00a6387419e412b8ea203c404882bb020e32fc19183210dde1bd4110875301fa38740958089269a096441a9603250a1d54aa5920d2832064c9998d3d0af217aa095c0f1012204ac20c8053063a4dd408380f5042e18a220cc75302561c5c0788091057638741108cbf01fa041c3a880910256096419186f51086580c90642bb8ea20cf20f6ce1d083104ae0788091011204ac0f682bb00a638749f59375020e03d410b823f090a1d5c20c448587f6139c8e8825a857707b40958751137907b604880890eaa014c70e8759083104ae08580f181220aec18f8cbf011204ac15d80911f4e0c7c65f80f10d3a014c11482090112015c38989411419079e1fd8b8903d904ae3ab805681e3079c048869d00a60aec7d3822702560c7c30e871329aa03c424241e781220aec7d38227042e0c7c0448cbf0c56015a095c09105760c7c65f8fa7044e08a410b8209062204ac34e805300a208fc09987d1074218743ab891882570aec0488fa7063e32fc11482090c3a1a7402987570e26079c095941b12820e320f3c69d01220aec7d3861d042e089c18f8cbf062218ac02987590b5a1c4c3ab822903ce134c0f0825504ae289440a8de511e11a763a8861c8c570c7c07c8f59047e1bdc8dc870d0005187615d8091063e32fc24842bb81220aec02985a39c3a2782269c053063a079c1af44858e260c740f3835f04ae30d2232cdad015257e21d3c243048e36b21a3d3d1079e01ca15dc7510939096618e83210cc61872048c36506de000c1a3871704b20884242831f1cce024408382bb24a64074ade42bb852e0e44158c193059d02461b2848506de0c7c7338003068e1c5c04885a1294502461b7837109a64f5c1b8808909a60dbc04882590442121418f83652b92309c15894eb05260e9c2328e6700060d1c38b95812a6a15fc6018e6b0b521abc5b582bb1b9d149e8c885a2890b0dbc293837101120d94001875502162e9a1d3c25904420e9c18f862b0b390e9e12c834706ca000c19b94f10a4e0cdc110810701ea494c11f82991396081a12cc3a7063e0d1c1b282591b82121212cc3a7063e0d1c1b2800306de096482f8205840a47d4a16831084b302241b2837106de000c1a383a7063e0ceca788e67090a041c07a9253047e0a84a1c839104b2097c0c989fb143624da34ac299209117ae4c0894312f625744b2896f12fe13e42be945e88cb02441b28ca8856353ac0ef8999071a388ca11827c83070fac502409186ca000c19b818301220dc4085810701ea1d4c15887170cc617aca0e42b181220dc41b782b08123060c048827304da0d94001836f068e1c5c23286950cba55247e8469586e2198c1a3846504da0d941b792f52a021802232c36500061d4c07c810d066e0d9400184fb22fe1d2c232434786ca000c1b783710eaa577a0c1c09106ca000c1b88089090a1d540c141c3a02208ec06e8347014a029ca7c418380161062048c27304da0d94001837103064e6c1688299052a1a5403b807d066e50640c9810b01ea494c3a9823f29e24cd40e180910cc51a56136818304e631fc293c371093b022411c418384c209b41b28003074e0c7c2428107021603d411f943924a6060c0488fb308ca1a5433a446586e2198a0c1c36500061d4c1b8826d074e0c7c2428365000609cc13b8261020e03d411f943924a6198c08380f5047e210c9b283cf0eaa11943e084e7030512460448056890b022429343a786e20cf60448418837b004400786a50d460a8c235867a830319dc33c85e308d502462f588428113024470e8221000614dc044869d0ea606f419e81812af61d546939251010200fc916845b128906060488221037a0cf437a8e1d0a6e000c044922d0e2a535c0c09381270a400c794877923520c2c85585a72a162a5c2ba4181812206f470e85370006022491685dd0e2a1a74a6b83a704ba45548f88f850ef206021d3c0910442387429b808921ea000c3a981bd067a1a7491685dd0e2a0b449ca93e9006e49441ea863b04c62f520dec0911c3a14dc00180890d3a06942ee87150442121469381bd27020964168808122e24b8a0dec4850122387429b800301121a740d285dd0e2a0884139826123e20b44040955d2bf9044612c82d08113024470e85370006088439180892af61d541d3849d067a1bd437786f3037a0404082922f2bb2425423282950156044416195d70922580c5d84111893a0e9c08887230cc61cea0dec0910442127419e83210de61bbc0448e1d0a6e1d843bb81bd05ce00c402690950f12117c1f682c3092906f61d381bc8eef0244110849d1c3a4ce224ec49d074f024470e83a68ec3024470e853700061d54110808329c65044318c299020e494c693845f100a4be224ec0911c3a14dc001875506de18c424e93d48e934b8c80e80dd0a5d18c60488e1d00061d541b781bd0e462a440488e1d0a6e022411080f9066e043411f863104b2526451d4631812238741b7822105a2) (ReplayFast.packedGroup 6 0x1bfc00183230e464f942eb891506de1c9442887df084e43d4afc82c702363f1c72f8089065e050c18b85970691046e8538aa281131c8c72f8a3d286602242cb811a884f084c004875506de24542eb93e500061c8c87a95b11f8e565c19bc32f01f619f4a9242138a6e1d5400485d727ca084c26580030e460cdc87a84272bf21194054809d240a0c4c07f837729ed0cde00484cb0bae4f9410984d321ea3f1cafc80a9013a0c4c90b93e50bae43d416395f9084e165c19b8533029a053c13c4213842614da2a4c39b2449149e4e284d3a7ca0fe41f891e7256613462eb943921ea109a109c00927ca000c4e2804382ea084c3aa803f23f2010ca0b817c89972bb4004449d8aae28d2213c5d7012a51ec1209090866f175cafc80a7026e0cdc29984c10f810eee1ce89d6801314dc87a936507760dec2eb8427093a118482193f91d3613040538008893b14dc2eb93e5093a0dea213c5370bae4f941dd83ef06f64384213849d8636124614d8ffa884f118482193f305324b8ca5685790f4a03ac3a344199096357a0e7c2d9039d103e02d840d15810eee29b83afa7ca0dec18d83a5a74a00eca08431b8006430a151c1bb015506f69f285d7240a3f1c18d86a5037a0a8cae7438183d61e7c3db437b800642b21b8d2772bf10dbe14c86cc86cb437434786dc867b30cc1c64337abf24d5c0538d3082871c840a143238c7a162c098431ba61e1f0415180a91fdd0c4603b916285773ecc97c42b585323fea144c7cd038508a611486f684b304ac16580c7059d08a61038f588027004c8fb422792ca114c4a142218a5615fc99242179246402433c42059ebe451c29741eda67e109c33c41e7963a2dc42298b4c83873e8c1c0412b8d4a1a8c055410d803e1d0420741018e2e4c6c2d0852681f31a04229912a8117114c77540898dfe0c6c3ba402591ea156c012405788c24cdc2bb86f10e82410a012c549137d004e009855b0a8223fa009c9010a92283a001c089002604ac18f80031c3a0d9438e824b23964dd406e92cd24f603f487480568007000c3a88003020204ac18f801301f23b040e1810d004a08842689252804b004c095831f0006040407c8ec103860434012808b20bd00960958689063e004c6cd802510b9070e001810101f240bc001810101f204ac18f850322fe16849448f96821b004c095831f0006040407c8ec1021a0884268953505110436095831f002604041028cc705110406009871502560c7c1b794ef233e03f40808fa7003a177c1d2922b062103e600181ed01f2132c54840f98112004c095831f0006043407c94d9042e134402b412b8026070c09581e7147e004a095c12b044e004c0f3833d197e1bd424e915b0d11089e265833727ae000c0f3801309f603e408689d329b1079e009825903870dc4874412b81fa1272029c03b2a95004e009837103861d640f3868900a60c7c106910504b5014e009837103861c443ab81e700a604ac70e87b5045249641b3868901fa0c74008810b0646509c2bf86ab13263ab20f3c01303861c441b881e7063e3e9c10b8227203a04ac15a86bf233d0ad600981e70ea2070c388831f06e23e9c15a873309a50ad600983710386014c27d80f9111645ba0e1c01306e20ad418f8fa70256070c07e80f505750ad6009837124b2014c0e1812b1c3a0c743ab871301fa0d9c08380f5042e1d6493d87b504ae1a243a886ab0832264c2d68efb102a3be20e1c12b056a070c009871302020c7470e837124b2014c1bd8217264a509c7d993f0838704ac15a82290386004a15ac0130e260c741b880f9020a49ec399836684531d4400941e78b4604aa0e1c71306e2134c61a825726e904ae00987510005004e029808903ce0c7c0958e1d27d64dd410b8227045201440e18013047e0ad2129c62d0db9092683084928453079c09583651c3a0c7c02982290eb60924344800b1a4e117c34b86cf0926064c03c869a849304ac1b281e71c3a08a43a980530eb64dd41138217063e094c1888fc5049252b406f916f08ba0eba129c12b0452014c3ad8e1d26ea085c12989bc8453079c0959375044e0d949f58e1d063e014c04481c301fa004c34483bb056a08fc693845f0eba3a6c26084b51d7a06542e541c3811204ac70e80568257000c3a9800303ce0c7c02982290e2e04ac07e908309220884083957b0106530ca718cbf282203d4182950f052e533c0e18d0f14de3e92248c12b0452000c0f3905f063e1d54a78810701ea494caf782a10e8655fa095c00304521c5c09581e7063e014c248822129de55ec73385850bd650b49198fd10bce45fc28195748bd7161438b84fb1e2e45fcae494eb0bce0a4c2bf8d0f180516167488485853653aa114c00303da08a215ac2b516c508a600181e709221d54a778089206107b63aa85848257079c02980030eaa363c09593d683cf02240f6825903ce014c24e871704520cf4110860701fa530c50c800f003a554c139850324aa4ed4a4e4259811209640f6c1ed00051066a56845d0af215cc90e81932532124a12cc1e7093a03f43aa8a90845312740298755067a088431894e283cf042c24e412b84524d82078cfb3092902467728edb2b5a5422029c09101e204ac18f8fa70d1232fc07e8217044e03d40f3825900a60aec3ac932e84b7178c00542598ea2079e07880910256)))) (q (q (ReplayFast.packedGroup 6 0x50423a8537093a20140418267042703fc1094267855a52a4a08826504d2099c41e4805893a03fc1b747e3900a1bc43f1484381de03ec971483d992e106468b405782ea015a00fcfdb003d20e60fb8278843f1a0c64f9039043e219a41ac0a908b64c540d5c45b096a123a0d3c1a7035634da0d3c1a3034e35a2320d0690e4a1bfc320482195422f3c85f4815819e3fa2408cd270cee0a84971480588c247ca401c72310220e6c3fdc90b0aaa156c53447e388c2410c83f817502f24d623efc79b255d19062ab8ad6893b000c24e45279e1a1834730449d893a447486185370a4e1a648564527893a1904863449d8a6e127429390ad2186535c3e99435218d1f4e14d9411010201ec34e91e7154e4f0c941812b0fa3116c33c4527893a14dc29390c30fa23f62063c29b18fe504434e808123ce2a9c10780c68fa344cc37f872510b21dcc856913d05361a743d994130d860e8417c85871af20e3a3d9d0ad0cfe1a1498690c68a4f1d4c856875b0f66127429390c3133e14dc3da83a12266218c2c089a68f6b0a6c34e92fb0b0e0e3c3688d788a4f28e439288511ec2430c8998a4d0a6e292c2938a308f67127429b90ad00ea430a145c4610a060a2c87d87a503761ecc249807b01561a1c80247b38d9e401431647a78536418a3cdc2a1154d1e4e37c86ff13be28e23c8c4fd27ea3f223c4c67f261901d623093f922361bc403a46a185364c343509062893b000c24e417f863e0a6c3e186072786006c0bf449d9a6a1e241ce849d0c82192c098878914aa29443c891ba893b1e241ce874704121e4c1f393fd103e216439286ff09391e4e3a382090f261de439247938eaa28e23c4c7890e8e082429b89b5132226b485694d721851e2632787888f231a6486147898e8e0824834877990a6206c3bbc3e70be51afe19586be8e8f000c0128a4f0e8e000c69a474780061d1c2a295a08eeb16249e547479352430c856874701ce1dd43aa912722661be46e683e107d60d4485e450f87d6143a3bac32528224e943e1858718fe031c00681b902fe34e42c984672aa11d862ee92688e8f000c29b90ad0b3a430a3a1c5cf15151cee06784ea8e674df4a2885128d7f1794a1c45e187e629ea1b0c5e106c11abe00d958a8bff003c2ff42b58bc20ad2352c22f25c91a8e28a94708d3b178c5fc469b89fe222a344c00314a90bae175950c8cfb000c81e4631834e1f4a1b0c32b221101d603a8361263d18ae05494aa8c5353cca0340c7818e4eb21ddc3bb073620821ddc3bb1319186e79090371849158e2e885628c0f4fe469c846a86e3206c1b845a38536188c9e195172121149e9769045074219fc97d437187d63f7a1b7c72314e60e6c50443378aa22bda12cc4fd18b628a45cd4025a1ea00920a1d2851249010e2d4950e804b010c012814304b2244c1fc83f124921c6495985db2a490966391825924750c8e00189ce828709640a1802484b31d54021802506e2096448984cb064638f439288590ee60cda12cd21704b2010c1b780250006271429386010de2176c2ec954b00fa55c2293d2051f8e2f3c0ec812f24ee16c4aa5807d110909660128043064a1c7cacb82590dee322412180fb20390dc6576802486df1d549f285d7004a0dc4293836f0235149e021802506e2028c9f283f107f249242eb86072b610dc600193e506e23f1c5e743718eaa1c8c01285d70126010c9f281d906e227c21d7ce97151219fc98343718e3e04bca8e8370866f186c7e7402580060cdc31483af234a0e7401243af8006430c02183af0e32168ca73832501e6553c293874a8c531d541d7452787f2316a19bc5a30086000c19b82a8875f18740018043075e0c8c293462790e20aa230dc5450c35187600191328c372cf459c93231621181e12194388bd715142ae895e8bbf000c85e45a3800654fa293c52720d116160ef85970b9612d4a44452790a621444168f61224e44cc86189e3218d134e2a889e689a302a43f144658aae1192265c4fb07e24b7c1a444658aba25c21a4c3f907e2352219bc4fb0f264b4493a83f10a250ad6193945685533fe427d8d0b25be043a12cc12f0f9106fe0df8d96837b157449d408981fe4e72021c5370012010c04480030e464f942eb83f107f206f49b282a9139a096415a92b285534f941fc83f10bae479cad882a109a20aa49e841bd8eaa002402193e507f20fc40de836f256506f626580030012149c021c0430a6d043614284a8808702243918043158d028e00189c48087175c9f2808900060c8c2658043021a54e40de8755056a4c5c7e380a30e4a216401f8773250a1f0433f8e97156906f6265810d00864f942eb90f5037a4814232410d81120024001891513b5010e00485d727ca000c3918043021a1d541b793171f8e0cdc5e7410d8012132c3aa93e5240a3f1c87a80430bae36b401f80a9250a52aa044c537021a00249f285d70692022415a811a8113043400483490e46022412cc4fd27ca50343ae862709a6096498744d38bae0a6408d43498012043448a80890006084e3918a73072a2be2086c5370012000c9f28213021a0d1c1a483f907e22714213c2a125650d2639180892475043610993e50bae0024001810d02120fc44e282a9a3ce0aa2086c21327ca48147e3803f0219084e044800902871c8c48b40898a6e084c00487550996) (q (ReplayFast.packedGroup 6 0x1584629497d828a051c637486f8eae5032180c9bb060221ba216c03d0469096e12d842d088e319a11ac1f7000608d24bcc7c30de64fe235cc5d11ece19a4405880d103a1fdc2f686b9231918ae039862b1bd125de27d83f107f2340a4a9c083288a4e7ca9748f380ea175ca50829b21c21a7455391e705ee1f0c9e187a71ebe27723d2d4bb083d18a6388872c8c3312f493a8faf23c10f5e1c28c4e878735bc6b9435d852a0b3a1aacc9d0862328212dcdf108763192123cfb3233106fe954838c83773ecc23541a7a26e43e205cc09b19dd007e4a9801f21d2577a00fd5df003e1e9405c4143868a4d0c7d68a9e81731d5c38980a1128e1c4c4798513017223d407b927b064a050c0d383451f5a3d440cb8099189d050e0df81431fc60d620d3c4e712f102e6685810f249254b200fc01f0eae577a00fd5df034e1d44aef8c35128e092c05c826304ba095c0dd84e70486042407b8f5925c6091c1eb86290c320b4400f819316be2f52123c2432bbe02e4131825d04ae06ec07b810925c6096c1238a7b0e261f341aa8d3c848f506416841bb84c6139c1258d0b08463e645ea40b9abbe30d412595df0e26091c121825d04ae530c0898d0b01724594a6582d1006e3d64087924912ee0f0c1ae40b98486092c131825d04ae530c05c8d0b08462f5205cc11303c2577c38983f528b6043c4bb81bb0171254e3a895de834f577c61a89470486069c7ac81092159069e1258663048627140d391b88633178ca97425b8b5a139c49e89531de1069e856825b2a5d02e62d6833f07ea0c6406c80dd01be34f40d38953192a3a9c71680b91ad125ee25a86b292f3476c43c497786523f4a4bad28b25251e46376879092df130486d496d81ce0f024b5c65f186925a612882cc8d771aec7058e110d7a375a4b2d3ef09cd0ad614b82b492c712e42d943c987920b424aed3e52a95252e8a892e304621df22edc5db043a18024a4c6f1214e3d6247cc71f11f1241e483916714812516137860087af35c499f842307ae15ca184c65d10fa0c24ab149418c5a124a265c65725a9096662d82590995243e48788708c1f191c307424d8d3652541268eb6856f0adc73d493fa8c6476c2fd493b8d0a4332492c7130caa1dbc44a85d50496408c9328921879a561a48fc5fb0bfa010402846198de206fc963861926010fde1f783f7249124763428c1a92374a447c3462583260b3200fc4690c4a007a48ccf6b1315244e82893ff2255243e27d8a29291d0a7e14f84e6921b10144b5490b864a0c34a5485870f860a6c03b83b312021a7a2d1c3250b0e21ec3e183b11202168c18594d0920f0e5452b49018bc605c411f82fd00fa504247fc4d5289d23e619492da91ef4994971461b92ea186a0c8c1910599216e193885a8f4b1c4c3c8c6f10dea54aa0dfc0e5037e20120ddc4fd03761e9499b86f315b203947c7835d0f223f8a22fc45f25f1163e27c858e91eb1a6ca9747ed865203743f648f3801a4df437a927a872f23cc4ea8397148123ce1cd89e491e30c942c3460f8c1e56ca467c1cd28da125245dc5e31c19183e411860e91732e4c1f58bc68b5f1dec2d748b597062fb4604487b864a0ed42c34177aa8e05da43bd0d325c5216e10a92c483771e9482193f3266e2b640dd906e90974a8c615480589fa2c2a3f6c24b23951f8e01e82348f270c9ca0f46e9864a29da320c6db09251666adc86cf1a4d153e26086dc8a5b0a5c00a44278e3e04bc7b4852f0b323faa1b7c27504de530a1abc6830a9d0c667ac92e329ba0fb4693845f1c0a21ea173c6f500a1028600c8327048649ea044c30d295101b624e80a101060ab404486b70a6e061c3918003061a33e4a6194a904121d4c1df82e709c21394327864110a61b5418c837721a2325c7548d171d9e0b64036431981fe1b9c539406d804601b2173c0a10112127429b830d29863acc91f845b08be19cc36e908904da09bc43c40a18006022405084e10a6e127439185e906de1b5407f83771386121c1fa8f7526e20b9a050c0890eb6127429b83190a5a3f040018089084e1d4c0508357138914b61f6845f091d109e29b8089093a0c647e080a30d921f8a1abd1e7084e418a19bc03508010c66001836e85cf000c0c6827f05ce02542f2867a811314dc24e835710b60224acb426781064b5c0cb4089811214dc24e83570106000c23a85e90282076407d819701de193c13383370fda3dfc0db81bb11fa14cc7df92f908be248c17e831925c50cdea198395066d0d5e001887710ca0d5c04485450aba12742e485c310960d4442390072c010d5e432800310ee15742a2864f0d36022429b849d0eaa1e4c39288531036212c27d835721ee06542e3852d09250d5e1a887551f821a6c2e592b3100a00642cb859b06ae122c0cb81850dd2479c663484b921a48921abc48f06ae212a43bc49d01fe2196001885d8aa2443a42dc69b021203dc95982fd109f0a64a71418d846a07dc0c646e9a3ce1ba40b88c7c9097124c33a867b00f241ba41ec1710721201623085930b2a124c03c80ab1bb21bc411f8173266d1ba611f88110dd21f7a312c6250ce90226001864f011109a622f92e2811309a424e8089010611d429b855d04ce304a401cae914a102264018269093a15742ab938301111f8e693842725660064abf405780ae1f8a401c80304d3) (ReplayFast.packedGroup 6 0x1a4728453d85be394c010844b18f205347a844e985be0ef62188e5285bf00841de82df1c9a104c23c42df877a0084209803f23fa02e427384e9204a12d49a986d51cae1d5c31a8ee702622daa16ac14d1ee901c66e58d4f033a02c40d880f301fe057c13782751c26391c0148071057a1e143c08f6520420b7c16a935d1c9614f472144ada6ba36621dec69b077a39341a887a908f310ac72743bd8d360ef40798103091a144423c8157029a372c25684b10f2a3dec7d786d50d9e049a256cd4f19e60084727851f086e395c13782750daa384c1688e471f1e0af472a8f7d0b7a283a23cc02108f10ef601083bd1eea11e663c84391c9e12c446543bd8a261bb437a84fb212e4f6c31c41b18042050423c8dcb077a31e4ae981b103ca11e46e584ad0b92394a292c755041d12b62568e4d02820084473850b889631e2256c3bd088231e223cc14918f20ef60a080211ea1099e00181148343157c7f740ad839a3942010c2671ca60274225843d0862112463c8e4d1c9e395c06680c301960f349f18e4719e6372c20f8e590d7a170428a82db004239541de81a11eae142c29280471a9d00861338e53089631e40668e470862393c2248e57087a39349f18e5905b612840658dcb0b82030c67980630d7a02b404c80211a9e011c0a2819d09b61da423c84ad1ca10ef61338e53087a39342258c79006a10c472783cd2492479c0658dcb0b82027420f84491cae4f8c2e583bd1c960f8c074450b84ce394c24f8063015a136c409847508f2157c7c28e50877b026404d91e724920ef2133c2671cb2033c2858c788a7b38c46cc450b888a113c21c8e4d1cae4f8c72744ad830e06246cc80df11a5099e1338e4d019e117e2228c7884cf033c63c826707df10e472742679aea02741e68faf1ef6035472382db0cfe033c63c80c919e6008c03180d31b96052413380211a9e0fbc2538e51090e3dcc55685910bba139c31986531f310fbe0ce80ad1fe5099e0678c7901a6372c0a4851501aa391c16d8045019233cc03180ad013239542de84ad03421da440981870312157c1028d98834b17440418ebb098a244a0b9c0831dde05cc2309043034a19e437886f30dd60a5499b82671b120b421bfcd01068648fa172c175053626da148c225004905ce0b9850b266d015e02b800a849300fc30041d7823e410491f83cf276907463198637097e42720e3d3dd2b0e1df20dbc1c7126905be001914e823f29f40e8811f080e037c0eb808302de264c1f7944525f23ecc1c48aab189d05be08f840701be075ca6195bb0efa05bc85d874b0c020fbc13a92e3052e06da0b7d4c305ca047c20380df0efa56ec0e881d7010605d40b793df0a0615c4124865f1379074608f84070dda29f411294c305ca07440b7826708b2543a133d23f21ca15ca0e8ca7d023e101c06f86eb21c2089430083ef25c60a5ca61877d04ea56ec0eb81b7836e000c139815f04cd047e08f81d103ae03bc07b948327ad075e0eb85d721c2264c42792e283af0fbc22f41d1823e020c3aa85c90d9a3af414a868c823f047c0a581d701060dfc249904107de03bc4c994e3213656e41488d0103a2530c85784b707e607644df927286ff047c29e837f0cbe215a1bfc11f0ebe055c1bf475f82b2047a1bfc11f03b2503429e81d70106228c3af837f298656ec12e829f07ee49044de48a3823e215e077894a86ff14dc08f853d03a205040418475055a1d7ca7194c305ca215c12e931716d64dbc1bf8c99083234621bfd2ff08320dfa3afc0ef132514f61f785d9219d0dfe688860d19e5047e3af811f003a006c00885c92b71047e001875f0b92089408f801901061d7c84d904107e61d54aa593170eb2479c0b881bf0d5e14f208fc08309261d7c84d811f08b241041f98820823f076c0e9837f0b8e3f6c08f899311451d7e437913713721d7c3a889c108e6254c9eb49c18106007400d801107de56e4541829e8ebf21bc3ae886f226e26e432f93dd0ebd26e691f80d313711d7e4df91370ebe11ca4dfc65f12951d7e89b850b1fb644643af81b501c21c44820943f0dee17dca61495d8b7a1012133c40701be020c13388210bb605d44ae49b989de48fa248c915092126de9de907c936b0a4c16649038e0a160448149b38e061a0c88349b1890e37d484793471f510bd635582f5012a42424d4c7090e022b6a1aac9a906a926b618f9062848300ec7ba848d12ce401c07780ff07f61d2c86241ff848207fc83149ab801e4d7a4d4c44b08723c224d3c55f0b59265e0848f58878304c41e049199232265a350c1c11b25188e38791ea8923175c87080750536188c9fc960d154e479c83d87c327861a847af8760874b175c48a829b27ca12449f983a4933f13ec388835107e257dca1d499b8baa195438790d4895314dc7c484a88ffb21ec47946a9864a42d4354413b8bba04ec3fe434b86960dda4cac29b0f9d264e118821d25c512ae30684ab1eb5222e025806909461e3a368c2d71101071e4d881c716ad1a4e34985370e3a1b42029c04100a51b4636885130cb21a4c8928536854f002c15346d18d2614dc12586591116518431986590d2614dc1259461256a17a414686d12405222e349853728c2222a4c6d12524d1222e32c91250212222c93446938cb217743499371254204248ae81fd2529262e6488989992a))) (q (ReplayFast.packedGroup 6 0xa5c97141c383ae11840e7856b08ba11642b78019001a0cb49d4929d0722364c347829300f6139416890a30ea61d6c0be821127f64a6c38f813301ae17dc0e1826b04aa4732108c75b065a4a74006801927521d4c0be81e1223203cc94d871f0bee509a0ebc1cf08ba11642b78407036a1a3ca618eb303f200f414992e30c5a03dc0eb41cf839e466c2b985090406020443b420382f2124c32089b50c59073e03a80030415072ea708390834b1a0c0d241c5aa2e4c320d8c11f0521068e11283a482d3175c9fc821d04624e9c23492e282cb037c75c4163a17e02148bb93f082a700dc06f8193021d048637d8a5b0c21036e03e82cc816b4e2470740ad96d6335405640af8df626a2056d36d1d9d01c666a8dda80ab0e1c93f402ba88616b2014c55f08e5008e006832d0f860212010c55f1ee5000600080e301c2006c0148e4f0042393421e8443004500060148e4f00423934000843d088a394c63c80310006045c1a8851309fe1ea2014c02108563932010c02b1c9e008472884a300020154729896719e6018c025803f012616e40d88439086e31e472b82d51eea3eb413782751a9e000c6e58e131c8e147c0ce8029057a073c0a98e4b0312366485881b9283601c4369859308ea1b5439d402180aa394c0158e4f00420b1c1e78487155a3dcc7ba92f3131e37d4079958726c9015601580b4808f413c2e5402b807e0004010802b008e31e48688211029a353c02a83a31ca501560238c79079a00fc01090d1029a00ac000821101261ea42e18846808f011c679802b079a00fc00081b100aa112c7298d751ef61c6c1088511061211d475b8419055a19f413f94310c2a080c97140478002259c729850b0002259c729803f005600848688211029a1282015c3cd007e00040498021003200ac6798ff1211a259c0238c7921a23eb4aa285cb080201be98b9274808f00044b3853c80570f3406e8d4f01be36640d180e301c2036404985b90362122c09090210f5e31c46e58fad18f2112c22780239ca6395c2588f568003008c72681690046393422f800119e6064c6cc8037030e024c010802b096243440a68d4f117e036c2dc84891ca2170c72a85610a3a12942c6402b804611e47264023800233cc0ca8dcb0326366401b818701260084011848d00de1d6c1f78c79048209d416a8e4709d6353c05e84b301b60bfc72a40239ca602d40008cf3032a00dc0498021079a14f463c85cb21a249d407f80ef2b863efa000c00118f214f40238dcb000231e40158e4d007e024c0c3802100460fbc037c4b10eb20a34a0684ea8047008c057847500de170c3c38e550f621e8a023c00118f200ac72681870126063c6cc80ad1a9e3e8428a92a7008e02bc02285b90b8a3dcc72a8e51087218c472782d309621a32056c1b10346011c2e28e55294a1e6480981650abe15847b98e50808f142c7294001815a0004729802b1c9a008403581c5032e011c05ac4311c9d011e01f84db01fe4342000c0930056393405a81870b7206c416a8f751f5a353c07f8dcb03961ebc81080011c9e0f3426d848b095900060158e4d05aa353c0c381b1012616e405a8fad1b96072c3d687830f5e40843d5819d008e3dd407f802100c6147c090800102a601bc156847525e60f3c3ad8e5109d6128c05484b5102e0c4c72c82db1c8d02d605a80b11ca6372c0ec8f74805700ac05780b118f202b67d68dca80570f840158d4f088a31e4119814d06a24ccc3c88512805700ac0c380930b7206c413385150a3e14747278e55015a063c6e581cb0f5a1e0c037847508f63e6c72840ad9b32024c01581870b7206c4056806f0f021e1c87587b102c6072c6e581d900064062056c47b0159099e015818704ce1e1c21587b900de393c7298475061312c40498021117d099e0c380930b7206c47d587b126ba072c6cc818f1b9508ce06e8031029a099a049c09305be48ea049c757012639342158e4f08be024c726879502d310f4729409385be0f840498e4f046626f43a881691caa146c21c8431086e31e472b8fad1b9643a432f87570b7a2f445d28bd3172a2f6a119c0931c9e08cc163c43918f108ce049803f004243440a6853302d3024c72783bd05be00847c787572475024e01f82df1f7e0f341fe847509d2366404982110032036407080dd1a9e05a42ea885f280245c20b4c1a3079a06c44918423084249d481d95fb1ca2145405484991caa4d742b0879920261fbc0b4845506f20aac751421180064f12049c2df007e3efc1e68021042203bc7a88c79012637542fb8e5722e23ebc258844d1ca5024e01080ef1ea20b7c01f8fbf012617d413f409381c6038401f8fbf079a45c42fe861f27c6108c1638e5922fe1c4404984d31845084616f803f1f7e0f3411983fd09d2366403281b125c604544908fcd27c639641088fad029a09d46e583090c32353c72387951caa011c16d8fb11ca5084649081e90bd231e4108830922d614f2108cc791c2611d4723821119e6123429ec44b1ca513a616f84db807e3efc06f874b079a0ff426d81932b864ee226dc03f1f7e000c6df42df85be394c2748e4f0a7a12861d18d4e8917145428e841f097a39521d1c047004210f4224844b1c9a395c63c826f04ea4f8c7a88fad1c26391c72c80ff1b96030425082db0d7a17040ce8d0519e60e8c23a848b09b6) (q (ReplayFast.packedGroup 6 0x4b8c1f683cd25a20d141a4871f1a12130209ac053064e0ca405c92e3079a4b441a283ed06920c7438f84fb0a561ccc68485970eb601dc27588788173014c09a8329064a0c740e484fb01724f3c5b78f7f021e109c31340b98e3e13ec029832706524b8c1e68531069a02e40e4832505524b441fb84c108ca4342260c4e710f10fde38f84fb00a60c9c19492e3079a14c41a680b90552139c968830b21a221e205cc32703920c94955832905521c7c27d82fd061a0f3416685311be64f7c1a6826f017221e2154c4fb0385014e19383250392014a09acff909f604d41a885c71d7e0f349244135864e523c1548325039207841fb81950982029409a81b328ee25a41ac44c183ca50fc232c09b0d790fde193948f03c20c940e4871f09f60fda154c329064e0aa497143f7aa962864a0c42a986521c7c1a883ed069234220e4cff903920ca419382a9250a0d42162ce15032d0aa600181c90de60c9c1948ff904da0c9438f84fb0cea19ec14a92e3058a0d241e692bf1a123afc298810f098204d4837807706fa387c37986750cf641bc16082a886fb164481642a989821d042bd867f064a0aa487e802701ae09bc3968325120e039c5098464858b0724193948f1ff20724194800309f6405a154c6cf09cd09b613492e32342342c1f692f884b319dca43867a84a70d1493c90d0839f3a44145875c83931c7c0018f630bca178c0e781c925c6042486141cf9ec604cc27241c989f61f0c14d946f01be054c7f082ce80a30aa4099871f06fa1abc028826507ed014638f801b001a00643a482a9039e01440e485c703c1073e09983290e3e4b620e4c051055204cc38f837d0d5e0034001801b0a0e1d8400c8749097a037c194825312ce0d141fb826d186a510433e81c9268e4fa403d82c50dba073c6098549146e54e435d844f028a30fa129c71f0036003400c8749038204cc1be84bd0d5e0aa40288329022617dc12982590eb61d4cab942538cb2141c00c932d268e0b340e482ef04a517de006801b0a0e04cc38f837d0d5e1d8400c874906521d3436686150bed1b36006801b0d5e478c1ff45f78e3e006c00680190e920704099837d097a0fcc99687ed186a0b3413587451b26035c2e1875c85530144001811305521fb42fb8271068a55ba2fbc3290006044c15481330e3e0df4283801b001a00643a484bd04960d8c0e0861504fa543c856454992fa15221fbc50706524b0c47c40518032006ca378fc721c6014487a86ae80a3003400c83f70bee014235ed47705991a8e8be8a4c8ca714b400546318e362a022fac39b1499178656886a317d1059e0b3937d15f9152662681491a890f06a0786e50a1d0cf6200803b05a10ce62818f5e810b0b2c04241f1908a476c4dd41bd8bea4d1a0d4c423084a007419c416384da099436e40139ea61d542a28012820b03fc89940138026485c29b810502622d0437c848b10a6214440d8b3b02c62cdc4c38e8b066629220b1c013242e14dc0828b3b091621643b98f5302621d6c0b18b3d0c621a0c74b8d3482c7212407f869b07e6040c62d8162802724440f880130782256448881310a920cf4001803d245208742f085eb035206f48348daf2b8915260f88956878307c448887550027000c3918aaf234a0cf41cd8225002507c64ac81f10eaa37b20f8c549055a244432985d10a6e0cfc09885eb0df241a43418e9510a621441e0881b105a261c0d681f126f115262a480030aba2422329cded0ba22444098875b24161c947b6885310a2206c4c383330d1118c6834885910a21dcc7b0882883531d6c0d4462ba7ca09b42df461f89f650ea30cc8fb2b7e2612308c0410cf9072e0ba81ca8bff294c0988e8a8beb0064aa290e28b1b05c434e823f154e39f433b456f986a0dac32f801e86ef000c1bb456b8006304a29ec0e70e49142e32684292191117e22f849086cf08bc1b3433da92a009212dc25b067913a6260802a87471d641d14309861255aa272c5dd1175136e32395b282f31bec0bc44d386d21e4a1b0c21506c112b600c85fe87af06e41eb44a58a0a56f21d3c65f10fa0dac38985d72906162c2df8241124a0e9c31583cf11ed128632e887d044a42e48d6830d2a964da4ab4448b81ce41a2244c5d727f2245498e88f3274d11ee2e98e8088f31dcc3fb881f26c60f9c2e683ae88eb551c47844298b9e1a14433886910d6206c4138773297a21d421486c088bf047c3fe445586d62492183c3071369106601f80370dae0b421fed3b729e105a60b483a487df52f440d883f10323d8434290c9172a2ef47ca86c2877b38fc16743a38ea203a21c9c6850c8a456219ecdff1bee10bc637412b825653b219dc7c700490c2602b8f9e85ab4d147cc42d38cbe30d44cf42c78c9a1a143a188230d810a46aa3853684ff0cec8074227844e25fa133c0032af1090694685fc846733541014231864a0cf2108ca530d162ac2101cec70872322a0bcc7010e0e2fa202bc00302f21d6c02b90ac839f551c1c941c38d3655320bcc0030422070c1018179039e01d43ab808300f602ac8df8537229d075e8d08d0a839f0c340e182030102075c04181cf04220b2c622800302f60bf41f690a88423070c101808103ae05ec0418179052e0a4c971862d248e0fb400190b083af15e437a93872959070e18681c308ba0bf416882cb0102) (ReplayFast.packedGroup 6 0x423c9a382a90c9e3f2c392885310361f742e6940301221bda108c55704210a3e09a806d051e155c50142a985324fa498e941085330a6c88d89791cfa19e2147c723152601b42f480710a8a2c42136c50109fa13fc18e810925c509665708239872a08ce0018a488423000c2cf41df8006460a0e7c003148904d62ab80030be901be6ac8974808f04d401983511ff201c4a0583f10eb6011c2eb806f274e0384079885f1d1a1614afc406f93261a54971404780e21d6c1a883f1006604d401b84fb0a6e2dbc03782110b96011c7d690f70a5e073c38d81df041e12fc4938c2319aa329c2258f1c842301bc01b813500e2502c1a88b6f0a6e1d6c1f88ff90066463c2e4934f108e0844a0d9011029e08e412c91f9046508e698b8f7a80df01c401b813528160d445b783f11ff200cc2cd85c3283601bc29b826d04b247e411c426d8a6e0a3c0be91f919aa0d5212cc20f23ba27f46c991c10599094e1e68f988423425c0a680cf24ee13aa0e7c533196214ba038c0370066000c1944033815a00cc08480ff026a00dc085811b039e01c44fb83bf06ee322c6098f79029243dc6ed407186ee24dc1df8cd519163de40a490f700e1073e27d851301ee00cc08480ff026a00dc02983cd241a1bbc1d4416f847e05bc029413781060a7c820411b9f5a43440618196815b0d4407f803709f61c44a1d83cd01ee042c019810925c6014c7f08e3f29c60b5494782d2806703fc01b84fb2512042407b819300661c441a88531079a4b8c7f083bc8067042c07b8109006e02b40198d7b23de046c29b89068237042438d80ff1502479a019c03306a102c606a829e806700cc08480ff006e4a2409b80b10cc61e7408d8923079a3dec91f83fe823714cc42285c31ce902c60588033031e064c07b810901fe00dc944813528161f241f8811b1326094c1679567004a34f414b8b6b1302260c4a18e2511fd04de05880ad0066064c07f8037251204d409b87c905a2087408d41378d56198c73585372c0d02c607f803706ed02b601981350eba03dc084823f0066042c0c780ff006e4a2409a835124ee02b414d8299065e4b8c13686b5180257e2056c0ff006e4a240c7927701ee042411f819309f60b3433d957f25224574a8d8e7d002a166c1be4033861a03dc0858193021203fc09a803706920b3416892e31aa61d6c3ab837700664c746a580ad041604da056d2e307aa0a6c1348469030a02648fe8f5117a900ce085819305a2042407b834925c60b3401b8d530eae03fc1548377031e4a2409a82ad01620a6c11f829526e219d49db824f0d9e1b240198099030a0e7c056926f1c4a2afc327809e816303fc3ab83770eb6354c08480f725c6042c0c78193251204dc1c48c01184e0b7c058924b0d9200ca058c53706ee1adc05881cf1ada0d0456141cf8a6e2dac1bb86090c1a073c6f38ddf04de1b541e68b08839f01241bb86b7033e2b0c6ad938d0f7a0d0413786d500d2129c16d40b1809235846868ec91d3e376c768819d00c602c416b84a71fe904de29b93b726d2335460082111da104d612c82bb01fe04d401b8137039e1c5c00184fb021203dc0a992e31fc238da12cc2bb026a00dc09b81cf0e2e13ec084902f01ee4b8c7f0884f04b10aee09b831a839f000c1fe4137826a0a6ca6b87510eaa1c5c01b84fb0576073c3e9869d1f4600f4553821723424acc3a2813718050aee09a829b05761f0c1c786f329d10aee09a82bb23f61d543a984e70ea2535c48a8e6b0cc600dc07f8377068e1bcc30393f9079e3e14a844347857604d427d890122fd04de14d91470f860e3c19683b9026d0aee38b84fb026a16747d182bb205e2f2498d42bb826a0a6c27d851329d60d1c7cc86f302df0f3c9fc41358ea2040601b85370e2e00dc27d816f01fe04d408091fb021228647d189ae826b05bc3a980ff0eaa1c5c01b84fb06ee0aec89b81a707ee22d43e5813521ee3eb46b3814719250fde041849320820fb423942bb82de0fdc20c87530eaa1c5c27d916509ce101c75994c301ee3f840c283ed07120aea20cc7530eaa1c5c27d83f71cea45ac29543f782de1d4c07f87550e2e00dc27d83f7116a1c5c3e5837703ce3ba21fbc0ff006e13ec0418cc10925010e2d58042869b3d844158735142230ba1a4d08705a101c61df80708653453c24e8a4e863b007412cc5e505320962048c003065d014e97191e7270d01463318090806f00dc11384fb007a1c7c0298fa3039201441448a7a80a300dc111805300a20d42099c265059900de1a88133006e089c847948e826700dc097835107ea0c7201bc22700a6072438f84fb02660ca40078011006e0b44aa591df0bce0d24961841d06c60c2caa343498652003c00881c9044e00dcaa591df0bce0b441678293006200fc099871f1806545486088910c2e09cc98042dba6fe3fd416b82db1aa90ca60998351063b014c38f84fb0a624f341e6927500a313ec7b18a7728c20142099c22700a61c7c27d813306a200fc3e683ff25c638fca71800301710aa6a06810f007a1062113cff900a613eca208f630bb21abc6a44135a636089c77440b980a2043a048ce6b0121014e1a8813500a60c9c19480b925c60f34968834507da0d2418e81c90e3e13ec154815316be14ac2988d090ea61882108cb6b0e720e5410842a9826a014c19383290172))))) (q (q (q (ReplayFast.packedGroup 6 0x51643888cb3164511ce20e8b2d03de2ca4598868508322cbc3239231077e197ca4186ab1e3d11968b984198a6e0a3c001846508322c9a232c41d08e62cb20f7c41d165a119459381ef165e11ce3288ab70dfe01b4587872510b211e429b41ef8ea2000c20e8b2d0eb22c9426c8465164e193455b8b310e0a07bc595841d165a291c1cd89eb072a2b7c85e930d05ca19fc7a78b2283df2adc382841d165a136432685d1204e1a0c481912b0af6160c591845103de2c82232c0032b81117e33f845da61a2caa20ec757256110668c1891521790ef6ad78b2a81cb092c85a80e527210ad61de83250e3a195c12584cb0afe408a10ec949043a0ad20ddc29b1a724fe422f91c903750ef698b93c907790ff618a833487ef481c52c43bd80060ef42ea93170cae4494969919313890ef60019432877704141dd80130a7a1bf41de839b072a27b443d8ae0877b14f41dd86fd04650416073906907764b2c00183bb01ce41a408285ea8777039c29e86fb20d20fdc3aa8b6d077a0fdc3aa80e720d2000c01b89d912c20eea1fbd2a5121e0ef654987550a7a1bec073906916da039c83483bd084e25421f7c7eb05fd0ef6073906917510e7e7d187e286530ca43dd4005800a12aa1bec00528cd0d1e0028ff6865300143b1431d800a1e3a17fc0051f690b6e57a8ae485771dec355897b096a37d46ec42b989b22982154c7110a0a14c2151c20f27f50a3e001910e84231d645a1420d8ea22d3a0c3c653255d05a615982bd1c3105661ea8487155a056401f8253233a30b42c54159890e4bca076c0d1215d02c677b860b1dc50236389921e80d312cc1514067800a0fba032c45b035619d2031c169230900161949065016203b404688b7000a01a4033815910a621444168f6100ca230433688b3068e23c41d0896d2192018a032c15910a620b440480ed011a22dc002806500d2000c18e832510f63d54a7988b309520a5c45384c71162102445788a1129236120acc00501da039c245872511821bf44528755006e22b42a688a081db0ca48328331000a14dc07688af02b20e7443f4159922a41aa076c005112e1bfc29b808d116e0194034849d0c961c944298809063a0b9445384090ad2228427c8033114902363ad88ad011a21fc00280ed10e6153407f88a081db156c002c329073a001443f40b190fe02361ce832880c71e244584005917a1d640024055862e1dc2002c0051112000c1cd888e800b0d1c1cf8211041a1d443ab805500c6258c00240638ea21d5c02a806500c6019c04c80a702da336414d8473079e04da002c211073e08343a8875700aa01940318067000a3364671840705360a4c9898fbd2aee339466f94cf011a0f1463e90f719ba1b6466787310a42236a046c06500c646e466d916902b244da002c20d0ea208440c3808d000a018c03380b1070e3acc67f91c1077a33dca1f8d4119ce0bfc66940b18a5a05c4108839f041a1d443ab80550162026c98c94e3263a04da058c17104220e7c10680b1208200fcadc40b18ea21d5c02a8487095e409440a80b129863acca54803d071252748b480ed1f6646e438787270e521ab202ac11f00d2018c03392f9092633f467083e1299a0a5c14980551e5e34746978f831a561cc447788ed11d6131c2e8864d10c10836108806300d20a3c0338cfd053633840b6839f041a15ec3ab87510b660aec259889b1a52135c45b420d851e01a403182111a56019c67e82970536338402a87511a3a0e240b682a9073e1d5c15c82db1086083420b914a85b70e7c2a1837d05b622b21dec06300ce0db467b42a9851e0aa215cc06300d2019c67e909d0b6634bc695873106fa23ba154c21119c21d5c0348063073e019c67e838702e205b414b829b07121d4415492af006200fc61d8d211a261cac2238d2c8553018c034806719fa00441548d7b07b222c435582b919ea02541b58d12855301a40318ce1133233a40c3808d000a083409c85ad19ae0bfc695428f873e08441de875109720fdc2388a2f073e1d5c456889b051e0aa21fbc29b1a7224049a443bd88de52a414d934902da543a1cfc21100ca018c033834702ea0b94670819719b20a5c14983f724da0ff489b83bd0ea20e7a1dec17519c20194033806319b20a5c14983f7000605d4670819700ca019c0318cd9052e0a4c93683fd154248541de43fda1b203ec2318fa487ef05d40cb8751023e116422e90d924a60e7c1de81b5068602ac9da8fe8877b05d40cb8fdb0aea367c37a82d11c460e321cfc0ad073d0ea616794551b3d0e7e0cb8d97036a201218ed06b111d08463a8821085bf1f0c14d832d071e0ee409542118eae020c10888b7115a01a403182df0fe20c721bec06500d223a447088c90552132405687f11106234216dc06905b6230c78888c6842322b445b808304220d1e44c83950653000c447421185ca226c459821111810c76240889a85bf229c403806500d21db446042db80ca01a4031848104221fc494388de8577019446288e311ca23a469d88dc85530194034806311de238446d84810ada41da147c8b700d2018c24082110fe2201c46a41c580ee01f404182e502da05c414d8c7f038a0c7411f891a842301a403180670f2e1202048c5570a6e0844549849d00da09b428983e111b22d4c14785e90e4614dc1088a93093a01b4038826d0a26) (q (ReplayFast.packedGroup 6 0x11545a24135818e08442dc85e90006031c9bd813489170fbca54418185360e2c831820f05ee0602244c68326510eae3ab80c6826b196c1b58629003d04c61f79410818f04c45a680c70eb604d44f742ff90b623d2098c131169a031c23c803316661d6c2a08b4282632d348c080c6821b245401d40c7969a11e417f81b107560bfc5a680c70a6e0eec429882d103604c423c800314a6043454282090ba23c848d783e10cde29721d5c2ff169a031c29b83bb10a620b440d813108f20eac1a38033168a2d2459991af0dfa569458943ab96962d345a786f9018e14dc1dd8855072a0eaa239c24b0e3a1aa21d5cb4516922b8c341832507550bfe8eb82fe821b17fc54240c7969612245a684790916124424f84a120d2214c17f839b13de129c0368b13018e0dc4a09847310c6043433f8b4700664c341ca9188818f2aec3978b4d0742031c84c44a788f20bfc1cd89ef0b4640ca250c003149611e45a7839b13de04ac819449f89122d12248cb4d0912192c5a2448b84122d3424482ff0dc62d12244c003169a11e40d8907088f3000ca9e42df8bca0064150832b05be4fcc8bd40c78a6e0a6c1c780c7282207143a344738c8a514a141c283177d117622e868b0d02307a22fcc0f17c2304222ec91d182d0a5614a92910599115e2ea870f07e225dc4cd8622885303c4a4e441d905e106627b8d4c87df01dc03e88f1064a551c3e18d3902e208fa15cc2b914990f7e34183aa877b073483685dd28c50eae41788691a850e9e1d284890b7d0e665af85128727000c89390c30952431a1bcc0791506065a16fc32b297104ae14d82df059e52a4185822302550b7e03b807d02570b7c0b8816d02550d9e001951086cb000c19e43478eaa2a4a19ecadd14890bfe0018a4a85f729241cd89ec85c31d5438b870d13790b664a285be851f445419e40f18f9a03c20ddc3c3167206eca59422d83664702027c03b281a128201dc65d009e19743a9803b253a4c5c85c91ad061a089414982d1045a153c1b2422d896641544b3404f8de6431201dc22d009e19748a88325123e17542ec90b9061a0894168803b10ee49c43f3404f845a1d4c32e9151262e42e41869139044a1bc437585d905960b449388293007614d4642804e845b1d5ca068013229d088602b830904163ecc22b929d1d264a7a10dc8511ec2214c41690c7226647b489341ef9f1a557c85981e3037e0ecc1c640738bae0a6c426807283bf2c1419d41bb87be149a0bfc36d24b504860378b29051e4c5c086c41d165a043458781ef020a2cbc1dd88590ee6214c41680e7051e01bc5948b2702fe06ec5928bf50cfe000c523839515be04849868b3116563d54a7982852b6a10520bfc10d03de041459783bb10a6206c073828f00de2ca438e89a30e8e08241cc8e8b0bde2b7c85e8b2b0b9a0c94116821b295e05fa0ddc0030183291c20e8b2d03de041459783bb10b21dcc073833f113a0e548c18755166204848ac86c112da284c16c80c1093e06b41704121851e01bc594841d165a19fc341845c821b000c147810d164e01bca8c410d948e07bc0828b2f0776214c40d80e7051e0e5456f90bd010604341f085f31e420824a088b2a821b107459681ef020a2cbc1dd88590ee6214c40d80e7051e01bc594904128ba131410486c11d16117a082c06f165207bc32d8c3480df0a3c20e8b2d00de1a145988003148e1a04595834703dd01be0868121164e07bc0828b2f00de0d9c8c1406f821a0414597841d04420484593860503de06ec35583bd0cbe0dac0378e86837704340f78105165e088420e8121074e2c9a086c28f03de0c940828b2f0e260884598841d02422c9c596810d1c52219c435882d0ee606ec59582fb03bd06ee2eb81ba85f70be40908b27083a2cb45008285231504360f783250742161c1c58b2b050a174c335882d107e0bec16c810c85f7107459681df8c8e1b0a086c1ef067e0de420e8b2d04422cc419283a10b0e2cac2e9838b050a19ac418886b177a06b41d587eb105a20fc44e94090182127c17f410584422cc40f7833f083a2cb444e810512da21641d0877303be0de419282fb13d6161c1c5810d16550bee8a681ad0726455c16c82fb093e0b861f783aa84431d4459781ef083a2cb41dd80e710b21dcc360841d165a1d5426c8b24824307bc19f841d165a173c31f8003148e0b8459783bb13220e6c42c87730442048489f86c101821b4416b8fb6844308845988003148e107459681ef073627ac3408b2b068f21ec8ba42e188e6088620e8b2d0d0a1cbc31f85cf03de227400184290a16291c5de83a1035a08843ac8b2f020a04841c9839b10b20b843b9834722ad08860f78003164a160485e918311262c8a0f7c419165e1d6420e8b2d08322cbc55b81ef16521c2459284d903be088459084790af624ec2394221883a2cb459284d904422c9c20c8b2f03de2ca4163847288f3177c20e8b2d164a13641108b2708322cbc0f78b291b862c8c23284738ea22cc2232c58126e5088620c8b2f156e07bc5948709083a2cb43238473161e13542328b31289e24ec918857b08f22c9429f858116422c8c3888dc30a06268c8d38559073a24a4523831f044111e620c8759165d11ce1478419165e2adc0f78b290e121074596864708ca2cc423984910eb22cac592860f09b224ec59089030af6) (ReplayFast.packedGroup 6 0xb441658081052e29ea03dc3250e46086c040807b0586081424780e529d5086e24a8a71092d085ea71829711e9084e1f68240840b0c947aa91bf27864184316875c82d7003403683bb10a620b440d80e7012205ac10285d11e423a2c1f082090cde2672102c07520e600320b5c39d001901d603a806d01ce0eec429800d02cb0824373407580da02440b2816b064a01d4242416b801a0cc48618165812205ac0068331010650440b2953882ef1a6414d8475004a1a7410b845b0d2e137c261417381f656e20b5c00d0662024418694c32aae430a080c17102ea2082072d24727561164148400d80da0eec429881b000600342ff8209105a294c04885d101ce3c841f0866f02d602b407290c3064a44cc10d95290e3a092c34482310eb60e8488b8a4c81cb0eec429881b000617fc104882d14a602442e880e71e420f8433790c301220d1c3918101064a1d4c84083b50d1203941c9416b80da0eec429881b0006003452980e71e420f840b58c5b068d05ae03683bb10a6000c0068a5301ce21643b9816b00ae1a241ab8a5882d7000c03683bb10a6206c00685ff041220b452980910ba2039c79083e10cde430a006c003012200340b5875b051629e20b5c06d001a0244186816b0ea605cc14d91bf230e52a43e7807b02ee1a1c3e84173800605ac861400d800605ac03690c30d120eec42c877310a6206c073809105360c948df9187072201d443d869d132a3d7c0068761212217342f7820905960be489f87b3226505ae036809102d625cc2d1416b812201b442d800302ca1a243ad82ff02d603bc3fd416b861a530c67c859905f90596048806d10b60eec42c877310a6206c073816511ea0d1a0b2c6b70122020c391875d02d60824a61945d06ba0be489f86c70cfe13140b98d271d7a1a340cb803f02c905ae04185ef0be617341f082952082517424a80650d1a4184111826902d6065a0eec573015907566cb80ac8123000c42e8003215a27142f480c70122273c0ea91df0bca0c62048c0030122151417d4091800642b44e2875522be024405641d580060bec00185410b3d02468ea809103ba41a4856809103ba27142f48853103607541f090371f22144407b81090dd2031a0eec64b0eb621b2048d0ad138a02442cf800b01ce0eec19291170b0236a41d0856505f60e34279871f02e20424a6e41d5938a17a41a882fb1b520c94063415f8e4604bc0ee800309ce057c1b481d50cc609bc13191cd04261d1a0eac36901ce3bcc1b480e7152610f496882531db5057e0ea812f06d2057a0eec0e703aa1c8c0ee954325a10776097927706d2109c0ee866309d60fecaff41d58922031c6c381d509120eec4288f610e3e11e40018369084e0c6c19287c50742127c7f3857b040a42b43e1821a893f11e4244861c879306cc71183c889232a4c48780c68913031c1a38aa510e111e60ec94de85072efc5be82830ac5115e27c8fdd0e0e3f5a214c90127f10e9631e81d084b30c94041833b01e209061fa92b2843b0c9410e8d84847314449da42339db23b542b08da4845f056c9a141a598ae158465541818f9a3e6207cc4910eae10a40c08b3b092208bc07c8b370ba22cf40d28489162108be3a88b40830303e459b8b3d0466069458884910eb22cd426b823915c20a6c172812b0b462d0455c818114ea1c1437986770cfe11e427840f9846603e4117891504b108be11989a51dda0e741d2822f149103e62148259034a2c4459e849f166a135c59d8491094e090459c85d30c8e136c34080f9107e44ac056882d08a219ac14281ca8483175432a928f0ede090422b9093249d129e0d2849f09ce2c4459e8b3509ae2cec1198491262e2ce43408ef50ea21aaa24fc759092106960d2823393da0e6c11941a5834a2cdc08f8428834b127c5a08491000629241ca839b073a2b844f689a50eae2cf425081a516751286041829b282252a42d1869d04460c148f387a6834b19340d2449f8ea212460018a492b3e2cfc2ae892b01fe047459f44798c9e193459f8757167910a64d28003073a29221d5c3bf0376016c0748ac10afa39ca19dc3250016020c3ae871929e610a2173c6f105cd0096478829b08ea1e845fb40098012000c0638025044a42b216dc22500110b1e46784b12379009607f802484cf0ae4108c39505b5083607b934a804b031c29b802507e20fe495980c7001217e49dd4025818e0d4429b85bf004a1c8c1bb800904de18e2012d5992bc9002629b80c7004a175c19d8009023e2192004c009018d04d63a98266818f031c08ec5510241031e063849d021603fc08e855d2b450476063849d01fe00cca814105807a19f2063c0032116000c52789f3006603fc4ab40ad815a24b406385591685031e3ac80c6815b031c10880c7015a516429f8b32815b02b406383ab1696136410840ad815a0eac5a540ad968a02b40638479023a03fc082854b042104761068b470c9a031c3a8813515762ccc496811d169e031c999865b0eb22d0c2d68a751b1502b606380ad020a0b1c2a9892c858f2d141068b4726f6031a056c0c708f2042c0569070841b031c3a88b4f058e08345ca8491166504d609a8b33018e1d6429f8b42826b031c3ab8b4b026a2d1c3ac8b4309b230d43a8865f169e2d145ca820d09230f841a88104841b031c106845587d22e5209ac0c7026a))) (q (ReplayFast.packedGroup 6 0x15c001820902d600ec1a680ad011605840c1c2db039e13dc0c1408b82c60e4401e808a84d30cb441e408b815a05ac001803b069a17443ad820900ae058c1d08315064a479c1868659059a01ac045826908362ff46be4269815a0a44134833d1439022e2e8811d05fe022a02bc00300ae058c3ad80fd0462101c75983d70db60e4a0b1c75b0536058c00182310e5e0dc20b1c00304620a6c001875b0ea60d7491c40fd861a03f40b181b30eb61d4c73c41638eb6078c0018163076a0e5ca54835d27ae03f607e836902c50e5e0b1875b076a078c00183ef06e30d7491d416381fa078c3ad81b30ea60f1410782f705de3acc16586cb02c5043632e86a5021903f607e831980060c6207ec0fd03c7000c11840fd81fa0bbc1838eb3283103f60f1875b03660dc407e81e5018a1d4ca5482cd0706000c086835d07260e5a07ed0d90ea6083c245875b03c603f43a9810d21b2083c192839306e20d741cbc29507f63b5c1cac44b19190e4e4b98221247d0dc60d9875b06cf055c9a041e38eb606cc06981e502ae078c17986d50501078e0d9875b01a6078c1b3875303ca03f4086944b0c5a40941b8835d053619e21b8c0d308260fec31c436783661d6c06981e30ea61d942688eb30d950d961ae823083af00740eb435d80660d74041831900ae16b410592f90c820d24109435d863200cc027834d039e08a407c835782d60f9c23f80ad09fa05d41cc4353a0b202b2141d317066100260048282869b00245b14347801224da19ec0090bc10cce004834c866300245b5431b8012212a18cc009120d0bfe00488b885f700241cb42db80122cba16cc0091231079e00481e6856b002445a429580122e22148c009113d0a2e0048c2284db002466a42698012419a126c00923d1090600491c4846300248a7422b80122f62114c00916b1089e0048b74843700245be420d80122b12102c00914c5077e0048b80839f002458e41b180122e420d1c00914ad05ae0048b7082cb0024561415f80122de2098c009186104760048b9281cf00245f440e580122f1a036c0091785004e97780aa801b0e1c554400980120474001800d149e42b486182db044e068c0094009823a000c006800900da422ca888217042a088c7ac80c78426144a060cfdb015901ee22e845e80eb13f4056406d823a0934004c11d000601b4004805180662712004c051023a002400180750362077c2eb82b504320834af2862b05b218e203ac07500db014408e8009012201ec28084ff00da561c0ef407b80a20474004809100060034289908b023a002402880910006077c03d820c80a3047400480c109fa014407280c7064a14ec8ef875b14fd031e001800d018e5442072c0c1018e04740048003001a53cca884051818e04740608009000600343919511064a224c737816501fe0d4c8c8888d0e3a0142063c0c1023a00241dd88530fb2000c39181b103be503410480c701ca0ff463b89c481cb047400483bb10b21dcc07380030d12294c0e784d507ed031e060811d0362000c00494f31389030608e8009000603040d881df043208ac7ac80c701ca271419286f681cb03040d8811d00120eec4288f6110a620b400186ef0e321c747c889c523aa47b484240c7960a0472060c0ad001a047400483bb0006422ca888033064a2cdc6d480c102c242045b240c1823a00241dd8853001a000ca888325211600cc59b8da909f220242a0856916a21d545c584531835024648585a280f70a849644075801a0d9a036c00321160036006807b00ea039c1dd8853103601b43a382090eed01b606382090182024403680e50dda1bd403a86f1059e01f47ac82430451039603682850216031c03d8075077601b406084fd015a0244006826d10a620b442884fb0dea13cc09885d10b9e294c1ca907301f203946d483b516e504c67388a53066603e437e876a818f01d41dd88531036039c3bb807a818301d404880c1001a1d1c0638131077621643b988530fe6206c073800300f601b41f387dd2936173440183af0d2654e2063c06d001a03043a38109018d03965b3847315d5031e036800d01821d1c07b83bb10a6206c001807b235e526c52990730dd22d9a060c07500f608240738779077501ee072800d00da17a4391809100e2030432580c70a6e0eec192885310b2215440d880902be3a2c03d82090e8e2c7c84094f302c202b497e867f21ae15ec7ee8b1082cb14ecaa7415f801a2c64063c00d00da17a4391809100e2030458885e90dfa031c35b809105360c948c387c30b4601b40068747260a08246e983e10a250306036800d0122057c24e803701822c6a0afc00d163601b40488033001a0306588875b0a822c52036c06d00eb17a4063406d81ce0eec429881b0ffe04841e0806d024201d406080e5801a0d92060c091077621447b088531012206c073800d064a23c414d87c3074205844b686df0cfe19e42288409015a0b9490c874680db00349c583bb024201b442a8003067a0c9458c8b1b00ea01ee37c83de80eb0d1c9c58121001a17a42aa92cb02be24e2036c3bb10a6039c1b8400d80da4e2c03683470e460034198875d0aa20302036c16b012201b407383bb10a6003403d83e1272e082410b881b1e4201d484f407b812205ac03a806d01ca086c041807a81cb01b400683bb10a6039c0b2809102d6) (q (ReplayFast.packedGroup 6 0x1fdc41d42bd821a15ec48a816b057a089ca2f82df89ee0b6a15ac755122a0fe41f887450ca64aca136c91502d6043415e826d0152027416f828284db24540b582bd08a6176c08f826d0eaa0434184807d00ee13b415a8f2707ca29ec16d4309857a245408f826d0eaa0434184822505a209cc301430989ce11da183c003034624540b5811f01fa09243a287410e7a0e3c1c682850dea0c5437981cb08a2464499d91430c020cc410483350ba61f5a124c0fd0442030405686f107b60922181c2e908f620b441f8227244608a216fc57b1a1e0b7c174c681044d0b7e2e993cb01f10af608f81ce8493014c4c98248844303f40f3420d82da4f0c78984068417020c3ab8023060e1ed4329820b01ea041c81a95b902da18b2105c75700461ed43298753041a020c18382bd0442082c184832d1a960044adc8343080d0af60418307023e250497c80a702da101c86c8d56841b1d5c01187b50ea6042c1b2420581fa101c0ec85c70b9202b4a2d904080ab0814106811d00aa077a15bcc410872358a146c0b103b909b625c81fe82c706c4341811c829f332c6568c5e827b04f46fd8e0b087631aa09ec13d086a10cc637413d98ce11346ff41359a2a3a9415e8e2a813f3bc42b08daa8043027c3ac80210eae368a010c14f013e008409a813d0c7a013c38782df0eb235d41468757021600cc47a916b073e282a0a7c021009e518404f8021026a04f431e804f0e1e1d6431b82010eae4acc1f684e6827b013c04f870f0c7a13ec7ac8d751d69008601084b3026a027c027870f0eb21d443ab916509ce26c42da823107da43f427d81630231008609a863d013e013c387875900420f346ba862909f61d5c3a48f7d22ca28a40a790108043027c3ac80210eae0ba2010c021027a18f404f804f0e1e1f8209ec09f0eb204f41204021813e299c136863d013e013c38782df03aa008415b42df8fc23dd215bc2b705be10ec6fc85611b210b7e628856118d109b604f8759027a459413680df26a90ade636843b1bf909b604f8759027a459498289b103ba1d4494c416382c62a72120d0a50c9a06da09ec757013d04d604f875907ea1d5c273409f807e0adc02785d507e218f44c682b7009e0fc431e813501aa033c09e946f013d04f610c8a0a813f090431e8377013d04d609a82b707e6013c98b85d507e2090431e8df509d61d5425884b50c6a31cc8ca87c1048a3564a37813d1eea0b7c1c5834704da0ddc7bc42df8a4a090215bc34d0c9a04d41134241826a368c1a6864d044d04d60f1813519f200ea09ac003009e04d412292b3079e4dc40388240826b013c31e81350dda1bc427d8fd4826b21bc027863d026a12c41e68d751f5e0a3401980ff09c23dd4082827d060651845474135809e18f43678634809f0b7c15b81590006368c027813502b1013ea3c804e85bf1d5c16f82b71b462da43218b6085cb477410784ee85bf1adc15b84e707e619343238b5c856f1d64198864705671d6c11341598662190c1a6413d8eb60fcc5cd813c813f3dd404f8759068e113c21b8c8f09620f346ba85b11f5e3fe427d85c91a7a14a406e874902b228a40ee8c912512262204fc759068e027c7ba8c970b92241204fcef3013e112c64b409f9de61d641a388e701960acc2e5809f086214a477242b39de60acc2188ee48567476c1d691351dee1d5404e8605097e0f3477985cb0896325c473862f02a20504000949f239635ac107851d047a3b3a157cc910292051c6f08fa11ac90a6627c83e70d710a4627b86b8849b157c2db42398abe1432118c55f0b6507fe2af846e83db157c23841858abe0612056c5750159079e2bb80ac839715e405641c988c202b20c1c571015905fe23180ac82f7164c05641778b2a02b20bac5a7015905a62d280ac82c705ec05640fd82ea02b205cc509015902c628180ac812700fc05c408783fa021a045c3d104710226389817e810f090c0ff4081898a114491f40738ba61c0423d845309ee20bc913912d238501c63a9875b06b90096012807119f60abc683407182d20ada037c28b0d56198c7358f3e80c7146c28e8d808077000c12040398b4202b2012ce1919da0acc71040238ea600ec011875b00060d92011c03b004601c40e4865d22a20e9a011c75b02c61d4c01192a1066201bc1d983250722018c0b0834d0b9e00e4a549411061e1a3c1288209004a1a7c34385e30cf207b42288467015a0a442b38e73101618f482940398eb6058c01d8753004601bc192839107de1674039803915b20204369817b08d221da040c16300de0c941c883b31cfd01be3ad816300761d4c011820f23ba022403982e5053201bc2354073a36a1672037d2a1267e0a8c39091dd0662007400d801108d23ecca1b80872afe03fc148831f0d920d2c058809280471d4c34e806f02ee25cc0118307135a08c2011c2df01024b8c06f802280df0c3c6c1403b82c600ec8d84057852a08ca01dc7530006015c0b1875b074200ec037865d00e501be0af92a106620d342e782090e02073c03783eb0be208c440c82e51ec2093439b403b8412000c02b816301fa0e840b5803b069a08c40458331039605840ba81830159072e0b581cb02be079c8e141cb8ba2072c2288197238601ac08e82ff1dd5022e02b80030462058c0458175039641f41c8919103820c9432c8d7c8117) (ReplayFast.packedGroup 6 0x2407e816100af089434181cf08a6489c16d405581f2004c1d0800901fa0584443815e8027002407e80230026011c02b80230026011c00480fd02da0584086834d00aa0e2c00a86f5062a1bcc192833d018e01ac0b58d392a1e1892035c5d1106e202c7b381ce80ab008c023800901fa05b40b0875b021a0d34142829b02d6174402a80f5106620c4407886b1ece077c08e89b30361015614b82930106418410984968027002407e80130b0e0e2c0b5829305be005e086834d0ba2002407e816d02c2008c3ad82db023e19a491381cf08a2418491f4013801203f416f802300120e2407e81610eb6004c405801702d610a422884090241005e420880b1ece073c75982f9044e047c2b480810d89004e086831f03460c941a6801702d6174400940178fb6008c18f81a3062a00243ad95b7038a5042009c15f1a9a0592004c0230eb604341a6801300120e3c81a901b071a0a1414d8297062a0cb40b585d1002e03d4417880100d6011c02a406b867a20dc02bc4f901f1015616d84f700d5005e04184070b92076424b95b91f822f3a004c02300aa00242e384068013008c02a8057021a4ef43ad81c10742004c00486ed0de21bd41c88c7d050a0a5c1738f59049a05dc125896e8013008c02a8057021a0d349de816b0ba21d6c2bd83a10026005c13480f7050a03d44178831100221ac00486e109ee1cdc0724009801201ae28781ce80af070403e803d284200c401f80e303b6171463e9547097a3c8a00bc0230eb6043402a93bd03821d342bd83a100260d340298057002e31f410783c50dde1bcc12682f325ce01cc0b5401782d6174419286e907220cc4145828501ea005c417813105fe2074a5e4057804601549de816b038215ec1d080130eb604341a68047049a02a410784bd04921ba403782850516005c18d40558742004c011875b021a0d3402b80af00d6011c08480ff068e01c407b800302b205ac08d83e7023a06c402a850b0dd20cc20acc29b29da0bdc3f2411b80461d6c02b806b01fe0424086807101ee000c1a38047015e0e84009866502360564192834b041e01540ff8453055d0566332834d072231f414286e90516056451940e3864a0e0c8e082c880e3101c10b85c903f203dcadc406b804604340358083080e000c2e481d915424ed424b406b821a0a54011810d00261d6c1a6806b064a0e443e1828502d6174407a882f10024b04090406b804601ac0ec81db015e004c0868c7d041e0ddc37983831c3619dc0ff83fb046501ae011875b032e01dc071806b041e01c2035c06b00460434009875b069a0c941f7839102d60a142e880f5105e20cc40087f92582120c10d40f58cd639c40b140e3821a0a52057c0230132029c0e98023080e1d6c038c4eb0b95015e1d0801300461d6c08686ed0de21bd41c887c3050a0a5c0388099014e4ba40e9820d2842038c4cb80af203a014ca9881770afe18ec1ee826100ad01c637a87c307220a1437886ed0742004c011875b021a31f403880af01ea14141e8857f09fe05dc0bc867f236505e61a6816b052a0a141198a33069e0e920bbc16b069a0cc414581790666285440c82ff0c3503d600986f50f86008c03880af021a0e4414b80f500fa038c02940f58de21bb40cb81db03b23c4c929899701c60134a2d8d9f04720a54119823b05a209cc9c98300815f0f6c0f640718dea0e441498083299e418401f84968027008c03880af0026065c0ec80f5044203040ea80ad179e367c9a186ed0dea504412391911e4503d60118013032e05dc0ed80f482ef0e3c1c682930dea1a340bd80ac8027008c03e8077020e05ec0bf8177002505fe03e810700ee03d2083c0c1015a02e402940f5804601c49de817b0d42082c0af40af863e40d408380f50722014c14980b9039602b40bf81c10d1a41e405540718046000c1024023843a04341a680af02d601c407e815f0eba008c1c7901b071a0a1437a86ef0de6072c0568451232215ec8898415066220c40b2867110d61c143f4420b874205ac07e83910dea1bbc3798325039602b42289191049213348e182f30c760cc2057c07101fa0a6c1c780230eb901c6057820b00e20a6c1c78023044d01c610e80af02be04341a6816b0456008c81a8071061a40d40d1838f050a406c2e8841502ca1074090422b844e082e35b875c815f1d740b0820b039e008c0af810d069a08a4057816b0ba208ac405880d106239c414285190716068c038832505b610640b240af8b02008c34c911b25f623c419884510cfe02bc8b0876c8457114c3b690b7241208ac0198b24844b047407282ff0521036e06d94ec843b082c3ae410d843a245c98b810c823f089c341815e821b089410e810d122a05ac08f807386620a2c0e785d302be1dd403980f9008e0482124c391071e07045214225843a043407e82490eba05dc0bd85c72842065c03b80ab052609a41c8874b0dea0cac0e59285219d08763aa810d023e2454183826d044a0af438c83251eaa435c142830f0662522c10e92b6861f19fc0b585d30cd6089c1148833039e0c0c3fc845305f2465c24042bd922a000c086816b03460af4183430d88a6073a15ec11f039e1d5498b83310ba6089c11481650d02152c9d982b5824200cc07c42838606073a04fc09f1dd109b613682b5057a0a0a184c453044e0b6c348880d0452)))) (q (q (ReplayFast.packedGroup 6 0x13ec9be869b0a26008c38880070c3e000c3ab8039002e14bc06e9011021e029404c80a700664acc18990d10b620414122865b04f9005e34d875909f64df428980230e22001c30f8757007212f493a865b002e00cc9599461020a091471f8a8f05d61dfc3588d4b27d207240cb81b50461005e34d8023000e13ec9be800302ce005c0e0817c802f47e486140078eb21d5c9bd8053055a1d44079810309f603fc00187110046005c0eb835125ba0f1c096814b029a070c31481e9042a38fcabd82cf059608049cc89672a1e470424c8aa70232072c43c81f327c6001c01b8c5518ba31442e083a2806f011422580371b3a36846de8dc71b6202dc16e8cb4800f0164022844b006e02dc00385611e963c6474e86670315001e0038f4112ba3d1202cc0571312001c70184051985015e65e8561198901562258c8e802f139c02982ad020613ec07f8141000600e4388802306ea0d4412981812a0e14c40a5814d00ae08248248055071231d400b80591872112c6924059886210e461e4017802e0164218843919250166647844b00b206246fd4017802e36e42258c58802f10c400b4057807213ec07f87510e221f8431e835107c2000c129852b0af6293c2f988191ec244f48638bbd22650156ad3904880a703fc1bd4047957e01ec78784311e3900e601c945905a500e6a2c8711004619542ea86310bf630b42fe40379c1238042b08d948047000c0118351007e00dc27d803906d643a443886af0126011c35185590ad5011e8dc823f0015010e4e289cf064a537201cc759004700dc17d8037001a0b6200bc43918b9004e2918f228023006400e85e525c60a84abf867b09765312006c03b001304341a680090ea600340098719064a420407e8f55050a008c3aa80170cfe435c2bd8055052e00e400887cd14f500e60098009076a3d5414b92af0026002484080231eaa0a1400b867f21ae1d5407e810d069a1d4c006857b02120152011c00900263d5414b8293050a42040b883250e320ed400686650ea604340418755067609640788d89008e0a3a009c0090026008c041873f007205c41c3838500dd00e6009800900461cfc3a2875507720edc001810d080e43dc01c8043226e03bc07d88fd094a014a021c033080e0f2405590d91b3e438c54140398046101c004801307720edc01c8043042e03dc05581f9012d010e01c80230106101c00480130e8a0ee41db800d0cca000c1e480ab21b200f40698aa1020e00a424940398046101c0048755226e03fc4de40238012004c3a280090eaa002400686650ea60434011803901fa02b411080c10172014c236942101f644da01cc34d039e114c1138229024213dc1f5883b0fea20042874023821a0d340068003034600cc1a98057045215f407c4013821a0d3400680090ea6004c1428293052e00e416082c30eaa011c03480230af601b4021805501f9010e004801300720a1414982c3052e0b040238069004615ec086834d001a000c0d1806b0086015a036c57b001a002400181a3021a0d34019805701fa01ae0b482c480d3004c1428293052e00e416082c3008e00243a98755021a0034332800303461bbc38a8717071a0cc407e8017061e01a2011c013050a0a4c14b803905820b0c023800900461d3a023c0090ea60be4086834d001a17443328003042e0b84023874f0cfe19ac4168227107e19343614047808e101c0b890e502e60402023c0d106fd00e600982970526003433280090072020ca61804700da1c5c039806b0b5201c4687407381060a5c203803d071203c495740718686025c249801b005101b6a61804700121d54149800d0cca01b4035837f036a027446b406b80d624ca036d4c30012020c14b8407007a0e2495794cf01e2031c170406b8eaa0a5c149875301a601ac0b6936f026e1d3c10982e080d71d4c1c686ef0e9e45949784047852e0a4c07e838d080e00f4196809706fe041a01cc01305260a1400680090006068c086834d0046011c01c806901fa0e3437a8315015a072c0b4817508a202ac20a8077105e0b443ed95b680d31d4c034874f0e2a0ba41984069869a15ec02bc5d102ca073c07c831708a61c2c2c740398ea600cc3aa83e30af600e402ac1cf02420fac184404780260a14086834d001a17440048003034619ac419880f00aa0f8c2bd804700710156086834d001a174400982850cd620bc33280090006068c0b281cf01f20afc3aa84f504520d5c090404782ca073c9d98aff0569008e086834d001a174400982850cfe19ac416883f00121d4c3aa8229044e073c3268bf4802f00243aa810d069a00342e8866b1066203c0b080fd0452073c83b92090569004e1c78625071e004c12882b0802700243a9875505f20e2c37986ef062a0e3c07e816d021a0d3400685d1060a543c18580130e9e1a9c25d8e45066248fc141401382c21d4c2bd8069097225bc687923f06620c0c22b81de801b0024095816a801300240b681710026003400b816b012247043c580da802f00240118013001a0e8407e816d02c204341a6801723823acc02a8057008e0cf40e7845300d60a64073406b8d06327c7ff91d280af174402b40558566008a00bc00900260e14011800d02e203f43ad83b100aa011c38f807100d601b427b801680e3020c037d4e301e20bf2035c02300aa011c086834d0ba2) (q (ReplayFast.packedGroup 6 0x914093809104fa1ac424b82fd03ee19f493e8c3680cb040c04b80652442047e27780c922ca511c037809101de039402b834906f21dec096811f0402021c6a8412d803a003c0fd81f70cfa19dc01481828207025c0329221003a00ec2779447019e0c0412280bd01ce09f40819424812f02bc10c809680cb0194095c03b09cd019625784dd2442003c03292f9064504a605e806f1d69048e05781c680cb08fc032411f89de511c11b411d9e46144c009c4bd0dea004ca17411b877e046c78092310a9603a208dc3bf023211146504119a4620fa455f403782420fa41f28b16801300dc004411392d60022087d10d001102360468008821b0aa400441058ade0022081c7e100110406a40800881fb266c00440fb8c52002207acc35001103ce1b9800881e33e4c00440ef8e560022075c72900110396393800881b31c4c00440bd8e1e0022059c72d001102ae5fd8be6814b2f7c2c08bd0813f0f3481d912f000e52d2042c375001101f63ef865280f71f7c0c3407380ea3202017c13b001100b629f8a4d16ae2d445ad8abd16a6193489487050d0a0c5c2e785171049006e4ad8b3926e6257a002c00921d200240728005018e248c00d8c93088a113c76b8ef30b62476c05384bd0e220a3404f80230a0e04a40758072804700249aa8193092651641fd401b801200143a880e5005a00040178e2b00460cfc03d84250846029c107801b027e581203dc009000a248c063875101ca1d5c02f805d28b201ec7df807d1dae3bd40258675047e04a4272402f80120014017826f0c5100be8ed8ed704de110c779402d8012098c314808d0351008e0048005018e1d44072875700be017403d807d1dea0b8c44087bf1f56008c053802d0846476c00d8ed708863bcc32f827500963a94017879f1a2900b6004807b00fa3bd417188810f7e3eac01180a703d601244918ee901ca51647df8ed7079600b4025832920da036411f402381ca008c21293e70a2a04b40cc81231acd01f625f86b2805f039402f8923077a017c05584bd00ba105c7d2848f051a134c017809f078a036c0c2407b8012248c07280a50152109421085b128b20f6476b906d0d563bd4025c07b07d2279a002c00901ca3b8421c84370856324c7798ed704ea3a94025865f04c609bc9f480011c563ba403e80050da202cc76582f705de3bd47418ddd0c1a4f62002c0091dc210e464980e5086e3bcc32f826304de38ac2158ed727d23ba403e80a9014a00040f581bd018609d475280350ea2000c19f81571bc61d64002813f000e1c4420884010dea4edc295823121fa03f41c48084800b02f40008d672c0a067417b80051de901f6004843919261d4407280ef067e03c40a8807d2c0903c600480ef067e128c21b8ef30872324c13a8ea500020b5c3a880e50046378c05e814d1ace581428f87d5078a06e46d540ef886e3bcc21c8c9304ea3a9400080e50da21efc7d581571bc64f1c0a68d6681670b5c05980bd02ae378a059d0012096128c445837d033e359c0a88de28097002421b8ef30872324c3a886611de609d40598d151d4a012c1378e2b04c6000416b81eb18161e7c44087b708163bd4355866501de0bc40aa8e8281df0cfc00082d70d662acc1078ef11d9606b47b840e580121d4407380e51dc210e421b842b19263bcc76b834511ce09d468a875704c609bc3bd8ea5000238ac1c08ef481cb039c0728003018e03bc0a18c9281df00240738923018e1d440118445089e3b5c77985b1079a4f8c04e80a7097a1d643ab8ef503ca3bc46f193b50b7a233448640e7a1d20022072c00921d2000c0728ee1018e044a072c0dd1bc600ec21c843719263bcc1a2827504de04d4168861881bb00ec0f040238046002406e80070eb2038e2a985591649037606e8fa11bc5037606e814919250376004800301c6378c0a081451ace03749a1800726661d642b740e380121d64047802281b7479c14b838a8113029c04e80a909660222063c00723b65582060c0c112be14fc4b840c18a8e15645ed40b986d6002205bc757001100e601c81e6815f197c00440979f9a12b2049cf75019e0a7a048c75100110226812805280af4764273400d801a020c0448091088e015c62e40919e4e15846da4089889a10fc0d240838106113421f8cae810733142238f2a801b053c6db8441001900e601c8232810303f40e5407d83660f12038c071246e25c2038c58900e101de0c781e08073262c217803880e7129430a92dc80e316044aa406f8cb60022036c661001101ae79a8439198901a62a48e25194900ee3ac80098076002418c40598dea4f0c98283908057001c03a81c900560724029c07503b9014600b80751f4501160e68033091d010604f898b086a00e67718da70ac23b7a01bcc350cb630d42fc82570112010438980370de21bcc11f8288806f0db461a85f904ae022401b80390082000c38982350c220634abf8ad50ea241ea01cc037186a095c044821505fa4c7469384930ea20aea01bc037186a17e412b8089064e4c7438986f50c220c9416687590556026c0548e64806f30d42fc871301161bda019c2c709cd002600481e2801b37147a485611e85001e00381e3001a042c02840239ace051c0a28c931f5a378a006c0070019005e00c832b03f207dc9e19354800f00e43888023000e187c1a882530ea2) (ReplayFast.packedGroup 6 0xf428881dd11ea4d1c942405f9dba44645f890b303aa3d4400fc35500d6009c02d401580ae039c212802b0122000c06e803b003e446400a8041a3ba049200ac353002a23d40c7838d0dea144c0d08fad008100560078015053a1a3202bc0b700a300ec87c4047816e00ec023913721f200ec023913701f6039c0f884250196239c0cd4047816603cc048803b01ea02cc377804700a2039c1c6838b035e02541b3912280a30efc8ee820f1e2608b40df819103dd011e05986eb01ea00ec048804700a20efc8ee820f1e2652fca39405181661bbc07a802b01ce02dc051838b071a02540d7842d04f626840764047808e02cc37580f501ce02dc04885af05ea055c1404047807644dc0738bf101ea02dc7c5800301661bbc35680cb024a42cc1c689c48057015c05780fb022602cc377802b008e0e346bb80e710fa309c37585fb007602dc04882bb00a2001202cc00b144e4aba02bc0af022602cc377802b008e0e3443e86eb0bf604042fe809100ae02a423e867501be4c7202bc0af01f6044c05986ef0056011c1c68d7710fa039c61386eb020200ec05b805705da2b242774057800a03ec01d805181f214fc224938d1579011e05780fb01ce24fc01d80b70122044c172800508621124772402b815e02cc3758101014500a62188ec6804b0efc02b4017816e005a00ec4311bbd003e00e800f00f9006629c853f1649005e00b80090006006402f93428023002400b8003003208bc0048017019e027400e80fb083e066c04b83368013005c001809100a2004407f8007002e033c004803b0006041400e809d083e04a404c8019027201d428980c3019a026c2da86b323ba0d4c029802900e600ac49982a7008e01641378063081e00948e74063878633ac6f58a0e80b3015c02c83c31bd6283c12a8cea80b32b0407486430169015e0dd8ac100b6018c7394029803a006405795870b163e72008c011015e21f2008c011211e027400b80cf0076026400388d7003a107c061809b0032124c014805704ee056c048826b027204a407a825f0d7e1acc1d54057813a007400b80cf0022423c0618493005200ec003841f00ae02440078019047e027404c88d7013603c405986b32122036440881fd027e0eaa02bc0110a2202440078019013a007400b80cf211e030c2498029047e026c02c91e70542015c309909080b3005c0048003013200640c280c3032e014602f89aa8023027400b80cf0076001c00e841f0186000c0cd851304ee024400284970572084406680c30692003c03c8011021e01647dd81fd208d005e0328069002e0a840078019047e02c404d80912121005e00b8069003a003c06d8003215a007400780db021d005e00b809123b9005e00b800701760074007806923ce006406c80b9048649ec13c80ff00a10196036808c802f0234036801680af0064007823f054219da00bc0bb00d2027400e80b10842006406292211e46032404891dd010e036405c803b04f2139c03280171f4607e40c18056819301a400e800f01b60324001810f2159032600e800f0f350316057808c8177035404e801d01621084081808d816202dc00e8301011a4814003812b03e10236046801902450236058801d06020244034809d01324884847800703e200ec06a80c9090e16d4029834901ea01e600e800f23ce026404d801918fa418c9aa82a1054d01a603c80bb00120264034808d01c901a605880790122027405d81f10006007418092610842002404c801902720314910908f009e138c0828068818b07c400e83010122031404b804f00d1031600e800f01b249240fa83628177007403c80b10602001c7e68219244101e603c800f003a492406c80b9048602441ad4079813a00740588421001e02bc036807907fe04ac791407981320024057806d0176001c0728003007626ac0488079001202bc03680bb0032000c04e801d0162108406980c501ae040e1398878818b01b405789b10189034e03c80d30925039604288aa81a70264003929900a6061418889c4818b02bc036809d023d02ee04e801d0162108400c92211e4602ec01d806509cd02ee0018019001e045a058c06f0032003c6bd80b7017a027404c809b003a0244078803b016228a410086f71c7e3e8c8a08637024e0c848f3877f0bfa027c00386b10176546c11881c909ce099c08d40bb813202ea058c0b7012202f406280e50dea00ec00c800f1af6027404c80d3016208c409681fd03ee18dc09381d1013e524c3398102825b034c00386f5018a03c400c800f1af6091413f82068207259400640d3813a007406940e5813a026400e833901a5031604e801d018a034e20f8128818b007400480bd0032003c6bd80c5007602dc04c80070162061400180d309ce0354064834900160454150808d0b19034e04c8019030a00ec00780d3054200442c68fe9011a516a069c3610015031637a809d032e032403c95251e46107c29194b701430034058406b80d6112c2188cb6804f15f42c48b5a8013024406980cb003a02740818007083e3c8c007812903e202bc1ff806d01a203143bd803b01de03942499119004e090c050800904f1009e06580d1013a477401380951071009e00e8019001e55fc553802900ea009c0564103818a034c06580d1013a026c00e8019001e025c9108f2308423ebc20f806f016e))) (q (ReplayFast.packedGroup 6 0x3892010c03b016e01147914009802a006c000800700324ccc002801d012200ec00b80b705ca459427380331d6a23d4004851304b6192437a9305048231f42a48e24801302dc01d84e70d3602440039165253200cc00e83f50042121c971805301be002200dc007002a00649998005003a024401d80b703e213148b284e72532320c34d8301009e121c2a4805300e224c4497853f0035001600e803b016e001c0028019034e3eb40f84001803a001c44a92cf01fa000200fc25f000100760778000802f03ac000401384e20002007c26b0001003601d802700d500260a78439001100160378004801702f40ae400580020214002803b03c2002c0ca810901ee003c00692e305fa38da006c00f000a02f401d81e101ee042403b8091226e001c88c800b262e000c00a869b001a05bca83400f817a00ec0f08005021201dc0ca8091226e001c88c946100062fc400580b70d62274400e83cd00190016000800b262e000c002803b03c2024400a8041226e2fc405b800f032a01dc5468aa10806005c00986b1003a1bcc0df93e10266552a00ec001017a45c431982fd0221004e0cd8aa1151a02f42ee911b22e2013419786f7285e004c05040178002000c55080bd08da17748b882fd129e0ea2006c005017a00ec0f080150016066ca1e83d51f5a0034083400f80762fc40f09041247e0f3c001803b007e005ca718aa1007602f40078114802f000405e826504460bf4759800f80f648448b8400b800202e400b803b003207840858091000e44dc88c800b00ee0752005c0bd002e001c05b8019007607840489137223201040d38fad003e002c017800f003a042407b946514f6027c03585810b3d007e3d2801e803b005c00c803b0122001c0604019810a000200bc0010076021407181210a9624ba00ac0b9000100267998f3b0ac236ea002c03b016e069a000c015007602dc0738009000a139c0018019020a02448b2929926ce03e401481212a8a005c12184ef000212d4044802720560072014c0190a7203e200cc0b7002a00ec01580e70012001427380f50c7a02440018007003200b40148120805b0064003803b01ce02dc602854b176d006601d8007016e00240158121003200b42a58b568033048401d8091006d005600480050056039c05b80910006006400a8007007603ec09084e70c7a00a401680378a962d6a016c0070242152c22a8b5080532db45ae83e920a23e4440190c709422d9a00ac0e701f200ec00a801d8a7e2d4a00ac0b7007603e4073802b0122000c2068014803300ec04880b716ee039c5b48009000a45945ab8019000e031c07c9299081a2fba00cc0b700462d5a004c02b01ce02dc048800300120064003803b01f618f400e802916b629345928b5711522d4455e83e90736019a014c019000e008e2a58120803b2da426c8b528033002401580e7016e0244001803b0862005601680f88013039c04880d900760054004843d08623b4c212923d0152029c8148050801303d407380150046098c000801904de09d4015800923b6007421880bf00920cfc7508e2705ae1b44825879f1a224fa476f849b063a06740a68d62804700a421891db00a9006600a803b0006041200ac0e70d5e001c0018015179e4d0c01440158076001c07386af005602dc07a84c50012000c99884d3025e00c41318885201a4ab41ea8fbf091e099a004c02b01ce02dc0488047001202a401e8019007644dc00a80370072438c02184c50862112c01140438056011c01e80b70012006401d80910152005401b803901b2010c19294268087011c00c80b7001200ec04880a9002a00dc01c80050f1a12d42578043091a44dc86591ff1f424c2c963825d223d010e00480a9016e0244023801900760054015803d006e00e400190e301b200fc04580428073557c04e8029026e00143c684af09620a7c03f8fe5007100de0488047001202a400c803b002a00f401580b709ce0fec0028029887a0e5200ac0d904c6023c00a40198012039c05b809100320f8401b86ab035600a201bc01907c2002401d955f0122083c01e802b01ce02dc01b84af0962139c97c80570096002c08c842b1e1d015e27384af25f2027433a8d27106a0a7c2f2900a806f006421e8004805300f400c802b006d006601d80910012083c01e80b7003200a402880050f1a12d42588e171da62d6c267854b011e14cc5cf405188623b4c25f84bd1db2385c2dd8b5a805300f401d8019001244dc048820f0056039c871805100ae0014014843108963efc02e802280af002405480e7005600f4910824f000200ec048820f096a12c498482031672023c086833680a300f401d801900a243dc048802b008e002401e820f007644dcaaf80b7000a1e3425a84b100ae02a40739221049e00040a082b70a66063c0458341047a2b3c56580ad159a1194569405787f64884047805d066e0dbc29983d300b2016a028c009005600f4871913701ce1314218844b1f5a008e0538c8f23b612dc25e828d0046262a01ec009007644dc07f955e801302dc028800901ce00140ab843d089610c464685b1191d00561af8359064a432a004c0b7001200ec87c8005000e038c49784d90a962532004c0090076251a004c0dd0076000c082801501223b7488c8bf100ae039c212802b016e017c00480d10196093c13c8f23003e) (q (ReplayFast.packedGroup 4 0x24c0014001803200141a28007003a02dc06388cf000200c41298f51002229ea001c005001e004c00c834505a2007c003801526660074048803b002e02dc0cd88e7006a026c04e91dd15b200447ac8061001600940048003259e162c1528aa680131a6c2498bc923f1000e05b801d003200144738011006a3d6400a809123ba003c009834505a2000c01d83ff0e660f4c02c4005800e005400c9333000a000c00e80910076005c05b801b000200240108027027a3c8c015854905aa22340458181048231cc2748091007602dc003806b06a60034014402b804e3c8c01d80b7127a00b4446802a805b009c791800700060054048803b0546269c1aa80751c4a1ccc4468080804f001c00a93330076005c05b81cd004e24f40159135023900ae00e80910076001c02980711e92113c6624027800a0074048803b002e02dc003854904a6144c08e80750106009c014c0a50c9a02aa010c009002a006c000800700324ccc0028003003a024401d80b70d3600841fa8029075a1d9c467820f005600b4143815323f21564074402d9262193449a402b8a9202d44974029800e002401083f507c202dc01d869b002a006c00080192666001400e8091002e04f475a88f525c64cf407c90a5036e090407091710e0615242e685dd0bda2d5440e821f07be) (ReplayFast.packedGroup 0 0x64001803b125e000401140038076038c000c03b016e006400283450002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41454 : (runProg 6 (evenMask 217) (s41454,get4 s41454 0) p41454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h64 h69 h74 h84 h96 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s41454 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z5259,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1762 u100 100),Z5841,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7474,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z292,Z4086,Z292,Z292⟩,⟨(R u84 Z1021 84),Z5389,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6818,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2826,(R Z7646 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u74 Z480 74),Z4777,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R Z1206 u32 32),Z5574,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2119 121),Z6980,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),Z7771,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z649 u69 69),Z4901,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1464,Z5723,Z1464,Z1464⟩,⟨Z2404,Z7277,Z2404,Z2404⟩,Z3372⟩⟩,⟨⟨⟨Z35,Z3782,Z35,Z35⟩,⟨(R u84 Z901 84),Z5300,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1814 u100 100),Z5862,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2649,Z7515,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4431 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1067,Z5408,Z1067,Z1067⟩,⟨(R u7 Z1987 7),Z6851,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2864,(R Z7690 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z515,Z4817,Z515,Z515⟩,⟨(R u121 Z1270 121),(R (R Z5608 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z7010,Z2207,Z2207⟩,⟨Z3069,Z7797,Z3069,Z3069⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4980 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1553,Z5769,Z1553,Z1553⟩,⟨Z2439,Z7338,Z2439,Z2439⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z944 84),Z5338,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u36 Z1831 36),(R Z6754 u28 28),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2668,Z7566,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4467 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1103,(R (R Z5438 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z6872,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7724,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z546,Z4856,Z546,Z546⟩,⟨Z1358,(R (R Z5624 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u44 Z2248 44),Z7195,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u128 Z3245 128),Z7834,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u71 Z751 71),Z5027,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1602 u96 96),Z5785,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u44 Z2472 44),Z7386,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3505⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3875,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1005 84),Z5370,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1905,(R Z6783 u28 28),Z1905,Z1905⟩,⟨(R u84 Z2710 84),Z7603,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4647,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u7 Z1146 7),(R (R Z5512 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2070,Z6926,Z2070,Z2070⟩,⟨(R u57 Z2940 57),(R Z7749 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z599,Z4876,Z599,Z599⟩,⟨Z1392,(R (R Z5640 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2310,(R Z7248 u28 28),Z2310,Z2310⟩,Z3318⟩,⟨⟨(R Z807 u96 96),(R (R Z5222 u32 32) u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1712,Z5810,Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R Z7447 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,Z5270,Z864,Z864⟩,⟨(R u36 Z1770 36),Z5850,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2620,Z7480,Z2620,Z2620⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4203 u32 32) u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1044,Z5394,Z1044,Z1044⟩,⟨Z1954,Z6834,Z1954,Z1954⟩,⟨Z2833,Z7652,Z2833,Z2833⟩⟩,⟨⟨(R u74 Z484 74),(R (R Z4786 u32 32) u96 96),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u84 Z1215 84),Z5582,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2126 121),Z6986,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z7777,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z654,Z4932,Z654,Z654⟩,⟨Z1490,Z5741,Z1490,Z1490⟩,⟨Z2413,Z7282,Z2413,Z2413⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3789,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z905 84),Z5308,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u36 Z1819 36),Z5867,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2656,(R Z7525 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4441 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1074 u69 69),Z5413,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1995 7),Z6856,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2869,(R Z7695 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z523,(R (R Z4828 u32 32) u96 96),Z523,Z523⟩,⟨(R u121 Z1277 121),(R (R Z5612 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2233,Z7022,Z2233,Z2233⟩,⟨(R u128 Z3104 128),Z7806,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4984 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1572,Z5773,Z1572,Z1572⟩,⟨Z2444,(R Z7356 u28 28),Z2444,Z2444⟩,Z3447⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z950 84),(R (R Z5343 u32 32) u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6759,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u36 Z2674 36),Z7582,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u71 Z364 71),Z4551,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1123 u94 94),Z5471,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2032,Z6877,Z2032,Z2032⟩,⟨(R u128 Z2909 128),(R Z7735 u28 28),(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u44 Z564 44),Z4862,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R Z1364 u28 28),(R (R Z5628 u32 32) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2252 44),Z7204,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3255,Z7846,Z3255,Z3255⟩⟩,⟨⟨(R Z779 u32 32),Z5052,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1659,Z5790,Z1659,Z1659⟩,⟨(R u128 Z2500 128),Z7405,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3883,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1009 84),Z5375,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1914,Z6787,Z1914,Z1914⟩,⟨(R (R Z2740 u54 54) u61 61),Z7613,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4671,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1163 71),(R (R Z5516 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2078 u100 100),Z6940,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7754 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z625,Z4883,Z625,Z625⟩,⟨(R u84 Z1428 84),(R (R Z5644 u32 32) u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7254 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3322⟩,⟨⟨Z811,(R (R Z5236 u32 32) u96 96),Z811,Z811⟩,⟨(R u36 Z1726 36),Z5816,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2560,Z7455,Z2560,Z2560⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3752,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),Z5280,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1777,Z5854,Z1777,Z1777⟩,⟨Z2635,Z7488,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z305 7),Z4278,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1050,Z5400,Z1050,Z1050⟩,⟨(R Z1973 u118 118),(R Z6842 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2849,Z7661,Z2849,Z2849⟩⟩,⟨⟨(R u74 Z488 74),Z4795,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u84 Z1227 84),(R (R Z5599 u32 32) u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u74 Z2171 74),(R Z6994 u28 28),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u121 Z3047 121),Z7782,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z680,Z4942,Z680,Z680⟩,⟨(R (R Z1498 u94 94) u125 125),Z5750,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2428,Z7300,Z2428,Z2428⟩,Z3386⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3806,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z909,(R (R Z5314 u32 32) u96 96),Z909,Z909⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5872,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2660,Z7533,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4451 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u30 Z1078 30),Z5417,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2010 71),Z6861,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2875,Z7704,Z2875,Z2875⟩⟩,⟨⟨Z532,(R (R Z4832 u32 32) u96 96),Z532,Z532⟩,⟨Z1288,(R (R Z5616 u32 32) u96 96),Z1288,Z1288⟩,⟨(R Z2239 u108 108),Z7028,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3231,Z7817,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4988 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1590,Z5777,Z1590,Z1590⟩,⟨Z2450,Z7367,Z2450,Z2450⟩,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z997 84),(R (R Z5347 u32 32) u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1871,Z6764,Z1871,Z1871⟩,⟨(R u36 Z2683 36),(R Z7591 u28 28),(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u71 Z368 71),Z4587,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5479,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2038,Z6903,Z2038,Z2038⟩,⟨(R u128 Z2913 128),(R Z7740 u28 28),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z577,Z4867,Z577,Z577⟩,⟨Z1373,(R (R Z5632 u32 32) u96 96),Z1373,Z1373⟩,⟨(R u44 (R u36 Z2256 36) 44),Z7220,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨Z785,Z5197,Z785,Z785⟩,⟨(R u65 Z1694 65),Z5796,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z7428,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3546⟩⟩,⟨⟨⟨Z270,(R (R Z3998 u32 32) u96 96),Z270,Z270⟩,⟨(R u84 Z1013 84),Z5379,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1922 u69 69),Z6794,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2745 u61 61),Z7621,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u74 Z469 74),(R (R Z4738 u32 32) u96 96),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u71 Z1171 71),(R (R Z5520 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2082 u100 100),Z6957,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2961 121),(R Z7760 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z631,Z4888,Z631,Z631⟩,⟨(R u84 Z1435 84),(R (R Z5648 u32 32) u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2339,Z7259,Z2339,Z2339⟩,Z3333⟩,⟨⟨(R u1 Z828 1),(R (R Z5240 u32 32) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1746,Z5821,Z1746,Z1746⟩,⟨(R (R Z2585 u54 54) u58 58),Z7461,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z894 84),Z5290,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1803,Z5858,Z1803,Z1803⟩,⟨Z2644,Z7505,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4371 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1056,Z5404,Z1056,Z1056⟩,⟨Z1977,(R Z6847 u28 28),Z1977,Z1977⟩,⟨Z2855,Z7676,Z2855,Z2855⟩⟩,⟨⟨(R u74 Z492 74),Z4806,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u57 Z1242 57),(R (R Z5604 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2193 44),(R Z7000 u28 28),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u121 Z3057 121),Z7788,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z705,Z4951,Z705,Z705⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5757,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2433,(R Z7322 u28 28),Z2433,Z2433⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z938 u20 20),Z5326,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6724,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2664,Z7546,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4461 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u30 Z1084 30),(R (R Z5434 u32 32) u96 96),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u71 Z2018 71),Z6867,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2884,Z7715,Z2884,Z2884⟩⟩,⟨⟨Z541,(R (R Z4837 u32 32) u96 96),Z541,Z541⟩,⟨(R u74 Z1322 74),(R (R Z5620 u32 32) u96 96),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z7179,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7826,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z5016,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1595,Z5781,Z1595,Z1595⟩,⟨Z2454,Z7378,Z2454,Z2454⟩,Z3498⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3862,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1001 84),(R (R Z5351 u32 32) u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1899,Z6772,Z1899,Z1899⟩,⟨(R u84 Z2699 84),(R Z7596 u28 28),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z387,Z4614,Z387,Z387⟩,⟨(R u7 Z1137 7),Z5502,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2047 36),Z6920,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2923,(R Z7745 u28 28),Z2923,Z2923⟩⟩,⟨⟨(R u74 Z584 74),Z4872,(R u74 Z584 74),(R u74 Z584 74)⟩,⟨Z1388,(R (R Z5636 u32 32) u96 96),Z1388,Z1388⟩,⟨(R u44 (R u36 Z2260 36) 44),Z7232,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨Z797,Z5208,Z797,Z797⟩,⟨(R u65 Z1701 65),Z5800,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),Z7443,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3564⟩⟩,⟨⟨⟨Z288,Z4042,Z288,Z288⟩,⟨(R u84 Z1017 84),Z5383,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1928,(R Z6808 u28 28),Z1928,Z1928⟩,⟨(R (R Z2769 u118 118) u125 125),Z7634,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u74 Z476 74),Z4749,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1182,Z5544,Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z6973,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3019 57),(R Z7767 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z641,Z4893,Z641,Z641⟩,⟨Z1447,(R (R Z5652 u32 32) u96 96),Z1447,Z1447⟩,⟨(R (R Z2346 u110 110) u125 125),Z7272,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3352⟩,⟨⟨(R u65 Z845 65),(R (R Z5244 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,Z5831,Z1758,Z1758⟩,⟨Z2602,Z7468,Z2602,Z2602⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3712,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z5261,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,Z5842,Z1763,Z1763⟩,⟨(R (R Z2612 u118 118) u122 122),Z7476,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨Z293,Z4094,Z293,Z293⟩,⟨(R u84 Z1022 84),Z5390,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6823,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2827,(R Z7647 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u74 Z481 74),Z4780,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5575,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u121 Z2121 121),(R Z6982 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3030 57),Z7774,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z650 u69 69),Z4903,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1484,Z5736,Z1484,Z1484⟩,⟨Z2407,Z7278,Z2407,Z2407⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z902 84),Z5301,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1815 u100 100),Z5864,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2651,Z7516,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4434 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1070 u69 69),Z5409,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1990 7),Z6853,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2865,(R Z7691 u28 28),Z2865,Z2865⟩⟩,⟨⟨Z518,Z4822,Z518,Z518⟩,⟨(R u121 Z1271 121),(R (R Z5609 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2226,Z7016,Z2226,Z2226⟩,⟨Z3071,Z7798,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4981 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1565,Z5770,Z1565,Z1565⟩,⟨Z2440,Z7347,Z2440,Z2440⟩,Z3443⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨(R u84 Z945 84),Z5339,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6755,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u36 Z2669 36),(R Z7568 u28 28),(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u71 Z361 71),Z4523,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1105,(R (R Z5441 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2024,Z6873,Z2024,Z2024⟩,⟨(R (R Z2900 u54 54) u64 64),Z7732,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z551,Z4857,Z551,Z551⟩,⟨Z1359,(R (R Z5625 u32 32) u96 96),Z1359,Z1359⟩,⟨(R u44 Z2249 44),Z7196,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u128 Z3246 128),Z7835,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z754,Z5040,Z754,Z754⟩,⟨(R Z1603 u96 96),Z5786,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u128 Z2488 128),Z7387,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3880,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1006 84),Z5371,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1908,Z6784,Z1908,Z1908⟩,⟨(R Z2713 u100 100),Z7604,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4659,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u7 Z1148 7),(R (R Z5513 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,Z6929,Z2071,Z2071⟩,⟨(R u57 Z2941 57),(R Z7751 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z620,Z4877,Z620,Z620⟩,⟨Z1393,(R (R Z5641 u32 32) u96 96),Z1393,Z1393⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7250 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3319⟩,⟨⟨(R Z808 u96 96),Z5230,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u36 Z1713 36),Z5812,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R u121 Z2550 121),(R Z7448 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,Z5275,Z882,Z882⟩,⟨(R u36 Z1771 36),Z5851,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2623,Z7481,Z2623,Z2623⟩⟩,⟨⟨(R Z298 u69 69),Z4210,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1046,Z5395,Z1046,Z1046⟩,⟨Z1957,(R Z6839 u28 28),Z1957,Z1957⟩,⟨Z2836,Z7654,Z2836,Z2836⟩⟩,⟨⟨(R u74 Z485 74),Z4789,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u84 Z1220 84),Z5584,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2128 121),Z6990,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),Z7779,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u30 Z655 30),Z4935,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5742,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2415,Z7290,Z2415,Z2415⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3801,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z906 84),Z5310,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5868,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2657,(R Z7526 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4442 u32 32) u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1075 u69 69),Z5414,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1996 7),Z6857,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2872,Z7697,Z2872,Z2872⟩⟩,⟨⟨Z525,(R (R Z4829 u32 32) u96 96),Z525,Z525⟩,⟨(R u121 Z1279 121),(R (R Z5613 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2236 u108 108),Z7024,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u128 Z3115 128),Z7809,(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4985 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1574 u32 32),Z5774,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2446,(R Z7357 u28 28),Z2446,Z2446⟩,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z5344 u32 32) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6761,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2677,(R Z7588 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z365 71),Z4554,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5474,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2033,Z6881,Z2033,Z2033⟩,⟨Z2910,(R Z7736 u28 28),Z2910,Z2910⟩⟩,⟨⟨(R u74 Z573 74),Z4864,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1368,(R (R Z5629 u32 32) u96 96),Z1368,Z1368⟩,⟨(R u44 (R u36 Z2253 36) 44),Z7208,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3256,Z7847,Z3256,Z3256⟩⟩,⟨⟨Z780,Z5054,Z780,Z780⟩,⟨(R u1 Z1666 1),Z5791,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7413 u28 28),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3522⟩⟩,⟨⟨⟨Z247,Z3884,Z247,Z247⟩,⟨(R u84 Z1010 84),Z5376,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1919 u69 69),Z6788,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7615,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4691,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1165 71),(R (R Z5517 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2079 u100 100),Z6950,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2955 121),(R Z7756 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z626,Z4885,Z626,Z626⟩,⟨(R u84 Z1429 84),(R (R Z5645 u32 32) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2332,(R Z7255 u28 28),Z2332,Z2332⟩,Z3325⟩,⟨⟨(R u1 Z814 1),(R (R Z5237 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,Z5817,Z1729,Z1729⟩,⟨Z2576,Z7456,Z2576,Z2576⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z890 u20 20),Z5281,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1779,Z5855,Z1779,Z1779⟩,⟨Z2640,(R Z7491 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z306 7),Z4286,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1051,Z5401,Z1051,Z1051⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6843 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2852,Z7667,Z2852,Z2852⟩⟩,⟨⟨(R u74 Z489 74),Z4797,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R Z1232 u96 96),(R (R Z5600 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z6995 u28 28),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R u121 Z3048 121),Z7784,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u74 Z683 74),Z4945,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1499 u125 125),Z5752,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2429,Z7301,Z2429,Z2429⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3808,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z910,Z5318,Z910,Z910⟩,⟨(R u36 Z1824 36),Z6717,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2661,Z7537,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4455 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,Z5427,Z1079,Z1079⟩,⟨(R u71 Z2012 71),Z6863,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2876,Z7706,Z2876,Z2876⟩⟩,⟨⟨Z535,(R (R Z4834 u32 32) u96 96),Z535,Z535⟩,⟨(R u30 Z1293 30),(R (R Z5617 u32 32) u96 96),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R Z2240 u108 108),Z7036,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7821,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4989 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1591,Z5778,Z1591,Z1591⟩,⟨Z2451,Z7368,Z2451,Z2451⟩,Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z998 84),(R (R Z5348 u32 32) u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1879,(R Z6769 u28 28),Z1879,Z1879⟩,⟨Z2693,(R Z7592 u28 28),Z2693,Z2693⟩⟩,⟨⟨(R u71 Z369 71),Z4594,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1129,Z5480,Z1129,Z1129⟩,⟨(R u36 Z2041 36),Z6905,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2914,(R Z7741 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z578,Z4868,Z578,Z578⟩,⟨Z1374,(R (R Z5633 u32 32) u96 96),Z1374,Z1374⟩,⟨(R u44 (R u36 Z2257 36) 44),Z7221,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨Z788,Z5203,Z788,Z788⟩,⟨(R u65 Z1695 65),Z5797,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z7438,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3548⟩⟩,⟨⟨⟨Z271,(R (R Z3999 u32 32) u96 96),Z271,Z271⟩,⟨(R u84 Z1014 84),Z5380,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1923 u69 69),Z6795,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2761,Z7630,Z2761,Z2761⟩⟩,⟨⟨(R u74 Z470 74),Z4741,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u71 Z1172 71),Z5532,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R Z6961 u28 28),Z2083,Z2083⟩,⟨(R u121 Z2962 121),(R Z7761 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z632,Z4890,Z632,Z632⟩,⟨Z1436,(R (R Z5649 u32 32) u96 96),Z1436,Z1436⟩,⟨(R (R Z2342 u110 110) u125 125),Z7262,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3335⟩,⟨⟨(R u1 Z830 1),(R (R Z5241 u32 32) u96 96),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1755,Z5823,Z1755,Z1755⟩,⟨(R (R Z2586 u54 54) u58 58),Z7462,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,Z5293,Z895,Z895⟩,⟨Z1805,Z5859,Z1805,Z1805⟩,⟨Z2645,Z7506,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4427 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1058,Z5405,Z1058,Z1058⟩,⟨(R u7 Z1981 7),Z6848,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2857,Z7677,Z2857,Z2857⟩⟩,⟨⟨Z493,Z4811,Z493,Z493⟩,⟨(R u57 Z1248 57),(R (R Z5605 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2194 44),Z7001,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u121 Z3058 121),Z7789,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4953 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5758,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2434,Z7326,Z2434,Z2434⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),(R (R Z5327 u32 32) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z1828 36),Z6725,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2665,Z7550,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4462 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u30 Z1087 30),(R (R Z5435 u32 32) u96 96),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2019 71),Z6868,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2885,Z7718,Z2885,Z2885⟩⟩,⟨⟨Z543,Z4850,Z543,Z543⟩,⟨(R u74 Z1328 74),(R (R Z5621 u32 32) u96 96),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u44 Z2245 44),Z7182,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u128 Z3242 128),Z7830,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u71 Z746 71),Z5019,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1597,Z5782,Z1597,Z1597⟩,⟨(R u44 Z2459 44),Z7381,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3500⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3864,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1002 84),Z5363,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1900,Z6773,Z1900,Z1900⟩,⟨(R u84 Z2701 84),Z7597,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u1 Z398 1),Z4619,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),Z5508,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2054,(R Z6922 u28 28),Z2054,Z2054⟩,⟨(R u128 Z2924 128),(R Z7746 u28 28),(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u74 Z586 74),Z4873,(R u74 Z586 74),(R u74 Z586 74)⟩,⟨Z1389,(R (R Z5637 u32 32) u96 96),Z1389,Z1389⟩,⟨(R u44 Z2261 44),(R Z7238 u28 28),(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z799,(R (R Z5209 u32 32) u96 96),Z799,Z799⟩,⟨(R u65 Z1703 65),Z5801,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),(R Z7444 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3566⟩⟩,⟨⟨⟨Z289,Z4046,Z289,Z289⟩,⟨(R u84 Z1018 84),Z5384,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1931,Z6811,Z1931,Z1931⟩,⟨(R (R Z2770 u118 118) u125 125),Z7636,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u74 Z477 74),(R (R Z4771 u32 32) u96 96),(R u74 Z477 74),(R u74 Z477 74)⟩,⟨Z1198,Z5549,Z1198,Z1198⟩,⟨(R u121 Z2112 121),Z6975,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3020 57),(R Z7768 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z644,Z4896,Z644,Z644⟩,⟨(R u30 Z1455 30),Z5714,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2401,Z7273,Z2401,Z2401⟩,Z3353⟩,⟨⟨(R u65 Z847 65),(R (R Z5245 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1759 u100 100),Z5836,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7469,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3713,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),Z5265,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1764 u100 100),Z5844,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2613,Z7477,Z2613,Z2613⟩⟩,⟨⟨(R Z294 u69 69),Z4114,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1023,Z5391,Z1023,Z1023⟩,⟨(R (R Z1950 u46 46) u54 54),Z6832,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2830,(R Z7650 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u74 Z482 74),Z4782,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u84 Z1209 84),Z5578,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2123 121),Z6983,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3031 57),Z7775,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4924 u32 32) u96 96),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1485,Z5738,Z1485,Z1485⟩,⟨Z2409,Z7280,Z2409,Z2409⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3786,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z903 84),Z5304,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1816 u100 100),Z5865,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2652,Z7520,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4435 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1072 u69 69),Z5410,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1992 7),Z6854,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2866,(R Z7692 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z519,Z4823,Z519,Z519⟩,⟨(R u121 Z1274 121),(R (R Z5610 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2230,Z7017,Z2230,Z2230⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7801,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4982 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1566,Z5771,Z1566,Z1566⟩,⟨Z2441,(R Z7354 u28 28),Z2441,Z2441⟩,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z947 84),(R (R Z5341 u32 32) u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6757,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2671,Z7572,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z362 71),Z4527,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1108,Z5462,Z1108,Z1108⟩,⟨Z2030,Z6875,Z2030,Z2030⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7733 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u44 Z553 44),Z4859,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1360,(R (R Z5626 u32 32) u96 96),Z1360,Z1360⟩,⟨(R u44 (R u36 Z2250 36) 44),Z7200,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u128 Z3247 128),Z7836,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z758,Z5042,Z758,Z758⟩,⟨(R Z1604 u96 96),Z5787,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2489,Z7390,Z2489,Z2489⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1007 84),Z5373,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1909,Z6785,Z1909,Z1909⟩,⟨Z2719,Z7606,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z424 65),Z4663,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1158 71),(R (R Z5514 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2072,Z6931,Z2072,Z2072⟩,⟨(R u57 Z2945 57),(R Z7752 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z621,Z4881,Z621,Z621⟩,⟨(R u84 Z1422 84),(R (R Z5642 u32 32) u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7251 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3320⟩,⟨⟨(R Z809 u96 96),Z5233,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u36 Z1723 36),Z5814,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u121 Z2551 121),(R Z7450 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z885 u20 20),Z5277,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1773 36),Z5852,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2632,Z7482,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4262 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1047,Z5396,Z1047,Z1047⟩,⟨Z1963,(R Z6840 u28 28),Z1963,Z1963⟩,⟨Z2842,Z7658,Z2842,Z2842⟩⟩,⟨⟨(R u74 Z486 74),Z4790,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u84 Z1221 84),Z5586,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2131,(R Z6992 u28 28),Z2131,Z2131⟩,⟨(R u121 Z3045 121),Z7780,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u30 Z660 30),Z4936,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5744,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2423,Z7292,Z2423,Z2423⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3803,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z907,Z5312,Z907,Z907⟩,⟨(R u36 Z1821 36),Z5869,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2658,(R Z7528 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z334,(R (R Z4443 u32 32) u96 96),Z334,Z334⟩,⟨Z1076,Z5415,Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z6858,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2873,Z7699,Z2873,Z2873⟩⟩,⟨⟨Z526,(R (R Z4830 u32 32) u96 96),Z526,Z526⟩,⟨(R u121 Z1280 121),(R (R Z5614 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2237 u108 108),Z7025,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7810,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4986 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1577 u32 32),Z5775,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2448,(R Z7359 u28 28),Z2448,Z2448⟩,Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3841,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,(R (R Z5345 u32 32) u96 96),Z958,Z958⟩,⟨(R u36 Z1837 36),Z6762,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u36 Z2678 36),(R Z7589 u28 28),(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u71 Z366 71),Z4562,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5475,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u36 Z2035 36),Z6883,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2911,(R Z7738 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u74 Z574 74),Z4865,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1370,(R (R Z5630 u32 32) u96 96),Z1370,Z1370⟩,⟨(R u44 Z2254 44),Z7209,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3257,Z7848,Z3257,Z3257⟩⟩,⟨⟨(R Z782 u32 32),Z5193,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u65 Z1689 65),Z5793,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z7417,Z2507,Z2507⟩,Z3524⟩⟩,⟨⟨⟨Z268,Z3885,Z268,Z268⟩,⟨(R u84 Z1011 84),Z5377,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1920 u69 69),Z6790,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7618,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z4719,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1167 71),(R (R Z5518 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2080,Z6952,Z2080,Z2080⟩,⟨(R u121 Z2956 121),(R Z7757 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z628,Z4886,Z628,Z628⟩,⟨Z1430,(R (R Z5646 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2334,(R Z7256 u28 28),Z2334,Z2334⟩,Z3326⟩,⟨⟨(R u1 Z817 1),(R (R Z5238 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,Z5818,Z1743,Z1743⟩,⟨(R (R Z2581 u54 54) u58 58),Z7458,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z891 84),Z5282,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1782,Z5856,Z1782,Z1782⟩,⟨Z2642,Z7495,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z317 7),Z4306,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1053,Z5402,Z1053,Z1053⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6845 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2853,Z7673,Z2853,Z2853⟩⟩,⟨⟨(R u74 Z490 74),Z4798,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨Z1235,(R (R Z5601 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2189,(R Z6996 u28 28),Z2189,Z2189⟩,⟨(R u121 Z3055 121),Z7785,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u74 Z689 74),Z4947,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5754,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2431,Z7302,Z2431,Z2431⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z915,Z5320,Z915,Z915⟩,⟨(R u36 Z1825 36),Z6719,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2662,Z7538,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4458 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u30 Z1081 30),(R (R Z5432 u32 32) u96 96),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2013 71),Z6864,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2877,Z7712,Z2877,Z2877⟩⟩,⟨⟨Z538,(R (R Z4835 u32 32) u96 96),Z538,Z538⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R Z5618 u32 32) u96 96),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨Z2241,Z7173,Z2241,Z2241⟩,⟨(R (R Z3233 u61 61) u64 64),Z7824,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4990 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1592,Z5779,Z1592,Z1592⟩,⟨Z2452,Z7372,Z2452,Z2452⟩,Z3489⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨(R u84 Z999 84),(R (R Z5349 u32 32) u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1895,Z6770,Z1895,Z1895⟩,⟨Z2694,(R Z7594 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z370 71),Z4607,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),Z5492,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2042 36),Z6906,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u128 Z2921 128),(R Z7742 u28 28),(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨Z580,Z4869,Z580,Z580⟩,⟨Z1381,(R (R Z5634 u32 32) u96 96),Z1381,Z1381⟩,⟨(R u44 Z2258 44),Z7226,(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨Z791,Z5206,Z791,Z791⟩,⟨(R u65 Z1698 65),Z5798,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),Z7439,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3550⟩⟩,⟨⟨⟨Z286,Z4014,Z286,Z286⟩,⟨(R u84 Z1015 84),Z5381,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1924,Z6799,Z1924,Z1924⟩,⟨(R (R Z2766 u118 118) u125 125),Z7631,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u74 Z472 74),Z4742,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u71 Z1174 71),Z5539,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z6965,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),(R Z7762 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z635,Z4891,Z635,Z635⟩,⟨(R u84 Z1440 84),(R (R Z5650 u32 32) u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7265,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3339⟩,⟨⟨(R u65 Z840 65),(R (R Z5242 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,Z5824,Z1756,Z1756⟩,⟨Z2589,Z7463,Z2589,Z2589⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3778,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z5296,Z897,Z897⟩,⟨Z1808,Z5860,Z1808,Z1808⟩,⟨Z2646,Z7510,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4429 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1060,Z5406,Z1060,Z1060⟩,⟨(R u7 Z1984 7),Z6849,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2862,Z7679,Z2862,Z2862⟩⟩,⟨⟨Z503,(R (R Z4813 u32 32) u96 96),Z503,Z503⟩,⟨(R u121 Z1265 121),(R (R Z5606 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 Z2196 44),Z7003,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u121 Z3059 121),Z7790,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4966 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5759,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2437,Z7327,Z2437,Z2437⟩,Z3427⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3826,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z942 u20 20),Z5330,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6726,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2666,Z7552,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4463 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1088,(R (R Z5436 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u71 Z2021 71),Z6869,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2888,Z7720,Z2888,Z2888⟩⟩,⟨⟨Z544,Z4852,Z544,Z544⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5622 u32 32) u96 96),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u44 Z2246 44),(R Z7192 u28 28),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u128 Z3243 128),Z7831,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u71 Z748 71),Z5020,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1600 u96 96),Z5783,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u44 Z2461 44),Z7383,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3501⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3866,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1003 84),Z5365,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1902,Z6774,Z1902,Z1902⟩,⟨(R u84 Z2705 84),Z7598,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4623,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u7 Z1141 7),(R (R Z5510 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,Z6923,Z2058,Z2058⟩,⟨(R Z2927 u118 118),(R Z7747 u28 28),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z589,Z4874,Z589,Z589⟩,⟨Z1390,(R (R Z5638 u32 32) u96 96),Z1390,Z1390⟩,⟨(R u44 (R u36 Z2262 36) 44),Z7241,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,(R u128 (R Z3315 u96 96) 128)⟩,⟨⟨Z802,Z5213,Z802,Z802⟩,⟨(R u65 Z1704 65),Z5805,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),(R Z7445 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3568⟩⟩,⟨⟨⟨Z290,(R (R Z4070 u32 32) u96 96),Z290,Z290⟩,⟨(R u84 Z1019 84),Z5387,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1937,Z6812,Z1937,Z1937⟩,⟨(R Z2771 u125 125),Z7637,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u74 Z478 74),Z4774,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5569,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 Z2115 121),Z6976,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),Z7769,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z646 u69 69),Z4897,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1458,Z5715,Z1458,Z1458⟩,⟨Z2402,Z7275,Z2402,Z2402⟩,Z3355⟩,⟨⟨(R u65 Z849 65),(R (R Z5246 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1760 u100 100),Z5837,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7471,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,Z5266,Z859,Z859⟩,⟨(R u36 Z1766 36),Z5846,(R u36 Z1766 36),(R u36 Z1766 36)⟩,⟨Z2619,Z7478,Z2619,Z2619⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4202 u32 32) u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1032,Z5393,Z1032,Z1032⟩,⟨Z1951,Z6833,Z1951,Z1951⟩,⟨Z2831,(R Z7651 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u74 Z483 74),Z4783,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1212,Z5579,Z1212,Z1212⟩,⟨(R u121 Z2125 121),Z6985,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),Z7776,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z652,Z4927,Z652,Z652⟩,⟨Z1487,Z5739,Z1487,Z1487⟩,⟨Z2412,Z7281,Z2412,Z2412⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3787,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z904 84),Z5305,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1817,Z5866,Z1817,Z1817⟩,⟨Z2655,(R Z7524 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4439 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1073 u69 69),Z5412,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1993 7),Z6855,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2868,(R Z7694 u28 28),Z2868,Z2868⟩⟩,⟨⟨Z522,(R (R Z4827 u32 32) u96 96),Z522,Z522⟩,⟨(R u121 Z1276 121),(R (R Z5611 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2232,Z7020,Z2232,Z2232⟩,⟨(R u128 Z3102 128),Z7803,(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4983 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1571,Z5772,Z1571,Z1571⟩,⟨Z2443,(R Z7355 u28 28),Z2443,Z2443⟩,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z948 84),(R (R Z5342 u32 32) u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u36 Z1834 36),Z6758,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2672 36),(R Z7578 u28 28),(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u71 Z363 71),Z4539,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1114,Z5466,Z1114,Z1114⟩,⟨(R u36 Z2031 36),Z6876,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7734 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u44 Z555 44),Z4861,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R Z1363 u28 28),(R (R Z5627 u32 32) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z7203,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3254,Z7841,Z3254,Z3254⟩⟩,⟨⟨Z771,Z5045,Z771,Z771⟩,⟨Z1605,Z5788,Z1605,Z1605⟩,⟨(R u128 Z2490 128),Z7391,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3882,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1008 84),Z5374,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1911,Z6786,Z1911,Z1911⟩,⟨Z2735,Z7612,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z427 65),Z4666,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1161 71),(R (R Z5515 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2077 u100 100),Z6934,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2946 57),(R Z7753 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z623,Z4882,Z623,Z623⟩,⟨Z1424,(R (R Z5643 u32 32) u96 96),Z1424,Z1424⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7252 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3321⟩,⟨⟨(R Z810 u96 96),Z5234,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u36 Z1724 36),Z5815,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2556,(R Z7451 u28 28),Z2556,Z2556⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z886 u20 20),Z5278,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1776,Z5853,Z1776,Z1776⟩,⟨Z2634,Z7486,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4263 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1049,Z5399,Z1049,Z1049⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6841 u28 28),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2848,Z7659,Z2848,Z2848⟩⟩,⟨⟨(R u74 Z487 74),Z4792,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨Z1224,(R (R Z5598 u32 32) u96 96),Z1224,Z1224⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z6993 u28 28),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z7781,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u74 Z679 74),(R (R Z4939 u32 32) u96 96),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5745,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2426,Z7298,Z2426,Z2426⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3805,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z908,Z5313,Z908,Z908⟩,⟨(R u36 Z1822 36),Z5871,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2659,Z7531,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4447 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1077,Z5416,Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z6860,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2874,Z7703,Z2874,Z2874⟩⟩,⟨⟨Z529,(R (R Z4831 u32 32) u96 96),Z529,Z529⟩,⟨Z1282,(R (R Z5615 u32 32) u96 96),Z1282,Z1282⟩,⟨(R Z2238 u108 108),Z7026,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3211,Z7815,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4987 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1579,Z5776,Z1579,Z1579⟩,⟨Z2449,Z7364,Z2449,Z2449⟩,Z3471⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,(R (R Z5346 u32 32) u96 96),Z969,Z969⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6763,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u36 Z2680 36),(R Z7590 u28 28),(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u71 Z367 71),Z4582,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5478,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u36 Z2036 36),Z6901,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u128 Z2912 128),(R Z7739 u28 28),(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u74 Z575 74),Z4866,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1372,(R (R Z5631 u32 32) u96 96),Z1372,Z1372⟩,⟨(R u44 Z2255 44),(R Z7217 u28 28),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3263 u125 125),Z7852,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z5195 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1692 65),Z5794,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z7421,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3545⟩⟩,⟨⟨⟨Z269,(R (R Z3923 u32 32) u96 96),Z269,Z269⟩,⟨(R u84 Z1012 84),Z5378,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1921 u69 69),Z6791,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7620,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u74 Z467 74),Z4727,(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R u71 Z1169 71),(R (R Z5519 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2081 u100 100),Z6953,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2957 121),(R Z7758 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z629,Z4887,Z629,Z629⟩,⟨(R u84 Z1434 84),(R (R Z5647 u32 32) u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2336,Z7258,Z2336,Z2336⟩,Z3328⟩,⟨⟨(R u1 Z823 1),(R (R Z5239 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,Z5820,Z1744,Z1744⟩,⟨(R (R Z2582 u54 54) u58 58),Z7459,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z892 84),Z5283,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1802,Z5857,Z1802,Z1802⟩,⟨Z2643,Z7503,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4319 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1054,Z5403,Z1054,Z1054⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6846 u28 28),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2854,Z7675,Z2854,Z2854⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4800 u32 32) u96 96),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u57 Z1239 57),(R (R Z5602 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2190 44),(R Z6999 u28 28),(R u44 Z2190 44),(R u44 Z2190 44)⟩,⟨(R u121 Z3056 121),Z7786,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4950,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5755,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2432,Z7314,Z2432,Z2432⟩,Z3422⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3823,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z917,Z5325,Z917,Z917⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6720,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2663,Z7540,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4459 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1082,(R (R Z5433 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z6866,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2878,Z7713,Z2878,Z2878⟩⟩,⟨⟨Z540,(R (R Z4836 u32 32) u96 96),Z540,Z540⟩,⟨(R u74 Z1317 74),(R (R Z5619 u32 32) u96 96),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u44 Z2243 44),(R Z7178 u28 28),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7825,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z5015,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1594,Z5780,Z1594,Z1594⟩,⟨Z2453,Z7375,Z2453,Z2453⟩,Z3491⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3861,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u84 Z1000 84),(R (R Z5350 u32 32) u96 96),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1898,Z6771,Z1898,Z1898⟩,⟨(R u84 Z2696 84),(R Z7595 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z386,Z4610,Z386,Z386⟩,⟨(R u7 Z1135 7),Z5493,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,Z6911,Z2044,Z2044⟩,⟨(R u128 Z2922 128),(R Z7743 u28 28),(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R u74 Z583 74),Z4870,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1387,(R (R Z5635 u32 32) u96 96),Z1387,Z1387⟩,⟨(R u44 (R u36 Z2259 36) 44),Z7227,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨Z795,Z5207,Z795,Z795⟩,⟨(R u65 Z1700 65),Z5799,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2538 121),Z7442,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3563⟩⟩,⟨⟨⟨Z287,Z4022,Z287,Z287⟩,⟨(R u84 Z1016 84),Z5382,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1925,Z6800,Z1925,Z1925⟩,⟨(R (R Z2767 u118 118) u125 125),Z7632,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u74 Z473 74),Z4744,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u71 Z1175 71),Z5542,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),(R Z6972 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7766 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z637,Z4892,Z637,Z637⟩,⟨(R Z1443 u96 96),(R (R Z5651 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7266,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3351⟩,⟨⟨(R u65 Z843 65),(R (R Z5243 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,Z5827,Z1757,Z1757⟩,⟨Z2596,Z7466,Z2596,Z2596⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3780,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z899,Z5298,Z899,Z899⟩,⟨(R Z1813 u100 100),Z5861,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2647,Z7513,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4430 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1064,Z5407,Z1064,Z1064⟩,⟨(R u7 Z1986 7),Z6850,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2863,(R Z7688 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z514,Z4816,Z514,Z514⟩,⟨(R u121 Z1268 121),(R (R Z5607 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u44 Z2198 44),Z7007,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u121 Z3060 121),Z7796,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4972,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5760,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2438,Z7337,Z2438,Z2438⟩,Z3428⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3827,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z943,Z5333,Z943,Z943⟩,⟨(R u36 Z1830 36),Z6752,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2667,Z7555,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4466 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u30 Z1090 30),(R (R Z5437 u32 32) u96 96),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2022 71),Z6871,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2897,Z7721,Z2897,Z2897⟩⟩,⟨⟨Z545,Z4853,Z545,Z545⟩,⟨Z1341,(R (R Z5623 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u44 (R u36 Z2247 36) 44),Z7193,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u128 Z3244 128),Z7832,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u71 Z749 71),Z5022,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1601 u96 96),Z5784,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2463,Z7385,Z2463,Z2463⟩,Z3503⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3868,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1004 84),Z5366,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1903,Z6777,Z1903,Z1903⟩,⟨(R u84 Z2707 84),Z7599,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4635,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u7 Z1143 7),(R (R Z5511 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2059,Z6925,Z2059,Z2059⟩,⟨(R u57 Z2939 57),(R Z7748 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z597 u108 108),Z4875,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1391,(R (R Z5639 u32 32) u96 96),Z1391,Z1391⟩,⟨Z2295,Z7242,Z2295,Z2295⟩,Z3317⟩,⟨⟨(R Z805 u96 96),Z5221,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1706,Z5806,Z1706,Z1706⟩,⟨(R u121 Z2547 121),(R Z7446 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3572⟩⟩,⟨⟨⟨Z291,(R (R Z4071 u32 32) u96 96),Z291,Z291⟩,⟨(R u84 Z1020 84),Z5388,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6813,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2825,Z7641,Z2825,Z2825⟩⟩,⟨⟨(R u74 Z479 74),Z4775,(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R Z1205 u20 20),Z5572,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2117 121),Z6979,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z7770,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z647 u69 69),Z4899,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1461,Z5718,Z1461,Z1461⟩,⟨Z2403,Z7276,Z2403,Z2403⟩,Z3357⟩,⟨⟨(R u65 Z851 65),Z5258,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1761 u100 100),Z5838,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2610 u122 122),Z7472,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41454 ok41454)
