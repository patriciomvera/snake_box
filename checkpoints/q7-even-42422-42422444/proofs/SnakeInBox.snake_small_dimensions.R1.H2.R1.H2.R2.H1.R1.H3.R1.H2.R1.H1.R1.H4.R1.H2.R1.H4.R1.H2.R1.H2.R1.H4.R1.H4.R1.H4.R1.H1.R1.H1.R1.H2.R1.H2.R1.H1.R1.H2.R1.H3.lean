import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s28173 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100064887046198) (lf 155653) (lf 155653)) (node (lf 10805829783) (lf 1035913683048071196) (lf 10805829783) (lf 10805829783)) (node (lf 56630687899719) (lf 126451354222656) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857655943338) (lf 1044949472826228758) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1138699) (lf 1053959969609433174) (lf 1138699) (lf 1138699)) (node (lf 1035923583015338118) (lf 126450683084840) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114362968260804) (lf 1026937269984690260) (lf 114362968260804) (lf 114362968260804)) (node (lf 3383707) (lf 108862389141536) (lf 3383707) (lf 3383707))) (node (node (lf 14027071633) (lf 819738703118647320) (lf 14027071633) (lf 14027071633)) (node (lf 8781505959783715651750) (lf 8634103141776224976940) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 117112082825364) (lf 7305658325498614562824) (lf 117112082825364) (lf 117112082825364)) (node (lf 3227973) (lf 127555698294832) (lf 3227973) (lf 3227973))) (node (node (lf 1261025489527685140) (lf 8043555121041219354652) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 104466155389082) (lf 7822338323837052616762) (lf 104466155389082) (lf 104466155389082)) (node (lf 15369789603) (lf 82473304375316) (lf 15369789603) (lf 15369789603)) (node (lf 702645114081869848) (lf 114362765934666) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 1597575) (lf 112159246352448) (lf 1597575) (lf 1597575)) (node (lf 53330676293657) (lf 100059853537320) (lf 53330676293657) (lf 53330676293657)) (node (lf 1646665) (lf 954873080219074632) (lf 1646665) (lf 1646665)) (node (lf 202317723713616) (lf 8191120065332397817882) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 95118293082253) (lf 128652189450336) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204361732267) (lf 8633895976193365557292) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448523) (lf 117655798153302) (lf 14027448523) (lf 14027448523)) (node (lf 3326223) (lf 7305676355290286866468) (lf 3326223) (lf 3326223))) (node (node (lf 14161240211) (lf 7527172385566955733016) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 1035927976698970166) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568553853078) (lf 1044946173351772168) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3391829) (lf 1044957171152568368) (lf 3391829) (lf 3391829))) (node (node (lf 1269787) (lf 7822257242551085383708) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 981886979791339578) (lf 35738356162593) (lf 35738356162593)) (node (lf 127558718603428) (lf 12349243412) (lf 127558718603428) (lf 127558718603428)) (lf 83572212629528))) (node (node (node (lf 9463472261) (lf 963880280480464968) (lf 9463472261) (lf 9463472261)) (node (lf 12013838499) (lf 102262634922024) (lf 12013838499) (lf 12013838499)) (node (lf 8560226109437932765320) (lf 109959216758856) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986798679) (lf 8781541976481743814682) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 7822122132363240767512) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 1053936877918748716) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 125352379449440) (lf 62128917192777) (lf 62128917192777)) (node (lf 3211553) (lf 7305703377987562766374) (lf 3211553) (lf 3211553))) (node (node (lf 14295441557) (lf 954846691940007960) (lf 14295441557) (lf 14295441557)) (node (lf 11946721428) (lf 954863183003811894) (lf 11946721428) (lf 11946721428)) (node (lf 745549) (lf 7010456379322219577356) (lf 745549) (lf 745549)) (node (lf 3441003) (lf 7453376422963449479230) (lf 3441003) (lf 3441003))) (node (node (lf 8043618172539944263818) (lf 7527172387765978988572) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161600707) (lf 1026930672914726976) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 7010483406417541988374) (lf 128108608413863) (lf 128108608413863)) (lf 1035913683047514123))) (node (node (node (lf 1122439) (lf 1026932874555457612) (lf 1122439) (lf 1122439)) (node (lf 15369281699) (lf 112156629106728) (lf 15369281699) (lf 15369281699)) (node (lf 8043708269824413548682) (lf 981896877006602316) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958111) (lf 93469226123296) (lf 1958111) (lf 1958111))) (node (node (lf 3288473613) (lf 774702703086764056) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 8486457131592242069548) (lf 4228259887) (lf 4228259887)) (node (lf 14430150867) (lf 6124994647185017716744) (lf 14430150867) (lf 14430150867)) (node (lf 3391789) (lf 104465013653546) (lf 3391789) (lf 3391789))) (node (node (lf 100615985504407) (lf 819740897712603164) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322663) (lf 100063075106870) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967038159) (lf 828759097855049740) (lf 14967038159) (lf 14967038159)) (node (lf 3449251) (lf 1044949475913236548) (lf 3449251) (lf 3449251))) (node (node (lf 87971467575444) (lf 918820093944234012) (lf 87971467575444) (lf 87971467575444)) (node (lf 117111747322053) (lf 116555749425216) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638249700) (lf 1044931880639922198) (lf 15638249700) (lf 15638249700)) (lf 9060679720)))) (node (node (node (node (lf 548875) (lf 100064887242806) (lf 548875) (lf 548875)) (node (lf 12819095707) (lf 8634103132980131954716) (lf 12819095707) (lf 12819095707)) (node (lf 118210990497987) (lf 7822338331533634011208) (lf 118210990497987) (lf 118210990497987)) (node (lf 62129856929895) (lf 1071984264730230806) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 614411) (lf 119856096346202) (lf 614411) (lf 614411)) (node (lf 22542605918217) (lf 1053967664244621352) (lf 22542605918217) (lf 22542605918217)) (node (lf 114362968211596) (lf 116556286394452) (lf 114362968211596) (lf 114362968211596)) (node (lf 3293449) (lf 111061412429856) (lf 3293449) (lf 3293449))) (node (node (lf 1543675923) (lf 8633913979596758794264) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672361) (lf 1053936878321745964) (lf 62125695672361) (lf 62125695672361)) (node (lf 47834326425623) (lf 1044928581165465608) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260743) (lf 107763951239216) (lf 3260743) (lf 3260743))) (node (node (lf 88520954929289) (lf 774704905868115996) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356244527) (lf 8633995063081749282874) (lf 35738356244527) (lf 35738356244527)) (node (lf 15772442819) (lf 6493974571253223391252) (lf 15772442819) (lf 15772442819)) (node (lf 819738704125280280) (lf 15570911306) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 1335443) (lf 9060483136) (lf 1335443) (lf 1335443)) (node (lf 88521357631641) (lf 1035927976698888232) (lf 88521357631641) (lf 88521357631641)) (node (lf 44535120437257) (lf 8412697192288196706376) (lf 44535120437257) (lf 44535120437257)) (node (lf 1666396739890462770) (lf 96767358402586) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112710479093893) (lf 1035953265466703883) (lf 112710479093893) (lf 112710479093893)) (node (lf 129204361715875) (lf 7527109346167288709164) (lf 129204361715875) (lf 129204361715875)) (node (lf 13893198023) (lf 119854284406874) (lf 13893198023) (lf 13893198023)) (node (lf 3162391) (lf 7305703376888051138596) (lf 3162391) (lf 3162391))) (node (node (lf 83418980732527781374738436) (lf 8486403077401597247512) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466515) (lf 7822320307239519846454) (lf 1466515) (lf 1466515)) (node (lf 52232909840411) (lf 15570370568) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 936857586492899398) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897410068490) (lf 8633913981795782049820) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1441187619047604256) (lf 1053944574500405306) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029808136231) (lf 107762072190996) (lf 61029808136231) (lf 61029808136231)) (lf 83571944390680))) (node (node (node (lf 10000375941) (lf 109957605818379) (lf 10000375941) (lf 10000375941)) (node (lf 15235080355) (lf 6442975272) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 8486457149184428113996) (lf 1663051) (lf 1663051)) (node (lf 2023639) (lf 122056126218266) (lf 2023639) (lf 2023639))) (node (node (lf 1433739) (lf 8633778871607937433624) (lf 1433739) (lf 1433739)) (node (lf 97318390292645) (lf 900814489917128748) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461298454544) (lf 128650914381920) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3309861) (lf 127555698212902) (lf 3309861) (lf 3309861))) (node (node (lf 14295408773) (lf 1026904284635856920) (lf 14295408773) (lf 14295408773)) (node (lf 34638307581975) (lf 954863184614424630) (lf 34638307581975) (lf 34638307581975)) (node (lf 794653) (lf 84671790792716) (lf 794653) (lf 794653)) (node (lf 3309935) (lf 114361960628286) (lf 3309935) (lf 3309935))) (node (node (lf 18143888236565) (lf 900805693824106524) (lf 18143888236565) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 981896874993221696) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941383) (lf 1044923084546768918) (lf 135805726941383) (lf 135805726941383)) (lf 94567060045864))) (node (node (node (lf 1122313) (lf 112159515148364) (lf 1122313) (lf 1122313)) (node (lf 15369281669) (lf 981901273039798312) (lf 15369281669) (lf 15369281669)) (node (lf 8634058124478159274122) (lf 112157703012428) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577847487) (lf 96767761055776) (lf 16577847487) (lf 16577847487))) (node (node (lf 5435957257) (lf 8633850929201975492632) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 8412679162496524402732) (lf 7449468971) (lf 7449468971)) (node (lf 14698602707) (lf 5903651732698609958920) (lf 14698602707) (lf 14698602707)) (node (lf 3359031) (lf 7674737340853250474026) (lf 3359031) (lf 3359031))) (node (node (lf 118209782145171) (lf 954848888546983964) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 1053942375879884854) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332689952801) (lf 12349177868) (lf 53332689952801) (lf 53332689952801)) (node (lf 3187075) (lf 7674755370644922777670) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 8486457122796149047324) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 119853210615872) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638233288) (lf 104463671476246) (lf 15638233288) (lf 15638233288)) (lf 900814492534374444)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954865384644313146) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966841503) (lf 819749693805658152) (lf 14966841503) (lf 14966841503)) (node (lf 127008023060679) (lf 918844283200045128) (lf 127008023060679) (lf 127008023060679)) (node (lf 13503516619794991923246) (lf 87971265249306) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1663115) (lf 119856096542810) (lf 1663115) (lf 1663115)) (node (lf 1333091880732491784) (lf 128650914381864) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6376005711) (lf 8634112170965712289876) (lf 6376005711) (lf 6376005711)) (node (lf 3260685) (lf 122056528871456) (lf 3260685) (lf 3260685))) (node (node (lf 10134659219) (lf 918817891968090136) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446929) (lf 8412553067204515938358) (lf 62126769446929) (lf 62126769446929)) (node (lf 12618104419007622332438) (lf 12349145096) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195211) (lf 108863462883376) (lf 3195211) (lf 3195211))) (node (node (lf 101715631349909) (lf 7822239228152575868956) (lf 101715631349909) (lf 101715631349909)) (node (lf 96111964126363120197550110) (lf 954865382027067450) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 195719848542276) (lf 87970862596116) (lf 195719848542276) (lf 195719848542276)) (node (lf 900803497418096664) (lf 130855843250256) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 872488965) (lf 126450682822667) (lf 872488965) (lf 872488965)) (node (lf 88521290514576) (lf 102258876825640) (lf 88521290514576) (lf 88521290514576)) (node (lf 128107132035271) (lf 1053952271081799752) (lf 128107132035271) (lf 128107132035271)) (node (lf 1859795) (lf 12349292570) (lf 1859795) (lf 1859795))) (node (node (lf 7526974222789667537028) (lf 128652189565034) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633859947400709554314) (lf 837764096207568940) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714439) (lf 8634112174264247173210) (lf 16040714439) (lf 16040714439)) (node (lf 3293463) (lf 127555698196516) (lf 3293463) (lf 3293463))) (node (node (lf 117108257235091) (lf 8486421091800106762264) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824099) (lf 8633977046484216512566) (lf 12550824099) (lf 12550824099)) (node (lf 120410684874907) (lf 81373255860236) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391845) (lf 13960151120) (lf 3391845) (lf 3391845))) (node (node (lf 102814874558611) (lf 954848888547180572) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033730115) (lf 1026922977138868282) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777123) (lf 15570468884) (lf 131407277777123) (lf 131407277777123)) (lf 85771235622940))) (node (node (node (lf 13221666949) (lf 1053952273296474184) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 7516717096) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 8043744298613848326220) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577650871) (lf 6493992592248802672672) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695879) (lf 83567179005976) (lf 1695879) (lf 1695879)) (node (lf 792728653582860428) (lf 900814491527741484) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912791199888) (lf 125352379547748) (lf 114912791199888) (lf 114912791199888)) (node (lf 3309863) (lf 114360350015526) (lf 3309863) (lf 3309863))) (node (node (lf 47830836387863) (lf 83570937561112) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957927) (lf 8634040096878999814198) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839366270349736509468) (lf 7453205258689818394636) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3457393) (lf 7674737355146901635140) (lf 3457393) (lf 3457393))) (node (node (lf 18143888187405) (lf 900805694897848348) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681079912863791333380) (lf 112157702848576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 91269531746326) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 112159246352424))) (node (node (node (lf 79791760605864921497911300) (lf 1035944471588290644) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239724216359) (lf 116555749425192) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921869) (lf 963886874932985940) (lf 44535388921869) (lf 44535388921869)) (node (lf 3187075) (lf 7305766425083811184672) (lf 3187075) (lf 3187075))) (node (node (lf 9731940489) (lf 7379517368183718068248) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 8634058105779951190060) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 6493974564656153624584) (lf 14698569875) (lf 14698569875)) (node (lf 3440955) (lf 114360618450986) (lf 3440955) (lf 3440955))) (node (node (lf 7896026202252887867526) (lf 1053928081825529884) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638576050203) (lf 102262634971194) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 108861046964236) (lf 6913040483) (lf 6913040483)) (node (lf 109960223064075) (lf 8781560015069509140550) (lf 109960223064075) (lf 109960223064075))) (node (node (lf 6375612447) (lf 963856089681149980) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311429) (lf 125351037239360) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098538) (lf 1044942875756363798) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 94567329103916)))) (node (node (node (node (lf 1335429) (lf 1035930175722176523) (lf 1335429) (lf 1335429)) (node (lf 53328528777241) (lf 94564442800168) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486430125394151096454) (lf 8412670170690432434248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911055) (lf 7305658335394219212826) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000833945388945089052676) (lf 126450683084811) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 7822239236948668891180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 116556286525524) (lf 7449731147) (lf 7449731147)) (node (lf 3211535) (lf 828753601907441700) (lf 3211535) (lf 3211535))) (node (node (lf 10403111059) (lf 1035911484024553496) (lf 10403111059) (lf 10403111059)) (node (lf 97318457409680) (lf 963870381587300406) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108007568553951430) (lf 1044942874816839688) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3211601) (lf 1044949474571059248) (lf 3211601) (lf 3211601))) (node (node (lf 828750302635278484) (lf 8633895967397272535068) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12819325087) (lf 954865383100809274) (lf 12819325087) (lf 12819325087)) (node (lf 128108474425509) (lf 828759098391920660) (lf 128108474425509) (lf 128108474425509)) (node (lf 963853892201398296) (lf 15973810286) (lf 963853892201398296) (lf 963853892201398296)))) (node (node (node (lf 1409392645) (lf 9060679744) (lf 1409392645) (lf 1409392645)) (node (lf 2885984291) (lf 1026922976333217832) (lf 2885984291) (lf 2885984291)) (node (lf 128106595131529) (lf 8634103157169387765832) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023543) (lf 7674728324857902694426) (lf 2023543) (lf 2023543))) (node (node (lf 647215) (lf 6715317487938654404632) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 963864884029161516) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 119854821408858) (lf 53331750412361) (lf 53331750412361)) (node (lf 3195163) (lf 108862657576996) (lf 3195163) (lf 3195163))) (node (node (lf 10537345173) (lf 954846690329395224) (lf 10537345173) (lf 10537345173)) (node (lf 12013838485) (lf 8412634131997808754742) (lf 12013838485) (lf 12013838485)) (node (lf 120410617757850) (lf 7674521151578461880332) (lf 120410617757850) (lf 120410617757850)) (node (lf 3424615) (lf 1900728) (lf 3424615) (lf 3424615))) (node (node (lf 120409073901723) (lf 1035913683047809052) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624713411) (lf 1053944575440011322) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 7305604289999667413014) (lf 131407277777095) (lf 131407277777095)) (lf 981870490002604060))) (node (node (node (lf 73735) (lf 981896878281670732) (lf 73735) (lf 73735)) (node (lf 10773348921001831055364) (lf 1035937872303685672) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129207314784459) (lf 8412697194487219961932) (lf 129207314784459) (lf 129207314784459)) (node (lf 3080313) (lf 828753601639006240) (lf 3080313) (lf 3080313))) (node (node (lf 7600842271574581133446) (lf 1053925882802274328) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 96768634421388) (lf 7896161321232462676012) (lf 96768634421388) (lf 96768634421388)) (node (lf 5839167571) (lf 81372987424776) (lf 5839167571) (lf 5839167571)) (node (lf 3244331) (lf 7305703380186586021930) (lf 3244331) (lf 3244331))) (node (node (lf 84023517546408279848181766) (lf 1053925883205468184) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135802102669479) (lf 981884782378696758) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967070935) (lf 1044925282898968588) (lf 14967070935) (lf 14967070935)) (node (lf 3252619) (lf 8781541999571487998020) (lf 3252619) (lf 3252619))) (node (node (lf 88521223397517) (lf 918820092333621276) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907571876035) (lf 116554675683392) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870068535266164902) (lf 1044928582104989718) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 125353386082344))) (node (node (node (lf 684626317392527492) (lf 117656804655190) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88859811120682653817520134) (lf 1026940568519524392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724082885) (lf 8412697198885266473044) (lf 114912724082885) (lf 114912724082885)) (node (lf 3449251) (lf 7453367399271520305184) (lf 3449251) (lf 3449251))) (node (node (lf 10805715081) (lf 8412535036313332006936) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 1053936877919010860) (lf 12819226795) (lf 12819226795)) (node (lf 1531270608053633044) (lf 7231862342004387381256) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3440961) (lf 130853293113386) (lf 3440961) (lf 3440961))) (node (node (lf 18143619768341) (lf 774704902110019612) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414162721943142426) (lf 900822186498523194) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181492323) (lf 15570403340) (lf 7181492323) (lf 7181492323)) (node (lf 126452897726475) (lf 122059079008326) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 4228112407) (lf 8634058096983858167836) (lf 4228112407) (lf 4228112407)) (node (lf 8412634141899923931268) (lf 8053850176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407411765419) (lf 7674755344256643710998) (lf 131407411765419) (lf 131407411765419)) (lf 963870384875814966))))) (node (node (node (node (node (lf 286725) (lf 1035927978913873974) (lf 286725) (lf 286725)) (node (lf 12819112095) (lf 1053928081825988636) (lf 12819112095) (lf 12819112095)) (node (lf 98530627489893313900199942) (lf 126451891093568) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129207784521898) (lf 122055857782806) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 106507) (lf 117656804786262) (lf 106507) (lf 106507)) (node (lf 1035927981061849222) (lf 128649974775848) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 936861435992506508) (lf 1035944469373648980) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3178761) (lf 8191246169420499304480) (lf 3178761) (lf 3178761))) (node (node (lf 14027202705) (lf 7527109335172172431384) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 1026915280557473836) (lf 1450033) (lf 1450033)) (node (lf 117112082825364) (lf 91268592222216) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162439) (lf 1071957878195994672) (lf 3162439) (lf 3162439))) (node (node (lf 88520954929301) (lf 774704904257503260) (lf 88520954929301) (lf 88520954929301)) (node (lf 102816283967642) (lf 8043699252721969889338) (lf 102816283967642) (lf 102816283967642)) (node (lf 15772475619) (lf 1044917586854330388) (lf 15772475619) (lf 15772475619)) (node (lf 83571943735320) (lf 8191291228506517274698) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 1204363) (lf 116557292929088) (lf 1204363) (lf 1204363)) (node (lf 87045020344130017658339344) (lf 954863182198259752) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 44535120453701) (lf 963880277863219272) (lf 44535120453701) (lf 44535120453701)) (node (lf 202317723713584) (lf 828759098794573850) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 112710479126669) (lf 9060614240) (lf 112710479126669) (lf 112710479126669)) (node (lf 102815948431523) (lf 819749697698054188) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 1026940568519573594) (lf 14027448519) (lf 14027448519)) (node (lf 3178773) (lf 93469494558756) (lf 3178773) (lf 3178773))) (node (node (lf 7748434236364146507923) (lf 7822320290746845429784) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499315) (lf 1053942375476887606) (lf 1499315) (lf 1499315)) (node (lf 9076798001593970114710) (lf 114358336749576) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3490133) (lf 12752191550) (lf 3490133) (lf 3490133))) (node (node (lf 50031738724379) (lf 8043618171436002656284) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028272) (lf 981886981401952314) (lf 175926223028272) (lf 175926223028272)) (node (lf 125909249589412) (lf 127555698065428) (lf 125909249589412) (lf 125909249589412)) (lf 1035911486239457304))) (node (node (node (lf 10000343173) (lf 981894679258415176) (lf 10000343173) (lf 10000343173)) (node (lf 15235063971) (lf 112155286831144) (lf 15235063971) (lf 15235063971)) (node (lf 1044945627757707400) (lf 8043735291414593568844) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986798647) (lf 7674755346455666966554) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433745) (lf 702645111196188696) (lf 1433745) (lf 1433745)) (node (lf 1351106279510458404) (lf 94565516705836) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 53331750363153) (lf 126451354222688) (lf 53331750363153) (lf 53331750363153)) (node (lf 3244321) (lf 96768163708966) (lf 3244321) (lf 3244321))) (node (node (lf 10537312389) (lf 963853889584152600) (lf 10537312389) (lf 10537312389)) (node (lf 12349374612) (lf 8412670160794827784246) (lf 12349374612) (lf 12349374612)) (node (lf 745501) (lf 7305604284502109274124) (lf 745501) (lf 745501)) (node (lf 3457387) (lf 7674737351848366751806) (lf 3457387) (lf 3457387))) (node (node (lf 8043618171440365453450) (lf 7822320292945868685340) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235342531) (lf 109959216431168) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 7305631311597431685142) (lf 131407143526599) (lf 131407143526599)) (lf 1053928084040663068))) (node (node (node (lf 1237127) (lf 1035940071326973963) (lf 1237127) (lf 1237127)) (node (lf 11611185285) (lf 1026932871938015272) (lf 11611185285) (lf 11611185285)) (node (lf 8634004080183119200394) (lf 1026932871938179148) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1958079) (lf 1044928582776078368) (lf 1958079) (lf 1958079))) (node (node (lf 5435957261) (lf 7822194189957278826520) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 8634031084182186917932) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 6493929528659879837704) (lf 14698586323) (lf 14698586323)) (node (lf 3440941) (lf 107763548586026) (lf 3440941) (lf 3440941))) (node (node (lf 118208171548823) (lf 85766202261532) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651925158) (lf 8634103147273783115830) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967038111) (lf 96766418878476) (lf 14967038111) (lf 14967038111)) (node (lf 3473785) (lf 15570862148) (lf 3473785) (lf 3473785))) (node (node (lf 87971467575436) (lf 8043735265026314502172) (lf 87971467575436) (lf 87971467575436)) (node (lf 125907840344261) (lf 116556286296128) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108541542600) (lf 8781442895090918227990) (lf 128108541542600) (lf 128108541542600)) (lf 819749699509993516)))) (node (node (node (node (lf 286739) (lf 102263910039610) (lf 286739) (lf 286739)) (node (lf 14966579355) (lf 1026906484464451612) (lf 14966579355) (lf 14966579355)) (node (lf 127007083520195) (lf 918844281589432392) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129856929871) (lf 7010483408616565243930) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1155211) (lf 1026940570868416602) (lf 1155211) (lf 1155211)) (node (lf 26940786663433) (lf 1053968763756265512) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 8486529211176512684116) (lf 1695823) (lf 1695823)) (node (lf 3178765) (lf 114359947362336) (lf 3178765) (lf 3178765))) (node (node (lf 1812111379) (lf 837753101091291160) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446957) (lf 94566053969964) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 828759097586614280) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293511) (lf 1044942877501194288) (lf 3293511) (lf 3293511))) (node (node (lf 101715631349911) (lf 819740898383806492) (lf 101715631349911) (lf 101715631349911)) (node (lf 35738356211759) (lf 918836586081779770) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772442787) (lf 7010483405318030360596) (lf 15772442787) (lf 15772442787)) (node (lf 819738698689216523) (lf 130855440597066) (lf 819738698689216523) (lf 819738698689216523)))) (node (node (node (lf 1597587) (lf 9328918592) (lf 1597587) (lf 1597587)) (node (lf 88521223381137) (lf 1053942375476805672) (lf 88521223381137) (lf 88521223381137)) (node (lf 1477224663142137864) (lf 981894677446475848) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2023651) (lf 1044931880908357658) (lf 2023651) (lf 2023651))) (node (node (lf 112711552835717) (lf 1053968763756265483) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167055019) (lf 7822257251347178405932) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972619) (lf 119854821277786) (lf 14966972619) (lf 14966972619)) (node (lf 3211543) (lf 96768029491236) (lf 3211543) (lf 3211543))) (node (node (lf 10182981044251920580612) (lf 8043699234030272217112) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12550856883) (lf 7896107283534492270646) (lf 12550856883) (lf 12550856883)) (node (lf 122610245066955) (lf 130851011411976) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490145) (lf 13289062470) (lf 3490145) (lf 3490145))) (node (node (lf 87421711769747) (lf 837755300114546716) (lf 87421711769747) (lf 87421711769747)) (node (lf 175926222913568) (lf 102262098362426) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400242012121219142) (lf 108861583835156) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 774704907143184412))) (node (node (node (lf 11074117765) (lf 1026930675263766600) (lf 11074117765) (lf 11074117765)) (node (lf 12013887651) (lf 125351036977192) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 8634031101774372962380) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023607) (lf 15570518042) (lf 2023607) (lf 2023607))) (node (node (lf 1695883) (lf 774702701744554008) (lf 1695883) (lf 1695883)) (node (lf 97318390292621) (lf 8412616112101741101100) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858317001) (lf 8053981280) (lf 114912858317001) (lf 114912858317001)) (node (lf 3162407) (lf 7674737338654227218470) (lf 3162407) (lf 3162407))) (node (node (lf 7822122132367603810436) (lf 1035911484024815640) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11437512784544503578662) (lf 8043744286519220420662) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 696397) (lf 7010483400919983849484) (lf 696397) (lf 696397)) (node (lf 3342703) (lf 15570812990) (lf 3342703) (lf 3342703))) (node (node (lf 18143888236557) (lf 8412616103305648078876) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 112156629106752) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 8781370837496880168982) (lf 135805726941351) (lf 135805726941351)) (lf 94567328481320))) (node (node (node (lf 40134926082057) (lf 116557293027412) (lf 40134926082057) (lf 40134926082057)) (node (lf 1026915284114751620) (lf 116554675683368) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 112158239883340) (lf 1679437) (lf 1679437)) (node (lf 16577716415) (lf 1044931881311010848) (lf 16577716415) (lf 16577716415))) (node (node (lf 3288604689) (lf 774702706307989528) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 963864886311043116) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 84671522357256) (lf 14430134467) (lf 14430134467)) (node (lf 3522871) (lf 108863060230186) (lf 3522871) (lf 3522871))) (node (node (lf 118209782210711) (lf 981870486713860124) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 100063612108854) (lf 12416639129) (lf 12416639129)) (node (lf 6510223393) (lf 127555697999884) (lf 6510223393) (lf 6510223393)) (node (lf 3219847) (lf 111063962566726) (lf 3219847) (lf 3219847))) (node (node (lf 2214846491) (lf 8634031075386093895708) (lf 2214846491) (lf 2214846491)) (node (lf 125907571875973) (lf 1026940568519524416) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925227) (lf 1044939577221431318) (lf 1925227) (lf 1925227)) (lf 900814492802809900)))) (node (node (node (node (lf 1106053) (lf 102261024309255) (lf 1106053) (lf 1106053)) (node (lf 8191210140627843104918) (lf 918828887084204072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127008023044291) (lf 7896161336625625464904) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040943847) (lf 8191075029336124031002) (lf 16040943847) (lf 16040943847))) (node (node (lf 1155085) (lf 125353386082400) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 8053981224) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 1035944470044786772) (lf 7449747535) (lf 7449747535)) (node (lf 3293453) (lf 15570567200) (lf 3293453) (lf 3293453))) (node (node (lf 10403094675) (lf 954846689523925016) (lf 10403094675) (lf 10403094675)) (node (lf 91882494649641645491191824) (lf 837769594302578742) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122609976631495) (lf 127555697967112) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244363) (lf 1044943977012838448) (lf 3244363) (lf 3244363))) (node (node (lf 101715094446217) (lf 8043600157037493141532) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911309471) (lf 8412670162993851039802) (lf 105015911309471) (lf 105015911309471)) (node (lf 195719848542244) (lf 1044923084412551188) (lf 195719848542244) (lf 195719848542244)) (node (lf 900803497686532120) (lf 1071984268622544976) (lf 900803497686532120) (lf 900803497686532120)))) (node (node (node (lf 1409359877) (lf 128651921014848) (lf 1409359877) (lf 1409359877)) (node (lf 88521290481808) (lf 954865381221548072) (lf 88521290481808) (lf 88521290481808)) (node (lf 114912455614601) (lf 109958679756872) (lf 114912455614601) (lf 114912455614601)) (node (lf 1859763) (lf 127555698114586) (lf 1859763) (lf 1859763))) (node (node (lf 7527046280383705464964) (lf 9060679792) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913991695816810634) (lf 837764096744439852) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040845519) (lf 1035947768579670106) (lf 16040845519) (lf 16040845519)) (node (lf 3326231) (lf 7305766427282834440228) (lf 3326231) (lf 3326231))) (node (node (lf 10537312403) (lf 8633995044390051610648) (lf 10537312403) (lf 10537312403)) (node (lf 12550824083) (lf 7822338321638029361206) (lf 12550824083) (lf 12550824083)) (node (lf 122060489244874) (lf 828744804203675660) (lf 122060489244874) (lf 122060489244874)) (node (lf 3424613) (lf 127557308973136) (lf 3424613) (lf 3424613))) (node (node (lf 120407060603027) (lf 981870486714056732) (lf 120407060603027) (lf 120407060603027)) (node (lf 5570601027) (lf 1026922977675739194) (lf 5570601027) (lf 5570601027)) (node (lf 128108608643271) (lf 1071984264596013076) (lf 128108608643271) (lf 128108608643271)) (lf 900805696709787676))) (node (node (node (lf 13221798021) (lf 109960223391816) (lf 13221798021) (lf 13221798021)) (node (lf 55528357437477) (lf 8053588008) (lf 55528357437477) (lf 55528357437477)) (node (lf 129206509478091) (lf 8412679180088710447180) (lf 129206509478091) (lf 129206509478091)) (node (lf 25233924214) (lf 828752502127362080) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433759) (lf 954846689523728408) (lf 1433759) (lf 1433759)) (node (lf 96768634470564) (lf 7822338316140471222316) (lf 96768634470564) (lf 96768634470564)) (node (lf 114912791167120) (lf 126451891175526) (lf 114912791167120) (lf 114912791167120)) (node (lf 3457321) (lf 122056931524646) (lf 3457321) (lf 3457321))) (node (node (lf 47832447000599) (lf 8486529178191163850776) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 981884780768084022) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 7674566187574735667212) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 108864805060676) (lf 3482023) (lf 3482023))) (node (node (lf 2214830101) (lf 900805695434719260) (lf 2214830101) (lf 2214830101)) (node (lf 97926681115941660810297348) (lf 112158239719488) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394278) (lf 1044926383081701398) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 116557292929064))) (node (node (node (lf 84122371432581) (lf 1035944469373550603) (lf 84122371432581) (lf 84122371432581)) (node (lf 56628540153895) (lf 117654187327528) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 8412679184486756958292) (lf 42336231399437) (lf 42336231399437)) (node (lf 3195139) (lf 7674701306558673305632) (lf 3195139) (lf 3195139))) (node (node (lf 10805715085) (lf 7527091320773662916632) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 981879284820557868) (lf 11879702695) (lf 11879702695)) (node (lf 8043744303020015894674) (lf 87970057289736) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3309887) (lf 1044949474168406058) (lf 3309887) (lf 3309887))) (node (node (lf 7896026205551489900678) (lf 85769423487004) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1414164371814629418) (lf 7527172404258653405242) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181475939) (lf 8781541968785162420236) (lf 7181475939) (lf 7181475939)) (node (lf 116557292929035) (lf 114362497499206) (lf 116557292929035) (lf 116557292929035))) (node (node (lf 2080595991) (lf 981870487116922908) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 126450683084864) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630361895557480490) (lf 7674737329858134196246) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 100064886784054)))) (node (node (node (node (lf 1597573) (lf 1053944576715079738) (lf 1597573) (lf 1597573)) (node (lf 35736342732817) (lf 1035922479140667432) (lf 35736342732817) (lf 35736342732817)) (node (lf 8486466154191170060422) (lf 8486457146985404858440) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911023) (lf 828755800259641370) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017446539126980612) (lf 128649974775815) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 819749696624312364) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 981902372954128470) (lf 6375989319) (lf 6375989319)) (node (lf 3244303) (lf 7305658340891777351716) (lf 3244303) (lf 3244303))) (node (node (lf 12013723795) (lf 1053925882802470936) (lf 12013723795) (lf 12013723795)) (node (lf 11879694480) (lf 981884780365217846) (lf 11879694480) (lf 11879694480)) (node (lf 999917328870719638) (lf 108860778528776) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244369) (lf 122057602613296) (lf 3244369) (lf 3244369))) (node (node (lf 828746454143238280) (lf 819740901605031964) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819292335) (lf 954865383637680186) (lf 12819292335) (lf 12819292335)) (node (lf 125909316706469) (lf 7305703368091958116372) (lf 125909316706469) (lf 125909316706469)) (lf 981868290710913048))) (node (node (node (lf 2483134469) (lf 9329115200) (lf 2483134469) (lf 2483134469)) (node (lf 2886000675) (lf 1035930175722176552) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035209) (lf 1026930673720262728) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121147495) (lf 7453376403172240179226) (lf 8121147495) (lf 8121147495))) (node (node (lf 81605370723245044590002182) (lf 6862891440528599253016) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 981879282807078956) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 1035953265466703968) (lf 53331750395977) (lf 53331750395977)) (node (lf 3244315) (lf 114360215797796) (lf 3244315) (lf 3244315))) (node (node (lf 117108525703317) (lf 8412670144302153367576) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416491669) (lf 8633995060882726027318) (lf 12416491669) (lf 12416491669)) (node (lf 999919527894007962) (lf 82472767504396) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3457383) (lf 15973417070) (lf 3457383) (lf 3457383))) (node (node (lf 120409073868947) (lf 1053928081825726492) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161584323) (lf 102262635364410) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 1044919786011836438) (lf 131407277777063) (lf 131407277777063)) (lf 85768349646855))) (node (node (node (lf 188423) (lf 112159246516300) (lf 188423) (lf 188423)) (node (lf 10773348923200854310916) (lf 1053952271081603112) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129206509461699) (lf 8486484170782192386124) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023663) (lf 7305658338692754096160) (lf 2023663) (lf 2023663))) (node (node (lf 1187857) (lf 83570400231448) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 8043735273822407524396) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 1044916486537379848) (lf 6107603027) (lf 6107603027)) (node (lf 3260715) (lf 96768432144426) (lf 3260715) (lf 3260715))) (node (node (lf 84023517546408279781031942) (lf 1053925883742339096) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841255) (lf 1026920777310273590) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245099679) (lf 7453250294686092181516) (lf 122610245099679) (lf 122610245099679)) (node (lf 3375481) (lf 111063828348996) (lf 3375481) (lf 3375481))) (node (node (lf 86322065875085) (lf 8412634117704157593628) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289283) (lf 1026937269984591936) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 8781415873493153955862) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 126452897726504))) (node (node (node (lf 900799099506311300) (lf 1026938371845161046) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 127005875298467) (lf 1053962166686400552) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 8634058127770183745620) (lf 114912724082829) (lf 114912724082829)) (node (lf 3482023) (lf 7674728328156437577760) (lf 3482023) (lf 3482023))) (node (node (lf 11879456905) (lf 8486322012608304431128) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 94565516967980) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 90169080578056) (lf 117112149942421) (lf 117112149942421)) (node (lf 3522881) (lf 855785096081817648) (lf 3522881) (lf 3522881))) (node (node (lf 13745439023113) (lf 7379472334386467536924) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911211163) (lf 8412616119798322495546) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504023779) (lf 130851279847436) (lf 15504023779) (lf 15504023779)) (node (lf 128652189450247) (lf 15570878534) (lf 128652189450247) (lf 128652189450247))) (node (node (lf 6375596055) (lf 981870488190664732) (lf 6375596055) (lf 6375596055)) (node (lf 8412670170696942895236) (lf 1053967664244621376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 129207851638955) (lf 111060741341206) (lf 129207851638955) (lf 129207851638955)) (lf 981884783385329718))))) (node (node (node (node (node (lf 548869) (lf 1035927976698888203) (lf 548869) (lf 548869)) (node (lf 14966595743) (lf 85769423945756) (lf 14966595743) (lf 14966595743)) (node (lf 98531217785703672605851654) (lf 128650377510976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071985919098699946) (lf 15570485270) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 221195) (lf 117656804851798) (lf 221195) (lf 221195)) (node (lf 1035927981531652230) (lf 7516979240) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114362968260748) (lf 1053958868151566420) (lf 114362968260748) (lf 114362968260748)) (node (lf 3211529) (lf 8781541979780278698016) (lf 3211529) (lf 3211529))) (node (node (lf 7674638256168252833928) (lf 837753100017549336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446959) (lf 1026915281094344748) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295793812) (lf 1044926382142177288) (lf 14295793812) (lf 14295793812)) (node (lf 3211591) (lf 7305766433879904206896) (lf 3211591) (lf 3211591))) (node (node (lf 84122774184073) (lf 8412490002516081475612) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 918836585008037946) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 7010456383720266088468) (lf 15504007363) (lf 15504007363)) (node (lf 774702708119928856) (lf 1044949476315889738) (lf 774702708119928856) (lf 774702708119928856)))) (node (node (node (lf 1335435) (lf 117656804573248) (lf 1335435) (lf 1335435)) (node (lf 87046200935750735069642768) (lf 100062001020968) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 40136939708425) (lf 8412679177889687191624) (lf 40136939708425) (lf 40136939708425)) (node (lf 202317723467824) (lf 7305703371390492999706) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 112711552868493) (lf 9060679776) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204227498147) (lf 819749698234925100) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966989007) (lf 1035947767908532314) (lf 14966989007) (lf 14966989007)) (node (lf 3195157) (lf 1044928583044513828) (lf 3195157) (lf 3195157))) (node (node (lf 1220629) (lf 900803494800850968) (lf 1220629) (lf 1220629)) (node (lf 1532083) (lf 100063074844726) (lf 1532083) (lf 1532083)) (node (lf 1794139) (lf 1044949471886704648) (lf 1794139) (lf 1794139)) (node (lf 3359063) (lf 13154844740) (lf 3359063) (lf 3359063))) (node (node (lf 85231410240267290920763402) (lf 837755299040804892) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028256) (lf 1026922976333529146) (lf 175926223028256) (lf 175926223028256)) (node (lf 127558718357668) (lf 104463537258516) (lf 127558718357668) (lf 127558718357668)) (lf 1053925885017407512))) (node (node (node (lf 11074084997) (lf 109957605818375) (lf 11074084997) (lf 11074084997)) (node (lf 11476983971) (lf 116553870213160) (lf 11476983971) (lf 11476983971)) (node (lf 1044949476249747592) (lf 954875277631717452) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986667575) (lf 111061009776666) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695889) (lf 8412417942723020161048) (lf 1695889) (lf 1695889)) (node (lf 1351106279510458380) (lf 94566053576748) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 101553310987325458780586000) (lf 126451891093600) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3277089) (lf 1044931881713664038) (lf 3277089) (lf 3277089))) (node (node (lf 117108525670533) (lf 981868288093667352) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 8634031089679745056822) (lf 1499191) (lf 1499191)) (node (lf 794709) (lf 7453178237092054122508) (lf 794709) (lf 794709)) (node (lf 3162479) (lf 108864402407486) (lf 3162479) (lf 3162479))) (node (node (lf 8043618172539877081226) (lf 7896107269240841109532) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161633475) (lf 954875276826345536) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 87970996813846) (lf 131407143526567) (lf 131407143526567)) (lf 85770967580700))) (node (node (node (lf 1368199) (lf 112159246647372) (lf 1368199) (lf 1368199)) (node (lf 15369347237) (lf 1053954470104891432) (lf 15369347237) (lf 15369347237)) (node (lf 8634058124478226456714) (lf 1035940071327137868) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1827007) (lf 828759099197227040) (lf 1827007) (lf 1827007))) (node (node (lf 2214731785) (lf 774702705234247704) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 954857686519414828) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 82472499068936) (lf 14295916739) (lf 14295916739)) (node (lf 3522861) (lf 1044942877098541098) (lf 3522861) (lf 3522861))) (node (node (lf 118209782161559) (lf 900805692213231644) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 1026920778115612726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1004422578034032798) (lf 1044931879968833548) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3506553) (lf 130855037943876) (lf 3506553) (lf 3506553))) (node (node (lf 86321998758028) (lf 954848889352650780) (lf 86321998758028) (lf 86321998758028)) (node (lf 112713432342661) (lf 117654187327552) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108541542600) (lf 12349259798) (lf 128108541542600) (lf 128108541542600)) (lf 94567060209708)))) (node (node (node (node (lf 548883) (lf 900822189115768890) (lf 548883) (lf 548883)) (node (lf 12819095703) (lf 1035913683719208988) (lf 12819095703) (lf 12819095703)) (node (lf 118211393167559) (lf 8412634141893413404744) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129856929839) (lf 7305631313796454940698) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1269899) (lf 1035947767908483083) (lf 1269899) (lf 1269899)) (node (lf 26940786647049) (lf 126451891093544) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 1026937270790029396) (lf 5436465227) (lf 5436465227)) (node (lf 3195149) (lf 8191291205416773091360) (lf 3195149) (lf 3195149))) (node (node (lf 1812127763) (lf 837753101628162072) (lf 1812127763) (lf 1812127763)) (node (lf 35737416572945) (lf 7822257256844736544822) (lf 35737416572945) (lf 35737416572945)) (node (lf 65426780905495) (lf 96766150443016) (lf 65426780905495) (lf 65426780905495)) (node (lf 3342663) (lf 7453376415266868084784) (lf 3342663) (lf 3342663))) (node (node (lf 101715094462601) (lf 7379517370382741323804) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356211743) (lf 918836586618650682) (lf 35738356211743) (lf 35738356211743)) (node (lf 8634112179769926238370) (lf 7305631310497920057364) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 837753102634795032) (lf 122059750096976) (lf 837753102634795032) (lf 837753102634795032)))) (node (node (node (lf 1597603) (lf 125353386082368) (lf 1597603) (lf 1597603)) (node (lf 725166411895472272) (lf 100063074762792) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 128106595147973) (lf 981894677983346760) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023635) (lf 855785094605422618) (lf 2023635) (lf 2023635))) (node (node (lf 112711552966797) (lf 126452897874022) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167022243) (lf 8412553061706957799468) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714443) (lf 1026940569324912730) (lf 16040714443) (lf 16040714443)) (node (lf 3227927) (lf 1044931881579446308) (lf 3227927) (lf 3227927))) (node (node (lf 86321931657363) (lf 918817893310365720) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388643) (lf 900819987475267638) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066907) (lf 1071984263790706696) (lf 122610245066907) (lf 122610245066907)) (node (lf 3514795) (lf 127556637884486) (lf 3514795) (lf 3514795))) (node (node (lf 102815008792731) (lf 900805692213428252) (lf 102815008792731) (lf 102815008792731)) (node (lf 1597507) (lf 102262635233338) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219110) (lf 8781541973183208931348) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 819740903416971292))) (node (node (node (lf 13221601413) (lf 1035937874518523976) (lf 13221601413) (lf 13221601413)) (node (lf 15235113123) (lf 126450682822696) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 954875278705459276) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781975) (lf 130852219371546) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302663) (lf 819738698689347608) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 8486403088396713525292) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724066449) (lf 1053967664647323748) (lf 114912724066449) (lf 114912724066449)) (node (lf 3211559) (lf 108862791794726) (lf 3211559) (lf 3211559))) (node (node (lf 1237015) (lf 1053925882802733080) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578646) (lf 963870382258569270) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 696349) (lf 7231844329804901122060) (lf 696349) (lf 696349)) (node (lf 3408241) (lf 130854635290686) (lf 3408241) (lf 3408241))) (node (node (lf 2214830107) (lf 8486403079600620503068) (lf 2214830107) (lf 2214830107)) (node (lf 55531042054213) (lf 1035940071326974016) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 7305649325995941199894) (lf 131407143297191) (lf 131407143297191)) (lf 9060220968))) (node (node (node (lf 79790579942186610048679940) (lf 1026937272333533268) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 1026937269984591912) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 8486529206778466173004) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040845503) (lf 12349341728) (lf 16040845503) (lf 16040845503))) (node (node (lf 5436088337) (lf 774702706844860440) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 981879283209945132) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 6051252706886319079432) (lf 14430134419) (lf 14430134419)) (node (lf 3359035) (lf 1044943976610185258) (lf 3359035) (lf 3359035))) (node (node (lf 6715326495144419672198) (lf 85768349745180) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416630936) (lf 954865381221597242) (lf 12416630936) (lf 12416630936)) (node (lf 1585320401457250336) (lf 104463000387596) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3416479) (lf 8191264204709729747014) (lf 3416479) (lf 3416479))) (node (node (lf 2214846487) (lf 954848890426392604) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 1053962166686400576) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 7453367393773962166294) (lf 61030076604459) (lf 61030076604459)) (lf 954857688062918700)))) (node (node (node (node (lf 1138821) (lf 102261024309259) (lf 1138821) (lf 1138821)) (node (lf 1318945) (lf 954857684640038952) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 8043735289215570313288) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943823) (lf 8781370839695903424538) (lf 16040943823) (lf 16040943823))) (node (node (lf 42334217805837) (lf 125353654517856) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 819749694476828716) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 1053958868554301524) (lf 5302214727) (lf 5302214727)) (node (lf 3326221) (lf 1044957170078826528) (lf 3326221) (lf 3326221))) (node (node (lf 12013707411) (lf 83569326686232) (lf 12013707411) (lf 12013707411)) (node (lf 97318457409680) (lf 918834384642506806) (lf 97318457409680) (lf 97318457409680)) (node (lf 118211661586583) (lf 104462731952136) (lf 118211661586583) (lf 118211661586583)) (node (lf 3342667) (lf 111062486171696) (lf 3342667) (lf 3342667))) (node (node (lf 101715631349897) (lf 819740900531290140) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819325111) (lf 8486457139288823463994) (lf 12819325111) (lf 12819325111)) (node (lf 195719848296484) (lf 7305676346494193844244) (lf 195719848296484) (lf 195719848296484)) (node (lf 918817896196046872) (lf 15571075166) (lf 918817896196046872) (lf 918817896196046872)))) (node (node (node (lf 2483101701) (lf 128652189450304) (lf 2483101701) (lf 2483101701)) (node (lf 88521156264080) (lf 963872580610506792) (lf 88521156264080) (lf 88521156264080)) (node (lf 128106595147913) (lf 109959216627784) (lf 128106595147913) (lf 128106595147913)) (node (lf 1728691) (lf 104463939911706) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980775231620) (lf 702645107438092312) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633913990596238000266) (lf 918828887084367916) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092566125297862) (lf 1035947769116541018) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3490073) (lf 104464611000356) (lf 3490073) (lf 3490073))) (node (node (lf 117108525670547) (lf 918817894920978456) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416606373) (lf 8043699250522946633782) (lf 12416606373) (lf 12416606373)) (node (lf 122060489244826) (lf 7231799293808627335180) (lf 122060489244826) (lf 122060489244826)) (node (lf 3457381) (lf 1071971072872398928) (lf 3457381) (lf 3457381))) (node (node (lf 120409073885339) (lf 85768349941788) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033746499) (lf 1035930176930496570) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643239) (lf 5903651740395191353366) (lf 128108608643239) (lf 128108608643239)) (lf 918820095219302428))) (node (node (node (lf 7231862348606289805445) (lf 109960223457352) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528088969221) (lf 954873077803057192) (lf 55528088969221) (lf 55528088969221)) (node (lf 120410282221763) (lf 963882478497087564) (lf 120410282221763) (lf 120410282221763)) (node (lf 25233924214) (lf 90170691190816) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695903) (lf 83569326489624) (lf 1695903) (lf 1695903)) (node (lf 96768634470540) (lf 8043699245025388494892) (lf 96768634470540) (lf 96768634470540)) (node (lf 114912656949392) (lf 76974940848136) (lf 114912656949392) (lf 114912656949392)) (node (lf 3162411) (lf 15570616358) (lf 3162411) (lf 3162411))) (node (node (lf 84022336846697872777953286) (lf 1026904285978066968) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091735) (lf 8634058111277509328950) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690034775) (lf 87970325725196) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359091) (lf 8191246189211708604484) (lf 3359091) (lf 3359091))) (node (node (lf 2214830093) (lf 7822338307344378200092) (lf 2214830093) (lf 2214830093)) (node (lf 112713432342723) (lf 963886874261880896) (lf 112713432342723) (lf 112713432342723)) (node (lf 8781695141208057757862) (lf 6494019608349008805910) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 117656804573224))) (node (node (node (lf 110511187370117) (lf 116557293158484) (lf 110511187370117) (lf 110511187370117)) (node (lf 88858040197222780681601030) (lf 117655797940264) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436448837) (lf 963886876543598676) (lf 5436448837) (lf 5436448837)) (node (lf 3318163) (lf 104464342564896) (lf 3318163) (lf 3318163))) (node (node (lf 11879456909) (lf 7822239225953552613400) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 1026915279752134700) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 1044923083607244808) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 122057199960106) (lf 3350935) (lf 3350935))) (node (node (lf 7896026205551422750854) (lf 85769960357916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414164371814629402) (lf 7822320309438543102010) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6778806339) (lf 114358605185036) (lf 6778806339) (lf 6778806339)) (node (lf 117656804573195) (lf 8191291226307494019142) (lf 117656804573195) (lf 117656804573195))) (node (node (lf 4228112411) (lf 8412697168098940895260) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172896167502018) (lf 128649974775872) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407411962059) (lf 108861718052886) (lf 131407411962059) (lf 131407411962059)) (lf 900819990092513334)))) (node (node (node (node (lf 1204359) (lf 102263910498362) (lf 1204359) (lf 1204359)) (node (lf 53330676293661) (lf 1053936877918584872) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486466157489772093574) (lf 8634031099575349706824) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1076488969238724782) (lf 7305676349792728727578) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 81000834017453136398098442) (lf 128651921014880) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 96218878664867) (lf 8412535047308448284716) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449731143) (lf 1053959967663194198) (lf 7449731143) (lf 7449731143)) (node (lf 3260687) (lf 91270471270436) (lf 3260687) (lf 3260687))) (node (node (lf 14161207443) (lf 83570400428056) (lf 14161207443) (lf 14161207443)) (node (lf 11879678096) (lf 100062001102902) (lf 11879678096) (lf 11879678096)) (node (lf 1108007568553951382) (lf 1044943974328483848) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3342673) (lf 15570698288) (lf 3342673) (lf 3342673))) (node (node (lf 828750302635278472) (lf 7379535384781250838556) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819292319) (lf 8412679170193105797178) (lf 12819292319) (lf 12819292319)) (node (lf 128108474179749) (lf 96766955749396) (lf 128108474179749) (lf 128108474179749)) (lf 981868290979348504))) (node (node (node (lf 4630618117) (lf 918844284206678088) (lf 4630618117) (lf 4630618117)) (node (lf 11208532131) (lf 1053944574500093992) (lf 11208532131) (lf 11208532131)) (node (lf 1044949476249747652) (lf 1026930674257133640) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8121147479) (lf 7674737332057157451802) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187979) (lf 702645109048705048) (lf 1187979) (lf 1187979)) (node (lf 26941055131661) (lf 94564442964012) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418185) (lf 1053967664244621408) (lf 62127843418185) (lf 62127843418185)) (node (lf 3277083) (lf 15570599972) (lf 3277083) (lf 3277083))) (node (node (lf 10268876933) (lf 8634031073187070640152) (lf 10268876933) (lf 10268876933)) (node (lf 12349489316) (lf 918834387595395126) (lf 12349489316) (lf 12349489316)) (node (lf 794715) (lf 1044917586317459468) (lf 794715) (lf 794715)) (node (lf 3359083) (lf 1071978769453793374) (lf 3359083) (lf 3359083))) (node (node (lf 6862900449933387776138) (lf 85769423683612) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235326147) (lf 954873077803057216) (lf 15235326147) (lf 15235326147)) (node (lf 135805324288199) (lf 8781343815899115896854) (lf 135805324288199) (lf 135805324288199)) (lf 85768349646859))) (node (node (node (lf 319495) (lf 112159514951756) (lf 319495) (lf 319495)) (node (lf 11611185315) (lf 109958679560232) (lf 11611185315) (lf 11611185315)) (node (lf 129207314800843) (lf 8634058123372137234508) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023647) (lf 91270202834976) (lf 2023647) (lf 2023647))) (node (node (lf 1140957193) (lf 83570937102360) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 954857685445673004) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 5682272789415183171592) (lf 6107619411) (lf 6107619411)) (node (lf 3309867) (lf 1044931881982099498) (lf 3309867) (lf 3309867))) (node (node (lf 100615582834835) (lf 83570937692184) (lf 100615582834835) (lf 100615582834835)) (node (lf 100617327796375) (lf 1035927976699232310) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967070927) (lf 93467883945996) (lf 14967070927) (lf 14967070927)) (node (lf 3408249) (lf 1044946177378304068) (lf 3408249) (lf 3408249))) (node (node (lf 88521223348365) (lf 8633995046589074866204) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311491) (lf 1035944469373550656) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608659657) (lf 828759098526138390) (lf 128108608659657) (lf 128108608659657)) (lf 128651921014824))) (node (node (node (lf 900803497552822404) (lf 1035945571099918422) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 127005875364007) (lf 119854821228584) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 981901274516242516) (lf 112713566560397) (lf 112713566560397)) (node (lf 3514795) (lf 107762877497376) (lf 3514795) (lf 3514795))) (node (node (lf 14026940553) (lf 8633895965198249279512) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 94566053838892) (lf 12819226791) (lf 12819226791)) (node (lf 14295908548) (lf 1044925282630533128) (lf 14295908548) (lf 14295908548)) (node (lf 3547567) (lf 936849889374634032) (lf 3547567) (lf 3547567))) (node (node (lf 18143619768329) (lf 7527046286976412385308) (lf 18143619768329) (lf 18143619768329)) (node (lf 104466155454634) (lf 900822187572265018) (lf 104466155454634) (lf 104466155454634)) (node (lf 15772459235) (lf 1071984264059142156) (lf 15772459235) (lf 15772459235)) (node (lf 9060679691) (lf 130855172161606) (lf 9060679691) (lf 9060679691))) (node (node (lf 6375858207) (lf 981870488727535644) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 125351842578496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130857656139978) (lf 1044946174291296278) (lf 130857656139978) (lf 130857656139978)) (lf 981884783653765174))))) (node (node (node (node (node (lf 155659) (lf 100064618807350) (lf 155659) (lf 155659)) (node (lf 10671579287) (lf 85769960816668) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768226848774) (lf 8053981248) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1957999) (lf 130851950936086) (lf 1957999) (lf 1957999))) (node (node (lf 352267) (lf 119855827910746) (lf 352267) (lf 352267)) (node (lf 26940786663461) (lf 8053850152) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713499443340) (lf 116555749523540) (lf 112713499443340) (lf 112713499443340)) (node (lf 3227913) (lf 7674755349754201849888) (lf 3227913) (lf 3227913))) (node (node (lf 1204243) (lf 8412553050711841521688) (lf 1204243) (lf 1204243)) (node (lf 35737416605737) (lf 1035922479812231212) (lf 35737416605737) (lf 35737416605737)) (node (lf 1761367) (lf 93467615510536) (lf 1761367) (lf 1761367)) (node (lf 3227975) (lf 104465416306736) (lf 3227975) (lf 3227975))) (node (node (lf 101715094462613) (lf 8633850931400998748188) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738356244535) (lf 8412634134196832010298) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 84672327663636) (lf 15504007331) (lf 15504007331)) (node (lf 819738698689216519) (lf 122059347443786) (lf 819738698689216519) (lf 819738698689216519)))) (node (node (node (lf 1597579) (lf 119855827861568) (lf 1597579) (lf 1597579)) (node (lf 87046201075363972919787536) (lf 1026920777309929512) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535120453641) (lf 981894676372734024) (lf 44535120453641) (lf 44535120453641)) (node (lf 974947) (lf 7674638252865355120666) (lf 974947) (lf 974947))) (node (node (lf 95118293049477) (lf 1035953267681312868) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167038635) (lf 837764092986343468) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040730831) (lf 1053962166686449754) (lf 16040730831) (lf 16040730831)) (node (lf 3227925) (lf 828759099465662500) (lf 3227925) (lf 3227925))) (node (node (lf 10182728842672787832836) (lf 8412616101106624823320) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1466531) (lf 100063611715638) (lf 1466531) (lf 1466531)) (node (lf 6107586587) (lf 122054918258696) (lf 6107586587) (lf 6107586587)) (node (lf 3178845) (lf 127556503666756) (lf 3178845) (lf 3178845))) (node (node (lf 85232590831888008332066826) (lf 8412553052910864777244) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1441187619047604256) (lf 1035930175722487866) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1892455) (lf 7305793440084505690132) (lf 1892455) (lf 1892455)) (lf 83571944325144))) (node (node (node (lf 13221568645) (lf 109960223260744) (lf 13221568645) (lf 13221568645)) (node (lf 12013854883) (lf 119852807749672) (lf 12013854883) (lf 12013854883)) (node (lf 1044949476249731208) (lf 8412670172889455689804) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2023655) (lf 114359544709146) (lf 2023655) (lf 2023655))) (node (node (lf 1302667) (lf 8486204919017992585240) (lf 1302667) (lf 1302667)) (node (lf 1351106279510409228) (lf 7822320301741961707564) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 101553901283135817486237712) (lf 128650377511008) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3195173) (lf 12349390886) (lf 3195173) (lf 3195173))) (node (node (lf 14295474325) (lf 8634058094784834912280) (lf 14295474325) (lf 14295474325)) (node (lf 30239992635415) (lf 954863184077553718) (lf 30239992635415) (lf 30239992635415)) (node (lf 794701) (lf 7674539165976971395084) (lf 794701) (lf 794701)) (node (lf 3285391) (lf 1044943977952362558) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 8043681221830785957916) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 963882476215304256) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 8191075027137100775446) (lf 127008828350631) (lf 127008828350631)) (lf 85771236081692))) (node (node (node (lf 1630343) (lf 112159246712908) (lf 1630343) (lf 1630343)) (node (lf 125905692565637) (lf 112157702848552) (lf 125905692565637) (lf 125905692565637)) (node (lf 8634058123378647646346) (lf 1053954470105055308) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577847519) (lf 7305703374689027883040) (lf 16577847519) (lf 16577847519))) (node (node (lf 3288473609) (lf 8412490000317058220056) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 954857687056285740) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 1044917586049024008) (lf 14295916691) (lf 14295916691)) (node (lf 3309873) (lf 7453376411968333201450) (lf 3309873) (lf 3309873))) (node (node (lf 100615985488019) (lf 918820090991149084) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 1026920778652483638) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338081) (lf 936849886958714892) (lf 6510338081) (lf 6510338081)) (node (lf 3539321) (lf 1071984267817238596) (lf 3539321) (lf 3539321))) (node (node (lf 87971467526284) (lf 8412670146501176623132) (lf 87971467526284) (lf 87971467526284)) (node (lf 125908377215173) (lf 117655797940288) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638249672) (lf 127555698081814) (lf 15638249672) (lf 15638249672)) (lf 94567328645164)))) (node (node (node (node (lf 548899) (lf 900822189384204346) (lf 548899) (lf 548899)) (node (lf 14966579351) (lf 1053928082228723740) (lf 14966579351) (lf 14966579351)) (node (lf 127007486189767) (lf 918844282663174216) (lf 127007486189767) (lf 127007486189767)) (node (lf 13503521126143398363182) (lf 7674566195271317061658) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1400971) (lf 119855828107354) (lf 1400971) (lf 1400971)) (node (lf 1333091880732508196) (lf 128650377510952) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5436465223) (lf 1026937271326900308) (lf 5436465223) (lf 5436465223)) (node (lf 3244301) (lf 8781587015776552484896) (lf 3244301) (lf 3244301))) (node (node (lf 5570256915) (lf 900803493190172696) (lf 5570256915) (lf 5570256915)) (node (lf 62126769446953) (lf 837769592691966006) (lf 62126769446953) (lf 62126769446953)) (node (lf 12618104422856248672326) (lf 1044931879700398088) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3457353) (lf 7674737344151785357360) (lf 3457353) (lf 3457353))) (node (node (lf 88520954912905) (lf 7527091322972686172188) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576148527) (lf 8043735281518988918842) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 7674566191972782178324) (lf 1876069) (lf 1876069)) (node (lf 837753102903230488) (lf 15570960464) (lf 837753102903230488) (lf 837753102903230488)))) (node (node (node (lf 7158066364012550996100) (lf 126452897726528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88521290514584) (lf 100063611633704) (lf 88521290514584) (lf 88521290514584)) (node (lf 110514274869385) (lf 1026930672914923592) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023603) (lf 936849887898239002) (lf 2023603) (lf 2023603))) (node (node (lf 6346382602072256233604) (lf 126451891093515) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6862972516324592599178) (lf 8633913990591875072044) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972615) (lf 1026940569861783642) (lf 14966972615) (lf 14966972615)) (node (lf 3277079) (lf 12349374500) (lf 3277079) (lf 3277079))) (node (node (lf 10268876947) (lf 8412634115505134338072) (lf 10268876947) (lf 10268876947)) (node (lf 12282388627) (lf 8412616117599299239990) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 7010429357724455305228) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375461) (lf 127556906319946) (lf 3375461) (lf 3375461))) (node (node (lf 120407194837147) (lf 918820090991345692) (lf 120407194837147) (lf 120407194837147)) (node (lf 4765294659) (lf 8634103149472806371386) (lf 4765294659) (lf 4765294659)) (node (lf 13208400238163494748198) (lf 114359142055956) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 837755301926486044))) (node (node (node (lf 11074183301) (lf 1053952273028038728) (lf 11074183301) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 128649974513704) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 954875279242330188) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781943) (lf 6125057710773940551712) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433735) (lf 837753097467265048) (lf 1433735) (lf 1433735)) (node (lf 97318390243469) (lf 900814490990870572) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912791199944) (lf 1053967665184194660) (lf 114912791199944) (lf 114912791199944)) (node (lf 3227943) (lf 1044943976341749798) (lf 3227943) (lf 3227943))) (node (node (lf 47830433718291) (lf 83570400690200) (lf 47830433718291) (lf 47830433718291)) (node (lf 11437512780695877238806) (lf 8486466144289054965814) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 630813) (lf 7305631306099873546252) (lf 630813) (lf 630813)) (node (lf 3441009) (lf 1044957172092092478) (lf 3441009) (lf 3441009))) (node (node (lf 15944730714125) (lf 8633977032190565351452) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 1053954470104891456) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 90170020102166) (lf 135805189808295) (lf 135805189808295)) (lf 109960223064104))) (node (node (node (lf 79791760533807327459983364) (lf 1026937272601968724) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239321546787) (lf 1053958868151468072) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436448843) (lf 1053954470507790412) (lf 5436448843) (lf 5436448843)) (node (lf 135255903944894) (lf 127555698163744) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 5436219409) (lf 819738699360550936) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 8412697176895033917484) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 6125039683181291503624) (lf 14698569923) (lf 14698569923)) (node (lf 3391803) (lf 111062083518506) (lf 3391803) (lf 3391803))) (node (node (lf 7895918115861830975622) (lf 1026906483658653724) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1531963) (lf 102261024358458) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 7674737324360576057356) (lf 1859683) (lf 1859683)) (node (lf 3383707) (lf 1044946177512521798) (lf 3383707) (lf 3383707))) (node (node (lf 4228128799) (lf 954848890963263516) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289221) (lf 119854821228608) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545429098570) (lf 7674728322658879438870) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 94567329038380)))) (node (node (node (node (lf 1204357) (lf 102263910301754) (lf 1204357) (lf 1204357)) (node (lf 35736342732825) (lf 963864884028997672) (lf 35736342732825) (lf 35736342732825)) (node (lf 7896134315035445444742) (lf 954873078608461896) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943791) (lf 7305649328194964455450) (lf 16040943791) (lf 16040943791))) (node (node (lf 80999653353768227677749252) (lf 126452897726560) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831861283) (lf 7379517379178834346028) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989323) (lf 1053958869091172436) (lf 6375989323) (lf 6375989323)) (node (lf 3162383) (lf 1071984265401319456) (lf 3162383) (lf 3162383))) (node (node (lf 14161191059) (lf 1026904284635594776) (lf 14161191059) (lf 14161191059)) (node (lf 11879694508) (lf 954863182198341686) (lf 11879694508) (lf 11879694508)) (node (lf 122609976533143) (lf 107761266884616) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178833) (lf 114361021104176) (lf 3178833) (lf 3178833))) (node (node (lf 720660063086346376) (lf 8412535038512355262492) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819325103) (lf 8634031091878768312378) (lf 12819325103) (lf 12819325103)) (node (lf 128108474425541) (lf 93468420816916) (lf 128108474425541) (lf 128108474425541)) (node (lf 954846692946640920) (lf 130856782774366) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 4630585349) (lf 9060614208) (lf 4630585349) (lf 4630585349)) (node (lf 2617548835) (lf 102261024309288) (lf 2617548835) (lf 2617548835)) (node (lf 114912455598217) (lf 8486529204579442917448) (lf 114912455598217) (lf 114912455598217)) (node (lf 135255098540210) (lf 7305793443383040573466) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 385041) (lf 6346382606463792283672) (lf 385041) (lf 385041)) (node (lf 8633913991695749628042) (lf 954857684640202796) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1712209) (lf 1053962167626055770) (lf 1712209) (lf 1712209)) (node (lf 3162395) (lf 7674737337554715590692) (lf 3162395) (lf 3162395))) (node (node (lf 14295408787) (lf 8043735262827291246616) (lf 14295408787) (lf 14295408787)) (node (lf 12416606357) (lf 918834385984782390) (lf 12416606357) (lf 12416606357)) (node (lf 122060489179290) (lf 7453160222693544607756) (lf 122060489179290) (lf 122060489179290)) (node (lf 3539301) (lf 14899675230) (lf 3539301) (lf 3539301))) (node (node (lf 102815008776339) (lf 1026906483658850332) (lf 102815008776339) (lf 102815008776339)) (node (lf 13356277955) (lf 1053944574903140410) (lf 13356277955) (lf 13356277955)) (node (lf 135805726957799) (lf 7010456384819777716246) (lf 135805726957799) (lf 135805726957799)) (lf 954848891969896476))) (node (node (node (lf 1105927) (lf 954875280248963148) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 109957605818408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129206375243971) (lf 981896875395989580) (lf 129206375243971) (lf 129206375243971)) (node (lf 25233924214) (lf 6494001599448057430048) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695919) (lf 1026904284635398168) (lf 1695919) (lf 1695919)) (node (lf 95119165653132) (lf 8412634126500250615852) (lf 95119165653132) (lf 95119165653132)) (node (lf 1728595) (lf 6493920521460625080328) (lf 1728595) (lf 1728595)) (node (lf 3195179) (lf 7010555475006696325162) (lf 3195179) (lf 3195179))) (node (node (lf 84023517438318590189256710) (lf 1035911485232824344) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 981884781841825846) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245099727) (lf 90169349013516) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391859) (lf 1044943978355015748) (lf 3391859) (lf 3391859))) (node (node (lf 88521223397525) (lf 8043699236229295472668) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111478853827) (lf 981901273039798336) (lf 117111478853827) (lf 117111478853827)) (node (lf 9076843046387410583718) (lf 93468555034646) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 9060483112))) (node (node (node (lf 110511187435657) (lf 116557293224020) (lf 110511187435657) (lf 110511187435657)) (node (lf 88859811084653856798556166) (lf 119853210615848) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 981901273442500692) (lf 44535388872717) (lf 44535388872717)) (node (lf 3326211) (lf 1044939577892519968) (lf 3326211) (lf 3326211))) (node (node (lf 14026940557) (lf 819738701508034584) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 1035922479141093420) (lf 11745452199) (lf 11745452199)) (node (lf 5704933445) (lf 828752500516749320) (lf 5704933445) (lf 5704933445)) (node (lf 3375425) (lf 15570649130) (lf 3375425) (lf 3375425))) (node (node (lf 1253401) (lf 6715389547731715719196) (lf 1253401) (lf 1253401)) (node (lf 1414164371814563866) (lf 7896107285733515526202) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6778806307) (lf 1044949472155140108) (lf 6778806307) (lf 6778806307)) (node (lf 9060483083) (lf 1044949476047454278) (lf 9060483083) (lf 9060483083))) (node (node (lf 6375596059) (lf 8486484144393913319452) (lf 6375596059) (lf 6375596059)) (node (lf 7822338331541218279556) (lf 7516979264) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407411962027) (lf 1044943975268007958) (lf 131407411962027) (lf 131407411962027)) (lf 954863185621057590)))) (node (node (node (node (lf 1335431) (lf 109960223064128) (lf 1335431) (lf 1335431)) (node (lf 35736342700049) (lf 94566053412904) (lf 35736342700049) (lf 35736342700049)) (node (lf 8486466157489704943750) (lf 954873079682203720) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856716849) (lf 93468823470106) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112709673787525) (lf 128649974775819) (lf 112709673787525) (lf 112709673787525)) (node (lf 102816082665643) (lf 8486322023603420708908) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 1026938370838528086) (lf 7449862223) (lf 7449862223)) (node (lf 3293455) (lf 1044926384021225508) (lf 3293455) (lf 3293455))) (node (node (lf 12013756563) (lf 83570937298968) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 1026920777310011446) (lf 1466419) (lf 1466419)) (node (lf 1108003719927611542) (lf 111059801817096) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3342675) (lf 130853695766576) (lf 3342675) (lf 3342675))) (node (node (lf 828750302635262088) (lf 7527109337371195686940) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 860289795624386718) (lf 963872582892437562) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 127558718603460) (lf 936849887495585812) (lf 127558718603460) (lf 127558718603460)) (lf 83571944194072))) (node (node (node (lf 4630814725) (lf 918844284475113544) (lf 4630814725) (lf 4630814725)) (node (lf 11476967587) (lf 102262098051112) (lf 11476967587) (lf 11476967587)) (node (lf 936859236700815496) (lf 1053952272021405768) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121147447) (lf 108861986488346) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187975) (lf 7379400274593406222360) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 1035922479140831276) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 125351842578528) (lf 62128917192781) (lf 62128917192781)) (node (lf 3178785) (lf 828759099599880230) (lf 3178785) (lf 3178785))) (node (node (lf 117108257235077) (lf 954846691403137048) (lf 117108257235077) (lf 117108257235077)) (node (lf 12349489300) (lf 8043735279319965663286) (lf 12349489300) (lf 12349489300)) (node (lf 745557) (lf 6272586616372495335436) (lf 745557) (lf 745557)) (node (lf 3391851) (lf 130857454469230) (lf 3391851) (lf 3391851))) (node (node (lf 8043492070650799079562) (lf 85769960554524) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624729795) (lf 109957605818432) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 6493974572352735019030) (lf 135805324288167) (lf 135805324288167)) (lf 1026906486276390940))) (node (node (node (lf 581639) (lf 1026932874287022156) (lf 581639) (lf 581639)) (node (lf 125905692565667) (lf 954875276826345512) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314768067) (lf 981896876469731404) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023615) (lf 1044926383752790048) (lf 2023615) (lf 2023615))) (node (node (lf 2214731789) (lf 6715389545532692463640) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 8412670155297269645356) (lf 3288719399) (lf 3288719399)) (node (lf 102157552558725185994768402) (lf 5903633718300100444168) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3375405) (lf 12349423658) (lf 3375405) (lf 3375405))) (node (node (lf 118207768879251) (lf 774704900767809564) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015642742935) (lf 1053942375477149750) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967070879) (lf 1044928581433901068) (lf 14967070879) (lf 14967070879)) (node (lf 3424633) (lf 114362363281476) (lf 3424633) (lf 3424633))) (node (node (lf 720662262378037388) (lf 918820093407363100) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377182403) (lf 1053958868151468096) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108541542600) (lf 96767089967126) (lf 128108541542600) (lf 128108541542600)) (lf 9060614184))) (node (node (node (lf 900803498022609030) (lf 1035945568885194763) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 819750800901554310) (lf 125351037239336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724033677) (lf 981901275053113428) (lf 114912724033677) (lf 114912724033677)) (node (lf 3547567) (lf 7674737335355692335136) (lf 3547567) (lf 3547567))) (node (node (lf 11879587985) (lf 819738702581776408) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 8486529189186280128556) (lf 16040452263) (lf 16040452263)) (node (lf 14295908500) (lf 828753600028393480) (lf 14295908500) (lf 14295908500)) (node (lf 3178821) (lf 12349472816) (lf 3178821) (lf 3178821))) (node (node (lf 18143619751945) (lf 7822194192156302082076) (lf 18143619751945) (lf 18143619751945)) (node (lf 104466155454618) (lf 900822188109135930) (lf 104466155454618) (lf 104466155454618)) (node (lf 15369789635) (lf 6493929535256949604372) (lf 15369789635) (lf 15369789635)) (node (lf 702645113813434392) (lf 1071984267951456326) (lf 702645113813434392) (lf 702645113813434392))) (node (node (lf 10805829787) (lf 1026906483659112476) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172896167501956) (lf 125352379449408) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130857656139946) (lf 114359276273686) (lf 130857656139946) (lf 130857656139946)) (lf 100064618610742))))))
set_option maxRecDepth 524288 in
private def p28173 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19dc00846738ce60042111c0e500b2088a83bc05d20ed40e6086805b207141960788041206901e603080789feb023c7fa4fef811e3fba7f9c08f1fe511860488460816b022c05a40b3811602ca13fc06504fd118e048846288cf0244233428380ca0a0a140c06505010a160328284856f023c15b42af811e0aba158c08f05610ace04782b29f63023c7d842b5811e0ad220cc067083105b6031816c82e7018c0b9417580c605d203fc06100fd02c604580b0815f022c057417180c605c20b7c06302dd01ee030807a9f4f02347d341bf811a06fa0dec08d0379070e04681c28837019c20d441d80ce107220bc067082d3ef60c38fbc9fab0efc7ea4fc1808a3f027e3c0fd1f8d40c60318201031605b2111c22300d9060e1008063030640c282ac589005d0c0630b83008d4b039c3529054a04b039c82a441f80ce107a35ed0650d791bce39486f28e2b1bd438a4fe5808a3f9235bc7690d6d1b4616f80e1204a0af43685087821205e40aa508580560ff2841c23d04d542060b1851ea0ff104428f4fb3811e3eca34ec061008a01ea05dc69d017541f60228fca98a3142c62846758cea026a83dc61f098d41e63818682a0ef0b9481247118ed61c42232c09108c9410e05d904302ad11a6048846884eb0d2413a46d98d0e1b62839c48d00b20ed4839507580b241ce21384048d371a6c05d47178e2e131a34dc69b0d0e01c2350c6a10175418602c817d02ad13262b484c8a0970f742d146978d2e02ea814d02904ed40ce0a385028eaf1db43ab86288da3025c83086d0a05f0164144803500d940760be80e505160b7c13a46b186d60d92344c0d3019a407213ac0590d121ca436882750016000c817468980b21a24358904a844f02ec81982268e031d643804fbd8222415a386c6f50e1919d633a80ba8d331a6405d44c9817613247de8696a0e300cc02c80e5039201bc352c6a5024d1b0e82f83aa84471b0c111503d847a40f2837c05901ba025c037906d8d0e1a3a14cc37105314176032905ca0d7021c14c5069851e1b4c3b15067860e0eaa377c76d0ddd41963a386daa0c71c7437a86948dbb1b74830c7290d25413e04580f5059e413a82fc75f0df1412612883408da71d4c369472381820334824467d8cfa1c8a82ec2f32039416e30385d28ebf1d843af469f8d3e02ea390c76d0e411bb609c833e8d030e8c34086ec8d4b1a943b5868480f303e40c48078a0b3129c06c467181e219c2810c0c1018e408282bc063041a0d540b646d58ed21b52367c7590d9d1b0e36186878eb21a1a82ac05d051600cc036468d8ed61a32827c04b015d1c2e36686d78ed61b5a365c05d209d19d634b87690d1519c60458041015d001636586d10ce219d4341870b0009414e34d80ba800b001403850518176101434d87078eb21c1a827c23b04ed413608686e6a09701b400081549f8f01147e34313862602ea824c04300f1411e048904589420362373c6e701751ab63ac86aca0871ab43ac869a8dcf1a74357815486271a7c18986750dcd001600284048d531da4354504180b600d4072817d207f01b4811c0bb20461a0a81ec2fd00ca0d4c13f503b8e8e1af2816d02d0d9540e60f98154a06f1da4365503580c201e235cc76b0d711c0e3b487028d7f1afc1125033a0461afa0e0c08d038140c6088816ca05f055403686a9205b1da434146c1824e1b04815c76b0d49409e04790269fa702447e9473f8eda1cfa814c6d1017619d434f502785f20aca0e2c08d0389409611d8274838b04640e250238ed21a5a810c049015d407e03282fd203b08f413f407d80c201f23a8c06505fa08f4140467b8cf61d4221bc047086d406e04681c48dd70f8427e467f8cfe1baa80cc247049218da33ec67d0ec9405e0b28366a02b028c24450138c76194a808c22b03cd3fe67fc86ec8cf31d7c33c86f90745403e18183a2a01b0c8c19f46f79fae00ba340c6810ded402e11f804b04d540262709007828e13fa802c3a5069a400e37b86e98ede1ba2800c4e11fff04ec27f4ffd864a050419f4ffb82a60d3235ac67d0d693fe63b7875a8e4b1dbc3924ff7805200ac2c64ff5849a0bec1584ff385f20aba7f8c311043e0eaa7f7c2f705613fb61f6848089ab116424044cf899e031426a4feb802e00ac1fb4241848208fc1c14fe986fe0e0c7f3c08f047e0be41584fe580c203ec03c4fb9877e3ee27f1c09109520efc2344fe1818203142b286490a3d145e257820f0a2e15927edcfcd1fb6147a7efc7090d5f1d1c35745bd8b6616f431b4fdd864a0cf27edc6491f993f6606580d1005d3f5e12082430c6d146e326851b00ce12a420c4fd580ce12a420b4fd3895611a27e8c11709e53f3e31586310a393f3610285649f9703e4030819500f13f26088814a846b02fc0668230845f08d4060822e9f8f018421d807a9f8b12942694fc38636034c1184fc180c203ec03d4fbf81fe0c6a7dec7690e2d3eee097825d005d3ee604884a908c11486290862d0a3510de03080fd086e01ea7dbc4eb09da18d419e8fb584d209840174fb385f60aca7d8c245055d195632a85931f5f1d74398c76d0e613eb631a862d040e08241b24fab8c3217427d4c1170242078232bc63d0cad3e9e09081be9f4b18fc32b4fa389ca139c0174fa1861618927cfc321070e0dca7cec30b05853e6e25e84c118d5) (q (ReplayFast.packedGroup 6 0x44fa3d8c63f0642053440b87b1070e44e240bc0230346205c89b4d419a82382a8a0c023102f40c440b513f8f5a068c89bc08b011a44dc6c3513b8c7e44e61a686530cff19fc3b351379c2207446a441df818e03241cf81de9c63134c24241df8046031c0b6818703be1eba405c091011a44e20efc08f011a38c476f83711e45060e045808d03be060c0f241df8046031c0b6808b011a04e40ef47af90161ebc01180c702da04e440587af1b0b022c04681e49017202c6c2808b011a38c46b481cb1cd936164058183102f022c04691369017008c063816d030e062c405913b043a205a6a0cd8503a23502697c1c9039634ba89dc08b2276364489ec1cf1aa944ee0468e10a27313a42ac853aa26f368471881cf1ad144d617b8245050144ce02680b28497092c1268636a26318dc12683828d3f021c16e869ea25f08f4140512d8112125c34b45158a2a0f0420f512b81ea0b2c059512984120dec0de512789621072892c23f055d448e01591011f46052a7e1c0f91f8544862b98654a23f165488ecfaf0ca5446e204802ea223018c888511989d21f0288bd10b01b202341c151158c46444e33d8762a223019c290510f857a025c36e906aa21b17b42274691a0761a4404c41a583e604340d2506da0da025a885c08f05f20362884c2fd04fd441e3398684a087016c82146d98db241aa882c23b20d5440e029802ea203161487fc64f0c6d43f606b80c50502006403d50fb840e04640ba50e78952439a87cc20906f643de17c839e863b0dec7f94317863a030c18b50f5815a079a879c5710b2543c62748534a1df044c0de50ed89c61baa875c4e309f943a607b84d0a1cf0efc20c43ff820208ca1fac3f500360ffa872c04d08fa438e1dc83f6a1c318cc2d150df89c613fa86ec4e30a05436e1328340a0670c941a048af815a06d40f248ab8ca2148a454c65106c922662708500911b0f9c282487389c213fa431c3ed0b4520c61538382903315f42fe480588b214ca3e0c1b50a691de62c0802e8de31d74329424384861bc4396875f115e22642a3854510c621cc3bc83cb07da22a432986270b211de644c853d111a151443984e30a9240cc3e04243810a021c12188a921b60c7c1bc83251031090e44c88310eba15243e0873f0e62090c402888d0cc2431c45588990ef202042a3854510c621cc22c84e30a7217f40d9856f0b12162c2c8802f0796051428150db913215243e08805111a090c32e87790102151c2a2886310e6138c1f685030c6e051409a887f8b0215fc0174831915e090c402888d0ab2195c43f424384862234402c53d1131090e12188ab1132151c2a2886310e611642718532848722644188085010e17ac2a385490a8a218c3e0887309c614cc29a8455036a20647cf8379100a0c7c3258637028e140c1a0859b0486163282fd05f074943660a38340a1af0c2c16250d5854e17fa869c32506f9434611f82b0a18f022404390c6a19f194c3a0c75f0e814336335837ea1970de437890c98ebe194a863c5730be54316324866ea187022c07980d8a183013405850bf820208c285ec68d0e0941e6202907900e142e601c805b01be42e43a190bb8d521a2a85cc1d1012d1bce2c185fc87230b841d0869f0de60e4285bc0e108e600f433a4e79806e1094202907900dd35466a884771cf142d602080b08aaf155c859c4e90a6542c61038119037942be2968fa6a15b07e41a48154a15709ac193833ea153038c01e8477013541560de81c1024214ca3b0c68d0dae1d827c1c58b20a93db67b6849109363da27b6cf83091e3db22e4c5c30b9218da853c58d0c6d429683281de87870f0c1e08636a1470ef41fb50a18946106284fc32306794276081831aa13712bc20f509989221a5a84bc20f02d9425607d9028a12715f42cf5029808640a2848c37103ea0692847c14b022a0cf2846c5830c05422e27086eaa1130ef41fd50878afa180a351d02b0251049e3518126a0eb128c20b507181e6134a837c3b707ed418601683f8a0833f5c13546a38d521a8a35fc6970d7d1c5e34b8716a053064c81a46c18d82089280ec32507053f0e02290349f770ebc202476f8946107a3b6c20d022205b23b5c3b7085a0fea3b4c59d07f51d8604b800305351a9e04b868f0d4e049a3acc0f708fe02ca1dec3bd077618da0c7c0f9031e010c81a46d181061b4233ac0830ce91d5602e9028800b017c002475383da410228dc51b0a391d2e09e8fba8533021c14c4749821641c23a3c08320dd1d1607f8fc28e8707b4843473d83da418239dc1ed20391ce6247907480e30164038406d80b201b2037c05900dd069604281a48137020c04d429b810e0a6a0d3c085034d06a604281a8880b017c20240978106025a227c089089d100e02f8402880f017c203427980ba09e213bc05d04ed056e02d815a82af016c0ab415980b605620aac05b02a91136044844c8133020c04c409d81060272399c7610e711cb63b087328dc31db437046a78eb21a9a34bc7690d2d1bf63b487448df71bf437d46e58dfa1b92395c72d0e551cd63a987428e531d4c39d470f8ea61c3a393c7530e6918a63b786288deb1dbc39e44df8dea137a38fc6f50e951c7637a871c8d931ca43a446c78e521b22362c7470d8919ce3b586728cef1dac36346298eaa18a22a8c7270aa1137e38f84de8023) (ReplayFast.packedGroup 6 0x46bc21080d1017e109c8d985d901a202fc03284b909a63b448d4d1a91d7546ce21284270842034405f84d31ebd46c606680bf0f8946be26191ab235a019c0308d1b1e560cec8d48eb8a35b019c0328ecca357019c6d591a30842460c6d7c4271b5d46a614487d6a34f194c8d2c6290eb5468e0308cd8a3430f2c2b785970b22224a003c7090e0e1abc829800702ad467e0308d10a31f15ec2d051818c6218ac28f4d05a3023412261c0d1017e108426184d3231d466606880cd00c213f427084e30aca349a8c7c00f00c2348a8c2c5e90bce1da62bd85a289871da4261800f0842463c32c87650e5615b419d91849e9315c42c8422381ca01940318dff1da23e3475d817d03da00d411b806d04461a0c81b8f4907460bac13a518581ca034406780bf00ca018c8c284d31bfe3b4475d817d006a0a2411b806d0d0640dc7a4831b1e2d3d260328ed100c637fc16f873b1e9209da8c7c7690986003c21080d1017e01942698ed106763aec14487e0a2c3018c6ff80cd017e05dc0be82331d153d16326918e9d37019c7bd48658842034405f85d989a63e3a2eac5d90c5617523b4c00f0842460c6d744c3801e108406880bf09a63cc225cc02100261da2007c06710ca3cac43284c3233a12e40078f451d35353e8b08e0d039e353a8b0c1d10392350a7a2c1770852108406880cd00ce0194031802100263b047bd8f531bea3b346d585650212437c1fd859d1d7240bc34186a9215a19947a24e9b801e12e48ce886501a2033403380631d8237d46d5856502f6437c2a28796801f033405f800f0f8b0644119400fa33a3a6c21084c1097621940338f7b08523d4c8b08e810042004c8cc83fb02761f1410e800ea3330fb48cc8874a2c3019c0328ecd0042004c1fc859d1d720a243e84e9ba33a130474d87a68973467425c81771d363f6e06680bf046536060be8d809b87019c0318dc302f6363225cd19d0852219425d84c30842019c01080130972467c7ed916107f63d4a7edc0d100ce018c03084e11d82065c86f8fdaa2c3458421480671ea545860338f7b0b1e141c2ce806700ca018c03080131bea3b346d581971d7200cc0848237051240bc34186850d521a3433b815704ae07cc15c8e3f22c208d46b881c70131467e26087a68e7b11642fe44b9a33a10a443284b90986130421087a70a0e019c010801303223dec7a98e810e7a0fec8cf83f88e7b018c0338df503da0194766801f0b1e167475c8289006a40bc11b86830d0a1aa433b873d02b2095c003810d06920ae43a98e3f1e8a0b9418e8eeaa33f463c1f6864d0bc94676432919b80c2019c68d4d2b815a1222432c4c110ca151443a48659a56130425d88650846109c21080611a2e0fb42f44d2b884e200e0308d288cd701940308d0300c6339432586670c8e19ac69588031a2941e6324918e801f20a426088368007003c0019078a3331514451518da31a1f4a7bcd0bd0131200e1a488029d83019c0308d27084e3de274dc06700c6109c6fa817d1d0139e61d78e789a03019c03280611a023a6c1468ec0a32f0a1c1448d0c9a57019c0308d2b0b52346a7a4c06700c637fc7b983490b523d243368f90a32b373c67d817d1ca9464e032806300c2340c8c8cdd102fa39728c7c06700c6138428f518d90e209cc3fb518b8ffe225c13987d6a3130184693518785163c6a8c2c0d1017e134c7c65183817e03442695181850e343a6c1c17d02fe360a73bc3491ced45fe06780bf063545f60328063072a0cac1b44ea785160a2475350e184ca438419e517b80ca018c1918366a2f3019c03291778af6175a8bac5f90bf617428b9c2df0ea900160028276a00b07cc0fa9004a2e3400c1d2516f8c6218d41274701856e1a56195837e889b037424b8529076211cc22687130e2a1a1c380869500e20f44129809aa2db12c420c516b8b0618128b4c47d22cf0ee423051658a5a406a8b1d01904fd443e16e910e82b707cc086815aa2c303cc0ec80aea2bf13ac8aec3c70c6d456e028802ea2b3076c877515788a2155a8aac0f100f5454e1109151a0be19622fac4ad0bea0f1c231514f82de0da28a6c0650502009406c514b89c2452632886368edf110c3b78446a28f010c03e5145879a450e2b98590a2830dac806513f88b2121a6f7c57b1bdd438e2d0859f00a6438a89cc6510a3144de1948137068117be30485790bdd423605682d4a10b0f641f5802ea0ff005c8424ffb8122023c8464efb8e5a1d3a71ac3cb0a0138b61f384429bbb377475f83491df537be2ee859e9b4b1684319833c9a73024404685369a6b369469c846d1a69369623884731bdd365e31a833e9b171d7432c4d2f8116023c697483b811602340a381e49013193483f47b1812202340ef47af8c8a3fea0efc4e30a71060e40481df03061ebc01180c702da05d4064839f10761ec43e34d6d8b6218da41dc7c7011a202c44881a31c591ec60c581870f6120260ef87af10120e1c41d4d4b811e350604582d5017a0c6a697c26505ad205e2b985928ffb0e8c37c87b98ebe19623d8c08b011a34bc6a041df818e008c0ba880b03061ebc0a681df0f621ff43dc8321102e0e1489d4817902e352c8a091369a97022c04783711aba073c6cb48178116205c6d281cf1ad934be6978d8b039e352a40bc08d1c691ec60ef81830f5e1ec406380bd0462))) (q (q (ReplayFast.packedGroup 6 0x38f62fb8ff49c4b0bdc7d840038b52000a70cc1b50a6d385e11e827e9be71cb42c94dcd84a643ca6e1c351050536e611e82829a9f18cc2eb4d498afa16824ebc6252226196243cc63506cd200e192837e800b12b417d85f90c39000e00180048f3f192427485590a311dde2ac90f08e1f14fc387451189b21442387c54d0a96275a007c00f227a384236ac4270da91b66327857b0ba11b3607d831a8d8334a4354c70f1ef512e601884b88d4b3bec31146a38242459234bc0f121691a1611f826a8cef138c29a466b841643ba2f1c637077a17662c3802e8a1b09147f744b981ba41b4036431d824214c480d42778232415a13ac58908ae17f212cc2a705a5095e179828081330134057400181a202fc03184210132000412b842709a637fa12bc06300c23392111c323068107260ec80b0825708dc2ec40bb8d9a09da04dc4f30c6d003e0e881c91a91000604c809b001e00040bd84270066042409280cd017e019403180610f52065c8b98ed10462071c8bf86a51e2d026e21080d1017e134c0078099084e1094210806700c6200c7af809b0a42154c83c84b9025619643b287670e561bec05d412b80ca3b4425c91a8813702640078427084a3d7c0328ed110060004092842101a2033404d850b0a1a3e3432985650eca1d9c86f872b0df612e475d82890fae02ee0328ed11d760a242b685490445026e000800f02f60264213803302120494031806110f21e6432c81970eca0854395856d013615142a486a30d55003e09580bb0842460c0308001024a018c0cb8cf31a46003c3cf40bb813245cc18e8001021204ac0308d23091e034406780cd017e015c11881c704ae09d468a82590bc60d141cf836f0cd602ec821903b0a0e142c8c481a51f9a06d4675466b80c20004084812b013245cc691848f04ea34540fd86651d81178e8be917300c2348c06680bf046646741b587fe863b01940308d03019e0b7c7df8d0c84b3018412c427580c2033405f823104ae0194681805705d60d240fc86e704b303bc8bf8d0c84af020c0428cd503b233aa095c061000205e4679812982ee3f6a04dc1fb0a16055a04cc27500ce1b0478884210cd600048cd803300ce0084009869702f6042404c8e9b235a0a2c16f90250d061a1481b902b0cee04ac75c823704ee169c04d83fb0b1e096204dc09b07da178a04dc0bf0042004c05883f7038e04a204cc0671ef61a5c084817b01ce00cc2108067235a0a2c81286830d0a1aa4346902b0cee04ac75c8d71046e00840098099058211ac12b858f07f10266033801f0132026c0e7885b05720af436c8e17063a3a82095c4b909ea04aa36cc06700c637347598109215919ae8cd806722e619aa36bc30b07551b567ab84291eed1b060678fbe8cd73d4c2148f7284eb019c13a866b22fe399a335c001233609d4033812500ca396c1458dc300c2018c0cb8782825313d409442758cd6003c8cd8275000205fc07280330d2e04240f686c08d2f019c0318df48cd745cc0338f7284eb45cc8cd800102fe039406680bf00ce0194031801d0026071c0e881c90cd63b2c6f98d6f1c7a07b405781bd05720dbc13a904f05963adc774902f046e0b9436c4275803a03340de836f00c6019c6f980651d963c3c34b9025051609d43418f430daa44a48828ee88cd7019c0318df5235a00040e3919b0852353c0e880671ae2466c000917f0dae1a5c05f80130162033400e81bf037a0dbc214806708fa14bc7aa856909221ddc33546d78d2e033400e81ed037a0dbc0bf80e500ce1b5c335848d1ed51b5e04380891dce3c341bd828b04ea3d0234bc067003a0b7c17582e51e0a44a476c466b817e004c05782b903da04240bf80e50066019c02b86970d321b9c34186d700da4094335826f233241ac76c4d4f8392071c0bf80e500ce02fc032806300ae004c6a78e191b7238dc05881ed08fa38ec8bf8089091a389481282df20451d4e24c87528cd719ac0338d0105123aa2007c569001d45860e89160a33302fc00982cd015d19ce043823b0ce5458606f80989e8b18c42814daf8ec6194a6d5c6130bb5216e160809a8f8b1d8c32c4775852a3e7a33ec67d0cb110ae03380630c6218ac2914001885645fc8b98f451b5600048cd80cd017e1f1442d40019e8a000403391ad00c63dcc7888df509220a2c16f833b1d7246c474085690eee1d4a000c5532222019403184271da237fc78b91610936015c0fd850b0eea039c14582df0d2e410c341800100d936ae03391a31b5e36aa8becf4522e710848c14f4580ce467c79584271e61200e387880290cb10947b1485b8aa64444031806119e6348c67285690a1621e2387c4271f1d1b2e17286ca8d2b208c18588748cd70c0c1458d008bb30a1c8b94509836a1a52261c64b22f910ae8d784c3114a019c03285d90856109c8d991b5112e21947a288790c7a194c3ae87630e6219ec8d086470bb6181c31088a28857018469485d9235e130c45291ab00c601846938ce5233213ec8da88971e8a21e4284850d0cd6194c1e5806700ca1d743b187310e1e468421585db0c6e184c18f88a3113a1d5c25e857310b60fb444951b5880241e443c45d9a35e108406880bf00c217648da8d170846134c69151b58986229443580610bb2018c6728d27235e0f2c32c875d0e4213e429f8509110e156443c45d98986) (ReplayFast.packedGroup 6 0x2f5e29e8bd696130c3c584525d8af2190c30485ad84e616b291fc187031607822aec3e123fd11462ae84510a6d48ce2b0840d0a4148c6256915d08d1133626584cca45b00b427941df836a077a913c3bd07f131ce5a1893b02a631ca55dcabb04a6291a900c3c3083d3f8e1398ec2995700b4900488785fe458a41ec83d10d706d41928fe91fba0d0409c91f506d920f641e886b110e2b6e8f88c8490d720f4443886b0a7a31fc4ebcc7d15b62f5c534830b24be19642b586c290d7497441e888710d62f6456e8325244648c49198c870616322465583410b460f7432c89d70ec61d9c25b867b0df6188c1d186070c120e146418803244e076c8278fe3090932ae92e883d10d648b45ec8add1912321c19282511fd216749318a6a910f14fc2a2925d064a488c91888872466499c6559265247d499e26b84d922fa326a932d25d110e48b45768be9195632a419282511fd2167453b9263a4be196425b875f0912076c1d3523f864a0d042d18125247d49862758fb4a4bf0c3c4eb525d907a315a92dc30b0612291292cc29321a5495e323840b0ba14956275917ca19343243a78620a4a7444c312525189561192927c4eb0c6d493618489d6a45b0c9491681b12496488c919859f0b420f747da524b828649261348340a48f01340f252458616188a921c54b18d149061858309149148fe1e5867ca47b12ac23151998af646628fbc1a123ed48ee17f827ea33310448cc523784420eaa62bcc57246d48e60f081e501e602ca91bd2370a8e14f46215237988a150463b522da45a3fa42d050ff8af643fa91acc090a8e305a919c5810afe486288cc55922312c8631f863b164148c600d80a907e24552917c309058519f633e84f8a45b18cc2c091dca457151429f8caaa4530c1c1d14e318116024405e80cb1c611e4600087908ad33e3c74985691f29480601484f32401489e032850d242a0df2912c53d18fd488e046802523b948860809014926f14f449b483da43a0fcc1f383df07da0c940a38d850682098490c8001107a151c423521f8af218242f842038406078290ec1470a090e061bf8381011e485290dc4e122f9486690a802f036247728efd1f5036247d48ef81ad02dd485e0628564a42b0cc4199802ea42708ac0f380f1032d2c6631f863d1631484611981e29257151c29e892aa41f07840f280f3046548362a3853d166945568aa8486a417121c07b84d2a4130c2c1d152078c7a18fc5a651df86560e5432591df06d148161be8e3d0c6d480e1dc8462a4030cc42c08636a09b016c82651ff827614128fec4e109f912c62eb85d30962105a8fdcb530a822cda37cc6e30df20e8c1d58385042a0df40f3829323f3024c16243a786161b8c37c8f9d058e0a4c049837d03ce0e1410a83a6a3ef08540f051f586560e541bf51f386560e541be51f18a8a47be29e8c7aa3db191c2f149dd8a92151c4ee51eb809202ba8f4c16d0a4531762a3853d18b927e62a4853d13f131662a3853d18b1479e8f385410a7a31aa8f3ccab0a8e31828f2c64f23c7161c31b51e1a3c232ac2a18a06a3c314f42a489fca3bf14341be51d18c6218b48e851dd87060dfc17c82b0a3b72af429e8abaa3b347645e5854117d1476629e85471791475e6318541194547564d9853d1369474e195914aa3a309ec2ed51cf879646ea8e6c64d0c6d471e8e389e10a8e281a8e3c54f0a9231aa4edd1c70a8e15244ed51cba3962f2c2a789b4a397151c2a489aea393153c4b651c798c6153c4ff51c589c6014c0278502a387320456e8dcd14d52cfe59f853d1681470656d853d15b946fe8df853d0a8627928dfcc770a92278a8dec6790ca546ee88e9142a36f15348db51b98a7e151465351b78a7e15144f951b580a60fea8d9c2530ca9315e29f854b0a8a315a8d8c4d90c5146be2a28994a35b15c431d86548ef316942d083f10ef1403e1c2900ea357193c1b351a98a6218da8d3c0d30459468e02580b4a2bb0f148ae49d993b2468c4ea854713c9468e2a4854f188927662a585450a9a27628d0c04b0161467e18182d2a33b0f1c2c6519b89e206ec29a51998c9a17428c4c3bf0952118a8c1c43d008e111289ec0c1227945f63248636a2e71284269502f818603148175165843a085c4a451618c9a176a8aac46909421222765cecb136d232610e88c8a27b06fc062802b08d1443e2698d2aa20b0e1c773481f8002207a427c001109d433e014802b056e035c23450bf81a6035481750b58052406a857c3e31a55133626680d8a15b13ac017506d8d86194a835c22901b1415e1ca9056a0bf15e431d91a6a0af192c337504f8c8e15ec2ed50378c8e176a817c2b7005a11a2815c63b219e17ba812c4ed005d408e1f18dee9feb0d947f7c207023206fa7edc73f0e9a18827d8c05f0ce93d5e7e886369eab00bc1998f4189da18da786c4ed02d222aa38bc0ef0e2d3c16208879e8b5710042d54efb899a0f942444ee7a0be3e9276cc3f104ce168a768c2f106353b2e10c89169d83091417b82b69d7710c42ed85e0889b00d422646d180ba1b4275bc0e1221d144631e85108dab12dc36a485b8076216a339c05d0ce521964328f7a85330b9c14c474982fe1d223a3c0310e8d370e1238dc29d6700e48b04ea9840a42fa3a1c05b0e851a8e10586a29d4304e48a04e9b8082455272dc20b215d)) (q (ReplayFast.packedGroup 6 0x48d691a85450a96302a942c3f325094b6e27184e720354b662c0825f0b414b5e08b81e4a5ab07fc80d52d3831614821c0c02f03620e02968c4eb07911d860af81228d331d8434c524f8ca2493a967cebd1a520a2476a46f584d21bd280bc23d202d4b361919100a5970a5416152c985760e8a963c3df09ca140a962d2c5174215045c252c58a7a151c5c14d81847e36027a0c64d1e81313e9628c890a8e313a962c5450a9631aa85ad0b5055d484605e80c724214b0e80d81e2a5630244958501182724042108c21106fd4b060d8813303c935766ae8edb1ac60afc7554d5da5820aec1608d5ca583355c15e8ea2a57f2adc2a28abca57b04e41194315817a032418a52bb826606cc0f25269836649a28a4c4e922914ae619d8f38a56f081c0b752b5847e0ad2959c325067d05b6103811902d9461e104901a9da7349c8c38ed2a5630ee40174d8181ae0aba66cd2af1b22360466c52afa55e33940bf8dc4a55f05e40bd8cf29edb125c7b652ad85f20ada955c3c508c14aa6031820d023a42b40ba52a786ce0d8c106816ea54b4a84930d29324c122a66888eff05163b1a0b2c165202e22a4951c2fd050112be25784188e773a4c6948f1d1c0a1cec76a52a18646452294fc45509014a7622f8818a53713c40d9929b247a14e294dc5330a6a118c0d98fd8a53306bc29a46f59f6a4a3437a4ee18c9e3afc31b4ea7a51a18da37ac133067d17c637a85f09d330edc9464cff8442419a67bccff19ee3a9c74c4eb59e0e3ad415d8ee0a52f0d9c94ac11d0c6d4a4e3288f40a5231684319857f0b020d04947c133005d4a361938329005d4a161ef92849d7f0cb49464759809a1d6267fccff1d7d4a36197802ea517339c2858d1ca51300043e7528785fe0a02942c147250149be937920ea5070d0c1a0832306d94a0689b8341064e00ba67fc28d050e33fa93fc14706853d3e0d7822903c13c866898f0105163b2274acf211e9e0e8474a41359f4600bc09a84fea4fb079c0f28229203549ee13282d8a02f194480b5279815a121293bc13906853afe75f8ea71a1549d60b588aa822b045408b8636a4e7031406a8232a0d708ac835526f840a07823a3cd290e8e35e2935c11b0a3d49a62788534a4470bd418d51df84ca168a84bc64d0ba532be28f90970a312d2e222918320692bbe2f48f388fd300043f445f3852617ca435c1b50a7117ce22485f2907b054c6f2475f8726445a37cc64f0ba516ae1a0927106790e9e30485aa83030e640d6837e828b0c943af8147068209440c08145107a2bd46608cbf17e21ee41d34145864a1d7c37c81451d42477a37cc86b0ebe32bc0c0883d0a7a1be253cc2c7042a024c0f346f9828e0cfc9118beb15de2d2c32986f914f1488e800836c995f060441e83250ebe051c1a08fe9036a14f46574181864a060290cc53f16a5481e2a08c66993b193431b85d98b0a176253dd1e5005d1cb60da837e83031cb453d92070302051c1a088730a0a094464e83cb0c7a447a903c72d0ebe15cc0a38873028e0d041288a7b24d23a849038654a36718fc6f951b187b6140a396ca7b0ebe051c1a0825115fa3324543872d17f137ce2b991b28987275c2c941458986452c27090010ca2488c8f991b1049a051427e83bd24312bc61e5850494f71d7c29e8df3028e0d047f481b504a249a4750926b15e22fb453d8b551f4a1be618386f8a4d740048908b4b8c7a18fc5a55269828e46c4904c1470d6937ce0a383411fd206d46f9853d196d37ce2b9814706823fa40da82510a7a2fbc5798cb91be60e9a8d8c87323bd1cbe8d8872ea37b13ac2c291cc98e313ac880475f907a06043af8c71190220f48de91f18a7e328a8decbf1064a224c0da91f510060e0c5ad838507323b9c2a5821518c6078c22880a3221531c63af883d030215145ed8adf18f206d48fa8b431f4a1d9c37d8803070a4824646475f830220f4647883d0a8a33020c0d1f10ebe060488c8c711f5f14fc5764c71a3e23ebc0c091190ebe46f463891b921a60a4c29f8ca924de498a8ded11918e20e541c291bd0a7e32a28dec30b0a7e2d4c31f91bc98e344646385263a4c63e728f8c75f17b22b746428faf23e2434c1498c87061629ac1299263058547c65ec8385072a2d0431f8c8723df0c2c8de4faf830244643af922b19111d7e2a2875e97af094437849d78e4e1f1249bc61909691d7e49b8181223214f44eb46f98ebe1be2378c6f10cb124de0c0911924491bc67d78816830324dc4358181064a2f5c3788ea10272481c1a08251224246e2378c86b030224dc8ef926b0a7e326c5a986f1128931c629f8be897af24dc435922a926f06046448c710c7a32142b98add236629aa378c15306da37920c0c54503011ad61b6833e830321ac19281811d4204e41a08251244a49a431f86f10e62205c8f7418190d60c948ef92751006434c2868bd724d249cc49b92250c7e3e9411091f10eca15cc35a865504a20d0409281d703020d2472e5275a3be21ac1c28bd724e7489449b926904423b9a938c13906d90f361e783cd18151a9618786a5102d49be1298a768e5b0c1c39686f8a4db02a40f3526ba1f605c4014833323b948de1859236a4d3151459f52678a8a4702932c5730be1498e9318816a26344c48ee52638dca1cda63ec5450a7a31f263cc5450a7a31e2396c72d102d) (ReplayFast.packedGroup 6 0x9de4a784f9129223543d087d7051e094412988e506464a0c4a88915024a0c3c13b89430c7a194c3b1867b0c4a12dc1768939226e05240a39123005e230c8f284e30a862512176c94309b219f41e583cf0a9a24b469588c284ef23544a7828f122a254412892830f421f5c176893904ee181c97e42ed8646452c89b81490bb109de17680bb09f225243238593129a451449284110dfa13a42ac87770cde09dc45546fd85da13e44a488d5051e094c47282512506164c4a69145124a10448a183cf125a0f2c19187a10fae1bf42c2858713ae4b9c01749d78092050c16b82d905e20adc84e831b072a200c89e84828dfb191c31b9293249e4744017804922a9164e1918583229214fc4a242ed93ae2542147c4f9129223544a889150de2253c18784f91292169c4eb85950b26189c32987630da619ec148828f0c46189407492f505da124c34186fd0c21498e14a9262817702ec4a85333848a176a997c253102d362e1e2852b08d102ee32387a10fae02ec4a685830c2617fc3798d8b11ee0c8c31b83c5213e4034027823f1b5f04540174d8b8176253430985830bfe253c48a863f0526194c3ae86e10dde3e7c48282a71fba23941288f9c8177362c27c8949017623dc5eb909e8177241427c89490ae6253c2d38daf0e4e450c2c98251007e0cf448a83210c7e0e1c329875d0eb61d9c37787570dd21bec7cf83750766224c99782dd0476043c18780ba9b5f18fc6d74d8b89f225242b98d8b0e62164c1288fdc8cd714e43358532a65b18dc2ed90192659418600c9060a65b0bf41ad827ea31f012405a505b84a61bc227cc8d512a2253c27c857b231e094432386590ec61b4c33d932d051e188c136905aa6630c9c19e472184ca463a27cc94f11aa4cb44a8894f0bba19643b1867b124a13e449684bd0c4913e699884d70af61f5c3d085dd09f224e427284e71f6a218a27cc91512a2253c32c87630cf61b4c3ae872111aa249427c82510b3a099414888e5062e3e842148f0889f346141e584f9024a4a0a998c95111aa253c2bd86590ece1bec3238637265a2454997c323064a23dc90a8904a65b0c3c48a52e587da13f274fd2e5005d38662e392e68423116470c420b841608426e3c6470c26174a682c4e92555229613988a499fb371c6828cfc9b8f371c14582891d59371e74f828d1d8907de0f981eb03ee371a66fca15061e2b92078c1f303d6337a020c04101e1447688e9144a35346a41c1510988aa0f221afc23d06be4422001c49d00054cae0f780ed0d41364617d82b69b0f190c13988928947128c20e46819f3e0e1c34046c79a62361c0e58d908d271b1c349406d806a01b2994cd1102fa37921accddf02fa3432142c28505020d6480c5327804e0fe2992c24b055d4c8e104837b20a94c861258ff29b6f07bc6db406d851a01b2901c3b5092a1012037c03100dd2cae31f863d165535fe250920286eb0c841ba4ce3841606f266bcd7f19c6335a98fca01118e08844dc531d81f208041194245848a0bdc13f531b9c2e0114061903481f703ec95bc2f3063519ce907820103c112a608c92b6883f03e411943bf89520efc20f434f80b601741a740bb8ce602ea98cc4590a714c5e0c39315822205c2989c2ff050908361068172a62312342635017a51a00bc097833e82cb0dac191901702c94c3e0a08500a61b05b4291523d8c6214d429c83c724794c2e2558460a613051c86f53078272484a982c453090d4c0e22f8532908f173422147358ae61c9c39a88470b2543a602992b082cb0dac0b24a5d88f643a252dc5592165296652c8a5b0c122972980c2ab053e0512822c1ff011a040482250c383b207fc0de801d218541ee077907a8d37016434d52ffa0320a0a3e5c08f01160b443e5518ba5663fca883c08f05ee036285dc2b3055e09342fe4eb39d6642ec3a14d7f82fe05f46bf50cd8afa17fa7b0c23304423a0603380631b8a142c7404d018b06435267ac17d1d211f06317862d036a43343e048a586420d2a451c4251ec12276324806700c613a42ac8522912f05ec0bc8cf48fff441c03847d78ffe1f5a449c321070e0d2a423d26504a20a4c16947ff8ffe181c45192ff114920a61818251050e34023ffc06500ce20a482788931146229442393010ffd20a64518829112e02fc067831b061e0194761830f00ce3c442d48f1e908f228c414830f017e033c18d858f00ca0d14423889d2606462c2f08ec4a607019c0328583206d211e31f88290002211c92f84b700ce01848dd83cb087d4c06033806500c6193c98085db0c660da41c286590ece1bec414830f07454c0630392ff90524bf632c830f22294bee1f38deea5f3173494352f786d60cfa7b6c5531ed946fe0568486a36f46dc8df485b81c2216a891c02d22451b9e02d86e6a00b07ac802439183de0e42003c05b000d4bd6214803700dd4bce02286f69fd701447f5814aa22718848898656a4a7494c32952f1a4be28aa1fbc05107ed4bbe1288594808f011c03e52ed8bfe38942ed5211811a022c90852eb8116024424352e9811a024429c486590ca34a2973c16923014b9675f9292a5c705741b35215870e0e8a0adc1a50a161aec356815a8ec34854017812d036213b43b040f181e202ca970c57f07be167a961c0c104564b0a671c17f02f2338a96fc6330c560d9296ec5cb0c6d)))) (q (q (q (ReplayFast.packedGroup 6 0x3fd288ad1150ca54eae2bd88629d9f09cc7675365a6ca3dca9d4c4e3238a41029d3c45507ba121a9d2c36b202e04f480653a388b2180c30086310cc214ca9d0c55f0a6e14cc104862d0cdd415629b853320aa18b431890570cde43e4302455b8ab64a629cfc6130de54e7632592a6a737160c2c382b6a7330994941539788b219ac278814b00a2012489f53958af647329c9c2ad049d40661b2836705fa40629c8c30f1e014e3e31a84e509ce3ed49a584fb06814e3612891aca54b0c8c952416582ca427a9c5c3850cdd31c6638802ea7130c843ab53878ab213a440245ad8e9e1ccc2d6417d82fa3352989c5bb2625446e1f185a48d331a6489c816922353a660338e98a21b126488650739a6a37b27bcc0e300623de48394cf9806200ec01e8cf8a70b0f0c20b5383803200a40a551a78186469a9c0c143026617629bfc4a108c140fe027804b03c9016602c828b05be40fa9bec0bd018e08c29bdc295243d42b608b90aca6f3167c849857f22a929ee19192cd14f5477e43f91dea6ef09949404e87822606fa6a9ce8708e6354a058c04901614dd61e1841aa0930c7c8244e5789e213bc7da4e51845e39b2727c02d055e0ad417d827499df162c9a94ced99da33bc67882891cad33be146828719dd33b67288ced0516393a348c03d01be072c34881a6a6e70dec35152938052005c1355261808a01f2924c2a705ad456e25f8620a2030f1c233506984d240ca6afc1431abd32a60a1903299370e1c10b8ee698ef194c187906895db4a341a049f38c6a4922444c3ef0a051f1631c863f0c7618f43e287d719362d4c6528889195219bc57689f319452bb6191857b21fe498494992550a260d042d1905922b527ce31d8ca519521f1431f8b530c7219bc444863d19361f5c4f98aed09da13ac2899059005d2bb61919145220200bc0b488c3268e147a4f9c62714ee18fc5a9937315da0c8c1319351068231dc0a1854d13e532a653b8be9070a32a418787fca6e7094c261537186d6427a9b7c585082617429b6c41122ed49d60358d129abf098c81947c59952181c5f487c50cf6188c1878a769ab3158c93a42c1858235946ac82bb1abd4dae316863506c94da694385fea6cf034c1405365a67210a468d431980ca0c62994d3291cd94d8e27092e4a6c30ca409990daa6bf182431043e187c214129aec2ad210a424a1a4ced5069238129adc62f0c5a051c281834125df0f2c9775359802e04cc91c5357854e180a9aac149238a40ca9a9c4590c054d46131814906814306860854d0a923222915c02f1f4646c2912c0bf244204048748484a0a748ac9128c889d5b120424380f7015d17c630485790be13a96075905298a314a462842c185823b7415f8eac85830b0415e8ea4a13303b484c510d876244329a7c0f524454d3604580a9070144ce23e9132a1fb030c13f4319847a440a13cc2f1063101c613c803500e1406680c8280a0c701ec87e9062a0a70b8c8294fbb891e108c7dd534b8afa168a896c1f122590bd608182f4823f047c0909346a6930dfc15b53478b8e173c31b52dd8b8a4b728e8c6690bee18da218c43120e9416619691d123c9100e24982ef20a50bd617a9058800f001c201534584960ada9a1c5830bf2174a036c0e700d9101e359870d080d4d067ef8158a52b142c203431985920c621dac3b508091c5e30f8716a05b046c94a4071a05a01c2264c49109914cfe21a85c121fa1062881c3bd22054cf6107816e80ff10ec03f4d8b81d201c26bfc4ab1b1505860b083649adb11e46bf45b78b6e35b299dc0a103cd4ce699c8d17084e3d7a99cc423084a348a99bc33d201a013c0a55311851a3af23bdc8d103851a66328851c8103020417485ed09321dec34c504381c611c42469043012d418e00d841885cf021c173471980a60ff2227c46d20c617b438c8711089d418e2369310a087418c2634ec9a086001c00684029d633ac476482891a2523461c1820906f922d646888b49cef372473b8e5ea66b15142a4896891a32344110821912c52346524821712d922d646a88d1043a22d268cc42708463462848c1cb21214cce27091cc9ff304e46c24d3f852a1a06185868090373e947fc8f9e88970a54048808b011e023404a8d5b1a7e112c0d1881a8d8f003c36351fd87da4baa42ec3e723f92166999885d0a7a2162999c5410a8e222297ac08b011e0b52935c14110e5481e045808f05ad0b9e17386e6a2d70244047916a8dbf18bc31985d08be34b2c14a85f10dbd478e71883e325d5353e3178d4ea3ab1c34995501d811e023480e519f8af64cca7a2c3ed1e8a218a8a2c64723c526868a289a50a8a26828a2c5490a9a2e4289ec02b09de338e29c8ce30a6526c65ec8549136143064f78545140d279e2a4854513cd425e84b8ba10a92268a84bc5430a7a2692653d1d50a92150c5f44c5d98ba481c653500f811e02448434259854e09644fcc2d701ea02c212fc58104be218a4ebc9f91406150c65349459fba4acc027873489bf03a473c4279846e0a2413c401189be00424a1c7030dfd11fe23f90c09273062c28e492d882a1482461c64f06d122ae84b9161082217a23d0c5830bfd1cd615382ad04d516b632185ac8dfb160c2c9c6130bfd13e6169900f21a50bb61c38f9f07460a4c8cf428f86061cd213bd26b195d02ee13b836d0175) (ReplayFast.packedGroup 6 0x40d4061912f01fa02f4083823d00c20d4408f843c895b0f14966411f8816047c0174351813a011481a80c3225e03f408385f900c2011481a80bd018644bc98d84ad06a20cec04e903d0c9e03f406280c1020e08f421e840b082200bc7b387438aca19ba04ed31b095a0d4481e8045206a030c89780fd01b6031406080bd20ca3f940838421047a01842e085dd0b6a16ec841833b05720274327863705aa4d2437983c5005e3d9c24492aa813b193c04e868f80560484753409d8b4e00bc1d692cd09de0f140df81c70b8a027469d45c59a6a41cc2e28d36895b12b498d83232636011481a80c3225e193c05e806106ca1a3c2ec8113067d1a3e02290352636030c897864f018202f47e1823d00c218dc19f81211f461a9c0a584ef216a47cc80d44ad808a40d4061912f01fa041c25685bb0bf3173421e44ad891a4c6c0229035018644bc2d380fd01b64194083842100c2422484182b90646403425683ad259a448c1e281c71a66027469a90730b8b11dc6fc409d813a37fc189868f0e0e10146fa44ada636011481a80c3225e193c07e80db018a02f48328fe51f8608f435385b50b0637c47008de11a7a37246dd8e091bee12b401e81eb09260b8c7d844ad88d634d42318ded08ee34da246d31b008a40d4061912f0c9e02f411e80610b8e102c75f86a7067d041e21c8106886f05340f681f703f6384a217c70f13a90ed6327823d0ba216149d24391810e02247774313891e124c2468f7082f32a4c50f830b14a5041e21b810702f2380421b8db71e6505e608392b902f20bfc70b900d1b6e38120bcd2b9008a08f41c88179095a108421792b9020e0c4c6dc83b5085e1b7c19f43b59b72169c11e827f05b6407c247805f20fa36dc6e48dfd1bd602248ea83b4895b4ae411e8045077212b42fc824504fe36e406b85c521061e84231847d05a917161dc85c48bf34ae411e804507230e4417345c587c6433423144ad87720114030823d25620244217928705fe172c2e28e171dc23afc27884ad24620f8c8ba8e0b210505e682e92b902f10c4e6fb8db71e59041e0838e9320fa3ce2173cdc10501041e95c842f084201140308db506260d140839135072217146d887430d661c347bd85a7011e36cc24d83b90bf23b846bf8f94820f10842178db506264ae40838179a2823f92083cdcb225e10842178db506260e4432785a7068a08540a692b9008a08f40308e1514ba0f8c1918e97206a02f48818107095a05e481e900c82f303b40f68db102f21d0c7ef82e69d2f0dac0cc4e15884210bc6da83132572382a173cdb31dda3d1c7b7848d05cd36ce2478db29c17450483282d487234ae41c84dcb884210bc6da8313257201146e0c0c3228240d2189c0ed03da016c11e824520ba09fc80f8db901860b6c17f85a71e3a3dec77b8f4b1f32123c04383a10c3e100c189870705720af46d991331af136d621b8f8e9b670ed47c44d7d83961ed236cc18502221c8c0b743918db210bc6be864f0ba2160c21b804521060ae41a28dc1228240347f29065207a36dc16a8ec106de3a4c6d98e011bee37ac6f08d3d0926017c04183909b6736c485c8d789afb011484182b9068a36d46d98dc12282403474b90651b6e35f485c8e089b8345047e146d98db210bc6f74db7831a0d5c98d4db586763cfa674c4fb1fa133762a391c885cb08ec172829a81e303c467481ed19b9162e2c582a50bfd07d60fa81f303da07e470541f59b6a07ac0fa8dc09b6b36dc6da4dbd9c2a372c0f58dbc9c2b07cc0f68e14a17b0a9c16a4c69a52a277c2a48c68895b12b4943916709e24b72844c5dd0db1418e0dd8f6789e2048a2e0c435267e1704016906301860a025aed0bd21512d365968b5d08022d327aec0c101aa134a3a0d0130e82487a772cf671dca17b47ae4dd3a6d63f3a6d7c05b00ba374a38bd0fd00f51a9e03080431b5d073e274851c8217124c38b40e18072038415e810b039e1a9a093c109024e40e2242c323201a18dc27d90888133121404c8480a7870a941274863a5ca18c443153c19a924efe1f185e6a77b062c11740f981f21a72993c015264d4dbe319863102d2048a98ec65126394dae2579180a63b147c43cd36b05fa21e2979ce290c3e3932040c1cb03d6037c040407f81fa01fa94ac5470a9e28121bac38706e9364e6c988971b9126c64d8854d0a8a26d24d2c221042e2692464c4e90ab21ddc32490b10a3922fe4648bf51406085c4a6413f917e26b411089c8826304c409f802e8937126c94a513d88aa44f294dc205046541ee249907a9df700a477d49f3829227ca805c64d26dd371e166900a94bb011484140dd8b06371a037c0dd00dd06260c4931c8943128452e510780ca441a0e2c207038911fe07b847ea247009c8914ebb9d7617a294bc06125e547961979296872303ac1c84efb802e4a6a196c32d23c9027e04f8efa87830edc1e08502839303cc0e446f7809e1bda9ddc28305020d1416d86e6a6cb01341dc847d07f142d61bd80c10186461c85a811326753f4e2978fd290f318b443c5339a6724d947a953b98c5618cc9ba53b787c612029dac43b087234aa7e3cd111f8e3cc2464c8c9043208844dd48c99192246a9d9c303096e18929d8c3870f5d191632284010ae209cc2d753af8c8622929d6c27b049d1ebe19087ae9feb192c8fa832b072a)) (q (ReplayFast.packedGroup 6 0x6940d485dd0672056c09c812f21060ae42da85bf0b4e181c2e0843b00ee05dc0c78079029a041c210806102aa023c13c82451b8e1a9c1a28d3518e217f41d691291d820e4c883848b05ce101438486af2072391a173c2e71ea10dc671c8e271a8e42dc72141558b4e181c11e87a102aa02344ea877b037d05567c68e4703e6016c042810d06e23ba47a88e7f0c6e35fc7b48499221a1c4c38a86ad0d420554075834520ba3c3a1b8c49d1ebe3bc431b83af1afe10147c087050e2244320abc40702ad07de02d810b1e3507d604380851c4106a611e8079029a056c0d28db9254602040c992df031e095c2e08281263a21e406b80d301920d1489a8607087605dc08384210c9619bc35385650792149429781f7029a07d477e8e2f00b6021408690390d561ab435c81a906e212747528e8a86e33ba41b88f4283ef4a8c0a681f5226a016c24981f71c52021408693bb05ff03b473441f78216021c0428e1a834b056c03c814d047a34dc0d2815b00f2053411e81071a6a09f43278045010204e4097819300ee063c0308395073a31c40de81f701163cbc7198f271cde35ac24381cb08e61ed20fbc5d9005e03642058faa834b01140ad8081047a04bc030827f01920bfc2ec9257005d060e7358d65039638aa0adc08106764c6c0229035018644bc32780fd01b6031405e834501021c8c8328fe5031e01e40a68107084208f4030848d0b8217742da85bb03ee420c19c836513aa4cb435383c5075a448c0e385bb0b6a169c2b2848305aa17f4760836f06f610dc253815b0112173c0c18f91034a3dca2e7cf651ea60696171805e82b73dac7c3815b1c89060e02d846d034a480c7be82e30305069638287070d721c6c0d2907b1c99129e7888f091e363c5478b8e2908da3142246c045206a03f4083848d087910ce1ca8ec085cf016c7878d6f1ed239fc171849903da42da0fbc6510a3e460431a860e810308f40408db9008a0b9a040c081047a041c0fb8433096e0cd481e8079029a011403085cf020e07dc2538433096e10f26bec1791ab70c1c1878b0a894f011403c814d010240f411e8d35206a031406080bd0c9e0cd403092f90822129a69ec087010602246ad409d93aa027250bc0e301da355234fc30f0616257a344cfa30a05173e13f86890192035c17f8809087a173c253c5c7094d1a3e1858a16886708f4040810703ee1a7c1b5868f0866011413f807905fe0b6c06b903d048a417403b907d0b4e1084268902321060b542508f1d07223e647a58e931ef63d8c0fc80eb0d930ebc02f469f808a40d407e868f9f1e07de040903d008a08f403085bf0b6a16ec19a81f7228240d405e80c1018a27543a1860fa49e3a7a2e5cd631cd242e46ce41f7810208f402283350b7616d42df903d00f20534030827f0d12032406b8809094d0276347901a81030cfc040832326350206040823d0b7610ec03c9141048a417413f901f0139046e02d81830a163e347248f9702363c6a0c1cf731c7e3df4788811b810a042a04ec2db0b4e016c7988f2303f23cec77f84930c3e03bc3078edf0d921a7a040c23d008a018419f832304fe032417f85ca80f308f40228061013a01e404081851b6e07dc19f92b302360c8c13f8183202e034c17f900b02e907de0c281f68103027411e80811a6f36e495185c58c961ac20fbd1411b71020603c809d047a011403081f7010234d413f80c90b8a41f40c7833f0b971b7c205928c8b8b08f404e810700f2020469a85c520ba09fc16d824503ee169c2108dc90b96378470480eb1be237dc6ec83af010e017a2e5c1ef1bd5017e02f849d20a1171604e823d010234d4030804504fe032440480d701a607dc2e785c708164a34253c9d50e8502060fb823d020e01e404e804500c240f480f835b067e3a840c780810866102c80b808d0116024424185c51a7a37246be8dba810342241da9083011a023c045809122d60ae47048d3d1b9237f46ec80811b7507de0838079013a01dc022806105fe385c191836b067e063c6f785cb0d62173421e82ff2106427421e84a703ee0e7406c41f785720234047808b012236ec6f88de11a7a37dc6fe8dd90cda07dc02f849505ba42da69ac64f0d6101e603c8db90c9634d411e8079254636e404e86b186461ac269ac0791b720274232c185228101e6232823d008a02742df83232282050475085b500c201e404589d5236d34ce31e912080f308f404e846500c201e4638c091095a4e9203cc46500f201142ee809d06d616fc191836504fa420c2dd86f3072a1b342fccec105a9119603c8045047a16ec2da85bf00c209fc80f80c901a6035c4048465067231c44ea85f888cb16ec80f85bf08ca31c62a9866e88cb0184022823d013a01e413f80c91012035c06985b500ee16fc2fc84650462066419a89d58c6e0d4627883509013202427590248bf315947014465847a09fc064804500f216d404e85bf00c2119483e8de488cb06640f08335036618dc1a8c4ef005d01e611e80450bba420c2dd85b5013a16fc2e0843b020e018403c81851b6e4504959833f048a417413f81830c6a046c94687a101a6035c987817525a2146416a8351276a11941aec52f03c10d4634b929f236d047e5b58c07070e2eea04ec09d26360d746db8045206a030c89780bd047a018419f811118e21b6204ec09d008a) (ReplayFast.packedGroup 6 0x49841b58045000e01ec061912f00c2498405e823d0e2e0ed474d80fd0c9e16d404e80811ace0114003807b018644bc0309261017a08f438b83b501f2036c07e83450c9e16d4006809d00f202040348177010602e46c78e8f0212127437381f303f607dc70780b71d1902e6041800724c205dc11e80450e2e0d1403d80fd01b602e424e8f90817307b437381091b3d01a603481931f8d02762ce914106761212040c045000e498411e87171d3602048a081931ad1020611e8007008a1c5c93080f900f6036c061912f0b4e003403c80830102027205bd32d26e647cc351409d891e05dc1a28e7d03da1b9c0848da903263c92040cfbb01021c142c7868d21060ae4854408188ee00f421183af1f76250c1e8407980be0114003823d0e2e49848a081931bc90036022800700f6030c897806124c202f411e8717076a16d403c8081001a02160308045047a001c38b807b018644bc32780bd064627549308ea10182389404286371f4e0dfa040c061008a08f4003807b018644bc93080bd0e2e0ed42da80791f82053469a8081010b0114003807b24c208f438b836b06462974061912f0c9e462c2868407103101e603c800724c2011411e87172282064c79d407985c601e40308045000e01ec061912f24c202f411e8717076a0ae42da864f068a3f0407c8e9b010a0d6c2e58407072a042a042c2e305de3c1a03cc0071f8201e417782e3010a0d7c7834085800e3f046ef4079800e3f0403c8de31b6e3c0a03cc2e11c0e0d7c7a6400d801a01e46db8f3a8103020417482e31db5020678f82dd1df101e60038fc1001a376c16e8de280bf0114003823d0e2e1194930400d800e3f0417782e905c637541af8ed6800f011411e80610842041c03c814d0102056c0bb80770326069421d85c1000e0b6c8978e170b4e16fc2ee85b50b760d148418139067234d402f809d001a022c16782cd0d2e1d2c23584ad017202dc04283b11e220b7477540858e121c1c357871b20724bcc263400d80c2011411e808102b6064c0d285c1000e0b6c8978e170b7e16d42dd85dd02720ce403c814d1a6a0274210817700ee10ec02f908305720d142d38107001a02147be8f651af62d741d8408585d20b8c04290390d661c341d88f1104f23baa04ec48d2659021671482791c3d017e7c882e905c63bc413c8f16801b056c00382db225e385c11e806118e1001e07d8006801307ec28593410935001e004815b010208f402281a5000e4a8c2ee8139025e050484185bb0b6a064c2d3901f068a0d6c1b0843b031e00342a985c100f2053429081fb02ee041c2108061265a101c246809d0e960eb402f869708d6046c0ac86ab0d661c44386849b010a3da413f8f51221a3ba202fc5bb0b4e0d140fd8177084234f40758155010a285c02f40eb9eda177484182b90b4e07ec0bb805b084209fc1b882e7021a142c0ab409d804e14dc2794009810208f402281a5000e4a8c2ee90830b7616d480f835b06c20bf400685530b8210ec0ad807700c2371c13c8407021612d43af400782b601e40a68007226a34d41224007834a00342a980070b7e16ec337400782b606942e08079001a07ec21d8081032605dc0c78421047a095c6dc8281250e0d140698009013a1244042850b000e03bc17f4085810a03bc2194085892207ec02d80851c8238a47068e1d0c3e021c264409d82ee3cd477e8f29093e07ec285800701d63a2a006c15b00f208f40068db9254606a2004c1390139001e7648009000d07de0f681f91ce506a60a685c4813b434c877400d834a02040ad8193008a08f403085bf0b6a04bc09c83390c6e0034046848d13aa091480f837d0385003604e846b0352181c0228421020e01e4040818f02b605dc0d2843b0b82169c2df85b5047a177409c83390d2e07dc249839303da10dc0769083001a0d14122905d0706042a006c05b010a113c35086e70e1a00342028e3b08e2350a227c08301123512042c085209910de040823d034a0ce42da85bf080d0e4e1c98d51080f024431b83c50d4d0e4e238846d1a9907de23583931cf63a3431b81f71aa50e4e6ba81ed01be3d7c041846b08e61b247ba8f69062718dc0fbc52b09564aaa0d4c09d08d6069421d815b0102041c0d485bb02721a5c7c88f6508ee35ea0facf5908ee35ca0d4c08102b6064c11e81a8813b069421d808102b6064c11e809d03ee07d413f92871e6909fe2dd8f9083ef0694040815b032601e40a68045047a0184989827f1b72032406980d70b7e16d4404833913aa159479e41f5813a03ec0d285c10102056c0c9818f00f2011411e806102aa06a69438f3a82ab0d140bb814d084208f42d385bf0b6a16ec09c83390c6e31c424683131b7a3c7c0778f8b0112016c35086e70e1a04349018e40821717f42fc409d834a1704040815b0326063c03c8107008a01840d485bf0b6a055420380fb06720534210823d021609fc80f80c901a6035c869880913aa159404e81f5086e07da085c1390b4e05dc1a2863718e212341c9810b0763480c7dd8f5a8217042c71d8e370762113a246c08d1f5a2754743444f892638a470e8e3b1c6e187c077844e8217124c02d808503e6043408586e7086703b47334407847a06940ad85b50c0e01e40a68061048a34d463885fd08650e4e38487070d5e1c6c81c907b1c510556040823d008a))) (q (q (ReplayFast.packedGroup 6 0x18425b80eb023604a4420888110f6110c31083cb0e9a1cc48a14129896e444a08dc013019a02fc441811b04663a02075c0eb1f29046e009801d0f4e08843eb40eb896e019c03280e30baa19b4071864701d21f7c033806300ca175c8c08d4f118603ac2ea8607219103a6033806300ca038c03786470bae46040d285d51a9e004c03c8001003a02fc03088550f521df44428443088a35b4074811b253619b466c91931186201c19d81531b9e37a46fd8df51b8a08dc1c6838b092a087c3aa411b80261ea406680bf00c601847018d27046633d2074c0130f52007406680bf1ec21f5a071c7db00df1f8400087cf00261e0c8bf863b0fbe194c3b386fb0eba1cfc071806f0f9209941698293243e1f749a583e707c61f4c2a587d080df01bc3ec40e3803a018c030830b06b21b5a008c5270021033e1c392c91f3d01be00087cf20261d7439885710b220f2c2c785a700ce01842f084428043178467e401f8c760082009c07906d6000400f801310a9008630491148027038c00f800110a61fd431f801d02ee033c05f806500c21f3c18d8fa5061e1d743b187670dc21b4c33d86fb002601bc67e85e70042181c88a402180ce019482740138002214c3e7863f00ce0194030802100260fec2f48f0b1e263b146879253091e09cc26f40e3803e000442987f50c7e05dc00e80cf017e019c032806101c6212c3e785e906360c3c67e8f131d8a343c9298251091e09cc0748e79223d038e00f800110a60074000801f0fea05dc3e78fa5061e05043ae87630ece1b84369867b0df601bc8199215101901be00e830f00021dc402b825104ca0a443f482c7248a3e8491480e300de0e343438402803f046c0f981f704a2007c0ad863f04ca07e41f381a9025107e600e806700ca1f4c43a81f918ee44548c686070bba17520adc1f310ee007c08d821b0bba056c456401f83ee07cc03c833b003e21dc1f090df10ce1504447401f823607dc03c833b04a2007c09483e121be06a41e5863f223e217c2a0888a835347fc11a401f823618fc00e8013003e07dc13582b904a207cc033806510da1f4c43a830f0352445432a86070ade40da118d11f114d086e03380611c5907de12b81f703e6046c000801d019e02fc032806100ae09e4235831b04621dcc43a87b70fa621dc1878ced1f4a18fc88a821d04361d9c92984930df613141d1871d07164caa13cc25703ee07cc09487b70a9e215a12bc1f7046908c60fb80cd017e018c03081410462065a0fbc1f303ee04e41a088770c6a3ffa0fbc1f703e6046c00e813920660d0431a8fff10223e941c3867883f31a543f641f783e6007409c83410c6a3ffc3e9830f10e907d605682d882b7056c06780bf00ca1f8418d8fe282b722cc00e830f0fc104a603080630282065a08dc1290fae018c03081970282046a094c07903221f5c29e87fb21be046e2a287f680f304a40f980790f2e41e40668079017e08cc09481f30f2e1ea400e87990cae1d7408d86ef0f12056c0a381e1256606841ba878c82b704a403c87d70a921dfa03cc0cd017e01e40ad41f38a8a1f5a0f6c38707490676192872c825304a40ce41a984a221c43f691ad04ca21b20cec06300c24ca20adc06300c206720acc1471b2e140a03cc231027201e20abc5830bb5046e325917a81a31cd4869401d906e1f3406880cf017e0c6c00e806500c23b4a068c11b01a203343eb85650a8e208440f90ed02ad046e44e88270a7a1f5a00ec8390aa6207c066806700ca007408d882f0c8e056c8bf85dd105a1f340d2883302b2181c81b866f0c6218cc21587d7104a34cc2aa825104a6209c1a087e50a6a0b641699129036a45620d2c06700ca160c309903682b3046c417881f02b6177441687cd0aa615cc0ac806500c6018431e8655222a0a3414388290a1633820adc11b105e191c2a9806700ca018c03085d522ee175c303882d0ade10ac412863d2516195488a828d0f99046e3eb811b0c1220cc2a99111104a1554413815709c620142a388208237154c08d8159a222209208dc5a7023618ec32987630cf61f5c06780d10c3a154c8ad85551042209c40284e302af1514411411b8aa6019c0318521104a019c031811a82ab0194031836d0646230a08dcf7d0a16381a085c28d1a05041e0a090de81f7014492340eb8c7a18fc3fc409d813a34944518f7681b718cc31786350bae221c36f407980c201e205cc053215502de2fe860305f64c9204ec6d51a323472042c08516e612fc5be4085897613045c5407980c6066a02fc387114a19fc809400d8dca4b2a003c045047a001c03d871724c2030c897800d0c9e02f4030832307864e92006c23d008a001c38b807b018644bc006805f00f10206849873480f349843318d3480d33d8c7bd84231f1d016e1878a54801b001c9308069001a064c795400d80d2001c74d8d71010201a403c800d008a001c03d80c3225e018493080bd047a1c5c1da85b50c9e05dc1a280db01f2020c02d8d8d1d0a042424986e703e607e40fd8e0d1ce202dc741405b810201a403c805b008a001c74d823d0e2e49847e0807b018644bc3278061017a0ed42da809d001a05dc1a280db03da02e46d68da71b36124c23b803d0cea0ae415e80851b2902e60f6808302123acc373849303e902060348045000e01ec07e8f7280d30114003823d0e2e) (ReplayFast.packedGroup 6 0x18d496d90d903c2094410a850507960b3c2ca87370df60e945e18b19223d0b3e61e82cf1781143e02d81470406142e90792db09fd137e03783688407082410144d589fe18d435a411b8c0e046a266c1bf1d0e4a4c81944c9985e14f461444c787861e7a000c0010d11131600089d486a300041a844b58002183a253c0010ded04c60008130893f00049c7449d80024e9224dc00126b912660009376892b0004576448f8002395a246c00123bd121600090ac88e700042ec446d80023272232c001270111460008698889f0004753443b800229ea21bc001269910ce0009046885700048814423800243a217ac00105e9101e000922a880b00047704403800221fa1e8c0011ea90f160009016870300041c043b580021d821d8c00120d50ebe0009290874f0004958439380021bd21c7c001254904d6000813487130004946437380024a121b8c00125010d8600084cc86bf00048f6435b80021de21a5c0010bc50cce000908486630004891432d8002442a188c001222d0c16000874a853300047da41f980023eda06cc00101b100be000802e820700047d1405b83f22ef460b829900b630640818c1f1832308402d8ea102722ca481985e914aa18fc12891ad0caa31dc60d857304da037460e4103983e308460b8923044219643ae87670e621bec2a386d718122b1c0568103183a04a4924938d1835040e8a188170796094408142ff861e0bf610b83aa85df162492a42e9a3ea12a41b241f983f20a3a12bc5e9045e04fc74941f984ae016c88c81f8857f04ac86a4257851e095c2a28c2284af48d412b805b0a7e15146138c35036a18f422882bf028a30c405691bb03c60f2c910910e857f0afc98c80fb09de0fea173c30725950b8e7ea85da85b746243cf42cf9dce2cba15fc45924161352147c54d0a8a272213cc295245d08361aa820c80b7016c61085451869090e00080ad21ea34ac8df904503c9016e02d8c1f0a8a30ca118c2930606423202dc231246a090c147855904f22ef460b8c130c7a016c14cc549138509e62ac855308d615342a289c9177e308c26c863d0ca61d743ad87670dde1c9437d850f04f22cb432987670df61d8c33d8849108a09fc7508625124a123c7f884c520da0e8c38e838926550a3e1189235048638c414c8bbd182e0a3c59485491386016c31d863d1836304c274913908260cb43258323254203342e48fcf201a0d54337405b851e2ca475089230442016c8364299848648d414c8545177e19643b386fb0ec619ec325827f0c460e8c303938a853315142a68bbf165a27247d2875d0ece1bbc37d8278851f0c847d283870a921d743b1876722a2270c377867b0df615ac1b983a31f420a4c181908d158d09fe1878a5684f30e1c7cf83a305260c0c185908d159109c61908375070e44ec80283a5021a07340d386b70aa1095e2a28c2e84872dd42a28b788473028c96142378b064bb211ad083273900360068816846307e460a853d182d087e05682d6843719ec147862284230a547ce41f98a7e151461341039a5646fc0fa810322e507de6e68253060e0036006873683e700a491641a99f724e7a0d2c331055a0df20adc33302be418a0abc805042218c422c9353264614da0aac5e70b4105462f390e2806f00dc34d414f80020d44981802e825700047c141298c26340208dc30f222903be2ac851c81d70a8c05680eb07760f1424340eb80020e04017837b25ad03a696a81e681c70f6c27e409786f6070201dc03b057e08e404b86dd053103360008143251d02fe07f8ed080f309ec37c4071822205ba037d02d02dd019e2bc83a680cb09946d2400380060d02031c14700064362030c14721b2007631a84fe80270c84138838f0695000600e80650fae08840668013017e08cc000806300c233cc66c919300ce0a2472a4067867601e2032c01300ca1f5c44e853d0f35019600987a900261e6400e807900020194031865706da1d9c191864b0df60da41c283a3061e1e9a02bc6092489000e31a8502800301e4000806f01c61f7c074801300ce019403187db0fc20db40aa80570c9e000c3ea9111230219b475d400381c60074000806f0fbe1f8402b84b7002603a43ec87830c7a195c929875d0ec61d9418283110e6219ec39586210c0e03ac40b8251000603bc3eb400380ce018c03080031a36142c672400380ce019403180031d9a37d475c815300e1000e03280630006142c6e840ef844215b202bc079000201bc07180e90026019c032806300ae03bc3ea9111230219342ed866d02a903be000806700c2213443e843f0796004c3d180cd017e019c03180610c9241e428f88710466135c957867c81d31f6c2ee87ce80af00043e7811b01d2019c030843f0796015c0d287dc80af18f432987630cf61d74398806f00260004033806500c601843d18243114e08c42c886230c4215dc2ba80ef00ae346c6818ce5091e0544095405780ce018c02b80351b161ffc341814f0e061ce46fa411b81d2181c075c0e3002601e4033806506da17843ee864f02ad03a631e928900ce018421f83cb23761f62071c06f00260004033806500c6018407185d50c0e069432391790bae460407480eb088a1e444298841109e212c31e91211c0a3b54694911502a6039c03840eb81d2019c031806501c6191c2eb9181034a45e42ea86070002)) (q (ReplayFast.packedGroup 6 0x151c65247a9951628a450d8a3b0eca29321c7c38f05a51e9e13081028f47051c963806109fe139c14c479b8a8632b23ccc79913be15044fd47998a9e150c62f4797999a2d945818bb10eca2ff23c8c3df064e0caa3c6d0331fba1e260a0836c8f07153c2a18b348eff2b5c2a38af48efb2e942a38b868ef713b414c4779828a331c5fb8b6115f61d945d547738a9a15144b647718a9a46ba3b2c29510351d860a289fe8ebf107c020c04103cd1d569338faf23811d2e1ee859e82c30e740b0473985ae0b4c07a80b08e6f433484384618c2a1182383d1350e0d19d6325839523e644d433a472b822a052a393c04b009e079a38ec3b103cd1c6e4b18a310346291a38bc3ed0b3d1c5608184fc825b04b43284713929e151449f46d58daa31942a58c828e231c44643854718991c462a292428e1b0e14914470982263fa2383c28105e60b4a382ca850a8a29c2381c0c301ae134224cc32b09311be689a93688baf12a42eb46f782d20da237ac4471d52065a372d31f042e08744a5438fa3420b5209fc13f135a25ec8338964833734446d0817f1cd9066614c857f071d03e60cd80f903311b7e2bf8dd2850b0bcc14246dd9fee045236ac5450a8e3122367c02d003609aa33bc67709561ae2365c54b1901156e274855a8d9342ec30046b989c619aa359c1030c6d084e0b582128d5f15142a58a608d5b15044f146ab89c618da202c10308091a9e94984f28663006c19846a18952200a33cc6c100b50cae0a4867882631394081813107de1412174c32b05d1174631885130ba11a6e29f854517411a6606681e68d2b18c42e385228bab103c2ea468d8a7e32ca344d0830b9d1a1e08981c28cff0f0c2214679826e00ba197c32f25c519d6195865506fd195e19591f5072a195625483688a130e54284465183663d9a327c61b0c320362310c5470a8a298c2ae8a6c8c1f151c2a28c468bf309440fa45e386a210ea2eccf0d08e5175e08886c68b9f479495345cb93ce15344ff4305860a0cf22e2c48523991706275846c8b7f044c0a545918206038a28dc4571d590a3e147851b138515b61e5825100c50afe1928d5f106206c415f451b851e152460b42e38d9e1b2a0f0d0f109d20784859427f88be17f20f0c16d0a42146c20990e681f703ec05681e084db0b8c379425784960ad20efc0530205016e0ef856d04ae077c02d814121be09b44e88543185509b612b805b04fe3ff42f48141206609441b590df03be09b42c885490a86141461687c50796447a2c8c1df00b609fc12b8ffd06d6050481982510bd209b486f8543185109b64e989cb131a259431f830f235a195463b9115139a15bc13686070c8e174a12bc1df00b609fc12b822f064a40742a48543124a309c10b84e321be43ac9aa813706be15de2ef8e9284ff09fc0ef856d935a15245df455389c211b213fc1df04fe30d42a489d284ff15dc0ef827f00b6154c2a48543020e309a2a9c9c90aa614f446489c68aa726744e2863d0ada0dac2a9457783be15da13fc1df04fe30cc2a489d084ff077c2c885490a8624946138217119230d4611863d04fd16460ef825684ff09fc83645758c8e11cc31b456d8ada274c4e2863d0aa6050480645538aa626340a085748aef272c2a48c2e8aeb19643ae86ef070e0dd48a881a1039a272429e89c709c64c6428191cf139d15b64ce854916f115860918889005d154e2a9854f0a92302a2a9c9c90a8e2702264c5030006139c272826304ba00ba259c6470c2619ba1fcc56101b1078686f84ff09ce03a607481e481f7437c27f850509ce13941fc80fb009a03a20efc55303c2016c2598575028a077c264856d0aed15d602d84b3027636147ff85050c5a18d4273906108560d022b6c05b027640cc1288ea120022cac578911e880f02b40f281b11b0a357c819825d080d154e0f084b300b604ec6c28d5f20663ffc12e81028967078402d84b30aa60514619853d0a8e30ac0ef8c0e8aa7016c0f08553178215b45e1455380b6078425981450aa6077c0a2805b0aea15b42bbcc350a7a30b20efc45903bd15d661e8927159630bc185822120da18ec31f863d186e2cbc612858323a5154e02d85530ada30442a38c348adb19643ae8731064a051c2aad0d904a22bc42ca4553985e151c6064551828e4aca293d3b31a5512ce0f0805b10760c940a38d5f21b2482412e864b072a0e041de800086b30d647344203870e08848b887ae83c3016c41d81e081f703ec1fc41e180b6051c10185510c6218d427184e10d46436493781e103ca40fc1288ea1042a3f346e381030a0a12cc12e83cb0bfe149c2ca87370e4e1bec3b186591786310436b8ad08a4f2dec2938c388aa3401c02d42299f66409c337419f833e066c11481748a5f184c7d9452b815a49f2293cc3b17822cbc69f8aca8a171874337420380b6051c101850b0c963a84191928309fe1384273850506320da4287c4a90ce5142e02d81470a1618b427f450b80b6080c26a926b028e19bc30385e90a1618c431a84e309ce139486c927d04a2371c025802f04ba08f4258850507964d94301850f0b2a1cdc39386e50ec619645bf8bc31afa2b449658c3e8a1f30f461d8bc1159630dc31d830b2229142e02d8fff09ab051c26a42cf82da19ca101c05b059e051c1018ea10a150b3e02d814704060e14287926b200e) (ReplayFast.packedGroup 6 0x18fc32987630cf61d74398836d129a062448b891d102e450c6f982510796238493f85271226152c488418986da2bbc1b6863f129a0f5c38781450fd20f5c31f86530ec61ca43ae87310ae6205c6f9825103122b0c3f38ab7154e1f6c92e9389157e136c2c28aba8e1f0db41eb863f129a1c3c3f4494f8a8a2fc2387c36d07ae18fc32987630e521d7439f83af129e49744ac870f12cb258c5ec470f8a9614fc5e6870f1791258e2a38bc492b305cc5ea854b178d253e5f0854b17a12536329875d0e62292c524881704a249fc4a1c545148924fe55e82191cd924be4b185491491249e1ef8388919f394c181828705a6091472c48cb919e1d9446545efa03e091486945118c7e194c3b386fb0eba1bbc0a285110bde2ab451c8cff174905c669583a724f1054e959813302e2054c6f240b9a4fe051c05c815892473e943b386fb0eb61ba431f8387220a224c1d18287116920e67d2875b0dd21d74377863f224213dc41c877504a628ca41ec63f23763e943ae85730eae0ecc3ad84f71f4a1d7439f90c70c7e46ec890803f0ae600443578253155506264918253156e152c55a417386da20f40b990fb262a06248524923948a152c52145278a4e07d21ccc63f0ca61d9c37d814512460e644ac8bb7198e08848824923927a2b8c64a923719090e6649183870a8a0e641d14923955e242491b8ba891cf312c2a38c848dbb1b740a548c58e7e051446187790a8a2af45f9937b16dd1de62a2877891872adc5f08bdd26f62db2459c4db271109de3178276869f2db414a8ab6852f494c00f84bf1975086e57087751729043e3fd821b0d5900467d2875b0dd21d74377863f06420dd440d829727120d3c08780108bdf1d941c3915315e916be2a489148a23239c3ba890688df17bc237935e87f3158c1fc420189b218fc100419b9a5e1684319819a875f44842b991bb068f09441e585f28437182410d42018af2417c20085af068e14420cdd24b075d05ce41e8173262a08040cd474195d21dd45ce42318e8208c400f48ad908239b2441c8831315229e4de82211409221689b848d0b4618cc9a844999a5e4b8496c85a507e61262420c88522ca3b2c5f847c58c6a210236fc57b0dbd0afe80e82be880f051c20346958c561a522e8c64d0ba1017e31d805e86b71d2c1ad437386e6018e41d806287af20ec1eb47a38bba1f12104c83b0f4501e62c38078812f082404b48a5877633a2451c101253522760158efa8e9715fc3a5488f89ca46c2445c0a3244901660738058910f0c8c99b449b811e126a238c4711ef119060f89098893f403c24f448d9a5e1232033c64100cd0e4e1c987da8be7087c2f991be910b26dc462822113fd220e4ca822111712206028908e86e720ec1b9487f815601448aa487d98ba450c62c91d68cef1ae423180d521de19da43dc3bd10ef01441fe46b38c8e1aca43ad351244d0fde31b83bd09f60fda0a9cc730a962ce46298153125d0e8674983a11e9521c63fd885f90da217a314d2ef02b109c62a485430a9e09c227bc573237613dc314486d828a1fea433cb610a8a2d1a42fc7790a8a2f845a38c9515ca1d945cc46b388e61aca42bc17b1c0911b640584e908d92156128833b1c6a16523b0c1450ec21ffe29e854913e91d863ff876090a718d48d88840909f13749c4484d968615145ad484b8fd2212457a854515bd212631f86530ec619ec3b28fa109822e92422d1b915b520b64bb85491535140e19388410656140c1e5882c90830c9c195888907111d267258db11d261d246944839956e2aac56c93b111c520de7d0856b0dad20ce3aa883323720a5434d483395b60a545c7853d172120be59f85452431200663c8c8087330c2c57c431187320e5c188470f8c8e1044274870e8f9327743e4854f18cd1eb63d68549100120b632c875d0e621f344ed91cb228627743e4894d19362ea2414d0eb10b213f428284e5065517161b685ab067e097423285c4904f25242a488c4904b269c2a48ba48c43188453f45858b0a102c1ea84ef2211208e32384c48d5f1abc535854714bd20863e2923b2331201e3238806903f139414c4063828e018c3d3c50304d21e9a408c54316ad0b161c292590589203672d86369013285436b8a44900f186c2e9470f8ab24c34878442f8e1e10bc2a7854318851ab635685450a9a2802356cc830a9227a2217c70f0d5a10ba402cb5b0a92265a3ffc54319451fee3fd89ed0a92321a3fdc5450a9a2812138cb6117ee09c45d54789867a1e241a043e987d2013c28241ad9006434c0d6930101b11fe67ee927120651fde222844708160ff20dcc1b90fee14dc31a820a8fef06e429c47f584c604f48194305864a0c1495947d788221f5c31a8163041614823f6c971143a025453247e997e21f962a28bda8f6b1dc44d8921513411b2e31d87b48c1f183c3658c6287af051c0ac833f07d20f5c1c447df8fbe2cdc2a58b408fc32d7c2a28b448fbf151c2a28b328fbb156c274926923d109de31a82768fb70cf41a1814307111f660668389067d1f5e326841121011f363e685490a9e2cda3eac8f50a9a22e23e9c98b0a9a2c5a3b8c771168215244c847d199ba29842a489668f9f0c947ee90d106f91f364c7854713291f264ee8a028f8b19349b645cb93ce172c64047b78ee64cd453547b58c7a18fc5a747af8a82))))) (q (q (q (ReplayFast.packedGroup 6 0x2e5a0b9ca6f0a96299209fc011027e2b0418b836d0022293c2248c048173056405c413f802220d41b6813f02b243841c98bdf07ba152c5e7413f8c7e194c3ae873117f601ac5ef854517e901ae314927e8023004403588ef119a19643ae87670dc21bec09f88df060e419c82d88f902e622e43ea854f03aa23cc163825110c505ce008806b11de233432c87670df604fc46f922920ce07bc3b1867b0f161e1c0e388ff24be4914076856b031104fe008806b11de23341b688ff027e22e42a488f6827f0c3c00f88fb24be04fc47c87a911ee1304478413f8cb21d7439f87310ae6130c8a18251079649fc2f988f50a9623ca035c011027e01ac12a86590ece1bec0b98297060e419c17e8882852f25dc17f8aa280d704fc008836d04aa05cc18b829707661f8c5518393061e4e4400f801b153e177454b807d00d6342a14bc17301720a5c82d884c852f0c5c14b8aa284ab04fc008836d14422a545928317089105ce32c87670df628b450886d70442289209fc36d027e0eec0b9813f002219643b386fb06da08bc12a83ab03a620145eb88ce84ab085c44141d3944a15244b04173827e00441b687f3131619643ae873102e63f7419e854f0a862c5458d913d0f8a1f4a0b9c25104ca205c58f413f80220db409f81591a5e43841c983dd0fbd04fe008813e82a749fc1eb826300b617a403e9274827f0b3c42686590eba1cfc39885730986450c12883cb0be61f7a008c36d0c7e194c3b386fb002205cc09f8779062e09540a985110a92235418783a307560e140e681d503a6388c6b08d9902da044c8108049016a37740a590ef0bde218a288c63f0ca61d9c37d87630cf61a7c45b801f0c4a1b5c463856b0175054e46d83b311d504fe0b9836d02a604fc3bc8317052e18fc32987670df622d436b895f0a92286209fc15302e600443bc836d062e18fc32987670df61d8c394822f125e4974288813f089224fa09fc13f12f226d4260924c8a2314443c985dd1e0239bc184821915791e4e2a48bf28a2325e44dc83090bba3c020a9c15302e614441b68e508f2315ec999415382e6054a3bcc17300220db41ddc3bb0c1709949cc888121c1144610b88a6877734bc1329399076f43843c8833c82e700441b68173076e0eec2888317052e051446545c5874603b4306860b071a1afa288c63f0ca61d8c394836d0a22497492f85c50ef202ec25f84c112421e4c87083dd0725171625b90af0b8a1ea62ee8f388ef3252c26089288b8b252c25f89308a2323542a2815911a511261848efe877705cc008836d122a15140ac8912876f05cc008863f0ca61d74377836d123a0edc4758775028a242a1dbc91d0c7e194c3b386fb0eba1bbc1328fdd05da242a1d9c3071dfd09de1848f0082e70ecc008836d04ee0edc18b885f02e60a5e1878efe82e70ecc13b8011076e051442f831706da1abc908839300560f743a5817303f20a5c38785e6852f15fc12384090f524b44224902a82e70db40b98296876f18fc32987670df61d74377836d1a5e09949cc90e126c20e4c7ee833d05da050c1db83bb07b218bc03e8caf1a2205cc51a806b16ed09de1d980110c7e194c3ae836d04ee0c5c28885af0b8a48441c981f900562314387c64d082632ba123c5dd0f462084123868f84c216aa2e2c36d02e63bfc1848ab88b5f250c52445118ef22f8213bc36d0a2234bc13290e107260cf41db82768a2305cc5ea854517c9141e5f0854517ed140e0fa80bf817e087a1d9c01106da056214bc68f1dfd09c62f38f3882b3056441d83df07250626306860b0d7d004631f86530eba1cc41b68011031209541388817104d09c61288fdd124622ec2a4890484ab16bc45e418986da00441178189115a0db401f863f0ca61d9c37d875d0e62205c1288fdd04aa1fec18787b484ab0db431f86530eba1cc440b82511fba00fc3b386fb09ea09541878923134a0eaa12ac63f0ca61d9c37d875d0dde248c13889aa83130db4008822f115a00444d880110c7e194c3ae836d0e62205c1288fdd2396329c3d884e3227a140c3c4415397ee15244de403f845e22d473640118c7e194c3ad86e90eba1cc41b68189002200fc0a982551292151449d42558c7e194c3ae873f0e621d6c40b8df304a216ac3fc831f04aa0ebc27b88e284ab18fc32987670df61c44187925f242a241425f890282a723542a288d2807f20ec93f814702b20f5c05c825104c64acc19f85e9102e241c74c80db11ae361c4a9401186da2bbc167803f031218fc329875d0e620db400881450a22205c8a18df304a20f2c2d58635063e18cc41c8507107a48443ed8409079211543aa4011859e00fc0c4836d0022054c908825524be12dc69583d507ca1f6c12e87d884ab32342a28cbe82a718fc32987670df61d8c3948711061e497c92e921506da09544308c6d02a62e1a12ac63f06da0a5c25f8895174a054e1928d5f0b8a054a008c63f0ca61d6c374875d0e7e1cc42b988172286431c1d7825104aa16ac3fc831f0eae0ecc388925f09ee136c9d8801089b72e0425f8b90859f0db493f814707ae498416785e91a26379c0bd8da2807f062431f86530eba1cfc398875b06da136c0a285110ae6205c8a190c704a200fc2d59211063e1f6c41c84f7075a141c0088a3289b718fc26d8a7f0a8a29b226dc6530eba1cfc1d786ae8313) (q (ReplayFast.packedGroup 6 0xb5c12780f5256d06e60dc849289f307344bf44938b96124c3b9854d0a8a46cc4c14493853e152453591b315b90a7e4b491b312fd06e60dc821b8c7e194c3b386fb0eba1bbc2e589a12242094417641b98c7e194c3b386fb203a1fd42e591b7237644841e58251206613e4097829f054600bc1a88455253e121c0dc853301ee0d847e240bf80ce000c31f82010ca61d8c33d87290eba1bbc37080110272361405f8145092621c426c825104c209a42888f4f00ae086c811852709b70ca419a817501f1015e02b925d09b6151450c45278af6208a288c75510663e7226dc05724ba285226cc5ab0c660ca419385a307ba0fc40174493802208040018067017e051431f86530ece1bec438831f1096016c31083c78c7e497c187906d074615ac1c38ba4863f18fc32987670df61d6c89082510b560c7c27b80ed0eca0e1c66f83a281db2aac8d98a32817f04e431f86530eba1cfc87a83af015a085488280ed078e099405f927a878f2e4c1c6c545174903b619288af21b602164008c7923e1019e00189d9000618fc10086530ece1bec0088177038e019c0a286af0e220c3c92f911520da0e8c2b5849301da18341c683871026205435f4067802204e403380030c7e080432987670df61d743778265059e1fe417686af246a1c4492f8085097a2e12033c0030402004403389d906e705141b981390c7e194c3ae8573224209441a0831f107a1d5c26c86af23662b4c2a38adc80cf000c4ec80030c7e0804329875d0dde004409c8067078e1df41ba91f722090f1e09c863f0ca61d9c37d875b224209443578341063e13dc388830f24be0e8c1c384da80cf000c80e83251abe1fe412e8c57113a0d4443587c1098a0f1c017400380220504033800306e3218c8fe83ed0f4d000e008806702820e2c001826104d20bfa001d2c700060fcc1b8438b8f62216217fc10309fd089610e910480cf0804008814100ce0bfc1f082250a2218fc32987670df6016c29388250f1a1d848e2838b0d0a2bd453f870d21a5149e3b28af50a922612288c141111e089428284ff07de18d4273878904ba00bc046808b0f7e4df436344079946150c4ff438b8a920e2c4b742ff80ce00440a089db044b18fc8dd82ff2241019e00881410c7e080432987630e521d74377883b044a144444783e10f8a436407d814525261d0402d8fff0a0a18b431883190f2e17a4033884909622bfa07dc14107c2101c07d45118c7e0044329875d0e62041c8ff83cb10f90f96061934886f30de499a421b8436151457b8765174d0eee5c28b8b155202147d043b387ca01521d5c6d7248a0c2c2e28fa087331e6c505438b8a92282c1bcc4c124bd0dce3be87650efd0d6e1328d2f21c20cf41ec83eb071109561848f1c8403080412a89b10022050465391cb07da4372186cd2f04ca221486d92c707e60e2217fc3cb04a2000a12ac2010c7e00444d886530eba1cc40a0810704aa205c82485730e621d5c8a184d71c690bf61c188d11d0d0a6e3a5829906b50a5e8c285a484df0944293420184de18fc00886530eba1b84377829705360bf45ec8201028a2af45b7829506420de40d08bf70272079492091f884032f9431f8653177e152c5e5882b0eb61c943b18729015a08045f9853f0af62fa476c93a7027207940d9802f064e436a17ec29b052e09bc2a2863f0ca61d8c33d8bbd12c62f8426086250606496c55b826503e90a6e14b863f04de194c3ae801105362f645f284d90a962f2c8118bf30af24e245b78139059e051214dc2970c7e09bc329875d0e7e004414d81390a8a408c167814511850b3e697826526c2436c31983270666168a14bc63f04de0bf4167829685fb18fc329875d0e7e1cc45ec8be517e2152c26c85732286205c5e59389079609445b785f302890b3e3f286530eba1cfc1d78545156e416c2d7429b84de0a5e2a2896284df004431f813b0ca61d74398826f21be14141e5914304a909be09d8063258e47643d8889d05320dca12acbf10a7a2faa031c3ed00c50896890856d237505ce0a28b90827f18fc55b8bdb1be62912035c29910c5004e13283e711090046008801311fa28ac59186590ece1bec09f8011002619643ae873106da1f840ac806b16c504fe4cc82fd061e2da2009c01106da18fc32987670df604fc48d88d9002623a41839229070a0e1c4848fdd0bde1f3c869880305e205b46ee401386da004409f891b11b205cc15c863f0ca61d9c37d875b0dd21d7437781c704aa2424190838706ea4414449881b00260d341d1900504de0a6c086830d0db640ec36281a70a7a089212ac7a50aa224f47ee8d5f04ba1f6429f854b128e24cc0da84ef08aa14e20f7c04f0d0904fe008813f02e70db445f8e5082a705cc571413f82a604fc008836d01720e620ced22916120e8a0c4ca1d151e28f4185921482e748a41c38b9682a704fc31f86530ece1bec3ae86ef00220db40a98d2f02b2099487083931fba0bb41ee8b970a962e220a9c011027e054c0b981890a8a2a0c65e85450c7e194c3b386fb0eba1cc444f8cc711360c3c92f906d0746445425b8493071634ac99583cb0e3e3d2430841898c7e29bc64a830f20da088464241738c7e05cc0c4854b18de0c3c836822118cd054e008863f0ca61d74398836d02a601ac5444189989632142a0822122a631ec8828385033a) (ReplayFast.packedGroup 6 0x3e82031cbf50a8a151c5ef8063179d015e31f80ef0ca61d9c37d80550006004402b80cf14122c0465e821d20ce2a22067c63f0ca61d9c37d875b0dd21d74377813f13ae14940a98321070e0dd47cf8893074a0d3480281cd021a261c0d380cf24521aec8d682e282a726a42a48ba8827f18fc329875d0e62275c0f681411ffa138c42a903280af18fc07786530ece1bec3ae86ef00aa000c0088139028a015c0a68bae80af015400180ef028a004409c863f0ca61d9c37d875d0dde015c09f8545175205361c3837523ee0e9209fc63f0ca61d9c37d815314dd015e09c80571b0a18fc329875d0e62223c3e2855480af015c087c8e70a96043a02bc13900ad03be0018bf501de15145ef40ef80062fd40778549137503be31f800317ea00445fd805501de0504329875d0e6220d444787c526b643649d4853d17d903be0018bcf0a8e2fd202ac0030c7e004402a80ef027e099405f8493029a194c3ae87670dde1bec17689a90a9a2e5a0a6c0bf137615345ef413f81de01540018011027e05cc0f6863f0ca61d9c37d875b0dd21d7437781410436152444788a1175213243e28321070e0dd417683ef069a068412e814d0206158210dc63f0ca61d9c37d875b0dd21f0c50489a912e213241c3889307960e8c143911e82e7000c02a817303db07b42a68549190907b64f58545140505ce00887f5203a05043c6825d05fd04fe0018055137615245fa40ef80aa000c3e440ed830e019e274864901dd0156001863f00220154329875d0dde04e403380ad03ca06841ba837301f602b40f280ed108a22bc2a28ba881db321429e8b97036a31ea033c067000603b4087c54518cd03b62a580678006239c008813b0006015e86f8c5c80ab000c5fa8003106a00442a38bcf0a8a2f7c09d80551e8a0fb412f82670001015607d80108007019c001805501da4d8c087863f027e194c3b386fb00ae0dc40f6854d0755015e9b183250c7e194c3b1867b0e521fec02b91b70d5a13a49ca406780aa000c0769363021e18fc09f86530eba1bbc0a291e309b205cc033834e82e7478c0a2863f0ca61d743778173053e019e52d87770366019a076c011000604fc08780ed24d6086c2a685450b96260c8d98772843709bc13c40ed8022000c09f863f0ca61d74087814520021bbc0768545069e1ddc0d08375063e2e92076c63f0ca61d743778173053e1ddc0d0837501da2e4a087c63f027e194c3b386fb0eba1bbc02a80030022043c9b18511021e0154008813906e5043e001813f002208c4087926b0435043e1188003002249ac3fa83250c7e194c3b185cb236e043c23681bb0eed08c602a80030c7e04fc329875d0dde00441ae80ad04620d2c09c81e503420dd41c6434b815a04e480e92c1064a1fd4819825d0c9200bc215915f237d08c631f86530ece1bec3ae80ad06ba40043778c8d10de08c409c8c8b21ea07945368649042a068418783750752494c5c98385096e4b0419287f521a634ac075834a83db25fc56e8aab043a07b21b8c63f0ca61d74377877513410d3e3aa87750d350a7e3aa853d0eea2e3a13cc63f0ca61d74377875b0b962684190838706ea1dd427b84f91dcd09be192863f0ca61d7439885cb236e205c1289033027a04bc14f846d0a92470c356413f86e209bc0088055027e04e46c284d900060514128926b0c7e16bc329875d0dc20d3c2a28abd16de09e45fb434f956e2f841a7922e827f04fc1b8c01106e2000a09fc13f04de0514008800324d618fc329875d0fd2447402d85af06f23c1446243798e6218fc2b9881723662aec4598aa6827f09bc008800324d604fa1b9c26506820dcc319904a86e709946978341092a18cc76c426f8022000c02a826f06e349ac4d8426f82723614137826509b109be31f900106e209ba1aec6530eba1cfc398835c86e3194c3ae873f075e253a137c6530ec619ec3ae873117b62f848dd8817079609ba1aec57323760d1c40b42c5a5521482123c54f0a8226ca0b9cadd0eea05ca02ac00300220b1402a835d1f4a1d9c37d87630cf61ca40018011028a40041b983710d5e1c4402b830f0daa0e8c123838707750dc62a5854715ba1d945c8405580aa000c00882c5a4d6276202ac0030022400402a82c518ad0156008800320020d747d287670df618fc62b87110d5e202c88c83c724be0c3c8dd805520da11d42b58c4480ab00448dd91210a8a0f2c1e6825100a90d768e5800300224004100c20112c90b161328139068218cc2d18327059e49dc697900114b615648c483b921ca4b4c34c42018a8a152c5e54055827249dc2d580550c6a18bc31983290402125202ac0a700ea0152100c4090a3e14641e4903106ba49420dcc14106e102fe0a0830c80cf115414c4003800618fc10086530eba1bbc0088067017e06e42a882c513421d941ba910506f207341d5c54513050de6555897f044a2b72162c0110402000c03380bf0372154431f86530ece1bec3b1867b02ee0b142a685450f76260c3de83ab10d90b160dc91b7064a40742a8863f0ca61d9c37d87630cf61ca43ae86e110da0b1413082690a4e015c35642c5a03a40cc09e812f0806168c1f1828f06f227945358add20ce0c1c91481d50589154631f86530ece1bec3ae86ef0a23099417689a10927099469783250fea40cc097848d08060f7401782a305a6))) (q (q (ReplayFast.packedGroup 6 0x1a363468cc08e2b157c94c445b88b618542fe425984b20124924417b99ae3624678817b1b7d0266269809887bf0f7c195470f87e6486a04dc3bd0135199e333930b0bf916460a4859106550d0e22183428aa304ac2a8802e84ff0ea4047812b04fe00ba310c137029200bc1de86208e1b1ec4371d0df0aab15541954221825600bc8ae83aa842f088410b46918f621a42313c0850dc6189c26146e38ca644843ae873121e632c429f8c908db745248ce8a5a80af202c02b46c99fea47d40dd88868d8b230c5ef46bd9022266a2f5ce250df914960018525270e46da292c6cb021b194c3ae875b0dd246dc3778525000617ac4d089b10ee204343fd413f827e472a0d3c4e3028e19aa086d10506ea0734086413f82a61e6409f81a700c507ae19085712349069e1c391ee821b18fc882832110360e1c1ba8893227647bc0f5810d034e1af417246bf96de15145b641ad911606b235dcbfd235a300228dd01d0292146c1954217842e260a356c8e50a9222da0abc66502ad1a8655988ed04062baa346c95516ce2ecc1018c9e843308643468221140d1a6e27080e3065621ca349d1dd0c7a3a1a348c12b0d551a3648f8219137d18f606982b111a118a63468c928ba746b40b944bd8b0617fc71285d2806b33e46ab803519a910a625e842919b518860a487148c3f457401743f387e6249a308cbb3052a2c12306c3c31fb2480229acd3906a214d2300c0e9016617e6060901a8be7326429f8cb884cf325c1338b9a84f318d413c45eda03603a495e81e28bbf3fe490845c58b121546727855088ef27e4169425f84be31fc2a189ee8757180c1d585fc874f3e6c23b433fa6960e9c05b401d803a0cfa10cc219042e2fe22e0c545118116e62d289e08b5b177c7a545a58a8631822a9c3250712393c2a9456d883245b487380d70d91146e1ed851a8ad700ac22f8ce28ad305b43b6837e8ac31b9448c455588be1ae22a9c6330712154622b86028a974dfc7dc843c8a8f11742ab45298d2a0fd228fc3c30a3d14863ed825d04c61f62288c02b0e1d13e67fd849289ef138409b8fd706e247f413544d99c6204aa06dc5e901b5086e191872b0462086a0efc5e7099e077c6bb8ef31f0a3e4c2f687ec84e736c442b8d2883972b341398a96807733ac68a8d2319aa341c67d8cf3142e072c01d4289a32a0a248c844c98292154a25fc47d05aa17ec86744bd9b06364a25dd17d24aa1dea251c6c120de07c2249c58307e91246130857b07eb3d042e0802e868f160c99943378902439c04e41df83be12ec2608a6683bf2a1425e8a6080c30fd49939061028e01840ef84fe84b71a4c12d417d9a7605f46aa41a5834a0512127c13302860cdc9c2834701ae0acc12744779882304425f8c3488eb24842a389248853225c67343499e960d2439d42ed9ec621941768d28882f07c402d43fb8bca0de21e6cfd5224e20621e4c245262643320f8cf631a5210a47c740f199d6339468f8cd51a2e349c0f880f119e614a40868690878f0324897426f871209ba1ddc3db1c620caa0f8cd1719aa11dc69140df9f2a15a46bc8f1d1f1e3b5474981f10922020c16f805d01bd0ee634283a8875f3f542dc8818841b083435043ab85f60aba1d4c5ff0c020244095410b8216465c67d828b1d55042e761810b1d390e96028872a871b01441fd434390ca016a11dcdb11dee3a4c6948d791daa3c7411d81d106863ada1bcc35d00b50dc60278fd70c6e129c2bf826a844f214441f880f0fd61ecc225884281bf037c113435d9ec634a4432842909463e3a1a7c02b0036052a176c42920ea3e3a173c2ed1dca1094173434d882e4ce21a5c0d70ac90d1e1e18fd927090d0e01980311a610c7e028805306850bb66908d090bda34b2173cf7f1ede17b477642e3a28e49841a1429f9f323c7430f8f8e84f318cc1e4426f86560cfa133c29515cd097e2a6853f13f9091e029876a84630cf419f804f1f91086e2e38366842316b48ad419d861e0c2c509418994b6439c3cf4001a1be00047a241738f5e316c29e8c64800347f41f692c722aa012c000825f015e031407b84691fd9054e0a9854f0a8226020a9c97d0a862b5209fc13f0a9e15044d1413f9706150c4cf413b848e2f242a189ae81df25ac29f8968819f07d410f82f12689015e52d877708aa06cc01740038006015c00889990a922d7a008c00300ae00440678b5120021f82067c0570006033c59d8b6916be2c8c008863d0ca61d743b187310cf61f8429e813b0aba2d5459890dd09820f2c1f686251f422d8c1818aa10bf21652067c00300ae2da45af8b23097e4bc2031c783131e15044c9405780c6015c001801103721dc409c83731b0a13640a2825110ce033c3dc86e2819f033c2a28b1d1536084458740cf95322c5c1088b0c80c70044001805700c6033c42680ef0a8a2a6c82d8a2481df2a6482d8a22819f000c32c875d0022015c03180cf100a20b482d81d2819f050444786e10e6220ec0a287c521b2094440b8b1f144e2a741738b1080c71964031875d028203ec39888050f5a450c1e584c880c719643ae873f0e621dc4426857309860d1c8a14057800600443ef87cd0276437c02ad20d23f5000e02b8003002201543e481b903d90156001805700aa18fc0a280630ca61d8c3b3867b0df606240ce8387155e2ea45db90670ad6) (ReplayFast.packedGroup 6 0x403c387917d003a4d2a035c09100d64302101c20311b901ae03580910a821ec418691c68a8302448f04107820e27f42a089e0820f153c2d24091800601ac2a186130b0602440834543812246da292c61306ea0f2482744dd8bba1c82048c09100d6000c32385831ff6184c9cf85ff0b16091406e826d0bb610b420590eb06560f847dc440791520cd40854373a19a20642ee824526850a5614a8eda81230244035837321810ede2c186470b261d5c1549325005213ca1bac3af0bd10dce00186130006160c8db81078e7a2762048c09106e60dd408383b687e71ec42bd83f30d550ede18b836d045e1d84350876b04060c2410c8e6484072a1c5178a4114ea080c5294375a3c20dce0488002861b44f43e287bc812301ac30986470b0617ac2ed87bb01220c5c2f4842d086a43ac2c98757047e0c9c1a08141061a0db467b430d82820db401f4091903208dc97d8fd480d70244001806b218108766978373027a04bc24693bf0535068e1b6860a80d7087403591c723c21ec489e87c503450a0e1418db9266108760488002817f34bc18680bf04ca0db41db409181224304048877106ea087404889d9274626c4149881a8757116498c85370c62198439e437581222682199c26527824d2a10ec091236d07ae19985e6812307ac193870d012107ae035809109c61ec42b581a3827e041c1b6413fa6a20cf412e826e81234784048813f034614f42a4899283472d4c2a18994827f1b2c09f81a3212e14f4653910500be08744fb41a38d96194c3ae875b0dde1ba484b81eb03462fcc5f28571109d068e1ba8d87034628020f5cbe91b0e329209fc13f212e14f4523822512d504fe53b8a3714e62a0480984dd03d502460358091080d04361b68f38812302fc132836d021a0cf2035c06b027e024431a833f227a4ba43e281cc867f000c8f04091827e01ac19386330b8a0eac04884590f8a46da09fc43900d618d4194813f19c602444ec83270dc504fe09f91c6867318cc13bc5a103ab4efc2d1401d86720cd400e41a786520c9c319862f0c6a35249a5833f07d6179a086d00f07e64d2a04acbff14a6190c5f1406b8a4a0254335810d02820c5c03585e1034e1d8435082770ad9069e0a08317045e069c0018459231e472c7808d6b1cde31a40ea869e80d71ec409b85550006471c89e806a8aab1ec42aa82611a924d2c1f385e6812b46dc335809504e3178479c4095821a025443191fd04c2164204ac10d0cd609c41f3918f012a4d2c130882887332b0c5588b071b0e2a8a04ac317000616e409d879907321c7c1878d610a820252335c10d0e5219aa397ced51d7a4b3c14390951e3919ae98b836d0322064c0a089d92182178418b8003236e11649d1866b048a18c439e8663069102564fe809518c103be07785430a9a29a2311c3090c12188c3a6874f0e7e1ccc9bd925d16251ca6086833b06da05040e6934b1a92179c1f189d88c87190c562452593b21494860413f8d9604fa35cc61707711ad63e68a928c872c9c6018be716e20c8432185710e5e37320fbcafd03ee33220e6c003218104360e6810d0c8b437c860410d8d96437c086456d950e15244ba44398006471a200d34b0872042a0fbccc503ee33021d1cbb516262e7c2008ece873329f42a18974839b478435a86cb027e07341f0810c839b1b2c6538003027e171432987630e521d7437785e1062e016c2b683a3212e1af41cc838706ea3b9c0e689f1141a19144b943a38d96194c3b386fb0ec619ec3ae86ef212e0e8c416883706162d3478943a3870e0dd477383a3039a1a7a35ac6b506821ae40dc91b68f0f2bec3c392288d731ae48f047cd95222a3450f8a4102f217c23e3c30f1e311ae600189d90afa1ae424f87c321264b848b38d810e6d1f0e2ce930e87734a4c1dc457986124452108c93512ba23744ab890112a218242bc8210801b0c2400647c1941e1bc450544078ffe101a3dfc12b08c1174e8e385d313b51ea696386ce8d032024538464d8c9a1f7420881e08c233344582861117fe2ecc3408b668be7184c13f453f8f4e17cc29f8b5917461ea45f7477597a61dd449a47bd89c6437c3d8914506551eee2f580dc8f7308744d547b5a03a40cc6548133019a0694156866307511ebe2a983408f5b32d45d18af3196e0c2c2f847a995e634fc65b47a797362d245f18ae71932099c340479b8a8a332a3c5cb9b0f162f8a3bccbe30ef225022a9c6350c5e18cc1948553016e02a422c80e882c3192c0b04797a2ba121a3c9c09b0b451e2e5738c8f1932498c64b421381b20fe41ce82128c3f3ab4975861e87e318cc1c483f10b451a863508ac4801f023404580bd018e1f1c116800e8f1336142ac814e8f0f2eac5fb838716c118463088cce8d73180c2fe8617224919de33b915d0d711e0e45887c7103a1fc4434844b112111861d484610c051dfe8c487dc8efb18542ff441980b61064432477b80b6133c20c80688ef32d2463a8b9b04063222302c37b0cd21812350caa50d422bf23bacc6b171a2cf41018c548ee7428c246476d9a5e100a3b5c90d12ba23b4480891f1a7e256a346c68d17fd18ae315865b0bf90f7e1ef8fea8ecb461c351866e8ec32eec4ae8c0716d632841018cca8eaf0abc7f980d301ae185c3a14741855e3fcc71e80d301ae1d0a392c6610bfd1c7e4c4854315e5)) (q (ReplayFast.packedGroup 6 0x66c01485e100c204e46c28f4f02ea074c90985ab01f618cc19385ff0bfa09fc15083bf0866460a0e9c25d04c602e2030c19b0032178403084cf00b601a420e841b2772116a0cdc16300320044020813904ca0b3c02f819b0a4a04ea020c0410006058c627415180063c7477b82670f36018e1878062829b0c5c5488a1f148205e414a4041803200a40088163029a01043dd85e903a6160c09c8f4f1b0a053c0ba921301f640dc21a8647062e1abc08584070c6e05440d4d03f24710546298939e8083178418b81390d5e3c740a88db91daa3ce41458d29032a01020a8c5ab24ee3af46e182871da905360b180190052053c0d480650299053e0d99358829b15f400c8029002204e46c28f4f02ea484c07d929d103209fc14c815107d64d2a07dc6170c2a0362032c3270d1d004601480190022006c07d806481b7097413183350989019603280190022006c06d813b8006313a032c0650275006e00c802924220db4290802d0056006c05cc14f0cc209fa032c019005200449b082650b564a0c1b68327028601941ad85f3099e000c3b083a71e6100460148019017200442ac855b01f612cc87b86fc802300440a6816306da000c3bc868d0eea1a8410183cf04a63c9475786cf0e31053601480b90032004498486130b060db418b81d30f7640dc2f4843511521aba008c14d017206a400880188353191c309939f06e63f5411b41738422256a0b1c019261200a207dc64914b615643bf40b980320db405c80fb189d053600c836d0052177c1c981a30c9215643ee840903c103ee00c836d0052177c001813b016f15f41c9845f09de18ac05b406b94822acc5dd8bb50c462ee202ac4bb068100a600c817300520534035805501f6414a02ac06b003205cc02a8647029a00a482981391b0a49ac2ae888f10a617a41a0929301d202a4841847309610156014801902e601ac0a6805517de14f45fc4055a0a6178409c8d8524d61574447885301f6087402d841b068209446dc80550d6a1eb41d1853d03ed05360b9806b005206e4829411f861e3c72035c02923cd017e86d8265059e18cc0aa405597762dac549811f19a62c2c9149003275d00a600c81730272000c02a8d85029a0d0401486470b06184c0e980dd0bb617fc11f805f00d617a475d8757085a34aa02fc583204612ec2924029803205cc0018055035200a42f08b21043a017a0a6c1391b0a0ca4295855280bf04e46c2805f0a561fa400b802b092a09448d68bdd0a8a2fca02fc6530eba1b846c287af0b5e094494986bb01d2024c3aa8309058d00a600c8173000601540d485e1043a00a463e805e805300640b980550352178409c8d8502ee071c0a682b9015a43d429582150052005c01583c5092a3f2c12881630472196418787630cf618942608746847334a425c8d7882c70abc32c830f0d85053600c8173000601540d485e1043a04e46c283170f5e09446dc9293047203a40548dc70d7204ac1dc87250c0e185433183b101b2053474a816325fa0abc41785671ced0abe53f91ad1501017e5428cc316c2017c5d5421d827236142ae885301f6016c1a09293047203a434e80a91b8e04ac301847b08fa0cda0d4c01902e604e402a8d85000608742be81b90f5e154c12884bb0d96194c3ae86e1029a476c28385af061215e430385ff05260b0a0a6c6cb0ca61d9c37d875d0dc21d540a6870518fa1e1a0a6c6d7061629e202ac00300aa191c2c1861303a606a42ed405582e6006462b91d920021b2c09c86530eba1d9c37786fb258a053402a417382e6006400882af01b6414a0acc01906da408c718839307ba056487081a282b307e428840db86da02e40a383d71076056490485210782036a157c13b003205cc008836d02b2019429f4173855e19241b6801902e6160c30981d300d6176c8b5841307250abe00c84d506da05cc32385830c26074c06e916b0bb60dd42058521076d0896032813a8347080c3b0836d062e11243504173803213541b68c570bbe04ec19985c5072504ee2f0810c80cb0d6c2f3806480f721dc38c83408033006409d406b8b06184c0e988aa80c70c24562401980c601ac32480030b06184c0e985db11561e8c866881902e6068c11282f9073e030418d82e3055e449400c807b02150b8e13285a308fa49ea112c4130c2645ac2c186490966144c8be844f04d20fc20d1c0030c264334324858303a6176c40c8173270e0a4c0d18a21146218fc190871b2195074e30982450f41068e3098649219a2064149919f02e64e1c0e9863f0ca61d743778f9f212d05ce20a85831a0a3ee48be8559065212cc894877680c7018c09dc13b00d503be048821d0345024613280130bce1262031c00300d602440319387194d0246048800301de01ac3248063270e0ccc2f091b724d61384845836d045e4bfc1718e6f1d6221049c686e480c7024403588c900c50246048800281df01ac0778003027723248f040ef81de01ac09d938723c104ee8e380ef80d603bc09d8173270e1af4653863f0ca61d6c3b386e90df60e643c3922920ce0e1c3dc417381de31a209dca51147e2a14516822512e503be03588c901220c5c03580ef236e329c935908b003a0db42f2939081df0244031c17300c6425c02f813a812301ac46480ef0fa201ac935908b003a0db411788b50bca39ba00ec4e10afa) (ReplayFast.packedGroup 6 0x492c1328c570f5204d200cc12f027a00ba008c00d002201d400c402d9fb6499200cc01100320034192805d005a0bf2008c00d00ba004419282fd007f0a9c19f401180320034192805d05fa004400d8003007e08fc3c6825e80370c5c2f08245001a4074156894506da0cec0c38191032605dc097813d1b5e00bc13a84571d7a3a4c78e8d2906923b547c480e500da19b416f8683225a3e5200cc05d001a0c9404086470032006a040c011001a0c9402e82fd01de020411f86930a3646da040d01d1fba0db4097813d0536100c0ea407582520cfa034c6190ba9017619f800d00ba0c94153883111a23e9c27f91b680cf016c20d837900d203f434e405da36e003481992b306da004480e81b9008208fc3428131111100a6192901d26a204dc359401984ca15ec05f81150f2500460068011005204a400c402980220034192802905fa006c016c1ef001a0c9417e82450c8e40747ee878d06da04bc09e84730c6e3f4401683c31b561a4a00dc647001a0c942bd801b0c6e1e344528cab26961a4a014c011001a40cc00685ef064a006c94986cf008208fc342803f01ba00a42f4403f864a00fc8ee40298c8e160c31b83e909e5006e00685ef0c8e0c942bd82610c6e006c30980dd06e6149200dd1dd0c7a3e9a008c01100520034192801b05f9015e132848d0eda0f640aa4011801a00a4008801920661fd419290db054e20c40688fef072e015c3a286cd032d015e16a86970392065a01fc63d099900a60088029028210ba014c03f0052006201fc00d007e40ca020c32507062344266403f84a2174a01ec09d0882016a014c42f005215f42cf800d00220c9424f83e725c218dc1e687370cce18e41499033234636e412892b3020e133c18b86530eba1d8c37086d30fa200fc01e8c68807f133c0bb80df1daa3c740ca828b1a5100f61878c771f3a1f1c7898291084e072a014c00d203a0c942f09069206609842cc80290c6e040c21740298bc2003481980110c5a1f0c2174011801a0db4959832505fa004400dc2a70033000c0834011801a0db47ee832525660bf411f804f0d0a1a4c2be80110e56127c31b4011801a0db47ee92b3064a0bf40278685047e1a4c00880190936044c00d4019801a0db47ee83252566013c00c85bf0037197c1bf4019801a0c941b692b305fa3f7402786850b3a08fc3498011084215f42c780b50506407427a832b075a116c1178317007e22a47368f251d8e35a477f807f0e4600f41e9805d01060b7c79885650dfe190479b4011847e013c80e85e707be0202006c019001a04e4014801b0ab249a40088a5b08aa455c40584e90c9201040338fd700ae108c93680a90456122478284d280cf04e42d59277071249b40c581ce808300a4008801b270e000c00c855924d2296c22a880b09d2192497f804104a23f5c94b829900c2015c2f0833504c6017e18b8f210d69010600c800d02720044014801b14b61154405855909d219242d59277071224e4936400d802200a400c801b14b611549c3880b0ab20db426a80030a421f6c1c9864d04a2003435a401b8032004401480670c8e006c09c8f4f1b0a01040cd90f502ea140c12e826308e600bc06d858501f10106020802900ce191c001805f04a24ad403a93a9014d02de949926d03ce025423990830146103c40380d8814f0534006c0030f4e18443cd854515fa33240068bac812b4a4c323926d03ce11cc84180a30c9e176a03ac0190052006c09c8d851e9e019c3238011204615ec24784db0c6d017e02080030032004418b8029003604e46c280670c8e16ac31a885304ae017c03a85e902a2053203ac1391b0a16141c480a900ea0eca02fd02307e20f7414b401b80ce0064008802900be006c908836d000614840ac85850bd20432035c5850c8e1c547eb92970b7a0d84215843e80cf0064008802900ce02b495d85df00d604e480890f50a060974131817106a200bc22a91bf0a660f547e2406b80ce0db41124067803200a402f804100ce09440539309000601ac35a878b012a15140fb40a7803200a409c8d8500220194053829b0e960ca40d98651247e0e4a053c2690032004401485e70b3a166405b86ed014e43ec91f40b78272361419483350712067c22a843504f1029e13481391b0a123c09684c50532197422a853280cf0104001801900be04e46c280110b56214c19c80950f4e01ac2a281f7150d01867eb90a680bf010400181a28083004400c802908b217149d183ab0c56177c0d9804106da04e43d78553047e0a646e3804d885644fa020c5df2746171405b87db0d0a371c18f913e802300a40208a5b0ab21ddc00882db0dfa43e42594011808200a452d82db008200a400c801100c204e402f85e10ab249a452d8d8508be074c0264061805201042ac8a5b09d2192403082db0dfa4c842594061808200a452d82db00520064020855924d2004452d84e90c9204e46c28f4f0a8e117c03085e1009a3f5c3c4872704560ec407d866f05f217fc31986ed0316019a026c029003201042ac92690022296c2748649027236142d592770712062428e80752062079c02684a1088d01862be8299034e45f2020c1630276006401480110082066c09c8d8503a601842d5939f0c260c9c22e87a104fe0a84053871c833704e46c2802b065206cc290923f0259018600c80110082)))) (q (q (q (ReplayFast.packedGroup 6 0x2641e8842b1b8e0114018803fa062079a018c19704560ec41fc9233125a020a00dc3250dda04e4324901d0c6e4c040a2857d1b8e079c11583f912710066008800d00061924192901d0062050c2b485ab06da006412e8521090a147a00cc00d00060c9400c85ab00620db409980110c9240741b8863103f205142c9827080330174001800d203a0044324803102860a8c2428325019a0f0c0998cae80070044324800d064a4074001801b09d2156400c8383037600fc02080ed0a320f0c18240418fea40cc12e8040807f0c9480e836d02da3f7495985230786129a00cc00d0022192400d855909d2000c192901d054600fc3fa80410a320f0c00c40418c920c9480e815b098e00ba01fc3250c6e0db495985691f9d006e19f800d007e0c9417e92b306da0e0c00188d1002219247d3863706fa0e5c7f7901d0252006c28e819707f21d1407990bc807f003401f8002806300341b692b280070044324800d064a407403380310706010427481bb000603b41b88fdc8007010403980030c8901060068067064a00c41be839711a20e0c0088649203a0bf40208fef1f4e40cc8348055092216642cd809d003706fc0158fef0c92006c6e9807707f1027636f86f50a3901ce006832500620df41cb838300ce0044324901d06de0bbc03984e903764e1c8b18637010204ac2be813d256640cc94b91a30ab213a432483170bc21474818823a80e70c9480e82fd01320102032c513206d00c60088649001a0c94032837b006213a42ac853b0c6e17ec8984031867e0194018866d048a019c008800d064a407415682ef003202640398583115501ce006832500220bbc156901d00ca0e5c01883f900ce19248198099252609ac21580730106178422384431d52145c0cb40838bce020a04cc57d00a900c6032800d00ce0c5c00886490062091404c80031fce40cc2b6819302150266122806700220034192901d055a02642c18613092622ac09e906881330034192801105de0ab403280670c92407404c863109da0f4409e90692066178421580450106111c221840d0a2a0c4408081968107016c04188648133003480e83250022019c324803100ca0bbc1bd86370a3a14642be815f030e40c40c685e1025640cc029808308421d22041d0a1082d01960088649001a0c9403284e90ab248143374065801a200c0088649064a01941058e5b099a18dc2be833e80cb00344018fef00ce004432483250cde0bec71e92051f4e030406a81ff00ca000c918861d0fae026408340658022003419292550c92407415683d1027a01948194067802219240068325203a01741c1836d1fba4acc02782fd022616fc271837080bb0044324800d06da00c6192901d1fba4acc027823f090a1a1431b83710afa1c22014c2c50a31006e7d38fef0a39004600683250022006c2d5872d036a090481f86650a69006e00d8003218201740338011001a0c9480e8029010604fc1ed90ea80530174033825d0036000c018800d013a4acc7fe8029045e1784737821902e50276008806701070cec86f406d85a60b5c052831a80cf003400d878d0399017602e801b0399008618b802080bb00c40068011064a01743c64065808a065a02ed35527521a14032401b80620044006832500360a9c418837d0376055c02e826300cd017612c9032803700c4008800d203a01740ab84590756434c9cf81bb055a006c05c903300a6012c89f405d801a0174008803100da2762033c00d064a407439a812b00cd01b69aa93a90cb60ee202ec031001a40748198fdd06da04f4097812b00220c94033831700b9019e1be8603075219a48d4405d801a40cc7ee8191027a04bc0c98187064a407412282ad06a217cc13f85e123a20d22018c011001a0c9480e803104ca09a402e8fe903760a64033845507ba3ab2033c05d0871019632f837c80c716a498f405d801a00c40088325203a123c2be863704d2098405c865d233500c6006901d20663f741b6813d025e100c3c683250062073202ccd5b00c6301a018cd4926960f249c9806d03d50046008800d064a16ac02e806504ba357c2f78181203a019c05692c102ea05c402c930106c217a4086930702723f14018405986fa42341cb909c806305dc95990f5032a02b40f2825d1abe4b040b883250302407498082c901d60dec121836107620d7c2f4848b1f2a16b476a8d791e3a34a40fe808300620162033c011001a0c942d5805d00ca019c00191e680cf09740068d5f064a407441882bf01a206c4334802f025645749ab406580ba003419280110b5601940a1806680cb0034959836d0022051402e83250b5617bc80e8317013a0194033926d0152014c98283b080cf051413583b90cc60692032c00d064a004402e85ab2526051436785ef00ca13cc03d80810bc2019c05f80a7001a0c941be83830d9e4a4c80e826b02563f5c2a58604817f1b3c34280a7808a01d2040c5830c2603742de903680eb17843b7806680cb1b3c949901d00ca1a143df406580a6487202ec00d064a00442d5826500ca17bc0c0901d062e01740a2857d00da027403a85e70e2e020204ec39705560c02040c57d064a492c80e85e705361d2c2cf92c107024394331881880eb0f8c1b08481202a114c06c405d802201740a38c5680db15f4323861306e609b202ec00d203a004419285ab00ca) (ReplayFast.packedGroup 6 0x11c2bb8f1d1a524c4445a407d8bc20524001864b0646139427d8019228e020a00cc0190edd0106001822f000204dc3258323012e01f419890ff0af6138c27d8041015e0cec14c85cf018e001c0b793290f2a1e143d287810f3a112c3c740af800204dc0018323012e01f487f84fb0ed1025e972886323fa207a03ec001029204dc001864b064601f4348867680fb000409b80030c960c8c03e863709ca025c19d8299078e173a04bc00100060c8c325807d0c6e22942d1407d8002052409b838b080501068078299269500a61608cfd0f95006e3d8810c801b463c325800d04ae19dc1608152801b192c31b838b02550006001800d23e60034014807d00060c8c00090db0682025c128826304ba006c02080af0176152409140af80060c8c000800d005218c403e900d0682025c131825d003608bc3258cd900de031c06d91b6808308bc2f080e51d2636c4694884102fe15c42b0401b87c238c4081400180fa00a400680030c960c8c18b80b50002037c89e84f12506006c02080e1011a42c435181bd073a19bc1b485cd000e0c64221813080834a0c001864b005201f405a8631000201041178671009604d40578123018201bc66c40e1845e038200dc02901be13c4001864b016a08bc191801b026a1b1c85886a3037a0e7433785bb06d104d694180030c9600a405a8631045e19c402580af018201bc66c85490175006e94180030c9600a403e80b500020104860800304a2048c00680290c62164c117864b026a3364037820f073a006c33741358bd2094421a8007206e006e303801b0f8207b44d886a50b95048e2e080ba81bf000c325802900fa02d4000812300830c5c31884e50a0a0f841f780470bd212c40208f1d1a52420c9884001805201f49418139016a0034014863100fa164c00091b6816b08bc03e80290c62003405a81350bc23a4c42091b726a622fc2b9928304a2037a09ac07d005218c413b81350273478c2474135a36e02d6001822f062e01f4014800d0c960c8c27184e70a0a0f840e183ed008e17949ba805b01c21d64360409d8046009c279407d93b2000c1178323016a00a403e834104ba098c318864b09c6139c35981c30116027205ac0b513b104c693080d0816b0034014807d0dfa02d4271810c816b000c11780290c62192c94191a304d202d4247808d013902d662b802913e602d427184e703861394001822f0c62192c1118299013b02f4063903500de1b1c66c878080fb00a4001832300fa436c1a089d904ba098c001864b0646139427381030c1a3f6405e82630006192c19185e1013a13445a5887480fb276401484e309ce070c03e822f001a0c5c2f0812923460382096c76f00ab011402a40e19e3a36c477b8e4b1d2635e436380e1057a085c4bc41298446000a03ec0290c62000c191864b00fa1aac4ec407d98ae00a44f980b50052139c0e1888d005227cc27384e5000608bc318864b06464dd426785e700fa1b1c2d086c10f660a62091d2830d9e1a9a08ac6310646173c43c8280821b471c083c7d10f92276c82d815280bb41fc04d402980060174191864b0c6e4a0c27f82510ade00a207cc39d02ce0da2079d33d06d103be325816f06c203b61cd836881cb08bc2f08e931082037e26190c081bb08bc08588b500ee395473082bb1cd103662f083171d7a3bdc78e8ed505760a1c03b40d180b617a417640bf869a016a04bd065012d029e03e83fa813b000c32583230bc2015404cc4430105025e7f282d480ef28542a6895e80e7030490b40678e064272031c22f116a397c73190770e160b9202ec0030646192c31b80310afe43fc94185990b3609a402a876f26ea21941474055a4c2006681a80c501fa0062020c22f007f22d474940318a02166c9414019a40210f2006c0030c960c8c047800d201a436c1a0823f04c6006433a839523ea08341b480070062396c0909057085616ec2e6834280630e54191864b06d219d431b857525ba4d1c2da81b70376415c2b28fe1094a2d2c33c4019801a000c1918341047e094486d864b00324ab415b8ec11b2219bc06980d706d21594037816f0ade00ac7fb87bd0053430426185ca803725c44ba86f112dd0066006800306460d04131823f011e00640818351236d006600682a100060c8c1a082c904c608fc86d8dc7201a0ae4047864b0c6e4e6c2fb85fb0b1204ac1408019274208bc82a85e121363a4c76a8db11af23e647bd81d100c50066325801906aa4ef40b385e10cde15946d88d790a2e03142528f890bae00e481a86c1053e410c7c7401986d2025c091400d8006192c191800d0cea0e548fa84a906d21434008c583101a12ca006c00d256a4a0a006ce250006192c191800d0c624a0c11f91251fe6034c26f400d9c4a192c990863704960da43a085fb216214e2001c00d203a0c9400886490006006409c86ed0b56006c1c1837d03620e5c0188d5f04ba0ed427583c30a3e00a4818933b07f100c6006832500360df40018145006218c433185fe8063003480e83250022000c00c81390dda051404c82ef00360df41cb8383036216ac32486371fae4a5c095842b0062012c01f401b8022000c00c800d064a1bb42d581390c92407411f801b1abe0b341da802b09d600fc28f401b800600340088019064a1bb498085ab047e04e4324901d0036051431884eb09da)) (q (ReplayFast.packedGroup 6 0x48a58249050203243109282802701b400080030c960c8c1a2801d0572004c027833b04ba09941b183670bc20e6c0b48231229600d4956858d233a009c1e183bd0076451c02d86c1213a198c79082e700c500ee2708451088610f407e83f8806b352c0954013803a01b400080030c960c8c03e8013069e4e0c01a86dd0b1a452443f806d0006192c009807d006a1b740219383069e0074041870300ce0adc169403580da004c9c1807d003a000c90380010c960c8c4648687006a09dc044808105ae02ac052840302d200ea044d383064649ec16980ab255a1bdc2014035a70600d439c8081a55a0bc49a44035a70649ec16980b1255a0f92009c003003a427c03680010c960c8c8a584e10026178404880352116038c27e82d3228e016c16b8dd3014a11fc7de92230d8212bc862403580060c8c325806d0002138404b801d80da0004001864b06460c5c01a804f06760d8c1b3839b02d208c48a584e109ee41041b8801d0b32166c05e80cb206a134430e8f2103e2111c52c8f3e806b0004464808100da178401a8f38810346dc03e800300da000432583232296232427081370292218c2c0857f220202440178fd9231e02f4064861d206a13f442e8597044e4b3c0ef407d800601b403e8035213d01f600080030c96007403e4077806200de0178037096901b6020800100a723248db404190e6000201bc64b26de05a40e0839d06d100c605e80c906364bd2011c0531131002e00084e100060c8c018914a8003000c325800100164074191867506620e548fa84a906d209ec1958365067601dc089802f00a2010c068800d20ae396c31b93470b6a110a006c5bb108d002e00080030c960c8c006834f001600dc027833b02961cac10d8231004615ec96f91ab073a0e6c00385b5008201b41c680d080db0d842224041869e1c6422180d0806f002c00680010006192c1918037008209f40408ec100da000c3258001001a002c01b807706460204117831721821fec0f687b71362172c82d830f0d5a085c7344081869e160c9cb8f56808300dc001800b000200349c1864b06460204020808905a60b5c05580a502960c6c08880ec8113000c191864b000200349c1800b006e0204020831701ba419436c8d5d06d20e1486089b10d5a085c8a84081869e4e5c7e8808080ff160c9cf8313096501de2bd803f874a168a005c00d0002000c32583230016013c19d814b0462045c80c400b800200349c180030c960c8c01b800b213e1c1c01a833304ee010431882d3015e0b5c08880a500770da41cd831a806b08bc2f0872f007d002e01b8003000200349c1834f0c960c8c03f8e2505024a1c95180c301a6035c8d3866f00e243bc900856506ca4e5c81491eb0016178436e80510131002e13b800b0c6214e2005c2770b1e0c5c2358d5d00ee00ec23c80350d5a46540be83590112216c005825a811346540be835910b60a343458ceb1a0e33cc68a86b7212100ee6ae84890076165c1f186a9053e2b3a03fc317006e0004006938301120ad406e80d920ca451c88d83e300fe1222044c037000600040069383069e192c19193970eae3f4431b857d01b1020e43b85e1088e020a020d2ad056e01041b4407d8afa0e949a5404785a603d416b403793b200360008003064604dc0a4800d008e0cc401b833b04ba4e74137827d1a9500de006807d0002000c0a48137008e481c21d84fb06460cc43de8473080a09ec9e19155014a4eb41659065213e08bc009864b016a01bc7de933d03d242fc2408f5d084208bc08588b51d1239d472e8cf31cfa39a47488089092e0bac0738036816b192c1a283690e760e7433185e9065a103c2ed407d80060c8c0008047066200340a4813700fa0cec12e939d04de001c05e80c702de08b499487950a9e1e0203ec003064600040238331001a004c0a48137213e481c21d8473080a138c27d827b275a1a1c9e1829d08ce01f4165909500ce0c6c06080c500e605bc05f8421045e03c405a88b5051224ac05d40b59d1238446aa8e7d1caa1134748407d80060c8c00080470662052409b800d240e11cc202827b00fa419416c402d896e3aec303802c80fb042c3e84047800200340098149026e000c3258323008e01f431b84fd0dd6038c1dd84d900c20934057c64b0646427c16982d7050a03d418d80d30736453a023c001001a004c09b80030c960c8c03e804700060c8c3258001001a004c03e8097829211dc048c08f04961882023c33b273a4064897804181a601c200dd065212a0b42009c149026e000c325832301221db41328013091a4eac1fb400d80020524001864b06460104006801b008e18c404b833b0d11025e001864b06460004006833100361ef404b80af008e13ec3188149026e4eb430f409780060004020800d0036011c31885931c4a0c8c325813709f60cc430984bd046e10c4244902102de0da41c285e9086a05241dc87bd0d0e08bc18b810b116a15b470891510e35011e001832309fa451437583ba8037000c1918001001a0cc4020864b008e18c42718097015e006c13d93ad0676173a00dc01b065502be159822901a60d2a04bc6310c261bf47128757206e0aa47dc90ba808f003402080030002052409b864b064618dc2ba8583003500360208003045e0c5c0008149026e192c19185e100fa410400684fd0dd6) (ReplayFast.packedGroup 6 0x46008800100060c8c1a090d91d42192c18b80130bc200ec01f863104ae00840208f1c8043178418b86590ec61d9c33d86fb0086011c01082c115f6151457240218c6241940ed80210a7209248ce404784aa047c95f40438e0a16bc0218837248a2a043048a82808728642a28a14807f00ec00880130bc2000c18b800106460d0409290d90c9618dc8a484d709de008c78e83cb007e010602c8178807f196433e875d0e7e1b1466f830b060e1c1201dc01100261784000800306464364325803b0c62095c8298317010a1d54419884520b63b74382830b0b5d00ee000801300060c8c3258637002243641a09053026619643ae87630ece021441987310dc219ec37d803a8027000c008800106460d040a1813321b23a84908840304ee313c32c875d0ec61cfc33d810f0e221b54237801f033a0802008c00100060c8c1a0814302664364750864b0022484409586372292131427780130bc2008c1fe8cef0e7a0eac89a86630ca9008e00180011d420c8c1a081430c96006405340138002000c19190d91d420d040998143242204ac325934b04ee0fdc6278d49062e1abc36a8711080218ec89a8201023617fa008c003062e0004191834102863a8401185e100220004001832321b2414c01180030646192c00083410266050c09586370052178418b801321b219643ae87630ece1cc4370867b0df602143aa803b052617fc3be82c10c2e028c0ed81dd042500ee3aa803b04a63734917862880771d5438285af248a1b5c86b8607042a024c3b281e280530004001832321b2315a011c0030646000486c857d04ee315a009c00100060c8c1a0814302664364750864b0026178400e812b0023031c008401d80060004750832321b20d040a18133067a192c31b809b09e6029c1e18443087a03f481440138afa1e4a008c08f017a0324065914d206a00a2000c02300060004009801d0022450412e8263025e00c42f140118026008c0018001002209ec01d86cf2106005424e403b80260044001802304f6192c000801d00760c8c134852723c62762008c03f0006192c00080230026007401d831706d60c8c8d58011030a3c843db403f8006192c00080230026007401d831706d60c8c01f8011027a420c8d5818511521eda01fc0030c9600040118013003a00ec19190ff0bba123c71889d8807705049d483f321b900de87f90408047000c000836b02ca000c000864b0646008c01b85e100261d4411e8007225e1ac406480d702ba10ac9008342806f008c001832300020dac0b0864b00261d44130912f04d21ac494380c901ae057433782990806159427786368047000401185e100060dac79c40238006192c191800106d60d9c0088185027a0cbc00e801304c2183479c82610006192c19185990bce1674262843f017a032c8f184d0803b00040088141236d004e001937100010046001832325ee0002007c4030989002e2cd809a800b403c11040018016000c8f9901d23ea0e54000864b0646003c089800500221324364814b0676012400982f706ae143400e81bf2292156434a401d81820c6c16c4013801e002c00191f502260004191901d000a13240a580510092010c364833b0c960e541b48fef040e452427485590af6415c01d92050b8616c422082f505b100168f991f5072a192c191913506d23fbc8a4855920ae0bec2fb80050aae1872007c0030016407400091f523e60e543258323206608fc0078369226a0bdc8de80110562098c1e88e19005d003e8f991f5072a192c1918fef023213a42ac9057240a098c52d846d0009002e007800306460004005827b003a004c13184f91d8201b419d864b00461cac0a5821b25cd008e13d827d064646f46a0832a8027007400180010016003c03680130646481c84f8357004600fc13d827d0a52011c1fc40238006427c1a9920704f609f43258323056e4e6c3098493096601fc95085d107f2027c2f4401d801e002c0008003064600748a485c70f3d00768db8003062e003c712806d001609ec0008323237a452c19580230b6a08bc046808b05821f2c3f387ab0fde0c3c0c140138c960c8c2bd87910e560e9413485a2801f004c005800306460104007833b046246aa007c013009e098c005800100060c8c0078411003a45242ac880b0bb10076000800b0006013c009825d04c60c8c8de8076801f000c000800b009e004c12e826304ca00741178251064646f42f48e93119236c442088bf006e1bc400740418002002c009804f04ba000c19191bd008200c4195404f8026000400580530047000c32583230f2213848208149004500fe02482d6807708bc8a385e91d264b3c45a40138002000c1918013229215647e790b121e1004e00991b6806b0194950401d8b06184c45540138006002c00083232296161c0099351226e481c35940138006000400583232296161c2708347002646f432582570252052419580bd10160c5481a80290bd2422c00e4029811600a200ec1070f05004e00080030646002c3c8857b0c9600fc094400b802600d411e800100161d4400e40358016004c000928327064a8c00ed287218a15648db400b802644d400080030646452c12482810192030c179801d00161a6c1c7400b80060004191914b0492002c841814910e5002e00180010646452c2bf832b00150076001864b0646))) (q (q (ReplayFast.packedGroup 6 0x13b401b9282802716dc2e4803c8023000c191800118ae051c86c82090039001600180011d42192c1918011000a004c80e839523ea06048f98675036244d411f819906c610ac0a2833b1abe00bc1e185e100760d0a009c01100060004750864b0646004c00f81330032097490880cd085645748df40198022007c19d8001028604cc00c80031d42192c191908320820d8c953839d09d2406c0109065083e078a010c0030c9600640088001003e050c820833b064604cc7509083254e13a400281470bc20944313805e803f000400980050022000c750801f04ba02b487a81e503fe08cc06180ff056e423200fc003000200642f0800500223a8432583230d9e0c5c94992b500c2007c01084e9008a034c06a839d0ac6142a010c64b09e63c7477b808705ba008406980d5073a157c28540219b6213cc1a2920f02de14b418e8e051f2a3e24084849703f600ec694827301ce1b9a00fd2930c964ea4074804b2106007c06980d50051007e96d920e80330004009801100063a848f180190266008200cc0130002000c0088265062e192c104800504a23a84191900d006600ac00c803b241e048408c81b30c6e16642cd937903b2007c2148047004a0da489780d708d2120425b86590ec61d9c33d86fb0eaa1c4c9268042808f004400180011d42192c1918345025a1cec78e835d121e0d4c1d0401981a644bc00c40338002000c80680110026478c130832324960014750864b0536066414c8403001e179c8ae8637276e132c019912f06a64a1c06987428067132c32580ef01a600a61ce861d06d21d9433940198c9603e2009c00300023a8400880190026192c191803304ba0cec00292110052033427786db20321c5403840298002004c0a380110066097400c80030c960c8c43d833b028617847509211019a00a41e18631203207140238d59009204cc2f681e30202063c01e40478db20d0a019c0190002004c0a380030c960c8c43d81430bc2011c62b40239b6234a47258e0504e600cc09340138022004c12e8263000600642f0800500023a84908804d113a3fdc0118028809b00040018ea124220044009825d04c600642f0864b064600bc21583c322ba013452d80550685013600080031d424844009801104ba0c8c325842b04c600bc1e180190bc203a4024d0650685011680d920e80270044001864b00320c8c00286cf00c218c494980011d4206a40099149035e4ea401d807b00e90066008800300023a8400c81332422008619d826104ca192c191819906e24e749b38020803f0c5c020817b12ae23b4486895d0be2256a00cc0010006004413282610c960c8c9258ea10352007c0d58121023218dc00c8049008a02ca024c64b03ce08cc022c0c3225e0da4012c6651f9d006600880030646192c000924b04ca098400f81a9024218dc2cd85991d4206ac3af802b0232082400c84cf094609cc23a402180e2045200fc0131b0a003a002c01100060004750864b0646001480e839523ea06048f98675055a06c4177842b03320e0406685e11b8e01140f392730466007c04f8418803f49cc11980210ef50016001800100220014750864b0646007c099814306760094908804904ba02b4290842b0f2d01263259083077200c63318362804b000400f8143028e04cc0018011000a1784325832310f60094023803103a5011e00880030c961b3c82084e9008d009601280310022009412e8001003e050c0a38133000600142f0812b0051009600180010022001400f814302661b3c342826b004a1efa00fc003000200440028ea10c960c8c00f9211007e4e8c1d5823f1b8e06cc026403f9d42192c191803f21ea02b407481e5035604841198637244203fc08084bf24f100fe908864b252603a4051804b21060ee433180fb06d2081c339401f800600040088ea10646007c018803f03a606cc3398650808f004400180011d42192c191812d014d00fe00f802318ad00ee832841f03cd00a6008800300023a843258323096a0174053801900aa19fa011c01104ba098c000883b05fd007e0008003002200142f08ea10c960c8c3679293003e36149d481a900f606bc3af80752292151c095877b0e4e08cc010c101088d007e00180010022001400ed293002706a4074804b0c010016750864b0646492c13282610afa001437c8637026604741b48121073a483a008c0030c960c8c0008341002247d40eb901d03b647cc7508675002605141518699077a0f0c0a18133067a0b6402b90950bc20d0a009d01d055a0bbc34c4011803a004400180010c96007c009850303ea033c10f80ad05e2078c84e853124f1004e000801f0026178400e801100060c8c1a090d9067a192c43d8021247a076c16c909500ce0d0c1e180828043000c32583230c6e45242778022803f00740088001005207d410f82f1063642748179278803b0004008801300060c8c1a081430266436432592070bc204ac31b801d0172452427782a5274621ec011401d8002000c19183410266050c00892070256004c2f0801d05de12d4152821f08c1004e008800100060c8c1a08143026643643b68277189e000c191800100220d040a181330eda34bc325848d077a00bc00990d904ee18dc26b83cb024a196433e875d0ec61cfc33d8711021e1abc36a846f003e0c3c5e240138b160a9416b934f05a5) (ReplayFast.packedGroup 5 0xc8c1a2800b0266051c0a184650aea026c0f98fd10aa212b41e18e4f00360cec135939d2046001c24084871eba028c0b7801f1f8a20cc6838ee31dd6375c77a84250011006e00180050002002c0a383230266050c2ba8fd1095a192c232809b00223a8419e801b20ca40a407e848280370004008800b0266050c0a3800500060c8c2ba81f30aa2192c2328793067a3f4472783c3095a026c1a185e9087e006c1ab827d06a600341b0866f040a414c1c883170cb21d740428755106621143988eb5265e3bbc7518d071bae398477c8edb05c21d4a00dc00100060c8c3258133028e1e4c18b810b010a20cc422802d0e09002e00180011d42192c19192830a1e002c94980e9008a012c1ce8015a1060da2005c00100063a84008850f250600140e3864b06460d1410490ff20464984005802b02423ea40f2927320e20edc23484810b3a008a005d02304123a8419180450532002c7ae84ad0901004600180011d42484400a80110002006c09980210006192c00a800506460004008801b028604cc2ba84ef0a423a8423285e304ba09ec9e18027003a4194014d09505b1009e03784a9267a03542318536803b000c00280010022005400d81330286178c13d83230c960da41c28147004a097423293ad053a0a4c6278027003a028489580b4803b051c0f181a10cb21d74377802906060072014c7fd06ee1afa013cfbf0039009626e87728037000c00280011d42192c806928301b6098c23985831139005600a80012012315a00ac011000a000c0008ea10c960c8c00d8015004e02f4065883b1a5e027403d903509a218dc06887f70b6610fa00fc16f07fe4ca200dcc570022006c12e82630002051c17f401b8006004400280011d42192c191833d21b20d04099814308ca15d404d81f309e6123425683c300361d9481b827d06a64e7c380866f00e60c6c169401b8c32186c3098d9100360d0c2f4843f213a134407b82d080230004008814f003e0086000800500060c8c236914914b615640a185f5218a3f3c1aa900c803f00040018ea1002248440a780050646003c00f802102860cec11a40218006000475083230c96004400c801f000a053c908800f04a206a40d780250e4e08cc06191250041009600180011d42007c0088323000a192c00c814f2422003c128868500431bf4627860f0de2043a00fc0030646192c0008011003200140a78ea12422003c18b8341028611942f1827b275a14bc82c80790bd210d400ec10b0d5d003e3258323249643fc2bd800f09de123c13d839306824eb4297905900f217741d7824e8033436410493a8802f000c00280011d42192c19180170266)) (q (ReplayFast.packedGroup 4 0x8cc061888b01fe4aec090908d007e4d12004c001000600143258323001246f400b800b02861194066857504f600340cc833b006222aa006c4d70006001413d800100220c8c00b814308da051c09283171d42192c8b7852f006a22ac8b090c50452408c20a839d26961bcc8a3832d079645a423c810b020a085482986590cfa1d9c37d86808017002400b800500060c8c8de800100223a84325900d2506066400584e92292296c2ac855b08da451494b84231f9e49b41aa82330cde0404009400b8c9603a4022804b073a05ac00a40098022001400180011d42192c1918009001604cc0a184650bc615d413d92a7067645bc297873d0452409c079400b800600047509283001641947e181e68017000c0008ea100220c8c325800900324a0c002850f0ca2003c367800b201a006c1a98e2521060c64006866f0dfa40fc054926d1fa6228c241401b8006000475080110646192c0048019250600142878651001e1b3c0058317068a0da41c2839d0736483c077801d00d614b418e801b0901007689281c7016e01a48618d791a5236c477b8ed51e3a00e414586d080370f2c12883170b4e071c1238095126e0854861801b00823c547888d631a1a11c478b401b8cb21d74398859522a21fa2005d1b5026100260008011000600142d38ea10c96) (ReplayFast.packedGroup 3 0x60c8c32580011d420014004901d072a47d40c0850923e606c40058d5f05460e0423985750d660fd407583c3077a195c012800d000e192c1ca8ea105d247d4191834103b600a2006c3430bd216ec21f9057094a1592005d1f5036214241ca901d028a06949cf84b3095a12ac98584370d3206b43da40098006000475092110002004400280030c960c8c00480ad001604cc0a18575001e140c0fa821f001a078c178831b08da17e2007c13306460974066842b095a46fa006c0ad0a0607d410f81e305e2427469592790a622292005c0110002002405680031d42192c191928321b643d40f2825d03fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28173 : (runProg 6 (evenMask 217) (s28173,get4 s28173 0) p28173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h44 h46 h52 h64 h84 h90 h94 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s28173 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4344 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z736 71),(R Z5037 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1773,(R (R Z5644 u96 96) u120 120),Z1773,Z1773⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7285 u52 52),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z194,Z4606,Z194,Z194⟩,⟨(R Z966 u84 84),(R (R Z5173 u84 84) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5768 u112 112),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3341,(R (R Z7470 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z369 71),(R Z4811 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1177,Z5299,Z1177,Z1177⟩,⟨(R (R Z2186 u108 108) u122 122),Z6811,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3635,(R (R Z7695 u28 28) u52 52),Z3635,Z3635⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4929,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5532,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2542 121),(R (R Z7049 u44 44) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3976,(R (R Z7833 u44 44) u108 108),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4426 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z777,(R (R Z5089 u84 84) u96 96),Z777,Z777⟩,⟨Z1818,(R Z5670 u124 124),Z1818,Z1818⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7340,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z287,(R Z4660 u112 112),Z287,Z287⟩,⟨Z1053,Z5218,Z1053,Z1053⟩,⟨(R u71 Z2007 71),(R (R Z5814 u120 120) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3390,Z7505,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z431 65),Z4838,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z5438 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2240 u108 108),(R Z6872 u52 52),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3708,(R Z7730 u52 52),Z3708,Z3708⟩⟩,⟨⟨Z599,Z4969,Z599,Z599⟩,⟨Z1614,(R Z5559 u112 112),Z1614,Z1614⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R (R Z7133 u28 28) u44 44) u108 108),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,(R Z4024 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4478,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z845 65),(R (R Z5113 u84 84) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1867,(R (R Z5705 u120 120) u124 124),Z1867,Z1867⟩,⟨(R u57 Z3032 57),Z7382,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4741,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R Z5243 u96 96),Z1088,Z1088⟩,⟨Z2047,(R (R Z5841 u112 112) u124 124),Z2047,Z2047⟩,⟨Z3470,Z7581,Z3470,Z3470⟩⟩,⟨⟨(R u90 Z482 90),(R Z4866 u124 124),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5466 u112 112),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6923,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3805,Z7776,Z3805,Z3805⟩⟩,⟨⟨Z649,Z4991,Z649,Z649⟩,⟨(R u65 Z1700 65),(R Z5592 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z7193,Z2649,Z2649⟩,Z4103⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4532,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u90 Z899 90),(R (R Z5141 u84 84) u112 112),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1919,(R Z5730 u124 124),Z1919,Z1919⟩,⟨(R u128 (R u127 Z3245 127) 128),(R (R Z7430 u44 44) u108 108),(R u128 (R u127 Z3245 127) 128),(R u128 (R u127 Z3245 127) 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4771 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),Z5272,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2112 121),Z6751,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3528,(R (R Z7656 u44 44) u108 108),Z3528,Z3528⟩⟩,⟨⟨Z525,(R Z4906 u84 84),Z525,Z525⟩,⟨Z1385,(R (R Z5491 u112 112) u120 120),Z1385,Z1385⟩,⟨(R u127 Z2444 127),(R Z6982 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3861,(R Z7810 u52 52),Z3861,Z3861⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5010 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1749,(R (R Z5614 u96 96) u120 120),Z1749,Z1749⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z7246 u52 52),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,(R (R Z4182 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4364 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z745 71),Z5043,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1793,Z5653,Z1793,Z1793⟩,⟨Z2826,(R Z7292 u52 52),Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4624 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z973,(R Z5179 u84 84),Z973,Z973⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5772 u112 112) u124 124),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3357,(R (R Z7475 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z389 1),Z4822,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1195,(R Z5307 u120 120),Z1195,Z1195⟩,⟨Z2204,(R Z6827 u52 52),Z2204,Z2204⟩,⟨Z3647,(R (R Z7708 u44 44) u108 108),Z3647,Z3647⟩⟩,⟨⟨Z577,(R Z4935 u124 124),Z577,Z577⟩,⟨Z1555,Z5538,Z1555,Z1555⟩,⟨(R u121 Z2550 121),Z7071,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3990,(R (R (R Z7838 u44 44) u52 52) u108 108),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4442 u96 96) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z785,(R Z5097 u84 84),Z785,Z785⟩,⟨Z1831,Z5681,Z1831,Z1831⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7349 u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z291,Z4675,Z291,Z291⟩,⟨Z1062,Z5224,Z1062,Z1062⟩,⟨(R u71 Z2016 71),(R (R Z5820 u112 112) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3422,Z7515,Z3422,Z3422⟩⟩,⟨⟨Z462,Z4844,Z462,Z462⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5444,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2310,(R (R (R Z6879 u44 44) u52 52) u108 108),Z2310,Z2310⟩,⟨Z3756,(R Z7749 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z625,Z4975,Z625,Z625⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5568 u112 112),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2632,(R (R Z7148 u44 44) u108 108),Z2632,Z2632⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4487 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5120 u84 84) u96 96) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z5712,Z1871,Z1871⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R Z7392 u44 44) u108 108),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4747,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1103,(R Z5251 u112 112),Z1103,Z1103⟩,⟨Z2055,(R (R Z5848 u112 112) u124 124),Z2055,Z2055⟩,⟨Z3495,(R (R Z7595 u28 28) u52 52),Z3495,Z3495⟩⟩,⟨⟨(R u90 Z486 90),(R Z4883 u112 112),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1358,(R Z5471 u124 124),Z1358,Z1358⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z6928 u44 44) u108 108),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3824,(R (R Z7787 u44 44) u108 108),Z3824,Z3824⟩⟩,⟨⟨Z653,(R Z4995 u112 112),Z653,Z653⟩,⟨Z1706,(R Z5600 u96 96),Z1706,Z1706⟩,⟨Z2656,(R Z7200 u52 52),Z2656,Z2656⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4548 u124 124),Z141,Z141⟩,⟨(R u90 Z910 90),(R Z5149 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1923,(R (R Z5735 u112 112) u120 120),Z1923,Z1923⟩,⟨(R u127 Z3255 127),(R (R Z7440 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4780,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),Z5279,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2121 121),Z6764,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3572,Z7668,Z3572,Z3572⟩⟩,⟨⟨Z535,(R Z4911 u84 84),Z535,Z535⟩,⟨Z1393,(R Z5503 u120 120),Z1393,Z1393⟩,⟨Z2463,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2463,Z2463⟩,⟨Z3866,Z7818,Z3866,Z3866⟩⟩,⟨⟨Z705,Z5016,Z705,Z705⟩,⟨Z1753,(R (R Z5625 u96 96) u112 112),Z1753,Z1753⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R Z7261 u44 44) u108 108),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4382,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z751 71),(R Z5058 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1799,(R Z5661 u124 124),Z1799,Z1799⟩,⟨(R Z2851 u63 63),(R (R Z7303 u44 44) u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4644 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5188 u84 84) u124 124),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1986 7),Z5779,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3376,(R (R Z7483 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z415 65),(R Z4827 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1202,Z5425,Z1202,Z1202⟩,⟨(R Z2213 u44 44),(R (R (R Z6844 u28 28) u44 44) u108 108),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3663,(R (R Z7714 u44 44) u108 108),Z3663,Z3663⟩⟩,⟨⟨Z584,Z4956,Z584,Z584⟩,⟨Z1574,(R Z5544 u112 112),Z1574,Z1574⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7078 u44 44) u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z4002,(R (R Z7845 u44 44) u108 108),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4451 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R Z5102 u84 84) u96 96),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1850,(R Z5689 u112 112),Z1850,Z1850⟩,⟨(R u121 Z2961 121),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z295,(R Z4716 u124 124),Z295,Z295⟩,⟨Z1072,(R Z5232 u120 120),Z1072,Z1072⟩,⟨(R u71 Z2022 71),Z5828,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3428,(R (R Z7529 u28 28) u52 52),Z3428,Z3428⟩⟩,⟨⟨Z470,Z4854,Z470,Z470⟩,⟨(R u121 Z1279 121),Z5450,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2339,(R (R Z6897 u44 44) u108 108),Z2339,Z2339⟩,⟨Z3776,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3776,Z3776⟩⟩,⟨⟨Z631,(R Z4981 u96 96),Z631,Z631⟩,⟨(R u1 Z1666 1),(R Z5574 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2640,(R (R (R Z7168 u44 44) u52 52) u108 108),Z2640,Z2640⟩,(R Z4072 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4500,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z864,(R (R (R Z5124 u84 84) u96 96) u120 120),Z864,Z864⟩,⟨Z1899,Z5717,Z1899,Z1899⟩,⟨(R u121 Z3060 121),Z7400,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4755 u84 84) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1123 u94 94),(R Z5256 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z5860 u120 120) u124 124),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3505,(R (R Z7623 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z500,(R (R Z4887 u112 112) u124 124),Z500,Z500⟩,⟨Z1369,Z5477,Z1369,Z1369⟩,⟨(R u46 Z2370 46),Z6940,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3829,Z7798,Z3829,Z3829⟩⟩,⟨⟨Z663,(R Z4999 u120 120),Z663,Z663⟩,⟨Z1735,(R (R Z5605 u96 96) u120 120),Z1735,Z1735⟩,⟨Z2660,(R (R Z7223 u44 44) u108 108),Z2660,Z2660⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨Z164,Z4570,Z164,Z164⟩,⟨Z922,(R (R Z5154 u84 84) u120 120),Z922,Z922⟩,⟨Z1928,(R Z5754 u112 112),Z1928,Z1928⟩,⟨Z3318,Z7454,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z361 71),Z4801,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),Z5288,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z6782,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3593,(R (R Z7678 u44 44) u108 108),Z3593,Z3593⟩⟩,⟨⟨Z543,(R Z4917 u84 84),Z543,Z543⟩,⟨Z1461,(R (R Z5519 u96 96) u124 124),Z1461,Z1461⟩,⟨(R u57 Z2509 57),(R (R Z7018 u44 44) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3927,Z7822,Z3927,Z3927⟩⟩,⟨⟨(R u7 Z714 7),(R Z5026 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1757,(R (R Z5632 u96 96) u112 112),Z1757,Z1757⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7270 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4403,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z771,(R (R Z5066 u84 84) u112 112),Z771,Z771⟩,⟨Z1814,Z5666,Z1814,Z1814⟩,⟨(R u127 Z2868 127),Z7325,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z269,(R Z4655 u112 112),Z269,Z269⟩,⟨Z1044,Z5212,Z1044,Z1044⟩,⟨(R u7 Z1993 7),(R (R Z5786 u120 120) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3384,(R Z7491 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z424 65),(R Z4833 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5434 u96 96),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2236 u108 108),(R Z6861 u52 52),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3690,(R Z7725 u52 52),Z3690,Z3690⟩⟩,⟨⟨(R Z595 u108 108),Z4962,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u127 Z1595 127),(R Z5548 u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2590,(R Z7118 u28 28),Z2590,Z2590⟩,⟨Z4014,(R (R (R Z7851 u44 44) u52 52) u108 108),Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4462 u96 96) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z817 1),(R Z5109 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1860,Z5694,Z1860,Z1860⟩,⟨Z3018,Z7372,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z316 7),Z4736,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1076,(R Z5238 u96 96),Z1076,Z1076⟩,⟨Z2035,(R (R Z5835 u120 120) u124 124),Z2035,Z2035⟩,⟨Z3443,(R (R Z7548 u44 44) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u90 Z478 90),(R Z4861 u112 112),(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R u90 Z1322 90),Z5458,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6912,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3787,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),Z3787,Z3787⟩⟩,⟨⟨Z641,(R Z4986 u96 96),Z641,Z641⟩,⟨(R u65 Z1692 65),(R Z5582 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,Z7181,Z2645,Z2645⟩,Z4092⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4524,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z888 u26 26),(R Z5133 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1905,Z5726,Z1905,Z1905⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7413 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4764 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5268,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),(R (R Z6744 u44 44) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3521,Z7636,Z3521,Z3521⟩⟩,⟨⟨Z518,(R Z4898 u120 120),Z518,Z518⟩,⟨Z1376,(R Z5486 u124 124),Z1376,Z1376⟩,⟨(R u127 Z2439 127),(R Z6957 u52 52),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3854,Z7802,Z3854,Z3854⟩⟩,⟨⟨Z680,(R Z5005 u112 112),Z680,Z680⟩,⟨Z1741,(R (R Z5610 u96 96) u112 112),Z1741,Z1741⟩,⟨Z2664,(R Z7236 u52 52),Z2664,Z2664⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4594 u112 112),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z941,(R Z5166 u84 84),Z941,Z941⟩,⟨Z1951,Z5762,Z1951,Z1951⟩,⟨Z3333,Z7462,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z365 71),Z4807,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),(R Z5294 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6798,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3616,(R (R Z7684 u44 44) u108 108),Z3616,Z3616⟩⟩,⟨⟨Z547,(R Z4924 u96 96),Z547,Z547⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5525 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),(R (R (R Z7032 u44 44) u52 52) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3955,(R (R Z7827 u44 44) u108 108),Z3955,Z3955⟩⟩,⟨⟨(R u7 Z722 7),Z5032,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1761,(R (R (R Z5636 u96 96) u112 112) u124 124),Z1761,Z1761⟩,⟨Z2761,Z7278,Z2761,Z2761⟩,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4350,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z739 71),(R Z5038 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1787,(R (R Z5645 u96 96) u124 124),Z1787,Z1787⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7287 u44 44) u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4610 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z967 u84 84),(R (R Z5174 u84 84) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1973 u118 118),(R Z5769 u112 112),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3351,Z7471,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z370 71),Z4815,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,(R Z5300 u120 120),Z1182,Z1182⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z6814 u44 44) u108 108),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3642,(R Z7696 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z573,(R Z4930 u112 112),Z573,Z573⟩,⟨(R (R Z1498 u94 94) u125 125),Z5534,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2544 121),(R Z7051 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨(R Z3978 u84 84),Z7834,(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4430 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z779,(R Z5092 u84 84),Z779,Z779⟩,⟨Z1819,(R Z5673 u112 112),Z1819,Z1819⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7343 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z288,(R (R Z4662 u112 112) u120 120),Z288,Z288⟩,⟨Z1054,(R Z5219 u120 120),Z1054,Z1054⟩,⟨(R u71 Z2010 71),(R Z5817 u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3412,(R (R Z7508 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z436,Z4839,Z436,Z436⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5439 u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2241,(R (R Z6874 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3713,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3713,Z3713⟩⟩,⟨⟨Z609,Z4971,Z609,Z609⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5564 u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z7135 u28 28) u52 52),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4484,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),(R (R Z5116 u84 84) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1868 u108 108),Z5709,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z3033 57),Z7383,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4744 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5244 u96 96) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2048,(R (R Z5844 u112 112) u120 120),Z2048,Z2048⟩,⟨Z3471,(R (R Z7584 u44 44) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u90 Z483 90),(R Z4869 u112 112),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5467,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6925,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3806,Z7777,Z3806,Z3806⟩⟩,⟨⟨Z650,Z4992,Z650,Z650⟩,⟨(R u65 Z1701 65),(R (R Z5596 u96 96) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,Z7195,Z2651,Z2651⟩,Z4108⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4535,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u90 Z907 90),(R Z5142 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1920,(R Z5732 u112 112),Z1920,Z1920⟩,⟨(R u128 (R u127 Z3246 127) 128),(R Z7432 u52 52),(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4774,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),Z5273,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),Z6753,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3530,(R (R Z7663 u44 44) u108 108),Z3530,Z3530⟩⟩,⟨⟨Z526,(R (R Z4908 u84 84) u96 96),Z526,Z526⟩,⟨Z1389,Z5495,Z1389,Z1389⟩,⟨(R u127 Z2446 127),(R (R Z6988 u44 44) u108 108),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3862,(R (R (R Z7813 u44 44) u52 52) u108 108),Z3862,Z3862⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5013,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1750,(R (R Z5615 u96 96) u124 124),Z1750,Z1750⟩,⟨(R (R Z2715 u84 84) u120 120),Z7247,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4372 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z746 71),(R Z5044 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1794,(R Z5656 u112 112),Z1794,Z1794⟩,⟨Z2828,Z7298,Z2828,Z2828⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4626,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z976,(R Z5183 u84 84),Z976,Z976⟩,⟨Z1977,Z5774,Z1977,Z1977⟩,⟨Z3372,(R (R Z7479 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z392 1),(R Z4823 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1197,(R (R Z5310 u120 120) u124 124),Z1197,Z1197⟩,⟨Z2207,(R Z6829 u28 28),Z2207,Z2207⟩,⟨Z3649,(R Z7710 u52 52),Z3649,Z3649⟩⟩,⟨⟨Z578,(R Z4953 u96 96),Z578,Z578⟩,⟨Z1558,(R Z5539 u120 120),Z1558,Z1558⟩,⟨(R u121 Z2551 121),Z7073,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3991,(R (R Z7839 u44 44) u108 108),Z3991,Z3991⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4444 u96 96) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z795,(R Z5098 u84 84),Z795,Z795⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5684 u120 120),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z2955 121),(R Z7351 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z292,Z4695,Z292,Z292⟩,⟨Z1064,Z5225,Z1064,Z1064⟩,⟨(R u71 Z2018 71),(R (R Z5821 u112 112) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3424,(R (R Z7518 u44 44) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R Z464 u26 26),Z4851,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u121 Z1274 121),Z5445,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2332,(R (R Z6880 u44 44) u108 108),Z2332,Z2332⟩,⟨Z3762,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3762,Z3762⟩⟩,⟨⟨Z626,(R Z4976 u120 120),Z626,Z626⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5569 u112 112) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),(R (R Z7154 u44 44) u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4490,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),(R (R Z5121 u84 84) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,Z5713,Z1879,Z1879⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R (R Z7393 u44 44) u52 52) u108 108),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4751 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1105,Z5252,Z1105,Z1105⟩,⟨Z2057,(R (R (R Z5850 u112 112) u120 120) u124 124),Z2057,Z2057⟩,⟨Z3498,Z7613,Z3498,Z3498⟩⟩,⟨⟨Z488,(R Z4884 u112 112),Z488,Z488⟩,⟨(R Z1363 u28 28),Z5473,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6937,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3825,(R (R (R Z7792 u44 44) u52 52) u108 108),Z3825,Z3825⟩⟩,⟨⟨Z654,Z4996,Z654,Z654⟩,⟨Z1712,(R (R Z5601 u96 96) u112 112),Z1712,Z1712⟩,⟨Z2657,Z7201,Z2657,Z2657⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨Z161,(R Z4562 u112 112),Z161,Z161⟩,⟨(R Z913 u84 84),(R (R Z5150 u84 84) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1924,(R (R Z5736 u112 112) u124 124),Z1924,Z1924⟩,⟨(R u127 Z3256 127),(R Z7442 u52 52),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4781 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z5283 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),(R (R Z6775 u44 44) u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3579,(R (R Z7669 u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨Z538,(R Z4913 u84 84),Z538,Z538⟩,⟨(R u90 Z1423 90),(R (R Z5506 u120 120) u124 124),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u46 Z2469 46),(R (R Z6999 u28 28) u52 52),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3868,(R (R Z7819 u44 44) u108 108),Z3868,Z3868⟩⟩,⟨⟨(R u7 Z707 7),Z5017,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1754,(R Z5626 u96 96),Z1754,Z1754⟩,⟨Z2719,(R Z7263 u52 52),Z2719,Z2719⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4393 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z754,(R Z5062 u84 84),Z754,Z754⟩,⟨Z1805,Z5663,Z1805,Z1805⟩,⟨(R u127 Z2862 127),Z7304,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z247,(R Z4650 u112 112),Z247,Z247⟩,⟨Z1023,(R (R (R Z5190 u84 84) u120 120) u124 124),Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R Z5780 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3378,(R (R (R Z7484 u44 44) u52 52) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z418 65),(R Z4828 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1206,(R Z5429 u124 124),Z1206,Z1206⟩,⟨Z2226,(R (R Z6846 u28 28) u52 52),Z2226,Z2226⟩,⟨Z3665,(R Z7716 u52 52),Z3665,Z3665⟩⟩,⟨⟨Z586,Z4958,Z586,Z586⟩,⟨Z1591,Z5545,Z1591,Z1591⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7080 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z4004,(R Z7848 u52 52),Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4454 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5105 u84 84),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1851,(R (R Z5690 u112 112) u120 120),Z1851,Z1851⟩,⟨(R u121 Z2962 121),(R (R Z7360 u28 28) u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z296,(R (R Z4722 u120 120) u124 124),Z296,Z296⟩,⟨Z1073,(R Z5233 u124 124),Z1073,Z1073⟩,⟨(R u71 Z2023 71),(R Z5829 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3430,Z7532,Z3430,Z3430⟩⟩,⟨⟨(R u90 Z472 90),Z4855,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u121 Z1280 121),Z5454,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6907 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3778,(R (R Z7761 u28 28) u52 52),Z3778,Z3778⟩⟩,⟨⟨Z632,(R Z4983 u96 96),Z632,Z632⟩,⟨(R u1 Z1668 1),(R Z5575 u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2642,(R Z7172 u52 52),Z2642,Z2642⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4502 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z877,(R (R (R Z5125 u84 84) u96 96) u124 124),Z877,Z877⟩,⟨Z1900,Z5719,Z1900,Z1900⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7401 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4758 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5258,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z5866 u120 120) u124 124),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3512,(R (R Z7627 u44 44) u108 108),Z3512,Z3512⟩⟩,⟨⟨Z503,Z4889,Z503,Z503⟩,⟨Z1372,(R Z5481 u112 112),Z1372,Z1372⟩,⟨Z2401,Z6941,Z2401,Z2401⟩,⟨Z3830,(R (R Z7799 u44 44) u108 108),Z3830,Z3830⟩⟩,⟨⟨(R u46 Z665 46),(R Z5000 u124 124),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1736,(R (R Z5606 u96 96) u124 124),Z1736,Z1736⟩,⟨Z2661,(R Z7225 u52 52),Z2661,Z2661⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨Z178,Z4571,Z178,Z178⟩,⟨Z926,(R (R Z5158 u84 84) u112 112),Z926,Z926⟩,⟨Z1931,Z5755,Z1931,Z1931⟩,⟨Z3319,Z7456,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z362 71),Z4802,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R Z5290 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2131,(R (R Z6789 u44 44) u108 108),Z2131,Z2131⟩,⟨Z3611,(R Z7680 u52 52),Z3611,Z3611⟩⟩,⟨⟨Z544,(R (R Z4918 u84 84) u120 120),Z544,Z544⟩,⟨(R (R Z1469 u30 30) u61 61),Z5521,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z7021,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3935,(R (R Z7823 u44 44) u108 108),Z3935,Z3935⟩⟩,⟨⟨(R u7 Z716 7),(R Z5029 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,(R (R Z5633 u96 96) u112 112),Z1758,Z1758⟩,⟨(R (R Z2744 u54 54) u61 61),Z7273,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4320 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4408,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z772,(R Z5068 u84 84),Z772,Z772⟩,⟨Z1815,Z5667,Z1815,Z1815⟩,⟨(R u127 Z2869 127),(R Z7333 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z270,(R Z4657 u112 112),Z270,Z270⟩,⟨Z1046,(R Z5215 u112 112),Z1046,Z1046⟩,⟨(R u7 Z1995 7),(R Z5789 u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3385,Z7494,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z427 65),(R Z4834 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5435 u96 96),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R Z2237 u108 108),(R (R Z6865 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3691,(R (R Z7727 u44 44) u108 108),Z3691,Z3691⟩⟩,⟨⟨(R Z596 u108 108),(R Z4963 u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u127 Z1597 127),(R Z5549 u124 124),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2596,Z7121,Z2596,Z2596⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4464 u96 96) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z823 1),(R Z5110 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1863,(R Z5695 u120 120),Z1863,Z1863⟩,⟨(R u57 Z3020 57),Z7377,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4737,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,(R Z5239 u96 96),Z1077,Z1077⟩,⟨Z2041,(R Z5838 u112 112),Z2041,Z2041⟩,⟨Z3445,(R (R Z7557 u44 44) u108 108),Z3445,Z3445⟩⟩,⟨⟨Z479,Z4862,Z479,Z479⟩,⟨(R u90 Z1328 90),Z5460,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2347 u125 125),(R (R Z6913 u44 44) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3789,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3789,Z3789⟩⟩,⟨⟨Z644,(R Z4987 u96 96),Z644,Z644⟩,⟨(R u65 Z1694 65),(R (R Z5584 u120 120) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,(R Z7186 u52 52),Z2646,Z2646⟩,(R Z4093 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4526 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z889 u26 26),(R Z5134 u84 84),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1909,Z5727,Z1909,Z1909⟩,⟨(R u128 (R u127 Z3242 127) 128),Z7416,(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨Z334,(R (R Z4765 u84 84) u120 120),Z334,Z334⟩,⟨Z1129,Z5269,Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R Z6746 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3522,(R (R Z7639 u44 44) u108 108),Z3522,Z3522⟩⟩,⟨⟨Z519,(R Z4899 u124 124),Z519,Z519⟩,⟨Z1378,(R Z5488 u112 112),Z1378,Z1378⟩,⟨Z2440,Z6976,Z2440,Z2440⟩,⟨Z3858,(R (R Z7804 u44 44) u108 108),Z3858,Z3858⟩⟩,⟨⟨Z683,Z5006,Z683,Z683⟩,⟨Z1743,(R Z5611 u96 96),Z1743,Z1743⟩,⟨Z2665,Z7237,Z2665,Z2665⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4598,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z958,(R Z5168 u84 84),Z958,Z958⟩,⟨Z1954,Z5764,Z1954,Z1954⟩,⟨Z3335,Z7463,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z366 71),Z4808,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),(R (R Z5295 u112 112) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,(R (R Z6802 u44 44) u108 108),Z2171,Z2171⟩,⟨Z3619,(R Z7688 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z548,Z4925,Z548,Z548⟩,⟨Z1487,Z5526,Z1487,Z1487⟩,⟨(R u121 Z2535 121),(R (R Z7033 u44 44) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3958,(R (R (R Z7828 u44 44) u52 52) u108 108),Z3958,Z3958⟩⟩,⟨⟨(R u7 Z723 7),(R Z5033 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1762,(R Z5639 u96 96),Z1762,Z1762⟩,⟨Z2764,(R (R Z7279 u44 44) u108 108),Z2764,Z2764⟩,Z4338⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4351,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z740 71),(R (R Z5039 u112 112) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1788,(R (R Z5647 u96 96) u120 120),Z1788,Z1788⟩,⟨(R Z2771 u125 125),(R (R (R Z7288 u44 44) u52 52) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4614 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z968 u84 84),(R (R (R Z5175 u84 84) u112 112) u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5770 u112 112),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3352,Z7473,Z3352,Z3352⟩⟩,⟨⟨Z386,(R Z4819 u112 112),Z386,Z386⟩,⟨Z1191,(R Z5301 u124 124),Z1191,Z1191⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z6816 u52 52),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3644,Z7698,Z3644,Z3644⟩⟩,⟨⟨Z574,Z4931,Z574,Z574⟩,⟨Z1553,(R Z5535 u112 112),Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z7059,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3984,(R Z7835 u52 52),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4434 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z780,(R (R Z5095 u84 84) u112 112),Z780,Z780⟩,⟨Z1822,Z5674,Z1822,Z1822⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7346,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z289,(R (R Z4666 u112 112) u124 124),Z289,Z289⟩,⟨Z1056,(R Z5220 u124 124),Z1056,Z1056⟩,⟨(R u71 Z2012 71),(R Z5818 u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3413,(R Z7510 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z440,(R Z4842 u112 112),Z440,Z440⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5440 u96 96) u120 120),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2295,(R Z6876 u52 52),Z2295,Z2295⟩,⟨Z3716,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3716,Z3716⟩⟩,⟨⟨Z620,(R Z4972 u112 112),Z620,Z620⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5566 u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z7141 u44 44) u108 108),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z4036⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4485 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),(R (R Z5117 u84 84) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1869 u108 108),(R Z5710 u112 112),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z3034 57),(R (R Z7384 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4745,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5245 u96 96) u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2052,(R (R Z5845 u112 112) u124 124),Z2052,Z2052⟩,⟨Z3472,(R Z7586 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z484,(R Z4876 u112 112),Z484,Z484⟩,⟨Z1341,Z5469,Z1341,Z1341⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6926,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3818,(R (R Z7778 u44 44) u108 108),Z3818,Z3818⟩⟩,⟨⟨Z651,Z4993,Z651,Z651⟩,⟨(R u65 Z1703 65),(R Z5598 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,(R (R Z7198 u44 44) u108 108),Z2652,Z2652⟩,(R Z4110 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4542 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u90 Z908 90),(R Z5144 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1921,(R Z5733 u112 112),Z1921,Z1921⟩,⟨(R u128 (R u127 Z3247 127) 128),(R Z7434 u28 28),(R u128 (R u127 Z3247 127) 128),(R u128 (R u127 Z3247 127) 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4777 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z5274 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),(R (R Z6760 u44 44) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3534,(R Z7665 u52 52),Z3534,Z3534⟩⟩,⟨⟨Z529,(R Z4909 u84 84),Z529,Z529⟩,⟨Z1390,(R Z5496 u120 120),Z1390,Z1390⟩,⟨(R Z2449 u112 112),(R Z6990 u52 52),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3863,(R (R Z7814 u44 44) u108 108),Z3863,Z3863⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5014 u112 112),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1751,(R (R Z5618 u96 96) u112 112),Z1751,Z1751⟩,⟨(R (R Z2716 u84 84) u124 124),(R (R (R Z7253 u28 28) u44 44) u108 108),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,(R Z4202 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4374,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z748 71),(R Z5048 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1796,Z5657,Z1796,Z1796⟩,⟨Z2829,Z7300,Z2829,Z2829⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4631,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z982,(R (R Z5185 u84 84) u124 124),Z982,Z982⟩,⟨(R u7 Z1981 7),(R Z5776 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3373,Z7480,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z398 1),(R Z4824 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1199,Z5421,Z1199,Z1199⟩,⟨Z2209,(R (R Z6835 u44 44) u108 108),Z2209,Z2209⟩,⟨Z3651,Z7712,Z3651,Z3651⟩⟩,⟨⟨Z580,Z4954,Z580,Z580⟩,⟨Z1559,(R Z5540 u124 124),Z1559,Z1559⟩,⟨Z2556,Z7075,Z2556,Z2556⟩,⟨Z3994,(R (R Z7843 u44 44) u108 108),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4446 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z805 u96 96),(R (R Z5099 u84 84) u120 120),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1847,(R Z5685 u124 124),Z1847,Z1847⟩,⟨(R u121 Z2956 121),(R Z7353 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z293,(R Z4702 u124 124),Z293,Z293⟩,⟨Z1067,Z5229,Z1067,Z1067⟩,⟨(R u71 Z2019 71),(R Z5825 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3425,(R Z7520 u52 52),Z3425,Z3425⟩⟩,⟨⟨Z467,(R Z4852 u112 112),Z467,Z467⟩,⟨(R u121 Z1276 121),(R Z5447 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2334,(R Z6883 u52 52),Z2334,Z2334⟩,⟨Z3763,(R (R Z7752 u28 28) u52 52),Z3763,Z3763⟩⟩,⟨⟨Z628,(R Z4979 u96 96),Z628,Z628⟩,⟨Z1659,(R (R Z5570 u112 112) u124 124),Z1659,Z1659⟩,⟨(R Z2635 u52 52),Z7157,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4494,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),(R (R Z5122 u84 84) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R Z5714 u120 120),Z1893,Z1893⟩,⟨(R u121 Z3058 121),(R (R Z7394 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4753 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,Z5253,Z1108,Z1108⟩,⟨Z2069,(R Z5857 u120 120),Z2069,Z2069⟩,⟨Z3500,(R (R Z7614 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z493,(R Z4885 u112 112),Z493,Z493⟩,⟨(R Z1364 u28 28),(R Z5474 u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6938,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3827,(R (R Z7793 u44 44) u108 108),Z3827,Z3827⟩⟩,⟨⟨(R u46 Z656 46),Z4997,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1726,(R Z5603 u96 96),Z1726,Z1726⟩,⟨Z2658,Z7208,Z2658,Z2658⟩,(R (R Z4138 u84 84) u96 96)⟩⟩,⟨⟨⟨Z162,Z4566,Z162,Z162⟩,⟨Z917,(R Z5151 u84 84),Z917,Z917⟩,⟨Z1925,Z5738,Z1925,Z1925⟩,⟨(R u127 Z3257 127),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4782 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R Z5285 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),Z6779,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3589,(R Z7671 u52 52),Z3589,Z3589⟩⟩,⟨⟨Z540,(R (R Z4914 u84 84) u112 112),Z540,Z540⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z5511 u96 96),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7005 u44 44) u108 108),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3875,Z7820,Z3875,Z3875⟩⟩,⟨⟨(R u7 Z710 7),(R Z5018 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,(R Z5628 u96 96),Z1755,Z1755⟩,⟨Z2735,Z7266,Z2735,Z2735⟩,Z4214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4395 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z758,(R Z5063 u84 84),Z758,Z758⟩,⟨Z1808,Z5664,Z1808,Z1808⟩,⟨(R u127 Z2865 127),Z7306,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z267,(R Z4652 u112 112),Z267,Z267⟩,⟨Z1032,(R Z5209 u96 96),Z1032,Z1032⟩,⟨(R u7 Z1990 7),(R Z5783 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3380,(R Z7486 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4831 u96 96) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5432 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2230,(R (R Z6852 u44 44) u108 108),Z2230,Z2230⟩,⟨Z3670,(R (R Z7719 u44 44) u108 108),Z3670,Z3670⟩⟩,⟨⟨Z589,(R Z4959 u112 112),Z589,Z589⟩,⟨(R u127 Z1592 127),Z5546,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7111,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z4008,(R (R (R Z7849 u44 44) u52 52) u108 108),Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4456 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z5106 u84 84),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1854,(R (R Z5691 u112 112) u124 124),Z1854,Z1854⟩,⟨(R u121 Z2963 121),(R (R Z7366 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z298,(R Z4733 u84 84),Z298,Z298⟩,⟨Z1074,(R Z5236 u96 96),Z1074,Z1074⟩,⟨Z2024,(R Z5830 u124 124),Z2024,Z2024⟩,⟨Z3437,(R (R Z7535 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨Z473,(R Z4857 u124 124),Z473,Z473⟩,⟨(R u90 Z1316 90),Z5456,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6909,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3780,(R Z7762 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z635,(R (R Z4984 u96 96) u112 112),Z635,Z635⟩,⟨(R u1 Z1672 1),(R Z5579 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2643,Z7173,Z2643,Z2643⟩,Z4080⟩⟩,⟨⟨⟨Z87,(R Z4506 u124 124),Z87,Z87⟩,⟨Z880,(R Z5128 u84 84),Z880,Z880⟩,⟨Z1902,(R Z5723 u124 124),Z1902,Z1902⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7407 u44 44) u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4761 u84 84) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5260,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z6727 u44 44) u108 108),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3517,(R (R (R Z7628 u44 44) u52 52) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z514,(R Z4892 u124 124),Z514,Z514⟩,⟨Z1373,Z5484,Z1373,Z1373⟩,⟨Z2402,(R (R Z6942 u44 44) u108 108),Z2402,Z2402⟩,⟨Z3833,Z7800,Z3833,Z3833⟩⟩,⟨⟨(R u46 Z667 46),Z5002,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1739,(R Z5608 u96 96),Z1739,Z1739⟩,⟨Z2662,Z7227,Z2662,Z2662⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨Z182,(R Z4578 u120 120),Z182,Z182⟩,⟨Z938,(R (R Z5163 u84 84) u124 124),Z938,Z938⟩,⟨(R u46 Z1935 46),(R Z5759 u124 124),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z3326,(R (R Z7457 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z363 71),Z4803,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R Z5292 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,(R Z6791 u52 52),Z2136,Z2136⟩,⟨Z3613,(R (R Z7682 u44 44) u108 108),Z3613,Z3613⟩⟩,⟨⟨Z545,(R (R Z4919 u84 84) u124 124),Z545,Z545⟩,⟨(R (R Z1470 u30 30) u61 61),Z5522,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2515 57),(R (R Z7027 u44 44) u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3939,Z7824,Z3939,Z3939⟩⟩,⟨⟨(R u7 Z719 7),Z5030,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1759,(R (R Z5634 u96 96) u112 112),Z1759,Z1759⟩,⟨Z2757,(R (R Z7274 u44 44) u108 108),Z2757,Z2757⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4416 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z774,(R Z5069 u84 84),Z774,Z774⟩,⟨Z1816,Z5668,Z1816,Z1816⟩,⟨(R Z2874 u120 120),Z7336,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z271,(R Z4658 u112 112),Z271,Z271⟩,⟨Z1050,Z5216,Z1050,Z1050⟩,⟨(R u7 Z1996 7),(R Z5798 u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3386,(R (R Z7497 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4835 u96 96) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z5436 u96 96) u112 112),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R Z2238 u108 108),(R Z6867 u52 52),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3696,(R (R (R Z7728 u44 44) u52 52) u108 108),Z3696,Z3696⟩⟩,⟨⟨(R Z597 u108 108),Z4967,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u127 Z1598 127),Z5553,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2602,(R (R Z7124 u44 44) u108 108),Z2602,Z2602⟩,Z4020⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4470,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z840 65),(R Z5111 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1865 u108 108),(R Z5696 u124 124),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z3021 57),Z7378,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4738 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1079,(R (R Z5240 u96 96) u112 112),Z1079,Z1079⟩,⟨Z2042,(R Z5839 u112 112),Z2042,Z2042⟩,⟨Z3446,(R (R (R Z7562 u44 44) u52 52) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u90 Z480 90),Z4864,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5462 u124 124),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6915 u52 52),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3801,(R Z7767 u28 28),Z3801,Z3801⟩⟩,⟨⟨Z646,(R (R Z4988 u96 96) u120 120),Z646,Z646⟩,⟨(R u65 Z1695 65),(R Z5588 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2647,Z7187,Z2647,Z2647⟩,(R Z4095 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4528 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u90 Z895 90),(R (R Z5135 u84 84) u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1911,Z5728,Z1911,Z1911⟩,⟨(R u128 (R u127 Z3243 127) 128),(R (R Z7419 u44 44) u108 108),(R u128 (R u127 Z3243 127) 128),(R u128 (R u127 Z3243 127) 128)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4766 u84 84) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R Z5270 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z6748,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3524,(R Z7641 u52 52),Z3524,Z3524⟩⟩,⟨⟨Z522,(R (R Z4901 u120 120) u124 124),Z522,Z522⟩,⟨Z1381,(R Z5489 u112 112),Z1381,Z1381⟩,⟨(R u127 Z2441 127),(R (R Z6978 u44 44) u108 108),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3859,(R Z7806 u52 52),Z3859,Z3859⟩⟩,⟨⟨Z689,Z5008,Z689,Z689⟩,⟨Z1744,(R Z5612 u96 96),Z1744,Z1744⟩,⟨Z2695,(R Z7238 u28 28),Z2695,Z2695⟩,(R Z4174 u84 84)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4602,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z961,(R (R Z5170 u84 84) u124 124),Z961,Z961⟩,⟨Z1957,(R Z5765 u120 120),Z1957,Z1957⟩,⟨Z3337,(R (R Z7464 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z367 71),Z4809,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),(R (R Z5296 u112 112) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z6804 u52 52),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3620,(R Z7692 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z551,Z4926,Z551,Z551⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5529 u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2538 121),(R Z7036 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨(R Z3967 u124 124),(R (R Z7829 u44 44) u108 108),(R Z3967 u124 124),(R Z3967 u124 124)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5034 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,(R (R Z5640 u96 96) u120 120),Z1763,Z1763⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7281 u52 52),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4340⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4362 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z742 71),(R (R Z5040 u112 112) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1790,(R (R (R Z5650 u96 96) u120 120) u124 124),Z1790,Z1790⟩,⟨Z2825,(R (R Z7289 u44 44) u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4622 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z971,(R (R (R Z5176 u84 84) u112 112) u124 124),Z971,Z971⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5771 u112 112) u120 120),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3353,Z7474,Z3353,Z3353⟩⟩,⟨⟨Z387,Z4820,Z387,Z387⟩,⟨Z1193,(R Z5304 u120 120),Z1193,Z1193⟩,⟨Z2189,(R (R Z6825 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3645,(R (R Z7701 u44 44) u108 108),Z3645,Z3645⟩⟩,⟨⟨Z575,Z4933,Z575,Z575⟩,⟨Z1554,Z5536,Z1554,Z1554⟩,⟨(R u121 Z2548 121),(R (R Z7064 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3989,(R (R Z7837 u44 44) u108 108),Z3989,Z3989⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4438 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z783,(R Z5096 u84 84),Z783,Z783⟩,⟨Z1825,(R Z5680 u112 112),Z1825,Z1825⟩,⟨(R u57 Z2939 57),Z7348,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z290,Z4674,Z290,Z290⟩,⟨Z1058,(R Z5222 u96 96),Z1058,Z1058⟩,⟨(R u71 Z2013 71),(R Z5819 u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3415,(R Z7512 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z461 u26 26),Z4843,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5441 u96 96) u124 124),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u46 Z2302 46),(R (R Z6878 u44 44) u108 108),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3742,(R (R Z7746 u28 28) u52 52),Z3742,Z3742⟩⟩,⟨⟨Z621,Z4973,Z621,Z621⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5567 u112 112),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2613,Z7145,Z2613,Z2613⟩,(R Z4038 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4486 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z851 65),(R (R Z5119 u84 84) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1870 u108 108),Z5711,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7388 u44 44) u108 108),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4746,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5248,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2053,(R (R Z5847 u112 112) u120 120),Z2053,Z2053⟩,⟨Z3489,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u90 Z485 90),Z4879,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1355,(R Z5470 u120 120),Z1355,Z1355⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6927,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3823,(R Z7780 u52 52),Z3823,Z3823⟩⟩,⟨⟨Z652,Z4994,Z652,Z652⟩,⟨(R u65 Z1704 65),(R Z5599 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,Z7199,Z2655,Z2655⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4546 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z909,(R (R Z5145 u84 84) u120 120),Z909,Z909⟩,⟨Z1922,(R Z5734 u112 112),Z1922,Z1922⟩,⟨(R u127 Z3254 127),Z7437,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4778,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R Z5275 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),(R Z6762 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3550,Z7667,Z3550,Z3550⟩⟩,⟨⟨Z531,(R Z4910 u84 84),Z531,Z531⟩,⟨Z1391,(R Z5497 u124 124),Z1391,Z1391⟩,⟨(R u46 Z2458 46),(R Z6996 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3864,(R Z7817 u52 52),Z3864,Z3864⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5015,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1752,(R (R Z5623 u96 96) u124 124),Z1752,Z1752⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R Z7255 u28 28) u52 52),(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩,(R Z4204 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4376,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z749 71),(R Z5051 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1797,(R Z5660 u120 120),Z1797,Z1797⟩,⟨(R Z2850 u63 63),Z7302,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4642 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5187 u84 84) u120 120),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1984 7),(R Z5777 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3375,Z7482,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z405 1),(R Z4826 u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1200,(R Z5424 u112 112),Z1200,Z1200⟩,⟨(R Z2210 u44 44),(R Z6837 u52 52),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3656,Z7713,Z3656,Z3656⟩⟩,⟨⟨Z583,Z4955,Z583,Z583⟩,⟨Z1564,Z5543,Z1564,Z1564⟩,⟨Z2560,Z7077,Z2560,Z2560⟩,⟨Z3996,(R (R (R Z7844 u44 44) u52 52) u108 108),Z3996,Z3996⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4450 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z807 u96 96) u112 112),(R (R Z5100 u84 84) u124 124),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1848,(R Z5687 u112 112),Z1848,Z1848⟩,⟨(R u121 Z2957 121),(R Z7357 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z294,(R Z4703 u124 124),Z294,Z294⟩,⟨Z1070,Z5231,Z1070,Z1070⟩,⟨(R u71 Z2021 71),(R Z5826 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3427,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u90 Z469 90),Z4853,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u121 Z1277 121),Z5448,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,Z6892,Z2336,Z2336⟩,⟨Z3775,(R (R Z7757 u28 28) u52 52),Z3775,Z3775⟩⟩,⟨⟨Z629,(R Z4980 u96 96),Z629,Z629⟩,⟨(R u1 Z1663 1),Z5573,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2637 u52 52),(R (R Z7163 u44 44) u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4498,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z859,(R (R Z5123 u84 84) u96 96),Z859,Z859⟩,⟨Z1894,(R Z5715 u124 124),Z1894,Z1894⟩,⟨(R u121 Z3059 121),Z7398,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4754 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1114,(R Z5255 u120 120),Z1114,Z1114⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5858 u124 124),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3501,(R Z7616 u52 52),Z3501,Z3501⟩⟩,⟨⟨Z497,(R (R Z4886 u112 112) u120 120),Z497,Z497⟩,⟨(R Z1365 u28 28),Z5476,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6939,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3828,(R Z7794 u52 52),Z3828,Z3828⟩⟩,⟨⟨Z657,Z4998,Z657,Z657⟩,⟨Z1729,(R Z5604 u96 96),Z1729,Z1729⟩,⟨Z2659,(R (R Z7211 u44 44) u108 108),Z2659,Z2659⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨Z163,Z4568,Z163,Z163⟩,⟨Z919,(R Z5153 u84 84),Z919,Z919⟩,⟨(R u46 Z1926 46),(R Z5747 u120 120),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7451 u28 28) u52 52),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4800 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),Z5286,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),Z6780,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3591,(R (R Z7674 u44 44) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z541,(R Z4915 u84 84),Z541,Z541⟩,⟨Z1447,(R (R Z5514 u96 96) u112 112),Z1447,Z1447⟩,⟨Z2507,Z7017,Z2507,Z2507⟩,⟨Z3881,(R Z7821 u52 52),Z3881,Z3881⟩⟩,⟨⟨(R u7 Z713 7),(R Z5019 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1756,(R (R Z5630 u96 96) u124 124),Z1756,Z1756⟩,⟨(R (R Z2740 u54 54) u61 61),Z7267,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4244 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4396 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z770,(R Z5064 u84 84),Z770,Z770⟩,⟨Z1813,(R Z5665 u112 112),Z1813,Z1813⟩,⟨(R u127 Z2866 127),Z7313,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z268,(R Z4654 u112 112),Z268,Z268⟩,⟨Z1041,Z5210,Z1041,Z1041⟩,⟨(R u7 Z1992 7),(R Z5784 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3382,(R Z7488 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z422 65),(R Z4832 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5433 u96 96),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2233,(R (R Z6859 u44 44) u108 108),Z2233,Z2233⟩,⟨Z3689,(R (R Z7723 u44 44) u108 108),Z3689,Z3689⟩⟩,⟨⟨(R Z594 u108 108),Z4960,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u127 Z1594 127),Z5547,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2589,(R (R Z7114 u44 44) u108 108),Z2589,Z2589⟩,⟨Z4010,(R (R Z7850 u44 44) u108 108),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4458 u96 96) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z814 1),(R (R Z5108 u84 84) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1857,Z5693,Z1857,Z1857⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7370,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z4734,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1075,(R Z5237 u96 96),Z1075,Z1075⟩,⟨Z2030,(R Z5833 u124 124),Z2030,Z2030⟩,⟨Z3441,Z7547,Z3441,Z3441⟩⟩,⟨⟨(R u90 Z476 90),Z4860,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 Z1317 90),(R Z5457 u112 112),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6911,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3783,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3783,Z3783⟩⟩,⟨⟨Z637,(R Z4985 u96 96),Z637,Z637⟩,⟨(R u65 Z1689 65),(R Z5581 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2644,Z7179,Z2644,Z2644⟩,Z4082⟩⟩,⟨⟨⟨Z88,Z4514,Z88,Z88⟩,⟨Z887,(R (R Z5131 u84 84) u112 112),Z887,Z887⟩,⟨Z1903,(R Z5725 u112 112),Z1903,Z1903⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7412,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4762 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5262,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2083,Z6737,Z2083,Z2083⟩,⟨Z3519,Z7634,Z3519,Z3519⟩⟩,⟨⟨Z515,(R Z4896 u124 124),Z515,Z515⟩,⟨Z1375,(R Z5485 u120 120),Z1375,Z1375⟩,⟨Z2438,(R (R Z6955 u44 44) u108 108),Z2438,Z2438⟩,⟨Z3835,(R Z7801 u52 52),Z3835,Z3835⟩⟩,⟨⟨Z679,Z5004,Z679,Z679⟩,⟨Z1740,(R Z5609 u96 96),Z1740,Z1740⟩,⟨Z2663,(R (R Z7234 u44 44) u108 108),Z2663,Z2663⟩,(R (R Z4162 u84 84) u112 112)⟩⟩,⟨⟨⟨Z185,(R Z4582 u124 124),Z185,Z185⟩,⟨Z940,(R (R Z5165 u84 84) u112 112),Z940,Z940⟩,⟨Z1937,(R Z5761 u112 112),Z1937,Z1937⟩,⟨Z3327,(R Z7459 u52 52),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z364 71),(R Z4806 u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),(R Z5293 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z2141 46),(R Z6796 u28 28),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3614,(R (R (R Z7683 u44 44) u52 52) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z546,Z4922,Z546,Z546⟩,⟨(R (R Z1471 u30 30) u61 61),Z5523,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2516 57),(R Z7029 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨(R Z3947 u112 112),(R Z7825 u52 52),(R Z3947 u112 112),(R Z3947 u112 112)⟩⟩,⟨⟨(R u7 Z720 7),Z5031,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1760,(R (R (R Z5635 u96 96) u112 112) u120 120),Z1760,Z1760⟩,⟨Z2758,(R Z7276 u52 52),Z2758,Z2758⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4422 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z775,(R (R Z5071 u84 84) u124 124),Z775,Z775⟩,⟨Z1817,(R Z5669 u120 120),Z1817,Z1817⟩,⟨Z2888,(R (R Z7339 u44 44) u108 108),Z2888,Z2888⟩⟩,⟨⟨Z286,(R Z4659 u112 112),Z286,Z286⟩,⟨Z1051,Z5217,Z1051,Z1051⟩,⟨(R u7 Z1997 7),(R Z5805 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3388,(R Z7499 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4836 u96 96) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R Z5437 u96 96),Z1235,Z1235⟩,⟨(R Z2239 u108 108),(R (R Z6870 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3706,(R (R Z7729 u44 44) u108 108),Z3706,Z3706⟩⟩,⟨⟨(R Z598 u108 108),Z4968,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1600 u96 96),(R Z5557 u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7132 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,(R Z4022 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4472,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z843 65),(R (R Z5112 u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1866 u108 108),(R Z5703 u124 124),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z3022 57),(R (R Z7379 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4739,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,(R Z5242 u96 96),Z1082,Z1082⟩,⟨Z2044,(R (R Z5840 u112 112) u120 120),Z2044,Z2044⟩,⟨Z3469,(R Z7578 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z481,(R Z4865 u120 120),Z481,Z481⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5465,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6920,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3803,(R (R Z7768 u28 28) u52 52),Z3803,Z3803⟩⟩,⟨⟨Z647,(R (R Z4989 u96 96) u124 124),Z647,Z647⟩,⟨(R u65 Z1698 65),(R (R Z5591 u96 96) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,Z7191,Z2648,Z2648⟩,Z4100⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4530,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,(R Z5138 u84 84),Z897,Z897⟩,⟨Z1914,(R Z5729 u120 120),Z1914,Z1914⟩,⟨(R u128 (R u127 Z3244 127) 128),(R Z7421 u52 52),(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4769,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),Z5271,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2105,Z6749,Z2105,Z2105⟩,⟨Z3527,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3527,Z3527⟩⟩,⟨⟨Z523,(R Z4904 u84 84),Z523,Z523⟩,⟨Z1384,(R Z5490 u112 112),Z1384,Z1384⟩,⟨(R u127 Z2443 127),(R Z6980 u52 52),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3860,(R (R Z7808 u44 44) u108 108),Z3860,Z3860⟩⟩,⟨⟨(R Z699 u94 94),(R Z5009 u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1746,(R Z5613 u96 96),Z1746,Z1746⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R Z7244 u44 44) u108 108),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,(R (R Z4178 u84 84) u120 120)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4603,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z964 u84 84),(R (R Z5172 u84 84) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1963,(R Z5766 u124 124),Z1963,Z1963⟩,⟨Z3339,Z7469,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z368 71),(R Z4810 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),Z5298,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z6808 u28 28),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3632,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3632,Z3632⟩⟩,⟨⟨Z557,Z4927,Z557,Z557⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5530 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),Z7042,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3974,(R Z7832 u52 52),Z3974,Z3974⟩⟩,⟨⟨(R u71 Z733 71),(R Z5036 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1764,(R (R Z5641 u96 96) u124 124),Z1764,Z1764⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7283 u44 44) u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4342 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28173 ok28173)
