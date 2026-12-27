import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s44082 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1941725) (lf 90117) (lf 90117)) (node (lf 1826975) (lf 1117009263874179083) (lf 1826975) (lf 1826975)) (node (lf 12953559197) (lf 9150539925943575281722) (lf 12953559197) (lf 12953559197)) (node (lf 66526426882121) (lf 8560226073697495678984) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 42334217805837) (lf 3277083) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282290339) (lf 8412616101106624823320) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768226848774) (lf 9150611991234194735176) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7181475939) (lf 909804096448970764) (lf 7181475939) (lf 7181475939))) (node (node (lf 14161191059) (lf 3162439) (lf 14161191059) (lf 14161191059)) (node (lf 8707709976289488486540) (lf 981870487116922908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 120410416439491) (lf 125351842578528) (lf 120410416439491) (lf 120410416439491)) (node (lf 66528037642341) (lf 7453223280784909303834) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 48929945346057) (lf 3457387) (lf 48929945346057) (lf 48929945346057)) (node (lf 1098981675319574692) (lf 7896161325630509187124) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 941365585509941392) (lf 134701583630378) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1076488969238724782) (lf 1044931877553242160) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 1335431) (lf 925793) (lf 1335431) (lf 1335431)) (node (lf 105563720745112) (lf 125351842578443) (lf 105563720745112) (lf 105563720745112)) (node (lf 106115691405487) (lf 7896161332227578953792) (lf 106115691405487) (lf 106115691405487)) (node (lf 103972048137830297449857048) (lf 8191020978444014092300) (lf 103972048137830297449857048) (lf 103972048137830297449857048))) (node (node (lf 918828892453732493) (lf 3326247) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15637717129) (lf 8486466127796380549144) (lf 15637717129) (lf 15637717129)) (node (lf 8486466157489704943750) (lf 1026932872743518284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1603338648727339076) (lf 909808493555810324) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 86321931657363) (lf 3211601) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819243183) (lf 837764096207568940) (lf 12819243183) (lf 12819243183)) (node (lf 1495239061920055308) (lf 1103472077786349576) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15638241481) (lf 792723700276658212) (lf 15638241481) (lf 15638241481))) (node (node (lf 50031738724379) (lf 3375481) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841255) (lf 8486529193584326639668) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430134467) (lf 134705744511032) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 1071965570347876408) (lf 679987) (lf 679987)))) (node (node (node (lf 4630814725) (lf 3260681) (lf 4630814725) (lf 4630814725)) (node (lf 15235080355) (lf 8412490000317058220056) (lf 15235080355) (lf 15235080355)) (node (lf 35738356228145) (lf 105560633245760) (lf 35738356228145) (lf 35738356228145)) (node (lf 990912328639266970) (lf 8781343810401557757964) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 1433745) (lf 3326257) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 1116976278525575192) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933166948361) (lf 1035944469373648980) (lf 48933166948361) (lf 48933166948361)) (node (lf 56631493189671) (lf 6493992586751244533782) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 6641530511650192507012) (lf 3277145) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11216124835161333661712) (lf 94565516967980) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5436465223) (lf 1103509461450686476) (lf 5436465223) (lf 5436465223)) (node (lf 131407411962027) (lf 1044926379994841126) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 981886983952629915) (lf 900814488306286603) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35737953558553) (lf 864791191529979958) (lf 35737953558553) (lf 35737953558553)) (node (lf 134155184283796) (lf 1103512766159634536) (lf 134155184283796) (lf 134155184283796)) (node (lf 2007221) (lf 1044949469739221060) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1122313) (lf 3178773) (lf 1122313) (lf 1122313)) (node (lf 12148121765) (lf 819738701508034584) (lf 12148121765) (lf 12148121765)) (node (lf 1017928978064261315) (lf 954873078608461896) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 12913153249393756454942) (lf 7453277316283856453644) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 11879456909) (lf 3440955) (lf 11879456909) (lf 11879456909)) (node (lf 1351104630041640972) (lf 7527172387765978988572) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 127557309112456) (lf 1053959967663194198) (lf 127557309112456) (lf 127557309112456)) (node (lf 135805726941351) (lf 1044917583901818902) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 118207768879251) (lf 3391845) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170915) (lf 837768494254080052) (lf 12148170915) (lf 12148170915)) (node (lf 14966972615) (lf 1103475378200330276) (lf 14966972615) (lf 14966972615)) (node (lf 62129856929895) (lf 93464394399786) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14832345237) (lf 105562176749632) (lf 14832345237) (lf 14832345237)) (node (lf 105016045559979) (lf 1026920777310273590) (lf 105016045559979) (lf 105016045559979)) (node (lf 122609976533143) (lf 891787497708126216) (lf 122609976533143) (lf 122609976533143)) (lf 16577781943)))) (node (node (node (node (lf 155659) (lf 16577847519) (lf 155659) (lf 155659)) (node (lf 12819095703) (lf 1053962166686400523) (lf 12819095703) (lf 12819095703)) (node (lf 7084401006900703232156) (lf 1035930175722487866) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 66526963769429) (lf 5682263784414951669772) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 81000834017453136196747268) (lf 3440925) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 15503646887) (lf 918817893310365720) (lf 15503646887) (lf 15503646887)) (node (lf 127007083520195) (lf 9150639012831959007304) (lf 127007083520195) (lf 127007083520195)) (node (lf 15772459235) (lf 7010438369321756573716) (lf 15772459235) (lf 15772459235))) (node (node (lf 12013756563) (lf 3293511) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 1026906484464451612) (lf 3288719403) (lf 3288719403)) (node (lf 981897982156300482) (lf 128650377511008) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13282160193960349040712) (lf 909811792090693658) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 48932092846101) (lf 3244399) (lf 48932092846101) (lf 48932092846101)) (node (lf 1098981675319459988) (lf 954862084565925940) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 114912656949392) (lf 1103490772168654896) (lf 114912656949392) (lf 114912656949392)) (node (lf 7584211025) (lf 936853181466918968) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 128650377510923) (lf 1335331) (lf 1335331)) (node (lf 106115691372703) (lf 954868681635692608) (lf 106115691372703) (lf 106115691372703)) (node (lf 1558297154224275530) (lf 6124994649384040972300) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 253969) (lf 3260715) (lf 253969) (lf 253969)) (node (lf 1044931881714614408) (lf 9150566928849641881624) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729259987013) (lf 9150639015030982262860) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307497681061) (lf 855765298966937620) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 117108525670547) (lf 3375445) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452267) (lf 900814490990870572) (lf 16040452267) (lf 16040452267)) (node (lf 121509793849485) (lf 134699301666824) (lf 121509793849485) (lf 121509793849485)) (node (lf 61030076604459) (lf 1044925280483213348) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 85232590957988797898440714) (lf 3539321) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 135802505322663) (lf 9150620987438333214772) (lf 135802505322663) (lf 135802505322663)) (node (lf 8043744303020015894674) (lf 16442392644) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007251) (lf 1071971067906097208) (lf 2007251) (lf 2007251)))) (node (node (node (lf 10000375941) (lf 3195149) (lf 10000375941) (lf 10000375941)) (node (lf 29140078338083) (lf 6862999526919656341528) (lf 29140078338083) (lf 29140078338083)) (node (lf 12953559217) (lf 9150611986836148224064) (lf 12953559217) (lf 12953559217)) (node (lf 14832853149) (lf 738667310608580620) (lf 14832853149) (lf 14832853149))) (node (node (lf 1695903) (lf 3473717) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 9150359765465805717532) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 57729796874249) (lf 8486529211176512684116) (lf 57729796874249) (lf 57729796874249)) (node (lf 108203214782563847118798886) (lf 7453232285785140805654) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7822230220957683957892) (lf 3473755) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879686289) (lf 9150620983040286703660) (lf 11879686289) (lf 11879686289)) (node (lf 6375989323) (lf 1103490770289606676) (lf 6375989323) (lf 6375989323)) (node (lf 1071986469458690218) (lf 8560145025396877279270) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 15944730714125) (lf 819754097288069172) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524816023605) (lf 900819988549009462) (lf 66524816023605) (lf 66524816023605)) (node (lf 52232775720983) (lf 7674476113383164837896) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147447) (lf 8781587036667273412678) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 9740205143286557491204) (lf 3326229) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15369412773) (lf 9150404799263056248856) (lf 15369412773) (lf 15369412773)) (node (lf 55531042054213) (lf 963880277863219272) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967070935) (lf 855760899175546892) (lf 14967070935) (lf 14967070935))) (node (node (lf 14026940553) (lf 3162431) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292621) (lf 918820092333621276) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829979623499) (lf 1026938370301657174) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870068535266394278) (lf 8191210135125922136086) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 118209782145171) (lf 3539301) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388627) (lf 8043645206227906461748) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434569) (lf 1103492970386636836) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503521126143666995246) (lf 8191264189316566958122) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 121506572181645) (lf 1053952271081603083) (lf 121506572181645) (lf 121506572181645)) (node (lf 102816351084699) (lf 8486529194683838267446) (lf 102816351084699) (lf 102816351084699)) (node (lf 999917328870719638) (lf 1071931485487300616) (lf 999917328870719638) (lf 999917328870719638)) (lf 8121032793)))) (node (node (node (node (lf 548883) (lf 16510730462) (lf 548883) (lf 548883)) (node (lf 12953313437) (lf 125351037239307) (lf 12953313437) (lf 12953313437)) (node (lf 34638576148527) (lf 1116994970223247418) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526426865689) (lf 6493920523659648335884) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 112710479126669) (lf 3195173) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879637157) (lf 954846690329395224) (lf 11879637157) (lf 11879637157)) (node (lf 118211393151171) (lf 954875278705459276) (lf 118211393151171) (lf 118211393151171)) (node (lf 15504007363) (lf 738671706507608084) (lf 15504007363) (lf 15504007363))) (node (node (lf 29139004497941) (lf 3162443) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 1116978477548830748) (lf 3154468903) (lf 3154468903)) (node (lf 1053962173398212802) (lf 9150621013826612281444) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136904835916005) (lf 936833390794637338) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10268893333) (lf 3482023) (lf 10268893333) (lf 10268893333)) (node (lf 34638441930775) (lf 8486466143189543338036) (lf 34638441930775) (lf 34638441930775)) (node (lf 6107619411) (lf 1103512762401538096) (lf 6107619411) (lf 6107619411)) (node (lf 7584161841) (lf 1071961172301299768) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1409359877) (lf 3260675) (lf 1409359877) (lf 1409359877)) (node (lf 6644097059) (lf 6715317487938654404632) (lf 6644097059) (lf 6644097059)) (node (lf 105015911309487) (lf 9150548936441364922432) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610379350219) (lf 675616914483101708) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 385035) (lf 3457325) (lf 385035) (lf 385035)) (node (lf 1400875) (lf 83570400690200) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 8486466160781729382484) (lf 44535120453641) (lf 44535120453641)) (node (lf 1099005867797004452) (lf 7674755343157132083220) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 117108525703317) (lf 3490133) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 954857686519414828) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062970472298815690) (lf 134699301928968) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1630363545428901930) (lf 792724797640802342) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 102814874558611) (lf 3383707) (lf 102814874558611) (lf 102814874558611)) (node (lf 1107989974220161190) (lf 837769592691966006) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1531272257522516036) (lf 1103509465343000646) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023603) (lf 1044957166320730168) (lf 2023603) (lf 2023603)))) (node (node (node (lf 73735) (lf 3326221) (lf 73735) (lf 73735)) (node (lf 10773132750418740527108) (lf 810731502253277208) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5033730115) (lf 9150639008433912496192) (lf 5033730115) (lf 5033730115)) (node (lf 995415378645057692) (lf 7453232280287582666764) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 1140957193) (lf 3408183) (lf 1140957193) (lf 1140957193)) (node (lf 1053944579064422562) (lf 810733702350274588) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 114912455614601) (lf 9150621005030519259220) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407277777063) (lf 6494019608349008805910) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 47832447000599) (lf 3244383) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466419) (lf 7822239241346715402292) (lf 1466419) (lf 1466419)) (node (lf 7449862223) (lf 1103512760522489876) (lf 7449862223) (lf 7449862223)) (node (lf 15906726117) (lf 8781587019075087368230) (lf 15906726117) (lf 15906726117))) (node (node (lf 156132597465100) (lf 1116991672695062580) (lf 156132597465100) (lf 156132597465100)) (node (lf 11511308769138242404376) (lf 954863183003811894) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 65427317907527) (lf 666607517547266056) (lf 65427317907527) (lf 65427317907527)) (node (lf 2040055) (lf 1044946171204403274) (lf 2040055) (lf 2040055)))) (node (node (node (lf 13490069641) (lf 3277079) (lf 13490069641) (lf 13490069641)) (node (lf 8412526040113556504708) (lf 7822284261949826400280) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 1026930672914923592) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967038159) (lf 936825693676175372) (lf 14967038159) (lf 14967038159))) (node (node (lf 1204243) (lf 3309887) (lf 1204243) (lf 1204243)) (node (lf 130303739125901) (lf 8412670146501176623132) (lf 130303739125901) (lf 130303739125901)) (node (lf 99740291233317385855918090) (lf 9150639020528540401750) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9076870067985174806694) (lf 7674737329858134196246) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7896026202252887867526) (lf 3457383) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1482805) (lf 9150449850652492824628) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 1103509463061299236) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503516619794991923246) (lf 1044928579018358826) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 4228112411) (lf 112157702848519) (lf 4228112411) (lf 4228112411)) (node (lf 846779546229620890) (lf 9150620988537844842550) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9076798001593970114710) (lf 936823494653018120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 13872496543862660726840)))) (node (node (node (node (lf 1204357) (lf 135255903944894) (lf 1204357) (lf 1204357)) (node (lf 12953297041) (lf 7516979211) (lf 12953297041) (lf 12953297041)) (node (lf 11732417495893935505438) (lf 900825486107148352) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66526426767385) (lf 7305577262904345001996) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 112711552966797) (lf 3211559) (lf 112711552966797) (lf 112711552966797)) (node (lf 15637815463) (lf 9150539907251877609496) (lf 15637815463) (lf 15637815463)) (node (lf 7896134315035445444742) (lf 9150566957436944203852) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8634112179769926238370) (lf 765693304271880212) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 83417800140907063963435012) (lf 3375437) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468967) (lf 819749696624312364) (lf 7449468967) (lf 7449468967)) (node (lf 42336231399437) (lf 1117019159479058534) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712016103) (lf 7453250307880231714852) (lf 16712016103) (lf 16712016103))) (node (node (lf 84122707067016) (lf 3473779) (lf 84122707067016) (lf 84122707067016)) (node (lf 65425170161703) (lf 9150566944242804670516) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698586323) (lf 134703730999352) (lf 14698586323) (lf 14698586323)) (node (lf 974931) (lf 5906137144) (lf 974931) (lf 974931)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 12013838499) (lf 9150287705672744402968) (lf 12013838499) (lf 12013838499)) (node (lf 12819292335) (lf 9150566950839874437184) (lf 12819292335) (lf 12819292335)) (node (lf 122610245001371) (lf 6125012663782550487052) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 647199) (lf 3211569) (lf 647199) (lf 647199)) (node (lf 90068884532267570048622602) (lf 9150611964845915668504) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933703852101) (lf 981901273442500692) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029942616163) (lf 1044916484390453268) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 99516339626117) (lf 3424599) (lf 99516339626117) (lf 99516339626117)) (node (lf 11215908654132681342992) (lf 981879284283686956) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1062970472097464460) (lf 1103472078054785036) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131407546245291) (lf 909818389160460326) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 120409073901723) (lf 1116976278524854283) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653868811560468630) (lf 7896071254737473241142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134155184283858) (lf 1103512764549021776) (lf 134155184283858) (lf 134155184283858)) (node (lf 1108019663920054450) (lf 936857579513495620) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 1122439) (lf 3260687) (lf 1122439) (lf 1122439)) (node (lf 12148056227) (lf 9150395792063801491480) (lf 12148056227) (lf 12148056227)) (node (lf 14161600707) (lf 8486421118188385828936) (lf 14161600707) (lf 14161600707)) (node (lf 52232909938767) (lf 765688908372852748) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 5435957257) (lf 3277113) (lf 5435957257) (lf 5435957257)) (node (lf 24741897609229) (lf 8043645193033766928412) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362699792520) (lf 8486484176279750525014) (lf 114362699792520) (lf 114362699792520)) (node (lf 131407143526599) (lf 909809593067438102) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 84023517546404981246148614) (lf 3375457) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959873587) (lf 8412535051706494795828) (lf 3959873587) (lf 3959873587)) (node (lf 16040730831) (lf 134700241453078) (lf 16040730831) (lf 16040730831)) (node (lf 15906676909) (lf 792726998811541546) (lf 15906676909) (lf 15906676909))) (node (node (lf 86322065875085) (lf 100063074762763) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576050203) (lf 8486466144289054965814) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976631495) (lf 747672308692598792) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023655) (lf 1071984262045827160) (lf 2023655) (lf 2023655)))) (node (node (node (lf 221195) (lf 3490073) (lf 221195) (lf 221195)) (node (lf 10847144912192639614982) (lf 9150449835259330035736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687899719) (lf 1117002666804510792) (lf 56630687899719) (lf 56630687899719)) (node (lf 6510338129) (lf 7453340366678639755276) (lf 6510338129) (lf 6510338129))) (node (node (lf 82814444134824463330082835) (lf 3195205) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 130303739076749) (lf 963856088607408156) (lf 130303739076749) (lf 130303739076749)) (node (lf 129206509478091) (lf 9150612001129799385178) (lf 129206509478091) (lf 129206509478091)) (node (lf 57731273498697) (lf 8560226081394077073430) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13745439023113) (lf 3342697) (lf 13745439023113) (lf 13745439023113)) (node (lf 1387139475112869908) (lf 900818887963639860) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 101553901350691461298454544) (lf 134701315194918) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040943823) (lf 1044931877552980016) (lf 16040943823) (lf 16040943823))) (node (node (lf 6375858207) (lf 116554675683335) (lf 6375858207) (lf 6375858207)) (node (lf 12685107373) (lf 9150449853951027707962) (lf 12685107373) (lf 12685107373)) (node (lf 48934106603545) (lf 891787498916200456) (lf 48934106603545) (lf 48934106603545)) (lf 16712106216))))) (node (node (node (node (node (lf 155653) (lf 1941693) (lf 155653) (lf 155653)) (node (lf 10671579287) (lf 1117010364392734806) (lf 10671579287) (lf 10671579287)) (node (lf 12685058221) (lf 963872581281824826) (lf 12685058221) (lf 12685058221)) (node (lf 48934106505241) (lf 1044909887320686600) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 80999653353768227677749252) (lf 3293467) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503515811) (lf 900803495874592792) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 1035937872975020104) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181492323) (lf 8191264172823892541452) (lf 7181492323) (lf 7181492323))) (node (node (lf 10403111059) (lf 3211591) (lf 10403111059) (lf 10403111059)) (node (lf 8707709974640019669132) (lf 85769423945756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 129206509461699) (lf 1117018059967332448) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129454227529) (lf 747682204297248794) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 48932092846103) (lf 3506539) (lf 48932092846103) (lf 48932092846103)) (node (lf 1098981675319574676) (lf 954862083492184116) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 941365585509941392) (lf 1103512761998884906) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7584211049) (lf 1071953475720118320) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 1597575) (lf 925761) (lf 1597575) (lf 1597575)) (node (lf 105563720745104) (lf 1117018059967332363) (lf 105563720745104) (lf 105563720745104)) (node (lf 106115691405471) (lf 8043735284817523802176) (lf 106115691405471) (lf 106115691405471)) (node (lf 1794139) (lf 8559955859918876213260) (lf 1794139) (lf 1794139))) (node (node (lf 918828892453707908) (lf 3162411) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15637815433) (lf 8634040080386325397528) (lf 15637815433) (lf 15637815433)) (node (lf 1646665) (lf 9150611993433217990732) (lf 1646665) (lf 1646665)) (node (lf 1603338648727339044) (lf 936830091722686484) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 99516071190675) (lf 3244369) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040468655) (lf 9150422824656682041388) (lf 16040468655) (lf 16040468655)) (node (lf 121510062301387) (lf 1103473177297993736) (lf 121510062301387) (lf 121510062301387)) (node (lf 16712016073) (lf 8560081973902582349860) (lf 16712016073) (lf 16712016073))) (node (node (lf 50031738740763) (lf 3408249) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642841239) (lf 1026919678603984948) (lf 105015642841239) (lf 105015642841239)) (node (lf 14430134419) (lf 134706147213368) (lf 14430134419) (lf 14430134419)) (node (lf 1666396739890462770) (lf 936859778536783928) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 9463472261) (lf 3293449) (lf 9463472261) (lf 9463472261)) (node (lf 12013887651) (lf 774702706307989528) (lf 12013887651) (lf 12013887651)) (node (lf 4362543153) (lf 1116998268757999680) (lf 4362543153) (lf 4362543153)) (node (lf 999919527894007962) (lf 738667308461096972) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1695889) (lf 3375413) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 6641602571436743295004) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729259970569) (lf 1053958868151566420) (lf 57729259970569) (lf 57729259970569)) (node (lf 61029808136231) (lf 738672806019235862) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7822122132367603810436) (lf 3342681) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783085) (lf 1116987273641721900) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376005711) (lf 1103478675661520916) (lf 6376005711) (lf 6376005711)) (node (lf 131407411765419) (lf 1071947978161717286) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 981886983818403986) (lf 94564442800139) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 66524816023607) (lf 9150449851752004452406) (lf 66524816023607) (lf 66524816023607)) (node (lf 1761367) (lf 5460866824533992112136) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 127550328864836) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9739988966106397196292) (lf 3195157) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11611185285) (lf 8412535036313332006936) (lf 11611185285) (lf 11611185285)) (node (lf 55531042021443) (lf 8634031099575349706824) (lf 55531042021443) (lf 55531042021443)) (node (lf 12913153249393488019486) (lf 7674638245168773726220) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 14026940557) (lf 3473723) (lf 14026940557) (lf 14026940557)) (node (lf 1351106279510409228) (lf 7822320292945868685340) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1663051) (lf 117655261151318) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 1071939182068695062) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 100615985504407) (lf 3424613) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148170899) (lf 9150422829054728552500) (lf 12148170899) (lf 12148170899)) (node (lf 16040714439) (lf 1103478676735262756) (lf 16040714439) (lf 16040714439)) (node (lf 62129856929871) (lf 1044928579018096682) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12684861581) (lf 1116998268757737483) (lf 12684861581) (lf 12684861581)) (node (lf 105015911276715) (lf 1035927976699232310) (lf 105015911276715) (lf 105015911276715)) (node (lf 135804653068439) (lf 936823494652919816) (lf 135804653068439) (lf 135804653068439)) (lf 16577650871)))) (node (node (node (node (lf 286731) (lf 16577847487) (lf 286731) (lf 286731)) (node (lf 14966579351) (lf 119854284357643) (lf 14966579351) (lf 14966579351)) (node (lf 1564735) (lf 102262098362426) (lf 1564735) (lf 1564735)) (node (lf 53332287332377) (lf 6051198665889813790732) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 95117487743109) (lf 3473693) (lf 95117487743109) (lf 95117487743109)) (node (lf 127005875298467) (lf 918817894384107544) (lf 127005875298467) (lf 127005875298467)) (node (lf 118211393167559) (lf 1117002666804641864) (lf 118211393167559) (lf 118211393167559)) (node (lf 15369789635) (lf 675621313871790100) (lf 15369789635) (lf 15369789635))) (node (node (lf 14161240211) (lf 3342663) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 9150611967044938924060) (lf 3288719399) (lf 3288719399)) (node (lf 1053955576194228418) (lf 1117021358502264928) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 13282196222757368004680) (lf 936833390257569818) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 48932092846089) (lf 3285391) (lf 48932092846089) (lf 48932092846089)) (node (lf 1499191) (lf 9150539922645040398388) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 1103496269726875696) (lf 1728595) (lf 1728595)) (node (lf 7584210993) (lf 104459510726712) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 873787397950718084) (lf 3195139) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2617548835) (lf 1117021358502264843) (lf 2617548835) (lf 2617548835)) (node (lf 12953575607) (lf 9150539929242110165056) (lf 12953575607) (lf 12953575607)) (node (lf 1558297154224275482) (lf 6272568601973985820684) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 385041) (lf 3309867) (lf 385041) (lf 385041)) (node (lf 127554490237064) (lf 1026904284635856920) (lf 127554490237064) (lf 127554490237064)) (node (lf 40136939708425) (lf 1117004865827897420) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307766132901) (lf 909808493555908628) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 117110136283283) (lf 3391829) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226791) (lf 9150485875051465343020) (lf 12819226791) (lf 12819226791)) (node (lf 130305886871693) (lf 134699301765128) (lf 130305886871693) (lf 130305886871693)) (node (lf 58830516477995) (lf 1071946878650089508) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 85232590957989897410068490) (lf 3187075) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802505322647) (lf 1053941276368257076) (lf 135802505322647) (lf 135802505322647)) (node (lf 1744981) (lf 134705744511044) (lf 1744981) (lf 1744981)) (node (lf 2007219) (lf 122052099637304) (lf 2007219) (lf 2007219)))) (node (node (node (lf 11074117765) (lf 3244301) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275619) (lf 7084360455804573614104) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115624304816) (lf 1035933474928508992) (lf 106115624304816) (lf 106115624304816)) (node (lf 14832804045) (lf 8560027917512914272268) (lf 14832804045) (lf 14832804045))) (node (node (lf 1695919) (lf 3506485) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 6715425576528734748700) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 57730333745161) (lf 1026937270790029396) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108608643271) (lf 747680007421476886) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7822230220957885309060) (lf 3490139) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751766673) (lf 9150638997438796218412) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449731147) (lf 1103496267847827476) (lf 7449731147) (lf 7449731147)) (node (lf 1071986469458493610) (lf 7674737338654227218470) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 156132597514260) (lf 963869285364187188) (lf 156132597514260) (lf 156132597514260)) (node (lf 66524279119897) (lf 9150485880549023481910) (lf 66524279119897) (lf 66524279119897)) (node (lf 65426915254343) (lf 5534689829625983565832) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986798679) (lf 999907975236354118) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 9740205143287027277830) (lf 3162391) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15369281669) (lf 7896044216647034552344) (lf 15369281669) (lf 15369281669)) (node (lf 55531042086981) (lf 8634040106774604464200) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610245099679) (lf 76970377805836) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1450129) (lf 3211583) (lf 1450129) (lf 1450129)) (node (lf 130304007577771) (lf 9150503880653881835548) (lf 130304007577771) (lf 130304007577771)) (node (lf 58829979639883) (lf 9150611998930776129622) (lf 58829979639883) (lf 58829979639883)) (node (lf 8781695141208057757862) (lf 8560145016600784257046) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 118209782210711) (lf 3359079) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550824099) (lf 864790090944610356) (lf 12550824099) (lf 12550824099)) (node (lf 53331750395977) (lf 1103496268921569316) (lf 53331750395977) (lf 53331750395977)) (node (lf 110620845065368920025317422) (lf 8560199070791429079082) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 8117414155484147122316) (lf 109958679560203) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 855787295844221098) (lf 1026920778115612726) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1108007568553951382) (lf 855758701897170952) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8121032761)))) (node (node (node (node (lf 548899) (lf 16510730430) (lf 548899) (lf 548899)) (node (lf 12953313433) (lf 126450683084811) (lf 12953313433) (lf 12953313433)) (node (lf 34638576148511) (lf 7822320312737077985344) (lf 34638576148511) (lf 34638576148511)) (node (lf 66526963769417) (lf 666609714423037964) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 112711552868493) (lf 3227941) (lf 112711552868493) (lf 112711552868493)) (node (lf 11208532105) (lf 8412670144302153367576) (lf 11208532105) (lf 11208532105)) (node (lf 127007486173379) (lf 9150539935839179931724) (lf 127007486173379) (lf 127007486173379)) (node (lf 15504007331) (lf 747678905762365460) (lf 15504007331) (lf 15504007331))) (node (node (lf 46731190542357) (lf 3195211) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243499) (lf 8412526040109193527340) (lf 4228243499) (lf 4228243499)) (node (lf 1679437) (lf 1053967664647323748) (lf 1679437) (lf 1679437)) (node (lf 128108608659657) (lf 1044919782925336602) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 84122774184073) (lf 3359091) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772698647) (lf 963869283820683316) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107586627) (lf 134702925594680) (lf 6107586627) (lf 6107586627)) (node (lf 62129454063665) (lf 108856349327416) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 3422904355) (lf 8412417942723020161048) (lf 3422904355) (lf 3422904355)) (node (lf 12819325111) (lf 981890278326222912) (lf 12819325111) (lf 12819325111)) (node (lf 121510733373595) (lf 7453160222693544607756) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 647179) (lf 3506477) (lf 647179) (lf 647179)) (node (lf 58827831877675) (lf 1116976278525444120) (lf 58827831877675) (lf 58827831877675)) (node (lf 57730333745223) (lf 8634040113371674230868) (lf 57730333745223) (lf 57730333745223)) (node (lf 1099008066820260004) (lf 936830092259754004) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 99516071190661) (lf 3539285) (lf 99516071190661) (lf 99516071190661)) (node (lf 1450033) (lf 9150539918246993887276) (lf 1450033) (lf 1450033)) (node (lf 990906280989769868) (lf 1103509461182251016) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1630361895557480490) (lf 855775192826708006) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 120407060603027) (lf 819738704125280280) (lf 120407060603027) (lf 120407060603027)) (node (lf 1107989974220161174) (lf 837769593765707830) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1531272257522515988) (lf 1103512763877933126) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1859795) (lf 1071984262045827128) (lf 1859795) (lf 1859795)))) (node (node (node (lf 188423) (lf 3162383) (lf 188423) (lf 188423)) (node (lf 10773348923200854310916) (lf 8412526029114077249560) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033746499) (lf 1116998268758130752) (lf 5033746499) (lf 5033746499)) (node (lf 1826911) (lf 765688906225369100) (lf 1826911) (lf 1826911))) (node (node (lf 3288473613) (lf 3424567) (lf 3288473613) (lf 3288473613)) (node (lf 1417261) (lf 9150395794262824747036) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 9150639019429028773972) (lf 128106595147913) (lf 128106595147913)) (node (lf 135805324288199) (lf 765694403783507990) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 47832446984211) (lf 3277151) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691421747) (lf 7896026217641687826484) (lf 3691421747) (lf 3691421747)) (node (lf 14027448523) (lf 1103472078725873686) (lf 14027448523) (lf 14027448523)) (node (lf 15906726093) (lf 1044926379995103270) (lf 15906726093) (lf 15906726093))) (node (node (lf 10537361557) (lf 1116991671687872523) (lf 10537361557) (lf 10537361557)) (node (lf 11511308769138242387992) (lf 954863184077553718) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 52232641372183) (lf 675614714654539784) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 1044949469739286608) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 13490135177) (lf 3293463) (lf 13490135177) (lf 13490135177)) (node (lf 1368103) (lf 7896071238244798824472) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 1035937872303882312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967038111) (lf 76971719983116) (lf 14967038111) (lf 14967038111))) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 97318390243469) (lf 8486457122796149047324) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291233317385788735498) (lf 1117010363386036310) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1908841) (lf 891795195497594902) (lf 1908841) (lf 1908841))) (node (node (lf 7896026205551489900678) (lf 3178857) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339638579237) (lf 7527172400960118521908) (lf 31339638579237) (lf 31339638579237)) (node (lf 101553310987325458780586000) (lf 1103512761596231716) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040943847) (lf 891809487940681776) (lf 16040943847) (lf 16040943847))) (node (node (lf 6375596059) (lf 112157702848523) (lf 6375596059) (lf 6375596059)) (node (lf 855786745484361882) (lf 9150639002936354357302) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332287348821) (lf 74772696825864) (lf 53332287348821) (lf 53332287348821)) (lf 136905708437736)))) (node (node (node (node (lf 1335429) (lf 991345) (lf 1335429) (lf 1335429)) (node (lf 12953264273) (lf 136347495694343) (lf 12953264273) (lf 12953264273)) (node (lf 11732417495893667069982) (lf 9150485886046581620800) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 103971162662587912732344344) (lf 7453151215494289850380) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 774704907479523460) (lf 3227943) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15637733513) (lf 8043744270026546003992) (lf 15637733513) (lf 15637733513)) (node (lf 8486430125394151096454) (lf 112157703012428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 765693306419363860) (lf 1876069) (lf 1876069))) (node (node (lf 83418980732527781374738436) (lf 3457357) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449600047) (lf 8412535047308448284716) (lf 7449600047) (lf 7449600047)) (node (lf 44535388872717) (lf 1117021358502314090) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257865) (lf 765702102512386084) (lf 15638257865) (lf 15638257865))) (node (node (lf 1269787) (lf 3506547) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855654) (lf 1035926877187604532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295916739) (lf 134704133701688) (lf 14295916739) (lf 14295916739)) (node (lf 974899) (lf 936857579513495608) (lf 974899) (lf 974899)))) (node (node (node (lf 4630618117) (lf 3178761) (lf 4630618117) (lf 4630618117)) (node (lf 15235063971) (lf 7822194189957278826520) (lf 15235063971) (lf 15235063971)) (node (lf 12819292319) (lf 1026926274868412480) (lf 12819292319) (lf 12819292319)) (node (lf 999920078253867210) (lf 6272586616372495335436) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 647215) (lf 3244337) (lf 647215) (lf 647215)) (node (lf 90068884532267569981440010) (lf 1035911484695953432) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874309) (lf 8412697198885266473044) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616135) (lf 693636809745448982) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 117108525670533) (lf 3490135) (lf 117108525670533) (lf 117108525670533)) (node (lf 11216124835161333678124) (lf 9150566939844758159404) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1062970472298815628) (lf 1103475376589717516) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 130307900334283) (lf 936839987327336486) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 120409073868947) (lf 963856091224653852) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953558581) (lf 8043645207327418089526) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653364884) (lf 134705073340504) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2040053) (lf 108857557303364) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1237127) (lf 3293455) (lf 1237127) (lf 1237127)) (node (lf 15369281699) (lf 7084369463003828371480) (lf 15369281699) (lf 15369281699)) (node (lf 15235342531) (lf 918844282663174216) (lf 15235342531) (lf 15235342531)) (node (lf 52232909938719) (lf 8191120057635816423436) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 5436219409) (lf 3309881) (lf 5436219409) (lf 5436219409)) (node (lf 26941055082509) (lf 864776896805077020) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044949476249747592) (lf 9150566962934502342742) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407143526567) (lf 936831191234314262) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 84023517546408279848181766) (lf 3440993) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691405347) (lf 8486322028001467220020) (lf 3691405347) (lf 3691405347)) (node (lf 13893198023) (lf 1103478676064174106) (lf 13893198023) (lf 13893198023)) (node (lf 15906480301) (lf 8560081977201117233194) (lf 15906480301) (lf 15906480301))) (node (node (lf 103914386186389) (lf 1116992771199516683) (lf 103914386186389) (lf 103914386186389)) (node (lf 1414164371814629418) (lf 963870383332311094) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122609976631447) (lf 792708307113869320) (lf 122609976631447) (lf 122609976631447)) (lf 2023639))) (node (node (node (lf 352267) (lf 3162395) (lf 352267) (lf 352267)) (node (lf 10847144912193109417990) (lf 7822320290746845429784) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98530627489893313900199942) (lf 8486529204579442917448) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585320401457315920) (lf 76971720081420) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10134659219) (lf 3227973) (lf 10134659219) (lf 10134659219)) (node (lf 6936768500368374268044) (lf 8412679153700431380508) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120410282221763) (lf 9150621008329054142554) (lf 120410282221763) (lf 120410282221763)) (node (lf 66528037642343) (lf 1044917583902081046) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 31337759301653) (lf 3359083) (lf 31337759301653) (lf 31337759301653)) (node (lf 1387137825643986964) (lf 900818889037381684) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 114912858317001) (lf 1103478677137915946) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040943791) (lf 1071953475719856176) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302683) (lf 116554675683339) (lf 1302683) (lf 1302683)) (node (lf 12685107357) (lf 9150485882748046737466) (lf 12685107357) (lf 12685107357)) (node (lf 53332287348809) (lf 8560181037701221892104) (lf 53332287348809) (lf 53332287348809)) (lf 2007277))))) (node (node (node (node (node (lf 286725) (lf 1810621) (lf 286725) (lf 286725)) (node (lf 12819095707) (lf 1117010363385823243) (lf 12819095707) (lf 12819095707)) (node (lf 12685058205) (lf 9150548933142830039098) (lf 12685058205) (lf 12685058205)) (node (lf 66526426882073) (lf 1071931485487562760) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 81000833945388945089052676) (lf 3375389) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282355879) (lf 9150485864056349065240) (lf 12282355879) (lf 12282355879)) (node (lf 113812943986883) (lf 9150620998433449492552) (lf 113812943986883) (lf 113812943986883)) (node (lf 6913024035) (lf 1044912086343942156) (lf 6913024035) (lf 6913024035))) (node (node (lf 12013723795) (lf 3227975) (lf 12013723795) (lf 12013723795)) (node (lf 8707709976289488437388) (lf 1116978477548699676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129207314800843) (lf 126451354222688) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500738633) (lf 765696602806763546) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 31337759285257) (lf 3539307) (lf 31337759285257) (lf 31337759285257)) (node (lf 1098977826827436180) (lf 8412670159695316156468) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912791199888) (lf 134701986021424) (lf 114912791199888) (lf 114912791199888)) (node (lf 62129856913489) (lf 891817184522125368) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1335443) (lf 794689) (lf 1335443) (lf 1335443)) (node (lf 105563720712336) (lf 126451354222603) (lf 105563720712336) (lf 105563720712336)) (node (lf 12953575611) (lf 954868680561950784) (lf 12953575611) (lf 12953575611)) (node (lf 52232909840411) (lf 8781316788803793485836) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 139275) (lf 3195179) (lf 139275) (lf 139275)) (node (lf 96768164659336) (lf 963853890657894424) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535120453701) (lf 1035940071998275660) (lf 44535120453701) (lf 44535120453701)) (node (lf 1603336999258325028) (lf 81369766494228) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 117108257235091) (lf 3293521) (lf 117108257235091) (lf 117108257235091)) (node (lf 11745452199) (lf 9150449846254446313516) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323595) (lf 1103475376321282056) (lf 130306155323595) (lf 130306155323595)) (node (lf 1117020816129425608) (lf 891802890870915108) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 85231410240267290920763402) (lf 3449251) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 100617327796375) (lf 9150611980239078457396) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569923) (lf 134702925807678) (lf 14698569923) (lf 14698569923)) (node (lf 2023669) (lf 111056580591672) (lf 2023669) (lf 2023669)))) (node (node (node (lf 10000343173) (lf 3326217) (lf 10000343173) (lf 10000343173)) (node (lf 15235113123) (lf 9150359763266782461976) (lf 15235113123) (lf 15235113123)) (node (lf 12953575613) (lf 8486529200181396406336) (lf 12953575613) (lf 12953575613)) (node (lf 14832853205) (lf 738667309266403340) (lf 14832853205) (lf 14832853205))) (node (node (lf 1695879) (lf 3391797) (lf 1695879) (lf 1695879)) (node (lf 129205167055019) (lf 774704904257503260) (lf 129205167055019) (lf 129205167055019)) (node (lf 57730333810761) (lf 116555749523540) (lf 57730333810761) (lf 57730333810761)) (node (lf 65427854647335) (lf 7305649325995941199894) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 7822230220957885309074) (lf 3359067) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953460911) (lf 1026915280557473836) (lf 12953460911) (lf 12953460911)) (node (lf 7449747535) (lf 134700106973204) (lf 7449747535) (lf 7449747535)) (node (lf 129207851638955) (lf 7453340380972290916390) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 981886983952621714) (lf 94565516541963) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 66524279136281) (lf 7822320307239519846454) (lf 66524279136281) (lf 66524279136281)) (node (lf 48934106587207) (lf 630578719186059272) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147495) (lf 936857580050448454) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 79791760533807327459983364) (lf 3227925) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15369347237) (lf 8486322012608304431128) (lf 15369347237) (lf 15369347237)) (node (lf 46734412161093) (lf 954873079682203720) (lf 46734412161093) (lf 46734412161093)) (node (lf 12913148743045081579550) (lf 792710506137124876) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1187977) (lf 3506491) (lf 1187977) (lf 1187977)) (node (lf 97318390292645) (lf 900805693824106524) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829174317131) (lf 1117010363385905238) (lf 58829174317131) (lf 58829174317131)) (node (lf 135805189808295) (lf 7453340372176197894166) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 118208171548823) (lf 3457381) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550856883) (lf 7822284277342989189172) (lf 12550856883) (lf 12550856883)) (node (lf 16040845519) (lf 134701180715044) (lf 16040845519) (lf 16040845519)) (node (lf 61030076833839) (lf 1071950177184972842) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14832345229) (lf 918844280247222283) (lf 14832345229) (lf 14832345229)) (node (lf 105015911276699) (lf 100063075106870) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804116066455) (lf 74772696727560) (lf 135804116066455) (lf 135804116066455)) (lf 2039929)))) (node (node (node (node (lf 548875) (lf 16577716415) (lf 548875) (lf 548875)) (node (lf 14966841503) (lf 1117012563415990362) (lf 14966841503) (lf 14966841503)) (node (lf 35738356244535) (lf 1116994970223116346) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526426865737) (lf 6124985642184786214924) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 112709673787525) (lf 3490077) (lf 112709673787525) (lf 112709673787525)) (node (lf 127005875364007) (lf 9150503878454858579992) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007486189767) (lf 7896161338824648720460) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369789603) (lf 6272631656766815633428) (lf 15369789603) (lf 15369789603))) (node (node (lf 7748434236364146507923) (lf 3408201) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 1035913683719208988) (lf 4228259887) (lf 4228259887)) (node (lf 1053962173398221003) (lf 136347495825504) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 13282196226605860044872) (lf 84668301377562) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10330573028832560988180) (lf 3309935) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339772796967) (lf 963869282746941492) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167571) (lf 134701986283568) (lf 5839167571) (lf 5839167571)) (node (lf 62129856716849) (lf 999903577189630008) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1089541) (lf 3227907) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 136348502524016) (lf 2885984291) (lf 2885984291)) (node (lf 12953575599) (lf 963875879816708160) (lf 12953575599) (lf 12953575599)) (node (lf 1558297154224209946) (lf 6493929530858903093260) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 647185) (lf 3375405) (lf 647185) (lf 647185)) (node (lf 127555161342088) (lf 1035911484024815640) (lf 127555161342088) (lf 127555161342088)) (node (lf 48933703852103) (lf 963886874932985940) (lf 48933703852103) (lf 48933703852103)) (node (lf 1099008067021611234) (lf 936830091722784788) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 86321931657349) (lf 3424597) (lf 86321931657349) (lf 86321931657349)) (node (lf 16040452263) (lf 954857685445673004) (lf 16040452263) (lf 16040452263)) (node (lf 121510062301325) (lf 1103490769484300296) (lf 121510062301325) (lf 121510062301325)) (node (lf 1630363545429098570) (lf 8560226089090658467876) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 102815008792731) (lf 3219847) (lf 102815008792731) (lf 102815008792731)) (node (lf 135801968320663) (lf 9150639001836842729524) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972369477) (lf 1103496271203270726) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023651) (lf 127550328864824) (lf 2023651) (lf 2023651)))) (node (node (node (lf 11074183301) (lf 3260685) (lf 11074183301) (lf 11074183301)) (node (lf 29140078338053) (lf 7379508360984463310872) (lf 29140078338053) (lf 29140078338053)) (node (lf 1597507) (lf 9150620994035402981440) (lf 1597507) (lf 1597507)) (node (lf 14832803997) (lf 6272640659568023879692) (lf 14832803997) (lf 14832803997))) (node (node (lf 927837191354318982) (lf 3522869) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064430763) (lf 8412526031313100505116) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 99135754527527676485877828) (lf 9150611997831264501844) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108608643239) (lf 8191102048734865047574) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1237015) (lf 3539291) (lf 1237015) (lf 1237015)) (node (lf 12953460881) (lf 1116987273641852972) (lf 12953460881) (lf 12953460881)) (node (lf 6375989319) (lf 134700107235348) (lf 6375989319) (lf 6375989319)) (node (lf 1062978719843958954) (lf 936839987864404006) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 156132597514252) (lf 98963563118603) (lf 156132597514252) (lf 156132597514252)) (node (lf 66524816023577) (lf 9150503894947532996662) (lf 66524816023577) (lf 66524816023577)) (node (lf 48934106488855) (lf 666607515399782408) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 1044943972181147718) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 13490004101) (lf 3211543) (lf 13490004101) (lf 13490004101)) (node (lf 125906229502117) (lf 837753100017549336) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042021381) (lf 9150548940839411433544) (lf 55531042021381) (lf 55531042021381)) (node (lf 14967070927) (lf 891789696731381772) (lf 14967070927) (lf 14967070927))) (node (node (lf 1712273) (lf 3244351) (lf 1712273) (lf 1712273)) (node (lf 103915460059301) (lf 7896161312436369653788) (lf 103915460059301) (lf 103915460059301)) (node (lf 99739700883462732043010058) (lf 1035945569556414550) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076843046387410583718) (lf 909809593067536406) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 6715326495144419672198) (lf 3408231) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550824083) (lf 8486367063997741006900) (lf 12550824083) (lf 12550824083)) (node (lf 62127843418185) (lf 134701180977188) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503521126143666798638) (lf 936842186887659562) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1302559) (lf 954875276826345483) (lf 1302559) (lf 1302559)) (node (lf 855787295844221082) (lf 9150611981338590085174) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1108003719927611542) (lf 891787497708224520) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8120901689)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16510599358) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10537345169) (lf 128649974775819) (lf 10537345169) (lf 10537345169)) (node (lf 96111964126363120197550110) (lf 8043681241621995257920) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332287234073) (lf 7010429357724455305228) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 112710479093893) (lf 3309861) (lf 112710479093893) (lf 112710479093893)) (node (lf 15637733541) (lf 8486457120597125791768) (lf 15637733541) (lf 15637733541)) (node (lf 127008023044291) (lf 963882476886474828) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772442819) (lf 8781397857995132813332) (lf 15772442819) (lf 15772442819))) (node (node (lf 46732801155093) (lf 3244363) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468971) (lf 810742498443296812) (lf 7449468971) (lf 7449468971)) (node (lf 44535388921925) (lf 9150639028225121796196) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257893) (lf 747687701855387684) (lf 15638257893) (lf 15638257893))) (node (node (lf 10268893321) (lf 3391859) (lf 10268893321) (lf 10268893321)) (node (lf 34638307680295) (lf 9150548929844295155764) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107586579) (lf 16442228792) (lf 6107586579) (lf 6107586579)) (node (lf 7583965233) (lf 111055641018424) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 4630585349) (lf 3326211) (lf 4630585349) (lf 4630585349)) (node (lf 11208532131) (lf 8486204919017992585240) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 8412697187890150195264) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066955) (lf 7674521151578461880332) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 385031) (lf 3522861) (lf 385031) (lf 385031)) (node (lf 90067113590792198824411146) (lf 8486529178191163850776) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933166964745) (lf 963886876006727764) (lf 48933166964745) (lf 48933166964745)) (node (lf 1099008067021611172) (lf 8560226080294565445652) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 117108257235077) (lf 3359063) (lf 117108257235077) (lf 117108257235077)) (node (lf 62126769446957) (lf 963864884700430380) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062963875027697804) (lf 1103512759717183496) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 131407546245347) (lf 91264028966950) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 120409073885339) (lf 900803497418096664) (lf 120409073885339) (lf 120409073885339)) (node (lf 1107986125593821334) (lf 9150422830154240180278) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1531270608053633044) (lf 134704133767248) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859763) (lf 8560226103384309628990) (lf 1859763) (lf 1859763)))) (node (node (node (lf 319495) (lf 3211535) (lf 319495) (lf 319495)) (node (lf 10773348927598900822020) (lf 8486313005409049673752) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5570617411) (lf 7822338331533634011208) (lf 5570617411) (lf 5570617411)) (node (lf 53332690034775) (lf 7010528436916257636364) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 5435957261) (lf 3178809) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131685) (lf 7896026204447548293148) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035209) (lf 1117009263874408532) (lf 128107132035209) (lf 128107132035209)) (node (lf 135805324288167) (lf 792716001547780118) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 84022336846697872777953286) (lf 3318163) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959857203) (lf 8043600170231632674868) (lf 3959857203) (lf 3959857203)) (node (lf 14027448519) (lf 1103478675795738646) (lf 14027448519) (lf 14027448519)) (node (lf 15906726061) (lf 792726996664057898) (lf 15906726061) (lf 15906726061))) (node (node (lf 10537361549) (lf 954863185621057590) (lf 10537361549) (lf 10537361549)) (node (lf 1531963) (lf 9150539923744552026166) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151174) (lf 7010438362724686807048) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130775) (lf 1071971067906162768) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 7379382255801213173892) (lf 3326231) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10846928735012479320070) (lf 864774697781821464) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681115943860034904068) (lf 1053952271081799752) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1004422578034032798) (lf 1044912086343680012) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1812111379) (lf 3547567) (lf 1812111379) (lf 1812111379)) (node (lf 130304007577741) (lf 954848890426392604) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813212455107) (lf 119854284406874) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129454243941) (lf 7674755344256643710998) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7896026205551422750854) (lf 3228009) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339638464533) (lf 7822320306140008218676) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553901283135817486237712) (lf 1103478676869480486) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 131407411994831) (lf 936845484885475376) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 4228112407) (lf 1117004865827602443) (lf 4228112407) (lf 4228112407)) (node (lf 12953559227) (lf 1116992771199991862) (lf 12953559227) (lf 12953559227)) (node (lf 48934106603593) (lf 1044909887320522760) (lf 48934106603593) (lf 48934106603593)) (lf 16712122612)))) (node (node (node (node (lf 1597573) (lf 991329) (lf 1597573) (lf 1597573)) (node (lf 864778000343957648) (lf 136348502524000) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 11732412989545260630046) (lf 918839884616663104) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 103972048106303450790821912) (lf 7674512144379207122956) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 918820095555379332) (lf 3260711) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879620745) (lf 963853889584152600) (lf 11879620745) (lf 11879620745)) (node (lf 8486466154191170060422) (lf 1117004865827766348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731139264581) (lf 792714902036152340) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 83418980840614172431630340) (lf 3490125) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11879702699) (lf 9150404810258172526636) (lf 11879702699) (lf 11879702699)) (node (lf 1495239061920104460) (lf 1103463281693196296) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136904835899593) (lf 8560054952304818077732) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 32437673631771) (lf 3539315) (lf 32437673631771) (lf 32437673631771)) (node (lf 93696104730989123407855638) (lf 98963563479092) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916691) (lf 16442392632) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 108857557303352) (lf 811091) (lf 811091)))) (node (node (node (lf 2483200005) (lf 3211529) (lf 2483200005) (lf 2483200005)) (node (lf 11476983971) (lf 7895981166252251250712) (lf 11476983971) (lf 11476983971)) (node (lf 7084410014100092207262) (lf 1035933474257371200) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 999920078253867162) (lf 7305604284502109274124) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 81605370723245044590002182) (lf 3260721) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102816082665643) (lf 9150620972045170425880) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120437257) (lf 9150566961834990714964) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029942616103) (lf 6125057705276382412822) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 117110136348821) (lf 3178841) (lf 117110136348821) (lf 117110136348821)) (node (lf 11216124826914795126800) (lf 1035922479141093420) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1695823) (lf 1103478675124649996) (lf 1695823) (lf 1695823)) (node (lf 130307900137643) (lf 91265371144230) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 837756402579759250) (lf 85769423388683) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339772813337) (lf 864791190456238134) (lf 31339772813337) (lf 31339772813337)) (node (lf 134154714497172) (lf 134705744511064) (lf 134154714497172) (lf 134154714497172)) (node (lf 2007269) (lf 1044943972181000260) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1368199) (lf 3326223) (lf 1368199) (lf 1368199)) (node (lf 125905692565667) (lf 7822239225953552613400) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161633475) (lf 9150503904843137646664) (lf 14161633475) (lf 14161633475)) (node (lf 12913153249393756520526) (lf 8560054939110678544396) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 9731940489) (lf 3359035) (lf 9731940489) (lf 9731940489)) (node (lf 1351106279510458404) (lf 864776897878818844) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 127556839325832) (lf 1026938369496318038) (lf 127556839325832) (lf 127556839325832)) (node (lf 127008828350631) (lf 82469278122006) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 84023517546408279781031942) (lf 3514795) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282405043) (lf 819754095744565300) (lf 12282405043) (lf 12282405043)) (node (lf 14966972619) (lf 134700509626394) (lf 14966972619) (lf 14966972619)) (node (lf 1067481769849749676) (lf 8781442906086034505770) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 121506572230797) (lf 102262098051083) (lf 121506572230797) (lf 121506572230797)) (node (lf 1414164371814629402) (lf 9150548930943806783542) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 118211661586583) (lf 855758700152291336) (lf 118211661586583) (lf 118211661586583)) (lf 2023607))) (node (node (node (lf 614411) (lf 3195163) (lf 614411) (lf 614411)) (node (lf 88859811120685952352403462) (lf 7896107267041817853976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 8634103157169387765832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859683) (lf 1044912086343778316) (lf 1859683) (lf 1859683))) (node (node (lf 10403094675) (lf 3260741) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 8486466129995403804700) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129206375243971) (lf 9150639022727563657306) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129454243913) (lf 1071939182068957206) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 48929945346069) (lf 3391851) (lf 48929945346069) (lf 48929945346069)) (node (lf 1387139475112755220) (lf 9150485879449511854132) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 114912724066449) (lf 134701583368234) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040911055) (lf 936845485422542896) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302679) (lf 1053958868151468043) (lf 1302679) (lf 1302679)) (node (lf 12953559221) (lf 9150503897146556252218) (lf 12953559221) (lf 12953559221)) (node (lf 66526963769431) (lf 7674755336560062316552) (lf 66526963769431) (lf 66526963769431)) (lf 2007261))))) (node (node (node (node (node (lf 548869) (lf 134156258083004) (lf 548869) (lf 548869)) (node (lf 14966579355) (lf 119853210615819) (lf 14966579355) (lf 14966579355)) (node (lf 12684992669) (lf 9150566947541339553850) (lf 12684992669) (lf 12684992669)) (node (lf 53332287332425) (lf 5534689831825006821388) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 81000834017446539126980612) (lf 3391773) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15503581351) (lf 7896125281440327368728) (lf 15503581351) (lf 15503581351)) (node (lf 118210990497987) (lf 1053952271484534856) (lf 118210990497987) (lf 118210990497987)) (node (lf 15504023779) (lf 675621311724306452) (lf 15504023779) (lf 15504023779))) (node (node (lf 14161207443) (lf 3260743) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 8486529180390187106332) (lf 1433647) (lf 1433647)) (node (lf 129207314768067) (lf 1117019159478976608) (lf 129207314768067) (lf 129207314768067)) (node (lf 66528037642313) (lf 7453250302382673575962) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 48929945329673) (lf 3162479) (lf 48929945329673) (lf 48929945329673)) (node (lf 9002857884217955877012) (lf 8486457135990288580660) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114912791167120) (lf 134701986119728) (lf 114912791167120) (lf 114912791167120)) (node (lf 62129856913457) (lf 909831583300042808) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1597587) (lf 3162371) (lf 1597587) (lf 1597587)) (node (lf 105563586494608) (lf 1117019160485757030) (lf 105563586494608) (lf 105563586494608)) (node (lf 106115691372719) (lf 8412670166292385923136) (lf 106115691372719) (lf 106115691372719)) (node (lf 50033349713947) (lf 6051207673089068548108) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 139271) (lf 3244331) (lf 139271) (lf 139271)) (node (lf 127555161342116) (lf 9150548914451132366872) (lf 127555161342116) (lf 127555161342116)) (node (lf 48933166964805) (lf 9150621000632472748108) (lf 48933166964805) (lf 48933166964805)) (node (lf 1603338648727093284) (lf 1044916484390191124) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 99516339626131) (lf 3342673) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226795) (lf 7822320301741961707564) (lf 12819226795) (lf 12819226795)) (node (lf 114912724082829) (lf 1103478674856214536) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925227) (lf 90165859516452) (lf 1925227) (lf 1925227))) (node (node (lf 85232590831888008332066826) (lf 3473785) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642742935) (lf 1035926877858742324) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569875) (lf 134704133701700) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 114355115524152) (lf 2007267) (lf 2007267)))) (node (node (node (lf 11074084997) (lf 3178765) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 6715425574329711493144) (lf 1351717) (lf 1351717)) (node (lf 12953575601) (lf 1026926275673751616) (lf 12953575601) (lf 12953575601)) (node (lf 14832853197) (lf 7453223273088327909388) (lf 14832853197) (lf 14832853197))) (node (node (lf 1433759) (lf 3424565) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 774704905331245084) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933703852041) (lf 1117009263874277460) (lf 48933703852041) (lf 48933703852041)) (node (lf 108203214782563847118798918) (lf 747680005273993238) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7822230218758660702340) (lf 3440987) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953460909) (lf 9150611975841031946284) (lf 12953460909) (lf 12953460909)) (node (lf 5302214727) (lf 134700107071508) (lf 5302214727) (lf 5302214727)) (node (lf 1071986469458690250) (lf 8191210143922015158310) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1286173) (lf 1116987273641295883) (lf 1286173) (lf 1286173)) (node (lf 35737953542169) (lf 900819987475267638) (lf 35737953542169) (lf 35737953542169)) (node (lf 52232775721031) (lf 7453115184498247565320) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 8560226107782356140102) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 9740205138888510980100) (lf 3277077) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148056197) (lf 819738702581776408) (lf 12148056197) (lf 12148056197)) (node (lf 55530505183301) (lf 9150539933640156676168) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610245099727) (lf 8560081960708442816524) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 11879456905) (lf 3522875) (lf 11879456905) (lf 11879456905)) (node (lf 103915728511147) (lf 9150485866255372320796) (lf 103915728511147) (lf 103915728511147)) (node (lf 58829040083011) (lf 8486529212276024311894) (lf 58829040083011) (lf 58829040083011)) (node (lf 9076870068535266394310) (lf 855766398478565398) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 118209782161559) (lf 3506533) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388643) (lf 7896071253637961613364) (lf 12282388643) (lf 12282388643)) (node (lf 1712209) (lf 1103490771363348516) (lf 1712209) (lf 1712209)) (node (lf 13503521126143666995278) (lf 909820589123387434) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 103914386137229) (lf 109957605818379) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911211163) (lf 1116992771199860790) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108007568553951430) (lf 1044909887320424456) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8121147497)))) (node (node (node (node (lf 286739) (lf 16040845503) (lf 286739) (lf 286739)) (node (lf 10671595673) (lf 1117012562409111563) (lf 10671595673) (lf 10671595673)) (node (lf 35738356244511) (lf 9150611983537613340730) (lf 35738356244511) (lf 35738356244511)) (node (lf 48933972287513) (lf 6272559594774731063308) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 95118293082253) (lf 3522845) (lf 95118293082253) (lf 95118293082253)) (node (lf 8486322024707295297670) (lf 7896161310237346398232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 954875277631717452) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772475619) (lf 6493992585651732906004) (lf 15772475619) (lf 15772475619))) (node (node (lf 1220629) (lf 3490121) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 9150620974244193681436) (lf 7449485359) (lf 7449485359)) (node (lf 1053962173263995074) (lf 1035953266137808996) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 13282196226605860028488) (lf 1044919782925074458) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 84628054252196339615170568) (lf 3342703) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638441930791) (lf 8412679166894570913844) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107603027) (lf 1103509463866605616) (lf 6107603027) (lf 6107603027)) (node (lf 7584161873) (lf 1044939574134423608) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 136347495825419) (lf 2886000675) (lf 2886000675)) (node (lf 12953575583) (lf 963875880890449984) (lf 12953575583) (lf 12953575583)) (node (lf 1558295504352788506) (lf 675616913677795340) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 253963) (lf 3440941) (lf 253963) (lf 253963)) (node (lf 127555161325704) (lf 1053925882802733080) (lf 127555161325704) (lf 127555161325704)) (node (lf 57729796874311) (lf 8412679184486756958292) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074085041039229092) (lf 891794095985967124) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 99516339658901) (lf 3473749) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 8412670155297269645356) (lf 16040583343) (lf 16040583343)) (node (lf 130306155323533) (lf 1103496267042521096) (lf 130306155323533) (lf 130306155323533)) (node (lf 1630363545429098538) (lf 765703199876530214) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 120407194837147) (lf 3416479) (lf 120407194837147) (lf 120407194837147)) (node (lf 855784546461073558) (lf 1116991671688364084) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 48933972254741) (lf 134703462678598) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 130849266401336) (lf 2023635) (lf 2023635)))) (node (node (node (lf 738671712145571973) (lf 3293453) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 55528894341157) (lf 7896017195049270280216) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 1053947873438023744) (lf 4765294659) (lf 4765294659)) (node (lf 14832738461) (lf 747674507715854348) (lf 14832738461) (lf 14832738461))) (node (node (lf 1187857) (lf 3359031) (lf 1187857) (lf 1187857)) (node (lf 1053944578930204834) (lf 8486313007608072929308) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128107132035271) (lf 1035944470044786772) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407277777095) (lf 8560036930209727168534) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 30238650343447) (lf 3162463) (lf 30238650343447) (lf 30238650343447)) (node (lf 864788446912544912) (lf 7084369478396991160372) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449731143) (lf 1103509461987557396) (lf 7449731143) (lf 7449731143)) (node (lf 1071985919098699946) (lf 8560226090190170095654) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1279038238836817932) (lf 1116991671687872519) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11511056563710617616408) (lf 7896161326730020814902) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 52232641470535) (lf 7010429355525432049672) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986667575) (lf 936859779073704010) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 10268844169) (lf 3227927) (lf 10268844169) (lf 10268844169)) (node (lf 125906229436549) (lf 9150422813661565763608) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926090784102505085681668) (lf 981894676372734024) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967070879) (lf 909804095509299212) (lf 14967070879) (lf 14967070879))) (node (node (lf 14027202705) (lf 3277119) (lf 14027202705) (lf 14027202705)) (node (lf 95119232770189) (lf 954848889352650780) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291179273090748661770) (lf 9150621006130030886998) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870068535266164902) (lf 936831191234412566) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7895918115861830975622) (lf 3424615) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 6863008549520194945170) (lf 864790092018352180) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62128917192781) (lf 1103503965503078436) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503521126143398363182) (lf 8560226092389193351210) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 2080595991) (lf 981896874993221643) (lf 2080595991) (lf 2080595991)) (node (lf 855787295844155546) (lf 1035927977370370102) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1108007568553853078) (lf 909801896486141960) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 66527500640313)))) (node (node (node (node (lf 1106053) (lf 15973728446) (lf 1106053) (lf 1106053)) (node (lf 12953297049) (lf 9060614240) (lf 12953297049) (lf 12953297049)) (node (lf 11732417495893935570990) (lf 900825485033406528) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 66526963769369) (lf 666609715228344332) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 112711552835717) (lf 3162407) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879637129) (lf 954846691403137048) (lf 11879637129) (lf 11879637129)) (node (lf 127008023109831) (lf 9150548943038434689100) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772442787) (lf 6494019607249497178132) (lf 15772442787) (lf 15772442787))) (node (node (lf 46732801187861) (lf 3342667) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243495) (lf 9150395803058917769260) (lf 4228243495) (lf 4228243495)) (node (lf 44535388921869) (lf 1117018059967430756) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835915977) (lf 765702100364902436) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10268876937) (lf 3424627) (lf 10268876937) (lf 10268876937)) (node (lf 34638307581975) (lf 981883682330198068) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430150867) (lf 134703462531128) (lf 14430150867) (lf 14430150867)) (node (lf 974947) (lf 114354578554936) (lf 974947) (lf 974947)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1409392645) (lf 1409392645)) (node (lf 11476967587) (lf 702645112269930520) (lf 11476967587) (lf 11476967587)) (node (lf 12819325087) (lf 8486484164185122619456) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066907) (lf 675616915825278988) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 385055) (lf 3178801) (lf 385055) (lf 385055)) (node (lf 90068884478223274941366282) (lf 1026904285441196056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 9150548947436481200212) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 999880487445659668) (lf 1892455) (lf 1892455))) (node (node (lf 117110136316053) (lf 3408215) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695672337) (lf 9150548925446248644652) (lf 62125695672337) (lf 62125695672337)) (node (lf 8707854109071898132620) (lf 1103463281961631756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407546245323) (lf 891803990382542886) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 102815008776339) (lf 1116976279532273688) (lf 102815008776339) (lf 102815008776339)) (node (lf 1107989974220062870) (lf 7822284278442500816950) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1531272257522401300) (lf 1103509466014089296) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1728691) (lf 1044939574134636606) (lf 1728691) (lf 1728691)))) (node (node (node (lf 581639) (lf 3244303) (lf 581639) (lf 581639)) (node (lf 11611185315) (lf 810731503327019032) (lf 11611185315) (lf 11611185315)) (node (lf 13624729795) (lf 918844281589432392) (lf 13624729795) (lf 13624729795)) (node (lf 53332690034719) (lf 7453250294686092181516) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 3288473609) (lf 3227961) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131661) (lf 9150404801462079504412) (lf 26941055131661) (lf 26941055131661)) (node (lf 127557309112518) (lf 981902372954128470) (lf 127557309112518) (lf 127557309112518)) (node (lf 128108608413863) (lf 891795194289520662) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 84023517438318590189256710) (lf 3342687) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187619) (lf 819754094670823476) (lf 3557187619) (lf 3557187619)) (node (lf 14966989007) (lf 134700241190934) (lf 14966989007) (lf 14966989007)) (node (lf 15906676941) (lf 7453277332776530870314) (lf 15906676941) (lf 15906676941))) (node (node (lf 14832345243) (lf 1035927978913873974) (lf 14832345243) (lf 14832345243)) (node (lf 34638576115755) (lf 963870382258569270) (lf 34638576115755) (lf 34638576115755)) (node (lf 103367511432038939215151126) (lf 675614716802023432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 8781695128555888640080) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 106507) (lf 3408153) (lf 106507) (lf 106507)) (node (lf 10847144907794593103878) (lf 864774698855563288) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 109958679756872) (lf 1630279) (lf 1630279)) (node (lf 53332690018385) (lf 1071933684510556172) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1812127763) (lf 3178821) (lf 1812127763) (lf 1812127763)) (node (lf 103915460010125) (lf 9150539909450900865052) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410416455883) (lf 1117012562409160794) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500755045) (lf 936831191771381782) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1253401) (lf 3309929) (lf 1253401) (lf 1253401)) (node (lf 1387139475112869924) (lf 7896107282434980642868) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 101553901350691461298487312) (lf 134701314932774) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 131407411994799) (lf 96762929283120) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 6375596055) (lf 963886877550231636) (lf 6375596055) (lf 6375596055)) (node (lf 12685107381) (lf 864793390553235514) (lf 12685107381) (lf 12685107381)) (node (lf 66526426882133) (lf 7674737322161552801800) (lf 66526426882133) (lf 66526426882133)) (lf 136905708437736)))) (node (node (node (node (lf 1204359) (lf 991297) (lf 1204359) (lf 1204359)) (node (lf 86871888822416) (lf 136347495694347) (lf 86871888822416) (lf 86871888822416)) (node (lf 106115691405495) (lf 9150503900445091135552) (lf 106115691405495) (lf 106115691405495)) (node (lf 103972048137830297584074776) (lf 666609716570521612) (lf 103972048137830297584074776) (lf 103972048137830297584074776))) (node (node (lf 918828891648401540) (lf 3309863) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15637815461) (lf 8412679151501408124952) (lf 15637815461) (lf 15637815461)) (node (lf 8486466157489772093574) (lf 8486529206778466173004) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731139018789) (lf 792714904183635988) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 83418980840616371454885892) (lf 3178833) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702695) (lf 837764095133827116) (lf 11879702695) (lf 11879702695)) (node (lf 1495237412451287052) (lf 1103464381204840456) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712016101) (lf 792723698129174564) (lf 16712016101) (lf 16712016101))) (node (node (lf 32437539397651) (lf 3252619) (lf 32437539397651) (lf 32437539397651)) (node (lf 93696104703966975552176150) (lf 1116991671688233012) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14698602707) (lf 134705073340472) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 1044943972181000248) (lf 811059) (lf 811059)))) (node (node (node (lf 4630683653) (lf 3227913) (lf 4630683653) (lf 4630683653)) (node (lf 12013854883) (lf 774702705234247704) (lf 12013854883) (lf 12013854883)) (node (lf 1581121) (lf 1053947873035288640) (lf 1581121) (lf 1581121)) (node (lf 999920078253801626) (lf 7453178237092054122508) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1302673) (lf 3309873) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 9150638986443679940632) (lf 129204361732267) (lf 129204361732267)) (node (lf 57730333745221) (lf 1026937269984690260) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273252903) (lf 6272631657866327261206) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 117110136283269) (lf 3227993) (lf 117110136283269) (lf 117110136283269)) (node (lf 11216124835161333678096) (lf 1053936877919010860) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5436465227) (lf 134699570102284) (lf 5436465227) (lf 5436465227)) (node (lf 131407411962059) (lf 999890383050047526) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 981871590655615122) (lf 1116978477548142603) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279136309) (lf 8486367065097252634678) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098999269653364884) (lf 134706147213400) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007253) (lf 114355115524164) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1630343) (lf 3522835) (lf 1630343) (lf 1630343)) (node (lf 125906229436579) (lf 7896026202248525037592) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235375299) (lf 7896161336625625464904) (lf 15235375299) (lf 15235375299)) (node (lf 105784551419033653416149022) (lf 792710503989641228) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1187981) (lf 3391803) (lf 1187981) (lf 1187981)) (node (lf 1351106279510458380) (lf 9150449837458353291292) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1044949476249747592) (lf 1035945568885276758) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 135805726941383) (lf 999881586957025302) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 100615582834835) (lf 3375461) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550840499) (lf 9150404814656219037748) (lf 12550840499) (lf 12550840499)) (node (lf 16040714443) (lf 1103473179177041956) (lf 16040714443) (lf 16040714443)) (node (lf 1957999) (lf 891806189405798442) (lf 1957999) (lf 1957999))) (node (node (lf 10537312397) (lf 1116994970222805003) (lf 10537312397) (lf 10537312397)) (node (lf 1414162721943142426) (lf 9150566945342316298294) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 135804653068487) (lf 74771354550280) (lf 135804653068487) (lf 135804653068487)) (lf 16577781975))) (node (node (node (lf 1155085) (lf 3244315) (lf 1155085) (lf 1155085)) (node (lf 11745419427) (lf 900803494800850968) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821732469624815622) (lf 1026930673720262728) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6913040483) (lf 7674737324360576057356) (lf 6913040483) (lf 6913040483))) (node (node (lf 12013707411) (lf 3342661) (lf 12013707411) (lf 12013707411)) (node (lf 8707655931444491223180) (lf 9150548916650155622428) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129207314784459) (lf 1117012562409291866) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500755017) (lf 6272631660065350516762) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 31337759301641) (lf 3441003) (lf 31337759301641) (lf 31337759301641)) (node (lf 99517816152213) (lf 9150503893848021368884) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912791199944) (lf 1103496269324222506) (lf 114912791199944) (lf 114912791199944)) (node (lf 16040911023) (lf 8560226095687728234544) (lf 16040911023) (lf 16040911023))) (node (node (lf 1564831) (lf 116555749425163) (lf 1564831) (lf 1564831)) (node (lf 12953559213) (lf 8412670162993851039802) (lf 12953559213) (lf 12953559213)) (node (lf 53332287348761) (lf 936823495189987336) (lf 53332287348761) (lf 53332287348761)) (lf 2007229))))))
set_option maxRecDepth 524288 in
private def p44082 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x215605e891310a9454e2299132a1b7436c05e5151862242d28a7c0ef229545364818913935a244a8a5c31d0199214e02880bd10a626ac41d8067000a42e28a1c0eb043d437633c8660920b02f486e815690af02f442988571356267c41d8905228611ea8a4c05d063e03328a3c4bd0ae545160289143800e019a8a0c397218d44fe0178086a27b20fc453512f81ae151c89751398a7e01442299138a277014489cc4b108f944de48f857490bb217405e5135817a214c4d5883b00cd44ce39484f2a26320fc491512f896e20be028882ea25b214c05e50b9a17209da892d125017926564d789950f45449e0289126a2570f6420a5129907e22ea035c05100d5449e0198062a1c7014401a84c300c9431e02890e312aa227c13a800f000a431a871c051108621cc87150dba1b609ea892c85911df262c477512390de21fa865c015017a432c41548ab92aa22aa47dc99f11f5242e479890aa2432554441511fa136442288ec855017943361ec80bd219a069288dc83f1095446607b8154856b0f6415a51178b221954315511580f60ad246fc9af11bd444e49388f310a144464558955109d43ce07082f321e5443e43788a690b7216c05e492b935e24aa886c35506f141261aa83dc9147228c8248338a217267c44d90b4a2130d541bb50d581be4352431c863135a20f2883c5590199225e06e8896a20b068487dc35521f5440e05e90cb114944064d588a2a1ff267c44d483f933e20fa87ec053017a43740ae50fb86ee42441ee48dd9362237287cc8a511720cf281dc045207521264d68848a15f42bc19e50f78d4642fe3d190bf12bd43d607190f38096026a873c07b00aa08bc87382b7113243c64d688a4a1b7436c44d50ef80aa439a86bc0bd010a214c4d58846912f010c04d4837808601140f54833921602f441b885c9053225c44f8829106620ec48490d6a1db215c05e482f817a214c42b8829105e20ec48290d7a1ae019a875c99f120943a644f89551211439e1178276a1cb114c2e98482a1c7018c0018154a1c3020c19c8849117326b445c50df8aa6033286cd0d9017921be4cf886ea1bb21bc86dc99f10ad436642c903702a922fe41988bea1af001c23e50d583be42aa435c9ab10d542b603180bd215a20ea440c98b1101430e8618896a1a707bc0aa50d19356225a43ec9ad10f924064d58900a19f02f4866c87d219726b442a50bd817a42f442d50c981f605b2438c87113162272863c15500c6431643590c3935620ea860c9ad10c542fe4d88992a17b09d485dc833113d25f64d7897ca173227c05e883310b542de19382cca16b08bc13a50b382060712858c339215f02f445b90ad9356214a855c049013542a61349050a14f1f8c0b38367076542963df864b0b71424684888dc8feb1efc3fa50a3847e09043dc50a180e2136a84fc167076942760d081caa137268c462c9af1189425e3e09096a1331f2c23c85d4a12f0d741c150958fae4232849d02b0055233e4d888ce8b771efc2cb864d026216ea848c9b11185423e2c785b2873b05441ce508d8f761fd24cbc9970f45422e444892d934a24b24a2c9451362221243cc7d1102520e641c8878a11318ac1ee908792962574472508593622512841c62b21031e8c4a389a5132d41fe4948935936224d283ec3ed07de0dac165507b86f241e644488c7934a231a34cc025004e1a6283bc24506520b2a83ac7cf0bfe05442eb4ff78f4e3fda839c401100d41c619382c8a0df0c94165506d8c961d5c29845958b1e1654237801511ee26ac41345898ea6191c27f85308aff15fc0618588a0d71ef435688010b7141a62fa90678b1a16c2832c239046e0fc2831c3ed07e2418611b905f864e0b2a176c23705da0b2282ec42507d9416e2f085d902194166402822120af087c0ff844aa0ab0dfc07f8140a013115c80450538ab6115c28850518f820ff41c0504f8322329e07d8140994b1b2c3dc4c9f993e329437a8701194d329665586f71949327e6518ca10df6327a826d04d1bfe12bc6fc504d9bf638042598df6a097225c824c9ab116d411e1fc83f0a08b158410585e10ce9410e4d588e8a0830ffc403503f8186032410f4dfb898a12b46fd503da03a40bc2f6503b80b203940cb8074a073241c81bc98b10e140d624d90338d961b4c3dc503187ee0d7c1c0502f8fb64072816c0c5005540ae11c823b0f7117a63ef85e900be156c24d502980be156c24c50278aba1442812c0e503fa065410e50238aca0332810c7ad0f6617aa80fc557203b080433a501b8fa61fda80cc7db19c915de29f8576a02f03940fe8195043d253e4d5894ea02b0644113c0fb0285088611380bf04412fe659283f917f11fe63dd87f8a0271eec3e887f4a023155c2c3500f818e088a806c0eb069d402e3e887d90e4940262ad85088bdf17bc3d785e8a00f080410f4fff8aaa3ffa802c0590aaa134424d50038aa61422800c55509a212627ffc4d10b0d3ff62d085a30f6e1ea41c08ffb84de097c0154ff98c9e101c4034ff788023fd632788069fe70ca41664ff1847a0b227f7c4e90e6125864d789609fdb13a43174feb8dc63f8a7f4c10b037d3f9e7f38cc50bee338a7f3c5fd0c1232d27f2c59b0b3a00aa7f1c23d064a0a3a7f0c6550b2218a27edc5fb0ad63f6a7efc5fd0c022f1a7eec56d0ae232727edc4790999) (q (ReplayFast.packedGroup 6 0x8240665203805e12f428d920180ca47fe88d8084a3fb21144938578a3f7082c0b651f98ea61d328fbc779102147d634486aca3e70e3c8a851f1868e225a8b7c05b22dd47be33f86a4a3db03440178062a3d70f64189887b220247a400782baa3d30f640f881a4a3cf108c06651e5864208348b251e3841a408a8f0c143029603fc1c051df8b2e42928eec44f08f5476e07d8174a2ff082402d917ea3b30e4c86951d7871609ea8eac623203d474e1d583a30f7146c62b091b0a3a30c2c35e87870ed5408e1979022a39f0e4c869887104f5466e8cd9150a39b21ec0d351cb86aa0f6a8e4c51b0109471e1c5843ca38b192c2df51c38aaa12622c0c157206e20c2296c5550b01079e0f3880683d3038c0f4852d01394706265806aa37f131c03551bd8f76201a8ddc5d302b944de4ae9136a373009413851b78b5e046a8dac867106146ce11790d1220209d415d838b07aa10f28d8c5e1094146be2e186b7094146b61ea81a4a357192c40351a9a05609c28d3c83f00cd44ee06b84c72275469641a88c2a347113c23e51a18aaa12828cfc7db1021467607d816ca337227446c83cea3330cbc17fc56301990bee17f880305f5465e08090a4a1f30c2487c82b685ef012c06f82f703c6026a8cac39322a221c48695193865e03328c8c93b1325463e1ea843f087946363aa8300a31701ec16a822d1145462619e88230671461e076821ea3034314031513da27a019a8b4c1e322a7079440342f985f246028a3c1f312b944fe03190c521a544ee3c685450ae944ce46788c2a25f00f41168375056e094444988a6a25b0c2c873c0d300720b6c82643b7876e05ba872c58f08ca16c2870c68b00550ede3f183b0875f0ebc3d883b6a1b709ec85cd0e908f941663f783d08cb307e432c48a38612228a826c07721c140d602a90b88b2b015486d45938b2616526fdc05f206926c603e912e9067151c419482980ae20a22f4c5e90bd5226e02a889a856b01ec15a485980b621624d7c0d9228d26b603e9132935701f48a949a58aa219924cfc54921c92676379904c9337193c82c49998c9a41624cbc05f22d126462a0913a931f01dc89f498d8622439a4c5c4c71bf5019e028806680c70144031406980a201a2032c05100c9069603c81a484eb015413a408780ee021a044c07701110ade03d82b6834f01e40d341ab80f206aa23fc05708fd11f602b847c810701dc04144ef80fa13ba23dc05708f5120e02b84828903015c240427980aa09e213ec05504f909ee02a827a82bb014c0ae415780a6055a0acc05302b1056e029815a82ab014c0aa44ed80fa13b2278c07d09e1021603b8084857701ec15d44f380fa13ca15cc07b057106a603c81a88fe71eec3f94987934a265a4b7c9a512dd24e64d2893891a726944694963934a258a443c9af110d20b64cf882c92eb267c4ba493f933e24fa46bc99f11ad224e4cf889290cb267c432495d935644b2413c9ab104d24464d5898691eb26ac48840f991ea03e2473c8f511cd233647a88cc916b23d445a488f91ea223a4a5c95d129524ee4ae893a92632574498491d92ba2472487c95d121d22364ae888c930326444c04971932225c248dc991123525964c88964906b26c441a497b936225ea4b5c9b112d523ce479898e92f323cc4bc495791e6255a4a1c8f31285249e479892691ff23cc47f495592aa26324bbc95512ed236e4aa88da912b255444a49539316254a4a0c98b128123664c588d8905726b441548f9935a23e2448c9ad11211e8e4ce87a29327266c3d1485f93321e8a41ac9930f4503e642f80f8802b20d400a483190620052416c82d002920ae4158014904f209c00a518587b207c41898414a2a301548a850d381ee014c86947f58faa1fd280dc7bb203541560269054a003017c8004fff81d23ffa8c1c0ed20211abe3de86ae870b1f041c243878f820e1a7f5c05d1fd50a3e02e828e8937017c24d416d80b605b20b9c05b02e505d602d817480eb016403a417180b605c20b7c05b02dd1ab63de86ac8d6b1ef435a46b18f7a1ac2359c7bd0d6517063df85c08b7b1efc2de45b98f7e16e22dfc7bf0b7d0e0e3e0838287131f041c443818f820e023fbc7bb0fed127602f849c893f017c24f449980be1262818c7c1206140a622b90289fc701747f1518185ee201a8bfc32f220d228e45182b6a19307f402d8191219145f634a802a91d326ac474841aa2f71d4c40348b1932222c28bcc6890e9945de3ab8806a2eb016c0fe819502d944ae20188b98eb60bf23f9c7d50fe5229645c88a491d701e40f883d9062e08bc1cb82bb114a26b4475841ca23307c402a83972231196632c815d224b21cc478841c8cb31964892841c8943017c25048f192aa23c2890c0d702fe431a885c31700aa07c4885912a913f448444f50b5900a112a76cc393218d226e18b81f107b242d420e889b133e23b2764ced91d920e4479c4ed9872e0e3c76c517383ea431a48bc8f3122d21ee4d5887aa2e3081c8b2516f83fa03328b6c48f0bd9440e88182baa2d71584378427780aa09da42cc1950e3601d205ec859017945a607791678aaa03328b2c0ef22c7155c0665161868a0332885d10b11d9219e4c58866a2bf1e342ba515d80f643f28adc901107520ce028807d106644e28acc87d1205455e363896d932a25b28aac6790af1) (ReplayFast.packedGroup 6 0x338c62093a1085619a43398671102633d43af877f0ee60334684872d0e5e13a41588c9b01262d041598c0b159b0fd496c469d9186233441a89a90d3a1fc2519cacd170a28cc08a8af0970b044408b8a92959b294c566811317094ebe02d80cc94cb299437b8a62a75b0d640d09082a75718ac4a2c94503994ea60409390a74f0fd440353a58fb220428d0c4dd234213829d1c46926cb1a04350479b8f321e6c9b253a18fba10ac40a539f8b3e18ec96285f0a73b07fc980539b88d24ada9ccc4ff0a713bbe3438eeea72f24744b352c18d024b0439653958ec21a0c3965393880e1d6c04c8300a723074484585b4a71f376479a84ab1e6d4e367978f390e523d0a9c5c6810d464af695e8968a713098417d5219a432019a7c6cf631cea0b5c7bc4f478d1e1dcc3a74eef8e261ab271ac40b102538c67778e350a2a38c2777c5170a323bba774cf8d1dd20e4c7a353878e461fda9c2c2b31e094e0e4c99381926216c29bfc6a326fb2594464537b86a604441bc537986a60de28b6c7df22d94dde3b7895510b54dd64629108a6e71a0435153718d020acc397536f89d218a29b6c60b211d0e763e7839ca6d716342fc85b2a6d341fc2d953678b1e182c08a93658b664d8e1bc9361919a24ca9afc65310294d7615983df0e5e4d6e4c088e2a6b3259435052618a8e49829abc3cf26ab236c42152a78f824a9a88dc02f00ca446c4c753538faa42329a8c6690c854d3e7528f0d039239ca9a6c7970f3a1752121c243048a1ee29a5c7b9048a0fc29a4c07b0612216a9a3c54708a6120c8a684f2a68b01541158826a687152c22986c309054d063618480a67f142c288933d8c8e4b3299dc31703f243b2128c22b04a14ce633b8662a66f0384174809ea66b08141f381bca66703ac978533181d64cbe10080cca65b3e6425e8fa6a657158c24f5329863a0b94993c23705914c960ff8321088e10f2991ce75006e3a9a990c04700e94c7e3828701190531fe37d86ff0dee31fa98ec59f25214c6e34086a4a633145c28a8e16a62f387c0c08e06a62b1d3c3a98508a627158c408531181da037c70e525d8a8212c492e84809d2b0c2c1878e94a61f0b5488a50f98e5243e2986c02f0a2e0212985c62509d94c1e16b9306a61301340a353078106444488a53058dc60a3a8dbc03f236d4c0e394876ca6030c9c06652ffa0a6402497ec7530e91218e26085af10c6019297dc66903894be607980f71c11218e431811aa5ef14bc2c252f583ca088a979c10903894bc60ff80cc920b014c482512383de0694891815681270d2c1ff875b01260c02977c3090672229488a52ed861208b416a82b6a5d7153c35d847ca5d31e3419f52e78406040c0ba52e58ac2127a962c55b25894b8e1ae840507054b8610283e7064e10f296fc3e720e14b7617a92db81c2027a96cc41f06ca0faa96bc67f0d454b562c685f30b654b4e4b5895ea1ef19fc87b52d1825e0e0a967c13707054b362cf863c829703f40de4145829600640a252cb8f661ab2964c59921494b1e2cc85b8a58b115c24d52c38e3e1fda960c6a112c625fa95fc0e3013d4af64668376a5771ed435952b98c8a4ad295bc92b12c21a843ce85b0a56b16642df52b38fc617c2958c7e307654abe2cb85bca55b0ff41348388a557260439952a98b2e16fa953c3fd100d4a961fe8382a547424488652a18fc6059c1d9529f8586411a94ec92d11c14a6e3448746a533191c27f863aa52f1924948529580e61382949c7e302ce17aa948c1b50c794a3e03c807d24e2163c4a3892d0b654a3647c8920a1c31a34870528b8b3218ea944c3f9100d4a1e09e8386944b04c42df4a13944a284a942c117039d4a0e45a82e0a5032374442527f85861d2293ec2c307d549ee1aa83de944b20845125279846e0b2a7c3c07d00ee3e1a93bc07d00f649ca93ac34708953e1e2b7851c9e8b20341f64ee580f201dc0e64ec99dca3b247c38f44a4e71a0439952718b1e18ba937c7db103149b602a890921d642ec876800b04ed49ae06f80cca4d3200c4028530a4cf191c320496d92da1b22932c3d90839498e07682229cc7036406880d71cc5498622984b724bf11f492ed15b00cd496e2b081fb0bb218dc33a5259840203b48b1525780a6174c4cf903902b9211e4358846a4ab00d406b84c300cd494e3478746a4a300d4255847d22b60192927c04301393b967648ee4a49b040c8ba4f87872e0e4c7c346678cce167c31d524b8406040c0de52498eb614e2923c6371fd149163ed8812a4870e440aa524182120d7c0de523f83ea0e5c0aa523d81fa07ec0e981bca47713143f7870ca2f31d448bc5239837a0704085863aa1f30b5411690f8a46f20ec03350bd80f2015418b81f1217948d60fe8447044948ce22481df044148c68f89024a45f17240ae522d8066019a8bec69722f948ae01380ff02021284914c6d90dbe1ee2224c44901d643540ef804905ea0bcc04e91e10c961efc90b5227a1a24542912c64d100d488e25084daa4430c841a7521f88b611643dc521d921611ea866c07b0626433290dc4050701440e03d831307b2440a90cd0c304ed44661cb911910e209d290bc449100d48562aa849aa427165c2dc5211930e251c314510fa21e0aea907c32101d6111c1a7520d8b1e18a2905c05f019948261ae8380a40f1584250520580b6))) (q (ReplayFast.packedGroup 6 0x282603e807700f622c44c082e10e66091c33e86830d621c5450949eb80fa01ec5038a2f13d624644bd87330d06284c3e989ec93d7281c517807d00ee147450c856b13d227aa503c81d143127ee400807900fa01dc3ac8a2124ee260c48e894b0a3e18b42358a0b258e27fa3c5c9cd0f1620844e149f38f620faa4f3c24f05c1270e38b880100fa01dc03d8a150eaa1d444e18a11049e0b8445688b3210a247428f846b13f616e403c807d0b1616643178a06938306d4a3b478b8e2e1e2c03e89e724ee4e5450989c10fb21d6450489ed8e221fda4f3c7171306247440d8f87143e01f403b8983123a14742b68f87292e279a4f4c71d0ff11e2e03e807700f61e2c3988985130622d448e949505bd1e2e03b807b13d21e2c16f49e980fa01dc459891d0f12147238bc7170eae27cc40d89f513cb1c7c3fc47178e2e28844e0c82114211c5e03b807b0e2e27044f987531452271493b824f250626124e0c75b13e51c5e4f6871713821d6c4f29497103627d238bc9ed00ee01ec12782e1115a25ec93b901b0cfe284c40d936b0fa61fdc38b89e50ea627a280dc07b00ee093c17088ad12f649dc45789630d461bcc37a87011426406c9b5ca2b0ea627d24e0c9ed1382525c504c81b138d27f61b283b093df04549b549ed93da206c4f7875b202627d24f7d013138d27b6381807900fa01dc03d824f05c222bc45688c712c642144bd86a30d4e49dc3ce879f08d218bc1bd810f13da1d4c4fe92b9141127b64f792b913d927364e6881b2026274aa4bc7230ff152563ca851ca92716e43d787f6a9231c6480d548f884a204a9e3c42b278d52361fb83eaa91716bc08e54898f6a1bb2a43c6890ea21aba98ad3150e91521606b8828a9070d7c1fb83eca903113c23f547f81c6028292fc55f06521d0c3c04829a4be20a29dac22f276951f63ed859f0cd2179aa0fc6692599372e0268148831306246e54a8b956e2a2c2358a969a231c0c37e87071a212676a0f899ca85f0fc417290629317507c700898b1c05507ea17941e990b1bd43818701190931ee6408c7f18f54c1e0859306a047016406e9022a8f702ec05c827510e2056aa3cc22b062e09d2927c0dd249d51de2cc863ca8eb081c0a554738d2600aaa38c4510a2a13b2a37c6cf279151b63a1933ea8d703a426a8074a0df08f48375469862e0e3c2ca5467830a018a238c04109761a7c238426d880609b2a32c7530d2a13f43a3546380b60eb41d290a30f72117c0155461846a0a3aa2fc2c305f951766e8817f1d154a3625c851b007603542a0844f251a4f6c48190eb11f2248c237860b0ae54a3625c851b007603542fc85ff08de4a342b9545b8bf217fc3028cc6a8b3410410e53d78d864f5aa2bc1d5013916c62c785b0a8ab188c33a54538c7206fa176c3e105d9514688a88ab2691513e1c592e09ca301dc03e8e508cc7174c331944d83ee512e2e98156a84307d437749e1a8422782a24c64d2551511e01b81c9023551163d985bea887017c02e87df0dd951063ab8724a87f20ec031543d85b6021aa1dc65f12ae21d2a1cc22b04e950de49988cd06f9198e43a89570cc53e4ea1b8de109823e4aa1bc4b5094e377aa1ac0d706162574482883b0006018aa19d4331f76132c7de54338982130c7e65431895612dc25a8fc2a85f12d425884b71fa550b61179034a857093c1be9429a6fa1a9a877c31121dd509e3b99252a84b00442415423917e0ce26fec773102537266fe85191b914d369a686c6a843207c50e4a17a026285c50e541fa83e131c2648fcca83f3f142658fc6942f206c50b541d8f661eb42f6514180ba01641524ff58f823fd2377c31722811bae37787ad0dd5506e3ad9040a83312ac7cb4f73801a120a7afcf5f05ae3dcaa0bc4ff0e8d50563ad80990a75504e11593e0a823114c276540fa80a378292fc013000a497aa06c03500ca502e238940991f220f2a03c67f0d4141fe2c6909920fe4b52a02c4b1097a3e4aa01c647254d50061598ed2a7ff20842ba5251889e49429fed1a506ed4af695e92d6a7f744a419e53f991f211ba9fbc27d10e205729fac2250802087a9f9c7d70fed3fd62028ff4a7e3192440353ef822a4434465893126d54fb69b0910c84db1d6413692bba5760e029f5c05f00ba4fa634386eca7cf1f2c8c89098a7cb045496a53e39082241c258847b000e01929f0c30b20693b660bf8ed8905320a413b53df85a20b2c1b293dd87f20fb29edc44f094e11ea9ecc22b27af0c6413b53d5828e05049e9c64d0b714f462b991a7a34e248a9e7c04301ba01d29e6c53f0a2a13b423788fb12294f2e816849aa793158c24d53c78fba204a983c63703894bee21292fa909b0f6416b884d034a000c0079306909b220c44088ab109a0ad40028082a78b110419f53c387f63fd29e0c62503554efe0fc831b08394c1e1849306a77b07bc07b815ca777117c3dc53b9832205ba9dbc63920114ed6188827ca767041c2ee8174a76307d40ae46678c8e13dc333498d80fa1ca4117903504ee2634450833711e61daa96cc04d0d652e162af873f08be142a578c98112911e664bd88c281271f143e387c90f861e643cb881d1036207c04989831296285c6828be519c631049d0842b0ca619a43398671102633d43bf862b019a066c10c8b030342302c1b283f507d9024e50b8d0517ca) (q (ReplayFast.packedGroup 6 0x16d2a72c0e30139538e49885b6983f307c4128c9ca9c3102c467839aa9bf0abc9278304a9bb1ec444554db8aa6142aa6cc4330fba2052a6bcd030be633aaa6ac46b20cd534e3ef86e6a9a3115c2ad850a93e727cc40a54cf8bee2be2a66c5f719c1532e84592d4a9931f6c3dc54c78aa6161aa62c0c30a21530e3ef86f0a9570ffca5554c18a22154c29d54bf828216faa5ec7010e063222a5dc3bf17d552e684383dea96f52d4410881b198d52d6662881d19a952cea598823103e209468654b3a966207440d8c40a967314c4108c42a96300940e254af821e0de2a56c57d019952ae1a38304a9531ecc37354a78b4200aaa52c20f0199528e22f8510a93f10cca4f54a18f4a2042a4fc7dd1031424684891caa93b16d4a4dc93112cd52663ee83b0a92b1f64378548d88be1ab2a45c6090c1a31d2a38c6090c1a31daa36c6870e2a1b9aa33c3b328bf080c08181bea8a7268c462892b06f21e842d954478a764b3e07685868fa7109496747118e221a1c3e9543d84ca1ad2a1bc34704ca0c12a19c7cd260950c615682e505551f4e3e986e6a507182c94154158bfa184c62f499d8b461ee24c5c99d13154ace2d1816925654f8e06d9136a65b4cb46f253d188d236a29e6c7a5100d4f1693d93c1a12244229dcc4790d8d4e664c3897f0e654dae2349068a683313c99dc823104a2e72627cb6b10422dba61fcc3f104a208c6844c3f987e208462753398c0e17cc63553338afa14ea98fc3bf26f14c76588811719a94c1e4638378a60b261c4bf52fb83f6033297bc81b1a113206303860919014bd6a1b85b6a5d317ec65952d1847a0c9416852cf902e20543ec925ea56b24c496a529b81fa0522948c6070c1217cc63652838c0e17cc53e52658bfa2a3a931c1fb044549761318304a4af18242f98b94a48f181c3048b7ca48718243058a58a46b1bd495e522f81b24f42426c30d109943360f890cca20707c4881504d81a64132451c07b114548ae01f948aa407157ca3651c981b24f8a891c30d2789448622893cca233167c9495077840e4bea82ec0db25d13fc602a933a9ed3150c99c4f6781b2497278cc1f724ad3c1e18992649e030c5c88c4eff8ac648aa772c30b224120ce06c88329d0700c4a334e798eaa517a730c0eb2469396e07a94469caf00e4a1e4e51a86250ca723c1f32781390632393989c7f07dc9174e3d81c64bda128c03304a138ee2a7934094531bdc98f4a2181aa472250cc0ef0a59284610092f494170c849994a0981ee448a4ffc1f5248527ee06a920290b3039442c42b586260ad24d6c54b135926ae2a389aa934b07e44d2499f80ae267a4e0c645138127ae29f947093bb081ca2949d9880a4b424e6c64f282927160fe93b893870ff496749bd8dea4b5a4c7c32d26092526324931c923b080493148b381a2263a445c3f520b91e2e1af948c8e2f1d4494d451d840e4c1a176c32705d904be09792e28a1f081c92341e9809207a2175c74120ed0b1e1928ff081672734400807900fa01dc03d87170f1602cc3aa8751138a288412782e1115a22cc46e891d2036147c4ee846b13fe143c1758e571c7e391c39c82c707ce09c402685bf0f5e204a175c50f01661e2c3a88a21139a1c5c03b807d00f61d544e2824f05c222b446e901b13ba4214393851300f214747838f1905d6012c32980a30c5a06d4505451d8a1e02cc3c587511442273403b807d00f61d544e2824f05c222b446e901b13ba01e439c82c705ea3c041f38879140e28ba287c0b30f161d4451089cd0e2e01dc03e807b0eaa271412782e11166247428e88ad210a1c9c03c873d0a1e38ec44586530c7218b4505488b80ee01ec72d86791385143e059873d0f161d4451089cd00ee01f403d8755138a093c17088ad11ba406c4ee90850e4e200c03c82eb0ca618b450586391dfe419417ac04b04e10bae03e80770e2e01ec4e282e11166247428e88ad11ba406c4ee888d210a01e44e182eb1432282c33c862c85d701e403b81cd137902ce3c589cd0e2e144c03c807d00ee01ec4f58a2905ea143c7418e571c7e02cc83789c50eba394450488e3203627741f38e79102a1f743ed89d925ce0e5c71940b380ee01ec03e8e570e2e029405980b105a61d641758a211cc249dc19e898311822474493851f0a3a119c2bc86771d01143e17a89cd0f1627ac51487170a26200403c807d13f627143ae8a091116238c4a4901b13ba3b944de8a111432282c287927108ba16e44ff4e39a56a1432508c07900ee41bc7b380cb0abe156c16582cd0052091428781b50c7a38e47208e3d0f5e28427b3c50d0a1600a422e9291059d3d5e361882885eb27343c589eb2506037c51482f50e2e144c400807900fa028404f8049138a1d7450488e31292406c4ee8f57141618bc938858b0b7e27fa7abc1b50c7d0bd638b80a5016602c403e807700f60b4c3ac82f505e228847b48f5724ee260c19e891d1182147c28e892708ce15e433b8f66a50727343c589eb01be28a438b851300f201ec4fd80a1013e006c00e850f0a16032c1658a19138a1d744ee8a0906aa238c1ef4a19900620040da863d0f6e0fc24fdca290e2e286403e80770eb2288493b8983123a147433c89faa03701e403d927a93d71e2c51489cd0f1627aa50ac56506520332508c6c30de2284a4f5c7170ca627ec28989eb0eb9) (ReplayFast.packedGroup 6 0x2794388835f215255eaaf1c049028d57863e595bd8b1a4e0aaddd5bb18be17fc53d4c69ab7a31a42fc8a7eabbf1f3c2eb55dd8c2a319aaedc4250f160b2caecc0cb06525752aebc5650ce957569228675102d574e0838170aba303242c255cf8b425322ae6cc871fc1572e2d0848708c157262ae850cab8f09a435855c58b421ee2ae1c5530a1957068608902ab7f421431555bd8bea183c54e55bb8bf6185454745b1928e24b42d850758b22195483a550b822a542a388c3fb0e2206d4ab894b2ab73157428555a7934e25c436447118e22569cadad595173d569e3889561903a56428dac75f10210d6e1ad91b502311c46388930719ee555e4108cfea60f207440d8cf48e231c44aab95a7260e2084a598d1b296e32ac2c784e92afe251c496821715824db608a936ca60f55843888cc7193a2de46858be709d20d4ca5982172afe2acc4a383bd022a4c1aad3c81d1036569cadc86112b6a52caadcc81d10363424aab95a70b1e52cc64d84e92afe251c49685b32b6f0454adac217156155c6a6e9570ab67123c26f55b1aa06085c62855af8d0e1ac2ad6c48f29a556ae3f0848f0dd956a63ed9548aaff18a4abf862eab4f1c44a5b55a5923624ba418c8811061568e400959eab43163c315559f83d6037c04f5561a9662b3483787dd2ac156762ed87b8ab3709ac35a49498cd225225dbc3c9176d557eaaf9414ab331824306861114fd565e5b583c316ad5636346825b0d65560639086acaabf182c3078c78a48f2f9c3038bca87370d4c3e4839a9827304c6124b7999ee163c6634b7596ea2df45cf860717152dd65bc92470c262dd25bccb790c1a2e0a609c6131825556e5e8860d178d50565598a850c0e2a629a0ca5b148e292c1e18a5896cb2e2c5b283c316a14a46aaf9580a2e745cc9489415268153061b683eaa2e753048b9955aa98332b4663860118c145ce2fb860d18d13e2e24c86ea977b3b7479e8de51eee3a947c58317072e05e406b917294b7296ca608bbcaab731e42fa8ce4a68332dc2fd8c6690f304f41c147118c9a5634acb83fb0fa21c4443c81b52b3121e6326959724260fec38893410fa21094aa488790aca556c33a559787f6565c1af813d04d20e1aaccd5712681565e3889593ab262074acac821175d564e5cf959190362e72abfc19b2afd563e34187610e5d563609e85c0ab17562c52886051719562e30b85fd149d56265bc87071739561e4108c8aab0b0db41f65583948a17fc59b557f8ca655baabbc8130aca4072abac217296555a630b85fd0c2629f28edc59729913bc677886050c3231a2778ca7f0c022a724f6c0c30ce91c7659d9117166d0db61b5836d00551c461fd864d13da55a42cc89c1036a19b433786690b7e1904aa891db0262555c28594d10052417c3d895712aea203ca5987110e3a15fc4128821178230646178a77183a312c23c856b02a23bc2abac3fb20fa0304112556fa9ba5522a60c3c907760f1c5344bbd977a2f0a543caa309d22a1a61fc40b10292ef61de8a7894b70efc1e583c914b52986a60853893db0fec32695690b3227040da866d0cd216fc3209551021e04c427195570a1600a482f83510f6255c453083791192230c61f8981119e55bcabb94b3081655fc4f68823272a30f2530d57514c20f1c5de558197ce0eec62155698c9a55a42dc557d863a0b2aaadc2072ab555a6abe83fb2ad21094abd557d8c9a55f42dc557f99c60e74558557d8f5e5524abdc9e5296555e613586b0aaef2f944118bbcaaeb0eec1de8a74aad3165cab455738d064c12ab8c4252adf41f41f7956d8652204aab5c7c70f922f5aab4c7b70f5e0fb410395678cea55962b28812aac7032c33a42eb87d60bac3dc5549884a2052a49c3bf0796298238ec71d292552be32695488f43162c3d094af0b7d558620f89fcaabf0efc1e48bbcaabb158c24c555b818e083483e55598eae3bbaaabc7bd0eae4f0aaaac19b0c5d5436a8683eaaaa7107c56687e32a1955461b2843307d9553e1b2843307d5546e4a3893920e9344e2ea8c879272251a63ecc870e021c1c63e4c879a261c1464347d387ea1f4ca8d554d83a606faaa5c16d0be1552609885c0aa8f4df496b554599ee209461c55438092038404d505f87e2417c1f64a63877e0f2c5315541898a12fc2598fb8aa7f1ed41f55535918e54d41bd507b86a604441de907b039d4b1e32292c6aa7b2094582553b8d1a096c357553987762c72a9bc7df0f7154d608785beaa670d441bc496f871e25fc4b786c8aa6319142cc804d0b7d54be1b283f2a95352a42f35381a6ca4e044b3552d8b1a336aa95c81d103e30eaa94c1150b654ade23592b6a9df0a24a77552780e6137aa92c08103a1548e01282caaa43037c04d551f8f4a1e9c373551d8ba63882a8dc42513e54d8e9b185b6aa3325dc48454e3a9c6259aa8bc3530f9a20d2a8ac35306ed544e9be837caa231f841da550f818e0872a86d06f13f9260e4468982aa174d8c4f755098fd61a8aa83c7df2a0b123c2f3550386a60eec1bb550186a60eec1278376a9ff012c05154fd86a60efc1bb53bb88ba4eeaa7dc5f70c123372a7cc7a9100d53de127808105c153d61a9837aa9e7157c06654f187ea0d9420f83eca9df1f844fe54ed80960272a75d37d06f5539e4b38969119a24c4a73837aa9d3099417e54e78f42)))) (q (q (ReplayFast.packedGroup 6 0x479aafbc81b1fcd29ceb0d8c2a94e329c42fb8a710c2229caaedc605152d29c6610860514e1183eafb95db0c1e17e4636561d99aa2b042fc8cf2ac3730c42fc8a78976f2edc3f283bf16c958263068619151d58162928806ac071f7c37455f7996e2a643018c66abb72a142fa8aa6a85350a41bb51fb8bda47ec2f353418dee1c045d34bab90362eaa5a7c7e526820f341e28b4eab6306d4320556d8f5e16e2aabcc53078e2b02a9ac7b121190f0652d83c0aa1b1a043965501855a4c8415343c1a6822dc41e08b5ea8e71be468c53b993461fc29a5c1511db9273e34089cea5ef0d4cafa51b5a8a20e02841c81b1fdb207c6144ec58ec24ee275ecb4d049e2eba171d5f705c533f6340824f06a6581266ec4690e064e02657d0bf13792fce1fd8437035a0fb25acc7cf2c065402578c58f0b2232da43cc4352ada0faa388caab0c0a33720a9c1530e2221e480990831a05298e5788fec94a7298c5ac83c514a52d2e2fe8b4a90f3207443c4b4b8c2e2a7a4e0c5fd195d21e60a990130e2211b2231d60906ed054e0a984630f6e4f4a2d8c64d0b7d118e23185b120264bdc68545b182a658543df83fb19fa16c440d84632c2a54345a085b108c655ac43c824f10361a040a996150c9a222c4e081d30b7d27062c5835b17c916c60a996150f7e0fec67e887908c6404c5a1824f02a658544e08cf70d0233942c88b4b17ce1f3c2d84b4baa1a58522d8c3530f4623341bb83bd0b612afe3ef87b9143b1a44a3949cf8f92273a506c69305061bb24f0cbe5078a2ac243cc15310f2206c2318b9d0c9a118c80983fb027a0e1c83181ad036a0e1caed89e12aad21e62319013173e118c80983fb02a604f41c3864d143a555a231c81d02a6118cb0a83fb0f7e33f238ec6532369118eb0a950d2c2a2834311901310f2222c0cd8ebd1042118c5a58b1d166e1c7434085912c35118e0cd824f19e6445c4a388c708c62fccad8951b157d118e2c8868108c53af65af8b952a36085c52c4a0d82a61efc1fd934b141a33f62cb84250fb60bac9224a0da69621e48098153138233f43408cdb141a2cec32683fb2c3a093c44584252a1a06b497383eb17be0ac483795d92a6a0b2c4bf8237042e08643978aa9019a1d7c0a8881710263af42b087d91d8a1b0c67d561f98720eec5ef561d82a6404c4e08b98a697054c8099545138306d41fd83ed0f7e16644e0880d269521e643c8152ac2f4214316487987f621e2aedd5db084a08dc1f5555784ce0964aa9cfe50b7d514612c826700554ff63f082890d2212243765367891e135a65cc7e3213d321e2d086912a6d054e3888153190e32e4841c81b1a0132e640e8c8782a6404c38889499a0611b64108d1682a70fec0a987db1292321c23685d72c2a55c4aa4819b0ca632e4aa992f70d02206c67a8093173a2f942c78353210532e61fd84252ae206b44a4961e88db054c4a48c870fb6404c1fd8d0b168633dc5bc8cb92c2a55c4aa4924508da066c3298671173e554c315824f17ce251c1a988c706ee0ef49b34cd7884a52ca65cc4252c29321e40e96150bae054c65c8cd70b1e404c64387db07f655c4aa492450336194c338862b128e24b44108baf26da4d9e2258217064626dc9984cd7a0262524aab4cb9a0262084412842518a5321e4a483fb06be5854ab88425035a58723cbc7970d452f5e338881097a30c24a2845d7a02652da236c35f0f8255c421295490336204c3c586530ebe0bac158858b2bf22bc4315415387f65854ab881b52a1a054c23685d72ad6588c5e88ce1166a2e345eb8cd70d02093c1a983bf0b1e4ff25e8c1530bae206c684961502a611b42eb881b2c462e742c685f72a1a55ac3408be5139f0d4c1df883527061a744d083770d3e1fc22ebc46d07f65854ab881b502a654348098d0b19ca2de45f386810f9e58845cf8353132624c44f785b1842e2aca236c3fb2c2a55c40da81532a1a404c6618cc7165a32b465c8bd10d0255ac2c896231706093c1adc353077e4ff20a9d6152a1a0fecab881b50336404c0e3881d10420d6cb11815319e60fecab881b5033611b45a58cfd17e6093c88b9367128e2afc46395b088db16343408cff222e251c231d5fd17e90d6e40e8bd5042e585a0a9cb951732274c4e78bad16be495c2c68655222e1a043e78c870b62175c4a3846308da054c496898706b64b52b11d6152c430fecab881ad036a1094b0fc35f2c3b1e2caed823720a1543621283fb0fba5432b0dd5fd128d586630885f71539321e3e78151190d585e65b8cbd1532516caf85615a02652cab09d3610b695846adf88c2ac1f1f3c1a98992ac1b08640664c5b88d611a462d560b86a60ef4a855133a2660de2ad2d5a50a4158269be931a8baf175c3155607817a254c32f550d86ca5432b02c83512be4dcab01c353234958062349382abff0d4c1de811506f154d61a995fd0b1654d2afec3530f9e261a487c90f12cd57ee3269212abf31a04397534ba696417aafbc8b512d157d6127938a90ef231443b55f3890a118227bc66d09ee18faaf8c1510f9e1644643c655222e175e64385d6abdf19c424585eeabdb157c9dd8510a95b15eca5655eb95e21cb217fc05f05fd57a62458780a6cf0d4c1de93668b6316c4ad055e7849e5452af2c7230fe5546e2c886552a36445aabdd21f09412796a4d86a68e23) (q (ReplayFast.packedGroup 6 0x5ca607281fd0449595e0819656994f01146535727808a051ab92c0e504495c8e2ad845709415c8635e93d9114225e4384571fa4da11f4b8ec00d2e37004c81a5719adf61ac2a3bc75128ed5bb634396ecae2f15443b8571587fe49d2b89d3cf05495c4627f9266ae1f03ec0b8570d841205ca3c5c3f523ce1e2c8a5844aae17045c9bc57098c8a507ab83c13707114fee06b93fb00cd5c161a983bf2a155c0e29f8574ae0358dc015812307055bfe03995b293b31f741ae89d907fa482484b842b1386013480a83b2adfb04dc2de56fb8f6618f4320845f2b715be62ae8508adef1edc3d885eaade75bcc51f860914755bd65998b430c162912b79c6170c222cb2b78cfe50b715bbe1fe9208addb1c5435756eb87fa5ba61349208adcf168c2f656e5a9221c7c9f98fe3054d5b8e06d854321615b8633495dca10f421c31556df8c4a3c0ab6ec6c30d7a3e7aa42c30b29095b6e5fa83bb175d41f65f88c4d07762ea21f6c3fb07da1eac9e187530eb641f2b6cd2590aaa179ab6bc1fb01da437ab6ac1fb0379457e06d915eada7242c00a41d983b206fa89ac05122695b4606d833d0aea249c46056cf87ee41c2b66c51508e15b2e1c99150ad9307dc2e4964cad8f15349ed56c58a825b0e2e693da823b21b4860811cad8303a402c820d22c55afe22b905325fe1a3c25056bd864a0332b5dc54708a611ea900c4c10a324802122c2cd059209143a356b982062772431c03110c55ade2228806a37707dc8dd56b5889e129c2d7846ead67038c2a98527013a007428456b18eaa1c8434482650d5d51de344874892571914a3b490d92562432b57d10d26c24b52b56c40b26bd5aae06b8066ad531c8c9f956a790820192b52c71b0dd55a8e0cd90489e8b1ec43d781b5252e0fec7a250b98a9e08ac85c56a1849e26f2b4fc7270f015a7626c85670cf541ce3269072945b285c4108a2c9d9b0e441c78eccad371f6c02f805b0b3e19a42f8534586aa20d26f0cdd90d86378291bc033268a48da899c35322660e7ab4cc09d060949f61fc927cad2f49fc161953ea4ff1d5493f56958652090c9ef543787fe50da8e4c54123914176187905c9e0f07c47834ee587263b92b14c0992c5156c632495b089ef191c27b4a258c9a28929fec71b27f958963ab86b2a04708348114e7987f239e272bc0d31cad39063a98e409433133c50c4a1181be2842a2ec6492c490fde1fb945c938b03ec4e2465980a6196286cc05321b146ce191834e8a6b0c448d945338a6a20042995693871e51e2b48c30d10b622fc89150b98d8642e49eb568f897a00d4032568d913a2104031800504ed0d0e1a5834301995a2e0228074ad13100c1308380ad0f1f643bf8812ad0b045c886568382ea5a061b18382acff03b4883567da13a41e4886567b90260ca443c83ef021206fa845c58f022616cc845909cacf359d44098815089659de1919330aceb10bc21680ccace71564408567180e655e60b38198a7d71f849f5868727fa55e4aaf548ba916318c3098cc2acdf375c7528de502f23b72b22c749058e1bc2896cf771e4e39cc8968f3c9ca339446f996451c0559b60b485ed076e17aa5ddc5490c4a50425b4d55f2c752d565aa8bbb16d159ae0af83b497770efc5dd4b5587920f0c5aa56698f5e1ec4086566781ba027aacbc68b0d594c161aa9304909b034c4264b4fa522565a52dcb7518260eec5e243c18782296c5a74bb7976e2d92b32c7b50f5a0eca370c6e10f713b9e1888828978b2f14773566383f60712ae2c5a108c13fee3f195c484df09bc7fd56618c2e323a16ec2b305b9597e7948e7505b23d8aac1d583168552c63cc872e9eb323344d487f09eab166c2df499d8fbe267278bcf551e2e0b6c7294f21a9620b2278dcf611eee0b5c7394e65841a0fb2724ce491eb2399416c8f209c93392416a82db1cb1392672482d71e3558960d99624ac070c741664f8bac063e2ab2ec31d0591596e15983daacb33c9c73982db1eed595e101816e944300ec5105655846e0b3aa2ec35f0705375ea2e818502f6375ab29c203020605b2b28c2050389593e1af89d8ac9b03cc0ab564b8ac617c2b24c32705a1591e22e8508aab70ed41d8820902dd2f16aad861317893fee2028ffa876f158424d412f825e0d741db83aeac8b12a46fc4bc78c922f1ab20c5a302192f1e2d381b3178e54b6adc8640978f1924b13863d0a1606cc8164af195e254b465e41af835e18f25e2cbc5178e18245e54deb9bd63aa27fdcffb2c6e5902b21c7e12abe1ee2b20c127070555a601880649de355a4778563f876a58f608387b8ac771f8c4ce5639824e00aab1bc36106c600aaaafc3672abd2cae5958b430c0e2ccaaeec59f2c4d557e1b4802aa86b50d453d861718c150d6308860914fd263618c898ca82b0154a1a4a73aabe5054aee8cc694e329c453956358fc6168c1b487b8825319347f2802b025216faaddc167075d491e3db83b09dcf491c5ea4c139826306c61586071885304e609860d0c12305a6f5cee702f237aa941d2832b7558ce1b787b8a2a7454c1825631901e082c1d7562f81fe04043dc562d8eaa201ab15c3690761529610a94a4ac53193c92456278c9218ea5d8c35506a62ec2881c22f220558862b59620ac4b169c31e56238d121d5413286b2ac4311943038fbeac371f94a5951e78842) (ReplayFast.packedGroup 6 0x17cbeb806f16ea45cc7ff979d0e4a1b5c36782a10546125c65c844b178a084c0ca821726020bf43a488970a76534458783751abe0e4c6a9579dafae3684bec8dab0b5e36843d587bb0f7e1f045ba91731ffe32e46db8bc509725e72bebc10f0f761efc3e0821703322dd48b995790bc22f14beb8d331b420efc57384c11b555f5e3dd87bd0f4a5f6c39254c382ca1ef43d287bb0f7e1ea4a618da11b2e1c9435b97e12fae34a47b391731b36460c2f354c3afc25f8cbdf87bd0f4e1e943ff87bb0f7e1f043d482172fae26ec10d8b7522e60dd42f3918313161c9435b97e50896478ca6182951a42359c7b38d6aafcb59dc14c94c2afc75efc08787bb0f7e1f04bf0821715ce2dd48b983bf2af22f12bf0c7a50f761efc3d481952fc15f663dd87bf0f820a4cbec8d70afc317b48b957df8982131c6d357dd861609dabedc6cf10215f661ba8b74afaf00c401f8d2aafab456c03457d392825f4630d881d0c395f3e48088f6af9b045c5bf57cb8f7a1eec3e08ba5022e2c2abe4c1f52c995b6e3dd87c12db55efe3dd94b29b330364b474bb78f761f046cc4afb8f7a1f0457d8b8e93775eac4dd4b65976e2d945ea83bb18552b9e3dd87bf0f82319c5be811715cd522e14283b09b332e543dd87bf196e045c57f4b0f8f4e1fec3a387bf1aca35f46cc8da3161e1ca4a45579d877e319a640cb05022e331a595c11716092c3e3e087bb0f7e2dd43de8b2b049e33346408d0282cb05943dd87e9161e322c4108c78961f1fa410787bd0f76181c68187bb0e063432107c7bd0f761efc6668cd50e06319a0b2c20f0de61ef43dd87c102ca2c3cbd297c72f7e5e72be3c7bd0f761efcbd957c58f4a1ea410081fd0bd55e963de94d30c225e9455a97c38df62adabe0ccc10c2e2a52bdfd7af174a1bd45d757bd94b2093c55c57bb8f761efc3e08b8b1532044457b4aad8c12184455657b995ee045456957a5a9a61c0437b97a4af6f18243088ab0af67333466a86f519a15ebe3de87bb2f3a045456086f515715e963088abaaf4705b4012828e961f5eac3d387a50f52123c37386ed0bda179c196820b0aca033403884dc82cb083c37987a70f4a0594587848f050e1bb2587c7bb2f4a1fa4bd18b0f042e31344118d18af4b043c10796710f761fa4bd786f52f4a5ecc5fa57b5904a2f0abd9d7af0dea1eec58897af0dea1eec3e08baf00e6085c0b297af0dea5ec63d297b32f620cb41958812af631eecbd88d76af671bcc3dd82730d7a0ab41918da32f630eec62957af8f7a1eec3df87c1199a2e9408b97a916155eb64118c48af531eecaba57a7829a06620b2c6f3041e01cc50187e902c9534e3de87bf29a61bec3808cc8a9a71ef43df8ccb99961bdc6674a038f4a1ea424585e70aae137a0b2c20f2f561ef43dd87bf0f8205946668ba5022e52945854165841e5eac0b28a03091e5ea2501c0732f561bcc3d387a50f761ea42f384df0aae5294a6997a682cb083cbd58a0302c95eae3d287a900b6017c2f6416582ca158cbd4c7bb294a5e9ea2197a58f761efc3e097a30dea335408b8baeaf471eec3df87c119a2045c5d4416580e61bcc3d287a90bda137c0b2967ea8872c3c37a8b10940701cc10786f30f4e1e943d49443091e56cc92c85e6841f1bcc3de87a70f4a1eec3df87c10fd22e5465b8ceb1406045408b8aa715fe5e8c039820f19e61bd467797a5294a123426f967f0dcd5e963d387a5050e1dfc37457a38f761ef46758c6d0e0633ca57dc11715f55e8654f870115495e7e08a8ac0af3b1eec3e08abd022a2ea25c8c5650bcd2bf63df87c115fa2e4408b8cb0ad6b00fcb5a49f78f761efc7f38cf293971efc3e08af9171a045c65649bb8f7e1f044fb89bb022e272a1efc35505660f7abcdd3a12cee4f1abcccf411dc20e5c7c743e9840207ecab742eb87d2143c1755797841a19d2912c7bf080e489222ec45d0c6a1442bcad62f005549d61ff842b24e95e4e212844aa8eb499ca3a863a9c6b1d7c71a57918ee61b9abc7c71b05555e3602480a2af132ac440d9788af171dcc9e35789a9222acabc3c81b15615e16072821e96d32da401556778aca59dabc1c7db0ce62052732c2071cc95e063ec87730dd15dfe2cf96469d8b1bf4762577d81ae1e4cb97573fae7e449a583c701160d5dee3f181670bd95de63df8645100d5dde400880506015bc632696f0accf010cb3357758b2e4a4a9b7c59126dd5dce3aa82c307de0fac3da810913ba1d32bb8c8250af1462616d80d321fe22ec8c4576f8eae1ad2bb6c38f2ecd5dae194967eaecb5d9480b57698ea256022fcccef157a17e46685767862e09eabb2c4010895491e3d79246a1b71afc18b90daaec743a48775761a0e20b2c1fb871704e13d5e2a78f56a81700d4228851928165d7e0688066aebb1e042b28814aeb70ca416857598aaa127ababc289054d5d56b3a8814aea7192c2e0575188ce1a82ba7c6970e9d5d360128140ae9700bc041574981ee055aba3c24305915d1631181beae870b5c1848338ae83090c838573fa2520ce2b9ec4530a8e11f2b9dc02f00c92a0e40d8a82ae73041c0ba5737810229121eec35907b92c5658a910d16415cd610381bca5df08b416a92eeae673844705918b1c1d5cc670a8e071c1238344758e0eae5f0c2419f4e299c520e3c717572d91fe2142b95c7590d59))) (q (ReplayFast.packedGroup 6 0xe3c14a8d7894971eec3df8215043630ac08b8ade93971e44bd597c502ca274400b8a4f021e1eec21f83bb1496272c0118117042a0394abc8ad694bb032c0638db51b1a1e3452f4a4f8f761f04ada4023865e478c06685630045292e6c684411b49272e0bb83750f22083c00b89d10f4a1eac3dd87bf0f8230ac5b283bb213e059c14a829b13951e4600b87bb0f7e1f043c8420f802e1eec3df87c1041e1e4665b8bb71729083e4e8801702ca043c3dd87c1041e292c52787912b6636d46c697ab03321e4c0b382af055a2ebc68c8bf528c22dd4bd84791949e005c4e887bd0f761efc3e08a4d0f22362c6938031030a296455c8a990dea5ebc7b3848f1b11293e0b28db500e6005c4e88165149a1e4c6c64a4d8f761efc3e08baf2f3e3352525c1651b79083e4e8801702ca36f43de87bb041e36d46c6879319164f4468b4a478992369a4ddc0e5264105ee25e8daa802f05ec00b881f0f8226ea518c7bd0f761c946da8d8d01b62bea4e5cd212fc234845e58d5282f705ec00b810f077e0f2440d89cb185e59c45e049cb90360f2400b87bd1396311c3828c189397206c1e480171462272c6174a3187920efc5e049cb949e05ea4e4c4b11acd05ee00b87c102f60f2c1e689bb90362dba364c2730d9105ee3e0817b103e292a0bdc3c9103629da00bc9d102ca26ec0bd8017179e1ffc22581ff085a291c4e48a3104322b543af89ca948f0f141df87c1149a295c52885711b6928c63df87c114620f2c5658b5094631efc3e08a4714ba045c5184bcf8ffe27444ea4b919b7e158c5c84b7789f21d1a527c7a50f56427c0b28b771b79005e0bd89d102ca1e943d48a4f032a17ac00b85ec949f27445278165087e36d46c68d3101b63a0c5c7d12920b92dde3de87bb05121c9200bc21b0ffe112c0ff805f0ac24e7400b8a5e80471e943d485e6802f008c3af821b0ffe112c0ff87bd0f82005c5bb827100422e3a5bbc75f04361ffc22581ff16ee450456a4017843607fc00b8b8f885a2b52011c7fb0ebe1e9c3a4821704361ffc22581ff0ffa1e9417e8301009602745bb8ad51022008cb4d90270a612dde3ff842d08952bf692585ea95ab1e945eb80cc949f05ec3ff89d1089605945274a5faf56464c6df4a4f843610b44e54a038de21c924e5c7a50f5236fc40785eb0bce21662b1916e82f726ec3ff89d1089607fc0b28db51b1a280c06d81650f7a1e943d587bb0e4a1adc4e5817b07160a246bc83b5061609ec0b790d1003220ec42c8e831a6105ee0b287c102e635640bd8a5f149d272e06d81650f7e1f0410b89cb15f62b545c9857116ed2bee35b87a50f560e2c1448d79076a0c2c13d819521a234c441d8e82940727440b28dbd0f7a1e943d587bf14060f2cbd0821715aa2bec14483b5032a0ab257dcafd29a61bdc57d4a038f7a1f049108b8e9377280c10b821b0ffe274422581ff087e05946da8d8d13762f3c06d87a50f5201cc6988e83108622fc82e8dbf065e478c066848b0bcd2f3e5018217103a272a501c9d11b622f3c1df8a0318fd2f3e5e78db182ca27443ff844b087e1f040bd818507960f146ac8d3101ca36c42158b529b63128c3d287a91b62179c269848f268236f26d8c05b1b1a36d43e091e30bc236fc6d7878d20ba2d7445d83a721d638ec6bc4bcf8f8227da501c7ff13ab10ac22549d182ca27545e78a0313a1360637b8aba98ff206c5334c1b8abe18ea5e5ce8301e62df6862815895cf12c46d84a0386ea36f46da8d6d14060a74698818501b21324741883b21a22b9c1df8dbd053a03ac3de82911af245446c0831d28620d3c63f84472eda3692573c10f0f762b9c54282172af2306c1dd8bca94070dd46b68db5053a5f14bd580eb1406282c8a48da51af20e3cbd58d3114060364741914b1076489c6c049d193aa05945be89d0a6831ef43e08ba1a6822e8437d8ba296fb1fac6de49d182ca27545e787bb0f822ebc3dd87bd0f822e944e887a50f5236f46da87850e061bd46df8b7d175259dca824acb82262b2a5e7cbcf13aa1f043dd8b950f7a2e3c0b28dbd24431c045c94bcf8f761efc5e78cb7176f04545db9396979f27540b287bd07962f3cbd08dbc979f0f241ba81650f7e2b545e78447103630ba5e7c7a50f560ec41488d6c976f1eec5538217176d2b561df83c9179e2ee408b821715a9297e1df8a5e93ab0594151829f053248824e4c7bf0f8227544d98115139148860758db51af234c46b6818501b2449c1ba883b107a4344448969304a2369416984472441592eb258810afcb122c2f65397a72e3392bf1c63920395f8606c80d71b155e76079815884f308ac13c5397904a30c2290c521272e1a9a587c79f06ed05960b290bf161e0454bce86092f0d5e763dd979d2fb7208456057d980d25f5e8ad96baaf3b1eec55954c38a4e038c2a98582a487036c19c4b0f8f761f049218b9f0c222c3a85fc7bf0f7652da6afc67f178b42fc3504b0f8f821eec52c89f79036295a0b2d7bf042e26ec10d87ff02ca032c1a29675089505960b28073161e043cbdf82170332086c4dd81fd019a1e943d489f70ce2179a5bac073043606640fe87ff14064524066832b08952c3e0b297bf042e26ec58789f793ee206c5db4b0f821e01cc10d81990f4a1784245975482cb5efc0b287fd0f7a1e9c3d587ff0f761efc3fd87c12986) (q (ReplayFast.packedGroup 6 0x38547078e0d1c3a036c11790bcb0571594c0e8e20b053039402c916f019a381c100951cb04f036403358239c3e48ee70b844f2f76608c71286bb25d61e1448489772476384ac11c0e52f761504c11847d08f61afc2e685c71c1a381c710832d03fa15949d7582381ca5eec02c8541120e242487590372176248cc1398291c22608cc12582981ca016419196771416384c066916f1c4238540fd8e0725f20e448dd5827a1d6248c48490bb120e254cbdd85410aca38842e38677304a384414e8e0b052e383435f822b04ee02dc7b4582581b61e4c2bc58238cee388410080cd060e0ca41968e0f1c1a08bc35f8276afcf5f14bf3582185aa0cf2b97c4412e5d607e35d8e17183212a497595190e114d1e35d8729268e60762e38e1eb033058c1d9542d80f650b2c06c2a11c4660341508e230f0e1b0c2a78e1f1c261fbc386897312024344c0c581b8d86153c87590ff303311f4c0bc01327ad6056bf68e233022604e1508dc2b023036c18c980f89623d5ac06c4b31c3d602e2a09809ad823872c03c63920a5600605486bd21de228447998030e52600470d58058f0e1af418582290016004c002822f1c1e0c9c16582d105a60f9c19e8e09117643ac41f92eb00ce38646e198051c4215440f9905eb00b017c2b0820d01ca4c02c01c7870d7a0c2c3b4505f8616015481a885b282642bc114822f12aa382c1698e0f0ed60bb496f90710e4e0f8c82f53038d7a4864981580183da24942b393112ff7156c02f86bd2602383c87790d11076385c92a8fff1b8524963c386bd017207b41858e1d2fda386402f855b08ae2494bff8e152ff64c0470790ef1142249c479915f0ed6144c393850aafff07e40f88e210c723822492c4570ab61e1c80485110a261c9c2ba91d112aa2492bfdc33304e65feabfec8f30edd5fee07286f305594866000800b24311b6635b82010ac2017c37186cf1c1a388c185877f24b2033470e80e51b861324bf88e1b0db25feabf8c07d0a7e214a36cc6cf1c4638740728dc309921b8c70686b7040234dc4078e150db2381c1cb8e172ece430c92a46d98912123c36c86b700be5fc41c5976721a220ec035806702ee00b40b781072c855fee2b0820100be1dfc06680e51b861b8c70690290bc2381cbfccee51c255fde05481f51c0e1784b2b8177032a5fd60358dc2afe703946e157f182ea4ecc0829228afcf5f9c6e157ef8af219dc70f57edafda41743c6830f0d761504bf789890edd5fbe3c686bb095e25d440f870cafdb1aec187878d0a8222dcbf5c9110edd5fa6708830f0f1a150406d84b12fce388cbf491459212210c8a292eaafd31aec4aa876eafcf0c3c06d84b11eae38343c68541052a382c01980671086211445f89272ee20cfabe2c29b0542383470590b92f7712b470f57b184125ec40b680191c3e12b425a84b31c3a370ca358e22af635eac0ca8dc2af5f370cbd5c4b51c3d5e864078e24af3f4f5c70c57918aaa161ab92c7850f0e38747088321132d3166072819500ea007470f92af2f223164b92849a98b3385c24b85550a663ac470e84b918b15e4670f92c52e4b524453957038d86113c2a78482adeb01d426982a6a5474a8c82443e187c2101c83856f38a8a03643c691fd00d55666acc8df309623efaaccc4a5095637fa539ca73286b50d4acc86190c262a42760c5970bd5309e3088617197d177e6248c3b0c12309a2ecc5d90bbe428a716d461055d389e71382d905aa38b2713ce2705ae3b02b6dd6f32de929965328a68ad3717943dc44098812201ab45d55f256106be32481ae9d5b4c647564eb1ad163ac428c8e1cad17146c28a8e1aa34f03648d39488abd7006c04e511b81a2446aa82c0490291522628a9702a6070c64429513181b2131c2bc913100c9444e88985749d9b052468e4af3862a4c0a0dcc1b929052b3e7668ee8946b28d45798115159d2f865ab8b19049e2f82a22c109037950de074968aa86316bc2538a7aa7a306848445397a54e10040a2534189763f12913c5972a6d0d6e3e4835aa4430a2415651598102045c0e851418b1a17dc2d950cb8b1e044c2d9509f8eb250da7fcc781102118a627495eb0c513a3e16c82d71d1d3d7e3ad8ff89cdb1ec43da86e69c771a0c0cfc5912a2d06760ce819f219536c63da86b09b4b3d7c7364d538f62522260cce0b0d3e385a5e7c7e10ddb0a243768bcb8f6a0ec25dbc3f507dd2e4646e904896eb267c8ac8e4696a31f64347979095f7167c3214ae78052009c1b74ad58eae1ab2565c59109d257f44bf872c94f3192ca22962494bf009c2d292672e6a18ea52ec2c307f239e4527c30301c202724e8c68d04ba58924e5c669233d1e4638d9028841f207440d8be4830b34cc5738db6804719c4b3a401782ca1eec3e089d1002e1e440118a4d041e29640c28db50ffe5f1469880e52e4a272c225420f802e008c4e88165041e1e42525c821156528c6559856f1519272e3d287a91461083e4e58a4d0f4a1ffc3d4820f089607fc10c8db514633634bd58a5d0f1a2e4406649cb8f765eec08a81171471083e52688230f761efc53c81151855008e3c8820f002e27440b2810f0f761efc527802319aa045c588821718a65b6cb388a30804705944e88017041e1e4452783750f561ffc3dd8db51b1a5f14bd58d6d0f1a36fc4e58a4b0046112c9508da51786) (ReplayFast.packedGroup 6 0x131433b8579124625d43878293183115de26985770cad60be2618e16ad9b1144b6658298b9a060c0ad5199861207b410081ff03f607f47108e151c12381c22083d907224be420a88ed10de38fa8c9c56301ca01649ce83291c2a03348b7831703da08040fd8e071c420e5c97c8e3f10e623c485d94391c16384c14e947b1c2138fe71f8e1e98b30a847058e132d2643fc45d889d11de40dc1518e1108820e3c18b8e951c4a31647078329232603240fd81fd3052613c70451938652039402c976b1c3a60b40664c598542382c16a83390152106a32bc0e500b207fc32b8e191d2a464c712465780b203949ce8e0f0542382c1518e11062208ac13981ff28d609d444c90f125da1c9c8cc8e250e52386c81490530b3e170c96286b708ae3164703986d1c12601c2f44577b056156c2aa85610a7a016407281ff23323894c1783190542382c115827300aa386c03e8e211c3a0ccc06d878d1c2e4c64a3582751132228487f8913124e43b44f586570aed61ce35f86bd1c324664712546b9c160e2c0728e0d00aa384c1c98e07249a45d40ca82a71c120064078817300ea5bd4a3580790b86128c70b8e191c3a01042a0844f243a0052c38c0db1c3a02ac067805921de09ec13b8e0f0456382c709838f07263854703939d22fe1554712980d1c314dde1928e0f00f60c7c708832d1c4a014c18380db0a8a1e349bb53f787b206aa007c1f500a60e5c9fb90ed21fa43fc007827ca7ef002400593f6b0df0c1c18f83211c1a3854117839730db09f443893bca7c71e349f1586b9c4a032c06085450a9e387470c848f0b0d26362a5898cb0d3381cc33c3a71c295fcebf9822d048e1b8c70c86d11c46033c01984b700ce20f407588911c220b5460c8252b0cb203c710563d874e05d4082963cb0c708b41888276b0c3430c033585f82da381ac2ec30905aa5cfc8c79114b0b75fa46e157c58b86174cbe2585983ee07cc7038e09249a615ec058dc2a5670cac69b802502124acc3dc963b0fbe0a3a959c0f1004e00940a685c30656017436d828f0716384cc2b8159206e2104bfa880f25655fd61028563093603342518071019e5fd2c2bce070306387ac2ac90110d6614c1c583a71c0e384c0bf815ab0a73fac7f18e190d6e1b442409851896e388ac27d3bd1c0d6136265891f2622150c33b9824b093178471058438f1a0cf276cced91c254e4639382d0a3930e4c709515b8022004c0ab887104ed2be64838909206e42ec0ab800f04ed039e02c80e7019911567108167075624040bb9311042a12c470f86770b8e2be48e493db08f6250422a93910c35438e25b847d22b601aa5e5c07b062643b21d5c16300b605dc1c5853d032a370c70f984d075638642a798491c4a383419680cc8757016c0b3819517963874c268dc3015a14f40b1817707160eac24f9723099e386c70b8e230a96438c0668e2510760cb419490d11c1a454470743ab80b6059c0ca8bcb1c3a387c6e180ad02c605dc1c598431c4a152c2a88e1b1c420eac92c828d1c19610e35b976b0dc61b3c7078e0d1c464ed42659842979702b405c85410a7e150c2a28e191c36388471297232cee1b6470843ab84e6059cc288e192e4640a4c2787e1099e385c37483ab179561462b3816302ee0e2c02d93113092387ac27c1670a7a058c02d9723309a1dfc066514f86160c44708914f1c1d61360b3984b815a02e498880eb0a8214fc2a185451c22386470d8e211c4a1b64b915849815a02ec29e84b50a9e389406683291c1e08bcc23c2753087430c03543ab82ce0e2c70f83a707460eacc218e0cb08b115c800584380b605dc05680bb0a7a34dc0ca8dc3006a1304032883b21a2454413d8e0f0d6e4e74abd93110a823862c20c063307f00d470b583d8316387ac1dc4411c2560e63c697a0b06f0e9c7065835841605bac19c80f1c2960b6115830b01b615942af8e211c3601f42a080572f7660b448490eb217643b413a81f703e60e2c703924d1c1160b6229982d08fa1afc711580baf76384406d803300ce20ec48097e91c4a15942af8e211c366074b5d580980664982be2c1751c0d54768f1951cad831534c058e20a1d343a470681832d825f1405d9424ad83241c4859037108a05640ad8003015207d40fb80631c2a38846e1832b05365b0471197e7b0463872be2d0e91c1a060cbe28dc301ae12d4893883b10d605640ad8011017211eabe2c183284a02e42a7854d02b638947108873065a602c4788e1528f7110420d5425a7b6385a874c18306160e4ca12822b28723894a3d889d1142434481b890b107605640ad8011000602a40fa81f708f6018c70a8e212f76370c19798089d2b1d7cbe28e951c0e0a8c70890e902ee384cc159425861e153c361839304f622744509037121650940ac50e99c2e113c874946b2fce3872874ce172f8a011c70590e9305560c639392ed1c1d43a6b8186c3121242ec9ec4e959c4a5f140ca8e1730623874150946b1c160064151829b22ea38447068e9507165c0c8749438b06360bc7128e17089e5f9abe2c5c3275e381cbe2844f1c2d5f160fe819502de0064a3597c51c3960be1518e10b05b114c2a396bb08fa42f471286c330570a6c70650bd8b8660ac9d78e0703fa42f29d7c5cd1c3d42f6072819502de595c0b993af003238241c58323065e0ca4196946b1c22))))) (q (q (q (ReplayFast.packedGroup 6 0x386486c81571c4a31644c756c183fe3852a25c1ed041208141068e0725f2512c710551990765464a8ec33b1b85436e18790daaa3354647118299052a384470580d7224d5466a8c8e110522382c01990e8aa33035ca1cd82f00d54f8619d8dc327c20a4414a8e111c4650e4a3dc83b28d7495470b5439a7c20a447088e13071607b482181ff1c2a0c34a3d53e18676370c705803327c2384414c8e2321d220ec1c5886b21a707f40fd8e0721a638229f0c33b1b8600cc1c581ed01ae018c41d904303fe3854709927381ae1104186973f082a0b4c16a8e0f07aa0b1a926c2951c1548ee2a19134a3a300cc7055199840e20528cac953120d464e0fe9316a2ab174c24050d983fe0cec86c807903f6382286ccdc321b2448e0bf8e12a1b3370c70a831b03f608047048e210aa2448c0198e0b0522436406b8e10a2470804710855103f64be418d805303da42b406b8e110532388c70989ff206e442e42090e9b05e01a286dc787067d436607b807903da2a0486c50bd8b92387a825c05f019a4c04183832b0642383c7068e1100f608bcc39827701ae4f84450980111e613248e88e1d0e525fec70d4fdf863214f43b74e958d7612dcbea84809c7f036489a4c59847a383c11a8e0b0042316437197f32a3a386262cc5c3005230649d78e189833158c25049f1841205d248cc0ab060e03bc8a489970ab2154c70c8e251c361aec14b8dc30522602470547678522382a384c0eb22dd147e2a080330992609c4228927108625dc41d8911120203644f88e250f0a1aec97585750e1244e4227851f123225ec3b3876f062a49ca4f8c54100661324c138845124e03642b28e210f1e4552474c56705360a6414a86d11b86384c7088e0b006623a470c84b1304e20ec4219101208622fcc0588d59b86398c708832d0f021c9c9768e0f1fc60e2c46a8e07074e3854220830d082e0ce41ea82d3058d235670888d51c3d23a601986d10ace216470b8727097a609c41d910111ea4bb4707925f1c363ac446dc53f08a213ba452c2991c21216619685630f01195e2698e228aef0a5c14d8e112fda388a19dc33b1c3d12ce1c88e068677195c1498e0b1c2e0cec70c88a50aee388cc118e1d1c260a5c2598e1500b2216470381fd032a05b40b98105070a1fccbb283c090b30e4442c48d58b9a43a2452c657050a0cec70c85771c460a4cc118e1d052e384402c8e17089e229470381fd303d229632b82931c16385c19d8e190aee388c02c98231c3a12cc70a838b1c26387c42cc1f50b9a60a487488751c22242c18f96c724b2388219dc65706760a5c708433b81ca15dc711865711aa216471284b31c2a1e1c452983b067522967118e250f0e0c3470b853d0ac215542ad8e211c3a386c2998eb103f212ec03e89f127c50cee32b82931c1612cc70a830d03fa039402c80cd2d7a0a14707924d05aa08b4704833b114a0ad242cc32d10b123562bb8e230cae016407288d51c4208042b080cd065a38948a48e110f0e0c1cb5e8e0f1c0e12cc70a829318b2384c70588d708820b5445d833a91ab195c2598e151c0e07d446d8e2506360a5c62c8e131c2223541c8844111d1236e60c887311b6316632b84b31c2a15dc71182971c2638441c884411c3e060c82c4c198cae12cc70a80e500b20cb42b180cd03f64be471f8a818722384a32bc6571c3d1c2e3c994888caf1c2c70685771c46039402c8e17097e306470e85591502386422786571c1e4e741948e1524b245bc7108e070a9a0e5c86d46579c1a15dc7118a811c321afc3858c191c3a156470b84bf01ca016462c80c7065e0c8c70a8e110cae3a548778e071142242ca4085c302e6595c1c58e09044a10fc8854e95872e4544450890b0b9a5202540cc191c3a13445404c599c1a156462c967e98331c2c70685771c46039402c923b1c32158c8c98e0f1832033462cd16f03fe07ec7038e151c120e5c44d4c198e1638342bb8e23065e0c8c70a8e1101b61e4c709838f2246412c8a84a818e16158c2bb80e51502381c0ca916f26420c8c1534a818e1615dc7118e17097e039462c932100ea306400e93c92b5e2a040c18e1298b3383438591931c1e158c0bb86571c2638448ca83231c1207ec073470b8aee388c7068e250d7a0c6470b870b1c3e12fc62c829d1c22384c3f7870d12e64344488976d04ee61c470a98050e4e600a385ce170aee388c70686bd0f0e384414e8e131c1630649ec88a112f2387c25f87ef0e1531667058c192e41195e117830b0aee388c072805902ee06547038e130726466413a80cd113a0cbc46c8e15088241622bbc5771c32195c62c8e148aef60ac07284d30542382c13985771c2a0a8c7098e11071e5a4c220889d206e23647ef8e2528de0074b7a81951c0e3a5470f4fdf81ca134c1508e0b0aee3854709969321fe22ec1518e1108824174bc88e1c9d2b384c70a814d030607d41d783d11fbe056a62cc29b18b2383232bce1f096607fc15182a11c1a382c115946b1c220c2ca1c88a112163a54712832f2d8242f4a1244b39c260cac0ff80e500b20a5c14d8e111c46195c0668e1909661564bf344b380b23894c1186bb0f0e387492c85531c42387c70d87ef0966171cb5d95190e19607eb3f8e250f0e607a32bc05901ca07fc19580cd0aaa38742b18e250f0a1584710853d052e384406d8e1f0fde) (q (ReplayFast.packedGroup 6 0xc44712801f0966033405a8dc30aee03a470e40b5803e12cc06680cf1a6e041c0828025051e0c44712854f00ae1adc0818e0900f202c4c3d80b50dc320bc85684b7006661c205ac01f096603340f98e2126224cc4bf440b1804a34dc18380b116ea389448c828f016a381c0828107062102d63708e19016e03c405a833b1b86448c9d78156a27f4ebc0ae40b5860e007c25980b516ea389401280b112320a3c3ba80cd0da2388c35b86e11c3202ec43a890b262212bc9d7848092330da41c58b751c4a1b8470c80b5016202dc05580f11a6e24647088309061a383c70a8741074e0ea43dc8e071c26042c704951d02fe055489f903700662104871ce0b00d60a54c28491989660a4414b82991c16370c7119829123238725bac6e11c3202c405d80ab060e00943af831b061e38547088b751c36114c95983a71c0e384c14b82991b86388c0bf86bb21c54ace70c828f05221adcbb282991c16370cc048e2296eb0c3c70886e1016a02c4183802516ea0a3c14c8b5096eb02d418a8e0f0e8a0c3c708831b1c2a02c40558d3707160da41d383a90f72381c709810b1c120a4414b8e0b1b8600cc0bf913e8dc302d40588d370dc2386c8c08e2506362dd470a5181804e00944c786e30e7e0da49ef4b75803e1b8470d855b061e282c70846e1816202dc05580f10dc20e2c1b4952f1c2a0e9c5ba8e071c264acc7128315061e383c70893291c160a5c6e1817f006646040aa52b39c0e009c3718c190b464acc086552f86d202d405880271a6e0c6c1898e251c1e1b8c3a093dfac7630625bad51d060e007c2598b751c3a15548e8d31101992dd605b86e101620e9c703838b01e2384c0bf8155206e21041fb83a906d2138c1838027003e2dd471286e318325fd482d85a30bd52dd605a80b1003200943af8315061e1c5c7078e110586608c13891d08dc302c4183802509660a3c4c786d71c4a388c18d830f1c2a3844b92899705220a5c70e8e0b1b86132401991a71c2d02d6058830701e2007c25980b51c4a0c6c18a830f1c2a383c70892d120de0f9c1ea82e51c12382c14c8349052e388c0668dc3123200cc70e84c90a3e609c70c883b0ac2156c43d8e211c8e386a36dcb7502b902d6058830701e2009405a85590ac615942af8e1d1c32388470d86db051e0e2cbdd86e11c0e174c8dd8b75a0725aea370c02501620c1c36d828f1a6e040c08383ad074e3854b4a982a8db71df405ac0b1060e007c01284b3019a02d41688e0f061238443c097f30ecd02d6183801f0162009c00c8d3706da02d43c083118db61b8205ac027003e00641b683d501620c1c0788025020e169c0858e070a22382470d80b50d6e1b8c70c831116ea6192188d3dd20de0fca05ac28f08664f7ca9740b1803e383418b830b1c2a38445058e0d063238942af8e1b0ac6386422985651c420c44707830b1c220c5c70a80b501620c1c07880250ef20b2c16882e507aa0f9c7058e090456391c43f882d006654728a7c3191c4a12cc2ac914eb107202c3a087b8b10320443d68746a67f157c39f933eb0f761fc70f494f894619dc2a190d3124e255c2b998250a26388c80486231c2e61e432f465d9b86131c33b90d300d6150c869883b108a253c493865d0ae561e602f84a30cee434c0fb81f303f2381c7048e15020661fcb478845124e5f9c22b855b14163844c3c85c330f561fe0c58e12b0f719dc2a190d32d1e20ec422894f124e26bc32ec5132012188c32e5879896612840b786cf02ee5bcc712560780a2017c33b854321a612cc69b90ed12ba20fc48f968f135e5f9c0bb93170a26115c2ad90090c46581c2e184a130f205cc36580190b4e590ac3cc0510cee434c25990ed2c0e20fc2e4968f1c0e05dc0b74fdf8d7a0c6413b88a111e63f7ac3bc4cf23854ece07785869f171a4c35b875f005200942598d3721a661dc703817502da4ecc24b87df091e05dc121902b21463e2c7078e0b1c1a0a8c6e1987b30c561de35b987705063832c3bd877004212ccc3c807b00fa383c70d831d0ab661f607580ccb0f7434441d9126b0f30c642a290d3045240d2c3bc02103ee07d47108e150ac2282ac1bc05300aa60dc70358758a8a153c70e9873932e3862c38ce0b30db0a54711582989660a647119829309f03ac8a4582b8626383ac14c5630a3e3862c11d0d300ca1324c0fc2991c45602e2a2831b21d960067078e15107643448f9d1f31c255fee36196f4afcf434c2b38e1b1d6214fc2b940e78646039a883c323220d5f563af84770dd6383435b833b1b86384c25a854f03165f549ec8f00afab2284868890b107611f40038068aecb0a8c14b86eaae43388c28f8e0aad835b04b7ac2991c195b061518dc321a612cc3618e250aca0c8c4078e15019a546618b805b1db3381c0fa8ed8a8f301ec16a90aea32742ec9da510b898e387a869c0d92a391bbe25291dc89675474b6084b303fa381a259d193096638341cb86ef21a53c0614f8e0a8ddf21cc85d84b31c1a0e5c7808e2303da1bbca3c80d71c160a7c7084f01896638340fe81fb03fe381c7048e15072e464c8698f01206e0014885544ba18a01aa9f0c24305a14be634787430dd112ce259833b03fa48ee98b8dc298b3132491d44b3aa3221ac62c8e131c2a07f425990d2a1b3035ca8e4c59aa3221ac9f081ed04120814a258e0725f2) (ReplayFast.packedGroup 6 0x7cc31280bd12a619923a0c01f09660e6406680cf072a385405a8e0d00aa040c7048079020e041405880f1004e009469b880b101e1ee471081f3082a386c2a48625017a21744408953122e391c33283d50b861d041688e0f285a1adc3c047418e4e1a3c2798c1908a6386220ac73f267d0e6605a8e0d0e820e64707853d00aa040c70480790162246470c85610ab6158c7108e1b1c4a07cc312872910ba245c20a491999b2387405a8e0d0e820e64707853d00aa040c70480790162246471285650abe388470d81f30c4a02f44a990dc923308bc29e81031c1202c49eb86c3114250b448581f312323884229855d1c3533663a083991c1e14f406183951c2a02d470681031c1202c42aa917f0aae38647128e210d8607cca164741872a385405a8e0d0206382408390d30836387471285550aae154c70c8e210c86386c36186250676370c06b8e111c3e171cbea8cd902c239821ccc53d016a38340818e0901620e640f98e210aca15842ab833b1c4a386470e8dc30d865eec41443998a7a02d470680550206382403c80b1017a216c876885d110242ec8758917073238943a0855b0aa6386470e86c3302e246629e97bb08f91d060818e0900f202c429e80b51c1a015405e888110ba245c1cc8e2521da43ac06183951c2a03c400c80251c361d0416883d51c8e38842b085571c3238743618453227211f46e184a32f62057c03a47419c36389429e80790162015442e891721da43ac42d89550e4e10543128e210ac2155c70c8e1d0d86114c3b5847d0ada13ba20ac53d09e6114470b43998a7a03c401285630aca157c70c8e211c361894723845312310e5605a8e0d00aa040c7048079020a02c40788025081607c420a841b223a22041ca853d0ac615942af885d1c32388470d89170c4a391c22983d91ed213ca1cad11d1102105420d81031c12102c05a8e0d020e04140128d37072a1adc9148e19075a0e6470743ad83e202c40788027045e0f64a1690ef0356151c44c86231c3643c4288872705750e663b983ac872b447444084150836040c70481f1081602d47068107020a03c40138025230a4d1c1ca8e1b25660eb48138e0f0c464fda1cac027082a4d1c20d81031c1207c405a8e0d00aa04140839185223a23bc440840b01e2009469b8741075a383c40483d9219a3c1c3dc81ab07320e5433e8627130e22240e8474180aa34dc39388090f721d048815347882a106c0818e0900f202c40f880b51c1a01540138105020e461442e8917223a220420580f1004a34dc71093471c36189472383d91c1e0eb43a087270f7213cc2298e190bca30629a3ce0925664cfe288850b0c8e18f2959c0550e4e1d0c881d1031c1d461669b91851c4215342a48e191c36485660c933f2d35461669b91951c3246142a38e1aa32b178460c511d882a106c0818e0903e202d4706805500f2041c08280b1003e12cc69b80bd0a7a033488e8e21232a150429f8e191c3617849149722a32b10540818e0903e201e405880b51c1a015420d80bd003e12cc29e91d0a30b1e04891c73f10121ee288ec5432621106e00f84b3019e434c06685591c3910560818e09016a383400f84b31c4a105406790d3019a38742aa85570aa638647108e1b0c4a607420d4f698e4e0eb4707441ba68646544d244159c4a040c70481f1016a383402a80790162106c45480bd21da254c87584150b863da470c86c32e36120a7b4c5c3020638240f88027003e12cc2f08e211c3e26947b486230c4a387470d9215295a402220ac1031c1201e405881f1016a383402a88a910ba245c42d8955004e447471084150d861af470c8e232e4661dc70d8e1d0c4a27ac70b441581625c5c3938414a23b02d470681031c1201e40f888a9004e481c70c86c316eb51a470948a9820a040c2a8854f0a96388470c8e1b20b65c8a20dc7d9083510560818e0903e2102c05a8e0d00aa041405880250829106e35b8e25020638240f8840b016a383402a8107020a02c40128d370f721a3c20ac3ad1c1e08bc1ec841505761ca470d942d020a040c013801f096614f42a885450a9e142c7108e1d1c3252b482d91c2882b01e405880f1115243c4440911d0356153c2a586231c32414c70d43ad85a24f7416540b5816a0e9c1d6801f0966105406790d3019a38742ac8557103110565ba8e1900ae040c70480b5074e38540f88e13020a041c69b83ad0f720e2c03c80b1083638948918e1d0a82216c47884150882384414882972f76382c6e18033226910560f880b1004a461420a8e0f07aa1d04bad51238206382405a838b074e38545ba8e1908363894330c01f096659fa20dc05703e201e4058801f0966153c42d80bd11e2254c41791d11c3a153c0f880b10aa6155c70d8e210c4a106c4128660905f153c2bb8dc32fd212c414c882f0d76388a5bac0b5074e04140838d37075a1ee40b480270dba30642508561103102d60838105004a34dc14780b51c321b8636e86e50f7102d669b8107020a009414783111c4a1adc0818e09016211dc05a833b1b862dd437081f31c4215742ab8e1b1c3a4accbf44b758a9e03c401290d301ae387470885530aae0a6470d8e211c46114c31284b708fa4d1c4818e0f10fa244c723891989e60f549c846e19a6e0c4419d8dc31c4a153c02b86b700f261ec37040b59a6e041c0828025051e))) (q (ReplayFast.packedGroup 6 0x381c078876a8ee3015470380f103ea1dae0aa84eb867648ea1d6c0551c0e014c05880f1004e13ac191831f06420c747128e0d1c2a383c0fa807b075a43b48698e1d0ed6133c71186bd276a42ec26888731b864c5c91f476b8932126c2e186b727621b6643893b489d7007c259987c883b015470380f1004e34dc0fb81ef1c42382419d925b0212370c37084a10936170c251931716fa01aa0b0c4b302c2384420e8e0d09d6613a32cc53f1c4a386c37191810f01195e02a8a811c0d13ae0b08e11083a383418f80551c0e07d403d80530162009429e85610ab6158c05e885b1c42386c71288ef12aa1ca49df838b0ee21adc147441d80aa381c0fa807b00a602c41cb84eb0a7a15842b180bd1c42389447793be82c3015470381f500a602c4078802702c238341cb841d0a7a15842b193491c421964712416182c23824085810900aa381c0fa8053004a34dc3708657019614f42b08563051e4d247108e250716196647893be8caf34dc0b08e090212042c37086571c3601ec0138025094222042e1854b0cb238941c5898e8caf0584704810b0212015470380271a6e156c32b8e0d0dc212842e18a810cb3015470381f5016203c489293b08caf156c275c0551c0e07d405880f1004e0e5c20ec3ad11da10721d6c86f21fe05748d793b482c3015470381f508160ac4078819b02c206ac3118657075a13ac70d90530e4e5cc2275c0f100aa381c0fa8161035602c403d86230cae0eb470683970cb2388411780270db212842e190fd277a13ac88746d98d6e263436c8e248caf15842ad8e210c4a386a1d6c07b0162015470381f500a60ac40cd83ad017a40dc9a48955004e009432b8e2511021adc36e86d725fe388c70d87870e521daa440c0551c0e07d405880f1004e12842e18a8121f9195e19686e302050eb602a8027004a14f41d6898f0dc60da4b2084a0875b14f471285510a96388470d96bf25fe1ed482d416180aa381c0fa807b00a602c4013887f110220fc43780bd0a7a02d47068161065a38942a28e1d075a126c80284cf1c2e370c92a8e22875b0cb471285451c3a14f402a802730d6400424c8dc309460e5698b806a82c314f402a8e07004e007c01284b3019a040c3718e250a8a4c42081c28f09420e2c2e193bc816b21fc87f822f072e09d202ac0b101e2009c69b8103020a041c7048079016a0e540b08e2506460cbc194832d1c2238547078e0d21b20f6402a83ad0cae38648ca8e21242a386c7238549219d195e05a81611c4a0cb4706832f1c2a0ca4707865723e519961c78e128caf02d40b08e25065a383402a81031c120cbc70a83291c1e0f6411783231c2243641ca80cb00f202c40788027113243fc878887d21da0aec0d585470e4e195a1d6c0b502c238941968e0d0652383c11783231c2243641978e150196040c7048107020a02c469b86b7245238641d6889f04ed058605a81611c220c7418f8e0f1c1a199444c88a90d6e43ba454c665113202d40b08e11063e383418e8e0f045e5e7c05a81611c22040c19081050ebe032c01384a120b649ba332c1031c1202d40b08e110642385418e8e0f07b20c7c706822f072a032c05880f1004e43c443e82bb03561c9c39486578c46144470d41619232386432b8e0d0676370c02881031c1202d41958e15064a383c1ec90d9072a032c0608079016203c401384b3050e22a4250885b219a058445f81c70cca10fc10e49198cae383419d8dc300a2040c70480b5065638541928e0f07b243641ca80790162153c42d88bf3076199686c92ef21b661c232bd0d9072a02d406581031c1201e405880270cca38842a889191b86249470c8b750d6e1af432b849a96eb4364a168e0f064e2dd470a4925a1b21b0ca09980d1c1524661ca80550206382403c80b121da43ac42d90bb0966246470c86c327ae165400980050716120c85685c302ee05ca48cc3950206382403c80b1016a032c0838105004e34dc3a084a31bf6214ec178e228e8360fc89a4665804e19942a2854f0a9622a470e8e1f1c32386c35b85e123866114c3b84a31c2e370c711878724aa210c4bb870d0fde384a332d0d92a3a0e5402a81031c1201e405890ed016a032c01386651c325eacc0d46658bc2128424c86b70946214a1cac0b5019603040818e09020e04140588027003e02a405c81f303e2388470a91e306760cac7128dc31c1a0e5470c8399af563d5a1cac4b31a6e412c2f08e232066128205ac1031c12041c0828027003e12cc69b80b51c1a0e6406680cf0e8238943328e1b1232386407687091c220e540f98e210bc2128424c84a3124a40cc7114395803e12cc1cc80cd26221d0471287091c221e342a280cf072a385405a8e0d0206382403c905f123238643328e1b0e8238941cc80b51c1a040c7048079020a02c401386b70d7a5c8c24d8e2320b6128c26784d31c3e388470b8e1d2c0e370a48cc7411c4a007c2598399019a02d470680b1123119963a08e25003e12cc1cc80cd016a383405886651c322466067833b2622245ebdd8f571b8519963a08e250a96007c2598399019a033c1ca8e15016a383408381050162009c69b86650942126435b87d909461ee434786cb1c465c943b7898921fe1c2413b98051c2119963a08e250a96007c2598399019a033c05a8e0d00aa040c7048079020a02c42e1905b1c42) (q (ReplayFast.packedGroup 6 0x389436180551c0e07dc2e980b102c106c620e8e1100aa381c0fb81591c32174c05a8e09016203c42598323083606ec48290fd02ee0e2c1cb8e15088e03ac21e81b1043906ee05a8e09004e009403d807d1c1e06ec70d441d883a5472275c6c302c1107686c80551c0e07dc0ac8e190ba602d470480b1004e00940b086c31c4a107403d807d1c1e386c19481bb8abe1d0c16881bb0a21107602a8e07016207dc0ac8e190ba61036078931712090586936971d090502d605a841d1c4a007c2598323083661f420e8e2500aa381c0f7807902b2386402980b10a7a157c2b2855910ba386c7108e1d1216114c2e997bb08f502d602a8e0702c238348e48e11016a056470c801f0966103470890d910e102d686c841d1c4a058470680551c0e07bc0ac8e19016203c401380cb065e0ca470a8e0f072e0f6405a88710356151c3118e1b0ef6144220ec1611c1a015470381ef02b2386405886c30a9e19844548e1121b213ac1cb841d1c2922a633081591c32058470686c300aa381c18e8e0f275e61ba330c1591c32058470686c300aa381c330882fa3921172330c0551c0e058470691c909d7056470c854f00aa381c0f780b100f2058470686c30b2911760ac8e1900aa381c078801f0966033c86980cd1c3a155c2a98e211e32386a0b0c1591c32015470380f1003e0094259816108ba033c86990d91c3a384418f9149220e459414785531c4a38841c582991c36388c35d8f1888bb13ac02a8e0708ba0cac70a8a8110e1117603c80551c0e07bc058816109d6056470c80f1004a0a3c1c5845c89d7056470c801f0966153c2a08e251c3a09f6196967e82c3066c13e832b09d6015470381ef00f2056470c80530162198471281610676153c14a8dc312ba384c705883b02fe449a330c82f1c3a09f41958660905f066c13e832b09d61adc02a8e0703de01e40ac8e1900a602c42a0882f10ba389448586d11c4612bc8aa986489d7056402a90d90836384414c816084fb09f471184eb21b22292275c0551c0e385413e8e230da2389432b81591c32153c275487182b2386402a8e0709d701e40f780f1016211769d790fc84fb38540cd81591c32015400f84b30de60584196827d081b14f42a091d084fb01540ac819b0de60584196841b1c0e07bc03c8e1900a602c407880bd206e195c89f4161acd239b437387b3021905660ac81610cae38520b0c0551c0e014c0b08d3704fa1034706845d1c1207bc05880790dae388c3718e25050e1b9435b801f09665c9427548538aaa3872275c8110ede158447980cd019e217222ec10902161b8220ec321064e384470790d92859103602a8e07239205620b0d51d00aa4c5c0b080ad017214f413e86b700aa381c05880f1004e01ac25184990b86055c81b968d1c1a1b5c42941618a7a056402a8e0702c2387429f85450a86386c7128e2108ba38341cb983282c3009c29e80f101720154703883b10d6055c2e1849902b2133c70f8e230b9238841d68e113096210c45f883b21a202b429e827d02b2007c25980cd083a3834371832b2d7a389470a8e0f21b610340b0441d84fa1adc0ac80551c0e007c259839721de38549808e0e875b0154703801f096613aa13ec0551c0e03c4013827d0942126c2e1841d1c3a13446e19317075a02e40568157218a22021d6c02704fa126c20e8e1d09a2370c70b803500aa4c5c25184a10b86381c07883ad1c4207dc0ab9037108201a21d6c41d1c3a09f40ac80551c0e007c25983ad1c2213ae8f280ef1c2a45241cb8e0c875b009c13e849b083a38742688dc3099e388c02a8e07003e12cc86c83ad03ea385498891e32096389220ec02704fa126c25180551c0e007c2b390d3083a388419d8dc3262e13ac05c81f503de38547048a0b1c22385cb478845124e60e42ba8513276e3ac232cc03521a6469c2ba8e1b0a264eda275c02704fa128402a833b1b864c5c869849b0946170c70380f12896055a20ed0d300aa381c0fb85432a3a0eb6013827d0936128c25085c300aa381c05880f1075a055c482903700025a9a1d6c055262d09f602a8e07016203c429e85610ab615547108e1b1c3a07dc03e90d304fa13ac482427d80aa381c2b090bd1c41056602a8e07016203c40ac853d0ac2156c2aa8e211c3638740fb807d21a642f487e4159aa3a09f470890d9004e107424d86b7093201540588e1f262e056481b88412d1a383436b91c11c4509f613e8e1d004e107424d8499003e12cc1d680ef132e441cc35427d804e107424d86b70932015405890d31c3e0cec6e1887102b24c5c2638e1110e640dc32c90bb10823834032800504f921c6013841d0932387c02a8159206e4c5c2638841113d107602a84a3083a40dc420833b1b8621c470686591c224c5c44fd0d900d5220626793172872388a22ec055004a34dc2a285431c4a38844c7918106d2601c22e810c8cb312cc69b83ad063e265cc3a86591c3921c619d8dc3083a40dc42088732176128c058877110e2384405683ac90e3128c058876b8ed6019a3b8d6ab0ed7001413a441d80aa381c01384b31a6e1dc470a876b017207bc704833b0212042c6e1841d1c1a05642508871245238749888e25099e412c711415980aa381c07885c3262e0562438c3ad1c2202c40138d3709421adc914827b1c4a22843c697fc883b02a420e476b80aa) (ReplayFast.packedGroup 6 0xa543c08e0f1c161c9c976443d875a388c21e8567262110f67098e110ab212cc70f841b019a387c02c805b00be370c0cc93171c3212d44da441ba1b20c1c1978329065a38547078e0d071e11048a890ff21a222ec41d833905aa382c1508dc3031601ac206c4c11c2d0f8602c805b1b863b9470343ad9c26387c80983ad00b2016c6e18199262e1fb44db43ad8966003a055c05b00c2436470890d31c3a02b405580cf09660904883899722ca08c47128e191c42242435d90bb303a3a54002803304ee382c1488e0c8623436470890d31c3a12cc0308241132e386470393af262e381c86c8e1121a6387425980610482265c70c84b7015a02a405583111c42459402e8e0d0d7e456c57c847c86234c5c70390d91c22434c70e84b300c209044cb8e19096e02b4188823122aa017435f8e0c862312dc483890b206e2114a26800300d109066e190d91c220c8470a82410376384a13ec00d096605bc0b685c30bc20e2c71093bf134a226c1ea862302150906703931721b2384418f8e0d064238541cb83231c4a1af418e8e0f21de434441d889d206e02a40aa800321d106ee6e181bb1c1a436470890d31c3a033c259805b220e389435e976d21a220ec70f818b099660fc03442318966033c8698e1d21b238448838e25132e033470c85530162114c70d41bba1b238448698e1d019e12cc02e831f05220a5c8a49107132e382c6e185531c4a38640198e1b096e114c058890b108a60f403441b180a23f8ca308e0f1c1601ec18980332159056622090da816b44040ac80b51c1d05662a588a5047a0cac03e800d066643640ac82951fc60e9cc1b8e0712ba07bc704933507ce4b7c1f082d102bb1d5418241598656017448084b31a6e1adc36b86cd0daa3864229848308fa170cb1e8e07133e3884bdd841a816b1ca405a88a48217071470440b5a5da493202ac4530a96240423e86c31c1a015c03e97fb1c225fa486c8e1d00aa2572058c4b725d501562b3931111ea240402e84b303f238842ab8e1f2d7a12d470796bb1356170c8ea404f89660174b5e8e0f107624440669149065a384471287870a962bca00fc4cf00be12cc00f8e25001e0ab200fc01f1c36017c706914f1c2e133c25185550966013c4cb82ac809f388c70686bd0a9611446e18035096603048258e15009e383c18e82ac809f12cc11790ef0e52226486890f1122620ec15d89ad00d20f541ec8623262e42cc704401f80be38348a78dc31c2e00d42678e23094612cc271801f1c4a1af402780c100aa384418e83451c1e43bc868883b00d205dc11240559c46383435e8dc30666436492a8787055220ec421824721a2244445f90ef04ee0cf411882e1115a25ec3998768809f385c01a84cf1c46128c2aa805f096603344cb94ad019e3844a6880670e4e20ec4889802803f115c02f914f099e388c70b8dc30aaa00342598d37001e007c708945124aa20ec88090d1009e52b428494d1170a1c9c3a18e0f045e43bc8a882bb0d6e0e2c1ea8c190b3e1f6ca64902b06dd013e6e184cf1c46385c259805f001e384492a883b21a220fc86c832f06523854707807b21de454435b83971c0e46547108ff1099e017c25985511c4a003c15684b300be09f200fc45700be003c26785550552013c19686e3005652b460c8241047e5dfca64400f81de441a006cd37004e056470c80b51c120424085800d0a7a153c2a685471c4a388470d863922461442006c01f09660034710800f02ba38942b280cd2622056470c97bb02ba38940068e210676370c02a8e070162014c32b800f036206ec2bb885682bb003c0068e21003e02d4704815d1c2245c470e81591c320c4470681b101620cec48b415d82b238641888e0d001a3884007801f067649646e198111c39003e32b83111c1a056470c80551c0e02c40ae840d1c4a1b0c0078e15064e383c87788a112165c0c70b415d8196195c1888e0d001a38840ac8e1900aa381c07880a921a6436470e8e11075a0c8c18e815d1c4a383c43986c32325103632b83111c1a015470380b101e20cbc1948e151c1e07d41cb915c8623015470381591c324ebc19d8dc306220c7c70890d900aa381c1958e1503ea0c94707807b01621032188c00d1c4202d4704810b0212015470380b101e2009469b81b10cae10f4712831103760a3c1c590fd0aef07d4c19443d887a003471085771b86056470c801f2fd20a4414c97212661195e0ac8e1900aa4ebc703457782b215dc70c445d8aba5f8a21ec00d1c42007c20dd2591c3906c600f84b3019e434c06685571c39003605a8e090ca610f4006838b004a06c4706832b051e34dc085810906224e92006c1b11c1a10f419580551c0e07dc0ac8e190ba602d4704810b021202c407880251a6e46ec43a890b083643f403d807d001a383c70d848307ce1adc968828f0e8a0ea43dc441b82b2386486c841b08ba38443308e24887b06c470681591c32007c2598e150cae10f406790d321b238747089107063e389422e86618d76607a21ece1502b2386407880551c0e195c8dd8875121621bc0d88e0d03ee174c05a8e090212014c058802521fa2f2c0068e0f09060c9435b828f0fba0eca20ec6b71ee506c620e8e1102b238640d88e250d8610f40ac8e1900aa381c078831d0642383c70a83970db246ea21ec0551c0e20bc0ac8e190362)))) (q (q (ReplayFast.packedGroup 6 0x2ac711829f1c1600cc0ad8e0d1c2612cc70b84bd304e20ec86896931c2a0c8490542318156388c14f8e0b1c26056c70684b304fa0d141188e1d09e6386490590d30a7a15842ad8e211c3601f42238e151fe243fcb4944f38156056c70683450462387419d8dc31c460a7c70580331c2612c4c13883b21a25a4c145c4471c2909f640288010676370c0558e23053e382c0198e1302b6383414580cb0a7a08c470e90d3069e0b4c18182b104fa386436186c50d8212c4b608e25304e0904710855f107620f470d890111ea224403e84532d76094491b85cf0ba60dcc42f87a3130203e4188d5f90c4a13ca13ece1d21a614f419d8dc30ac2158c7108e251c3e00cc3c4827c85db09f470f428b8516387440288010676370c0558e23053e382c019815b1c1a12cc1768e1900be452c70b8303097a0d3cc13832130010bb61458e1d100a200419d8dc30156388c14f8e0b0066056c70686b709661b0c25896c11c4a609c71091b310760c0c480914b24be016c70d8e070ba65aea145c15b1c1a02ac71183ad1c4a161c36184cf1c3109f6263867723fa609a13cce171c3e128c19d8dc330f2581a120c22b0066609c1298895108508c625983ad1c4a1b0cc39415bb03e02ae19d8dc3096602ac35b815b1c1a017443882911c1608c470c86bb1c4a003c28f42318676370c2bb885282b702ac25986bd0d7e389470c832305fd02ae055805b00ba381c706815b046247244eb42318156056c37993f3144e384c3f78e1e82b702ac02f805d00b61bcc6a9951102b506ee13c803330c1056e055805d0676370c706805b1c0e384c0bf8393033226ca055c2ed1c4a1bcc19d8dc3096602ac0ad8e0d0dd608c48a580cd1c1e090419090ef1c2a227486888ef12a620ec13e415b81560bb4712833b1b860034259914902b6386425b81bb1c3a154c70d84530162242c42282890522382c01988a900d20c440bb816c8377434c454876682b714f418f800d0966265c2b084931c3a38840ad802d205a0a2c7c5415b8676370c18f84b3132e3874264878521a6056a055c33b1b8612cc4528e0d10e20c7c1488e0b015622a470c89970aee3872055c33b1b8612cc18880ab02ee384cbd183a703763852454c33b1b8600cc9308e1b0aa6147e28f8e1c914b0bb4712833b1b8612cc18c8231229603347078241064243bc70a889d21a223bc4a9883b114a38642a783e2914b0cec6e1827db05e0cec6e1806b02ee09f498b423186320cec6e184b3019614f411883e31c32265c2b0855b1c3a388470d878509925fc47ef81f303f208bc7048e151c1e0f9c994822b1c150f8e25b882884630cec6e1800d09660c4411880ab121205dc85d91d702d90bb619d8dc30966003c1918e1d019a434c29e85630abe159470c8e1b1c4244e403e890921d642ec93080331c160a447068ff121de3854707877926520bb41f383e3285d216e40e870c8ed76124703472b8056115c70b8e1b09765222073c55f01cd1b560de8e088ba3150425291a288fb386470685d11c1611f471298112a391746185805721a614f400684b3302a38942af85651c36388403e84532f761744b8f885b12ba43b435f90bb107643ac711847b2f8a0e2c3b598128ba3003425981f71c0e0cecc0e8dc32d76242448590bb108a01ac3b581770da911f6199982d30ad0f5e1998e250abe386c2b28e212f76114c03e822900ae434c29e800d096609cc11a823d1c16383c18482d5114a51e442d90ed17a21e4c45590eb25da11ec23e872b2f8a17442e785d312da381c1eb9866914b226cc2c489f9c221e4c86c85630ab6389470d889f046a08f470590f91c1d227e2ad8e1b0ac238842b18e25051e226ca8e85d98992176244dc1f703f261a22ecc05100fa0c3c29e931927c515de0818e210a86434c1488e0b006621c42b18e250532388c264878502b7019c42289272fdd040e2b088711c3e131c2b080511a6e38442bb84a10b8617842ec8e07262e227c41d8845107e21ac493889b051e040c1c58e0902b602e40fa8e150cb360e432c8e169137434c1958325065a38547078e2503ea01ecc0545779c2e00d422b8e1b1c3e131c2b090d300ce469c3c68e25065a15da438c4b3309d20be4178e1290bb08a4c2e8e0e905f3844417884111b21bcc03080c103161fbc716838b20b2110470a83a7075203b40cc87f709c22a12417c0cf0ee3384c0c5806a8ed312d471182951c161dc441d8901096a388c14a8e0b0ee2210c45f883b208644041d68061018620bc3b488d51c2520be25a8e23052a382c3b8883b22025aec70d82991c16030c0608e110f02497cc1847718066033c0334769865a01742e38e210aca4cc23a2c00d0966170c2e68e07074e05d236cc30b21b20034259883f21fe01ac3b88177262e1b561c5816c8cc3385c01a84c73072469c70d8657908a249c263830b21b24b14b9185c31c2e253c71085e11c0e3b6470a98392ff202e40f786591c1115de4228927107623d429f8e17263211448af84ef2d3e389222dc6890d6510f6367946f0f021c9422d87510d65106e92f8e1a87c3383c99a8e08875b0eb470890d91c4615642598e13087a128c26a84cf1b86386470f8e17031601ac20d883b2202240486880ed0aee383432b8e0f2ed645bc1f08e0701725b0a32bc0ed0ab25b2c8b78e068aef12cc02e86d12d7a) (q (ReplayFast.packedGroup 6 0x7c0108e0d06160cec6e190d90966604423e84b10a82389441486b700aa383c19480cd00b6381c058815900fa106a0acc05112ba43b489a8857107643fc002806b02a209d2058c1f502b2385202ac0211c1a0cec6e1801f3022389423b847d00aa385419780b102b24814703415983ee6192058c0211c1a08bc03d85410676370c258801f06164364028800d096625748768857107643fc2e1806b04ea05dc0a880b080ab0084706822f00f6150419d8dc30962007c18590d900a20034259805512ba43b442b883b21fe170c035827502ee0e5c058c16f1c0d01562a0833b1b8612c400f80211c1a0c2c86c800d096607d4703804f04ea2284868883b2d5601ac003817702de170c90e404f804219947064021803e0ccc19d8dc300420cb471280551c3a013cbf48e1881570cec0ad8dc2809f015470e8021065638541928e0f060e007c19d8dc3009e385c01a84bd0155013e05880211c460a1c962804e816300841968e25003e015470e878d0a8a0c94707807b06563854183805d21b20cec6e1800d0966128c0ac8e0b046a06ec70c80b11c4608c471081030d6e123c14681751c0e07d49bb42318676370c028800d03f231644ae802d123e1caa0ddc3330676616a0adc15b108660ec45f905c81630cec6e186d704f2040c71040558042007c05884a3064a383c03d832b1c2a0cb4712830721b20cec6e181bb0f0e388c2678e191c2e153c227803500ce44d441d81f903e2240402a8e211c1211ec70d85c308b906ee183832d1c4a0c94707832b1c2a06ec86c824104a222dc118425192221db2120c32d1c4a0c94707832b1c2a0cec6e190d90a9e38642678e231c2e495442188bf046106ee19d8dc321b2128c70b803500ce20ec4218901117e06ec118d72f1c2506ee25187870ec61d8471184cf234638620acc07b00a200cc16a822d00ce20ec4219101117e4bb488a81bb0672103c3b1895c816b20fca3540b1803e00840588e23009e0cec6e1832b1c2a0cb471290d9050e4b147098e1902b212dc45f9144809f007c19d8dc30042032c70d804f28d502c601083251c1e0cac70a832d1c4a007c0588e190dae4b1470d90d906661ca414a8e1308825cca058c021065638541928e0f060e007c19d8dc31c2e00d425580aba1b20cec6e1829500ce384c705884308820b54a11402180ba12cc0108e1d21be386c05880ab1c3102c60108e1d00ba12cc8b340ab8042387402e84b30156458c71040ab8676370cbd5854700fa008470e805d003e436419d8dc30156388c1d68e25061e02c489a8033249902c619d8dc3001a12cc44d81f903ee385470380b502da20ec0bb806a8157114c00f90d90676370c25980cd0ab2389435d8787228a02c445f89771216436c38688451c260f34035402180ba007c86c83330676370c02884b30156388c3c984c9019a14f4010889f1c325fb471283d70aca157c1478e211c360e2c44d807d0462381c1d38e132d223852118c5d30db65aec001890b108a056a010c33b1b86388c00f800d096608c470c86e30ac2156c24b8e251c42386c144817500421762118c6b70676370c264801f0f26436425997ed1c4a157c3ba8e1b2272242448588bf108a01ac0bb8225087e5df41a08e0f05a641ba055c0ab1c32007c199833b1b865fa44748e2483770c24c1040ab803e436419d8dc30dae0a540818e0b1c4200cc2a180ab1c4a1e3417640ab89660bfa010c1f71c0d007e0dd8e1d1c22008402f801f0156388c259829f0532382c706823110764344c3193d91c1e38942b1914a84630cec6e180332216609a0ddce110042017c00f80ab1c460cec6e184b3075a1554712914b1c1e0c5414c8e0d045e0a7c13b8e131c164344019883b1c3e062c2068068804302ac71196f51c320cec6e18e17095638640558e230042385c22783ad1c4a42e478040f986765eba062d7ab105100860628e19003e0cec6e184b31c3a434c25880211c3606ec707914b2292383407c805b1c0e0cec6e1823110660c5c145423183ea0a2a0ddc0211c36386470e80ab1c465bd400f833b1b865d8c89c40219c3238742a0833b1b8612c486980c5003e12cc8a48e0d004203e47738e0e81f3007c19d8dc309660c748a5834f00b60b947038e131c160e4c0dd4021818a12cc8a48e0d1c32434c00f833b1b8603e47128323019a00841188e0f0e860b4421295191c2908c62a0833b1b8612c48698ee681f30c6407c40c59c32007c05580c481f30cec6e190d3301d031606580c51c460cec6e184b3053e0a647058e0d006603e471293d911424344485883b02b638748b285531c42386cc0e934282b712c4c1340f98676370c019800d09660eb42b28e1d1c42434c7b384b12f8a0e2c0dd401f8156388c19d8dc3001a12cc0ad8e0d053e384c70580330462007c70c86c30d8a1b042798e25075a46cc70e82d321a612c42a096c10482609c710883b107a240486888f511225a4c1288e1506e609f42af8e1b00fa114cb5d92370b9e174cbe2885f0f460e2c4c080f922a20c4213ec6c31c4a0c8c35b84b31a6e1e0439387550a6a201c1738e0e803f08c40558e2302b61adc19d827d1c3a007c50c9759258a14e49a9944084fb0cec6e180ab1c460a7c705803304fa14f42ad85631c36389470b851f8ace12f475891a708a2609c3b0883b11ea13ba13ec33b1b86) (ReplayFast.packedGroup 6 0xcec6e1800d096605d40b7838b02ee0eac00f8e19004238440058e0d074e3854709830d0882610441d88411086410c46c88bf07a20ce419f805f1c16385c92886fb30d9017e1698441061a0e2c00180c105aa383c11e82c907aa105a005c0211c22007c70c800d096605d40b783ab02ee0e2c00180cf0676370c02882730616017c36180b11c4a3874258821500d61b6441d90d108aa09d4005880f0fba43b470a89fd03e21b5202fc0211c220c2c19d8dc3003e386400684b302ea05bc1d58003019e20a4027c4b12621007e00193110006007c0758e10803f007c712833b1b86387c263800d096605d40b783ab02ee0e2c00180cf0436384c0358841108a2364493804f0cee388482292b9101e385422083d10bfa1824610404fb04a388c70b86cf2e465f9a00fce1f00423844187801e804303ac001401f8676370c263800d096605d40b783ab02ee000c06780c31a6e1e34709806b1076210c48888bf20ba1f74220876f1c2a1adc1d1957a80070cec6e1801f000638640278e1d004215842b18e211c4a015470f84c70cee5bca02ac33b30f6370a010c0031c32008470680c500aa381c0fa8e150966017c9808e0f016a20ec86896cb1c250156085804f1c3a01540018e1900be007c0108e0d06160cec6e1800d096605d41c580b5107643448a8827504f6383c00286b72e46033470d8e170652147c71240b5809e387419d80b51b85042e0278e1d0006386402f833b1b86007c0108e0d21b212cc0858e152602383c0a786b721de434441d8e1f30fe46fa0a7c10b1c2a03140278e1d0006386419d8dc3003e008470690d9029e381c0fb8e211c3e4c5c263866100d5053e2e1804f1c3a01540018e190042383400f90d90676370c2f08e1f1c4261fc26386770cba1b6470d8923263215ca085c0c5000638640fa81f90ed503160278e1d00aa000c70c805f003e0084706830b0676370c86c84b3018a383c70b8035097a016c89a883b00fa002c8688e1b04ea156c98086651c2903160278e1d00aa007c0108e0d06160cec6e190d900a201ec876883f016b385c02dc035097a609a027c0550006386402f801f00423834185833b1b86436402884b30aaa016c1d680cd0652383c03d804f016a43b2027c05b0006386402f8555096603341978e150652383c0108e0d02b207e40f8804f09463884704915121865fda02dc0031c32155402f833b1b86007c0108e0d21b212cc062815b02b24c047078e17006a016c48a883f21fe018c0a7915080b703140018e190aaa042c35b849b089a016c70d8e250966017c0ad81592602383c394805509de144c2c1410b80b6386c71280031c321554259805f018a056c0ac93011c1e1ca40108e0d045e015400f830b001a43bc44c90f112260aec1ea85830a2613c431181a30215056e00f80211c1a0c2c86c805b1c3601f419d8dc300aa1d042068e1e82b338540fc91831c41031671280031c32015400f80211c1a0c2c19d8dc30946133c36c8e2313121e1c35e876e80b7389402a80031c32007c0108e0d06160cec6e190d900b638540629723258a128c2678e231db24c0c2f081f91c41031601084b30006386402f90df003e0ccc712805b0662385402a8e0d06160cec6e190d9001a1adc06284a3091e133c90c8ed902ea1d043f097ff25f2414a062c0032f22386202dc0031c32155402a805f0676370c00f80211c1a12cc980904b1c1e388c26792c50d6e43bc70b90d1006a20ecb5584c11c3d01560018e1900be007c0108e0d06160cec6e190d9096614f402a8ed9262e38549808e0f00b6387406281591c4a152c70b8e1b006a4b1403184cf1076388c86886bd21dd016e02d8e21003e0084706830b21b20cec6e180551db238540018e1900be15148f18e2482b312cc0018e1900be0314712854b1c36437c29e801f0042383418590d90676370c02a8ed91c2a4c0470786b730d643bc81490d110762202062c05b1c42007c0108e0d0616436419d8dc300aa3b6470a80031c32017c8f1405b803e0084706830b21b20cec6e180551db238540018e1900be12cc2a185510a9238747128e1b065e437a02ac0031c32017c19d8dc3003e0084706800d096601540b6816f0716178471085430aa2152470e8e251c360eb486f83291c1e4544868947a80ab000c70c805f0676370c00f80211c1a436400684b302ee0eac0ba85e11c3e38842a185510a9238747128e1b075a437c265806b22fe0ca4c004003801a12cc02a80b90006016c2e1816f075605d202ac0211c1a015470e80b1003e0c2c19d8dc321b203120a7c38b001a12cc0bb814f30bd02c6361815880b7000c02d815b0a8e02c470d415b80aa387400f80211c1a0c2c86c816109d6056635f83ad1c4902c602a8e1d0676370c25990df2f56015470e801f00423834185833b1b8643647ab8e25075a0ca435f8e0f21de2284868890b107611fc00396aa8007015470e801f00423834185833b1b86436470380b10d6e056471283ad096e0f8c2a68e21275e60cc1cb9767113a434481b883b2762000cb5541598676370c00f80211c1a0c2c86c83988163381c00f80211c1a0c2c19d8dc321b201440588e250d86153c2758a13206a16544ae800502a250fa058c0551c3a007c0108e0d06160cec6e190d9075a1afc25b89b11c36497c70790ef21a220ec1ca405588ee))) (q (q (ReplayFast.packedGroup 6 0x165609c8127143915de38c93f28aa328d42a88113022e29522a8ca9502222e1a2a7c0df0141153608b92f48a6b1f6440a451f920620f423d80ad00c91476804900309b113ce03c822d106247a2278c69f00d2502423944eb81ea218a259c54926151206026804b03d511f6159958e88ab0404a534427850a109cadd441d8e5e4d6c1ed441b8d5a47d43458a60882f0124a72440f81fa07ec0df440d81be0f8e024809c831b04441de818d10ee4de21f0d21f09390eb65a783ac87af032c191831d262900260048d1107421c1437f8d0e874334441d08d16875b4a445cf43ab80e60ea638d82ae87471d4ca0b43a18d363444a39439980520b24167832928c90e561f3851c85c70b8c3514373a1c21ac21a7c75505860fe4181433b81261fc2198c6ad2b364382197d0a90e4236c2192c6b10d6a1ed44018386862b11ac350431187fa0e2217fc6870e261ac2176c2b107b50b9e1a482a8851b0a24b52428b8d221254373427d809a011c0cc427b9f1e3d8c1ec8f0e84f3123c9f44277880609849044275804e00740a0425184a2044c08a8ad084a32bd40888b888377516c0dd86110c2e32b202ec05d065a53ca120c5530a4e1432118caad2f8108be2ae932e801b00347338e4b05aa397210acb1102222eba0ecc803089506eea2d8ce528b6182c65b41b183f65e120c4c18915662a642f98aa6834759bc02781a31d0e061c6e941a3830205f46e641898312586454841898c1249920c1c0811cfd058618790e682b7566425e8df882b31a3c344872482ab03bc808414f822e4fb42db410b8eb21aca081c405250d03e63aa8746818b1d54161874c816f13fc8fc40b5813603040718589059502c63a9875b02a502be071809a815707ec79083f701fa553202fc7b50f5a0ec202ac75904ca5bb2027cdd70306062c0c44021865e4bc200fc0fd03b100360068f5b05b23c8a006c2db05ae3c72005c3fd212d002663d8a29190a322a002c4f900071d4c92940018002000c0758e11061a38541848e0f061e38941858e0d017602dc19d8dc3000a386400f883b30aa1d1470f400580020c3470a83091c1e0c3c712830b1c1a02ec05b800b1c0e000c06780c30676370c69b86e31fd60e841d48e132af605fc2e1984130aa20ea000c00b0006033c19d8dc300024c442a18545000a38847128e0d1db260ca002c0051c320cec6e185430a8a388471286e30205001600185412621000602a8001015620ec480804f000a383400483a1001a386400193110016381c70b96c51c3d003600193110016381c0fb8e2103de382419d8dc31a6e040c92d86e08013000c98880010156210c4bb883b2202002c70381ef1c12013c0028e0d0042384406780c10676370c00684b300be383c0048e0b28c20a5470986b71c461e4c26487eb0e19017e99a821925c10026116985c8003013c0028e0d0002000c067833b1b860144c1f90ac8003002c7038003019e030419d8dc3001a12cc69b807b00fa01e405780010012383c70d8e0900c608f41f3883b25be4b440e2886b0eaa18cc0aa96b7238d0016005833b1b864c5c0278005015620ec868886b0016381c001800d0432384cb6591d907c100160108e11009e002c70380030676370c02f800503ee388498880ab108a249c0588e1930225e82058c0030016381c98881f71c4207bc704804f0676370c32c800326220cec8858dc28157000c98880cf0676370c885806a800b0084708800b1c0e000c06780c30676370c028895d21da42b4a0a883b21fe00142e1806b04ee128c23c86b7093e386202fc00b1c0e000c067833b1b8601ec03c80af1c1e3824a2790c6809f000c067833b1b8601440058e071c2a07d4027895d1076007e00f8e16809f38540058e070676370c0048e17003e20ec4358e1302fe27fa00fc0030676370c02d93108017000c0758e1f0676370c206800b009e38642f08e211c3e0cec6e18e11003e383400180cf0db2248c02f8e1d0a8619dc2b98579304a4c643c68e171c46386c712805b0d9e195a02fc0ed0005013e708801f1c1a0c2c00585c3009e20ec48090d101f2017c0588277002611fa02fce1f0016170c027883b120238742a09424809f0cec6e18003019e387c25a8770803f000c067833b1b86384c00f883b307a610200fc05f1c320cec6e18e11003e000c0278e23096e02ac4178e1e815712cc006828902d9013e259800d02da0e9400587e30b8634dc05586b70d9a013c3dc85db1c4102ae37984b3001a05b41d38e15052a382c70f833b1b8600cc00187691c4a02ac988405f8676370c70884b3001a007c0b68e13074e38541d2800b0fc60e2c00180cf018634dc2ee85e1243e387c3708e210316126c44d9841094620ec41790431c4649cc926401f9c22002c00180c10676370c69b8167003e38642ee85e50bc2387c8518e21051e263c35b86d71c4a388c2a8830f309a1e1cbf5401f82ee000c067833b1b86007c41d912721c5007e480800b02ce05dc70885c30676370c00f8e210a9a017c18783091c4a614c707405f8676370c70891010006033c06084b300be385402786b71c5a0a547f1828f10ba382a027c54d1202000c19d8dc3009e120202fc54d1202000c06780c10676370c02881f912ba10740d8401f8016170c00180c11a6e176c2f190a326225eec14785410d6e1202005c003019e) (ReplayFast.packedGroup 6 0x22825fbc40304c20e225e1c5c31de231e42ff8a848ba33ebc7938fa71f3a174479e4adf96fa4534b5d4661a74210ac3304add9de22a9c636861519c92b6e3d887b50dd1243613a8e388e5b16440d0872c899b17d4834890d09992b6637c867f2ea124b62ee86f091d316740a04719a14a1eccb1245df8bf6164432a93e68b6f101c70485b726a654f47048d1126a6313c1fc83ff100a177c6068cf703421c6494887e32426331c5bc811711d22384472892d111a252c2da928524e2146403f84e324923272474c1a1209222ae2058815213a194cadf88848e33201438c87d5021e38323ead67d19ed1c6667b81a11bdd072e44681ca8bbf20942dbcc4f0e323824688840707fe16dc6198adb188630f43ea87f5184a163c08b85df258630ea2efc67f2bca305c37c846911d216d22dbcd1107fe101c62787191c12177c61c8ad9186e1fd461188ab186a16dcaf28c148b6f19fc08b86070df211a447485b69157177c68883ff1c1230e43ea92c28bbf38241ff85df1042314a2efc82107fe177c3fa8c288bbf313c20383f907fe20842ef8add1042045c8478933111e42745fb45dfa6a6313c704840707fe0b4c5fc8adf0342383c824840b0bbe1f8c9af95a1129a223c45545df87fe38241698bf9189e101c56f81a10b56383c824840b18261c64626858f17861f343ed935f275a19fc34185df2d623142627c40307fe313c201933a9c2b182c8454e13900a200c29d4e11840e0702707c8e5111a22aa38cc3ff0e3252ca706d2a9198d1c6638c87f29c173d648864e0987fe586a703c07f05f5373e6e781811d1137e6013801d029137de1db941c9bdf5a1483c88aa9bdb1ddc9294dd78342163c84383dc84c7095c131802a89e7113c2794dd383fe5e0a6e6d3ed211d044e6e697b9022604445c54dcd953228e408b8a589a230fe42038d109b87043450e4c0998161bec6044215842a2b022f4c59f0bd136c63da86ac9aa71844b304d379a1a182c66a4d11900a2bf22f4c5e90c752bf62cf8669283e1f6c57e4d0f85324b4417d4cd9854a3f8c17d45e98b3e4b3492585e8994f3f8c147832d28ed32169b0837a98f7167c334941f0fb62054a648205288931a62cf866913965c243ed8a91249617c49cf877329a131863d887ab0f6e4f8262fc6712625316e40e881b19c531663da87b10f6e090c968975b0dd130860e186409833208465549b1824a04d401548778d1e21da48bc0ed122d1dae3b589b0865f09a41974bd18f7e489a52fc4fb14bd2f2e0699742978f0fe4bb94bad81ae01aa5d5c20104492e1e2a2915e946b009451a485d818e2172426c1f110992df62a3941096eb145446d43e18f4e0f82077c0ef11352dbe3ad89528ddf1504377428b8fbe0a2a42cc6e310b12d560c98ca6969f1a3cbc04b2f8d125da2587d4d32f8d2be6068973a95eb00bcbaf4af3832a5ca2568c17d2d912ab62e396c695231914945440d83be1032207c1d3081d2a063a891f48407080c8594a7d886a59ea531c3692c7d28d600c8bc690bb10b4aec460f90ba183a514c3f52ae10e6e1df839a811b02349994a27a876593250ccb552c3e2e62509c0df28ad282e026909293ff4b1c0a248a183de5d222e8c22b27ae228448586c30ba23e624ebc639204d26de194874324f1056e0ad9599096a12b42538df082b7056c4db84c1097237da4dbcfb9098e37b20adc15b1f7526d6a078f9a87c31eb43da83e0936719a4322947d29a24a2a487c90f1fb51b5633f86d50dea526c18a49b182a626b63ad93c29357102c1ce46378f6e1ebcaa48637111526963ed88152a0e179c21695e8933f04d42de498f931e2eac8468bac931f2eac3e88bac931b0d641ce498991d24daa4b6c28107690cc6390833092c30a14144878092ab123ca5449538e4250f24a7c7212edd249614483ae923f183487249198eb64a2248bc55900412426302934a91e719fc23588e929a90dce12d837291d34d6449748d588d6163408993a882b7056c7e248b78eb20ffc1a394e89157045c0e548a98d464df441848a59eca39dc16b8f7a913f227c5b78baf07862d7244fc89f17820f245fa489f87760efc629489b8ab2161a40cc66f113618fc31d82050f5e206244ec0cd0cda1de444cc89911372004c4048998c7e18ec91c87af0f665524a4f881925c21d3a44ac891019a19bcbaa48918cda47da440c66b035d21de3b992530e9e1d541634871820a0dba42ec85d0c02582242ec85d0c0a184462f485d94f617dc53e4857a50631a46308a910c0632b232bc6571c4e38aa429cae7243d20ce2f680fb23f506360a8818c90630d541bd482faa2626f2414c71f27e51fbe15287a386560a3a3b8c3fd2a6a0e02396c4e914c61cb23b7c67f06291db633088148ed71d4c9e14769884a1984aa4445b8ea2116a176d2450e92102c176476787ea5e4a3b1c35913291d1633491188e83167c94c472b807611bcb9680848db7093c4b088c5161e1a8a05bc0b70f665c4236cc115165d1b562f994d48d9b316c632846719211b161aa9428816b1a2405b875708b6390411b804b05de02d2360c77d10211a8637b92bc8ccb1f2c49a896b2699198622596771025070e0de81c3040e18ea32ecdf10a2e37ba32cce311dd9195e03f8e271d7e0b6c76845e380fe0b5c78b45dda43e12622ecc01b004a050a2e7c0c12a1d)) (q (ReplayFast.packedGroup 6 0xac470351c3aeba204a8e0c7d90ed1422610d917ea01f1d4c70f4f978b2e2afa7cac5910342194c8444ed38182403a761c1fd02e5087606180c904390d0e212864d043208441a181d32ade222c5db87b1142a204a1a1d2a90b7e1ebc8cb41ad835a0d0a0dac2190422407450a81b5176d39ae33880cc9b9338bc76182d91da530561aa95f48cbb111c60a46598cb219740bf8dc79f2e371c28b85151cd5371e7ca851b1cdd197632e8dc90a2a146c6e34f979ce23e8c28c8f96a37f0d3406651bba83643528dac781102d1b063ed86710d8146ce20090c6a35f55dc40a51ab9c0605fc77d51a7aca25e0c0e251a380121c947d6492d8f661edc49645d98b1a32ba1c3c5d9070d465e21295672a910b9621283f505ca416e3ed876c913b18dc82d42e5884a0fd41af90c71fe2520c82892e70ece0fdc172827d046e0c74109821b0246103c01582cb0a0e22720dcc42501561d9c0dc9193869a087a8b0c34d22c1462e40d8c7681571094a418ff106be1d9cb4483450155038607080a0a30b57b42994a17942e554a50aca171429460650b92fa96d3285c5b4517f942e59e22d3ca170b4d169650b85a49b87285c6e14769942e1da2772ca171dc9388e50b8e229417285c5054c15942e3052131ca1704c526c650b89b0913b285c44e4917942e245a44aca17112908be50b822e88ab285c22a4a1d942e287255fca17157d165650b8594a1bf285c86f400f942e003a010ca17004145f650b968a8047285c0115171942e58328b3ca172c85438650b90e0a2c3285c8b05165942e5e6a8b1ca172ea9457e50b96f0a2bb285cbb5515b942e53021a1ca170685455650b9674a2a3285cb6c478b942e1e2a8a7ca172e01453650b96768663285c198514b942e5292137ca1704dd451e50b91e68253285c0945145942e58da89fca172abd44e650b94aca24f285ca28436d942e0db2892ca172b09448e50b939ca23f285c8a5511d942e4cc288cca1724d5445650b9258a223285c8f14ffd942e3ff2066ca17019900ae50b802a9fcb285c7f2510f8d2a573a885c35f2d11441e81486f0a207066ca0f4caf8cfe1f2c65750ff849e22a287cd2390c7d24be50b8099139a58a4b6b81ea8f3f093c08b908f125e24cc4b288cd06f60df43cf9508a1e3102c82450ef878a4ee2876c2d12eb60c9c40950e9880e0264b1481eb09c65552872c68f2c89438e08a83bd1b99432e47083da87bb0684865929d07b9305e4108c168cc3285c330476d942e1db286ec81b1ecd43661448b4ea1a70ff486350d186b21f244c350cf89d24b02866c58d2701431e50b87dd0cc143163af86532749305e4118c16a1871ebcb23863523ed42f680990bba1763d9c64550bb9042206c63c50b9849e045c4544dfd8fb237f2859c81b18c942b6161953f0189428e96c85bea127028c025845aa10f093c91a505f942e45f25e1ca17236910d621a8b738ef6204a56ecbc315b92b865b98c55022e2b8282dc7d30c7541664019396a097204c3d683a2a06b19a42f54373942e0dca819c7d90a6a2044205875f07b61e7c39750218ee64e9215ac40d03be05048cb8144810700e416c822d0106444415a45e58bca1f842504ec5942e04e4b1c4dc581f605ba32ec65d1b89389e3418ec486330c647135011889e11ba802c3550d4140067ce8f3d0d863eba081c13d02061edc2d84a2d8b1a33724c4c4690cfe262250bd013145a207450b4ff186be38727f5c651100d3f7e3a888069fb71d649124fb98ec2263a7c7c40701321d6c1824f8b815201927c1c13d080a16c47bac7b707053dce2e68f3c972342740d08b9111093c9679286c31e553b3e1c8838f1d9d3d2633f95a69c3338647a44f698d1e1dcca4a476987ea1da27b3c81d18ed3d962c893d09eb7157c40849c3826e270c3db85bc9eb30a545014f578e8e1d3419497469e470c9c6304f2190422c4278ec82118213c6640d8c0a9e1f19342e046af8d1a08d4357415d85f616dc0ae92d09e0f1e143c98f8297f730443818bfa98fb31f468a94bd1a353c067808e7101b6397a780c0d301aa3dd277acd0d28e23312721c2d51c85320e40d8c82895312a49a04eed9f863f342528fd28c6b18d42ae96469dd720746804b698fc617b4a0e87b716d13b9e40d8e9a934f4dcc4b289a706752da67fd8b68831306ec0c44ee5936216f2719c5af007e11ca2d3c7b90b4b169c2d2802a9c633ebc3c68f76983b207c40d8c1c9b871ecc6e146599c621964719851b1de915e62a2878d0af13b6634187610c513b466e586b29d7f1c6cad64e9b9fce343467985f319a93a563aa869705821d22747c785156e36045604e8983ee5b8a73fc3f905864632733c5f72bb539762d3810c8e17036c25d870a9c8f01e48a34e418b9222821f2c20507ca5112715c4b12909389e0688f569c4b02fc06485869c471a5434b89b09c43447c3f84e1f8f7e46aa70ec4251c370fd41f54df79bee408270cc3931dd5016602c80452f29385e1d387a299431ebc3d6863d10021d22366c6cd194138367d996dd1e8138260008e9b05ae3a7a688c6950a0e1d3a636c0e503fe087a629c0d3231528de1288a37022e295a628c54527c5313e7478000989b3f543c38f7c98732c7458b83bd148930de2e68f36986b2d245a686f5168d308e104816c982b204cb3b881498271734b5d4bf9a072) (ReplayFast.packedGroup 6 0x1bdc7754bb386a62eca9e8c6f309b929c63f2881f14e127067f3870113814f0618593faa77f55b437451259fca16e2659c6090bfa32ca12bc01b04ae5a620dbc3f9004e00648ad9125057a06dc0664bd99c5a0ab254fc6f7153d2efe088967c938353ec4e04b6d8f8a2f62118c2310dee2aaa1adc59106b52d6e5ad83bf07862db25adcbbf07922d6a555cc2715554ef61f282050297052c1c153b98c9a16ec9dac7df091e165c41992a8a75f486c133825918052206440859f28ba552a9ccc5a123f54bc622a8832a5971edc1b191faa437101490d838902724512536c6f30fbe123c5068a6c980710147629145070529b620286f3051639b476283828f3b300c3028a6c870f0d841c346a58f3a1a92913c3f5244d47ce246867484f31f7c13c4cb1a8fe32c27b3c35923e52f663e387c917b1320e3ab92ca8e0f4bc417e46ff822e4d8a2a6c6ff0a9a320c37d8f668dff153437f870724dd4cce06f8300944b289456e531198424ae2935c2b303424f122a6c54d217942ce3ad8e1e9d0313a47404c718d0e2b522a6cc7100aa1f94a5991c10a99394e30c861315611536638854d2622394c3798c710e0e0a34859881d2b1249ac9d750b39ca61bcc638854d0d0e2b54383828d103a2d045f28d091936302cac4926b15622c0c159937b0102232483d88b1033606841708cf5048e1914b8c4e5398e2153472983fd04d25c1a729c6f318e215343438ad50e0e0a3410b881d16822c0c5f28d091936302cac4808105660efc999826b2caa028c7294f978f7e3e5a2a6d39900aa15349da90b2a76f1f94a5b53b58a9a1c1c40e8cc4a6071d5ca01454da732153413493028a9b586c3f4854ca1bb102c3b6454da1ba1c1c2a693b1903a2e722a6c54d0e0e4e6414686f3103a1fac9d7d5af048e40ce3ec815317ca2d046848c0b2a2a0acc46488c3130223748e5903308165a1c40982190efa0804066454d8e0e20742a68b9ca7530514000454d8de64e6438387eb103a1a1c981824715aa2c0c64d84650a994e7e1aa8c84a73b5c5410d86c122a94e6685e8c718e0a2074638539781820a1ca805391a9762e8a9c0c0fb30694df60639562a6ef52cc3ee93618856470c8d993478182031c10f4661832a0eba146c661051a586c2159346a6bf10ecc0c535b80e21382330c7e5051a1a1c3ee86f30cc21ab29acd47722f24d363bc8508a69358bc0a153478de62a043ee93c7218e470c196880300be1ab29a1d30b09ad4d0633495c887731f741dc828523854bd62d192f48cc3200c33094b2a62309a4988533b8de64c5c2dc859b266b167498c506b80e64684345859b20d54cce37986b10d6a1ecc345868d100226c42df49538eb2254a998c80306614cbebdb8cc50c2e2a5a98cc26b04b600aa98bc6b10d6a1ecc91d53118de61ac4192868b0d1a3972985c0c101961612981c6f32b5d3bd63098ef4a5df03b42c24a0b80324bbc37995970f7a1ab43d987ad14154c0603982aea5f71ef43449634992b18242fb8c9482c710a40b183aea5f3533c57752f58fc659b2978d4ed06014b2e96590a4a5df1bcc35a4df78d1637da975c0c30192088a961c6830c5132c6b3384e0952b4b0c658860515294b0e30885f715412aae5558609152527fe4ff92b8a57b165c2f852b3938a0eba440c59f11014a76122874a984316643228c2101fa1902943d28707694a46b9384e0a51720146105289abba492c57d51678f7e3f948b3520589c201142e04cbf8c761ff43dc49c1938232fa218c3b1076a10c490243038b6e0c0a943c35d02de03ec1c14e5d827e3972941c64b0b72192c2cd89b10b8149ce04880cc943b04ac50e4a0b941616fa92ac59924a91a7638086f724dd053e1aa858d2d0a1a740a7428da49a1c0437b828d24df2074682526da74215949e352618aca0c8c066428da49a1c043828f6724c2071c146961a8ddb0d9420f946729e10a3614686f321b21bb2935cb9d07962ac2930d24d24c21c04932c81d160549868d9961aa4b7496c67186051561496e30b85fd154901b603682aaa39347248864e5d825600aa1b4c3692cd506ce0d98e5ca4b315948b8477f8efe1df406652558f7e54c48d442e780e20b9a146c41f29dd01b614693fd05121f840368071227e0ec41da84392409493640d8eea851b12343be828ca493102c20e46eda7fa0a243f086f308564e849e390c72d0e1bb449283b1248e58ac2b28803100a082c822913f019a308404694d094c7298caad523f851256aa642c58d022e32142d94c7198e21c1c680506387f25a5a2cac3f706be414412c826722161f0422a923f157e1654347812b0246418a91fc4552a6d48ee40085b8a46f168455f506386be0fd4828826720c60fdc914c0fd028538c67188fa6a44f451c8ad492f8c9e24ba1cdc8cf073548769e091caa433163cb09910ca42b0d1cb8994aaa1d3193c87447778eea1ddc0665107a20e494a486c90d2b71479615991e485d710941fa87dd27420bac9e351fd8b224eb2566c68111c2238c4b188b113021a944f385190e650bae1758acca3eb02041e281511c5d47ce1599398a3cf0d4c35050738f7e41ca8f2c4e90b220684a5c862e928b251431751e38fb619a440a51d78bfe06328eac1a12be147463d08994a3930684b0851c7a2320bea703c34704c24144b8a8bf706a2102c08783db03a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x207c6238bc114ee4e6c87746198c1a186454b4a6797820f345334c4d892a1bc2604c6c108092f4e72e9127071104f62cb813d0b612f0e30986192f1128367b88fad23363d4a41cc71b091e1f7c50688388a9b45142a64955891e1f6438d84dd09ae01c42c2877d0aae255250ec7d90b3a1f0482892a50f72099c50e459d87fa1edc2ce859b17852d2e24787df0b2e20cc9574b0d868e0aba536c0232489273e21291c292133c1c62648df86124132443cec312111fa63ad87e8829b206c0a6471196961c4241cd2cb20a24a9413392f0865f1f642d3425f84be0e1a0a6c32f029a0f6e3f29574829b0f6c0a6454da29e00945e144058fb642220a6c14d065e1f9440e94b3031a270c41c43db8de61534197814d070b09a41ee83850702048c998432f851a221c46f840507b60cbc32687bf051a1f9440e87eb296634040c68b9d139e506c5a0824f2065273e40e828d0a9a0cbc1ed8405031a4ee462d8d091a021a043e488df173a326c4e792c719e9273e1a9859109d22b2c862921091bf0f6c7c1832e910f20745f2440587b60cbc326933a865f1f94a5b8405110e4cbc19783db0a9a0a3440e8d01031a34245f287d9173a123c4e7858f11be33d2202c887065e10141ed48df8cd22202202c4050a9a0a343f2881d296606343ec848f14da1db49d7842f101e009c2d0954a910f0a34443832f07b6101414687e5103a52cc62d8ab1031a2f943ec876d2e1a2422197d3b7265e0cbc46f83db0a9a0a3440e87eb156234245f28b9d022a0d4c1bc88c31196254c46e893102a62d048478c0b19ea0f7c324910291bf4edc146832f110f207462d8ab117ca5c145ce43dd8f6a571a179c2f325b50f6e1ed814d065f15343f2832f29650f6e40e83dd07b62c0a1eec28d17c90f6e3f5881d07ba05342a6828d0fca52cc5588d09031a0ff40dc87d90eda2c34605840b18b60d644c688d1110e237c70383db05662d025b7cc470dee312a484c3c512112c362cb93b50fbe123c40292cb10660e0a584c3c5051a2adc0a886051d863b7255bcce90dee33b2505cd81156d1fa61fe87c104c20d1c885968918b20bf21eec81d0fca2c0ca5b961b029a0ff440e8ab10fd21fac2a6828d17ca06340dc87d918161db4205842f277a0f7467a8a0b19c605cc9a54a0b8fb2123c2cf86c1283e19a432385f115f605b4013850a90731f9450594b70a9a053437996ff051a586c1fe8839103a316c5f28d091a022d043ec82e50eda16343408c0b08162c1e1ac90d10566432a552c55925dd282e0a6961b07fa086c3ec917f1367155c2ac93a48623099c099831090730d1c13083aa8dff1bfc37d8b068fcf09ac17f418f9cce32d43088aa4829f109429a414d903615340a7814d031e1f9c37991df0c9655643ab906d0a765c8c26d8b6f112d1f9e2a6814d0de620743f587e908e6326c4a98b41010232c4739418fa7621fa40c747c797ca18245e9418f829a153414687e5031e49bc3e2881d0fd652cca5b847317ca3424b8583530d06232446188351302163c2c6895319ea316c5a08669139656a43af8e58831f05343de854d051a1f94343881d0fd652cca5b847317ca045cb8588cb126245048478eef18b633d44008669113a31ea0a6d3b1029a4f5a0c6cd010dee34120a6c14f0a9a0a3437987e7103a1fac3f4847317ca342468087d906a61a043e38ab126f6044446188cb106a20e42c5818d18b6123cad985ed00c205340c747c78de64a5237fcb0d0dee2c220a7d5610fd2206c3e3814f0f7e1bfc2a6828d0fca1bcc9eb89b30afa192c3ab976f15aa282c123867d013614e4271881d0fd652cc9d38b4117ca3424a8a8c0911920acc95549b38dfe1f1c0a7926f28fe4f5c40e847319362d0468480811dd626ccae18e8119e93bae40e8d090d060a345f28b410fca52cc3f587c50a9a1bcc8358c5b156205449bd811120f644cc464819b0d7a26045148e598e5e0acc60447c790361bfc2a68e592ab2053c8ef857d0af61f641468eeb2c3645548b196870ca644e4103866f145211cc3e3881d18b62f946848cf518161a048fe4e598fd2206c239930b0dfe51fc3ec87e5103a52cc64d8b411a124f4404082cd18160acc72c414faac2053c239c81b24c9053e3f4854d08e615f42bd828d0fca1bcc0a7881b103a1faca5994b724de2f9468493d706a65c2c341976f15aa230c12387ad2a2e32148b1858f18b619a467a414f8a9a11cc2be857b0dfe1f94aac87d92c36458c8aa96872272081c3398a290fce206c40e87eb18b63bac605814f296d11ce40d9350802b005447f8472a6a31bfca3f828d0fca20743f587e9296e2d045f28b9d19362c0c040970b022e232c000888d126237e4942908f0b664504a6d819b19ea162c9a88c5a97df0a345f586f717dd2f6e08b9140971b18242fb8b8c8dff15344a987e910361bfc5ed91df1dd61bdc93786c125dd2f6e40d8bdaa7b3192c8204bdba7623bac37b926f2c360a342a6881d18b62c0c5f28bdb031a5e229e8d30b222a55225edc7d907fe01cc10d917f0aaa4f4237fc81b0a9a1bfc2be857b2c363bac37b915524de5a1c88a85348dff206c37f49c18aae59ca37fd30b2c36153414686f30dfe27049978073068e0abc156939d28c11bfe775828d0fca20743f594b719362c0c5f28b9d08d60d4c37f47c78f8e1f245ed53d7a4de) (q (ReplayFast.packedGroup 6 0xc442a68389021e41443da87b720621bcc8098725217a43148b98197054a4b443f489b321aa3922862cddb215b4144847c7b10cb9376e80980eb04d2099c14a82a10e4a376c82e84030c1e19e481f90bd145a013c0a18027093312640ad505d87fa0d743f083b108524172516cac1145a2a6282ec35d0fc24a1a6edd01304d21c9413082a104ce0a7c21f80eb06e205dc1e9917311ae236445d884120ba086c04d90bd1bb61b3c0ad505da02609a433c872493672ccc4d98b46a05b2d347ecc82116853ece5258ac08bbb1b4c90f902d0bb9378e1e993551bc53eae018802f00013a0e1568e7b8f46112a731c389008a47823f7c7ef0895376e6ed8e6323da018c01a8e7a9c0b0a843b84ddb9bfe376c82e8e049bc7398c8f68e830001377e9908075027e0e224dad03b071118564da8ddf2832378a301c6030c2a17ec55346039566180c6724e2ba74a204c21784251c5539762bf8c518b3a4292115c22b18a25f7270fc7571c3d38ae8148561262219d2484c9091fb23e043c68fd28d271ed43488693048b39741c140eb848a03aa516caa7145a2ae24ecd08f1f3126ce23494e32745215e4108ce481d7215c1fe89b313b2111c81f80eb043e031c1008535236933760a88be693b3112c7bb842d085e40fc10f92cf01ca3e9c7188de50f26203c3c08fad1f561adc36886cf0a863cf47158f9c9367404c5608cf321a6100c9a58bf484db0b746084245a02609b48b983fd05ca1f6433c8fa7048a31e45828cc719ca30346868fdd0b1a1db466e93bd1a063c3498181a119ed091641082448cf326cc967424593b20b948b983fd19162c445fa8cf319aa30443b6858d0f9e0d649de8f0d034233fc33c8d17048a4c0c7d38c758ad632aa33cc6812c0109b68b982e513b209b463c8cc71a0e2f9c6728c0d1a1a1bf463a426d904219e2122c57f259e1d5c13680cb0aa615641228fa51f5e1ca47b04679991634645fa8cf319aa3044341858d08f20d647ce93e72eb219e47d34ddfa80a12946ef4c758d061d843e583590b1a11e48ab422787020e0c026822698d70c8c3c04c639f423d0c35f8fb28beb17d46358c630be631d22fad0ad267217d467050ada5d2330a847cde509563e724f2c46913ca4daa844cd1b20fb2084685507ba07e4b3a583cee31db61e3476a456d8ada2c1a266c46509992c1e232847909992746a388b0718c9038e53c864b0eae3d54530804b142e274404d80c301c61444836406d85121c6c0365077865a204a81aca792c4a049409a90e097730f245dc50338b3e1f6c81a4feda11e043c874414ba482052a647c64715f932363ac87bd27e10cbe343832e971b323c2fe8c8c97032e345c085fd17053c8eb9184d8978b1a045e24f078b3254b449545ad8b5a4d9277ac68717a13bae24a91fa8ec71a0c3b14e5980aa09943ac82fd1fc6396439082a6952f0c34b714a378d325322128ca3704a22a5a740c7b12596121c8a24e6b8ce639aa733cfe305490c7e18f828e9cb30bf41828fe32e25389e06591508bc703442f143858e420e121eec72107b937de3438df683730b940dc47138e3648fa2bcc0db0af110563d9841484f31c4c13c4d81877a4dea638c3f92159317e3ed8c5e94bf191c52f4bab81da2eaa51ac027146931862cd91c4833b01e40ce4c59846e5d82628c30b231113c601984f0887b158c21e4bf7861e314253ec0c714f9178e01d920088371d5c20d44eb8666178a22fc18709d5105622f841496b713240bd4a5d8eaa297254ac64728e917e654a85f895db035cb9f4a7196b641f2533c71b27d5218e0c38862925b1f2c713426f84de486a30cc71518e1123e97c86090bfa2bb2201d70f02e20d8c95242778e2a56ba09ec7af1259040e3f2813d020609dca598bf7221609841a3912b25a2065c1524277827a5a243d88bf72216100cb0d83470eda3c8c2474103827a0984818813d04c209dc38d90bd2c362fdc1a3861914e209845fb83470c321c6c201810314ce478230cc049008a343c1524103868e2fdc1308103027e186468780df013931363ef87b5189a4512538c26122564b4430c4a67ad121ed43db8bf70e3609849d781390c321fa638d8d0f0dae0a6c23094c302b51866b448261054a4f3c03a93890182318213bc13d04c21f0413b8bf720a20d1c3f48c59091f10349c442778c3204f413b8bf72d121edc3d88a67091e20ca533c13d04ee36040a68a7114cd381e40d818e8c3304f402a8d8104ee42f40a6881b0c31360609e82610f82586c82883470fd23e0c1578c59249e4e22676c7df091e165c8fd413d827a33a638a86872b8d29de3be917e94cf3eb440d8a66827b04f453b89d92c352c1e3f28ef494ef04f4b0d89c3103629dc58382e5ac9e0b92583c3fd0fca1f643b6881d296e316c2058be5168234046848c0b0b1a1a045834a7787fa3022338c671080904f609e961b06ba1f84144842b0761299e53383c3078a29da09ec81b2c3604f41fe932f0fb21da43b690b7103a2ac45a08d0917ca302c15983c51ec104f6b0d87d907fa1db42178a1d06c605b43b490b7103604f440e8c5b15622d046848be5181605441e29400827b586c3ec83fd0eda10bc50e836302da0d845e98769216e206c24a92bd0cd241dc09e881d08e62ac45a08d0917ca302c67a81a1078a4e1263dc15b2179186604986191fda) (ReplayFast.packedGroup 6 0x42f41958a2c870f4b1c852903f0a1909168a2824486573bc4301418b9eea16f2075c64b0a71002e1fe800b01d626d20c0cef71e9903ae00589bb0016098444b80eb217a0a742fa9173054209a40c080091d0a062c2bf8fd31f86146c2528fcd26562424366418b854209a42fa818100120ff48b9806f008e062c7e98fc30a6612948148fcc8317161c2ac94650a9906061508293169d03be8a3907100421d3a005c0ef001603ac1fe877703025bbc1c382af0656116c392418187c242f20bfca8502fe062c0c08ed71c5e0c64771418b9ce63e7418c8fae82ff062c0bf8ef31dfa0c6471b4a85950a3cf40c08ec6950b062c0bf8eca87c303ac00580ef0eee099c13083e1150a056a1f0d029093a127c99583e1004e032c3a3874f028631640ec4a8584d21ddc00597592026183c3928e508eef03bc00580eb07fa1ddc828903107120abc15287b1217a478436b86d10092056c4d990e50ea615fa4d9c75529551dde85e877704c20964133800b2922183c67480eb0d1e03bc54287c102b640a44d98ded055a1b945459349034537b634787c10d9e1b4c929874f26925b3c0ec4a8b82b60a543718df312122a2a4d9c68f0ea647e42998ded059243541fb4777801641ea077c00b01d60ff41a383450eee5bbc1c3905120620e2422d87b52cba478400e89b301de0a3c15587710e4938fe71f913501a239c2077c345069a42f4077815a936740a4aae874e8eef002c542843f06e209a48798291053e1ddc30789b30012468c7c08efb1ea643441c9935693670a7c1488b4f01d503be2bf8e2501de437c0014777853e1fe212fc25f0d7a1afc7d0425f9e6e1aec7a1400b8622002cb779051228a0d8481880eb07fa097c15782a50656086c1098777194e1c923bbc287019a140c43b432ba9221fba12fc31100165bbc828914506c21ed481880eb068e0d14b2e825f05560a3c85e89b302b640a4371874e84bf03ac188800b20a21ed41b09031068e597422d914504be42f439289b302b640a4367874e84bf1dc4005c259062203ac1fe825f1e220ab484b91730016086c109854d004e0cac0ec877717b23f8c1968e628eef1ddc14392530a060332195c69506561e8c06687770926140c37387af08c1002e1fe8259212e09a4910800aa12f4fcca488e829e23097c134831107fa3c4410991730a9a42f41a69103001228b2005c00900153df6995874e9e23097c3fc49b38afe03bca32425f84b209a418883fd20261c9478882131366097c63d4f1187fa404c1348725062203ac2bf8e25043615343bb94649def3e9c7be8ef71e220c2c8e750619fba32ac66a96211a193ba610980cc9dbf3cdc2588f3a8dbf1b7c9954e6d86520b22731d05f0e9137ce7e18fbf099237ca702c98b217932a6371932a80c70c2c0314c899ca242f2280c5010c851b7eaae86df243d31f682883610fdd26ce84b89b2959f3c5472782d91e5d018e06b833f2252018a4f8cacf1dd23b7c1cb8f3e879f4cac23040eb87fa0f3c07589bb1cc503ae1e783fd1cda03ac1e785f518fa27c48444c7d879e0ff41508e6c8cf3334c2328ca88beb38143fc43cf991203ac83083cf2dde414415782ab06c20d14147810321110f3e07585f520c232241348c7d0cf242f2005cfad04c205dc21f83710716002c1e788d91082435486850618ff232261fe8c892dde41441b087b101d61dc483087152189418624c9088991309a424c82470de603ac8098d1519e2334c4f28c889f032a148d58fac9507206c40e8d0893675a0c0cc425f8f820dfc09185dc81d70ff43e089b301d626ec82883890f621ed4022934881d703ac3f289b30c1e053412f8103150a3eb48d587e50c1e2a0c516cfc31c06394425e97591fa519e67018fc31ca212f47e986792eb1097e07589b307fa126412f810304d25bac8548a0d8f6243124d9c0eb07fa26cc51689f11cd9235e46b8fac93e305dc0a687e507fa10fc1b88047052645cc7d68f5304c23e042a6802713e23edc81d838f07ee595450649f19ea63eb483089f1141a0e4c77d4f81852605dc21f83710716002c506819320c20eba516c9b307fa28b4736c197071128b615089b387fa26cc82887b1145a1db256dc757257528b64d9905106c20ff490480eb088e040c3f749b384d205dc075814d0fca0ff421f83710932084c10d91731f5a040c133825904c2026c868884111b20f3c1c5854d004e05d477d839307223d4c3d18fb689331f94081872481d70ff40758389136603ac1fe8389032e126246bcefb1ea60e4c50647e98f622b6a24cc3fd01d6482485e8389026641441b087e90426086c15782ab068a45248a7828f092643bc73640eb84d2235c4dd901311ae28b40758a85009e01340a1802709312a161fe840306ba089a516c60f145a2a1246bc26902ee10fc1b880eb07a6236442088d71176404c13082670fd20ff48b9821b217a026c885903b053a0a4c1fb83832caa1ec47c0800915b729dc56d510b8436084c8b9826702ee0ff486880090a9a440c1568287019a124c33c898aa2070d1414880cd09261bac877c0ef13153e067428f7117963e02868ce0323da3a12865c5552765431632e87ee9bb71a0c3b091568fd30ff46ed83890fd226ce8f08045003a126685e903f20f612623f4c3fd1bb64824828836107121fa438a90ad032e1fba3f4c3fd1bb6))) (q (ReplayFast.packedGroup 6 0x3343d896f70ac24b2a093c0270fbe3baa091c3fd02460e0c0058127217a060496791830aaa1b7a093c09107fa048c1c18139024e002c9a987c10e4a48dc9d741238122085c1b187b10f6e002c09191fb217a04cc0c0412386c61ec43db809100164ebc9a991fb092a1c92077c02725e90246005935321a6024409180ee8267155496740ef87fa03bc13487708247048c00583fd092a04cc1c4838306c6449a099c00b024602443e08133009a0dfc12c85830d961b741564133855e1b5c1524091824602441fe90cb02660e241c190f306c614cc22b9126826702440918133258a0d141a395430a6638944cb41338246002c24b93b30246002c24b83fd068a0d341a390bd019a550c0998381053e0602099c00b0b2a024485e8123092a1f7c3e087b70f6a5d1c29981810d9e4bfc323866b0bd104ae1fe8c7c8247048c3ed800a82470ff4048812302560e041c1804d21521c94005825908aa179c74181551c0904ae1fe8361025609a4392908f1d0504ae1fe80ef15b60d14392828a8247002c3ef83fd02560964133812307061edc1b18c0923f5048e3ef87c106fe115455f8123106504ae00587df07fa41443db83248123434c04841039db63e241cb8f3a812302449a9800a812315fc0488103087a04fc099829f025504ce00583fd071241443db87b106c2062c099914f092210120c5d1e1003a0edc24d818b0bd504fe048813f0cf30a7c2bf812a827f002c21e8091069a0ff41c49051027e1ec48a2849122fd10f62bf8e050206024400583fd053e1c948288ffd0f620c961b191fb0ce2179a145d05105560d841474103812215fc145812b07fa002c24a8325068a0d3424b80cd0b2a1f7c1a3857f0f820a7c3658299087a0e2482890bd189a1edc099974714e61a4c08194d120c23f547df8f6d1f9e1ca433c4693a62a1d2433588010bd10c963498bd106c60d845e9428b8afe31ea048c0910afe03bc13487250257060485e40ef87fa414415782a506c21c943d181d925750246048857f00160ff407783890706099c85e9145092a056a077c00b0f8204ac026837f04b2115455f812314e60c94077412b80161f7c82882af054a1edc36b90c90bd9024600583fd02560e2495682590dca0ff41c482670706451424a83630f62270c048829505161db44078c23257902461fe83830f62270c3b6914506c6308c048412b8016165c4e1813f0256245c3d8836106fe45141528eeb133b4d1c1474917825604fc00583fd070242a47cb877184b21b963928e828dbf43242f744cba1925a040b644c5903a2cfa192c7df194a20ca0c0c3250302132c25f84c51be103be2bf80ee8d230e5c7a74583933a48dc0154499a58a4f2438b411d81e60474b2644939d623ab475543e18d1e2f42192c181064a130425c8e00864b37d42638fc0831703248ce40918f62313424a880f2579013e4dd89b480170244027800b07fa0e2410b89ba812340ec027d013009e024400582690d620c94346868b1d89024602783fd2dd2013c005826f00520ff413490a90e2a2832027c00b1f06085c307804f01de013c0058f83042e183c96785551911013e005804f1fea0ff439290bd275e062c0ad90290da6124c299809122fd062e392869107fa4b3c1f085550ab21ebc3db8f590701013e0058f83042e183c2bf804f01df060485e404f8afe0ff43e0800b009e201c39293af03160a7c130844b0eba086463d8691005240a424980ee83171c9400593af0d2200a481890bd02b640a436786d7054a0d1cb2e818a809f002c7c182170c1e15fc85e804f030337cc0c084bb097a380a0c0cdff09863f4a027c00b0afe3e0c10b860f217a160c996815b2052200439286cf0d961b5c3b8829f0d6e1d1c201849903c2075c830804f0301160e00583fd03c20e221c3cc8b18ba15bc63c435f922e112a0c5c74f0eb9002e00589c307fa062c0728dde8317062c586838700160ff436f96ef20a20e2415782ab0f6e0d8485e813f068a0d34122828f06be40a428184fd0b06262a36fc18b07fa096436f86e521a63a0a372c18b0dbe0ab412c8267070e2c3400589c307fa4e5c2ce824506be40a45a8435f8d1e1f0423086e10dca32a41af97470e9d1b7e12c826703160e1c00583fd069a1b7c81482450a0613f42c18e048dbf0964133818b161a0e1c00583fd0b3a091434a84610dbe2a2c0dc965c8dbf1a54230923b0f82494c3a686df06be597262cc75301d52c361308b0c95bb2f9c2eec82117e9062e1c3800b2026062c828845b0f6e42f43928c510b7215fc400815b20521b3c929418ba026002c1fe87c104d2099c12c8725048a009c0c58c5106fe15fc2ee4a8ba0523df250ed02926561c5a46bc533179a196453447e99dbe37623bbc2cb059e030406380cb0f151dc6392829520b91b365228b3b163a2c8c5a18b3723aa2b221c3c38720a20d843d887b72dde002c852857f217a056c36682af05560d1442c8e2b051d1b361c38771001641443db90a50afe16e440087b50d6642f40ad87b10e4a1b3c71543e18afe4b3c292855508c10e1e00589c3070e404c13480090e4a0f821c3c00b13863974366825904ce0ff43e0818b02560dfc2ee82ad0b3a1a4c12283870dc211822eec5dd18f51b361fe834d05220a7c3f48a1c86570cac56e45f58bea3eb2301cfe5214917d68d588d687c3) (q (ReplayFast.packedGroup 6 0x31ac1008816816f0164048825904ce09a400583fd0f821db4216842f016e00ac1228c03228a141c1c1934902021a6438d80f92272137c24686e122aa0d3415640f989c213742aa92ee816f0ff402c800b016e08648bf848513820e2205bc3fd0eda10bc21680590016141c05b913909b2115c24291190a6502de1fe805904ce009c07c814307061ed405b84030016525c2838269004e050c0d18123024e2a9c5598a9915722af454686d51581048e38d848909c22a9437340f980160ff402c80910a0e02dc3b6842f085a167407c838318c24ae43da8123207e19d47fc41238e36122426d95c308c103e600583fd0eda10bc3e0837f243e461c1c440b780b2024412c826704d2002c3e080b7005645142d194c910721a6205bc00b0157009c243939881230ff4005809101560c44172821b0a9a1a5405b87b12d124144091844b01f24ca41c041238052048a07cc21b016e1f642258213068a4ca414f80cd027e1de41b140b78d2a00a48bf81550ef2140c07c40ab80160ff402c825904c202dc9d78219015605563b4876d22fe41c424a40b782aa1bcc02c82670122002c1fe80b70f621f641c181b90286009c8d0850780e20a7482b43a9a2aa112a0dcc05904c20ff413380b70f620e0c86a81b902aa09a412c80910806002ca4b82450a0e403c3ec86f30752202c83883632e46140c8aa92ef21410ea664f86f3268e112ca30903f205e0a7497784db08ae196453289f107522aa455386551565055602c826104b2002c1fe858302aa4ebc055c5951e8a02aa2cac2190266048e405907102464552099c21908960d1414e829f026505561fe85830f620e0c3ec87ad00b2099c13082590122100c393800b292e06e42ca81890286009c07e81551016203483892fd0e9e3284b919003071116562f4805907fa099c2c187b1070606e43ec826904b2091c048800b292e09142838139827220846728c0d17ce340c67b8d0706b2165209cc1391a1a33cc2ff8ac08bd3016413083fd04ce160c3d8838321aa06e43ec87ad04b20244201800b0e4e525c2f48189028603f40aa880b20e24bf421e4155a68e112c1649461053e05522f4c05904c20ff42c187b1070643540488403201e10f2283c5071841160e02c826104b20ff43b4876d20e202dc9d7821922fe12563bc81238a060d8a05bc3fd0eda016413082590ed241c4048800b292e4ef42c186090312125405b8123104252dc5598c0d160a422c67b44958016525c04886090312160c1fe80590be21da43b6842f04c209648388269207e4554977834d092a17a440786751212344438d8651894213622f4c00b292e0ff4048805904c209a424a85f10ed21db49de825920e2099c201843f102219442d285e88ca3028c0c487c106e21b343288f1b100e1cd49a481a31bc628c46ff4495969a1254560460980b20ff412c82670f8209142ce86950f720dfc2de45958b2232ba2c1c00b07fa01642f887690eda4ef4217842d04c2096483882670122525c2ca81890b0602dc89c860907064354270829f0d27206c3498f1b103a27822c1c09100b2098413384030b0517a681086432e460e222cac3fd0eda016413082590ed241c413380910806091434a83810b07028c21ec81b18b611cc40e8ab117ca2d048fa8c9a81230ff4113809087bb1f6c3bc8bd6844f1f6c33891f7080902461fe87db0eda102c3b4800b292e016412c826104ce41c42c183dd277a165421e8123012218241c1822708aa17ac32994b7104230345f38b051bae33da21ec7c10cd2272c2d28afb0a0e1cfc8a294c8812301641ee826104ce028c3ed87690016525c1fe82590b0617c43b6840b0f82194440385e90706089c9a4845501221cd439d80c310224bbc32988d7087a1964525459580b20f742ca469394862b1c5908b311682385459c46098f6a0e048a245f180e240fc8bf43dd84c21f6c3b483fd0eda09648388267085e002c3e093af004e1a5488784870b4205b41bf85f1101e0f722cac00b07fa016412c82670b061f6c3b494970bd20e0c11384550bd6206c99786690b2917a602c82671d02002a2cac81d08e652dc5588c0b211633d22c1c7c1048a3a0488744cbaafa41bc1564497993618246484495995633545888d1711aa33ca21ecaeb192632646eb8bfc8753206c505412b87fa482400583a902550f761c08d111cc65944ad143b7a2720e24b91848524e614ca1c4c4d7054213621c0c4fd23f10d8e34a874e86c344e486a8532864b123426b428b9a6e2b02137c46b19a904ce10880cd090a1372091cb1119aa33fc6088ac11c2a343202cc7c107fa0e2482887b10f6a0d840998059001601c41ee87b7206242b43b6842d22fe121481f81e103be4a9c027907102461d740c5c4f508c106064108cf682ab3d4c7b88efb1e2623ac7db413fae46140c2c284d682732c446798ac117ea304468691d519fd04ce00590512dde0d841fe90ad055e1c6c3f74127903a5e1a091c7b50f621de4408855d0e9d0246bf2917e809f0bec182875527c1002e0058217009d002e0488123008e002c1fe812707061edc3d89145009e01bc3b6813309224552099d0170bd9013e04883fd009d049e81d8090824702441fe89b48123434c048812304de00a41fe800b1ffa085c093813304d21fba099c00b0122048c1fe82170422132c10c83452152) (ReplayFast.packedGroup 6 0x2ca62038c8c9033206c52147c790362d023b1cb89172e2d845d3858f0ec5125e08b879b28a61fc21bcc6692b5108163e287c917c5028eb0d80a30eb252ac45b8055068e06e2051c20500b22c3459c87210146206c9d88b290f8e125c1df8e75103a11cc0408b4085530d4c1df881906f1028e39080a30fce0aa259cc2051672081402c8b0d16f7206c9d88b29841e0efc19d89a308e623141df87e52e1652da40cd09b067508165f8869310362f2402c8b7b08b6586c1028be917a508161df8b29103a2a0c2398bd319ea1f6c3b48c0b09ea0814159881897932f943098bc896f72e743098b7a97e301645868bf116de0cea5f8c9a3118a268402c881b08b62fc43228277103a2a0c1078b6f173a341434187a12a2d2fc64d188c51342016440e8a83041e2e7467a931f021e09dc9578d051c76316a5f4c64518d219a444e4bd3903a206c62d860118ed2f46109821b14c92f164d188c516e711cc40e881b041e2ac46c08b9c96df207440d820f077e2e725a4c10529912cfe0cc81fd02e92ce640d89d096532d043098b28966b15642984b21999e32d423c8c64961b1bcca43814c95fb324c0408b32944f07dc5134afb817e574256dd0e10b4d12be25782ce88771f74063843b238518163029582848b091485e4ac78ee651da4f6c0bf13d92afe2f084d8957b3fa4a2f85ea955f15642ab8816955311743e94aa581022d3254ac81b19352a2e347910694d7303460085f318091206240959e94cb1dec3bc80cc94bb331c6818d0b19ca1b7c866454d8fb65b84334854c91031f3c44042f380960bca527c7d90ee6408440989972f2d292e40d932e8dcf2084667420d8fb24e94ad688130dce08348f94a43903a2d0251ec24321d928de2169686941b3274649860b1519282e271917893e31f643aa8773284e4084409855d085e19d24f0c653275920e60a88eba8807100c820479d90721e724ddcb33166e17cc5a149b58f6a370a4cbc7730d1e12342ae88772929245e68388211a3123ae4108d028e971d2c64e475d8eba2f52130c46b04c1235ea6b8ccc8ebb1d745ee48d5904233ca44ccf1d181922068c890749073185c2fe8a6a906720cc5ee87cb17e120ce3e687cf19dd20660d08f048f4719d440840e3a572038a3c8cb370102325a3bbd4cd19851dc66788d0b0be6334a302c6050c2e17f451e4605947e181459a475d8be62f9a3a5c5f3192d1cee5828af70be62bfa172c4d709ba154c172473996222084582473598323272394c6f315020532372cce10c0a2aba370c85d264d1b7e663846b19391b763c382dc8dab16445e246998f961a62366c59f29911b2e3ee935e8d8f13747024133a17a15fc53981328d3311e418f46938e424c5a290c0810a4118c64128cc48c1333ac66692d51a0509be1378caa8bff17fc41188251a0117fe61d8821188d17d63d687488be342f48b9857f026517a63a687470ef64c9a2cec07109b116569a6874c80b3404c02c45839cd6592a2a6d4d11101141e2d18a368a030a3c3d19076855353fc07088970142028c15480c100360a3a27bcccd0c16340a27acff3216e204a18ac58f062912be164907116e50e1639c838489531d243a586950a1108160e0820523311256015845501f617aa0d7c66f035d122628187790e8d0d3e52e8049069d121640c8898815f298402480af013614c406194a288c3313c746443d90125be43a34267a0be099c01544038c6220421fec7dd0872522a1dbc0af0a610e66791853087132fac37d8be8870f2dbc38086fb18890e16ba088128703191457e40038ea61f643b9800307021e44872405980b252ca18ac46b293a0c521c1c81b24b50e0634792fd058e1ba21b1c3eb040a0fc20c7c18f2c3904ce83081331f7d055600d815486c314eca638538863f19fc36392d30d450c463d787ad08c10b96074858484d31a54133c399070109862c68d5e84b342f40ad82a1048b0964aa082451f8212b47de42599dda12a47df84af1f75091625c84a71f8d04e652782fc826704cc09c8ccc8373493c733418b999633520aac2af063e0aaa0a5c75323f239b43a3413988ca11a4651413388ce11a4649412b9fba0e1a091c6f5158103e60a88cf2816f126c9e492c501964a7202cd0d300b1024637a8b4880b3016410b805905ca0c441fe854d00160e1410d89c300e602440958261013602dc09987b10fb20e0c07c80cb024503e68aa844b068a03e2099d17f138213d429940b7801601cc4e182e507fa086c1c283110a9a04ac13080290f8204cc2d281390192052c05b4139843601cc977915508960a7c270412b87fa002c3e0905102561edc3d887b5068e1db48bf93bd090a02dc0c581338eba3faa05bc66d0a010166048800b292e0ff421f837100b2091c12c826104d2099c3bb8ff1016e1ec43ec87db0706100c099802b048a300c07e81890a0e43540aa81b91d060d141a6829101f217d427b814d027106e63ec87db03121ebc123829f207e112c406933f152a1a4c09c4155a07e128409fd2ef071104ce1fe80b70fb61f6402c800b027e04cc0aa842d085e0eda0aac0b7027e0ff43d8838300b2098404882690f821d740f08806827f009c05b87db08060ff43d883830fb20164130809104b21ddc7f8826704d2002ca4b90d5028631449638247087a04e2091c0c909ea0d8207cd155019a)))) (q (q (ReplayFast.packedGroup 6 0x2d02176c2e70fca5584a5b820f08e60d4c3e486812e16125c46488c312ca16b441a42e7831a0b9c3ad82ed0f7e4f62176c2e72ac22a0c1ff87e5103611cca5b84971fce089c99742e785ce5584541818d0c961efc3a993a710321d4c127881b103a083c3cb8c0b07c2545436a88c30d1e1dcc3ec942711ba0e8c87282ed149e40a2173d5610fca2a0c40d881d08e652dc24b89d10daa0b9c7f344df80e60d1c1ff82fd0756399a0c6c69b00b206321cdc027037d06360c68387903a2a520c6c81f09be1fac26f870102ba091c309818d029a1bcc5e083872a2a2d3c1cd8dfc831b184c26f86f70e020534379815d048e20741078d05031a54545a797150737230c139840b0735184e26f87012761137e5b784de8b6b01348dc814089bf0574ab08247103620743f2820f06a65454350938b1192341454189650d1e1dcc353846b08ce52dc85e92c70e3608321f0c35517650f0e53a8b6a870311ac2da43238fba1dcc86c82890e362a2a0aec15d2c350b9e3b98d10840b08141df8bb8840b2d9c1e18b5282bb028c92687e5040a0e040ae828908564e849e3926d075e1dcc10582e719de56ec19192c70ce90b9e215828900be4e843ec8bc319a61c4c85e415d870228dc10283e1068e0574b8a821b075610bc66786c117a505761c083e1040a2f0c85e815d0e3628dc3ec8425029e204c1f49115043e039417386e309bd05761028381178642f41f083830e360d1c0ae43e187020f843e390bd0e0a08141c083e10fb21da43e390bd0c262e9c3f6881b1682302c64d824f08ce1b123e3c7d90cba0eaa1f0c20507022f0c85e87c7029a1c041f0932e8f8f08141c08bc3217a1c6c6588ba7103a206c2398c9b19862d021c0c7e500b208143e38347014649d451f89f107022e9a4f8c4251cf20fa49a3903f23861e043ed95d513fe06221c0c81d103611cc5b9932f24b62ac460588cb07020444446909d19e925ae3df87db0b2e28f23e3c81d040a2e9c36a87dd0ed21f1a36ac7ed0da91f1e3f6881b16823414605824f20091b5640d820f16822a8c6824205840a1b543798d0f02991b5640e8a95040a1f1c5d38a37068e49d402c896b0756086cb8a8767217a10bc6678bb108ce1df436093a52ad619b44f8881b1506316c36a8cf48f8f081493a805901461f943e3896b147f0d1c1ff8d370e4a01cc3f7801b19b125aea498bc506751f1e02c9590840b01640518205103a0636380828d029a1bcc0c68b9d16822f943ec8b4f0ee6093c3e483bf06a653f4139881329c2230a102c81d0409121653282e38cda14142424205840a01645d382e30fb228dc3b487c7051210ac9368163237e30023e3ca3f0f2f206c60580930d932dbc71042e3952a2e9c10280590f2e11cc3e393c70ebe10ac127808110363414049867f25ae0b8c4af833312d61b2460047978f2e28fe12787c68f2f206c6828be516de479a102c81d040a2e9cbc483cb0676268c36d87c6840b2e9c40e82050fba1da440d847315620f2c3cb8111167a2c7c3e28e0a840b0814a4987f11346231436d8ac5147e360458c439f86a64de41cf810f2f4d0e26146838887c3496c2cb916d19da04141f04cd9868e336410d809c9a6f0d1c1ff8d0f29be0abc15381d9249e0bec7f1841f25a134463478ebe8f2f093c1e581110db60df44d188c90fe225943cb4d0f87fe0d1c3aa94de99e30a24677c0732f1d33a612780811c89338692784d899a70a24492962b3069057615382af249e05725b0c061055526364c68b60999f448c8e34ccb884a37f2661c24f0102392a654c6db10362d845c98b5d131a295a652ca832111328e3228f06925f101c497437380360dca650c7bf23b5122634a8488882b157c20a4c91900a4162646c59b214906d62b281b4921b15744864c8980a63a2253bc7d914ed2896512917298fb01648d44c7788565262634c72120d50bae17594f0959b093c56642b580920ad24c4c7031311319614a8d0e89e3130c2784c5d83123eb25ebc7db17ad31463d79626870b509c7a387fb070918363068496976f0b0c5e389f29547093c8f346e58dca17f430b8aa2835b0b0c6388bb720c6157c0d64c4d88ce42f2622cae72775094640d825094eb0f2c53a43cd87920f345284c3b88720a14add49ed93da2852611c5971dc930862c693448147028cb0d49d59036207423994b7092e2e7213cc28904f10c8e539917312c256ea051c45b0146275421587dd278e0c8c13b975c983358bc76849d58146275438a9756981310ac3ee9347238527560518c0908022752604c45b014610ac3ee93c724da25845f48c018cc20a925f8d62b306a0eba5f4c42b278e2f8e9a3975c972f19a49d04b0d87fa470a521c40127e11e863f1959d25610aa63de875905511e663b481d729b9028e02c8b6f0146083a154c64d2081028e05182a92c361d643de904103ca52aa154c0a308b62e5c154864d02a61f2402c9561103620745418c9b181633d45a084e9056609dc68286831ece1ccc3cc87a085532e5c22d80a302a6586c3e48b0d0fca2e9c40d881d150652dc5218c9b181633d415484e90b1e1c847b38bc98cfa1ac25d3c0592ac12e5e9638b0d00b2116c051961b174e2e5c10b8b38974f586cab0881b05531f944e882a9103a56dca5b4b978b3e19a44d289ca96731f9440d881d296e316c9d897051561) (q (ReplayFast.packedGroup 6 0x18c653987ea8b5b13e459a929c85930e148d98281207e4d1c3f68385212a062402c8145024e044c45492750fba1da440c865d0b5a52dc88c82c90c6238247ec48a98e0a0e1243cd4eb137920968b091191c26112a378c27518c110a641284292f06209406492c90de12096964864b242609f23f6c3850fda08049d047ed870a10ac14083850fda4b1c13e8825242509f6936827c904b464c85a48198cde4e823f6d1b30709140e28195f28fd700243928eb88faf2e6467d8c0716761b9e33f90fe88cf1ecc3db8a62870b4254a59413d85121f7486c83231ed21dcc38d8755205204f41c2413b88ce243c56c4129991a04a409d85c0878f310c55983c7173d1a66aab8bae8aef093c657431f975e1bd45d442818aee0a0402c831f2d52058c93a87dd042e1da43ce8127296e245c33f86310dea20845cf8b43160a42e46064631975e33cc74d8ebd16224e7c60845718cfe22a218fc5770f3a15dc93a81270aee0a0402c8631063e425434d80090ae220843f58c79131233922b8c69b00121c943f687d6863f016434d857127e61bcc9e390bd0ebe0c7c5c18cc1165a32b41278698863f1bcc02c86e710422e2465a8b2116621f2c127831e8ae31c94004857119a918c62bb81638512058c9e3821b0efd15dea5996a90aee0a043188c17104620842348c248c6318c423490bc8ae345cc6638c67196e334423c8571145a3f347ff8fd28fdb33542348c8a8aef0a04a5996a90aed1fae6398b9b19be2cf412789e48faf34346458cd50c0e3f0a2bbc7d70fee15dc9a990bd0de61fac4118821187a30b44c48c248fd718c43f5940712ce24c48348ce3104a30ba3f5cc4b104a3412318c63118510f365cf925717150d9e3ee83cc85031fac09a9615218e20148928367050231da3f5d61524ea585440c87ed2c2a1fac3df87dd218e4f1c215926d27420bac3ce880512c20ec49238e3902c6511432086749033192c954926d27424ae480e47edac2a0ede109821b14ca4f1a095c12b1a1a31d46454243848604e2075c64b076e03aa3f5c2172c2909f633a93a0824f0164ab0827d0796049a3e4c2892a2109f602c827c8f8f32545c646cba4da4e8436586748f3f0134138427d8fda09f23cec42727421d8e10d8e6a84fb09f41ed87630d4e1f9440d881d2ac252dc2398cf50f3e2d023b1d61b172e09f41ed961b0d4e1d8c3bbc3f5218d1d8e40e881b0fca5584a5b8c5b08e62d04605824f273d1b96a2f840f033109f634d86a704fa0f6cb0d86e50e0b49b4378d01d27411b9634d87dd085649b49d092550cde05748b08c0105024a0a096c725131504860b387e32ce20484096802b08aa121c2f646db86ce0a0465c427da3be165c2dd87bf02ce1f8c0ae827d18f91946061857d0ca11b163628b9c8dab5f3c80846c587923102353d2752c351a7601793fa879f519427e83ce879b10cc4fe43c3879a0f0a2d6c02506ce0a04aad458385fa4b4415244c5a14a23a4ba9449787c2586a1fdc7530c9e0feca7c85ac87c30164049420d99661dda049c0930e0a42f40a686f3031a1a743ec8a37041a086444a43258fb6165c2c140b1842208643a9864f08023fdc9e682e722fd024e5b78092812b1c6c1924093831a125c32780930f7e506c049818d012a02c43d793d2816310043b64095831a086410b821101261efc24b8401201e1a6c2169155012a1f6c7358c5f0d4e4af204ac18d0432024c24b9155080210b410b821102e602c43ec8a771382184c40885610a661f640c6864f012a077c0ea89b5142e0a0c37840b181261efc0c684970802403c3b5821707c20cec20584c50f5e471408780b0898b06341088497085a024c3df876b0d361f942008217201e0f848d191390432455430984c50a65184e1178f5a898b063404984970c9e077c2e043e18fca1e743728605182a562a058c81b1342233c4d188c5162a1b6c3628b5d131a2e4a049c18d092e193c20080930eb6506c9e687ab05da184c05842ed880210945f988792a92496440940b18802193c3ad93cd0cba4e4c1768f8e8127063420084970c9e085c049880714963672049c18d042e292c24b82190ea602c436a87c90fb620547358669146e024c19d87c713461a6c262881d17c2206c1f087628f93063410b84970ea6381c19d89a3098a269c40e869b16722f823cbc5610ac6205a36ac497031a02c43a987fb0432085c108843f038e1a6c9079155216e1e5c0e981d50f922f5c2af86d48f93381c7528f1b1ce63d847bb803711bd1e5e0c6821922aa14f424b8753241e10b43fd8217042210fc34d87971cd6317c2f786a782da041435347c7934e2a0a3cbc18d01621d4c85b840b1c0e5c3419d8edd1ec23c347bb89a31342014c0f7807b0612233c65490b101a6036c739852f1f4d1b56b7086c1234e4bcc28346c592fa1b6c4c78a4914ae11f452a46a78d82141a262c98f0db61312309c21904220d1c9c982bf019a13e4b1441ad835a39fa2d6c4ff2b61125e0c68497042e206c99795fb24b5125eab083870126207440d833b13461b6c462818d0fca4adc5a094b7041e193483983530eaa342434091d085db08dc876418d80b20632173c75314ca2dda0c6cb6f2c360b9c0a687050de6063485e869d0ee61a3c1d1820d8ee61a3c10642e780b2063417687bf0c96506c173956107c3206c40e820f25ee) (ReplayFast.packedGroup 6 0x1a3415e89ce8d1b1a3434488b72c925c52085c265021525de98e8bae92db1c7ca5947d398e22f1c3e94537822214dc6c0462f8562282c31749679466125c08947e180be2d921ddcad7022e2f52102c05f040a2e545ee83bb1861118631c96f8863f0c7c5d24281850211822d3c01b2e99168602f93911a2d0edebcc8ecf1c310e964bb870c86631e142ba426797ea024c5f540ef80b20edc19192fb0ea20cc422d931900b20c8c0b192fb0ea21a243de87e30eee017c014801d0b423fec07783a50fc2169c133845b1eae15fc15092c50c2b185485e47e18ea21a243de948d2e563d5a077c01d0f7a2a043a8868901de1f8c4b3802908562da41d784570fc21d1a4b3c02b227e25b2492cf2b1ef60b6c73b490f87ea3f7a154c055116e427c1a38265055206e222cc40108b123a6848910c91bf10941fa96230eb2204caa488df18d60304194830122d2401a46fd623238522a608b96ae8e770acca58910c891f123c39d48719c520e441cb8e4e8e971d2c6494829847221c2412c15305990c667998ddd1f0a39a418c8f908783017c1e0481980be29c21fdc23700b209c20d6c3f9084a06b45db412187f613fcb148120818b4a7c3da80c48fdb40a4bac85308fcf093c3f347eb849e47ba3f3c05916bd1f8642c829508b51f5e29f8515135d1f1606d90af226e0b4c289966689030be424047a18a4658123cecdeb1b9e061c0be8dd48e8b4eec28446db9f262762362c94f0145169e13292148aa31f742158bf127410c8e2d383230aa1169e13985a704e620a402f83230c1e3a9436291b304a11b1641491b30225199653c80a28aa346cc0a2449f8612439a139c49f2d52017c3ee90c7278e10ac9d091b30ebe2fc46698273064606246488ea50aa2044c51987c5051a3d243f84607af7a2912233c7af08cd127e3ee842b27422fc41428cd324da127c85e91b300be080488a97850c2918062b2916a8bff009400c827080bf016402f45db9a0e343467b8b791db2342a22cc7bd0bb509763ac868d04ba1aca22ad3330e0d090e81582428883098c17d43c98562563a1e3c3c72a565eb21e3c3c91a2d01b63ac87bd2081017e02f806d105252ca02fc06d00be17fa036d27500d90f0e04d804b2edd0da615086b2851337e48d04279a5ca5c8c24e84590c7505a644b80e129fe0aba090c7570d12116c27f85e880db09e4036828906d21c841e3816907861b6cb3881211da64034980826b08aa4a4c88a929482d30f1c3ce836905120f1c59787e300da05a49b043c7a02652cc14485a706d309e4036860123150a2602f924d00d909e640e806c82d31ef43f093fd2ab2299c14486870cca028a036d01300be1b14681860118f21c845cf8b431a1a01b413c8b2f1a0e05a468587610d0630343eb8355056601cc36d879d024230ec20e900d25d6132c62184410f023d72036d0130d8a2e7c3008c7900be340c67285a7078e181c5978cc71a1616340368d0702d21d143e58683260a3032036c7dd06d201b23a2cd0b1a1a2d0c683816908fa3032362c74520261b143d08b2f04f21f5c3ce94b28faf404c3f19361296505a63ee81688e8b404c3a287a12966169e39087bd0fba431c9e3842b24da200c19887051b6254ec00c962b0b4e1a244b047a18c02404cac34745a0261b1602f846c8ccb1f241d89319020e474a1b4d3fd05120da498c460798d21a4c9fe87e70d0e096c8b346018e8a181c3d086c50e8a181c14687a100be34045ce81630796341455893c7274246cc3ce875f0ca62c0c67183230c0211e4662866512522f6a1e4cba30792311a3a2c81d0c0f1e8480986071a191a6602595208c0f1e848098baf0fae1e848098607172e1d1434c46078f42404c3f5805f1a2e33cca598cd50c0e4e848d981630ca64c7483f8d188fd71e8480987eb172e19a4bba86988fd7404c19194b28faf404c3d087d7296633fc3ee90c70ed246cc0b18803100a304458887050f3a2b045f48e150d124bec66a8597214652fa3ebc05f1a2d0f3e34483cf0e2a2b521e7d1df079d1e8640d87a0879f1a2432590352b1a09ac7f28a17079e26c23d0c82120262e7ca59805f1a061ef43eb87e3218e10ac9d0876923661e745cb81631006194c6068b0515662fa467b81a102221a243d087b7213a3d5c44284e32c2d1f5e02f8d03094633941919173198e16349d091b302c6194c5828d072132045c9b44323a58e1c1209ec28906461dcc7b487fb274a158409e416986ca10cc5864163a74210ac3ee81630e2a05a2389cc8d0e324cd485246318d120e8a2edc64f22ed14de83c81d0870b4ae46634315833643c2164d14308950a060008c4f05b63a5a0b5cac902222912093c1a1173102463aa80911062091c18282fd00fe0ac40e892812395024646188cb11ba22348e581d1056201fc8c6408d81222d3202fc38523660e1409382810fda023402f869b18121f84a4881330e3610ac9d08169924a2f3c2f08cd280bf02341c2828102d21f84144842b24da4e8451b892500be334c0b58713259e20920b4c281181102361c291b305920e145cb87ed00b20a040a282c90fc60e14093869b0dda49d49e3842b2742431cbc1877314ca200c3ff880501be03b484a8113296e18c4000808d122e1cd433f816928861bd45524169862a1f5a046c7e304d2023429b917d227e05a42ed94630761))) (q (ReplayFast.packedGroup 6 0xc8c0b9424b9e7a010479d81771e6a0054727824b1d2650dc02284a309aa134402c8f411e6e113c14582cd038e074c78183312e4e03c408080fb1d8e07bc2e683ed0c4651740d38bab222a21fc441843f068a43ac45f8f3108fe2f2c12f83291e5d0fb60208f3b07da155c81e43ed9e7a17bc3fc81ba8663074c7818f35089e015c79e80151c9e00ec03b80411e76457cafd92c70452407c4e28f3f1d8e2ab407b96d2859b05140a081010b710a2e02c81e1207e051426292ee84973cf40208f3b1e6a02fc087817d1d8e07f480b8f0f0496193c1458f392616437a145cf3d002a393c0bb85191aa6404c506424b82ee043c79e817d1d8e405c05f81fd27ea2bcc00a81eb218e594a00ac0411e7605dc12581df03ca078c74980150a26149c2978f391e6a11441458dd9279e128c2688f3d2ea63cdc2a396b511ee24048de945b08f50a2e12581df0661005612581df1d260054145425585e60aaa00ac24b03aa3c0c03c81df1d2603d40208f3b02ee02fc9e78043094613542688f351e1e3cf47a08f370b5e015c22780151e62161412a85590f0e3d0a125c177017e087c1258dd900a2010479d8f3502ee07b40fd820103fe07f47818f3f1e663b1c03c81791d2648cc2068f310a26149c06b830d1e7211442a488550965092e0bb8043249e016479e84c5028a405c749817d1d8d01060bb80bf0082092c16683ed1bb2493c44b899b068e08821f6c24b02ee02fc10f82cd049601040bb81ff03fa3b1c1108179216a112474942cd8496159c79b8057008205dc05f821f044207b40fd820103fe10fc7818f3f1e6601e4166889723e20b4c54b8f30859b02fc0bb824b043e07f47638221008235dc6ec81791d2646ec206424b8082077c749828b0082077c749824b15e63b1c0be8f3c849705dc02093cf0946010c0ef8e9303aa3c0c07a81e303ca071c2b38f3700ae35dc240824b242e111c14e8347068a4b747998f1507da45ec01e82cd1e6a13cc797424b9e8210fc79b854100ae3cc406d879304963d0c12f86eb21b63414460897910b512060bb8041279e128c0ef8e9303aa3c0c07a8079038e159c79b87231e1e3cf4a2d811e849707540f181e503be1bcc1538f3101b63a4c78180f5038e35dc22584812046144c79f81f31369039e8a680e71e7e189479c411f80ae0a8479a8f15089e00fc2d786ef120623e4860882b1c66092c08f4567808205dc2b380591e7a0ad4749817d1d8e2bcc02080bf02ee159c9e784d300b20ad47498f3d02fa3b1c80b81d51e0601e478781fd1e6a16bc7a084a30ff2062424585e122de458479f83071e62150c0f986770f2627e43e2456780820a2c74981df02ee02fc2b381fd043d159e5428dd888e30c8c5794331931a3a4a145c98d1bb101060208f3484ab1fe40d8d32f0515021e06a91130109016e2638f3c8083393c06a8177017e146c02084a3094a12f425d8f371bb23d04150807505463c5400e8f3105b6395ca37884f1e8622fc18798428083393c02080871bb2146c01d80d50e16016c9178845124e4ffa043c0411bb23cc472789d10a36212c48a89231166395c5c382d305ae3c547a18f2f046e26dc19482cb1e721c9c46d40419c9e010400e8047008a3c5474980871e821a7c28d803b036223ec23a85af1e7906c60bb884b1442071c0e481b11e05021e28d825505463cc472b8851124e2e1c7a1946f010d01067278177017e01d4020825589a6021e79e928d1e6d0106727851b007603547a08041053a3c5434f80871e861e14198892311f625d423a870f0c223cf2043cf4102ee02fc03a80410e16393c14e8f15010e1a7c02c851b0076159c6bb914d0e6e224c47d84712d9a11d42268013089e3ce42d5825304aa3cdc567811524063a4c77f92908e6f146c06a89230f1e15d2385c5450a863d0c8a68f3e810f07ec7a0869f0a3600ec0bb80871442212c8a1889311f6074c23884751d26004c08a8254810f07ec0bb80bf0e1501067a080591c9e146c06a8177017e3cc4153879300823c0c0fd80870aea24844248a210e17071c10f40878ace05dc05f85450a8214fc2a18f431e6e3ce479f845708c2601c4cd87370a7501063c9851b01aa05dc05f80410e162e1c2ba8f391e8614f42a180211e7e3ccc11793470652071c4268f2e8083146c01d80d51246248447d88491442021c0e381c905a60b5c7498f2f028a0fec2d5869b08e9005614e93371e2a3cbc020869f045a00524dac0791e823cc415387930f8a15d4186830912423ccc797887d046e0bbc8d690708e57146c39549a780b205124c7c059028d26360c38f3c8e87103c311863913d63ce205fc9b501ca376479e89a701da3cec05f8f350e8605dc5428187251a3a4c79b85e11b891d0e79a898f0186269c060911d1e6203946ec8f3d131a03b479d8af9223620ec42282d305b60b5c47a89271e2a3cbc89d92791e861c9c3a18b751e710cc62a28330934f03b479d8f3f134e19dc79e498f81da263c79d49d1907e2bd24dec5151e69269e4d389b581be393a4d3c0ed1e763cfc2a1898d01ca3764017922f131f146c79a498d81da3cec79e84c701ca37624c5c80f1e6525f66a7880692db085c03a45cfa836086410887a714ca0e8a10ec27f0a01043610e85cf230245bc086410b84ca042cbb7468d80be3eb2085c05502161eb4344896d116e) (q (ReplayFast.packedGroup 6 0x2fc02684a300b21c840a48585004a144c13882d32235018622484a31c9e005457c883b10d6119c00f8553017e04bc0128019004e03ec07e8ec71e0622842e18b6100b2161422484a3002a0184289911b05a609c4aac91a0825f01045b080591b95007e79e82891c9e010400f84ed025e119c020801f0326112426e85550512393c71e81e91aee079a276c0fb00b25412144c12f1e82010400f81930892376479a8f3908a2128c00a85e301a214640e3940d0d3e3c540269014825f010400f81931bb23cd479c845108ce11242518015099e3cdc2a382891c9e2be428c812f1076170c2e388f51e7e13b42ab820b28a90a260ef80490082405400fcf3908ce11242518015017e3b1c14484cf09aa3cf479b8dd90b9a13cc09796bb1c9e241c1f190370a26228456f8f030c4607ec00f42899e723cd422484a31e823cf41448049008a01347278dd91e2a1a7ca0542899d8e119c22480410a5a170c2e485cd1e7e3cdc268852f222a247402c8a37051114be6ec84f31e7114b67638f3908ce112425180150a5a134479b96bb120e40dc4508f0303a6005422484a308ce134479b96bb120e40dc4508f030082065c914452d9d8e3ce479a84670892128c0208015017e376426e80350aaa13cc296883b10d62284781929b03f648f43c592628a5b376400a806889e73cd400a81c70bc6077c72744b38a261612233c4671e6911ee2b280cc82af2404435847b0022055a233cf3b09663cfc2a18f3d0cee005405f84671d8e172427981f71e06074c20781fb0c46087c32f819712a2376441f8d9889e712cc79f8f3d1e76119c76385c90a8619dc22484a3008200540f98e4109e621d481b8f371286255c420861f0cbe366431186251bb23ce40cb84d320a62a747a09367150208c2233c041017e06440fe8193043e119c6ec44b39e7a3cec2248041002a08042968ec70966065cbc29497038e077c0e981891c9e3c0c2e18a21108e2282259c0bf008211242968ec71e7600546ec84d908ce36642b0883b10d623d43a18f031142170c02c8df90966481a296c9c5157e064e07d80450326263a279cbf90ddd119e00a81c703be27ec7274449a076404c79a8f3d1bb2130485d40418bde37640208f3b1e7a11242338f370a5a3b1c29785ab002a3cd49638d99107621ac1f685490b8613ca1f6c0151b32211449388411282186c3eb85c307d917be224903a8a5f131c81d8dd88a5b3cf40208f3b0a5a12e479a452d9e7a010479d844908ce3cdc2f78f3f0cee005453f8131032614bc6ec852d205117be96390448a5f3ce479f8a9118de517cb6f452d9e7a010479d84c708ce3cdc22480150bc23cfc33b819114fd13ce450840f1e05119e79e80411e7612b485e84499e7a010479d85ab0946119c2248f35258e159c79b84d909e614b42978e4e89e7173427981931d8d159e00a84d31bb2366442289270a921f5c79c972320121b3c2898f430a8a26ba297d2c71e6a112423384a31e7a010479d85ab002a14bc79b84d31bb2366442089410c36152633b8f3f0ac24072297cf3509463cf40208f3b0b56005423b86ef09b2241c4a0861b0cee3cfc0cb820103be5e12224d5fb0082119c2248f3723be170c2518f3b0b5602fc1f18e4f1e6a14b6377803b0a361b52224d1df09463cec2d58015017e134c6ec8f35258e57ec01a8d9920120f8c41e8f391b8e23e4224446788ce010494a44b38402033451b822288cf010423384b289e7171c2e68f3f27023b1a259cf3d1e76005479a84e1258e135c8048f390a2a2a2433b8f3f0402158433a95fb2f09119e7a08f3d0082005432590a523be320c90287af1fca3cd427087f700b20b344e6860508ce3c5414e82371e623cbc16b82b51c9d119e34f87110c0d048e09197c31571048e37b812287db40a479c40839b32145422893f91079010605f80831e6a01042968f371e7a129c85e40419e6a12cc79c8451010616ac00a80bf09463cf4020813702620f8c727803b0a3211bc47b88ff1202211457c8dd909a22d5479b8c131d8d01062598f3907da4b1c79e8f3501060054020901309e6119c7278519151217f45464467802a020c2598f39258e0fb402084f31e7a02fc6bb81e90b72119c2c295d30aaa30dc76344f3950e2a6a1f6c4a31e6a11442d580150b86484c0f48e4f0076146423788f711fe240442296bb15f23cdc2688dd880833cf479c80bf2026010426a84cf1bb20fb479b4041802a02fc7a08a81169e161402085570aaa3cfc2e38f368967020c240c0bf0aa616121f6c3ed08ff3cfc2ab858487db00542e3824b081a393a041c0831e6e1554646864b214a4b1c3d98597094261dc9df87af0b2e0fb2224c45108dd0fb605f901f00422052125c4b5025d05864508f02825f5f5c57c40839e7a005479a90a5258e165c80f840f138a3cfc7818ec70b922fe4556404195422a7c5534015817e05dc0208f3b002a393c1258dd9150a07f479e81871d26020c79889c521921f8c07d821f044a071c0e9843f1e060fb47999247025e21347138f2f25de45748ef8f432612058478a43ed8496376479e81871d2602fc0bb8a8503fa089421590c88107092c6ec8a851e7a061c74989c521921f8c07d81fd002a393c06880411e7605dc05f821f1cc2071c0e98f33248e04bc7818e27223e4bbc79791df01064c2478a433180b2) (ReplayFast.packedGroup 6 0x3d405c8e4f1e7a005405f8d77013a071c8db886110f60794053850d146a5bec31181a7015207bc0f888631d8e3ccc6ec91d322e9029e2038d772c590296053887f107e219479a80bf045e02942ae801f1d26004c78180f50172393c79e8015236e071c0688dd91b323cec084c5270b0903460218897249e0af427d836d208d029e10080bf045e029431183d5003e3a4c0098f0301ea06ac0d481f1038e3ccc2108222814b157405c8e4f1e7a007c7498015017e3cd41178201014a409c82982410a1a009c79b8f3b0a265ad447b88ff12022114b6286ef1b323b1c2e18dd9032a05ba052c727003e3a4c79e80b91c9e3cd42d7803f07ee0f540098f0301ea005405f8307058a3cbc052811b10c244048f581bd05723ccc114822d05a6444478a947705e9029605c8e4f017e071c052809d003a5be2052c0130172393c0e384fd014a1ed41b683d70086012c15240a5858a0fcc94f83210d32225c15240138172393c79e80bf01a23cec0528f3f0aba18e410380cd060e3cd425c8013038e27740e08019004e042404e809b13ae49f428982d322220c847a18f310a8a1e34b68401381a23cec79e80b91c9e029479f855d0c723cd425c801f1d2616bc01f8207017e033400a80a71d8e03cc8db886110d2440448088ff2d8a3cdc80498070a2611bc00981bd03aa38420dec727060e0f5416282bb1e5d029e0528f3f0172393c0ea96b8814b02e472781d5014a02e472784e301a23cec0868f3d0cee007c749924f1e6a5d4c2d78aee814b02e472784e301a23cec08680431e7a19dc2a1801f1d26005405f81c7249e144c79a803f0b5e12e40528573124643ac43788fb127e2ab4568846f08ea188479b8ec7089a06342ad924b0bca44fc21840a581a23cec79e80b91c9e071c271810d249e3cd425c801f1d2600fc28988970cee150c0cd8015014e029406d8f31202e0ba48798ec71e5e3c542e4822d144e164c4a2410d9bb203640fc40d18172393c27180bf1aee154c29380d11e7e043431981bd038e493c04e947f1bb207e400e80d70a163cc43aa921724c506f60fd810d0c66007c95c80bf0172393c29385531e7a3a4c0e2809d28fe53b400c801d1e6a05740de850b0b5e2bdc1fc87552379071605c81d51c9d043605c8e4f03aa5aca068c5270c72081c2308241004e007434a81c5013e299493f40b99e7a007c74980b91bb2034408681e71e05043605c8dd9002a3cf40868f37096a2be4420894109c60fb479f801f1d2618e417c901f1e6a170c2d797d085f3138c05c83ed1e7e18e408682010aba00440e38fe92d7240f2086c4e301720fb479f8201017e08bc2ae8dd91e7a007c22b82f91e0618e4c0384350022071c7f481bf03825ae400c8109058a0664913810c886b601c31c820108ba4114532819914da2eaa17cc0d1003e3a4c0f3c1c908be3cd205cc0b903ce134422441e78172156c79e801f1d2602fc79d8011038e0724781901723023b1c0f38f3f300e18e481784351c21079e06a85430b920be205ccf351e6e3cf405c811d1d8e007c749846703ce460c79f411d9e7a007c7498015017e07f40ca8075003205bc79a92af286102e679b8f3d003e3a4c00a84a303ce135479a8f410b5e02e47638195023a3cfc2e38aad1206241c86089411cb61874781828d2ca504760ca8bab202e1fe47878a99051a05341f08a81152502e679b844f003e3a4c2d78057006e01dc00a80bf01e617342338f3f040212049ed94810172097cb26811d0b022854436887506ae3cbc47c8943045a38cc350861c890316bcbe9890688cf2b4481c8aac83cf3cdc79e801f1d26005479d8011038e072478190171d8e119c79f867703cd119e31c855d0a1e40f20f3c54103ee079a224c0bf0ab6161a1f6cdd901a207e212ac5272986133c2688dd901ae095479843e388ae481c05f877e83f33cf479c801f1d2637640188015017e07e479d84c70cee150c032913110762104422890110d624444a0892715a215cc763851307c63cd42d78aad0c363cdc2e194d107da5c8c39384e10d6e1b3c0fe8f43019a0c1cb8b43e39e72157c3c48f4283f33cf46ec80bf0aa616142a9801f1d2600c400a80bf1aee144c29385230a4a393c79a84c100ca07a441d81c70392410c4358f0315a246049318ec7060e10fcb5b924b1e660f540fc841880233cec79a801109723cf2008cf3b1e6a005400f8e931e7a2884425886501aa16bc8db80110e550f362568f3c85f301dc00f8e93002a02fc07981f7120a0c1c8c042898bc240a20f3c0f30cc5076e55695c1236d0586a76815c828740940ca8330815b05140a1804d206101866bb82f8808312d479e403ba012179a00fc0151aee010422484a308ce3cd400f8061038e079c28985271c9e00ec0f48dd909a2064c79e8f371d8e17340568085109621bc4508f0303b61e82056c44908ce00542518061038e079c289801f0a4e393c79a803b03d237642688f371e7a01040c98ec70b9a02b49ed890703a640dc0b041e995f203448ff41e788ce120400f414997020f32030c01f08ce02fc030852707c501860308dd90082269c0398448825f01cc0c440619e6a11242338061099e3cdc2518e4f002a2be441d89011e7a2ab479f883d1092007c2a980bf025e3c542c285132236395c5678f310402447a097c44908ce005400f85530082))))) (q (q (q (ReplayFast.packedGroup 6 0x171c79f8223043e010c79d8557203e4ae4809848f22aa012c0af8367218e491c945404b83fa004c00f8e93017e5ce40ba92e700323c0c93381c9013a393a021cf371e7a00dc01e90171bb212d42e38f3f0b86012a01ec03d1bb2170c01b8f37003e3cf425a85c71e7e015c00c9835167e085c027924700860192027c04f1e6d015e79b8f3d0b8e3cfc01e8dd90b86015c79b8f3d096a00dc0fe80652e723cdc923804f809e3cec025c04b1e69019679e90131449015e2e1803703fa015c10b855102e5015e2e1803d1e6e071c01b81fd0026007c05f8225010a5ce40ba92e70b62009401380f11806015c324864080af3cf42e38f3f0b8a172c6ec84b5003e3a4c01885c300263ce4229805700fa005480f90131e76052406c8065107620f4480882721825cf43428357023620d44ca85f30bee230c468839f17cd021601e8f371e7a171c79f8043248e1364027c4392229010e79b8f3d0b8e3cfc01e8dd9096a007c7498031038e005405f80431c9e00440f485570965010e79b8f3d0b8e3cfc01e85c3002607545088641203e136201ec5c3006e07f400f819502e64b8c23840379e6e3b1c7b98ec71e6e00dc79f801f1d263cf42338f34806f3cdc0098f391d8e010c053804f10da244c5be862310e623c4424887d2d7602fc100803d142a3cbc01b810d101e3ccc0428f03037e384400c802707ea456a042c313087e07bc1ec8418806f071c01b80891e0500de0e3801f1d2607548a68e4f1e6200dc06980848113080405f8a151e5e007c74980f323d2262a01ecf3700263ce422985471d8e010c0538483009e21b448984ef0e4e21cc47890c110925aec050801f1d2603cc02b807d002a35dc7a1825f271a1d947a082a11e2a00f4415822901a23c0c0f78109021a071c08c8a0904920f5404482cf0172393a084c109084a5922084c43f1e6610641ea82cf05a20ffc18e844a81a3015c0098f3900fa007c74980f308a600f441582290402151c48984ef0e4e2df431184a3017e029479981f501a20424086c91d079a3cea084c01f1d2600f48608849002a071c0ea81191c9e092404440d1887e10641ea9663038200644b640a587ce5922027c0131e723cdc7638043014e114c2a384830142007c74980f300ae01f400a80bf1aee5934bce944d11425f240f6838b1e7e3c0c799911104be3d041508f15007a02942778915105a08a41168f2f072a4b84891832707ce4b7c22384450cda20340e0804f01730bc48b440a5817e44440098d770e4e0292053c01f1d2603cc0098f3908a6151c00a80bf1aee240c4838913206e13bca2688a12f921c9c79f8f031e664444052d38d072a0f9c4068a3c81433b1c79b80131e72007c74980151bb200c4050938f014a5aea050cec71ee63cda025c20100263ce42a380151b32036441d884524a223d44938b7513d652243b086232bae3d0a021c01f1d263b1c07980131e723cdc2a38015017e144c0508f3b1e6a14647278043271e012c23f40a5920e242c81b88451f165932021c01f1d2603cc0098f390a8e0054021924f1426071c7818f3d03de129c2e691b702ae2182050c013137a3ce204cc0f51e05018605f87930f0a3cc49308f42809751342e9887512164772009cf3500c2071c04c84570ab6004c781804b1e7e07cc00f8e9301ea02e47278f3d002a00fc2d791b710c221a443d88ff1286069c0d2862307aa142482985130a4e3cec25c86770c3611d431085c3092e04f4b9140618172393c030804300963cfc79e801f1d26005405f809d0a4e3cec79a84b90cee16bc050861b0b92405c76340a18cee150c25c8043017e0274289801f1d2624f449f886b12462b442b98ec701b648c479840998172393c030804300963cfc79e801f1d2602fc79b85c70132027428985271e763cd437797cf2d6902660258f3f1e7a3cdc00f8e9300263c0c07a8015038e076c79a406180963cfc05c8e4f09c602fc0868f3b0aa60422025c01f1d2602e47278f3d002a02fc6bb80a10a26149c294852b1e763cd4025809900c237646cc883d11f25ad479b822f040251640cc82890bc213841cc83e30ace1b4c2018ed280c3028405c8e4f0096026479a85271e76144c79e801f1d26018479b96b511ee2404b6286ef1d8e170c105814280c3028405c8e4f0096026400f8e931e7a3cd42d7803f0a4e3cec25c97530a5614a428980a500263c0c07a801508ae018478a80a7236e2b8c43484d311fe3d0434f8474814f3cd479e8f3b0972144c03c80bf1aee0804a2c81951d8e014c0f780a709a60a8ca378f3117ee3d0a053c01f1d263c5479e8f350b5e5d4c7a086b50ff21a7c6668bff029a06842c48cba80c3028405c8e4f009614a4030404b803e3a4c05c8e4f01423cd42938f3b2ea614ac28980131e0603d405f8d77009645a404d404b803e3a4c79e85af007e12e400a801d0086012c6ec8f151b3220f447c90c12d6a11d49158f37049e28ec593819919de46c2050c55d003e3a4c0098f0301ea02e47278f3d002a02fc79a80a70142027cb3381c7003a37648db845f0a12218405486232399029e00f8e931e6a00fc0098f0301ea01e405c8e4f1e7a005405f82d3014e0074021804b2b72376478a872700a213041178307057e3cbc11682b7114e20fc4168d9900ca113c79d82551e6d029e79a86350aba007c74980131e06) (q (ReplayFast.packedGroup 6 0x85c20f94f125721bb4a2f86e50f5e0ebc14b90b50b7d0f5e3ee83f92aa210ccaa794d9040e27b44094389a21a07b2057c6f1015d062e091810f00b2015c08881150572062c16e8123122e016402b838907ae345c33f864d255233cc1a98d0d07c64ae467f43e3aa36050c313888087af245c37a88ea8713252448b86f517ea0b748d994b28573048c02c8057022a062c088810f0dfe0ae45f7870107110ae632692a907ae0ae455b86fb19cd0ae632692a90572048a1ebc1230e022c220a8c1510e020f5c5f7415187c60e240a88ce687c71bdc37d838907af054455b42dda8862c2a0e2d753031707140c597b3092e1bec664412382462aec55a81b38e02245a07ec1b305b902b607e923d03a602b21e6c6f511e50f0623595e0875b245c02f83e110310e7e1cf87d107310e7e8468399841e2f9a1cacb1b07c22c721c3d283249d0e16392837380e613621b6c0c30ef20102116c309045a4c3a1b3d01314de0d6640e81ec859b0b342e043578e32028a198c4791f890cbe1a9908683d300bc0f440d581aa4c32193c59b0a0504a6326812882771be409d4321870e1cd218fc05f29250c7660e8c1e814f1f94053431b96da20ca189c02506e50c1eab08bae800b1dd400242f982ee02e41e283bd0ff203c2178c05f14310ba64d2919e85bb1ef456d42d18f5a10f2167c7bd065d0b1602f8a5a857b309c27b42bb822e163c0d091c92d5a4a8a15cc38b110d042e132810b01450ade30685d683bb0ffc1619549084a06b45e381dd07dd0a261a388b704ca5b9212ac05f0759092eab09013173d01963b987d9291e0192120c21904021dfa112c05f07c20eb20f8c10f022e0e1201fc24f0d020d541599109278a118c46488c3007e22c44c088dd13ce0b7439787332396034c0e485190636152c0f890d682e705cc07842238fb63b02106cae7221d082e11788770c0107ee8e094b283f34dc471a965a83e7045c2eb41ed9e32404c60641e78dea245a0f2d3190549078e3c88afe83b7291458b81151665071614697b2837b2c8c32b81ab980a29bc0a88bb4806b00bc01a8e7c8353017c61c41a79f722eba0d2ccf320ea2fd20b9c05f077a2f9a07ac0f51639057e1ff962c82af03c402c94b30f7e208467981571956057c5fa814320ea0ef48eb84e9126e2c4465288c50c9a100483995152c5a1d4475e8d1682bf016419194b282af208467980f100b252cc3df864b283640b40ab832317e9055e83a83bd23ae24dc58888c508b2579c68b4143ab9a41d209ec11116090486b1280a2823f1584989411d93821612068c9f720262962053c0d1014d046e57e80812f9904661dd8b5e821b2a34b9b8a388213097c70640f58fce2fb2079c1891d4903c602c95b481d70acc1ac87cd0d061d8423e896f0839039e3de81530f32243a06dc0d901720ef41e280592b29036605c87f9017e0ef41e28059173d02fe02f8ab32926016452840b980be02e405f80d90ff22f9a06cc05f079601645ab40d180be0f8452940bf80b202e43fc805f017e0f2c2ee40bf80be1fe4ab08b5e8173017c05c805f18fd02e63fc8a68816b017c5bf83bd179902a608993a8814f01641e04065946e0192050c121016902661fa82bd08420fba049c7e500be024c44f408994c2026ca6280ea810b017c44f408382da041428340658d0e1d4456393270d6501862c78fec80775dfc01d405b80520074138405797420c7a027c0d725da00cc89e404b841a1dc2021cde11bd10106536919e807b346c65592c319fd00de2b1855909ad004e0098036803f3d3c7eb86c31f8d00567a886bf1f91004eb6e8c6280233cd401e84a3003e3a4c01b8dd900620054008883d00d1004600f8e931e7a16bc00a80371bb2004c79c8451002200f401884a301063cec2678f4109e23c5405f88f9218211bc28985191c9e53b40e381d5013246da01ec03d1e7600dc6ec805b217900f605f9791002100de79e80371e7600440098f39003e3a4c00a8f35007e114425c85150b5e11bc89088f711fa188c47a894116ea1c9c01e84d31e820534310861d0b86152201ec01f1d263cd401f80131e72114401b8f3b0a2a3cf42d784b908de23f443388f710d644843118011002a02fc01e8a7b18aa06549348ec701e62b448db8f3f038e08042b086750ce2088a01ecf3500263ce401b8f3b1e7a12e400f8e93007e16bc89086230a2a004495797530a92315a01bcfff0023004c79c801f1d26005479b8547006e00f402181c7002201040ca8f351e7a047478785af27b6135454789031e821fcc8608a99236e0a34078917480833cdc6ec8041003e3a4c018803d00263ce479b80152fb1004600880371e6e128c08e87e88023007c7498043038e004472781d51e0603d40f181e51e7600f401b81fd1e6e004c79c80151aee5aec481887d009602a406c80db034e37647988195106e4f3c57980e7242e0a8cbb283311e864b74af28f410eae3a3a025c0131e723cec4de8037002a007c74980131e7200f479b96bb12162114ab48dd90086071c0088e4f21d6248c481891303aa3c0c07a8f3b03fa151c03e8bbb0aea3cfc0308f41023e3cf2021c03d006e004c79c8f3708a6007c7498015017e405c6ec80311e7a092c25a8e4f2d76147c48388f91e6a2504b5a85af0a26058430e403d806e07f479b8013003e02fc2e1803d1e7a) (ReplayFast.packedGroup 6 0x6e61f0924c82fb57bc80990b525de0ad44078dc702fa2dfa0d4cdc7064105f6068824b060e185c718416d868e0506af294b2827f5794a5983470b6e484c40095fb23be038c09c8b4b05fa06e41824139a42620048ef92af258e04e409f81250b2e5bf44cf85bb01c6023426f8263209e121c18885ec827f570c804837282734b1c8ef813901bb00a406e413998464abc7118327090e477c09f92130fea4abc09288010b2e5bf44cf85bb23be038c2db87bf08b60d3c09c8e23057e0b04611836f190e121cae58fe305ca0e1403982a506922bec86f40dd8eaa1a5c06e412f843600e206ec2c101b904361a382a482030a341ae835100be5584541938b2499038e93a808c81bb16543a440d98eaa4892054c0e315d502961bb824a811b4d4ca59407580ea10ac04687210d621a2c3da894f05fe116c3ee83b9102620548e191952685023604680a9014a1a2434389e926ed02a605287b52541029605284872b8a1f7459795810eae4d0440a40a58f7a58d498c40958bb63272046c42b00eb27a4a594045a96e208408a8ab280730db43ed916300821dec73540378fb6167c5cb86692066272ca3e9549102a594c104848709164a24966933d02da142c39f87fd1691001606e8039008a0a5c02c8293006e0a6c14383e301ca266cba98277202624bc10880cd000a20940a98095279e01d453981eb00323924b318141011a199c0804095a272025201bc0dd0072011414b80590526404c14d8287050600dcb3380a5038e3c3c06c880103b207ac96f810d2b5e02a2086c43f07c2028c55580a71eee3c9c739849f1ec1036678796672dda03641f080a715563a94b2c8a410db22c4a06cd01301b25bb40999667011a59644aa8188815304ccb338955025e0364752965903b50296149829700b2011401c80dd05360a1c14180372cce404c0ae80a5017205ac2e080a9021a0ef407840a58526037405296ed02ba0a5c02c804500720a6c1438283006e599c809816b0b82259c0548e9d1d4a3a4416d96da82d731b485a40db9a8a201a052c29701b500de72c8037014e0294a6f80db98da0762052ce5920263c3c0998955025e036ca5589b305f620040ec80a503d5036e03f80db15822ae45468a31154e2a6423595a520cd00de0be803710021ff48a940379e1e404c01b8305279e25540978d9d208100de787816b1cb2404c0ec8755043207fc0a68ccf0266123426b8037222a4e920bed4df249e07643aa82fb0ece59220b5ce5920263a9c0b594df12ce20042e0416b9f5a404c7878a7312aa317206ec039008a0a5c02c829320263f8c14d816b004a09fc0d482fd11721d5417d88b703b2493c06e93cf03fe45d466795ef038a06f40c58fad011205f20decea51e1e04ba0becea71f5a3b840be8fb283530a6c02c9013035206f40e2c0a701b3036406d97da837b06a414d80450526404c0de83e1038a05741008ea505723eb2100caab28921c420e2d75307c2404c0e282b915563eb20e2cea71d4a048c30881c4837b06a414d8fe3008a0a5c02c8293202606f4ba982011d4e3a7474c8e9105aa30d2100c18b03b63ca47bc82d51ec506f60d4829b1fc6011414b80590526404c21f9667037a062c0068e751ef23d8c9918a45162e0c24088904c837b0a0461a8ea6835305ac14d831282d700e414b8e7a811b076c0d44039880206f44ce81bd05360ffc1fa82c70802200c022829700b20a4c809843f003608a4357889702d6000414081411d223a7474c8ea70072034c5e588a311761c9c449814d011a094a0b5c89712ce13140ae818b001a05ac58b41bd808a20142e083ff07ea0b1c14b80590526200cb7683ff0802225c8098967050205040d4d6db1d490546100847a8283029c0d44101814e053462e4045847e0114087829700b20a4c80990c901ca40ec15a829b07b6162c3d78101028e050496393170b2e166c20081d3042200ac141827f047a03341f882fb006e05441cf901f1021054617d831b0cae003402b812302a20be40de8917124a44341aa86b923490f6e1ed88050b7232421edc29b052e016481d82b501ca4324022829307b64784b938211004a39ec809916d050e0624066848d0ece2d443ec877f21da51b44e082fb1c920e7a1f1cc6d08950f6e14b80e5133216e21cfd0130c0a24245a683e1168908fe0228059047e03fc0a3915f02810e0e2e0804505990d6e28785b886af0804bc240498092131218ed54706f504d67e28fd50d863d32098c1951d85038e5468b7f19322efc5fe4089abee04c424b924d070652bc1c1835701120c7423940898c9632340718757026a4b1c04443578262316c2fe839f06ae091c02c824b10361d645e98d091dde4b1c6828cf50d060d6a18ecc5b0bfa206c5a0805918b617f41258131073e0d5c12394fd1186421440d83532c361f9496383211a1233d42c891e509d255fc0f6413187061f9409890a525921edc36594b282631f946528059103a092c02f83db021e0e0c098815d048e0df4461908507c60c7462d43e38706207402c824b00be0f6c087813110364b1c0f683d7960659f467a431d903e20743df87e5258e0f5c3bb831c87af0f5ca6c82eb0ca64dbc61943db87061f941ed83e329650f6e1ed881d03da1a9c02c881d04960d5440d92b90fca338c5818d0919ea2d04ba991e506410f6e1ed838287c7))) (q (ReplayFast.packedGroup 6 0x4fe3ed83f52b5228a4212837902a629f433981bf2a4604fa0fec379191d07c6b8a88b7084a088a0f4c7bd183100fe3d387bd140500ae015803e83b700ac71f41c98056322205ec02b01790586015895c821b00ac87e409d83b6367203fd2c700b201fc6fc840d00be02746e395b927410276809832080ff4b1c809805900be072404e807f05023e9c752812b0a2e0a340ae8ae11f5a0a84996407f80fe05dc02c805f094601ccb388199249609740868de5269e07a204ec1c909c64b1c809805900be0584039967103320274131410d811207040a4409d843607f403994ed0a9e02746708cf1021a0d1c00e9207074e42d487c41c9a58e404c02c805f03920584039967104fe3e947d18ea10112052474d848f038215bc0f8416180be058492782811ce50586809805f2af245cc10d8fa71ce6058409541c9a58e404c02c805f03920a047d38ea51f4a04aca68828d02ba3eb415086db1f32146c5704281a02645cc2cf9579084e5dec949806f0ac219ac06641c9a026017c0399671033209fc92581c884ff534426c41c99f4a3c240e48ea084c739cc000814903e707cc247425d8a2e3e9c7518f0b0393072424742539b8e02a2121c1991f6508fe125921d03d908f60f6881d113108c646e9085034218bc93d422580b2092c67285d7190a2c12111c25d08b65922106c24f26fe540a103c1eb040e33fca4b90bc841320744d188c5014900be01793c0840f207467a42018f62387442e87d9084a1e0440b8e652ba907fe3ee836505d9023e212808f0fa507ae809881b0301079e0f382d905b635ea0f3cd6105ae358a0eecf1709d60b6478f41db82ca351207cc0f904cd073609181b10462079c15e40dd80b20c8c0c480dc817302e47d983bf00b203420e5c19f118507164048746838332745758c97192622a45fe41bd8cda306c40b40a584962ec405241ad903649ba0c6c66d223905f62f995bd01e20d5444c416daa92465c1fa8e6482d70f1c23487e0827f07040df8019027d05660d083df03962392059c6dd0e75023e2128401035a0b0c4f99063011e0fbc1038a6480fb06245399033283e01d4b29407b96fe2b4c0408b1680f34d1c88a402b8056281c40d802a80ef19547f085910f9611e42fd8d128057404c01589e3104628ba015c07900fa01dc03d9013141e00ac4dc80b3140249c44a6888f00b2274c9428217137d02ce03d9013005626e4507807900fa01dc4e189d3016641cc4df81cd128a22142c8908511ba2814316901b0fb6194caa489de805701ec0b59013141e01644e98159140202cc03c8077005628142c88655275641cc4df4159822a182c947402b80b2022c03d9013141e02cc4e980770f7e41cc01589bf0a6e2efc4ed82eb13bd01ee03c807700b205ac80989d302da277c80d88e5111a01ec4df9285039e280408792b880f701644e9816d13be406c4718981123622c403b807b0c92056451189e724ee271c51585cf13ea3e1c5174159880201643de815882db01641fa84250c6e0de4502816d137e3d1494b8173836a204a0b6c9d300f201dc05997791402045ca65928482d7404c50f415981664fc20a0c7e500b22074112412d825a586c1f091b308e504b60e3818d103a0164125824f00be0a3440d87e5025a0df4464896526e64b5cb0d93c71a0a1dcc652412d838e063440e805904961f9408781170bae1704082c805218e52ca06ec9671d490366323941a8117022c1de83c5202603c2045d01300be022c1e58bf5104205ca045d0132b25020e1c4824a807700ec06c808280774d4ca59802b81061d542db8039069600ac045925c80571efc0718083007603141b680b50eaa16dcbbc900f0a12509c24d803906964d4c015857f06024d64927812d2179031602c820c8057031404185b70f7e1d5401c900f2ef203741b69353016a038c284802b020a05b40a041058b2e1efc4079883020a088a0a0c755284e1d1c1a58755208205ac0ac8e82818b16dc82d403b810616dc80780830eaa48942cb803b0c8a16e201dc08305861d543ed85b707ba2edc2548437101e2af401d80c481071fd42db8083216605040ae826501c604e4041414181c6020c7ed8139892e4932041d4b301c61f6c09c85bb0f7e1934a0d80b5025615fc036805904320844020877f01061c940048ef902fa03348aa8141043a3ed4348826682fb032c1924141816a193403680410efe002439287bf283604ac2bf87db01c603348aa821d1f6a3d3c410839717cd04e609c814129661f6c2db95a90cd229f43b1416d804e308a0a0c1390fb616dc2cb87bf028205b400d90b3048505b6071896b02da1f6c02c80b50b2e1efc1c39283255e3b9420b885318f505b60a085b706060c0405a829d23be19e20a0c597247504fe8ad839b07dd04e6a5987db0b2e1efc3b48a3d1ba6450c10f80df2eee16e2093c12716c502d60a085b7242605b4957813f009a57ec09c9055021e038c5a58597258e477c3df901312a6016413a93d502fa03ec05390b502d60ad4145840b0a3a02d40688a390fb6141c0ee809106cd02d632c80b482fb4abc2cb8139027e01349ea80fb12a657ec2d38275242605b482a80e316964b1c8ef87bf0fb6141c0ee95ef29921d1424a80390cfa01c40be81bd0de603b427041bda026091c08781b906fa23244b286a311322ae45858bbf19f1) (q (ReplayFast.packedGroup 6 0x39c00c81010112116402e80a3029a0294123807e814b016405280ae814704040f080a2815f053402c816e8147006402e80a2814b1d5c09090350c9602bc33240a3887609f200cc10101de009c3b4810108b6040412d808904d2040400c9335003201740448269014a16a40838101004e1a2413587572b0212bca3b87e505162f4405140a58202022400c82690b464c6200cc08904d2040403286890eae009c3de80590f720dbc414958109325b9c080802700ba12bca3b8019101e46ba00cc027020202243de868900b21ee41b7962f238a1d5cac08019105217a427c87e522c60a2c10d80a382021a2404487572b0201945b6824700b2009c394825101c60344364836681130474044926d25de05c2044c101023a029405f80e700ba01645b780a3029a016412382092ac20224957881d1036043c1eb8f18823b017408080a301ce1b8401387bd00b21d4434485e926b203bc62240a581ce016405f805d0202009c08e857f02e22dbc052417180ba040405180bf29fe1f9402f926d0a1a06a208ec10100ba047493693a1278e258403a8262823b0404390814d0146096c0738247004e01fc0b880730cba086c156811d2b6614020b8c7e500b2083a052c81d029a028c123805904963c642eb80a5119624c40b882b71602247c574417180b2092c10382bb15c902fe02e81010146039c37080270f7a01640d6842b042e02fc3a886890bd231149ac40bf804e039c08080a304b609ac0d6842b03fa091c3f28059017e05c2107c2c102e107f63de805920e619347f286a90b7e58bcb1941ad8802009c3b64171829a0164525833b103a268c12593751e31039e3b48027820206b40fe8027085a202ca3b932708b5009e073805903fa04040d687dd0fb21f6c3d6805d04b2028c370825b165e4d64a3b8ca7004e2f44107825104ea3bc40b88b6f177909660fe80e7020206b43a887ad2b021acc10785e90d3242d427c944684a31d441b48a80841f1d44540829f0d6507f608081ad0f62222c3ed8aa90e2e1de405040e78202039c0808459014610040d687510f5a01742f486e126b251dca46880b053e112a0d6c7dd00b22dbc02c805d0fb61f643ee8089029a1f0c3f889a10fca207440d9561194a083c0d68c5b1c7633d20f2c03914ca0b9c3d141b9aaca20520afc813102e57540aec48905a1040608081b8825b1584c404101a4ea207440d924d025a2d0207eca7d139d02e602c8c450a2101f63df864502be328a02ec07d00ba49d40dc405d84a219a403e805d03fa016410d827280bb0164128866900fa0964128866f0cda03348aa916103ca043c03e8101052e06e412886690112112c07e8059017219bc02f805d0fba0a141fe89a309ea19841528351288a231412382f706ee3c6c9a78ac2820302e403e815d048e06e49e383fd0ef604020f2c2510cde01f413c81e5043629949e381b883cb02e412880fd00b201f40f2815d0cda09e415c85ff2e6a016ca7f95b91946372c10d82510cda1f942c2849306410ae61ff9715043620348bf41e584a219b43348279052e02240f283e1028210ac9e3896125663a9214bc66d0cde086c8aa8a65209509e6128866900fa016412cc273037102e603e8401017106be12c915522c6205c3d781af14c909662828c51112109469d081fc81430fa405041fd87c2079603e924c81fb01f41fa80b9a18e06e2050d1610ecd01f63de805900fa2e5c1bc89cb206619a494480a101462e1441486cc814311640fe407d81721c8403e407f80b2022414b407d814202e437987bd01fa290c03e92c700b21c540f280a30afe0a7c3b3807f02dd079603e87bd14864b1c02c8647274e297c0b787dd24da10ac9e3896118d61984b1581e482df02245bd40a180fa02840518bd10c61028605c80a102de15fc38a82a1143a31ea0b7c0fd0d12560205cd2c70fca3b9c39480b882cf083cab08473077e0adc85e40fd8ea20534044875701461aac05cc68d1f5a01645b7407d817246cc15f87bd0172290c39492c70fca192403e86ab08b21d4415c8a35165208440b780592612054c34d826b04b616941b780fd059e059c13c857f04b1059e0798167053a589c40681d881e7534417240b984a220043de8059017203cc5cb87db139651f48198669006e214cb29928928de105435640f3a58e0af402c81450fca03ca05cc2bd258e0b0c02c8145057e1f94752805901161d9c14f80b8857b4b1c15e42c38fca50d401b818884a34b1c02c8251258e1f9403e82bf048e016440e95610bae0c7c1be879b119a26a439487f08583022c05c42bfa58e028c3f2805908b205140fe80f3057b016412840f381e602fe045881d017d0ae65cb854c852f2dbc104c05904120cea146c7cb184107060e08b7e802b005435e86bb1e950a2e301917284af1c1c12b975a8503420c8098c2a84ff1e5c2504263ac6209f212ed5972a7626c20f0c25d174e1a1c090805d13462314123805f22120d620b3c4a31fa2380c7e184e128164afc74240e38eae1ef40d181e92c5e578c10c81e106c10176b0d825d103a206c14687e500be0cec02e8e9b24b602245e9978b24ea2d040968c6924990176215978300ba394c07190bd168201d40968d0080bb49b49e3842b218e059c85392752b76200cb32821b1cda258402e874c84bb1f743b4961a84471efc815879f0b79) (ReplayFast.packedGroup 6 0x37201bc059069a45840c69181042224ac0a280dc803f01641394005805a1c1400780272026005402c8fb3001a1c9401689170946011c1038ec3000a1de43bd8043003e016c0d1923d006e1ce4108821914c9016e3bd87791d86011c2518207001e3ecc02c843f05420a8c072918122aa00dc53290b5225a08441c181ba8087103488c81a30422493a002c027005a3b0c0079013002a3ecc0068725008610340d182a109aa134c002924f0ba23c3c0dd4043804e00b47619013001e00547d9800d0e4a245c00f80432e46134c26786590641007e007829505323f8c4d9801f2059010e761800f1f66128c800817f0376010c15184d501ca26642dc90c30351011e251800f1f660fd421283e90eee1da43b382c91d861ec414c834d05464584532888b0f2e07540bf8042806f00dc5ca8b5f024e20e201bc1112cfa2ed46078c051b0219fc0e5402d802a003480980270e4a0f749778037005a40242ce8038805b1f6c3b4800f00b200e410c80df04a5009e809821b0072086c1098a65001a00543928047001e01cc251821700b2245c10d805d004e091c14f829529da1d9c01683ff2e2a1154205915505620b8c11f820710420c1c6089105162100b60088f010ece4f1c10d821302ee016421f805b0bfe05d40348813102e1eb4903874900860c641fd9421005a3b54583806280d310b48aa929d264e17d43094027a78e01cc00784df205a085c2a7821300d20b8c8b08767004d01a610b854f278e084c034815f264a009e01382a480d310943b480a102ba205a02ed3c7001a00543928047001e01cc251821700b2245c10d821302ee200440187550a9e01742258813102e0a7c14c834522c21ebc3d8818d045e15840088043063214f47928033062e40b407a806903b60e5c41e84131092022444592e7081e16e443881031d923a1c08d80d48113303c1278b6280bb085c3aa854f001e200c9e3800d002a1c940238917085a1094992805d2e461cf4816801f1b4a229414a807f8d86004202ed3c700e6003c02c805d054a1fbc163974e80bb016c993874f0f661a5c7728dc70381011e039821b042e084c98592ef0aae437c9368aaf0ab20b8c4088447310210943d687550e9e3f8c37082a4802b003400780ef0e3e1c8448b801517a2086c2bf812b28ee1c5c0208fa91fc65c8c00886c31f35005600687210e3e03bc3a887bd001e00541a680e501be03b40098767213e031405b8614802b003438f800f0e4200e4009c57f02560cac7d3400d9502003c3fc891700b2003493a83470eaa5c54216842f17b2039401c915514ca3a54147801500260b04039857f04890056b91812c801b003c3fc89170e4e016421f800d002a01743b38f7900fe02241569667008e39d413883fb01a608a47b18f8d114502261238f79052608d41638de705ea3d8c06b8f8d11462c5c5a38b4d046648d203fcf79055e0a9c7949667058e39d46298f6280bb005400687f9001e0d341a2844700fe3ca48b2865d007203d43d787b101123f8c1478e1d0036009402e809f04f6597c5914089855604c41db407f802a003402c805b05220bcc73a8447068a0d3400787f9122e00e413f80390ff2003c7cf81090ef2453453287091f62084477085d303c50056006800f0ff2245c02c8009002a0d34223803900fe016c148829d0112032457d922281130d3453291610f2e097a03fc01522ca0d3400787f9186a003403f809f2cce055203fd165088e0d141a687f9193e003c48b807f1fc60aac0448013102e1e5c88e40898ff2327c532925f15f6371a03fc65d0f5a1ec401c9165088e003c1d0805900ae387403a8779229a299438482110426372416e818b03560204b3e800123020514495820680eb205c117874e80bb4604b3196d503ae06f200ac00f0ff230d40068767002a0abc1539667004f0b1c00fcf1703ba390c72f40158ff200540c5812300b2003c3b38c35193e015c006824706fa230c46588cf111a007c6078355004e549416e4027801e10048d9821908962fb401c840b073a33aa00fc7f900b2015c00787670316091c1be88c3119e23244b28123186a327c48b86f50fd630441378355003e020416e8401236657ec2258bf5135633ca00fc0590ff2003c00c823b047208d465082ad18ee3b0c07c96671c5d006617a879f000100563fc800900b2084c10d807314ca00e415682af278e0064716400d8ff2016402f82c1043600540068009007201cc5ec82af0033032c985805b003d005602c82c10436084c02f800f122e0d148b084470cba29945578797102e1eb4117874f1fc60054a93812a801b01643fc82c1042e05a410d805f0e4e003c01c800d00b600645ec80cb2616007e25086c68033016402d80730afe1274122400d80be0abc1538073032e3f8c2bf812b1ede003475a8f7f1e5a0c248974015802a007a007c1010216040402c808908b2006403f800f00be49b421593c700ea258492395bb214a0534a1a87e513a9003e080800f0146009c390935a804f003c080808900ba009c3de80e70032028c06180b920da116402c814d02cd028e0078101011201fc073805d0032116402c814d004e1ef402080a3014a41b40b340a58abe02e2051c7570f7a560439087b507864612007c101011201fc22c805d01da01042ac91550b0e5e0c3628721001e43d485a841a80ff)))) (q (q (ReplayFast.packedGroup 6 0x2cda030c7d10fb2245c022805b00d2010c3ee87a50f6201845ea8bdf00ea0d545da807725aa24a484291170336222cbda407786aa2ed43b583ba80eb1f443ec8917008a016c03480610fba2f543ed8af100861f0c4c9893127ca4b547d99575077501a633f86831a290186021835300b61f443ed8af10fb2245cb07893100c2177c65e936b19f1018602187d10fb62bc4b07893b2bfa256c1a9801f0f86081c32a88810baa3ecc23b90bd00e6007cb4e405b808a1eb43ab9581217a1f443ed80430fb2245c3ee87c300c2016a031cce517ce33dc71d8d0a80c32bc437e882119ca2f9c685847906a6376a02dcd1b1a1a2fd46798cff0d060d4c2ef40458fa21f6448b801f0fb61eb43a9804500b6560450e8cf319fe42f4686805d88f21eb432a807709c607147e5405b808a1d4c3e887db15e2010c3ec89170fba1f0c3d6805b1a1a2fd46798d1719fe0d4c33f86552c1e220490889311f66138c96a8747263a1de43bd914a80b701143e88cd4808b1f44a5b87d1008a208480c40458fa21f6c57880430fb2245c00f87dd008a23ac41087530fa2016c22c88231885016e3e880430fba2f9c1a987db003e1eb4029c225048e1aca022c67f1312081c022882100972f9cafe960f128e24c42d98061165501164108be716860d4c2bb40438fa203c201cc7ad0f5e0e8c4049298804f1f44a5b401f8fa252cc3e887db0072009c4dd818922e601cc00f88d700b205243ee875d06a61f6448b8e9b07fe5c541a382170436102c2168425091e2f6453594b7022e21e404882470b060a943f7875b2bd63192013c7db0fa2062474d8039003e235c02c81490fba1d741a987d9122e093c43c8027042e07ca013c8d70cfe1bd40a48353210e08340138254803f1f443ed87ad22e601640a480390fb2245c021872115aa007c01e8189042e123c0028013009629ac02286830bae33945a1828d110a4562022c7db0fa2208474d4043807a1f443ed87dd22e606243ac826509bd00f63e894b280731f6cafb4027850217cc618401f8f8e1d2a009c769001e404c2128013003e18dc8f1821707ea431c00280590f62387444580a12e2a4b9c3b38aa9019619b40de82cb24f22a44400801b2536066403982a30d6a17c200fc4250026086c10b83e9000a007c3d88e1d111621740df80252e2a0b2a00fc42507ea55244098a7d02a1004e0028013002a007c021842502e6552200fd03f000a004c00a8059003e18dc322889d121a0d6c320401f884a0fd410091ae802b00ec09f4013a026109400280130fb6478c00a83f503f603f200ac0132b52001421292450fb619740dc813f07d2404c007821903fe0bb48b88241142a06dc3d5809911be075409980ab0881004e809800f1f660fa421283f5000a10fc0dd80132742205caa489f32ade053c761875f0f5e457448b925f002a054cb1381d303ae0b4c1a38af100da17c42518207003e062c52e88d50caa00f402280f0803f3a2c74f8ea91d663adc18681c8802b1094009881707ea27cc194814f000a40fc3c0401380b20c8c3299013001e3ecc21280050026054c0da88130f621f647a2888b15e202540cd81d5213e17c425182070c56251c49c88210349004e761800f1f6606ec21283e907aa016421f914306ae087c03c81450226033c06f879d1d163a7c6e88eb300a607d41868fab083223b4477883f117a02f4c138569067d00160029491000a005410d800f00263eca00ac7d90ee6204c222842520421a3c51b820b22fd004e00287d90ee6204c2228425081619748108a37222a5e2c0078013043203c402c808b02ee007c00a80a91396325a00fc05902ee007c10a8bf51622304429b80911549007e02c808b02ee009c4e58ec310ae2c1c00f8cdc804f022c41080268027016404581770fb21dcc40984252042003c01c917f132e004a023c8d52031010e7a28342806f2f746798b37065e33aa013c1ed160a00343ea401f8bba475c7904015979a32748eb8aea801b04f41254005801e0164002808b001a04bc8098fb2801b404c02c80050116017c00686f3001e245c7d98217002a1c8485e812b143a15fc39c801f193a339423c84cd0bae0aa42a781831685007e007891700b200140458fb30426086c00a8a65001a1c840958a1d0afe017c3a886890e923f8c85e882119e617ec09a4015801e005402c800501163ecc10b8917001a1c9400f873900b2022c0078fb30426085c10d80270de6010c0239715006d011e10b821b042612148aa4043801e043c0788821022e4ae466a4027801e0164379824b14ca0b8c8b09155216a5c544098b430f5e009c08781170b7e52da00fc00f094601640458fb3042e1bcc103801f0816010c078889906ea1ce40d0904911c2258c96b8948808703c444c8b910e71007e007805901163ecc039821b0426017c3799715235e40b453287ad102e057c9be81d900ea59740128175003e043c0138037904200b668b830718223af42b840279a0607b4373824a803f022c121401580b20014045800d001e0fa43b487670f621f441a682a322c2222c7d98a65042e0b8c3724005804e001400a83f5084a0fa43b48f450591005600a8027202600b400f800500b2016c81f9347008600dc91e85a7028a09d4147892b00fa0d5c02382a480b710041088219035e19b48b083a8808f01642da8043a572) (q (ReplayFast.packedGroup 6 0x21c02b82ef1b2634fc186869c81231eec3de8d170ffa1efc3fd87c105ea365429d826e80af0ac43e087bb0f7a015c02f8247081610cc90e8c10810f0a5402f8da10f261eec0138917161e1f043de8057050a08d41238d7d0612021c2058e171aae1eec3de8d170cfe017c1c587fd0ffe553c608910921f6230c0cd81ef01ee42141468cf3021a507c29f8543241a081a043c05f1afa1e9c3d287ab0ffe1eec3fd83eb0766364c60883d91aba470c40a82030c721d3203bc235000e024201ac0070112016c3ff87bb0f82349c69780351a661e4c03b82351a52017c741808480ef028c01ac0891a5e016c69380070ffe1eec3df87fb0f820a546948d2100be012c7f18d2505fa0b5403b8d35065a0a3c013801b004a2c5c01a804680ef1eec3c68019804e2d32003c089000e00646998d2f0dae1c6c69690bd094a34aa01ac375042e3b3200cc03505a601dc04487c100321b5c368871b052a42f405c80871b72366c187808b08862bb2043c7bb0f8212c46d98d97061e1e340458aed087e021200cc05b01125f8401a82d300ee001c6db80871b821b8c00c40878f820c3c3c6833d117620fc5ad806b0116368201ac28300ee001c04487fd0f7a1ffc3dd87bf0ff61f0405b80af0dae1b8c6db8dc1061e15143c680bf1ae22d6c17a879f1b4200d46d58d410a7625f42d093fb0a36021c049811a817f05ec05ec0330f761f043c68307061e1ef49fd96ab049e211468b8927103a15e2057c089016e01dc00380190da21c6c14a90bd017202bc6d984b11b7102e64e48d6a815f42f40578dad0956369a057c7bd0f761f04258878d015e365a05bc077000e02243de87bb0f8234cc69786d1052a34d46948d210f1a02be2d080931d7900660c2801880ef001c044805b1b1e362c69386d71b1212c438d90bc800f02bc02d80071a4e02246c584c9217a1eec3e082871b0a01dc0258085091a086c77440af80b6001c044878f1b1501de04486f300b6001c6938d8b09920062003c6f3011202bc00387870f2636e43718dad096e006626d90bc800f006418786b7015e022403b84a3016e366c05c8da312e625e43718901108a365cc1380071321006635b80af011201dc25180b705061f0402d97e10de61ef46cd82af017225d44bc88bb108a0cf4c138af505a600c400c40b989461adc013870c816f1ef43dd87c1011616845d68093074a210a03bd0bd00ee291a057c089015e42f403b8d2a815f022469787931a621bcc04487bb0f7e56cc74d40ab8dea06ca054c05b03ce34f469c82d51a75028e02d82ae813f093c5b8409982f2018a04ac08510420952044c7bb011252ca048c7a50a0102263d289c100b61ffc07683a880fb016c3ff835e80f30efc5894077898612ec6974075897234c2031c0271f65016e02d97be80c30e44aef405b8f4a1972029c7a50ffe45fa025c7c101161ef43dd80a71f65010e3fe87bd0ffe1eec3df87fb0f82051402140478f761f0458b953916490116127902c8087259c06d403d80aa22dc1e489168073092c8e581ec804f003cb0d401f803e003c01e401f8fa21f643ed87c30f5a245c0218045003e00e402383530096009c02d907d0d0620846728d030b1a014c42f8c7912e224b202dc0270096011c022801f0072010c3e8907d0fa21f6448b86f50fb61f0c3d288212966339406c858d19fa2d0a029c7572b01012e3e88cd5008a007c02987d100963432029c0390fa21f6448b86831a35012e02380430fa201643ed804b19e625dc2c692b52c1d012e3ed87d100961634679404b8fa21f6448b9517118657fcaba8fb2808f1f443ee8adc803f1f443ee8add0fa21f6448b801f0fb6011c2eb8ce5193a343402583cd1a05012e3e880471a1a32743ed8ce50bae1f6448b87ad00965cac37987210ada31e2025c7d1008e34343ed8ce50bae16340218353008a1f6448b801f0f5a1e945a1804b1a161d44a598a4300a5012e34195fd296625fc23e801303d9011e0238043003e012c01387d106a61f6448b83211042345c33f83c080971f44a5b804b000a00f2025c04700961f443ec89170f86016c02ec0132965016e02e817c80971f441908047008611940258b2f2179012e2c687d10fb2245c3ee87ad0f62582c7d988212966329485e86830e4256044a980732bfa0c4c3588803169a22bc26582471d063874199826c808f1f6c3e888d4808b1f443ed80470fa21f7456e80450fa21f6448b804b00b60184103813b193101863e894b30f861f443ec891700861f6c57880450096016c002867f06a6195490880611949016e02587d100b6208466a405b809601143e887d9122e016c1038c990ad611e426686fd19fd016e02587d108da1f44021804b06a601143ed8af100b619543e887d9122e1f0c652868324220186274832080bb1a0c652405b80962cbc3a887d10fb2245c00f87db143a017485e404b808601143e887db15e21f6448b801f0f86175c67b8c9d009619fc3418d031a162cbc50e8c790afe04ac198404b86a64e0c23584651a0631e45978d0d1a161d8456540458fa21f6c57880430fb2245c00f80590fba1f0c022805b00d201d403085d717ce340c67b806300960d4c4948b4313de093c5ac8fb3044a085c621407595e232dc5ee8cdb19d60d4ca8b8993118624a44a595290b663ecc087811715fe085c87482052bce) (ReplayFast.packedGroup 6 0x1e9c3d287bb0f8236fc0188d8c8047005c003805b0f7a1e9c3d287bb0f8236fc6c6803f004600c66de80090f0e1ba41498da91ada367434f85a0804700fc85e8d5900b6363400b8dbf0062001c3de87ab0f761f04019872505361f242b08d9d1af236a41c98023259e099c3c68db4807f001c00dc073003500d635d89168067005c00387a50f7600ca008c00700b6012c9e78d651b0a00441158d3e80670a6c01f4031a942005e01980310096001c02d87a50ffe1eec3df87c10f5201bc00b9173058a112c88881950bd5005e018804b000e01bc01a80330062012c003805b0ffe112c03e9111207606540108dbb1a9a35642b180170ba636ba01ac7bb0f820252019c0310066012a018c031000e01cc6ce80351b42001c3de87bb0f7e1f043d481890b860274b9380fb22da073201ac0070f4a1eec3df87c10f52134c6ce80330312170c2f6809d01f65c9a019c073000d00c600380331b42010c6cd80351b2e00c46ce40359b3600d485e404381d2226a019d0bd0066365201ac4ad1b3900ce25f8d9c8063001c2698d95097242f2017c7bb0f7e45cc2e1816480471ef43dd87bf0f8205aa00dc04b1b39001e017805b011200d4bf08033217a006c00387bd0f4a1eac3df87c1054a0ab4379871b0046012c6cd80110f1a0c2c6d18031107620f4424804d1b3e203c1d88043038e011c98481df0bfe34fc169974a808f012c3fe87ff0ff6036c02780471d8501362a1804c809f012c3dd80991aad00c60448007003600cc01a802f00b60a9415686f3217a1c6c011804b2fc21ff43ff87fb0f822bd40338d3f0062014a026c04b00a21efc72381611aba07dc0568d572cae011e2e1809c8047091c02d97e100a21ff43de87ff0f821ea40bb806b1076210442188d9117e011c21f844b0436085c10980231b3600443c6830b1b460ce4407804f05a6367c31d85ff0a8606fc7238d5c8047009c02d87ff0896085c10d843f02ee42f43de87bb0f7e1ea448b83d307a20d4c026805706f6232c49886090046089c174404d86a6016c3ff844b0f4e1e943d587a90cfe4b5c4af8879002e067c0f5917f085a19b43098cbe808f210446c8177048e1ef43dd87c11046011c1e3881925ae25a4466804d02820f441a9837b06a61f043dd87bd078e1efc14085d9002d01363e087bb004e2dc2023c7951b3500be3dd87c1060e016c04480352fc200cc85e801b000e1ef415282ad048e1bcc38d8047010a0044185802f02ee01ac42188bf067e0cf4169881f1a2e245c048867f04520834c23402f8ffa1ffc3fd802f00ea036a017c7bd0f7e1f040268147028a17fc0ef82d3005e34fa023c05b2fc21ff43ff87fb0f8210fc023801106160cfc45d883f15ea019c0358d3f006205dc029c2b501b5011e3dd87c1060e1ef43df805f0096168413383e1042e0eb41a9931d063900d600387bd0f4a1eac3dd87c11a46011c0298d1d006a06446948d1f076a01a203ac027149901a6042839304cd014e0238d2b0f761efc69885af2969013e2af8052808f022400d87951a5d00d60258d28806700cc6958089006601d46974033811200ccbef8db48067131c25e8da88037022402d8d8b1a4e006c02d8d8500665ea40254033808e022402d8d8b1a4e001c6ba97e1006a00cc41d886b0f7e1f0403482a5009a372c94d80fb1ab647646aa404780b6350c02380272f5242fc02b87bf009e1f043dd811912ee022402d80071aea42f40348017071a0a94156858d048e1c6c657891680d3016c6c240578f7a1eec3df97cb1999013e02d805f1b09011e02d804b1b0900d6019883d1092016c01a8d43030e363201ac17700b61efc3e08145038e00d469e8a211b0d00d60bb87bf0f82077c0a2403380b61f04019806b01163612019c05b0037131c6c640078112001c01a801b0066016c1578d9b00be01da019c05b1b165f843de87ff0f761fec39282950946366c6b5922d00be210c7f188bf1afe0bf418482d5067210fc023401b80ae016c04480352fc2001c3de87a50f760abc39284a300663f8c00d80691b0a35946be80bd245a013c1848da31076210c393832d220222fc3c0975d045a490c064918e80d3016c3ff87fb05fa1eec023902d0f761ef41ca87c107c201e2023c7bd0f761f041e38141008d006e02d87ff0ff6015c003803501125f8415780331fc60bf43de87bb0e4a128c37987a50f8202a40138917043a140400d80690126027c6c2804b0136021c4118084813f1eec3e082d51afa012c04d8087066a021204dc2172a41024e054805b0ffe1fec17e84a300a21e9c3d287c11ac635946b0808b00960c24035883b01265efc2258005085e086c44a81e48127240402587a70f4a1eac3dd87c10f521e04bae880f10b2030c29e855f1ade359c04d81611ad232fcb5d82170cb60bc2034c05b0f7a1e9c3dd87fb0f821d2403480931ac635946b9808b0f1a069c0358d1717ea08345c740938ff61e9c3a4805b0f7a1eec3e080931b22069c1278d170ec23452049c2d5017a360a019c0270f7a1eec0198724810f1ef43dd87c1012500ce02f8d6500b6361425180870065024e04f8c48810f017c02d87951b0900ce9168845124e210c45f80330f7a1eec3e083071a2e093c9fd834101765dc202bc035000e022402d807700be361414a805f1b42009c5ad823500b65f843c9809105a6))) (q (q (ReplayFast.packedGroup 6 0x24a00ac7f5002600548ef80b2802b477c017803b0fea002c06b8063009e004c00a8035018a03440888320806b193406d40158fea002c06b8013002900be3fa800b01ae004c2dd803b002b03540628321189a0344190824f0a41002e957921300160414864400b8c9620040098df70d661ab496c857f0016005402c958d054201bc01780ff194100be009810527960dbc0264015820a165c3ef8ef500a200d41bf836e8017201432680e91002004c6fb86b3002a192c2bf92d90d5a165c046800b0e2a0a8414f806f0896108c210802f20aa09d481f803e805f004c092821b005d0056012836b20ca08dc1b1974480274abc05a80210fea016400995fb24261c843498b2f2f1a20040748313048e32940799597002a026c03d825d09d20b0473740158fea4abc087801506fa26c41604015a55e043c3fa80b50042231ca5980c50642035400a80810095004e02c92af021e1fd405a8021020a165c2dc93d301d252cc062832101aa020409988c70026012a099c0d7018a0344127813106f620841a983988263035c05e830729ea01fa082d353020a484a096c24f01a104ae1ef8ca482530014a594127842e018a091c8110efa458a019c4070eb200cca5a806d218e03b410b807f00c606c487141218fb2032202bc68328664e52029d4b300ae004a024c05302a652cc0248004823b163ca5b4053a966014c009411b8b1e4204ad0411981ea509a08bc09f0227208405240c1a4da4f1c215878118d625841d780c1055a0654a804111989a50aa086c47d194901ce0748072821703d4018814b01f201cc01297348213032c06e800e820f12ec85e410388f242f2080c5fb217903f638190bc801f18f400740fb8c7e003a07cc641001d03de321800e81eb13fc00740f18cde003a077c66d001d03b6324800e81d3191400740cb8b3e003a01ec2890079008e3a980228187030c06540e78ea20f3a065c0cb0c25039612791091192230c4c088dd01c70d540fc408586aa0d4c04240df902220543af924881bb19a400740db821e4aa206cc4e309d24c440074027804e320206bc0271291012e013804a806f009c01b402d804e00b201ec02700790036013800c81ab009c39c407b804e01ea069c02702ad034601380f0819f009c4bb40c9804e245a062c027205902fe01385f0817b009c75e40bb804e04ca05cc027263902de01386de8167009c09540af804e09ba056c02717f502a60139018814f009c50d40a5804e33ca051c0271809027e0138ce4813b009c5ca409b804e2dfa04cc0271955025e0138c9c812b009c5824093804e2c42048c027168502260138d0c810f009c6084085804e2ed203fc02717e901f60138b3680f3166400740778e82003a03ad2b9001d01ce31d800e80e3093c1be406f82b6136485e4007800e28f2035c00722f501a6003941a80cf001c48c4053800e26b2028c0072c5d013600395ce8093001c9e14047800e5322022c007274d00fe0038dfa806b001c8154021804242943d7938680430164010803f0272016402280218eae00d4010864b0b725d4c16687b325b101168ef803f006a3ecc0108051009a4b240228047149e0124ba94047808a1d4c0294045a3be4b24007804d004200d4078803f008a1d6c02340459f6601440458739008a40b444c926b194900d6010804d2592003cba9810f006a1d6c3a98027205a1ce444c80f102b2329201ad2c900425d4c029864b0b721ecc3d78c8d00ce00d48558a6104260792033c00700a6192cba98137004201342044053800e192c82094b28043192c01085c08053029c029402180421d4c01940218252192c2dc81df000e1ebc014804d259200fc0108533204e029440840218f5e4b248ef857d0af6407c8d780211021016e003880680af001c3b5405381163eca026d2c90c96477c2dc87af0f6e05b4a594049821e05dc02680590091013648b805901161a6c964800f007e477c62c8037009a138c0a18b431a1a0cbc1254051974a2fb46818ceb23ae2c2a027c0590115013607a8bf517da20bc5af4037806e2e52025c889039e068444c40478de2192c53080970599010e340910d119222c41aa824f016657d201fd6a9085252ca01ad1df00e215f4328871b09c100ce83994b28063191c007402fa41612449e54023819616b200dc0071ebd003e0079013260e551200bc01f0ed1003e00790130302206c007401188d61a941c0400fa026003c67f400183d20002003c7a90ff61efc3dd87ff0f4a1ff400380170022006c039802f09aa1344a8f80230036001c01784d5002e016c039804b00221eec3df818f1b4636143c38da0805f006c00380730022005c3d387bb0f7e00bc0c98033006256b40c440318036001c00b80730096368c3df801b000e00bc0c9803300b601cc00887bd0f7606c40e680308067001c00d80730096004400b87a50f761efc3d484d30e360a6c6d18d970bda01fc2fc402f800e006c03987bb0f7e004401785c3031100c66c7878d1b6d00be003801b00e6012c04e40238b8617b40b281931aa235244be97a50069006e00d8023217a004400384b9207600bc6a5401b80360044003802f032e351a011c0170f4a460c408401b8022001c3dd87bf0096183c2e1903b0139004601180070f7a1eec00d803f0e4a0a6c15086b7032a004200dc0070036005c003805b0f7a) (ReplayFast.packedGroup 6 0x43ab8063296e0454027801f001e0884aa480450ca600c49b689291266421446695a1033654cc445400f80c652dc3058115000e013c000823d01aa20846e680a5006237bc0cd8108801b037403b4007a96e000400387570b86018c027801f27de08f4a598cd72a1655241fa804503720d4473294550061001e031804f296e4fbc00f823d022a013c06b89ef1266233403885c3000252cc0628cd703f600fcaa4808f0076031c8e14001801a20840004005862a2052000c001001e52cc0268059060e52d41aa8005000e542c0934007800a0164045957500c500160948ca50002003ca5a858d009a01641838355001a170c74d801f2966024c05c8c8525aa5abc12389291262017c46e807f2c1e1a0434180d7019207c4b76801910064374b2d4001a966001401480a500b20c1ca59800107fe003c00f804d07aa001c045971500c60d1c205842f0436101433882170082095c06180930172200491c8b910211001e026805900520c1c1aa800f296a0004a598007042e00cc03181b101ae04540579362800f32940078029296a029402c8307009a0f54000801f2966024c05c96850576232406580dd1302001c8cf8815116e1d7c20580d7254654340cd84e301ed00a6410800c803b48e407d4001803a034400688210056071c0268355001e026405c8019296a02040148ca5000200d406b4029813200ac00c8081001e52d40e380b9009a0d5402c801f29660acc014910d1062017c045824700fe018c01e81310072032201ec7cd0d06037c32980dd0342046a01cc6c12dda200c2024029801e007c02683d51186231c46e804b0052596a015c129194a003441094b301aa46cc03f80c5001e52dc026801f056655d403181b1009e045487188e90053037461f401d82260032007c00d0016044c00e9575001d0076006804d005219542c8802b01aa00740d093aa8057034401494b3001a1954026835501aa3d942059714803b0c8406a8081018900460e180f8801f018c005800d01a600a2006c0892966003c006806d009a01641258355025232941ea8097002203243b08683003a175c015809f007213a42c7862900ae194c9d083988073007c0658007116d00ae03687610d0600742eb805904960d542c687cb130e25fc01e401d80163f6c074809f0e5a0252008c00f00aa003600794b3001a0074008809f00164e7406e80cb2a0e02ea008c01d001e52cc02c824b009a035c1ff90c707320d1c04b83550b8600ac2eb80bf2c16018c10b83ab048e0042015c00d00510076006800f29660164125804d01ae0ffc8638399012e0d5406480ab0f9a007413085d7005303a403c85b8803b04a465280c90ec2035c055800d00b2092c0268097013e02a400580dd0196175c05b88150ede4b04205895f09c62374b5180f6801b04a4652800f2966016412580d707fe431c1cc80970d02003406480ab0ec2433c565805d016d00360948ca5001e52cc02c824b009a035c1ff90c70732025c34083550fb2003410b80630052007404f800b0bae02dc08a9218803b13a42c887cf15961c74908400d8fb204a4652800f29660164125804d01ae0ffc86383990d02025400e967d001a009c031800b0436027c09185910f9e278200ec04d0fb2003ca59805904960ffc1a383550052112c9ce821b0816027c7ca8122801f52cc02c800f0116018c02683d500be00ac0948ca50496025c0488bb107320acc00e8051042e0254040803905c222bc45688c712f620c439880d9004d00e60408ca505660f54123837500720cccb0180e105be3954456838f12f639343978299179100e60ec96ed019207444c1847c803b025c0948ca5009a102cb2d88e31162260423e80c90fb2007412396ed1006086c53b9155023e51b200ec2b305c2020410b8094801f00ac0948ca5009a0164125809106aa0acc01c800f0192058c1cc801d0086102c474965b11c2234c0938115073a01742eb40438fb214d440980f104321dfa00ec12900563294026809100b2092c00780c902c60e6401c82b3014e025c1ea80950102007404188e91192230c20584111162260446e805105c20b7c93d8731049a092419b84e709ca067200ec0590496043c03a8026801f00e40948ca5009a024402c824b06aa1d84341847d0e764d744bf810f03360074013807901d23d54007401d80b2092c20080ed23660424acf8399013e0074afe858b001d00e6094802b194a0134048805904960acc1aa809707aa13a4021897f130a231c473910924f600e412381a1081602548d9839900a209dc064868300ae2b2c08e805d8016027a028c75f0ec204844094043994a13a402682b307aa11f47f780c90ebe1f64a36871509ea53443c18f6a8057013402c8129194a035c028824b014e0244015804280a3035c0948ca5009a017c02880c901560e64075809080a301640148129194a035c02687d90496025c04882b3159a038c10b8985012a22d4a7b40118bae009c0084001803e0164344875121260002026c05d047900fe0188068807706e4a2a400f81f256e40074035849e0046235837b29ce232c4988010805f00c407a8530802b52cc005801680270394652400b8fea002c06b8013002a03f42cb802f189a429404c402f8b2e429402c8597001600ec00987f5002a00243ef822301ae03f437995fb02d20c1c04c801919d2)) (q (ReplayFast.packedGroup 5 0x1c94060800f021e00b406280c901a204b40428878801f001400580070002008439280c10636002406b864b00d2032403a80d1010a0042003c005000e00840004007800e1d4c0004007800a0004005800700c60cac027800d8e26468a003c001000a002c006849d0192016407380d700121c94003805f0eee3e7c081809d014a028c1aa908724ea01f2003c0050002039c392800901ae192c00580c900b20c6c839804500d203440428023002201e407a8007001e042c07880250bfe1eb48b08501054d004606280050016093c87b8591022d001e07a8006801f03a4008400d800a3234000400780f201ca002c0d1000a52cc66b801f03720282002c0170026006c00f80d50bae009c002858f034222ac5c84005a966001c109821b0026175c00f8001000a017c1aa83d50036003401f80310122003c8aa9163019a204c06e8a370ef6027c064831b194a1634ab9847c801f030c077801c800b52dc014801307aa006c1b8800d0002007c06a80270106024415d88c91186232c0188965130223744988005013e16342d99173001e200c01580d72ab2005408680c8805700041aa96a103f2032408c8ca4801f000402d806b0eae003a014d4b72966006c000801f007e0aec06a401b805252ca00bc1ed00272084006d4b3002e00ac0498087000252d4a598059003e0c1c00683ff007e068470790dd209100360438059060e0d5401580cf003e024c0448001296a00640068ca50566004c96a80a50036068470783de803700c406e81090196037c40a83e50cfa011a009c00d194a52d40008089010e00ac0498059003e033c01780d700320c1c1aa89291266237449a801b119a596c01896850816001402f8815014a3a6c03f86530b1a0182006c001296a0224043802b0126016400f94b3019e00bc06b875700320c1c344806503d203240198929003600340188b2f014a3a6c3f680128067016418380070056033c04494b529664b5409780a4805f006418380bd1062232446188cb13022374446893101c64b5484e8ca5001a0292015d4b300b20c1c014c217000d006e46e858f034208c4095401581ea1c5c344874d065200c4359802f0a724c9c02490f48027040c757400780c6013c00f8001000e014c11e94b30036116405880c5001f004c06b40078052003c003801f00c6013c02c94b319ae07eca4780c917c6023c3bb8015006d00a603194b7000e007c11e8115009e000488688c311ba045c0158115009e4434465893126da0aec04a400f80c652dc08a8007009e007c0008059001e025404f802903da020c46188dd057600ae018800581ba00140844029801e001c00a809e801f) (ReplayFast.packedGroup 3 0x404ca598007000218640fd8001000a192c0348003194a016401080070fb2002c06b8681001a02b407e80d106aa022400c80a5017a040400482b312be256406f931b0ca6041c33d400d81ae003409680050002192c03480c4801b0004002864b00d203140018ca501ae4dcc4af823d001325ec46e8003194a001c3ec80e301a1000e00080050c9601a4003800b1996000a003c0050016001c031804f00020084195800c800f00241fa8007000a00043b384250ed2192c01080671c3e0d143d787b12016386c83792790556065c2de4009800a0004389800700020014325806900b2008406480d70012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44082 : (runProg 6 (evenMask 217) (s44082,get4 s44082 0) p44082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h64 h69 h80 h84 h92 h98 h108 h112 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s44082 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 Z3207 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 (R u71 Z740 71) 80),Z4583,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u126 Z1542 126),Z5549,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2250,Z6876,Z2250,Z2250⟩⟩,⟨⟨Z267,Z3446,Z267,Z267⟩,⟨(R u84 Z945 84),Z4843,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1790,Z5696,Z1790,Z1790⟩,⟨(R u57 Z2512 57),(R Z7023 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u65 Z422 65),Z3642,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1126,(R Z5029 u112 112),Z1126,Z1126⟩,⟨Z1908,(R (R Z5840 u112 112) u120 120),Z1908,Z1908⟩,⟨Z2677,Z7314,Z2677,Z2677⟩⟩,⟨⟨Z555,Z3806,Z555,Z555⟩,⟨(R Z1336 u92 92),Z5373,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2078 u112 112),(R Z6478 u108 108),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R Z2874 u120 120),(R Z7728 u108 108),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u64 (R u62 Z3278 62) 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u80 Z807 80) u112 112),(R Z4683 u120 120),(R (R u80 Z807 80) u112 112),(R (R u80 Z807 80) u112 112)⟩,⟨Z1581,Z5608,Z1581,Z1581⟩,⟨Z2268,Z6898,Z2268,Z2268⟩⟩,⟨⟨(R Z297 u69 69),Z3506,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z1012 84),Z4871,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1817,(R Z5740 u120 120),Z1817,Z1817⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7131 u92 92),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z467,Z3690,Z467,Z467⟩,⟨(R u71 Z1163 71),(R Z5232 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5974,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u84 Z2708 84),(R Z7518 u108 108),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨Z609,Z3858,Z609,Z609⟩,⟨Z1378,Z5403,Z1378,Z1378⟩,⟨(R u121 Z2123 121),(R Z6562 u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2947 57),(R Z7753 u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3355,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z853 65),Z4778,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1611,(R (R Z5635 u112 112) u120 120),Z1611,Z1611⟩,⟨(R Z2346 u125 125),Z6931,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z3551,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1056,(R Z4901 u120 120),Z1056,Z1056⟩,⟨Z1833,(R Z5769 u112 112),Z1833,Z1833⟩,⟨Z2629,Z7204,Z2629,Z2629⟩⟩,⟨⟨Z487,Z3729,Z487,Z487⟩,⟨(R Z1208 u20 20),(R (R Z5295 u112 112) u120 120),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1984 7),Z6094,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2758,(R Z7595 u92 92),Z2758,Z2758⟩⟩,⟨⟨(R Z649 u69 69),Z4207,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1400,(R Z5440 u120 120),Z1400,Z1400⟩,⟨(R (R Z2188 u98 98) u108 108),Z6710,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7810 u98 98),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨Z141,Z3412,Z141,Z141⟩,⟨(R u84 Z901 84),(R Z4806 u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1706 u98 98),(R Z5665 u112 112),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R Z2425 u63 63),Z6986,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u71 Z363 71),Z3593,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4991,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5798 u112 112),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2657,(R Z7255 u92 92),Z2657,Z2657⟩⟩,⟨⟨Z523,Z3776,Z523,Z523⟩,⟨(R u121 Z1270 121),(R Z5337 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2021 71),Z6354,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2826,(R (R Z7648 u92 92) u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u80 Z691 80),(R Z4442 u112 112),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1475,(R Z5488 u112 112),Z1475,Z1475⟩,⟨Z2233,(R Z6841 u92 92),Z2233,Z2233⟩,(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3254 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z748 71),Z4635,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1547,(R Z5567 u112 112),Z1547,Z1547⟩,⟨Z2254,Z6885,Z2254,Z2254⟩⟩,⟨⟨Z272,Z3454,Z272,Z272⟩,⟨(R u84 Z952 84),(R Z4852 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1794,Z5703,Z1794,Z1794⟩,⟨(R u121 Z2538 121),Z7044,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3649,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1132 7),(R Z5044 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1919 u69 69),(R (R Z5847 u112 112) u120 120),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2689 u20 20),(R Z7356 u92 92),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z562,Z3821,Z562,Z562⟩,⟨(R Z1340 u92 92),(R Z5379 u120 120),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6506,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u64 Z2886 64),(R Z7736 u92 92),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3318,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,(R Z4711 u120 120),Z811,Z811⟩,⟨Z1585,(R Z5614 u120 120),Z1585,Z1585⟩,⟨(R (R Z2316 u46 46) u61 61),Z6904,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z3522,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1019 84),Z4881,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1821,Z5748,Z1821,Z1821⟩,⟨Z2593,(R Z7141 u108 108),Z2593,Z2593⟩⟩,⟨⟨Z473,Z3707,Z473,Z473⟩,⟨(R u71 Z1171 71),(R Z5255 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1959,(R Z5990 u92 92),Z1959,Z1959⟩,⟨Z2735,(R Z7529 u92 92),Z2735,Z2735⟩⟩,⟨⟨Z624,Z3864,Z624,Z624⟩,⟨Z1385,Z5410,Z1385,Z1385⟩,⟨Z2131,(R (R Z6614 u98 98) u108 108),Z2131,Z2131⟩,⟨(R u121 Z2952 121),(R Z7762 u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3373,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z869,Z4785,Z869,Z869⟩,⟨(R u80 Z1646 80),Z5641,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u126 Z2384 126),(R Z6955 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u71 Z331 71),Z3568,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1070 u69 69),Z4935,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1837,Z5774,Z1837,Z1837⟩,⟨Z2635,Z7221,Z2635,Z2635⟩⟩,⟨⟨Z491,Z3738,Z491,Z491⟩,⟨(R u84 Z1220 84),Z5305,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1992 7),Z6142,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2767 u125 125),Z7603,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z657,Z4254,Z657,Z657⟩,⟨Z1407,(R Z5451 u120 120),Z1407,Z1407⟩,⟨Z2196,Z6726,Z2196,Z2196⟩,⟨(R u57 Z3022 57),Z7826,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3420,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z905 84),Z4811,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1726,(R Z5673 u112 112),Z1726,Z1726⟩,⟨(R u127 Z2439 127),(R Z6992 u92 92),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 Z367 71),Z3606,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1105,(R Z5005 u112 112),Z1105,Z1105⟩,⟨Z1879,(R Z5804 u120 120),Z1879,Z1879⟩,⟨Z2661,Z7262,Z2661,Z2661⟩⟩,⟨⟨Z535,Z3783,Z535,Z535⟩,⟨(R u121 Z1277 121),Z5344,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2036,Z6378,Z2036,Z2036⟩,⟨(R Z2847 u63 63),Z7675,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z696,Z4499,Z696,Z696⟩,⟨Z1490,Z5494,Z1490,Z1490⟩,⟨(R Z2237 u108 108),(R Z6847 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u64 Z3088 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u80 Z787 80),(R Z4651 u112 112),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1564,(R Z5584 u120 120),Z1564,Z1564⟩,⟨Z2258,Z6890,Z2258,Z2258⟩⟩,⟨⟨Z288,Z3489,Z288,Z288⟩,⟨(R u84 Z997 84),(R Z4861 u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1802,(R Z5714 u120 120),Z1802,Z1802⟩,⟨(R u121 Z2547 121),(R Z7085 u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z452,Z3661,Z452,Z452⟩,⟨(R u7 Z1141 7),(R Z5054 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1923 u69 69),Z5855,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2694,(R Z7388 u108 108),Z2694,Z2694⟩⟩,⟨⟨(R u80 Z573 80),Z3830,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1347,Z5385,Z1347,Z1347⟩,⟨(R u57 Z2095 57),Z6530,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z2896 64),(R Z7740 u92 92),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3323,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z827 1),Z4736,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1590,Z5623,Z1590,Z1590⟩,⟨Z2323,(R Z6909 u98 98),Z2323,Z2323⟩⟩,⟨⟨(R u7 Z309 7),Z3531,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1023,(R (R Z4886 u112 112) u120 120),Z1023,Z1023⟩,⟨Z1825,Z5756,Z1825,Z1825⟩,⟨(R Z2610 u98 98),Z7158,(R Z2610 u98 98),(R Z2610 u98 98)⟩⟩,⟨⟨Z479,Z3713,Z479,Z479⟩,⟨Z1177,(R Z5274 u120 120),Z1177,Z1177⟩,⟨(R Z1971 u98 98),(R Z6014 u108 108),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7578 u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z631,Z3881,Z631,Z631⟩,⟨(R Z1389 u92 92),(R Z5424 u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6646,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),(R Z7766 u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3380,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z885 u20 20),(R Z4792 u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1666 1),Z5648,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2396 u112 112),Z6965,(R Z2396 u112 112),(R Z2396 u112 112)⟩⟩,⟨⟨(R u7 Z335 7),Z3574,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1075 u69 69),(R Z4949 u120 120),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1851,Z5781,Z1851,Z1851⟩,⟨Z2646,Z7227,Z2646,Z2646⟩⟩,⟨⟨Z503,Z3753,Z503,Z503⟩,⟨Z1235,Z5317,Z1235,Z1235⟩,⟨(R u7 Z1997 7),Z6166,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2803 126),Z7626,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4306,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1419 u20 20),(R Z5466 u112 112),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2206,(R Z6744 u108 108),Z2206,Z2206⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7838 u108 108),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3427,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z915,Z4828,Z915,Z915⟩,⟨Z1735,(R Z5687 u112 112),Z1735,Z1735⟩,⟨(R u127 Z2444 127),(R Z6996 u92 92),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z387,Z3611,Z387,Z387⟩,⟨Z1112,Z5015,Z1112,Z1112⟩,⟨Z1895,Z5812,Z1895,Z1895⟩,⟨Z2665,Z7273,Z2665,Z2665⟩⟩,⟨⟨Z543,Z3789,Z543,Z543⟩,⟨Z1288,Z5350,Z1288,Z1288⟩,⟨Z2047,Z6394,Z2047,Z2047⟩,⟨(R Z2851 u63 63),(R Z7683 u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4541 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1498 u125 125),Z5501,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2241,(R Z6858 u98 98),Z2241,Z2241⟩,(R Z3095 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R Z3263 u125 125) 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 Z798 80),(R (R Z4663 u112 112) u120 120),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1577 u63 63),(R Z5595 u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2262,Z6894,Z2262,Z2262⟩⟩,⟨⟨Z293,Z3500,Z293,Z293⟩,⟨(R u84 Z1003 84),Z4866,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1813,Z5730,Z1813,Z1813⟩,⟨Z2556,(R Z7108 u92 92),Z2556,Z2556⟩⟩,⟨⟨Z461,Z3671,Z461,Z461⟩,⟨(R u7 Z1148 7),(R Z5215 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1931,(R Z5866 u120 120),Z1931,Z1931⟩,⟨(R u84 Z2701 84),Z7506,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z3839,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1359,Z5395,Z1359,Z1359⟩,⟨(R u121 Z2115 121),(R Z6546 u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2940 57),(R (R (R Z7744 u92 92) u98 98) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3337,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z845 65),Z4749,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u127 Z1597 127),Z5630,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2336,Z6919,Z2336,Z2336⟩⟩,⟨⟨(R u7 Z315 7),Z3546,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1047,Z4892,Z1047,Z1047⟩,⟨Z1829,(R Z5761 u112 112),Z1829,Z1829⟩,⟨Z2614,(R Z7168 u108 108),Z2614,Z2614⟩⟩,⟨⟨Z483,Z3719,Z483,Z483⟩,⟨(R Z1203 u20 20),(R Z5289 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1975 u98 98),Z6046,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2749,(R Z7591 u92 92),Z2749,Z2749⟩⟩,⟨⟨Z641,Z4043,Z641,Z641⟩,⟨Z1393,Z5434,Z1393,Z1393⟩,⟨(R (R Z2183 u98 98) u108 108),Z6686,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7798 u98 98),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3386,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z892 84),Z4797,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1700 65),Z5658,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2412,(R Z6978 u108 108),Z2412,Z2412⟩⟩,⟨⟨(R u7 Z341 7),Z3585,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1082,Z4983,Z1082,Z1082⟩,⟨(R (R Z1866 u98 98) u108 108),Z5791,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2651,(R Z7251 u92 92),Z2651,Z2651⟩⟩,⟨⟨Z517,Z3758,Z517,Z517⟩,⟨(R u57 Z1248 57),Z5321,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2013 71),(R Z6218 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2816 126),(R Z7639 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z683,(R Z4359 u120 120),Z683,Z683⟩,⟨Z1461,Z5476,Z1461,Z1461⟩,⟨Z2226,(R Z6808 u92 92),Z2226,Z2226⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7851 u108 108),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3437,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z941 u20 20),Z4836,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1773,(R Z5691 u112 112),Z1773,Z1773⟩,⟨(R u64 Z2462 64),Z7003,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨Z410,Z3633,Z410,Z410⟩,⟨Z1121,(R Z5022 u112 112),Z1121,Z1121⟩,⟨Z1900,Z5826,Z1900,Z1900⟩,⟨Z2669,Z7285,Z2669,Z2669⟩⟩,⟨⟨Z548,Z3800,Z548,Z548⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5356 u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2055,(R Z6434 u108 108),Z2055,Z2055⟩,⟨(R u127 Z2865 127),(R Z7695 u92 92),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4561 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1535 126),Z5519,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2246,(R Z6865 u108 108),Z2246,Z2246⟩,(R (R (R Z3123 u92 92) u108 108) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z3208 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z742 71),Z4614,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1544 126),(R Z5552 u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2251,(R Z6879 u108 108),Z2251,Z2251⟩⟩,⟨⟨Z268,Z3447,Z268,Z268⟩,⟨(R u84 Z947 84),(R Z4846 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1791,(R Z5699 u120 120),Z1791,Z1791⟩,⟨(R u57 Z2518 57),Z7024,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u65 Z424 65),Z3644,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1127,(R (R Z5039 u112 112) u120 120),Z1127,Z1127⟩,⟨Z1909,(R Z5841 u112 112),Z1909,Z1909⟩,⟨Z2678,(R Z7322 u92 92),Z2678,Z2678⟩⟩,⟨⟨Z556,Z3808,Z556,Z556⟩,⟨(R Z1337 u92 92),(R Z5375 u112 112),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2079 u120 120),Z6490,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u64 Z2883 64),(R Z7729 u108 108),(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 (R u62 Z3279 62) 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u80 Z808 80) u112 112),Z4687,(R (R u80 Z808 80) u112 112),(R (R u80 Z808 80) u112 112)⟩,⟨Z1582,Z5609,Z1582,Z1582⟩,⟨Z2295,Z6899,Z2295,Z2295⟩⟩,⟨⟨(R Z298 u69 69),Z3517,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1015 84),Z4872,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1818,Z5741,Z1818,Z1818⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7132 u92 92),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z469,Z3691,Z469,Z469⟩,⟨(R u71 Z1165 71),Z5233,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1952,Z5978,Z1952,Z1952⟩,⟨(R u84 Z2712 84),Z7520,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z615,Z3859,Z615,Z615⟩,⟨Z1379,(R Z5405 u120 120),Z1379,Z1379⟩,⟨(R u121 Z2125 121),(R Z6566 u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7754 u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3357,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z854 65),(R Z4781 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u64 Z1624 64),(R Z5636 u112 112),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2347 u125 125),(R Z6949 u92 92),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z3563,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1058,Z4921,Z1058,Z1058⟩,⟨Z1834,(R Z5770 u112 112),Z1834,Z1834⟩,⟨Z2632,(R Z7205 u92 92),Z2632,Z2632⟩⟩,⟨⟨Z488,Z3732,Z488,Z488⟩,⟨Z1210,(R Z5296 u112 112),Z1210,Z1210⟩,⟨(R u7 Z1986 7),Z6126,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2761,(R Z7596 u92 92),Z2761,Z2761⟩⟩,⟨⟨(R Z650 u69 69),(R Z4227 u112 112),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1401,Z5441,Z1401,Z1401⟩,⟨Z2189,Z6713,Z2189,Z2189⟩,⟨Z3018,(R (R Z7813 u98 98) u108 108),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3413,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z902 84),Z4807,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1720,Z5668,Z1720,Z1720⟩,⟨(R Z2426 u63 63),Z6987,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z364 71),Z3594,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4992,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1871,(R (R Z5799 u112 112) u120 120),Z1871,Z1871⟩,⟨Z2658,(R Z7256 u92 92),Z2658,Z2658⟩⟩,⟨⟨Z525,Z3778,Z525,Z525⟩,⟨(R u121 Z1271 121),Z5338,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2022 71),Z6358,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2828,(R Z7650 u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u80 Z692 80),Z4463,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1484,(R Z5489 u112 112),Z1484,Z1484⟩,⟨Z2234,(R Z6843 u92 92),Z2234,Z2234⟩,(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u127 Z3255 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z749 71),(R Z4639 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1553,(R (R Z5569 u112 112) u120 120),Z1553,Z1553⟩,⟨Z2255,Z6887,Z2255,Z2255⟩⟩,⟨⟨Z285,Z3455,Z285,Z285⟩,⟨Z958,(R Z4856 u120 120),Z958,Z958⟩,⟨Z1796,(R Z5705 u120 120),Z1796,Z1796⟩,⟨(R u121 Z2541 121),(R Z7049 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3651,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1135 7),Z5045,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1920 u69 69),(R Z5848 u112 112),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2690 u20 20),(R Z7357 u92 92),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z566,Z3823,Z566,Z566⟩,⟨Z1341,Z5380,Z1341,Z1341⟩,⟨Z2083,Z6514,Z2083,Z2083⟩,⟨(R u64 Z2887 64),(R (R Z7737 u92 92) u108 108),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3319,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z814 1),Z4715,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1586 127),Z5615,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6905,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z3524,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z4883 u112 112),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1822,(R Z5750 u120 120),Z1822,Z1822⟩,⟨Z2599,(R Z7146 u98 98),Z2599,Z2599⟩⟩,⟨⟨Z476,Z3708,Z476,Z476⟩,⟨(R u71 Z1172 71),Z5256,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1960,(R Z5998 u98 98),Z1960,Z1960⟩,⟨Z2738,(R Z7530 u92 92),Z2738,Z2738⟩⟩,⟨⟨Z625,Z3866,Z625,Z625⟩,⟨Z1386,(R Z5412 u120 120),Z1386,Z1386⟩,⟨Z2136,(R Z6622 u98 98),Z2136,Z2136⟩,⟨(R u121 Z2953 121),(R (R Z7763 u92 92) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3375,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z873,Z4786,Z873,Z873⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z5644 u120 120),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u126 Z2391 126),Z6957,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z332 71),Z3569,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1072 u69 69),Z4937,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1838,(R Z5776 u120 120),Z1838,Z1838⟩,⟨Z2642,(R Z7223 u108 108),Z2642,Z2642⟩⟩,⟨⟨Z492,Z3739,Z492,Z492⟩,⟨Z1222,Z5308,Z1222,Z1222⟩,⟨(R u7 Z1993 7),Z6150,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2769 u125 125),Z7613,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4278,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1410,Z5452,Z1410,Z1410⟩,⟨Z2197,Z6731,Z2197,Z2197⟩,⟨(R u57 Z3032 57),(R Z7827 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3422,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z906 84),Z4817,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1729,Z5676,Z1729,Z1729⟩,⟨Z2440,(R (R Z6993 u92 92) u98 98),Z2440,Z2440⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3608,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1106,Z5010,Z1106,Z1106⟩,⟨Z1885,Z5805,Z1885,Z1885⟩,⟨Z2662,Z7263,Z2662,Z2662⟩⟩,⟨⟨Z538,Z3784,Z538,Z538⟩,⟨(R u121 Z1279 121),(R Z5345 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2041,Z6382,Z2041,Z2041⟩,⟨Z2848,Z7676,Z2848,Z2848⟩⟩,⟨⟨Z703,(R Z4503 u120 120),Z703,Z703⟩,⟨(R Z1495 u125 125),(R Z5496 u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2238 u108 108),(R Z6852 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u64 Z3089 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u80 Z790 80),(R Z4655 u112 112),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1565,Z5588,Z1565,Z1565⟩,⟨Z2259,(R Z6891 u92 92),Z2259,Z2259⟩⟩,⟨⟨Z289,Z3491,Z289,Z289⟩,⟨(R u84 Z999 84),Z4862,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1803,Z5715,Z1803,Z1803⟩,⟨(R u121 Z2548 121),(R Z7097 u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z453,Z3663,Z453,Z453⟩,⟨(R u7 Z1143 7),Z5202,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1924,(R Z5857 u120 120),Z1924,Z1924⟩,⟨Z2695,(R Z7393 u108 108),Z2695,Z2695⟩⟩,⟨⟨Z574,Z3833,Z574,Z574⟩,⟨Z1349,(R Z5387 u120 120),Z1349,Z1349⟩,⟨(R u57 Z2100 57),(R Z6534 u92 92),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2897,(R (R Z7741 u92 92) u98 98),Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3326,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z828 1),Z4745,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u127 Z1592 127),(R Z5625 u112 112),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2330,Z6911,Z2330,Z2330⟩⟩,⟨⟨(R u7 Z310 7),Z3533,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1032,(R Z4887 u112 112),Z1032,Z1032⟩,⟨Z1826,Z5757,Z1826,Z1826⟩,⟨(R Z2611 u98 98),(R Z7163 u108 108),(R Z2611 u98 98),(R Z2611 u98 98)⟩⟩,⟨⟨Z480,Z3715,Z480,Z480⟩,⟨Z1182,Z5275,Z1182,Z1182⟩,⟨(R Z1972 u98 98),Z6022,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7588 u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z632,Z3990,Z632,Z632⟩,⟨(R Z1390 u92 92),(R Z5428 u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6650,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),(R Z7768 u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3382,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z887 u20 20),Z4793,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1672 1),(R Z5650 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2401,(R Z6972 u92 92),Z2401,Z2401⟩⟩,⟨⟨(R u7 Z337 7),Z3575,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1076,Z4950,Z1076,Z1076⟩,⟨Z1854,Z5784,Z1854,Z1854⟩,⟨Z2647,(R Z7228 u92 92),Z2647,Z2647⟩⟩,⟨⟨Z509,Z3754,Z509,Z509⟩,⟨(R u57 Z1239 57),Z5318,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2007 71),Z6178,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2806 126),(R Z7628 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u80 Z679 80),Z4307,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1420 u20 20),(R Z5470 u120 120),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2207,(R Z6754 u92 92),Z2207,Z2207⟩,⟨(R u121 Z3046 121),(R Z7844 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3428,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z917,Z4829,Z917,Z917⟩,⟨Z1736,(R Z5688 u112 112),Z1736,Z1736⟩,⟨(R u127 Z2446 127),(R (R Z6997 u92 92) u108 108),(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u1 Z389 1),Z3613,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1114,Z5016,Z1114,Z1114⟩,⟨Z1897,(R Z5814 u120 120),Z1897,Z1897⟩,⟨Z2666,(R Z7274 u108 108),Z2666,Z2666⟩⟩,⟨⟨Z544,Z3793,Z544,Z544⟩,⟨Z1290,Z5352,Z1290,Z1290⟩,⟨Z2052,Z6398,Z2052,Z2052⟩,⟨(R u127 Z2862 127),(R Z7690 u92 92),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4543 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1499 u125 125),Z5504,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2243,(R (R Z6859 u98 98) u108 108),Z2243,Z2243⟩,(R (R Z3118 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R u62 Z3275 62) 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 Z801 80),(R Z4665 u112 112),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R Z1578 u63 63),Z5596,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2264,Z6895,Z2264,Z2264⟩⟩,⟨⟨(R Z294 u69 69),Z3501,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1006 84),Z4868,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1814,(R (R Z5735 u112 112) u120 120),Z1814,Z1814⟩,⟨Z2560,(R Z7114 u108 108),Z2560,Z2560⟩⟩,⟨⟨Z462,Z3675,Z462,Z462⟩,⟨(R u7 Z1149 7),Z5216,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1937,(R Z5869 u120 120),Z1937,Z1937⟩,⟨(R u84 Z2702 84),(R Z7508 u108 108),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z599,Z3840,Z599,Z599⟩,⟨Z1363,(R Z5398 u112 112),Z1363,Z1363⟩,⟨(R u121 Z2117 121),(R Z6550 u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2941 57),(R Z7749 u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3351,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),Z4774,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u127 Z1598 127),(R Z5632 u112 112),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2342 u125 125),Z6920,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z3547,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1049,(R Z4895 u120 120),Z1049,Z1049⟩,⟨Z1830,Z5762,Z1830,Z1830⟩,⟨Z2619,(R Z7178 u92 92),Z2619,Z2619⟩⟩,⟨⟨Z484,Z3722,Z484,Z484⟩,⟨(R Z1204 u20 20),Z5290,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R Z1976 u98 98),Z6054,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2751,(R Z7592 u92 92),Z2751,Z2751⟩⟩,⟨⟨Z644,Z4086,Z644,Z644⟩,⟨Z1395,Z5435,Z1395,Z1395⟩,⟨(R Z2185 u108 108),(R Z6690 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7799 u98 98) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3388,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z894 84),Z4800,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1701 65),(R Z5660 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2414,Z6979,Z2414,Z2414⟩⟩,⟨⟨(R u7 Z344 7),Z3586,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1088,(R Z4984 u112 112),Z1088,Z1088⟩,⟨(R Z1867 u98 98),Z5794,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2652,(R Z7252 u92 92),Z2652,Z2652⟩⟩,⟨⟨Z518,Z3760,Z518,Z518⟩,⟨(R u57 Z1250 57),Z5322,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u71 Z2016 71),Z6250,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2818 126),Z7641,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z684,Z4363,Z684,Z684⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5478 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2228,(R Z6835 u108 108),Z2228,Z2228⟩,(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3441,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z942 u20 20),Z4839,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1787,Z5693,Z1787,Z1787⟩,⟨(R (R Z2476 u16 16) u46 46),(R (R Z7012 u98 98) u108 108),(R (R Z2476 u16 16) u46 46),(R (R Z2476 u16 16) u46 46)⟩⟩,⟨⟨(R u65 Z415 65),Z3635,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1123,Z5023,Z1123,Z1123⟩,⟨Z1902,Z5830,Z1902,Z1902⟩,⟨Z2671,(R Z7288 u108 108),Z2671,Z2671⟩⟩,⟨⟨Z549,Z3801,Z549,Z549⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5360 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2057,Z6450,Z2057,Z2057⟩,⟨(R u127 Z2866 127),(R Z7696 u92 92),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4563 u112 112),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u126 Z1536 126),Z5530,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2247,Z6867,Z2247,Z2247⟩,(R u126 Z3204 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u126 Z3209 126),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z745 71),Z4615,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1545 126),Z5557,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2252,(R Z6880 u108 108),Z2252,Z2252⟩⟩,⟨⟨Z269,Z3451,Z269,Z269⟩,⟨(R u84 Z948 84),Z4847,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1792,Z5700,Z1792,Z1792⟩,⟨(R u57 Z2522 57),(R Z7032 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u65 Z427 65),Z3645,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1128,(R Z5040 u112 112),Z1128,Z1128⟩,⟨Z1911,(R (R Z5844 u112 112) u120 120),Z1911,Z1911⟩,⟨Z2680,(R Z7333 u92 92),Z2680,Z2680⟩⟩,⟨⟨Z560,Z3809,Z560,Z560⟩,⟨(R Z1338 u92 92),Z5376,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6494 u92 92),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z2884,(R Z7734 u92 92),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 (R u62 Z3280 62) 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u80 Z809 80) u112 112),(R Z4699 u120 120),(R (R u80 Z809 80) u112 112),(R (R u80 Z809 80) u112 112)⟩,⟨(R u127 Z1583 127),(R Z5610 u112 112),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2310,Z6900,Z2310,Z2310⟩⟩,⟨⟨(R u7 Z302 7),Z3519,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4873 u120 120),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1819,(R Z5744 u120 120),Z1819,Z1819⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7133 u92 92) u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z470,Z3694,Z470,Z470⟩,⟨(R u71 Z1167 71),Z5245,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1953,Z5982,Z1953,Z1953⟩,⟨(R Z2713 u120 120),(R Z7524 u92 92),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z620,Z3861,Z620,Z620⟩,⟨Z1381,Z5406,Z1381,Z1381⟩,⟨(R u121 Z2126 121),(R Z6586 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2949 121),(R (R Z7755 u92 92) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3359,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z856 65),Z4782,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u80 Z1635 80),Z5638,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u126 Z2380 126),(R Z6951 u98 98),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u71 Z329 71),Z3564,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1064,(R Z4930 u112 112),Z1064,Z1064⟩,⟨Z1835,(R (R Z5771 u112 112) u120 120),Z1835,Z1835⟩,⟨Z2633,Z7208,Z2633,Z2633⟩⟩,⟨⟨Z489,Z3733,Z489,Z489⟩,⟨(R u84 Z1213 84),(R Z5300 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1987 7),(R Z6130 u92 92),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2764,Z7599,Z2764,Z2764⟩⟩,⟨⟨(R Z651 u69 69),(R Z4243 u120 120),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1404,Z5444,Z1404,Z1404⟩,⟨Z2191,(R Z6723 u98 98),Z2191,Z2191⟩,⟨(R u57 Z3020 57),(R Z7823 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨Z163,Z3415,Z163,Z163⟩,⟨(R u84 Z903 84),Z4808,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1723,(R Z5669 u120 120),Z1723,Z1723⟩,⟨(R Z2427 u63 63),(R Z6988 u108 108),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3595,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1103,(R Z4995 u112 112),Z1103,Z1103⟩,⟨Z1874,(R Z5800 u112 112),Z1874,Z1874⟩,⟨Z2659,Z7259,Z2659,Z2659⟩⟩,⟨⟨Z526,Z3780,Z526,Z526⟩,⟨(R u121 Z1274 121),Z5342,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2023 71),(R Z6362 u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2838,(R Z7651 u92 92),Z2838,Z2838⟩⟩,⟨⟨(R u80 Z693 80),Z4471,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1485,(R (R Z5491 u112 112) u120 120),Z1485,Z1485⟩,⟨Z2235,(R (R Z6844 u92 92) u108 108),Z2235,Z2235⟩,Z3071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u127 Z3256 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z751 71),Z4642,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1554,(R Z5570 u112 112),Z1554,Z1554⟩,⟨Z2256,Z6888,Z2256,Z2256⟩⟩,⟨⟨Z286,Z3456,Z286,Z286⟩,⟨Z961,Z4857,Z961,Z961⟩,⟨Z1797,Z5708,Z1797,Z1797⟩,⟨(R u121 Z2542 121),Z7083,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z436,Z3653,Z436,Z436⟩,⟨(R u7 Z1137 7),(R Z5048 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1921 u69 69),(R (R Z5850 u112 112) u120 120),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R Z2691 u20 20),(R (R Z7358 u92 92) u108 108),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R Z569 u16 16),Z3824,(R Z569 u16 16),(R Z569 u16 16)⟩,⟨Z1343,(R Z5383 u112 112),Z1343,Z1343⟩,⟨(R u57 Z2086 57),(R Z6518 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2888,(R Z7738 u92 92),Z2888,Z2888⟩⟩⟩,⟨⟨⟨Z35,Z3321,Z35,Z35⟩,⟨(R u1 Z817 1),(R Z4722 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1588 127),(R Z5618 u112 112),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6906,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z3527,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z4884 u112 112),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1823,(R Z5754 u112 112),Z1823,Z1823⟩,⟨(R Z2607 u98 98),(R Z7147 u98 98),(R Z2607 u98 98),(R Z2607 u98 98)⟩⟩,⟨⟨Z477,Z3710,Z477,Z477⟩,⟨(R u71 Z1174 71),(R Z5270 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1965,Z6002,Z1965,Z1965⟩,⟨(R (R Z2740 u54 54) u61 61),Z7559,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z628,Z3868,Z628,Z628⟩,⟨Z1387,Z5413,Z1387,Z1387⟩,⟨Z2138,Z6634,Z2138,Z2138⟩,⟨(R u121 Z2955 121),(R (R Z7764 u92 92) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3376,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z881,Z4787,Z881,Z881⟩,⟨Z1659,Z5645,Z1659,Z1659⟩,⟨(R u126 Z2393 126),Z6959,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3570,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1073 u69 69),Z4946,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1839,Z5777,Z1839,Z1839⟩,⟨Z2643,Z7224,Z2643,Z2643⟩⟩,⟨⟨Z493,Z3741,Z493,Z493⟩,⟨(R u84 Z1225 84),(R Z5310 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1995 7),(R Z6154 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2770 u125 125),(R Z7623 u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4303 u120 120),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1413,Z5462,Z1413,Z1413⟩,⟨Z2198,(R Z6738 u92 92),Z2198,Z2198⟩,⟨(R u57 Z3033 57),(R Z7828 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3424,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z908,(R Z4819 u112 112),Z908,Z908⟩,⟨Z1732,Z5678,Z1732,Z1732⟩,⟨(R u127 Z2441 127),(R Z6994 u92 92),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3609,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1107,Z5012,Z1107,Z1107⟩,⟨Z1893,(R Z5808 u120 120),Z1893,Z1893⟩,⟨Z2663,(R Z7266 u98 98),Z2663,Z2663⟩⟩,⟨⟨Z540,Z3786,Z540,Z540⟩,⟨(R u121 Z1280 121),Z5347,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2042,(R Z6386 u108 108),Z2042,Z2042⟩,⟨(R Z2849 u63 63),(R Z7678 u108 108),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z705,Z4515,Z705,Z705⟩,⟨(R Z1496 u125 125),Z5497,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2239 u108 108),(R Z6856 u98 98),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u64 Z3090 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z795 80),(R Z4659 u112 112),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1574,Z5590,Z1574,Z1574⟩,⟨Z2260,Z6892,Z2260,Z2260⟩⟩,⟨⟨Z291,Z3495,Z291,Z291⟩,⟨(R u84 Z1000 84),Z4863,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1805,(R Z5718 u112 112),Z1805,Z1805⟩,⟨(R u121 Z2550 121),Z7106,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z456,Z3665,Z456,Z456⟩,⟨(R u7 Z1145 7),(R Z5205 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1925,Z5858,Z1925,Z1925⟩,⟨(R u84 Z2696 84),(R Z7491 u92 92),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u80 Z577 80),Z3835,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1352,Z5388,Z1352,Z1352⟩,⟨(R u57 Z2102 57),(R (R Z6538 u92 92) u98 98),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u64 Z2898 64),(R (R Z7742 u92 92) u98 98),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3327,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),Z4746,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u127 Z1594 127),Z5626,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2332,Z6912,Z2332,Z2332⟩⟩,⟨⟨(R u7 Z312 7),Z3534,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1044,Z4889,Z1044,Z1044⟩,⟨Z1827,(R Z5758 u120 120),Z1827,Z1827⟩,⟨(R Z2612 u98 98),Z7165,(R Z2612 u98 98),(R Z2612 u98 98)⟩⟩,⟨⟨Z481,Z3716,Z481,Z481⟩,⟨Z1197,(R Z5278 u112 112),Z1197,Z1197⟩,⟨(R Z1973 u98 98),Z6026,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2746,(R (R Z7589 u92 92) u98 98),Z2746,Z2746⟩⟩,⟨⟨Z635,Z4002,Z635,Z635⟩,⟨(R Z1391 u92 92),Z5429,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6674 u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z7789,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3384,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z888 u20 20),Z4794,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u1 Z1674 1),Z5653,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2402,Z6973,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z338 7),Z3581,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1077,Z4957,Z1077,Z1077⟩,⟨Z1863,(R Z5786 u120 120),Z1863,Z1863⟩,⟨Z2648,(R Z7238 u92 92),Z2648,Z2648⟩⟩,⟨⟨Z514,Z3756,Z514,Z514⟩,⟨(R u57 Z1242 57),Z5319,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2010 71),Z6190,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2807 126),(R Z7633 u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u80 Z680 80),Z4330,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1447,Z5471,Z1447,Z1447⟩,⟨Z2210,Z6755,Z2210,Z2210⟩,⟨(R u121 Z3047 121),(R Z7845 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨Z189,Z3430,Z189,Z189⟩,⟨(R Z938 u20 20),(R Z4831 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1738,(R Z5689 u112 112),Z1738,Z1738⟩,⟨(R Z2449 u112 112),(R Z6999 u92 92),(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u1 Z392 1),Z3620,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1118,(R Z5018 u120 120),Z1118,Z1118⟩,⟨Z1898,(R (R Z5820 u112 112) u120 120),Z1898,Z1898⟩,⟨Z2667,Z7278,Z2667,Z2667⟩⟩,⟨⟨Z545,Z3795,Z545,Z545⟩,⟨Z1302,Z5353,Z1302,Z1302⟩,⟨Z2053,Z6406,Z2053,Z2053⟩,⟨Z2863,(R Z7692 u92 92),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z722 7),Z4547,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1530 126),(R Z5506 u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2244,(R Z6861 u98 98),Z2244,Z2244⟩,(R (R (R Z3120 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 (R u62 Z3276 62) 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u80 Z805 80),(R Z4666 u112 112),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1579 u63 63),(R Z5605 u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2266,Z6896,Z2266,Z2266⟩⟩,⟨⟨(R Z295 u69 69),Z3503,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1008 84),(R Z4869 u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1815,(R Z5736 u112 112),Z1815,Z1815⟩,⟨Z2563,(R Z7118 u92 92),Z2563,Z2563⟩⟩,⟨⟨Z464,Z3677,Z464,Z464⟩,⟨(R u71 Z1158 71),Z5220,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5958,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2706,Z7510,Z2706,Z2706⟩⟩,⟨⟨Z602,Z3841,Z602,Z602⟩,⟨Z1364,(R (R Z5400 u112 112) u120 120),Z1364,Z1364⟩,⟨(R u121 Z2119 121),(R (R Z6554 u92 92) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2945 57),(R (R Z7750 u92 92) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3352,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),Z4775,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1600,(R Z5633 u112 112),Z1600,Z1600⟩,⟨(R Z2344 u125 125),Z6925,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z3548,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1051,Z4896,Z1051,Z1051⟩,⟨Z1831,Z5766,Z1831,Z1831⟩,⟨Z2620,Z7202,Z2620,Z2620⟩⟩,⟨⟨Z485,Z3725,Z485,Z485⟩,⟨(R Z1205 u20 20),(R Z5293 u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1977,Z6058,Z1977,Z1977⟩,⟨Z2755,(R (R Z7593 u92 92) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R Z646 u69 69),(R Z4111 u120 120),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1397,(R Z5436 u112 112),Z1397,Z1397⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z6694 u108 108),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7801 u98 98),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3390,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z4803,Z897,Z897⟩,⟨(R u65 Z1703 65),Z5661,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2422 u63 63),Z6980,(R Z2422 u63 63),(R Z2422 u63 63)⟩⟩,⟨⟨(R u71 Z361 71),Z3589,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4988 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5796 u112 112),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2655,(R (R Z7253 u92 92) u108 108),Z2655,Z2655⟩⟩,⟨⟨Z519,Z3763,Z519,Z519⟩,⟨(R u121 Z1265 121),(R Z5324 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2018 71),(R Z6254 u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2821 u120 120),Z7642,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z687,(R Z4411 u120 120),Z687,Z687⟩,⟨(R (R Z1470 u30 30) u61 61),Z5479,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2230,(R Z6839 u92 92),Z2230,Z2230⟩,(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3443,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,Z4840,Z943,Z943⟩,⟨Z1788,Z5694,Z1788,Z1788⟩,⟨Z2507,(R Z7014 u98 98),Z2507,Z2507⟩⟩,⟨⟨(R u65 Z418 65),Z3637,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1124,Z5024,Z1124,Z1124⟩,⟨Z1903,Z5833,Z1903,Z1903⟩,⟨Z2672,(R Z7289 u108 108),Z2672,Z2672⟩⟩,⟨⟨Z550,Z3803,Z550,Z550⟩,⟨(R (R Z1314 u30 30) u58 58),Z5361,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2069,(R Z6454 u92 92),Z2069,Z2069⟩,⟨(R u127 Z2868 127),(R Z7723 u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4575,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u126 Z1539 126),Z5540,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2248,Z6869,Z2248,Z2248⟩,(R u126 Z3205 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z746 71),(R Z4623 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1546 126),Z5564,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2253,Z6884,Z2253,Z2253⟩⟩,⟨⟨Z270,Z3452,Z270,Z270⟩,⟨(R u84 Z950 84),Z4850,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1793,(R Z5702 u120 120),Z1793,Z1793⟩,⟨(R u121 Z2535 121),(R Z7043 u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3647,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1129,Z5042,Z1129,Z1129⟩,⟨Z1914,(R Z5845 u112 112),Z1914,Z1914⟩,⟨Z2683,Z7337,Z2683,Z2683⟩⟩,⟨⟨Z561,Z3818,Z561,Z561⟩,⟨Z1339,Z5377,Z1339,Z1339⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z6502 u98 98),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z2885,(R Z7735 u92 92),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3317,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u80 Z810 80) u112 112),Z4702,(R (R u80 Z810 80) u112 112),(R (R u80 Z810 80) u112 112)⟩,⟨Z1584,Z5611,Z1584,Z1584⟩,⟨Z2313,Z6903,Z2313,Z2313⟩⟩,⟨⟨(R u7 Z303 7),Z3521,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R u84 Z1018 84) u92 92),Z4874,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1820,Z5745,Z1820,Z1820⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7135 u92 92),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z472,Z3696,Z472,Z472⟩,⟨(R u71 Z1169 71),Z5248,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1954,Z5986,Z1954,Z1954⟩,⟨Z2719,(R (R Z7527 u92 92) u108 108),Z2719,Z2719⟩⟩,⟨⟨Z621,Z3862,Z621,Z621⟩,⟨Z1384,(R Z5409 u120 120),Z1384,Z1384⟩,⟨(R u121 Z2128 121),(R Z6610 u98 98),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2951 121),(R (R Z7759 u92 92) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3372,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z864,Z4784,Z864,Z864⟩,⟨(R u80 Z1640 80),(R Z5640 u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u126 Z2382 126),Z6953,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u71 Z330 71),Z3566,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1067,(R Z4934 u120 120),Z1067,Z1067⟩,⟨Z1836,(R Z5772 u112 112),Z1836,Z1836⟩,⟨Z2634,(R Z7217 u92 92),Z2634,Z2634⟩⟩,⟨⟨Z490,Z3737,Z490,Z490⟩,⟨(R u84 Z1219 84),Z5301,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1990 7),(R Z6138 u98 98),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2766 u125 125),Z7602,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z652,Z4247,Z652,Z652⟩,⟨Z1406,(R Z5447 u112 112),Z1406,Z1406⟩,⟨Z2194,Z6725,Z2194,Z2194⟩,⟨(R u57 Z3021 57),Z7825,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3417,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z904 84),(R Z4810 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1724,Z5670,Z1724,Z1724⟩,⟨Z2438,Z6990,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z366 71),Z3596,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1104,Z5000,Z1104,Z1104⟩,⟨Z1877,Z5802,Z1877,Z1877⟩,⟨Z2660,(R Z7261 u108 108),Z2660,Z2660⟩⟩,⟨⟨Z529,Z3782,Z529,Z529⟩,⟨(R u121 Z1276 121),Z5343,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2030,Z6374,Z2030,Z2030⟩,⟨(R Z2846 u63 63),(R Z7674 u108 108),(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨Z695,(R Z4487 u112 112),Z695,Z695⟩,⟨Z1487,(R Z5492 u112 112),Z1487,Z1487⟩,⟨(R Z2236 u108 108),(R Z6846 u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u64 Z3076 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3257 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 Z785 80),Z4643,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1556,Z5575,Z1556,Z1556⟩,⟨Z2257,Z6889,Z2257,Z2257⟩⟩,⟨⟨Z287,Z3458,Z287,Z287⟩,⟨Z969,Z4859,Z969,Z969⟩,⟨Z1799,(R Z5710 u112 112),Z1799,Z1799⟩,⟨(R u121 Z2544 121),Z7084,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z440,Z3658,Z440,Z440⟩,⟨(R u7 Z1139 7),Z5049,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1922 u69 69),(R Z5854 u120 120),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2692 u20 20),(R Z7360 u92 92),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z570,Z3825,Z570,Z570⟩,⟨Z1346,Z5384,Z1346,Z1346⟩,⟨(R u57 Z2089 57),Z6526,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z2895 64),(R Z7739 u92 92),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3322,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R Z4723 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1589 127),(R Z5622 u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6907 u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),Z3530,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z4885 u112 112),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1824,Z5755,Z1824,Z1824⟩,⟨Z2608,(R Z7154 u108 108),Z2608,Z2608⟩⟩,⟨⟨Z478,Z3712,Z478,Z478⟩,⟨(R u71 Z1175 71),Z5271,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1966,Z6010,Z1966,Z1966⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7568 u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z629,Z3875,Z629,Z629⟩,⟨(R Z1388 u92 92),(R Z5415 u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2151,(R Z6638 u108 108),Z2151,Z2151⟩,⟨(R u121 Z2956 121),(R (R Z7765 u92 92) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3378,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z882,Z4790,Z882,Z882⟩,⟨(R u1 Z1663 1),(R Z5647 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2394 126),(R Z6961 u92 92),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z334,Z3572,Z334,Z334⟩,⟨(R Z1074 u69 69),Z4947,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1850,(R Z5780 u120 120),Z1850,Z1850⟩,⟨Z2645,Z7225,Z2645,Z2645⟩⟩,⟨⟨Z499,Z3750,Z499,Z499⟩,⟨(R Z1232 u120 120),Z5314,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1996 7),Z6162,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2771 u125 125),Z7625,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4305,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1415 u20 20),Z5464,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2200,Z6739,Z2200,Z2200⟩,⟨(R u57 Z3034 57),(R Z7833 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3425,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z910,Z4824,Z910,Z910⟩,⟨Z1734,(R Z5680 u112 112),Z1734,Z1734⟩,⟨(R u127 Z2443 127),(R Z6995 u92 92),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z370 71),Z3610,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1108,(R Z5014 u112 112),Z1108,Z1108⟩,⟨Z1894,Z5809,Z1894,Z1894⟩,⟨Z2664,(R Z7267 u98 98),Z2664,Z2664⟩⟩,⟨⟨Z541,Z3787,Z541,Z541⟩,⟨Z1282,(R Z5349 u120 120),Z1282,Z1282⟩,⟨Z2044,Z6390,Z2044,Z2044⟩,⟨(R Z2850 u63 63),Z7680,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z716 7),Z4523,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1497 u125 125),(R Z5500 u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2240 u108 108),(R Z6857 u98 98),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z796 80),(R (R Z4662 u112 112) u120 120),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R Z1575 u63 63),(R Z5591 u112 112),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨Z2261,(R Z6893 u98 98),Z2261,Z2261⟩⟩,⟨⟨Z292,Z3498,Z292,Z292⟩,⟨(R u84 Z1002 84),(R Z4865 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1808,Z5723,Z1808,Z1808⟩,⟨(R u121 Z2551 121),Z7107,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z459,Z3670,Z459,Z459⟩,⟨(R u7 Z1146 7),Z5206,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1928,(R Z5860 u120 120),Z1928,Z1928⟩,⟨Z2700,(R Z7502 u92 92),Z2700,Z2700⟩⟩,⟨⟨(R u80 Z583 80),Z3837,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1358,(R Z5394 u120 120),Z1358,Z1358⟩,⟨(R u121 Z2112 121),(R Z6542 u92 92),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2939 57),(R (R Z7743 u92 92) u98 98),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3328,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),(R Z4748 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u127 Z1595 127),Z5627,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2334,(R Z6913 u108 108),Z2334,Z2334⟩⟩,⟨⟨(R u7 Z314 7),Z3545,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1046,(R Z4891 u120 120),Z1046,Z1046⟩,⟨Z1828,Z5759,Z1828,Z1828⟩,⟨Z2613,(R Z7167 u108 108),Z2613,Z2613⟩⟩,⟨⟨Z482,Z3718,Z482,Z482⟩,⟨Z1198,Z5283,Z1198,Z1198⟩,⟨Z1974,Z6030,Z1974,Z1974⟩,⟨Z2748,(R Z7590 u92 92),Z2748,Z2748⟩⟩,⟨⟨Z637,Z4042,Z637,Z637⟩,⟨(R Z1392 u92 92),Z5433,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6682,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),(R Z7792 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3385,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z891 84),(R Z4796 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1698 65),(R Z5656 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2405,Z6976,Z2405,Z2405⟩⟩,⟨⟨(R u7 Z340 7),Z3583,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1079,Z4964,Z1079,Z1079⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5789 u112 112),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2649,(R Z7250 u92 92),Z2649,Z2649⟩⟩,⟨⟨Z515,Z3757,Z515,Z515⟩,⟨(R u57 Z1244 57),(R Z5320 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2012 71),(R Z6194 u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2815 126),Z7637,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u80 Z682 80),Z4350,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1458,(R Z5474 u112 112),Z1458,Z1458⟩,⟨Z2212,(R Z6760 u108 108),Z2212,Z2212⟩,⟨(R u121 Z3048 121),Z7848,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3433,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z940 u20 20),(R Z4835 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1765,(R (R Z5690 u112 112) u120 120),Z1765,Z1765⟩,⟨Z2459,(R Z7000 u92 92),Z2459,Z2459⟩⟩,⟨⟨(R u1 Z398 1),Z3632,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1119,Z5019,Z1119,Z1119⟩,⟨Z1899,(R Z5821 u112 112),Z1899,Z1899⟩,⟨Z2668,(R Z7283 u108 108),Z2668,Z2668⟩⟩,⟨⟨Z546,Z3799,Z546,Z546⟩,⟨(R (R Z1310 u30 30) u58 58),Z5354,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2054,(R Z6410 u92 92),Z2054,Z2054⟩,⟨Z2864,(R (R Z7693 u92 92) u108 108),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z723 7),Z4554,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1533 126),(R Z5518 u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2245,Z6864,Z2245,Z2245⟩,(R (R Z3121 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R u62 Z3277 62) 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u80 Z806 80) u112 112),(R Z4667 u112 112),(R (R u80 Z806 80) u112 112),(R (R u80 Z806 80) u112 112)⟩,⟨Z1580,Z5606,Z1580,Z1580⟩,⟨Z2267,(R Z6897 u108 108),Z2267,Z2267⟩⟩,⟨⟨(R Z296 u69 69),Z3505,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1009 84),Z4870,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1816,Z5738,Z1816,Z1816⟩,⟨Z2576,(R Z7124 u108 108),Z2576,Z2576⟩⟩,⟨⟨Z465,Z3689,Z465,Z465⟩,⟨(R u71 Z1161 71),(R Z5228 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5962,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u84 Z2707 84),(R Z7512 u92 92),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z605,Z3854,Z605,Z605⟩,⟨Z1365,(R Z5401 u112 112),Z1365,Z1365⟩,⟨(R u121 Z2121 121),(R Z6558 u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2946 57),(R Z7752 u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3353,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z851 65),(R Z4777 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1606,(R Z5634 u112 112),Z1606,Z1606⟩,⟨(R Z2345 u125 125),Z6926,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z3550,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1053,Z4899,Z1053,Z1053⟩,⟨Z1832,(R Z5768 u112 112),Z1832,Z1832⟩,⟨Z2623,Z7203,Z2623,Z2623⟩⟩,⟨⟨Z486,Z3727,Z486,Z486⟩,⟨(R Z1207 u20 20),(R Z5294 u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1981 7),(R Z6062 u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2757,(R Z7594 u92 92),Z2757,Z2757⟩⟩,⟨⟨(R Z647 u69 69),Z4115,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1398,Z5438,Z1398,Z1398⟩,⟨(R Z2187 u98 98),(R Z6698 u108 108),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7808 u98 98) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3410,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z899,Z4804,Z899,Z899⟩,⟨(R u65 Z1704 65),Z5663,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2423,(R Z6982 u92 92),Z2423,Z2423⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3591,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4989,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1869 u108 108),(R Z5797 u112 112),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2656,(R Z7254 u92 92),Z2656,Z2656⟩⟩,⟨⟨Z522,Z3775,Z522,Z522⟩,⟨(R u121 Z1268 121),Z5325,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2019 71),Z6350,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2825,(R Z7645 u92 92),Z2825,Z2825⟩⟩,⟨⟨(R u80 Z689 80),Z4415,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5486,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2232,(R (R Z6840 u92 92) u98 98),Z2232,Z2232⟩,(R u121 Z3058 121)⟩⟩,⟨⟨⟨Z247,Z3445,Z247,Z247⟩,⟨(R u84 Z944 84),(R Z4842 u112 112),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1789,(R Z5695 u120 120),Z1789,Z1789⟩,⟨(R u57 Z2509 57),Z7017,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u65 Z421 65),Z3641,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1125,Z5027,Z1125,Z1125⟩,⟨Z1905,(R Z5835 u120 120),Z1905,Z1905⟩,⟨Z2674,Z7308,Z2674,Z2674⟩⟩,⟨⟨Z554,Z3805,Z554,Z554⟩,⟨Z1322,Z5371,Z1322,Z1322⟩,⟨(R (R Z2077 u112 112) u120 120),Z6474,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u127 Z2869 127),Z7725,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4579 u120 120),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u126 Z1541 126),Z5545,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2249,(R Z6874 u108 108),Z2249,Z2249⟩,(R u126 Z3206 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44082 ok44082)
