import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s39638 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 855771897110446112) (lf 57349)) (node (lf 53330676293663) (lf 9150548916650155622428) (lf 53330676293663) (lf 53330676293663)) (node (lf 69823350956063) (lf 8265105227498765598796) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701911) (lf 1130534361642156102) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1122437) (lf 3359063) (lf 93465468338218) (lf 1122437)) (node (lf 12416491657) (lf 1026919677798383668) (lf 12416491657) (lf 12416491657)) (node (lf 56630687883331) (lf 1117018060370149476) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108016365720846534) (lf 7231871349203642138632) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 5436219409) (lf 1035922481624170540) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 9150485880549023481910) (lf 11879702695) (lf 11879702695)) (node (lf 121509793849485) (lf 1130491477466808342) (lf 121509793849485) (lf 121509793849485)) (node (lf 1666396739890462770) (lf 5682272791614206427148) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1220745) (lf 1117002667811340360) (lf 1220745) (lf 1220745)) (node (lf 105015777091763) (lf 1053952271081603136) (lf 105015777091763) (lf 105015777091763)) (node (lf 14430134471) (lf 1103489671985922086) (lf 14430134471) (lf 14430134471)) (node (lf 991329) (lf 7010591491709087449108) (lf 991329) (lf 991329)))) (node (node (node (lf 1335429) (lf 3473717) (lf 8191237164420267802660) (lf 1335429)) (node (lf 11476967587) (lf 6715425585324827770924) (lf 11476967587) (lf 11476967587)) (node (lf 4362592313) (lf 8043744303011894837332) (lf 4362592313) (lf 4362592313)) (node (lf 6510338129) (lf 5682227753418909384712) (lf 6510338129) (lf 6510338129))) (node (node (lf 42334217707533) (lf 3539301) (lf 101162049732664) (lf 42334217707533)) (node (lf 90068884532267569981440010) (lf 9150539922645040398388) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120453701) (lf 1103478674856214536) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098538) (lf 7453277314084833198088) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12013707411) (lf 837769590141796359) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 1008906380545622070) (lf 11879702701) (lf 11879702701)) (node (lf 6375989323) (lf 1130491477735243802) (lf 6375989323) (lf 6375989323)) (node (lf 9224480056518695862450) (lf 7010501415318493364236) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 102814874558611) (lf 117656200593419) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361651826838) (lf 1117009263874179136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761493) (lf 1130511270018580522) (lf 1761493) (lf 1761493)) (node (lf 3260681) (lf 7305658333195195957270) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 8191183122324250886182) (lf 2483101701)) (node (lf 12148121765) (lf 94566456229932) (lf 12148121765) (lf 12148121765)) (node (lf 15235326147) (lf 1117009264277127252) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 666607517010395144) (lf 15772475619) (lf 15772475619))) (node (node (lf 7527046286980976582794) (lf 3342703) (lf 891820485338775620) (lf 7527046286980976582794)) (node (lf 1351106279510458404) (lf 9150611980239078457396) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 50032947060803) (lf 1130534357481406472) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941733) (lf 8781505937789120135176) (lf 1941733) (lf 1941733))) (node (node (lf 12147925139) (lf 918836587893719098) (lf 12147925139) (lf 12147925139)) (node (lf 12148170899) (lf 1053944574500143162) (lf 12148170899) (lf 12148170899)) (node (lf 12396576851988690042896) (lf 1130496975696117792) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130791) (lf 855760901994168332) (lf 16712130791) (lf 16712130791))) (node (node (lf 1279038238836817932) (lf 1117021359777448042) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16711622837) (lf 1117018059967332416) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867253227720) (lf 1103489673193881656) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3293461) (lf 891795196571336726) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221798021) (lf 3440973) (lf 999890383050244134) (lf 13221798021)) (node (lf 12282290339) (lf 9150620983040286703660) (lf 12282290339) (lf 12282290339)) (node (lf 125907840311491) (lf 1026940570264436826) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 7010456377123196321800) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1433739) (lf 3383707) (lf 1433739) (lf 1433739)) (node (lf 8707655931444491223180) (lf 8486340043499488362550) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129207314768067) (lf 134699570495500) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943791) (lf 5534689831825006821388) (lf 16040943791) (lf 16040943791))) (node (node (lf 12282159251) (lf 119856096297024) (lf 12282159251) (lf 12282159251)) (node (lf 103915996995733) (lf 8634058113476532584506) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698569875) (lf 1103489671851704356) (lf 14698569875) (lf 14698569875)) (node (lf 2056413) (lf 7305604288900155785236) (lf 2056413) (lf 2056413))) (node (node (lf 8117288054694580748428) (lf 963856087936139292) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9224227824150620029082) (lf 963880279876485192) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 1130534361105285182) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522845) (lf 828747000811290650) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548869) (lf 3375405) (lf 8191246169420499304480) (lf 548869)) (node (lf 87046201075363972919820304) (lf 9150566931048665137180) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 69823216705567) (lf 8412724216084984234060) (lf 69823216705567) (lf 69823216705567)) (node (lf 105785658228184424664121374) (lf 1130534361910591562) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1646729) (lf 3440987) (lf 7305766438277950718008) (lf 1646729)) (node (lf 101166211170440) (lf 98964502741044) (lf 101166211170440) (lf 101166211170440)) (node (lf 98531217821735768159698950) (lf 1103458883646619656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720617126) (lf 8191102041038283653128) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10805715081) (lf 819754097288069172) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 8043699250522946633782) (lf 12819226795) (lf 12819226795)) (node (lf 1062970472097464516) (lf 1130496975025029142) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007251) (lf 7010456379322219577356) (lf 2007251) (lf 2007251))) (node (node (lf 1515657) (lf 1035940073810214988) (lf 1515657) (lf 1515657)) (node (lf 101717107859607) (lf 981896874993221696) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577650887) (lf 1130514568285077542) (lf 16577650887) (lf 16577650887)) (node (lf 3187075) (lf 7231979442191768993812) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 3424567) (lf 90166933454884) (lf 1335431)) (node (lf 12013854883) (lf 9150395803058917769260) (lf 12013854883) (lf 12013854883)) (node (lf 35737953509409) (lf 8265123246295321624660) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101321377) (lf 6789032397843495747592) (lf 15101321377) (lf 15101321377))) (node (node (lf 81000833945388945089052676) (lf 3228009) (lf 882809985938522174) (lf 81000833945388945089052676)) (node (lf 129204361715875) (lf 8412679166894570913844) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535120453641) (lf 1130507969201946632) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962027) (lf 7305739390291907379208) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14161207443) (lf 900819990360948790) (lf 14161207443) (lf 14161207443)) (node (lf 1450157) (lf 9150620988537844842550) (lf 1450157) (lf 1450157)) (node (lf 7449862223) (lf 1130500273828397082) (lf 7449862223) (lf 7449862223)) (node (lf 2007221) (lf 6789149493632830849036) (lf 2007221) (lf 2007221))) (node (node (lf 837755303000948874) (lf 1035947770391609434) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 66524279136309) (lf 1117010363385823296) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711868617) (lf 138000118448170) (lf 16711868617) (lf 16711868617)) (node (lf 3195149) (lf 7453250300183650320406) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 7305766428382346068006) (lf 4630618117)) (node (lf 15369281669) (lf 918828890439909420) (lf 15369281669) (lf 15369281669)) (node (lf 14161633475) (lf 8412724221582542372950) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 6124994647185017716744) (lf 15772442787) (lf 15772442787))) (node (node (lf 647185) (lf 3424627) (lf 107759119499332) (lf 647185)) (node (lf 97318390292645) (lf 1035926878798266420) (lf 97318390292645) (lf 97318390292645)) (node (lf 99739700883462732043010058) (lf 1130488178260787212) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676909) (lf 8191237149027105013768) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295474325) (lf 1008908580441292858) (lf 14295474325) (lf 14295474325)) (node (lf 12550824099) (lf 9150485882748046737466) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 134700912476192) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 8781532961585907662860) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914654638235) (lf 774704902110019612) (lf 103914654638235) (lf 103914654638235)) (node (lf 1414164371814629418) (lf 1117021358502264896) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558295504352788506) (lf 134702523088952) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277079) (lf 6789122479731647971354) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3178833) (lf 7010591503803715354666) (lf 319495)) (node (lf 15503646887) (lf 819754092523339828) (lf 15503646887) (lf 15503646887)) (node (lf 125907571875973) (lf 1053962168028708954) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616103) (lf 693629114774667272) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695919) (lf 85771235622940) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 900819985864589366) (lf 1433647) (lf 1433647)) (node (lf 8634058123378647646346) (lf 1130493676355878932) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1076488969238724782) (lf 6124985642184786214924) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 963870385950048390) (lf 126452897726528) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9002857885867424759956) (lf 9150611983537613340730) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1531270608053633044) (lf 134701180911652) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007229) (lf 6789122476433113088020) (lf 2007229) (lf 2007229))) (node (node (lf 8117414157133615890572) (lf 1116978477548437532) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685107381) (lf 9150593976835685220424) (lf 12685107381) (lf 12685107381)) (node (lf 14832853149) (lf 134703328395332) (lf 14832853149) (lf 14832853149)) (node (lf 3277089) (lf 7305793443383040573466) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548875) (lf 3178801) (lf 7010510435711887654948) (lf 548875)) (node (lf 123705863938193) (lf 1008892086894460956) (lf 123705863938193) (lf 123705863938193)) (node (lf 105015911309487) (lf 8486529206778466173004) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025162959) (lf 138004682096720) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 352267) (lf 3318163) (lf 7305793459875714990136) (lf 352267)) (node (lf 32438747504683) (lf 9150485879449511854132) (lf 32438747504683) (lf 32438747504683)) (node (lf 127008023044291) (lf 1103469878763061256) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755017) (lf 7010528434717234380808) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1204243) (lf 918833289358835764) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 954863185017077814) (lf 16040583343) (lf 16040583343)) (node (lf 8707854107422429315212) (lf 1103489670912180246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 693631313797922828) (lf 2023635) (lf 2023635))) (node (node (lf 50029725442067) (lf 116557561708628) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015642742935) (lf 1117004865827602496) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 134701315325990) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260675) (lf 891794097059708948) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3359035) (lf 7453250308979743342630) (lf 1597579)) (node (lf 8338730055520019054755) (lf 819749698637578284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 1008922873220038740) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 630578719991365640) (lf 6913040483) (lf 6913040483))) (node (node (lf 95118293082253) (lf 3391851) (lf 891817186803892286) (lf 95118293082253)) (node (lf 8633913991695816810634) (lf 8486484157588052852788) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 57729259970569) (lf 1103492968507588616) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234498218) (lf 828737105206640648) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1220629) (lf 1026920779927552054) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 1116992771602710582) (lf 3691421747) (lf 3691421747)) (node (lf 14966972615) (lf 1130512368456482842) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 7453250294686092181516) (lf 8121147479) (lf 8121147479))) (node (node (lf 981886983751221386) (lf 119856096591962) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1405189058732695606) (lf 1117012562409111616) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 16711950549) (lf 1130534359763107882) (lf 16711950549) (lf 16711950549)) (node (lf 3162383) (lf 7305766419586253045782) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 7305793449980110340134) (lf 9463472261)) (node (lf 1368103) (lf 963864886713696300) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 9150611998930776129622) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139018789) (lf 7305586267904576503816) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385055) (lf 3408249) (lf 999907975236288582) (lf 385055)) (node (lf 103915460059277) (lf 837769590544482358) (lf 103915460059277) (lf 103915460059277)) (node (lf 113813212455107) (lf 1130507969470382092) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503584176538450182222) (lf 8191246156226359771144) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 117110136348821) (lf 1116994971498381370) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638579237) (lf 9150503897146556252218) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839151123) (lf 137999447556128) (lf 5839151123) (lf 5839151123)) (node (lf 8121147449) (lf 909804097522712588) (lf 8121147449) (lf 8121147449))) (node (node (lf 103914386186381) (lf 9150395794262824747036) (lf 103914386186381) (lf 103914386186381)) (node (lf 105016045559979) (lf 8486421118188385828936) (lf 105016045559979) (lf 105016045559979)) (node (lf 121510733373595) (lf 1103489673596534846) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195163) (lf 7453205266386399789082) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1368199) (lf 3293521) (lf 7453340383171314171946) (lf 1368199)) (node (lf 11879637157) (lf 819754096684089396) (lf 11879637157) (lf 11879637157)) (node (lf 8412634141899923931268) (lf 9150612004428334268512) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798918) (lf 7305631303900850290696) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214731789) (lf 1035913685531148316) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 981884780365217846) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921869) (lf 1130507970007253012) (lf 44535388921869) (lf 44535388921869)) (node (lf 15973843120) (lf 7010429357724455305228) (lf 15973843120) (lf 15973843120))) (node (node (lf 1237141) (lf 136348502523968) (lf 1237141) (lf 1237141)) (node (lf 1499191) (lf 9150639005135377612858) (lf 1499191) (lf 1499191)) (node (lf 14832803989) (lf 134701181108260) (lf 14832803989) (lf 14832803989)) (node (lf 1126034063100707004) (lf 7453205263087864905748) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 6375612447) (lf 900805695837372444) (lf 6375612447) (lf 6375612447)) (node (lf 12685058205) (lf 1026930674659786824) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 1130534361507938372) (lf 14832804045) (lf 14832804045)) (node (lf 3309861) (lf 891797395594592282) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326257) (lf 7305766427282834440228) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 9150620974244193681436) (lf 2617548835) (lf 2617548835)) (node (lf 12819284142) (lf 9150621000632472748108) (lf 12819284142) (lf 12819284142)) (node (lf 123160269373646) (lf 134706147213416) (lf 123160269373646) (lf 123160269373646))) (node (node (lf 1400971) (lf 3391845) (lf 8191246182614638837816) (lf 1400971)) (node (lf 58827831861283) (lf 918833288486420532) (lf 58827831861283) (lf 58827831861283)) (node (lf 8486466154191170060422) (lf 1103473177297993736) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621361843598295112) (lf 765686708812726280) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 5570207763) (lf 1053941278180196404) (lf 5570207763) (lf 5570207763)) (node (lf 1369121227842879504) (lf 8634058111277509328950) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5436465223) (lf 1130525562327777302) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 7231844329804901122060) (lf 2056371) (lf 2056371))) (node (node (lf 85231410240267290920763402) (lf 1035945571368353878) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7010591510958326464662) (lf 1008922871206674496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 1130500274902138922) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3514795) (lf 7010456384819777716246) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3162431) (lf 7231952430489609371686) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 1008900880973955116) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033746499) (lf 9150621005030519259220) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 5682263782215928414216) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552966797) (lf 3162479) (lf 8781650082664010203198) (lf 112711552966797)) (node (lf 26941055131685) (lf 8486511179185817124916) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512009) (lf 1130525561388253192) (lf 13490512009) (lf 13490512009)) (node (lf 1941739) (lf 7453340364479616499720) (lf 1941739) (lf 1941739))) (node (node (lf 46732801122309) (lf 1116992772475125814) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959840787) (lf 981886979388473402) (lf 3959840787) (lf 3959840787)) (node (lf 53331750395977) (lf 137999044902938) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800631) (lf 828739302619283468) (lf 8523800631) (lf 8523800631))) (node (node (lf 15944730714125) (lf 1053968765970890854) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622839) (lf 1053965465221333056) (lf 16711622839) (lf 16711622839)) (node (lf 16711950537) (lf 134701986218032) (lf 16711950537) (lf 16711950537)) (node (lf 3293455) (lf 7305793441184017317910) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074117765) (lf 3244363) (lf 8191246172719034187814) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 1008900882987483180) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926090784102505085681668) (lf 1117010363788755030) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603338648727093284) (lf 675614717875765256) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1187979) (lf 3539321) (lf 111057654382666) (lf 1187979)) (node (lf 103915460010125) (lf 7896044233139708969014) (lf 103915460010125) (lf 103915460010125)) (node (lf 129206375243971) (lf 1130514566540247052) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503584176538181550126) (lf 8191264170624869285896) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10256777031044682629126) (lf 109960491499584) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11363446580124630417428) (lf 8043744288718243676218) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14698602707) (lf 1130496975964553252) (lf 14698602707) (lf 14698602707)) (node (lf 2056427) (lf 6272586620770541846548) (lf 2056427) (lf 2056427))) (node (node (lf 121506840682637) (lf 8043618171436002656284) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015911276699) (lf 954873080621727816) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675210) (lf 138001460625470) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326235) (lf 7010510430214329516058) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9740205138888510980100) (lf 3424597) (lf 882798992432857130) (lf 9740205138888510980100)) (node (lf 11879637129) (lf 954862082686713908) (lf 11879637129) (lf 11879637129)) (node (lf 1630279) (lf 1117015861346893920) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 7453223270889304653832) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473609) (lf 954857688331354156) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 1053942375476887606) (lf 4228243495) (lf 4228243495)) (node (lf 1495239061920104460) (lf 134700107366420) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974899) (lf 666609716033650700) (lf 974899) (lf 974899))) (node (node (lf 1237129) (lf 918844280247222279) (lf 1237129) (lf 1237129)) (node (lf 65424767508503) (lf 954873077803057216) (lf 65424767508503) (lf 65424767508503)) (node (lf 52232641372183) (lf 1103483074916057126) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 738671708118220820) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112407) (lf 954848891365916700) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244535) (lf 8486457149184428113996) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 1130525565549002822) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 7305676353091263610912) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 90117) (lf 3244331) (lf 7305793446681575456800) (lf 90117)) (node (lf 53330676293661) (lf 963856090620674076) (lf 53330676293661) (lf 53330676293661)) (node (lf 34638576148527) (lf 963882478899740748) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701855) (lf 138002265931850) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1187977) (lf 3408215) (lf 7305766433879904206896) (lf 1187977)) (node (lf 12416589961) (lf 1035926877187342388) (lf 12416589961) (lf 12416589961)) (node (lf 98530627489893313900199942) (lf 9150639029324633423974) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846502) (lf 7305658325498614562824) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9731940489) (lf 1053936880133685292) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 900819989488533558) (lf 12819243183) (lf 12819243183)) (node (lf 130305886871693) (lf 1103472078725873686) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023669) (lf 6125012663782550487052) (lf 2023669) (lf 2023669))) (node (node (lf 1515669) (lf 1117002668079775816) (lf 1515669) (lf 1515669)) (node (lf 105015777091751) (lf 1117002666804314176) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967038151) (lf 1130511269750145062) (lf 14967038151) (lf 14967038151)) (node (lf 991297) (lf 828743700665794580) (lf 991297) (lf 991297)))) (node (node (node (lf 1597573) (lf 3506485) (lf 882795693897973796) (lf 1597573)) (node (lf 12013838499) (lf 810742495222071340) (lf 12013838499) (lf 12013838499)) (node (lf 35738356162593) (lf 8265105231896812109908) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 5903588682303826657288) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 42333143932933) (lf 3359079) (lf 999900279326097464) (lf 42333143932933)) (node (lf 102816082665643) (lf 954862085505450036) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259987013) (lf 1130500272620437512) (lf 57729259987013) (lf 57729259987013)) (node (lf 1630361895557480490) (lf 792708306576998408) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14161191059) (lf 837769595577647158) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 9150611981338590085174) (lf 11879702701) (lf 11879702701)) (node (lf 7449731147) (lf 1130493676758532122) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 7231862344203410636812) (lf 2040053) (lf 2040053))) (node (node (lf 120407060603027) (lf 117657073336406) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653868811560468630) (lf 116556688949312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101255881) (lf 1103490771766001706) (lf 15101255881) (lf 15101255881)) (node (lf 3293449) (lf 7453232285785140805654) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 828753597881057318) (lf 4630585349)) (node (lf 15369347237) (lf 9150485875051465343020) (lf 15369347237) (lf 15369347237)) (node (lf 13624729795) (lf 8486484176279750525014) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 8191020976244990836744) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046286980775231620) (lf 3482023) (lf 909834882237677636) (lf 7527046286980775231620)) (node (lf 1351106279510458380) (lf 1026919679543509044) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 58829979623499) (lf 1103463281961631756) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941709) (lf 7305793433487435923464) (lf 1941709) (lf 1941709))) (node (node (lf 117108525670547) (lf 954865384912748602) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550856883) (lf 1116994970222854202) (lf 12550856883) (lf 12550856883)) (node (lf 12396644407632502292496) (lf 1130507970812559392) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130775) (lf 7305793435686459179020) (lf 16712130775) (lf 16712130775))) (node (node (lf 1279039888305586188) (lf 128652189614186) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 2039993) (lf 125352782102592) (lf 2039993) (lf 2039993)) (node (lf 1794139) (lf 1130511270958104632) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 82470352060438) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1105927) (lf 3457357) (lf 91266445082662) (lf 1105927)) (node (lf 15503515811) (lf 9150638997438796218412) (lf 15503515811) (lf 15503515811)) (node (lf 125908377182403) (lf 8634112174264247173210) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099008066820014244) (lf 7231817306008113594376) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1695883) (lf 136348770959367) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488486540) (lf 8633913996089433210934) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8043708269824413548682) (lf 137998105378828) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 5682263784414951669772) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429642899) (lf 123154362794048) (lf 14429642899) (lf 14429642899)) (node (lf 99517816152213) (lf 9150566947541339553850) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 1103490771363348516) (lf 1744981) (lf 1744981)) (node (lf 2056381) (lf 7453178241490100633620) (lf 2056381) (lf 2056381))) (node (node (lf 8117414157133615939732) (lf 1008892084880932892) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9224227824150619963546) (lf 8265123239698251857992) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305051) (lf 1103490773510832196) (lf 15101305051) (lf 15101305051)) (node (lf 3178785) (lf 7231979445490303877146) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548871) (lf 3440941) (lf 891800694129475616) (lf 548871)) (node (lf 10625756967207516225552) (lf 981870489130188828) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 96111964126363120197550110) (lf 8634085144969901506636) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 105785658223678075989245982) (lf 138003608223824) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 1138699) (lf 3473755) (lf 7453340390867895566392) (lf 1138699)) (node (lf 101166882275464) (lf 7822320306140008218676) (lf 101166882275464) (lf 101166882275464)) (node (lf 127007486189767) (lf 1130480481410842632) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870067985174806694) (lf 747672311913824264) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456905) (lf 837768496066019380) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 8265060179407863906358) (lf 16040452267) (lf 16040452267)) (node (lf 990904631520952460) (lf 1130504671606538262) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007219) (lf 7231817308207136849932) (lf 2007219) (lf 2007219))) (node (node (lf 828750302433935496) (lf 1117004867103031372) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015642841255) (lf 1008918473160097856) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430036119) (lf 134701315129382) (lf 14430036119) (lf 14430036119)) (node (lf 3195139) (lf 8191210134026410508308) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3178809) (lf 6789167522324991524902) (lf 1597575)) (node (lf 15235080355) (lf 810742499382820908) (lf 15235080355) (lf 15235080355)) (node (lf 4362543153) (lf 9150566961834990714964) (lf 4362543153) (lf 4362543153)) (node (lf 15101304993) (lf 7010393326728413020168) (lf 15101304993) (lf 15101304993))) (node (node (lf 81000834017446539126980612) (lf 3309929) (lf 882809987549134910) (lf 81000834017446539126980612)) (node (lf 129205167055019) (lf 9150548929844295155764) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729259986953) (lf 1103489669972656136) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407411765419) (lf 7453313342881852227592) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12013756563) (lf 918834388870463542) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 1035927978309894198) (lf 11879686289) (lf 11879686289)) (node (lf 13893198023) (lf 1130504671874973722) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 7010528436916257636364) (lf 2023543) (lf 2023543))) (node (node (lf 981870491076804746) (lf 1053962168901124186) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 66524816023607) (lf 117656200593472) (lf 66524816023607) (lf 66524816023607)) (node (lf 1761481) (lf 1130525563669954602) (lf 1761481) (lf 1761481)) (node (lf 3244301) (lf 7010591492808599076886) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 7453340380972290916390) (lf 2483200005)) (node (lf 125906229502117) (lf 9150539918246993887276) (lf 125906229502117) (lf 125906229502117)) (node (lf 15235375299) (lf 8486511197877514797142) (lf 15235375299) (lf 15235375299)) (node (lf 8634112179769926238370) (lf 6272568599774962565128) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 253963) (lf 3506547) (lf 1071964470836527172) (lf 253963)) (node (lf 97318390292621) (lf 9150639001836842729524) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291179273090748661770) (lf 1130493675819008012) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906480301) (lf 882780300735184904) (lf 15906480301) (lf 15906480301))) (node (node (lf 12147925125) (lf 1026922978950807610) (lf 12147925125) (lf 12147925125)) (node (lf 12550824083) (lf 900822188511789114) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 137999447359520) (lf 5839167571) (lf 5839167571)) (node (lf 16577650871) (lf 891789697402585100) (lf 16577650871) (lf 16577650871))) (node (node (lf 86322065875085) (lf 774704906270769180) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414164371814629402) (lf 128651317035072) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610379350227) (lf 138001057972280) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293463) (lf 7010483408616565243930) (lf 3293463) (lf 3293463)))) (node (node (node (lf 581639) (lf 3211601) (lf 828755796904312874) (lf 581639)) (node (lf 127005875298467) (lf 7822239241346715402292) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907840311429) (lf 1117012562812010586) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273252903) (lf 8191047997842755108872) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 927837190414745734) (lf 954848891969896476) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3288719403) (lf 918834384642506806) (lf 3288719403) (lf 3288719403)) (node (lf 8634058124478159274122) (lf 1130494775867523092) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040960177) (lf 6272559594774731063308) (lf 16040960177) (lf 16040960177))) (node (node (lf 10805764245) (lf 126450682822667) (lf 10805764245) (lf 10805764245)) (node (lf 9002839869819446395028) (lf 1026922978078392378) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 186922681532436) (lf 137999715794980) (lf 186922681532436) (lf 186922681532436)) (node (lf 1941725) (lf 7010483405318030360596) (lf 1941725) (lf 1941725))) (node (node (lf 2214846491) (lf 85770363207708) (lf 2214846491) (lf 2214846491)) (node (lf 12685107373) (lf 1008916276150272072) (lf 12685107373) (lf 12685107373)) (node (lf 15101305045) (lf 138001863278660) (lf 15101305045) (lf 15101305045)) (node (lf 3293473) (lf 882790194729222170) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 286739) (lf 3211569) (lf 7010528450110397169700) (lf 286739)) (node (lf 15100813457) (lf 9150611967044938924060) (lf 15100813457) (lf 15100813457)) (node (lf 105015844192430) (lf 8634103159368411021388) (lf 105015844192430) (lf 105015844192430)) (node (lf 122610245099727) (lf 134705073422430) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 614411) (lf 3342687) (lf 882806687403638840) (lf 614411)) (node (lf 58827831877675) (lf 7822338320538517733428) (lf 58827831877675) (lf 58827831877675)) (node (lf 127008023109831) (lf 1130491476527284232) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738633) (lf 7231889363602151653384) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1543675923) (lf 954862086109429812) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 8043744286519220420662) (lf 1450033) (lf 1450033)) (node (lf 1062970472097415308) (lf 1130512368188047382) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023603) (lf 6272613637970259607564) (lf 2023603) (lf 2023603))) (node (node (lf 50031738724379) (lf 981902375839809622) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802505322663) (lf 112158642372672) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 137999850209318) (lf 122609976533143) (lf 122609976533143)) (node (lf 3318163) (lf 909808493958610964) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3391803) (lf 8781415882289246978086) (lf 1335443)) (node (lf 1351717) (lf 918828887084367916) (lf 1351717) (lf 1351717)) (node (lf 5033730115) (lf 8486529211176512684116) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 8190984947447971807240) (lf 7181475939) (lf 7181475939))) (node (node (lf 112710479126669) (lf 3441003) (lf 909831585313407038) (lf 112710479126669)) (node (lf 8633913990596238000266) (lf 9150566944242804670516) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874249) (lf 1130514566271811592) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234301610) (lf 8781478916191355863048) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004465157) (lf 1035927979182309430) (lf 29139004465157) (lf 29139004465157)) (node (lf 3959857203) (lf 900822184887844922) (lf 3959857203) (lf 3959857203)) (node (lf 16040714439) (lf 1130514567479771162) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 765688907835981836) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286173) (lf 1117015862219309152) (lf 1286173) (lf 1286173)) (node (lf 12416639157) (lf 119855223881792) (lf 12416639157) (lf 12416639157)) (node (lf 1843413) (lf 1130507971886301232) (lf 1843413) (lf 1843413)) (node (lf 3211535) (lf 7453340372176197894166) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 882796791798988838) (lf 11074084997)) (node (lf 30239724199971) (lf 8486484153190006341676) (lf 30239724199971) (lf 30239724199971)) (node (lf 55530505183301) (lf 1026938371241181270) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603338648727339076) (lf 7453160220494521352200) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 647199) (lf 3449251) (lf 108858631127110) (lf 647199)) (node (lf 103915728511141) (lf 7379535399074901999670) (lf 103915728511141) (lf 103915728511141)) (node (lf 120410416455883) (lf 1103489670241091596) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503584176538450182190) (lf 891787499989942280) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 7822230220957683957892) (lf 102263910547514) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638464533) (lf 918836587021303866) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698586323) (lf 1130534359092019232) (lf 14698586323) (lf 14698586323)) (node (lf 8121032761) (lf 76972793921548) (lf 8121032761) (lf 8121032761))) (node (node (lf 88521223348365) (lf 810733703289798684) (lf 88521223348365) (lf 88521223348365)) (node (lf 105016045559963) (lf 9150503904843137646664) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066955) (lf 1130511271360757822) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 720660608143589402) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1630343) (lf 3342673) (lf 855777394668585002) (lf 1630343)) (node (lf 12416508069) (lf 8043618184630142189620) (lf 12416508069) (lf 12416508069)) (node (lf 8412670170696942895236) (lf 1026943868799320160) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526599) (lf 720650712538939400) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473613) (lf 1116978478555529244) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 1008906378532094006) (lf 3154468903) (lf 3154468903)) (node (lf 42336231399437) (lf 1103489670777962516) (lf 42336231399437) (lf 42336231399437)) (node (lf 1949872) (lf 7231790286609372577804) (lf 1949872) (lf 1949872))) (node (node (lf 10805764233) (lf 136348770959424) (lf 10805764233) (lf 10805764233)) (node (lf 34638441930791) (lf 1053944575842664506) (lf 34638441930791) (lf 34638441930791)) (node (lf 14295802005) (lf 1103512761596231716) (lf 14295802005) (lf 14295802005)) (node (lf 8523735135) (lf 720657309608706068) (lf 8523735135) (lf 8523735135))) (node (node (lf 2080595991) (lf 9150503880653881835548) (lf 2080595991) (lf 2080595991)) (node (lf 12684992669) (lf 8634112164368642523208) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 1130514570432561222) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 84669375315994) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 855774096133701668) (lf 1106053)) (node (lf 2885984291) (lf 9150638988642703196188) (lf 2885984291) (lf 2885984291)) (node (lf 105015844192430) (lf 9150639015030982262860) (lf 105015844192430) (lf 105015844192430)) (node (lf 123160269340878) (lf 138004682096744) (lf 123160269340878) (lf 123160269340878))) (node (node (lf 1663115) (lf 3424613) (lf 891813888269008952) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 8265096207105371308084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8486466157489772093574) (lf 1130494775062216712) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1925227) (lf 8191120055436793167880) (lf 1925227) (lf 1925227))) (node (node (lf 1812127763) (lf 1116991672695062580) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 981884782781349942) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376005711) (lf 134700241584150) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 7305631306099873546252) (lf 1859795) (lf 1859795))) (node (node (lf 85232590831888008332066826) (lf 1117010364392734806) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651925158) (lf 1026937269984591936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101255893) (lf 1130504672948715562) (lf 15101255893) (lf 15101255893)) (node (lf 3178761) (lf 7305604289999667413014) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3277119) (lf 7305739406784581795878) (lf 1089541)) (node (lf 12148056227) (lf 1026915279751872556) (lf 12148056227) (lf 12148056227)) (node (lf 13356277955) (lf 1035944470984310868) (lf 13356277955) (lf 13356277955)) (node (lf 15772459235) (lf 5903624711100845686792) (lf 15772459235) (lf 15772459235))) (node (node (lf 6346382602072256233604) (lf 3244399) (lf 1071961172301643838) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 9150593965840568942644) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490495625) (lf 134699302060040) (lf 13490495625) (lf 13490495625)) (node (lf 15906726117) (lf 855758701360300040) (lf 15906726117) (lf 15906726117))) (node (node (lf 10182836931262867980292) (lf 100064887291958) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282405043) (lf 1008908577555349562) (lf 12282405043) (lf 12282405043)) (node (lf 53331750363153) (lf 1130534358689366042) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986798679) (lf 828739304229896204) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888187405) (lf 1117019160754192486) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622839) (lf 1117015860944044096) (lf 16711622839) (lf 16711622839)) (node (lf 1843401) (lf 138000521101360) (lf 1843401) (lf 1843401)) (node (lf 3326223) (lf 882787995705966614) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221601413) (lf 3260747) (lf 909818389563260966) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 8486529189186280128556) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681079912863791333380) (lf 8486511200076538052698) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 125909316706469) (lf 5903651732698609958920) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187975) (lf 3187075) (lf 1071967769371410506) (lf 1187975)) (node (lf 130303739076749) (lf 8043618185729653817398) (lf 130303739076749) (lf 130303739076749)) (node (lf 129207314784459) (lf 134699570298892) (lf 129207314784459) (lf 129207314784459)) (node (lf 110621361574202983892762670) (lf 999873890375827464) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10256777044238822162438) (lf 112155286831111) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1387137825643986964) (lf 963872583295090746) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134467) (lf 1103478676735262756) (lf 14430134467) (lf 14430134467)) (node (lf 2056411) (lf 6789095454835348815892) (lf 2056411) (lf 2056411))) (node (node (lf 103914386137229) (lf 900805692213428252) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911211163) (lf 8043744296414825070664) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675162) (lf 1130525565012131902) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375389) (lf 7305658335394219212826) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740205138888510980100) (lf 3473749) (lf 8781532978078582079530) (lf 9740205138888510980100)) (node (lf 12416508041) (lf 963869282075672628) (lf 12416508041) (lf 12416508041)) (node (lf 47833655337027) (lf 9150621013826612281444) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805726941351) (lf 6272640657369000624136) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5435957257) (lf 963864887586111532) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 1116992771199598646) (lf 7449468967) (lf 7449468967)) (node (lf 1495237412451287052) (lf 137998642249748) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811091) (lf 8191020978444014092300) (lf 811091) (lf 811091))) (node (node (lf 1515671) (lf 918844284475113544) (lf 1515671) (lf 1515671)) (node (lf 34638307680279) (lf 963880277192015936) (lf 34638307680279) (lf 34638307680279)) (node (lf 12618104422856248672326) (lf 1130504672680280102) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1040505) (lf 8191093040436098662420) (lf 1040505) (lf 1040505))) (node (node (lf 6375596055) (lf 8043744272225569259548) (lf 6375596055) (lf 6375596055)) (node (lf 69823350956091) (lf 9150539935839179931724) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690034775) (lf 134703462809670) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309863) (lf 7010591498306157215776) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 882793493264105504) (lf 155653)) (node (lf 10625612834976808796176) (lf 8265123215508996046876) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 69823216705591) (lf 8265123241897275113548) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 1130525565817438282) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 13490069641) (lf 3490135) (lf 891809488611885104) (lf 13490069641)) (node (lf 828759099600830600) (lf 1053941275965259828) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217785703672605851654) (lf 1117019159881777254) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071983720075411622) (lf 7453232278088559411208) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10805715085) (lf 1116987274916986924) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 7822338321638029361206) (lf 16040468655) (lf 16040468655)) (node (lf 121509793800333) (lf 1103473178237517846) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056437) (lf 6272586616372495335436) (lf 2056437) (lf 2056437))) (node (node (lf 1319049) (lf 981896878281670732) (lf 1319049) (lf 1319049)) (node (lf 105015777091735) (lf 109959619084352) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577716439) (lf 1103490771497566246) (lf 16577716439) (lf 16577716439)) (node (lf 794689) (lf 8191183112428646236180) (lf 794689) (lf 794689)))) (node (node (node (lf 1138823) (lf 3522869) (lf 8781532974780047196196) (lf 1138823)) (node (lf 15235063971) (lf 7822230229749414133804) (lf 15235063971) (lf 15235063971)) (node (lf 4362592305) (lf 9150548947436481200212) (lf 4362592305) (lf 4362592305)) (node (lf 6510223393) (lf 6124949611188743929864) (lf 6510223393) (lf 6510223393))) (node (node (lf 42334217805837) (lf 3457383) (lf 1071957873766760504) (lf 42334217805837)) (node (lf 102815948431523) (lf 8043744285419708792884) (lf 102815948431523) (lf 102815948431523)) (node (lf 40136939708425) (lf 1103483072902791176) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355938164155175485482) (lf 7010591485112017682440) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10403111059) (lf 100064618348598) (lf 10403111059) (lf 10403111059)) (node (lf 1450159) (lf 1026920779055136822) (lf 1450159) (lf 1450159)) (node (lf 6375989319) (lf 1130494776270176282) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 8191093036038052151308) (lf 2007269) (lf 2007269))) (node (node (lf 120409073885339) (lf 1008926172627337306) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515577) (lf 1008923970718318656) (lf 1515577) (lf 1515577)) (node (lf 16711950551) (lf 1130512369530224682) (lf 16711950551) (lf 16711950551)) (node (lf 3326217) (lf 747680008495218710) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 8781478932684030279718) (lf 1409392645)) (node (lf 12148056197) (lf 900814491930394668) (lf 12148056197) (lf 12148056197)) (node (lf 14161600707) (lf 9150566962934502342742) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 666607518621007880) (lf 15504007331) (lf 15504007331))) (node (node (lf 253969) (lf 3359091) (lf 909834883848290372) (lf 253969)) (node (lf 1351104630041640972) (lf 8634112153373526245428) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 58829979639883) (lf 1130484879725854732) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941677) (lf 7453367386077380771848) (lf 1941677) (lf 1941677))) (node (node (lf 10537312389) (lf 981886982408585274) (lf 10537312389) (lf 10537312389)) (node (lf 12282388643) (lf 102263037624378) (lf 12282388643) (lf 12282388643)) (node (lf 12396644407632502259728) (lf 1130512368859136032) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130743) (lf 7453367388276404027404) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223397525) (lf 136348502573176) (lf 88521223397525) (lf 88521223397525)) (node (lf 1531963) (lf 1117019159478976576) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 1103490772705525816) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 6125039693076896153626) (lf 3211543) (lf 3211543)))) (node (node (node (lf 73735) (lf 3490125) (lf 7010555475006696325162) (lf 73735)) (node (lf 12282355879) (lf 1053936879261270060) (lf 12282355879) (lf 12282355879)) (node (lf 125907840344261) (lf 1035947769519194202) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 7305604282303086018568) (lf 1892455) (lf 1892455))) (node (node (lf 1433735) (lf 810733704162213916) (lf 1433735) (lf 1433735)) (node (lf 8707709974640019669132) (lf 9150422830154240180278) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8634004080183119200394) (lf 1130534357749841932) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911023) (lf 5903624713299868942348) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429905047) (lf 123151745286155) (lf 14429905047) (lf 14429905047)) (node (lf 103915996881045) (lf 981886981804605498) (lf 103915996881045) (lf 103915996881045)) (node (lf 186922681647172) (lf 1130512369127571492) (lf 186922681647172) (lf 186922681647172)) (node (lf 2007277) (lf 693635711844433940) (lf 2007277) (lf 2007277))) (node (node (lf 8117414157133615939724) (lf 1026906483658850332) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224218816401005428890) (lf 9150566955237920948296) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832853205) (lf 1130512371275055172) (lf 14832853205) (lf 14832853205)) (node (lf 3211553) (lf 7305766421785276301338) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 155659) (lf 3457325) (lf 87967910199328) (lf 155659)) (node (lf 10805813393) (lf 8634085118581622439964) (lf 10805813393) (lf 10805813393)) (node (lf 96114251527134608856891422) (lf 9150593979034708475980) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 123710025195735) (lf 16442523728) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 106507) (lf 3244383) (lf 8191210153817619808312) (lf 106507)) (node (lf 101166882259080) (lf 7896107282434980642868) (lf 101166882259080) (lf 101166882259080)) (node (lf 127008023060679) (lf 1130485978969063432) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755045) (lf 8781397851398063046664) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879587985) (lf 98965106720820) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 918834387998048310) (lf 12819226791) (lf 12819226791)) (node (lf 1062962225558880396) (lf 1103486372377247766) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056439) (lf 7305604284502109274124) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 112159515197516) (lf 1269787) (lf 1269787)) (node (lf 105015642841239) (lf 1026932871938015296) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631495) (lf 137999850012710) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227907) (lf 8191237155624174780436) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3277113) (lf 7010528451209908797478) (lf 1204363)) (node (lf 12013887651) (lf 819749694476828716) (lf 12013887651) (lf 12013887651)) (node (lf 4362543137) (lf 981901275455766612) (lf 4362543137) (lf 4362543137)) (node (lf 123709958095008) (lf 7305541231908302716936) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 81000834017453136398098442) (lf 3342697) (lf 891817185193279550) (lf 81000834017453136398098442)) (node (lf 6862972516324592599178) (lf 963869284760207412) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729796874309) (lf 1103490769484300296) (lf 57729796874309) (lf 57729796874309)) (node (lf 129207851638955) (lf 828737103596027912) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14161240211) (lf 981884783653765174) (lf 14161240211) (lf 14161240211)) (node (lf 1450129) (lf 9150639002936354357302) (lf 1450129) (lf 1450129)) (node (lf 14966972619) (lf 1130507970409906202) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 7231889365801174908940) (lf 8523817079) (lf 8523817079))) (node (node (lf 981886983818403978) (lf 1117012563684425818) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 66524816023605) (lf 1008926169741606976) (lf 66524816023605) (lf 66524816023605)) (node (lf 2040023) (lf 134701583761450) (lf 2040023) (lf 2040023)) (node (lf 3293453) (lf 7453313350578433622038) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 8191210143922015158310) (lf 4630683653)) (node (lf 125906229436549) (lf 954857687458938924) (lf 125906229436549) (lf 125906229436549)) (node (lf 8338874188302428700867) (lf 9150593984532266614870) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 7010438362724686807048) (lf 1876069) (lf 1876069))) (node (node (lf 385035) (lf 3252619) (lf 909835983359918150) (lf 385035)) (node (lf 103915460059301) (lf 1053941277307781172) (lf 103915460059301) (lf 103915460059301)) (node (lf 99740291233317385855918090) (lf 1130494775330652172) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 7453376393276635529224) (lf 1957999) (lf 1957999))) (node (node (lf 14295670933) (lf 1035930178205564986) (lf 14295670933) (lf 14295670933)) (node (lf 6863008549520194945170) (lf 7822338323837052616762) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107603027) (lf 1130525562998865952) (lf 6107603027) (lf 6107603027)) (node (lf 1117028512710705334) (lf 8191246158425383026700) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 103914386186389) (lf 810733699129049116) (lf 103914386186389) (lf 103914386186389)) (node (lf 1414164371814563866) (lf 136347898544192) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610379350171) (lf 1130525564609478712) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326231) (lf 7231844337501482516506) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1122439) (lf 3244369) (lf 7231979454286396899370) (lf 1122439)) (node (lf 127005875364007) (lf 7896026217641687826484) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172896167502018) (lf 8486529217773582450784) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808365639) (lf 6789122469836043321352) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1187857) (lf 963856091224653852) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 954863182198341686) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 1130496974890811412) (lf 1679437) (lf 1679437)) (node (lf 1949932) (lf 6493920523659648335884) (lf 1949932) (lf 1949932))) (node (node (lf 10134659209) (lf 126453166161984) (lf 10134659209) (lf 10134659209)) (node (lf 9002857884217955877012) (lf 8634112156672061128762) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916741) (lf 1103503965503078436) (lf 14295916741) (lf 14295916741)) (node (lf 1941693) (lf 7231844334202947633172) (lf 1941693) (lf 1941693))) (node (node (lf 2214846487) (lf 7527172387765978988572) (lf 2214846487) (lf 2214846487)) (node (lf 12685107357) (lf 8634103157169387765832) (lf 12685107357) (lf 12685107357)) (node (lf 15101305037) (lf 1130525565414785092) (lf 15101305037) (lf 15101305037)) (node (lf 3326241) (lf 7453376403172240179226) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548883) (lf 3244337) (lf 828752498369429540) (lf 548883)) (node (lf 123156108116112) (lf 1026906485403975708) (lf 123156108116112) (lf 123156108116112)) (node (lf 12819316918) (lf 9150611993433217990732) (lf 12819316918) (lf 12819316918)) (node (lf 1008928926708973774) (lf 138003608305758) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1155211) (lf 3514795) (lf 882806689014251576) (lf 1155211)) (node (lf 32438747488291) (lf 8265060178308352278580) (lf 32438747488291) (lf 32438747488291)) (node (lf 7896134315035445444742) (lf 1103472077786349576) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1621353597059760200) (lf 7305676339897124077576) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1812111379) (lf 981883684142137396) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622125) (lf 9150548930943806783542) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695823) (lf 1130514567211335702) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 6789122472035066576908) (lf 2056419) (lf 2056419))) (node (node (lf 50031738740763) (lf 1008923973335646294) (lf 50031738740763) (lf 50031738740763)) (node (lf 135802505322647) (lf 963886874261880896) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068439) (lf 1103512761730449446) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326211) (lf 81370840432660) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3440955) (lf 6789194543922755797030) (lf 1597587)) (node (lf 55528894341157) (lf 954857684640202796) (lf 55528894341157) (lf 55528894341157)) (node (lf 5570601027) (lf 9150611997831264501844) (lf 5570601027) (lf 5570601027)) (node (lf 7181492323) (lf 630578721601978376) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552868493) (lf 3457387) (lf 104460584615998) (lf 112711552868493)) (node (lf 8633913991695749628042) (lf 981883683269722164) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13490512069) (lf 134699301863432) (lf 13490512069) (lf 13490512069)) (node (lf 9224435015574619766954) (lf 7231979435594699227144) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 46731190509573) (lf 1053942377691824182) (lf 46731190509573) (lf 46731190509573)) (node (lf 3959873587) (lf 954865381221597242) (lf 3959873587) (lf 3959873587)) (node (lf 16040845519) (lf 137999044706330) (lf 16040845519) (lf 16040845519)) (node (lf 8523800679) (lf 7010591487311040937996) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888236565) (lf 123154363039840) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416639157) (lf 1026943867054456896) (lf 12416639157) (lf 12416639157)) (node (lf 1745097) (lf 1130512369932877872) (lf 1745097) (lf 1745097)) (node (lf 3244303) (lf 8191210135125922136086) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221568645) (lf 3162443) (lf 7453376409769309945894) (lf 13221568645)) (node (lf 56628540203047) (lf 981879285223211052) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042054213) (lf 9150621006130030886998) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603338648727339044) (lf 675614716265152520) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 647215) (lf 3473785) (lf 999907975907491910) (lf 647215)) (node (lf 97318390243469) (lf 7527109351664846848054) (lf 97318390243469) (lf 97318390243469)) (node (lf 129206509478091) (lf 1103490769752735756) (lf 129206509478091) (lf 129206509478091)) (node (lf 13503516619794991923246) (lf 8781541966586139164680) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1237015) (lf 109960223064128) (lf 1237015) (lf 1237015)) (node (lf 1387139475112869924) (lf 9150539925943575281722) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14295916739) (lf 1103473179177041956) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264484920) (lf 5682272796012252938260) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 103914654638229) (lf 9150404801462079504412) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399648923) (lf 918844283602698312) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245066907) (lf 1130512370872401982) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 7305649328194964455450) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122313) (lf 3375445) (lf 8781505956480817807402) (lf 1122313)) (node (lf 11208532105) (lf 900818886352961588) (lf 11208532105) (lf 11208532105)) (node (lf 8412670172895966150788) (lf 1035951068054077536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526567) (lf 8191075019440519381000) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5435957261) (lf 1116978478823964700) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 1026920777310011446) (lf 4228243499) (lf 4228243499)) (node (lf 44535388872717) (lf 1130512368053829652) (lf 44535388872717) (lf 44535388872717)) (node (lf 1933488) (lf 7305577262904345001996) (lf 1933488) (lf 1933488))) (node (node (lf 12416458903) (lf 9060728896) (lf 12416458903) (lf 12416458903)) (node (lf 34638441930775) (lf 1116994970625966138) (lf 34638441930775) (lf 34638441930775)) (node (lf 9003002017000365523092) (lf 1130534359360454692) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523735103) (lf 7010501419716539875348) (lf 8523735103) (lf 8523735103))) (node (node (lf 4228112411) (lf 918820094346887196) (lf 4228112411) (lf 4228112411)) (node (lf 851282596235411612) (lf 1035937873914544200) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 14832738461) (lf 134703462613062) (lf 14832738461) (lf 14832738461)) (node (lf 3211559) (lf 6789149504627947126816) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 7305793448880598712356) (lf 1138821)) (node (lf 2886000675) (lf 1053928083168247836) (lf 2886000675) (lf 2886000675)) (node (lf 35738356228145) (lf 1053954471447314508) (lf 35738356228145) (lf 35738356228145)) (node (lf 122610177982670) (lf 5460866824533992112136) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 1155085) (lf 3457381) (lf 8781541992974418231352) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 8412670159695316156468) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486466157489704943750) (lf 1103475376321282056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076604459) (lf 6789194527430081380360) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10134659219) (lf 1116991672963498036) (lf 10134659219) (lf 10134659219)) (node (lf 1369129474381430800) (lf 8412724203990356328502) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 7449747535) (lf 137998776467478) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 7453205258689818394636) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897477251082) (lf 1117010363385823243) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9076653869361651925142) (lf 1035944469373550656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430150857) (lf 1130507971483648042) (lf 14430150857) (lf 14430150857)) (node (lf 3211529) (lf 8191048005539336503318) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3309887) (lf 7453313359374526644262) (lf 872488965)) (node (lf 15369281699) (lf 1053936877918748716) (lf 15369281699) (lf 15369281699)) (node (lf 13624713411) (lf 9150639019429028773972) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 6124985639985762959368) (lf 15369789635) (lf 15369789635))) (node (node (lf 7526974222789667537028) (lf 3285391) (lf 7453376426261984362564) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 1008905281033994292) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514207752328) (lf 137997836943368) (lf 110514207752328) (lf 110514207752328)) (node (lf 15906726093) (lf 8191210127429340741640) (lf 15906726093) (lf 15906726093))) (node (node (lf 10182981046450943836164) (lf 102263910039610) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550840499) (lf 1026922976333267002) (lf 12550840499) (lf 12550840499)) (node (lf 12396644407632502292552) (lf 1103472079396962336) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 7986798647) (lf 7231979437793722482700) (lf 7986798647) (lf 7986798647))) (node (node (lf 1279039888305635348) (lf 126452293746699) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1515701) (lf 123153758814272) (lf 1515701) (lf 1515701)) (node (lf 2040033) (lf 1130525564072607792) (lf 2040033) (lf 2040033)) (node (lf 3178773) (lf 891795194960723990) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3342667) (lf 909818391173873702) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 9150611975841031946284) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 112713432342723) (lf 8634085152666482901082) (lf 112713432342723) (lf 112713432342723)) (node (lf 1099008066820260036) (lf 6125012661583527231496) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1433745) (lf 3219847) (lf 122052770775120) (lf 1433745)) (node (lf 6936768500368374268044) (lf 8264979114614571089974) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120410416439491) (lf 137998105182220) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040943847) (lf 74773770665992) (lf 16040943847) (lf 16040943847))) (node (node (lf 10256777044239291965446) (lf 117656804573248) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1387139475112755220) (lf 8265123232001670463546) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14430134419) (lf 1103486373316771876) (lf 14430134419) (lf 14430134419)) (node (lf 2056379) (lf 7010456383720266088468) (lf 2056379) (lf 2056379))) (node (node (lf 121506572181645) (lf 918820090991345692) (lf 121506572181645) (lf 121506572181645)) (node (lf 102816351084699) (lf 8265105225299742343240) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029609626) (lf 134702925938750) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440925) (lf 7305676349792728727578) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188989884648439812) (lf 3490133) (lf 891806190077001770) (lf 1188989884648439812)) (node (lf 12416589989) (lf 981883680853590068) (lf 12416589989) (lf 12416589989)) (node (lf 47834058006599) (lf 9150639028225121796196) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143297191) (lf 6789149491433807593480) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288604689) (lf 981879286095626284) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 100064014368822) (lf 7449600047) (lf 7449600047)) (node (lf 130305886871749) (lf 1130534358286712852) (lf 130305886871749) (lf 130305886871749)) (node (lf 811059) (lf 666609717644263436) (lf 811059) (lf 811059))) (node (node (lf 12416458901) (lf 963880277192015879) (lf 12416458901) (lf 12416458901)) (node (lf 34638307581975) (lf 1008916274136809536) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248672278) (lf 1103486373450989606) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1040481) (lf 6789149498030877360148) (lf 1040481) (lf 1040481))) (node (node (lf 6375858207) (lf 8265105201110486532124) (lf 6375858207) (lf 6375858207)) (node (lf 35738356211759) (lf 954875279644983372) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701915) (lf 138001997692998) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326247) (lf 7231979448788838760480) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 891800692518862880) (lf 286725)) (node (lf 10625756950164884652048) (lf 8634058096983858167836) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823216705583) (lf 981896877409255500) (lf 69823216705583) (lf 69823216705583)) (node (lf 105784551419033653416149022) (lf 138002266128458) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 13490069641) (lf 3359067) (lf 96764003221552) (lf 13490069641)) (node (lf 101166882275492) (lf 1116991671687970868) (lf 101166882275492) (lf 101166882275492)) (node (lf 98531217821735768226848774) (lf 1117021358905032810) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108012517094375590) (lf 747672310303211528) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 11879456909) (lf 94567329153068) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 7896125297933001785398) (lf 11745452199) (lf 11745452199)) (node (lf 130305886822541) (lf 1130494776001740822) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007267) (lf 6789095450437302304780) (lf 2007267) (lf 2007267))) (node (node (lf 1515681) (lf 1008918476045942860) (lf 1515681) (lf 1515681)) (node (lf 135802505339063) (lf 954875276826345536) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967038103) (lf 1130512369261789222) (lf 14967038103) (lf 14967038103)) (node (lf 3162371) (lf 828743702276407316) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204359) (lf 3359031) (lf 891802891542118436) (lf 1204359)) (node (lf 11476983971) (lf 8264952087519248678956) (lf 11476983971) (lf 11476983971)) (node (lf 4362592289) (lf 963886876946251860) (lf 4362592289) (lf 4362592289)) (node (lf 15101321437) (lf 6272523563778688778248) (lf 15101321437) (lf 15101321437))) (node (node (lf 80999653353768227677749252) (lf 3178857) (lf 7305793463174249873470) (lf 80999653353768227677749252)) (node (lf 129205167038635) (lf 8265105214304626065460) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874311) (lf 1130504670667014152) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407411962059) (lf 7231952413996934955016) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12013723795) (lf 100064886784054) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 8634112154473037873206) (lf 11879686289) (lf 11879686289)) (node (lf 7449731143) (lf 1130496975293464602) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 738667311682322444) (lf 2007253) (lf 2007253))) (node (node (lf 120409073868947) (lf 1035947770123173978) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953558581) (lf 1026938369496236096) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843415) (lf 1130514568553513002) (lf 1843415) (lf 1843415)) (node (lf 3178765) (lf 7010528442413815775254) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 7231979452087373643814) (lf 2483134469)) (node (lf 15369412773) (lf 8265060173910305767468) (lf 15369412773) (lf 15369412773)) (node (lf 15235342531) (lf 981902374967394390) (lf 15235342531) (lf 15235342531)) (node (lf 15772442819) (lf 5682272789415183171592) (lf 15772442819) (lf 15772442819))) (node (node (lf 385041) (lf 3391859) (lf 999906875724660804) (lf 385041)) (node (lf 1351106279510409228) (lf 9150620987438333214772) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 58829979607107) (lf 1130485979237498892) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676941) (lf 882780299124572168) (lf 15906676941) (lf 15906676941))) (node (node (lf 12147990677) (lf 981886982677020730) (lf 12147990677) (lf 12147990677)) (node (lf 12282388627) (lf 8043681238323460374586) (lf 12282388627) (lf 12282388627)) (node (lf 12396644407632368042000) (lf 1130514567882424352) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577781975) (lf 8191237151226128269324) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521223397517) (lf 136348771008632) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576050203) (lf 126452293746752) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275530) (lf 1130514569493037112) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227927) (lf 6272613645666841002010) (lf 3227927) (lf 3227927)))) (node (node (node (lf 188423) (lf 3539277) (lf 7305703380186586021930) (lf 188423)) (node (lf 15503581351) (lf 1116987274044571692) (lf 15503581351) (lf 15503581351)) (node (lf 125908377215173) (lf 9150639022727563657306) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616135) (lf 7453178234893030866952) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695879) (lf 837755301926486044) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488437388) (lf 837769594705231926) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8634058124478226456714) (lf 1130491477332590612) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411994799) (lf 6051198665889813790732) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 118209782145171) (lf 123154631229504) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424759972) (lf 1008908579568877626) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 186922681647124) (lf 1130514568150859812) (lf 186922681647124) (lf 186922681647124)) (node (lf 2007261) (lf 6272613642368306118676) (lf 2007261) (lf 2007261))) (node (node (lf 8117414155484147122316) (lf 1053928081825726492) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227823600260169882) (lf 981894678385999944) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853197) (lf 1103492972534120516) (lf 14832853197) (lf 14832853197)) (node (lf 3244321) (lf 8191210137324945391642) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286731) (lf 3522861) (lf 6789149506826970382372) (lf 286731)) (node (lf 15100813469) (lf 9150593952646429409308) (lf 15100813469) (lf 15100813469)) (node (lf 96114251527134608856825886) (lf 1008918475173527628) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123710025195727) (lf 16845176912) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 221195) (lf 3277151) (lf 855785091249979448) (lf 221195)) (node (lf 1400875) (lf 8265042163909842763828) (lf 1400875) (lf 1400875)) (node (lf 127007486173379) (lf 1130488177992351752) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273498697) (lf 6789167505832317108232) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 792721505079361672) (lf 900818890580885556) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16040452263) (lf 9150539923744552026166) (lf 16040452263) (lf 16040452263)) (node (lf 1062970472097464460) (lf 1130507970141470742) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023651) (lf 7453178237092054122508) (lf 2023651) (lf 2023651))) (node (node (lf 32437673631771) (lf 1117009265149542484) (lf 32437673631771) (lf 32437673631771)) (node (lf 100617327796375) (lf 1053954470104891456) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 1130525563401519142) (lf 118211661586583) (lf 118211661586583)) (node (lf 3252619) (lf 891794095449096212) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 3309881) (lf 7305676356389798494246) (lf 1335435)) (node (lf 15235113123) (lf 9150404810258172526636) (lf 15235113123) (lf 15235113123)) (node (lf 1597507) (lf 9150593983432754987092) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 7453115184498247565320) (lf 1859683) (lf 1859683))) (node (node (lf 112709673787525) (lf 3359083) (lf 8191246185913173721150) (lf 112709673787525)) (node (lf 8633859947400709554314) (lf 8265123228703135580212) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 1130512367248523272) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234498250) (lf 8191183105831576469512) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 7748434236364146507923) (lf 1008906381149601846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 1053942376819408950) (lf 1466419) (lf 1466419)) (node (lf 16040714443) (lf 1130511268944838682) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 7305676342096147333132) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043618171440365453450) (lf 119855828156506) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1405158271937331252) (lf 1035947767908483136) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 15101239497) (lf 138000118644778) (lf 15101239497) (lf 15101239497)) (node (lf 3326221) (lf 828744801788035094) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 855775195645329446) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 9150548925446248644652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 1008923972731666518) (lf 1613893) (lf 1613893)) (node (lf 57731139264581) (lf 7231799291609604079624) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 647179) (lf 3375481) (lf 8781560015069509140550) (lf 647179)) (node (lf 95119232770189) (lf 1116991672091082804) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291233317385788735498) (lf 1130496974353940492) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324327) (lf 891787498379329544) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117108525670533) (lf 1053944576715079738) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482805) (lf 8043699252721969889338) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 134700912672800) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 891789699013197836) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230805) (lf 7822230220953321111580) (lf 121506572230805) (lf 121506572230805)) (node (lf 1414162721943142426) (lf 8265060189303468556360) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 121510733439179) (lf 134702523285560) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162395) (lf 7305631313796454940698) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1237127) (lf 3260753) (lf 7305766430581369323562) (lf 1237127)) (node (lf 8486322024707295297670) (lf 8486322028001467220020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7822338331541218279556) (lf 8634103170363527299168) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808136231) (lf 7231844327605877866504) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1140957193) (lf 1026906486276390940) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 963870381587300406) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921925) (lf 1130500273425743892) (lf 44535388921925) (lf 44535388921925)) (node (lf 15973843120) (lf 6789068428839538032652) (lf 15973843120) (lf 15973843120))) (node (node (lf 12416376981) (lf 128652189450304) (lf 12416376981) (lf 12416376981)) (node (lf 9002857885867424645268) (lf 1035930177333149754) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832804037) (lf 1130525563267301412) (lf 14832804037) (lf 14832804037)) (node (lf 1810621) (lf 7305631310497920057364) (lf 1810621) (lf 1810621))) (node (node (lf 4228128799) (lf 9150485866255372320796) (lf 4228128799) (lf 4228128799)) (node (lf 12685058221) (lf 9150611991234194735176) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 134703328591940) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 891797393983979546) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548899) (lf 3309873) (lf 7231979450987862016036) (lf 548899)) (node (lf 1335331) (lf 8634112140179386712092) (lf 1335331) (lf 1335331)) (node (lf 12819316910) (lf 1026932873683042380) (lf 12819316910) (lf 12819316910)) (node (lf 123160269373654) (lf 1130534363252768862) (lf 123160269373654) (lf 123160269373654))) (node (node (lf 1269899) (lf 3375461) (lf 891813886658396216) (lf 1269899)) (node (lf 58827831894059) (lf 9150503893848021368884) (lf 58827831894059) (lf 58827831894059)) (node (lf 8486430125394151096454) (lf 1130493675550572552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621361843598311496) (lf 7453250292487068925960) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 3422724115) (lf 1008905281906409524) (lf 3422724115) (lf 3422724115)) (node (lf 11215908654132681342992) (lf 963870384271835190) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465227) (lf 137998776270870) (lf 5436465227) (lf 5436465227)) (node (lf 2056403) (lf 7010483400919983849484) (lf 2056403) (lf 2056403))) (node (node (lf 50031738707987) (lf 1008923973604081750) (lf 50031738707987) (lf 50031738707987)) (node (lf 135801968320663) (lf 981901273039798336) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 1130534359494672422) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 5903651740395191353366) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3473723) (lf 7010591501604692099110) (lf 1597603)) (node (lf 10773132750418740527108) (lf 981879282807078956) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6644342851) (lf 1026937271729553492) (lf 6644342851) (lf 6644342851)) (node (lf 6913024035) (lf 5534689829625983565832) (lf 6913024035) (lf 6913024035))) (node (node (lf 112710479093893) (lf 3539307) (lf 999903577860980798) (lf 112710479093893)) (node (lf 1417261) (lf 8412724202890844700724) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 137997836746760) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444022773874507946) (lf 7305766411889671651336) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 46732801187861) (lf 1116992772206690358) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405347) (lf 963872580610555962) (lf 3691405347) (lf 3691405347)) (node (lf 1071978770998051014) (lf 1130525562596212762) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8523800663) (lf 7305739392490930634764) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888236557) (lf 1117018061242564708) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515703) (lf 1035951066443415616) (lf 1515703) (lf 1515703)) (node (lf 2040021) (lf 1130514568956166192) (lf 2040021) (lf 2040021)) (node (lf 3260687) (lf 855766399552307222) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000375941) (lf 3195211) (lf 891803991053746214) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 9150593961442522431532) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55531042086981) (lf 1035945570495938646) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603336999258325028) (lf 8191029983444245594120) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 81605370723245044590002182) (lf 3506553) (lf 8781650087062056714310) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 7822257256844736544822) (lf 103915728511117) (lf 103915728511117)) (node (lf 120410282221763) (lf 1130512367516958732) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503584176538449985582) (lf 909801896888844296) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10256632915856606773254) (lf 109955995140107) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387139475112869908) (lf 954865384040333370) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14295916691) (lf 1130494776941264932) (lf 14295916691) (lf 14295916691)) (node (lf 136905708437688) (lf 6125012668180596998164) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 103914654638221) (lf 819740902544556060) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911276715) (lf 9150539933640156676168) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245001371) (lf 1130514569895690302) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293467) (lf 6789149501329412243482) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1188959098322862084) (lf 3391829) (lf 7453367404769078444074) (lf 1188959098322862084)) (node (lf 12416589991) (lf 918833285130879028) (lf 12416589991) (lf 12416589991)) (node (lf 8412670172896167501956) (lf 1053965466563592288) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 127008828350631) (lf 720650714149552136) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731785) (lf 94567328645164) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 1035927976698970166) (lf 7449468971) (lf 7449468971)) (node (lf 1495239061920104516) (lf 137998642053140) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 974931) (lf 7453151215494289850380) (lf 974931) (lf 974931))) (node (node (lf 1319063) (lf 9329164352) (lf 1319063) (lf 1319063)) (node (lf 31339772698647) (lf 918844280247222336) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 1130496976098770982) (lf 1761367) (lf 1761367)) (node (lf 8523604031) (lf 7231862348601457147924) (lf 8523604031) (lf 8523604031))) (node (node (lf 6375596059) (lf 9150539909450900865052) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 1117002667207360584) (lf 1564735) (lf 1564735)) (node (lf 8265136760400524181660) (lf 138001997496390) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3227943) (lf 747685504442744864) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 882795692287361060) (lf 1204357)) (node (lf 11208532131) (lf 1116978477951549468) (lf 11208532131) (lf 11208532131)) (node (lf 35738356228129) (lf 1117004866230616140) (lf 35738356228129) (lf 35738356228129)) (node (lf 1843297) (lf 5534653800828964536328) (lf 1843297) (lf 1843297))) (node (node (lf 24740152582149) (lf 3506533) (lf 909828286778523704) (lf 24740152582149)) (node (lf 90068884532267570048622602) (lf 8634031088580233429044) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1646665) (lf 1130496974085505032) (lf 1646665) (lf 1646665)) (node (lf 1630363545429098570) (lf 7010555456314998652936) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10403094675) (lf 98965375664180) (lf 10403094675) (lf 10403094675)) (node (lf 1369129474381414416) (lf 9150593966940080570422) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 5302214727) (lf 1130534358420930582) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 720652911562194956) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897410068490) (lf 1117010364661170262) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076626847213796245654) (lf 1053958868151468096) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711868629) (lf 1103489672254357546) (lf 16711868629) (lf 16711868629)) (node (lf 3227913) (lf 6789149499130388987926) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 828753596270444582) (lf 1409359877)) (node (lf 125905692565667) (lf 1116987273641459756) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161584323) (lf 1053958869493825620) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 7305577260705321746440) (lf 15369789603) (lf 15369789603))) (node (node (lf 7527046280383705464964) (lf 3309935) (lf 891820483728162884) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 8634103146174271488052) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1103512759717183496) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 855758702970912776) (lf 15906726061) (lf 15906726061))) (node (node (lf 10537312403) (lf 900822189384204346) (lf 10537312403) (lf 10537312403)) (node (lf 12148170915) (lf 1035930175722225722) (lf 12148170915) (lf 12148170915)) (node (lf 101553310987325458780586000) (lf 1130494776672829472) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986667575) (lf 8191210129628363997196) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279039888305635340) (lf 126453166358630) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 16711622837) (lf 1053967664244621376) (lf 16711622837) (lf 16711622837)) (node (lf 2040009) (lf 1130507972423172152) (lf 2040009) (lf 2040009)) (node (lf 3195157) (lf 8191246163922941165590) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221666949) (lf 3375437) (lf 8781559997477323096102) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 1026915281496997932) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907571876035) (lf 1008926171754922074) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099008066820260004) (lf 6272586614173472079880) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1695889) (lf 3416479) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486564) (lf 8412553067204515938358) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129207314800843) (lf 1130525561656688652) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 999873891047030792) (lf 16040943823) (lf 16040943823))) (node (node (lf 84023517546408279781031942) (lf 117657073008704) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103915996995749) (lf 8486484160886587736122) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569923) (lf 1130507971080994852) (lf 14698569923) (lf 14698569923)) (node (lf 2056429) (lf 7231817312605183361044) (lf 2056429) (lf 2056429))) (node (node (lf 6936696433977169445004) (lf 954848888547180572) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9224227824150620029098) (lf 9150548940839411433544) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224362949183415074970) (lf 138001460822078) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490077) (lf 7010591495007622332442) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188989885118226438) (lf 3539285) (lf 8781541985277836836906) (lf 1188989885118226438)) (node (lf 11879620745) (lf 1008905279020466228) (lf 11879620745) (lf 11879620745)) (node (lf 56630687899719) (lf 1053967665586847844) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 7010510420318724866056) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436088337) (lf 1026915282369413164) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 8265042165009354391606) (lf 11879702699) (lf 11879702699)) (node (lf 112713566560397) (lf 1130488178931875862) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 8781316788803793485836) (lf 679987) (lf 679987))) (node (node (lf 1319061) (lf 1035937874518523976) (lf 1319061) (lf 1319061)) (node (lf 93696104730989123407855654) (lf 1026930672914726976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967038163) (lf 1130507971215212582) (lf 14967038163) (lf 14967038163)) (node (lf 1040449) (lf 7010555462912068419604) (lf 1040449) (lf 1040449))) (node (node (lf 1318945) (lf 8634040082585348653084) (lf 1318945) (lf 1318945)) (node (lf 69823350956087) (lf 8043744298613848326220) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690034719) (lf 1103512763877933126) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162411) (lf 8191210140623480274976) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p39638 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x490c92283fb157e2b143e1827304fa323c6928d2900ca03e48b987890fe5348e258804300f52b1655f87190e1a1d64915827107362be255fc7630e0a1c6438a870d0ebe1d64691924906ce492c1cd82690eae34e432f9247157e2b143468acaa48f1d64923524b8eb22be2924c7050e2a1d7c3ac865f15f20ecc5429247846a2efa922c7050e2a1d7c3ac8b2f248a348c92483b3248d49263b187050e321c543af875906ce491e566865f046a31fa922c3f70e321c343ac83b7073634ac1388d29083a2f2a921c759248148e63ac9239248310141fc8bcaa47345bc1fb83cd07f648e291fd16f0e321c343ac923ca47345bc38c870d0eb248e491ec39d15f148e68b783cd0eb22be43ac83b90ef62f221e6c7190e1a1d64597839d07722f2c1e5c783190d0ce61e583cd06720cd41998291009748e4919804a8f870a0c1408d290572348a025c2b71a5a32a491d8cd122de343c08191e7038e350c0f6923519e2019c0ab87c30f92236c45e87bd0ff206b48b9804b1afe09d46af523b857a0aec6af827f1b6548e69198d2d2476350c8d48cd101de48e291dc0f7247348dc03280770f361e7446d88dd0fe61efc8b98d7f035a334415e82bb1abe09c46d941ad812e1d6c3ae923519e204ec0d981aca46b025c3ad875d246948de04b875b0eba00f401f8cd119e248d608f81cb035d48ce8c3923186220c0c8c9522f8f7e23743ce522d9a4e1a7469950f7a1ee323a915c75f0de948a634386e8a44f10e400c5225a2ba464a911c10323cd48868ae8313232547fe8ff8cff03d6340290fcd4103d607b4693916f1a11487606b919b10011ffe46d87fea4371e0c52052198eb61d646d391211b49485e06b91bf22e5485646687f6a4271f9c908c8cd0f3d483e3ad875919664484657520d80d247f2905c06701ae47040af520981ae1ec43c4c78910220c72903c2f1063948164708830a4071d6c3ac91211bed48065e4877b179547fe0f681f31a4147f601f8076a3f729943bf8a3ca3f336243378df2a3ef23743d451f59bee47347054c698ee631a28f9c059017547c646e8800a37f46fc3fb51ef80d2474a8e6c531239947b60f581b701ae02a48f5c7b111b61e9a8f4c05b017d479e04a8051017547963b1876102e605b40f151b98a46149c6f9479790a6035c3cb87ba8f271fcc3fd87890f261e6c42891b8a3c71ed406b478f81ae1ec43da87890f1e1e6c42691b9a37201ea8f0c0d7090a1ed48efc8cd1099477616782b0a3b71fec4488850a3b301a40358d86a3af14b430e51d5842e0ad28e9c21d04b1474621c8579091147363ad91cca39f00cc15a51cd8b2618728b7c09722dd472e06b87b10f12204418c51c9a24237e28e3c06701f2035c3d887b50f121e3c3cd87c7238b01dc00281569027237440951bda37a035a8e1c8cd0f8d47063e391bf919a1ed28dec7b7222e055a8ddc793102d46e60048484a36f023c0488d26a36b019c1a983af02ae20ac8d9c8db0f8546c6033804101ee46be03b80d722db45b43cd47d5917a1f528d6c309082d45fe8bf87f2a35707cc0ab51a9838e46328d3c8db0fe5469646e87d0a347236c42451a18a3201ac0fb80d70f621ed43c4878f10d2213429f85fb0905467e06b919d8fa2466e46e87b2a333464c8cbc75d232b0c0c20b51938ebe1bba8c8c7e3040d463e10280d722da1f8a8c6c75d0eb6462e04b81aca2d745ac0db809519c946263ae8414a30f1d7420b51858f9222f43fc518382ae01dc8c0c7c322ff236c3cd517d91ba1efa887c09b221d45ee3e5821d04ae45e63c987fa9163237c45851778ff6035c3c987b8a2df1d743ad916ea2eb025c8b75173843a095a8b8c5870c3945be09281b0a2db236c3d8516b836606d40db8cfd19ca015c05d51698eb61d64292852122cf38048908e08a2cb037420d516381ba105a8b0c75d0eb6457e04b81b0a2bb1d748adc311082d4566114822b0e41455e0b2839ea2ab02cc289515386ae4546468881d91be20728a7c72906760da28a6c2250071209e4708826a2971c9c19e814d06d145262a685669193232438051478fba21e64698878a28b04b40958720a2871c8c3ab514190ea221e4708886a27f1c0444488d3119144f62bd887511032384440513b8eba0f841f18349055d44e61ab879990461e6443e8566903f234c40f51378b4a187289ac033006a192a899c5f5016608440f25131845e0c2c157512f86120ab2896c307055d44ae2a58564a253007c01a846ea24f0f8488e809904420c2415742cd84420b3415651238a62448a892c5930b1a04ba87cc44321f1448e2c18614a243026c295844309d5447e18c87f311b620421f2c75d07d60f9288ec75d07c920e646d8838a23701cc24b8747092944664279117917a1f2288ac3e9067a0d9a889c0e301ce00e2112c223044a1c82888c0730a561252887c52d09d5443637686f5060a442e29a80eaa21317b428751078a2e150a882c5ed0a25440e52083eb168944063658770a1ff1d643ae8b72a1fb212487dc8db10d143e604d852b09c543de65985c5197143d639482470cc543ce2fa8770a1e30c2c15850ef844e0ab2876c8d11133237c44c50eb8bda1dc2874c4c30b91439e33e90e28aaf04b40d545558aaa155c01c50e5866a0fe41e450b9a17242bc337904ca1c7089c183826ea1c317ec86fc54f0b8d) (ReplayFast.packedGroup 6 0x85c96592cd8eba02643ac830b056a00dc3ad852f09d54b2e03287591be6380c6c4853301f6146c17c92c98dd24b1e3329176a5830f1c0ca8d99a58214942e2808f0ec21d6c3af8759257e026c29784e709d613b401b842f087a144c6cc8105258603ac962c30b1b514afe03287590eba369c701809918ee0c2c07d92bea58314942e2808f0ec21d6c3af87590eba4b0404d852f09ce13ac2768037085e10f42898d99258636a418582b4a587023c8d0c0fb095246826ccc7590eba0ba417780eb056a041c6cc52c180ca1d643ae8d471b4e380c07b809918ee0c2c95fc2b50952362411082f91ace4af606b804114794aee92c8df6a573385c2bc8d1ea56f31a46eb52b39a3e4acc6f052b58f0a2eca959c11b078e067a958c7b7117a223c6ce8d411b5636c43bc86090c4636a292bc77924ad1eee3dd80d6a51b0f1c3ac875d25194abe68c85c51a294ab670b85c522cd495692a82f505ee375492c8de0a4ab48fc6ce8da524b24952955c8cd0f194a9692a92a4a2cf1d6c3ac9166a5531d6c3ac8dd51bb644842e28dd6a54f48642e28daaa54b367417b8de0a52f13ac94b843d1ba52b2e8db875b0eba4a945b2819f02362b2a952d24b078e34246d587790af2182a951c75f0dd94a866a081b519d94a7e0328158a45b019401d807a9a770de49168d3aa53b1a74267529b8eb61de42e28a0aa4ab0bd492a529981ae4a5e3d888db0f36019494ac043094a01ea949c75b0eb221b443988cd107e21343dd848501ae10bc21c82f5252313ac6d350fb8c4643ea947d21110d94a3634e877516e549663ac9258a5170bd41e38015002e067c26382a0a51312ac3c7c0650f1d4a1e8908e04a50b15e490551b9a372380428f8e08a5071ec406b5281800e01ea93fd1b71a4e49f610e9176a4f712a42a25279878e2d72936d26d05f60bf46bf526d9b2e0be46f0524fa49e49b28e4d1c91c09237e3cd88dea4ef1a745b05177a2ee0962634c69d18d149d628b80d6a4e71a746ce48df892e127c03d48c791be231c380527186520ac2937c21d078e0adc14d524f8eb61d7492783f907fe2d92936c75b0eba2bc45d98405167149ae0329260a4d3160c6ea526781ee4996032807ea4c715dc30f8616a4c3010403b525f81ee0bb48c1525d9b6248f46ba525b8f0a081a92cc67d0dd1495e34e8e049a470194691525585fa36c2929c423063949463118544a30701948e288910ff6095c00980072305471603287a30f9647128b4c52922d146fe8df825ca49f1d6c3ae8b1b07f62b6a41dc8bd10752d068e187d286730ce45a0519b8032035c8cd878a900f2244403524d860a1ba2925d24b1a7548f6110923ca4970f1c6d8524583ea023c9224847919a211a924c83f10a5491e04a87590eba0b2c15852458816066441e87d791221f5a8a8d151035947ae8f580d6a4871ecc06b519d878e035c8ce8198a1f7035c2a290fb0f6148be18286ec827700fc03280f7036a01e4917813aa48304540898d2522de341a91fc09918ed48f63ac875d01320b241595239a4260812677c06501de48e2674c03d007e33a46628d2919dd48e6053807923e748443d551d581220a6a8b0d161023e07a28c4c7630ebe1d643ae82e705ca45b617f82b4950b1dfc5424c778eb21d7463b483391be20ca87fc8731b6720fc3d74d29812a041c16a91f298ef089c18382b4959734643bc8d1e94cb035c51ed16d00f121de3c28c7690631ee406b48299a5a45bc68747bf91be21da3c4c33306ad0de6025922a86731d643ae8379067243fa1e6c3b707350a4603487590eba45cc12b91d51a4d012e025829086f31d649208759165e0fec57c429185221d643bf832914c90a463ac83291479012e025829086730ffc5714291a1fe1d643ae877f1681012e919804a835b0ccc1aa404b835a1e24696916f079a012c6d9829104fa357c3bf924885231e240d68d2d22de0f343bf923e809706b43c48d2d22de343c15b8ac51b3a0a4419c883111c2206c15c82bb19a248d4678811300960ccc1aa83a5247e10a48d48d42835b1e2419c883511a620a441888e110360adc1b883351a5245bc8c48d0f158a367414881ad1afe2b2c6df83790f7d2b2e13982771abe0ae46d941ad86e2462415b8ac51b3a02448b78d0f06ee36fc0d682b9057a36cc66882831952041c8b78d0f012e1d6c3ac875d036246a401380351a8607b48d8851501d613ac1828dd70a463782562c0970eb21d7456241ad9b7e025c15b87590eba357c1aa828104fa32a46d981ad19a20aec6ce8221056506b607c923722de343c91a8cf10226483491781ac8f7f45bc1b891891a1e019c04b82b70e0a1c343ac875d1afe0dfc1d28acb1abe09d410f827119520acc3ab8db3246e367407c82bb00ee33443ce923511ba33c43df8113035a0e9c1d48bc89597458438c87630e0a0e94119836706e246243868759023e33c41a98a8507561d5c5654d2986e21e243ae84151a591e263ac92410f112b161598abf806645823c4c78907ee1c6438687591a520fec5628abf22de48f2694c78907ee0f348b78abe958b1d6492583b924010ce638c870d0eb20ce41fb8789079e0cd41998abf22de0f341fd8ac5247e09cc1d18af8958b1d8c38287190eb22a1457c83b306cd2afe15b875f0eb21d74693809905621f0e17f830b0de11e261fb82912472)) (q (ReplayFast.packedGroup 6 0x3a430e8577090612a46c6526181321ec446d879b00ca1d643ae82b5044249846ab44c18872026403280d70f6a2334426875b0eb21d7433784890aee187407482b5042e45da0c8c099011e019406b81970eb21d7417f923d248e0ac415a82b7042e064496c84c11be54b663ad8ccb8a62160c30e44c18f6623743c587b111b61e9c04780651aca335c02084c08323023c03280d70f6623743c587b111b61e9c66580411ace362466684390321359e03292d899971ecc46e878b0f62236c3d3808f00ca359c6658439007a06460c880a6a3bb0bf404781f500ca035c3da88cd109a1d6c6d38d7725be36948e6853123ba342296fc66f257a36a26bac197258a38246ba85171c2135d66d8809918ee365c1fb926d03ea023c032875b01ae1ec43da88db119a1e6c4268d751c0247342988d1f23bb187408d837d0aee482a6bac4391aea12a47084d75813201943ad87590eba120c03d8577007a010430e8ce51aea03a48ee525d8f62236c3cd926b24b94b160fa808f0eb614d430c861f25be48fc18792591b4a4b8c9628daf109212ac46d88690a8a36a2972c37d23054b8e9708df30a2e37da970c51f0a32380a96fd2dd24554b163ad85350c3a15dc0328759257e10e424484830cca12a496286e8a5bb1d6c29a861d0e2a1c343ac83050dd2160c34352db82360df490552d98cde45da96bc00900f14b4e6c78e170e2a1c343ac875d1bf24b4634592cf8cde2db2923c2ff248d130690b80a7098206460c88018a533105c6ec5295a5a613aa70dc66b1c3537868cc8de0a4fb019470092951be1485e01e80aaa3d319bc3c750fd8cce381a6f6ce090e2a1c343ae868b23f22dba5a9ce030ec21d743168d470c462d9a46fc0650eb21d7404c8c77056a36240148037042e088417d8d6701ae01043d8917711b6199446f91f8832f4a8c3ad875916a6065c04d91210a5e139c2758df909da10bc21e8ded0086129487e8e0aa38b484440150fd811e019407d851921fa0ba41888ddb03ea299287ec51901f61d6437486650a8243f49614dbd81f2147c944419796a6381404780651c1603ec28b819705d20c141888dbd1bb607d490b419796a6382c3ae8197253236ac8f481f5238947a63ac86e90cca2d4c702851701f6023c03292cb1bb647a495e8df924b2363c179927ca57b145c032843925794b2e3ac86e90cca145c07d808f00ca0bd406b87b30f6a237446687d1100221343fb928b258637e492c91d31b1d4b0e03292bd8952121294cc7590ebe1d7404c82b1056a00a4075832b0de9065e5a98e051c161d740cb91c4a3d3381428b80fb011e019442688cd0f6a035c17591971b79065e5a985331bf212a406f80e30a2e03ec0cb808f00ca07d46db8dab05ea035c3d887b311b6237443488010a8213b426184ef09e20a7c6f68cdf056e47a26dbc0650eb21d7463b82b51b1e088417c92bd1add36663cf88cd102a36625a9cb5306220ba407480e10b8a1d6c3ac8db72552375c6ec84e709d613b421792c29b6f2d4c18282e901d203842e281f7011e01943ad87591b6e448427384eb09da10bc21e92cb1b7637dc6f580f90a4a4a62965c1f7011e019407d851b2586035c6f287b1095e4b0646d929190d215026dbc0651c0636dc07d851b242f035c3d888db10223666212831c96a71d843ad875f0eb2485c5a9809b1b312d4e5a992c0a44f188c4a4521796a6489c2e281f7011e1d7428a85330a5e37cc6eb92171c06106c95780fb06e2046c2bc920b05d6465c6db52278b8a1d7494892cd082e36725a9c7610eb61d7c3ac8b53013614bc6ccd2d109cd2d4e6cc82f5259617140fb8197011e01943ac92af1c06046c07d851b01ae1ec43d987b511b62374466879b10d21f44400884d0fee06645a986e90cca4b546f992591b120df410e825e96a7380c07d80e301be14cc6f984a9244e2d4c14d4d998b8a07dc047875b0eb246846cc809b0a5e00ac27552cb80de065c3b0875b0ebe1d646cc82f52596026c29784e709d603ac21e92cf0a254b2e2e281f7011e01943ac8e0301f6146c06b87b10f6a236c4668869109a1fdc96586e90cca4b546f9925923a6362296ac51b01f6019425485450bf6121a965c08f0b8a380c07d81f700ca146c06b87b311ba20043e887b111b621a43cd80e301be14cc6f984a9244e0a6c5a981992503001403c522780ca4a025a9c1b30ec21d7c15b8b530176030402d850896a7380c28d87610ebe1d742878cd9014a2d4c2fe853e9b3317140fb808f23424b346cc9218a3431d643ae8e031b4e146c04c8c77056a4afc10b92ca832f06540cb91a125aa0c449138ddaa5ab1d7491391c5882e376a40bd1c51122205c18e52d3805603aa960c5c525231d7420b8dd6a3434a44047875b0eb24b0404d852f09ce13ac276842f25a60ba41888dd923424aa2969c75f0eb24b0404d875b0a5e139c3b092d189d610f4289802b01d64b3e083922aa5834a442e2875d22b6375a948c5c50eb61d643ae83c7258200a4012802b01ca039c15a9290a44f023c3ac875d078e36ac04c8c7706164b3415a8d8f1c0a085c11082f91ade010470580650eb203ec28b917701ae19943d986e911ba14cc3c592271bf1485e701851b00ca1d746eb8e03062203ec20d8371072236241799216a58317140ca808f0eb21d741e392c1254e026463b830b056a) (q (ReplayFast.packedGroup 6 0x1ed446e88cd0fa221340cb92c302ee3472429c52f03ea03a407184a90a32023c03287590eba470406b82f505f24afc6bb8439248e0ac42418ccd056e214c2788db3242d470603287b30f6a237446687d1109a065c2414c058a5e07d428c8191011e01943b0875b0ebe18b48e080d705ea0be495f8d8f1aee34fc92386230a1e33342788c04a38314bc2548519032201943d987b511ba23343e8884d032e120c96185772332347668e866b1b1e15e46834d1d9c2a15e468e519981ce1c64386915b02d205ec1cd515b83ea03a4071808f0eb21d740198111023a0ad40cf819b078e4a820cbc1f50322023c00a8439033e0f1c95f41918eba06440cb80f901f637648ca8dba832f456c8cc8196a327035c8e08158a2b745740cbd15b032e1d6c93e861d032249a28add29923264b6c0c8875d22b63762970c42f08724bac70152d7a5ae120a96fc30f25bd4b6e94c875b032e49f430c861f0c3a15dc0c891930952146403292df06224b44241842f08724bac6eb529983224b8496d9298a3ff06343ae81eb23fe350c976c39108354a66180875d25314b6e970875b032e49f430c92c903224b6c8cb8dd6a5b7019493e81970eb618742bb86190c3e12a428c92daa5bf14643ac86e90cca4b7a970c19125c24b9e8cb8dd89b07149c23c875b0c3a15dc03292e7085e10e497591f91b06121a975c75b0eb24ba604d84eaa5cf149c3ad861d0aee0194244866f1b194b860c8847924fa1fcc6f092e10cde465c6bf52e180ca49f40cb875b0c3a15dc30c861f032211e43f98de10952149c96fd2d1090d4b6e21c848325a3212446d88690a8949f60cb853525451ea601e843909e202a43d587a9119a2374426886b0849480e1be869d15c5151e2988df68323065c0c880f701f61d6c2a386190c52352a6f5c071060203aa2a3c1970a5a151a14fce031c221a7414f4d7599ba491c6d447f38e2a1c343ac8d748a8f064407d80ef01f2065c4ed8e031b763374923928d1b510a7e23c87150e1a1d643ae92d11b19064614f819101361d6c3ac81970a5a13ac21e91211bca186430f84e709da480c0218065095e01ec3cf88cd10da151a0c8d27d0eb6065c14f852d0c3206443af85190fe64b2437a47f381361d6c3ac852d09d610f421782f5011e01946c68deb043a010c252807b0f36236c3c387f3003245cc08a811b06e633dc68b816f1b9549f63ad8197053e14b430c861f0c3a15dc04d875909d610f421784e709da44840c882f503ea023c03280d70f621ed446d88cd10d2213493e8de524064b36257853ea593026c3ad875909d610f401584e70ebe0c04075810722094b168ee85871a2549f60328425090612946f5429f832e1d6c14f85150c3a4b8493e85831be549661879258a4fb065c14f92e10a2e1d6c28a861d2453160c6fb4ccb8e2a1c343ac83050dd24b64343429f8322065c3ad829f24524a346658df2a4530a7c0c882f5011e07d403280d70f62236c43481970eb643f430e857724c249ec6da922923ba37cc8e68d14a4f71d6c30c861f1bfa48aa930c75b21fa18742c18e009bfb0c0495d92590a8a12cc6fe52298eb6065c87e86190c3e18742bb819105ea023c0fa806501ae1ecc46e88010f62236c43483c70bf236d410e82a10986477488391f5a3ea345a8eec1f5011e4b6a8dcc0650eb24b2287ec5310a6a38026c1c4a91c050a7e0c882f5053e4a3470184a9011e07d403280d70f6a233442687b111b61e6c6b290fd2585359603292d698ef187c2a2429f8ebe1bd40c882f5011e07d403280d70f62236c43481970eb63594180829f1c1214d430c8e030c3e49ea14fc19105ea023c0fa806501ae1ed4466884d0f66237440087d10f62236c434879b078e065c3ad87590eba4a2c63b84a9084a120c27684c309e215dc916894f053e187415b80df0a6a02fc6724d6588f2065c38a870d0eb2359470485351aeb0c149144d6583220bd404781f500ca035c3da88cd109a1ecc46e88010fa21ec446d8869078e065c9458d6518ee0c147084d6580ca1d6c25484250906130c2bb82a10c3a087429a8d9698ef01943ad875913b618742bb84890cca1ba470849db8a6a3842212c0650eb612a424192630a7d06460fa8197011e064425f842513b64b3463b91670a3a480a63bc5270a3238424edc4bf243214646d444c18846276a212c75b0a5a18742bb809b0eb213ac21e842f006e44841fb80650eba109463b92cd056a49b417f80d70f621ed446d88cd0f36213493e8d6500ca120c24484a50cde360a212c75b0a5a186430f809b0eb213ac21e842f09ce13b425f92191b421094252884911b621a429f8da88323065c962819125b246e20c8cd7505fa07d40cb808f00ca1d6c06b87b10f6a236c4668869109a064491f8da70982332c6d244c1a47e01943ad84391b5212a42a2926309051096032875b0c3a15dc24184a91b5106466ba82fd03ea065c8ee81910982065c0fa808f084936d63ad8ccb1b0d109617e806501ae1d6c21280e90c3a160c6b2c0990f62236c408879b0eb21d746da9261056e0acc110926b1ac9498617e8318884b02643ad87590eba0ac415b8ccb0f62236c40882fd1b6a109418b44c185fa023c0fa806501ae1ed446687f70f62236c3cd8479098236248fc8259000e01da260c08f00ca035c3da88cd109a1d6c21c84c124c2) (ReplayFast.packedGroup 6 0x67430e8ccb24da160c5654ccd81320bfc0754acb8eb618742bb8ccb011e07d403280d70f6a23344268481258a361a51ec09b09cd120603284a919d110961e38946833b07d40b78191011e019429885350a5a49b406b87b10f661ed446d88dd119a21a442b884d033a361c6c48d9708723334212419d811e07d403280d70f66237442b88010f62236c3d3852d0a6203a407181910eb21d740ce84a921fa37cc24084cd09921a740048aca833b023c0fa806501ae1ecc46e885710021ec446d879b0a6a14c42968191033a37cc2408d650991067604781f500ca035c3d988dd0fa21ec446d879b0322368404781f500ca035c8f4925c82df064404780650eb61d640b7819d19c628f46ed8d7f1baa07dc03991211bae377c9368de101ae1ec43d988db11ba1e6c42b8cd7085e005c6b2849f1bc9377e3ac83050dd236dc3328ddf1b3a12cc179807a99c71d6c3ac851b0a2e472251ec1f5033a05bc0c8808f00ca1d6c3ae8a3d24da035c3db88bd111e26bc0398ce31b1e365c3bc8b65136218241e386231aee34fc6f8c2ff1b2704340754ce38eb21d6c890808f03ea019406b87b311ba215c0c8875d19c637c48ad83c716ca364c0fa808f03221ecc46e87d11b6605dc959515b8f6e22f444787b311ba215c0fa8191011e49c492e4df1893e01cc04781f500ca10bc00b8de5a58e125a671c7b311ba1f443d888db0f3607d40c8808f00ca456c6718da1878e4a040cf4d93a53a4a2a671c7590eb6448403987b311ba215c0c8808f24ba49bc3bc8be718d2486426484b509de36824d7c75b0eba37e4700877916ca26bc1e38da518d30bfc6db4a3d83ea064404780650eb61d643ae87f3060a1ba403991210cca36dc51e8c691b1e364c6bb84b305ea0f1c06b8b65168e1ec424688db16b221a4300854498d307d40c8808f00ca1d6c3ae82f901ae1ecc46e885700f612cc7038daf099213c41e38ce3128e041c075407b80ca035c3d888db0f3601ec0039176947b07d40478065001231a46c984b31aee28f417a80d69b6f1d643ae809905620cae19580ea947b019451e4c69802e07d4047806505f245da0cec16f0322023c032875b0eb2038c0748515033a376c6ea81f7224214cc6eb926d1bc2035c3d887b311b623743d3885719ae00246db8c691b3936de3ac875d248e0ac466882b709e202aa66bd29d09923674278924719a1067628a816f0322023c032875b0eb21d740fa8cd724da035c3d987b711ba22f442b888f1bca44846db819d1be249c41e3929d16ca4a2e3bc8e04a4e31d843ad875f24de1de430485390992301c90c92470a1d49be7028dab0992491c2788cde9be305bc032819119ae145404781f524da035c0ce8de50f6623743e887b7117a223c6f88db7093e1ed446687f701ce10bc00b926f0aee12643328258a4df07d428a91dd24de34642c58177233106763d988dd10021f440fa808f22ce4974945819c9be307d428a8d8f1be2365a6dbc7590eb644843db88bd111e1ecc46e885703ea14540c8915b033a36dc6f8c7790c4218226dbc1f50a2a03a40718191011e36da0cec7b311ba215c3e881f50a2a037c0718191011e459c92e84c9078e13b427784f1033a37c467281b300b602f26dbcdb71c0a4a746d5526f8ef2182a8adc7b111b61e6c6b24de581d2038c0c8875b0eb21d746fc8e010ef22d941e392711b49335e0fa851501d2038c04787590eba14bc2998df31b0e0be406b87b10f66236c46e87a70fa2200442b8481099200249458acb9b4a491c1588cd7056e02aa240c2f901be038c04784ed09de13c46f28cd7248e016c6d2926f017d05be0c8808f00ca1d6c38a870d08f21464254816f0fe649b434584811bb635fc6f081f70cde035c63287b10f6a236c4668869109a15143008ce8890311e40b787f324da12a428c8191011e0634032875b0e321c343ac81f501ae1ecc3da87b711ba233445e87d1109a223c674857722b60434240809b09d600ac01a80eb05fe2b2c0b48175073512063da88cd109a1ecc46e88570e1a11e438a868b0a320644047848125864a648fc866f0992333694e84f11aee491c66652998f6a2334426851903221c3423c87150d161204961927d9c36365a240c75b087212047028e090ef231928adc4790fe61ed4466884d0f62236c434879b22b636ca93cc4ed0a81456e25485191aca4b0c3378d8f24a234fa6d9c7610c5a06443ad875d1c2e354c92e862324f133a623c8483090e10bc21c92eb23f238220b7c4a90a3211e40c8808f00ca1d6c38a870d02de376c6bf81f719d23784936868b0cde035c63287b10f6a236c4668869109a1514300848699d314640c8808f00ca14bc6eb843919d24af46b3c66b1bbd33a6425884d11ba233442b87b50992035c27882f310a733449238d9c82df12a428c8313011e01940fa885324da035c3d887b30f6a236c46e88cd0f361f444268db30aee359c0b7816b00f2002401f92c319fa19bc675416f81ce06440c680650ec61d8438c870d22b605a41cd816f00f2078c0208ce89acf023c0fa806501ae1edc45e888f0f6623743e880e901c606440c687590eba2b2c95c8db7056a15e410b8d671a0d36ce3da88cd109a1ec446d879b09521464602c06525ad214e0fa8519011e019460288531b66035c17c8d8f0af205dc6834db390a6301429785190f66)))) (q (q (ReplayFast.packedGroup 6 0x3bc07d87a910912d9619280ea90931d6c38a870d0eb21d746dd8dd91c2235d41e38a5316c22d94705869d0d9e380c5af91210a5a21243454945a34a212a3d4c16f01f603bc07c80f701da06443b187050eb61c643ae8dbb1bb2352c66e8d75060a0f1c04a894501d61ea413882771ad60d9c6e58a7306a605fc67b47a98a661ea43ad87150e1a1d746c6819d0d0e2d7a5a3c75b0eb247224d8c41d0639215e1e3837d15b505be0b7922a831f18842a2416f82de48fc180818f0a2a065c4d892bb22d2215c6f085231091215e8b4819110ae4b646fb49b1832e145428f852510931d6c7058e03259218620cbc5150eb6146428e851719c6459c30c9259259237ca0c7c18f032e07d4973419782de0c043ae8417032e063c0b78301247e06442a392bb1bb226c46d48a531c21151e2a387a91b5221246ec885714a71d6c3ae83c70ef22d92424ce110f5314cc6fb419782de0c048c3818f02de0c0491f808f032e4a8c03287590dd236a43328dd925c2383c17a84ab23c1065e0cb818f254613ae29a8e0a832f063c0b7923f03221d6c3ae8dd9159636a20c7c16f060201c40c8808f0eb61d74424819703ea07cc8ff9197021a276c68780eb0c3a164c04a809b128e37546688dd7031e1ea222ec6231349065e0cb816f0eba0c0420b4197909205bc180808f00ca065c92a80d70f62236c434845d09d626c46ed92d91ba926c691f81910eb61d643ae88570c3a186493092c913620f1c5b0869d25b237ca4d8c5831b49215e3ad87590eba37e46d58e1722420f1c93b8e0489d7496493d8df888bb023c032884902de0c040cb925501ae1ec446d8869247e06443ad875908ba13ac6ce8de11baa448495b445d909205bc180923f00e206443ad875d24b237f46ea8da50c460f1c6a289471b25065e4248197254612a423c816f060248fc304845d1bb5182625480650eb6187430c85770c3e4b7a22ec19100ea1d6c3ac875d1b564b2c1e3845d1c09065e424816f247e064404780650eb61d640cb92a501ae1ecc46e885709d636746f08d831bae026c94b44eb909205bc180923f00e206440c6875b0eba13ac08680eb128e26c43bc924a89d71edc45e888f0bf205bc91f81910eb61d746d9877916ca18241e386231a81065e254884902de0c0491f80710322023c03287610eb61d7c0cb84eb1a8604340758095013633442878dd7135f13c44c244eb8bf226bc87d419782de0c0442487590dd2199491f80710322023c032875b0eba13ac08680eb0136251c4d88197080e035a275c5f9095211e40c8808f00ca01d43b0875b0eb21d743168da114a6350406b83c7032e11764a38b4709ce13ac22e84bc9b431d6c3119251134a4a4a424c16f06021d7420b88489b0710e494e4cd78eb61d745b28b5d0c022d62634cdab0a623692424d2a302de48fc0c8875b0eba14d429989db109237546d28acb1bf1276e0fa81f71bb5212629a816f247e023c0328c6901ae276c047806518d2035c254852f0a6a05bc91f8191135e294c66b82f51bae10e403f88db1092120c2bc81771a1d01fe032879b00fd335e0b7923f011e019463480d7032214d44d78a53095214bc1808d9d234210e4932879b11b62124241857902ee34224d7c76103fe188c31689ae98d312a429a816f060248fc0c8808f00ca1ec43d988db11ba1e6c43487d1245a15042a28c691bb636846d54c6989da14bc25480df01c631a466b8dd709e22ebc6684cd783221d6c3ae91c1078e18045b24c6989da14bc06f80e3011e36748d084f1199e2ebe19480be94a7350c17a8d4093b7376c17a8daa935f1d6c3ac875d16ba317c62e8297080e36720cbc7b5119a21343d988dd0fa24af496181971bad05be8cb816e935346fc06b448185e645ca0b7c16f090237624d3c75b0eb2026493989aa91bf37846bf875b0e2a1c343ac875d08f219bc34589a71352318c5af80eb05fe3674191829314a512060b781910eb6120428a88df0c3a332c91485271c21237e28a875b0eb2237c8b48e170a4e148c94389ae91bf14543ad87590fe6448470585211c0512060fa816f011e019424088df199649b406b87b5119a21347088d831b6a12040b788df03ea023c0328ccb24da035c3da88cd109a38446c1875b0c3a15dc2fc91dd23e9237e0c8875b0e2a1c343ae85310a6a276c2a38d8d0d1619bc5af8c6507f62eba240c16f1b1a07d4047806502de12046ef926d01ae06443ad87590eba31a48908e1111be0f1c5b0925716c9237e3ac875b224211e40fa808f1c16335c90c82ff11bd335e03981910eb61de44d88cd701d60bfc6d44cd7831a1d8c3b08107021a35d46a581e5036e4a6a634c1910eb61c54386875d0d1626bc66b866f134e2d7c63283c70ef231a46d54ddf8fe60c140398db71b1a36a417c821d237112060fa816f0322023c032875b0eba120493680d70f62236c3cd8e0b1c221de45b283c71b5248f49358d6a99af06443ad875d1c2e4974565c3c70eee2d92240c1f502de023c032852f0a66380c6c68df708720be406b87b5119a21340ce84850956383a0cec66b1c1d05be0b78acb033a35fc0b7875b19ae187430c8ccb0aee187c93484a925a2120266bc191011e14c429a852d1baa37846eb866f08724af466b8d87909633a646e8856833b05bc0ce8acb8a2a146428e85171996459a0cec16f0eb6) (ReplayFast.packedGroup 6 0x3fc6a34ccf9bb203fc6a14ccb8b8a1d6c3ae8aca98d305bc64980ff196d117622e816f02e6327a22ecda708ba36c42918d7700d205bc64f810b1a4e01bc66e91b71a8231a466580d701e2333c04a80eb0643042c8f2832123cd332e6d885231aee01a43ad87b5119a213466591cd0c3a36942bb8439032e1222665cdb10a4636ac2e292b098d335046d38db10a4635dc0348cdd18d2035c07f8da898d336c42918d7700d21ed4466884d199631a421c81971b5212142538dae99971edc45e888f0f6623743e885231b3a1de42e28ccb0c1511760b78c9f02e636a4182816f193e042c6938da700de33743b0875b1a8203fc14892dd01d618b46d585c508b9337666e82f505e635fa66ecd1d1b390a4629991d90a6a14548db816f01ae33741488cf51a5a323c6928373050634aa67ac5150a66476406b87b5119a1fdc29a8cf51afe37546b391d299eb0dc40b7924f21ee0a0c67185c51b1e0dcc6e64ce39b120dcc6e342918a2a14cc8ec80d70f6a23343fb80e3060a338c1488d2499c7145429991d901ae1ed446687f70a6a1c643868ce3073645cc6bf8d891b1e33b62e2924e99c7145429991d901ae1ed446687f70f6623743e8853502de338c1e38ced0506095c64d4ced802608740cf8d890b8a363a671c16f050632a266ec7b7117a223c3d988dd0fa214546ce8da71a4e36a46d58d410b8a188c3038ccb8aee46625d7c5350fe505be0b792310eba105c0b74b5980ca46ba273c4230409101e2038d1e82df48ac0b792a2880f1a7468441979b6219bc6bb416f82de1d8c3b0875b0eba0c1466e81971a5a376404b918d0362009c08f840902de20a4696923700ca145429785350a66375c6ed8dd5087236d20cbc30502de1d8c3b0875b0eba101c2738407032e05bc3cb8b590c121fcc5d792d919c52ebe3ac8305080e1ba4332819719ba05bc03287190e1a1fcc03992d91b6e351492783a322de349417c927e96b311e430487f28f2f1d843ad875f012e025404d8cc90a1e26bc6994609865a37aa203c19719ba05bc3ad870d0eba1c5c07185150a5e14d42998d45175e182469a84eb1c0645bc0d880931a2e16640888579188e2d642038796975f05bc29a8d450a6614540718cdd060a01946c6809105ea035c3d888db0f3633d2304c16f0a6a3514299852f0a2a038c0cb8cdd060a1d6c386875d0e2e18246d08d331c0a024417a916f036234542cc81110af2311c5ac8797880a482a304c609247e05bc29a8d450a2a039c0718cdd060a01943ad875d175e45bc0d880330222318c33292bd0f2e213c17a88bd1b5634243e48d7498c71c64386826f04ee0e725d7c609247e05bc29a8d450a2a037c0718cdd1a4e0bd463184ed09de13c46978cc900b62eba304c16f0a6a3514297851501c63374182875b0eba18246c48da11a66381417c809119d918260b785351a8a145407183050eb61d643ae860922de06c401982b519960bd468ec2f91aed332e21c809309523374032879701ae1ed4466884d1a3a120a304c16f0a6a351428a8cdd1a4a0be43cb866b1a71065e66e830502de1d8c3b0875b0eba065c6968dd9012e46340d88027023e10240b788291a5a48dc1bc80650a2a14bc29a85331bae376c6dd8dd4832f3374182816f0ec61d843ad875d1bbe065c273cd35012e46340d88027023e10266e580ea832f33746ef816f0ec61d843ad875d09ce065c92c8d31012e46340d88deb023e372a0cbc759060a33746ef86e90cca065c17a828f02de0de403287610eb61d7c3ae87f32242182404b80951a4a34cc2878517098625044c6840924fd18263ac875b19ba377c3f9912100e6139c18286e90cca065c17a809102de019466580eb1a8a338c08680d70f62236c43486091b12381c259807a8c1333740b783790986441c2a084b31c2a188c6a844e78eb20c1466e8ddf0dd219940cb82f5012205bc032875b08f2146425487f30c12351406b8d6b0f621ed446d88cd10d2213496a85411a6e3814276809709cd33760b780f701de03ec6a58cdd235234d26efc16f0a6a3514299852f0a2a038c0cb82f5012201943ad875d01ae1ec43da88db119a1e6c3e38cf51bca34d4275916f0362377c68b4cf582de01943ad875d1a6206c408f91fd19e937960b780650eb61d746b58d331c0a45bc0d88d151bbf04446bac57902b133b68b781b11a2a04440cec37d2509065e182816f0ec61d843ad875d1aea067491f8da91a4e065c04b918d0362047c6768deb1b97041c08681e899db05bc693916f1a121d6c3ae80970362047c676803f06f2019429785350a6636846d58d8d1b77131c6dac4a90af201e42418db3a3461e6a0cecd75060a05bc3ac819d0fe61ba403984790cca36dc90c8da91aee36bc049851705f212cc96c8d4500f506766ba830502de038c29785350a6636cc6c68da11a8a0be40ce4d7581de03ec6ba419d812614540b7806501ae1ed4466884d1ad634d4275819d22de474468b4d8d82de1d6c3ac875d1a6236346d24db382de1d6c3ac875d1a4a36346bb4da182de1d6c3ac875d1a66369c6c6d1cf036135ae0b783790986318a6a2c1f903fa34648b78d3698c7024c25480651093035c96087b08f2f01940498797257905be0b79225232e05ba3d4cd7f1bc21d6c38a870d0eb21a2c6ea866f18c506466cb8e1b1c0105be0c8816f01f2)) (q (ReplayFast.packedGroup 6 0x130c56a409fa546027c923816f0ec21c64386875f0e2e143c0cb85350a66064469b8d311a5a34cc6478d251a6a33240bc84f1074633fc2cc837d0af22c1a0c8c09f032e14cc29a875f0ec2491c287828f02de1d6c3868717032232a46eb8dd910a6376c6ea817909e2171468785990af22ffa0cbc75d0eb2026417f82b5005236da0c8c08f03221d6404f809905fe1d7415882b7248e48f48ec8baf25c6065c0bc819d1b1234546f98e0319b2381417c837d02360a462bc80f5241506765d7870d0e320e8c8ec808f248e1d743ac809905fe0ad410b82b1056e48f40ce811b19da382c6fc8d6f19be10e402384f101ea02ac00c92ab0f5506763af87610a1e1d6c3ae92af1a2e331c2788b4f180e1014584419782de32cc0b78c9b196e325c64582f9008e13c407a91eb0155027e38a870d0eb21d7404f81911a7607d40f989db1bae35fc6ce8de11a1e473434e868b1baa1ea4337819516d906460cb8d2d03f235140c88cfe832f07d40f989db1a1e06468e68bae813f33748db816f0e321c3414883a3033a34ec0cb8191013e32a46eb8d7f1bc2343c34e845d023601a423c875b0eb22c6495485310c3a15dc8bd815e813f1c6438683a319ba1d6c3ac875d078e027c6c48d151c1201a410e811b06fa2b9c57187790d9e381412f85310c3a1fec2bb88910f96057a04fc7190e1a0e8c66e8479078e0a7c085809f06420df49468d1e813f0f1c3ad87590eba24844918adb15c613142e284070d3a131c08d8d971c2e43f410e861d0aee47740af87c90f8e22f44668791100a1f4c00c829b033200ec04f82b7036602ec6724191832e067438c870d05220e8c0b787150eb21a2c0c88ca91bae35fc6ea8de11a1e19bc34e845d164d0646386819d0e2a1a2c0cb8d3b0e320a441d1875d078e06446c48d151c1247e41be8ae08323065c0ce8d3b0e321c3414883a3078e064438687150d161d643ae84251b2e1a7419c44258eb21d741be8d131a3e101c9674321a51a365a0c8c70d0e2a1a2c3ac875d15c62b8434e8190853f05bc3ac875d193632349018cc0832f067469d87190e1a0a441d18cdd02de1d6c64f8d9d1aee34246d8806902360df40cb8479053e14c430e857702be1f2445e87f904fe356410c8256853f1d6c6d592a70ef22c6a0cbcdb10e2a1c346d2868b032e1dd4595419d8e321c3414883a302de1d843af8305033a0de46968d33191e349467f8d3500da042c1be829f0a6603ac04a83210f2d0a7e6928cff06fa1c3438b8baf1a62166469b85790eee2c5a0cec291053e067403984790a664b6418287190e1a0e8c3b0875b0ebe109408580eb012a143c2758dd7255237644d78cd089d71d6c3ac875d078e248c4a3894f12824abc261837d1b11067638c870d074633748db875b0e2e2ebc2cc8425033a375c6bf8dd51bb6343c2bc85c5162611761bb82831b7d06765d787f3078e061438b870d0b3214548ec87610c5a13ac957845d023636246f98e0519ea0672275c75b0eba2b6c66b8d8f06fa346222ec5150b8a4abc6c78d4d09d6046c1be80ff2379109638c870d074605bc3ad875d1936323465490f710ad0a7e18287190e1a0e8c0b787610eb61d7c3ac8c9f1b3a369c6bb8d0900da042c1be829f0a6603ac04a8935125a0c8628784c312550a7e684875b0e1a1c5c5d78da50b3236ac2bc85c516250a4622e82911a7610940b9845d052234ec14f8537239a11e4212810b00de1d6c3ac85471bae350c9548de1134e1a7407591e50642281c0db8cd08a8f473423c8d3b078e151c94689a5168d151e1e391cd08f2042c037875b0eba354c956894701d6479419089d9036e339229bc42502161d6c29b8dd71baa237c2e291711bb514de38687150d16042c037875d078e14dc6c48df31c1219bc4a68b648a6f1d6c8b883c70eb21d7429b869d16e61de496945378e1a1c543458e011c2e17144c3429f85221174212817308ba0a4429b91cd053e375c70483c70eea37b214fc70d05221c548db845d084a14dc8e6868b0bf233743ac875d053e35fc6ea8de10cde1a743d48b6d0326479450b429f82aa0f1c2a3829f23e9151e1e391d9251a145406f8d971aa6087407f80d70f6623743e8880105360adc8b58199022a05b467e45378a6e11e42a38dd71c0a38241e389a58ef22d4a2a3c7610c5a151c6ed928d1c2d151e3ad87590b8a151c4d28d431bc2188c34e8c5c934b1d6c3ae83c714a62d743118d52930f1d6c3ae83c714a649f45af442582de1d6c38a870d0eb21d7464d8ca9196633041e3869d16c243dc8e6868b259e32ba148c45d00de05bc1828291021a261c3f980eb239a05cc647816f0eb61d7487b84251951261e148816f130e05cc64749878a6a0a440b789a5130e05cc65c49a582de05cc6594987852211740c285c502de1d6c3ae8acb19510a46182806f19ba05bc3b0875f134a0de46998c8f1a6a348408580ff05221fcc07591cd012a1e5c3168d370a1e130c3118986934b0c1422e8cdd236e1d6466587f30dd2473433289a51b1e38146a68e0b00d2087428b80ff22ed26963b091cd0c5a11e4182806f02de1d744d290f72552171408583c71c06351c91380ea934b1d848e6862d060a01bc0b7875b1a3a0f1c6548dd91a86042c31189a501d534762c58cd69997117466e85350522333c67a8ccb1a9a03fc2754cf59c06) (q (ReplayFast.packedGroup 6 0x2b2150c0910541133e04984ce916b234c464489b91a6226a3c6c8cd0f1922a646688a8912b236c941478791b61e1a42ac8db1171210646d8854904b2104412480f9082203a3f0c8410fc1221644a888490fb225443e4865912a21923efc8950fbd22be46188b4914b230c45248639186218a44ec8c311391e564708794915b238445748a391c2228a41fc83f118122ae41f88ac912720fc4494873907e21ca448c891117d223e44888aa905f224441747f191221fc242ec8bd111d20b645e882c8fd322f43f4478b91ba1e2a422c8dd10891fbe46e87ee8e03232c3804795918a1c0200cc79500311e363c680188f171e2c00c47878f0e00623d9c0f700ca1eca42bc3c703ea0bd4205448180d21202429c11b00ce46aa3d8c1eb0f6121361f4914a907b02648984829813244b2409c099225d20363149122859b026416644e38136138a061c095018502fe04a80be8cbf1c9432f436b8e520daa1b6c72906d9201603890e689cb026c27244e9813613a2358c7590d6109be038826e856b026415a42ad81320ab2157c099055d0ac604c82b09003026487742b381320aca1f0c75d07c1176e3ad85da8d6b1d6435a45dd8eb617722efc75b0bbd17663ad85d8892f01cc24b416980de05a205ec095017902ee04a80ba81830254060465d8e4a1972331c7250cc5198639286608aeb1c9c2ba46b38eb21aca35bc7590d6d1abe3ac86ae86d31ca41b4436f8e520dba1b3c72906cd0f9e3ae83e687c71d741f143df8eba0f7a2abc0970aad06ae04b81aa8353025c0d441af812e06ba2f0c75b0bc112660398498893701cc24d449580e612523fdc4bf01ad1fde0b7920e8fe71ca488a47d7888644423e8c07121c51f3e0b78cb28f9305bc65747c782de329a3dcc16f19451ede0b78ca88f6b0b643b847b3a47201da3d8c08f022a06d40cc47a98c8e00e23cfc79f119a205418e4791918620323b0c0f924191d7e35c86f483c31b1c3b841df83c21dbc0ef47578eae06dc0da8ef68eaf3c740dc8f708a8f204c40044eb8d961422263c8690a850c6e177831a893b01cc24e44c58c32186c2ac85de884b224441e43a381f2460a1bcc7d70ff50a461488fa306ea40f2148c37d06e63eb20cbc83f10b9064646d87ce81af465c025c04b2455027e08981568097027c8b7818d02de1c6438680d7247e012c13b8279073a32a46598c8d193e329c0c882f50d3a0dd48d4810d032e33020c8c0d7247e027c0b78cb3193e064434e8cc0836300d423a419182de324c0f78093060248fc038916f012e1d6c3ae84250a8e199463180330361035e04f916f031a025c0b787630e0a1d6c38c870d0eba0e8c06b91a9231a06c40e28033052206444148ca91afe33446788d9d050609fc91d8dbf06d2357c8c48377098906468d4818d06f245bc0c28190898b0d4c51042918eb21d748b641978eb61d7404b81b10222009c0c6837922de1d843af830501d6143c28a85350a6635140cb8da71a2a380c66c8e051be6024414841978f22493a0c8d24f02de1d843af8c9b196632341be84c30a1e064206bc09f22de131c0c6816f01ae20a46548dd71afe350c0f682831b7e0ddc0cb80931afe33746ce91730ff622443dc8dd9199e49d20cbc3291589035e04f8197050609fc1948ac5013e06348b787190e1a0e8c1bc875d19ba035c6a38da71b8e338c20f87a881af493c8b784c7031a0de43b0875f0126131426187570f6207e427581910a1e48d43d991730ff6224406b47b389d607e469f8ceb1af6355c920841f2369035e3dc87cb01ae055c0898ce701fe33da3d8c75d1a0e3404685841f06e61ea6568829314591d5e38a87050ebe197c3868757098e35dc6a0921f1a1236a46cd8d591b5e0df407f841f043245dc57d868d15e91e46261819089d70dd41be8d7a8323064457544c780ce01a46834197831a0de48b7809702de1d643ae8c9b1966324c64682f903de0df40cb8cc10d3a327c17f8abf0569065e049806902de1d643ae8305196e31a428b80d70f6a23343fb819704be085c10e82b5193d065e182816f0eb219943748533197a19ac657409fa456065c04f816f04f2323a0cbc09f032e48ac0b784ea832f48ac04f81970f2209e40b78cb3251a33020cbc09f02de131c04f81970f2209e41e3810d02de1d8c38287190e1a1ec404a827104ee329c3ab83670f521d6c3ae8b3916c60eb453947b182de32dc08687610eb61d7c3ae8c8b0a1e13c44a08b4f0f5343dc3cbc5351bd51e4604f923f02de09e464f477598be1dfc5d6471782c204ba0cbd22b013e05bc275809f02de131c0cb809f04f248fc0b78cc1251a327a0cbc09f02de13ac04f83010eb2065c29a86e90cca109491f91b70eb607d438b8da71c0633d46f98e0705ea01ac28c84a701ae1ec43da88db119a21a4426854524c6121a38bc1f5013e0c043ac81970a6a1ba43328425247e46dc13c854782de327c6348cb7195e32f417a851700d610e429bc4a723c1065e04f816f032e13ae13c8ca8898f09e4659445da43a0a820cbc09f247e09e40cb44258a6649620cbc16f193e0f1c0cb4407813243c219cc2b923950c8618586e8832306441fd8b0c84b301a412c429f8efa27aa14dc5a70c3906763db80d6813f027c91541978ec218b40b7875b0eba43dc65c8cb71926188c5ae41918eb61d643ae8ae315b6) (ReplayFast.packedGroup 6 0x3c460dd81b51e2125263c08948a3573d740dd8f08a35306d40db8ef0a34346040ab519d80b602fa8ccc22d045e1c828cbc09105d620c27fec6290c353f8e7fe81b71fc5464e27292e90bce38028c8c0930a4222528c6c2f903fa478a8c4c14b06dd45ee08382cb017d45de1ed81a8a2e714cc24d517185fe0b248b7c221055945b63c18bc6a2d731043bf8ba0a2d315646d551678c66195a8add0f701d6025c88e514b89e213bc779513190f222ca6a1cd43090544be0828ef8a25b14642548d43090d449e01e84f10151448e2e284c8a23f19f4137419983e6046c0cc5115a51e1502888c9a70f55442e8f980a6a1fb1a7436b50f781320c2407550f18226046c77150ef8f161e72873c0672325438e8e291d4a09708748ea4fb380c200e27d6c21b057a47522a3c7490e410c5e17583170a8e47527d1c2eb04360ae414e4f9d8a4e199c2424f99824a05a27b8c5831e3b14c424d4df78a5637da70dc33b07e20da270bc3db1025385620b83d91981384608380be9c1f17d405c81e887830f041b44e0b8c621952704c54b0acd228e45188969c0f051c1b44e058bd61dc2701c745228538062ac85da9bfb047c0d44df9861210626fbc443092d37ce44d88b288ef1b0437a446d88da008c23b4ded80b613fc6f2c43d08dd3786387865e9bbf20941aa4ddb867a44726ecc7bf1132194c37d85649baf154c2ba4dd5848e0daa6e6c74b0b31372e3a5839c9b8f21e42b54dbf8e36197c32e8061087e11ba6dec33b06d536ee45688089b6f1d2c0b2839c9b6b18ec3574db18bce136c2ec4daf8bd236ae0d285da9b5318fc01c4da78c7e18f401c4da58aa61762195c323065536861f587709b3b08440754d9b8fbe365e09b81c09b1f1c1c3574d3b86660f3a69cc221055d0a4669d82911a72412a4dec6330d4525ae4de877f12d517262a685c89b1b0c241ed841a9b1301a442891df22f2360e8f1800f04b135fe0498523112935de04a810501d535d62f385de9adf10ec25a84949ad7016c05e4d67947a4ba421e91049abf359c0f98d5e9acf359c7cc81fb1fcd359e0fc81f503fa3e726afc1f703ea3ed26acc439095635122eac5310b1a155c2ea82110c29355e0338579119244640af4d53a3661e9a6a8c04301f212c403c4d4d8c821aba6a5c5ef03d1351e02184a51a8b12146a1cdb300f135062f185ed0356007c05e4d3f80a202f269dc2911f6534e61be8377211534de30985590bb134d609281a88aaf17542ab4d338cce1b52698c37502ad34be095833d035134b6112805d028e0d34695c721044a00e431e824e9a4f108c0f787b29a4b07e41be81569a43161c0b44d1f81ea012427a80aa99271aec6494d1d8352462c09685d88f5319243d44d19806a0484091849d1a2f19cc33c87208dd71bac3b84d158eda1bb2689c5f30ee1343e22384450e41342e04882f5233934261f8836688bb024417a83c708b9341e8bf825899a30df46684d018a0e11ba444c8890b8d33fe33786d499fb17ec1034cf7883e1eca67ac21924d645fc12b4cf18e1e450a677c33b06cd33b6298849c99d7146c44a4ce78606104a672c03d095e13d403c8ce3a3e602a266fc7a510e6151266ec6bd0d69336635c877099af18ec32e4cc1882e10641f68cc096730bcc10e809100d22ce2668c11302ae1f2c8bc8480999f01bc0754ccb81de00f403b4cc985ee478a510cd2905b62882663c41919830d0c88e4cbd8c821ad265cc431090532de36f80ea99671b0c3b84caf80c211ba654c207015247dc3f24ca78a0e11ca651c37710a5327e1ca838d0e41326e17686690da9325e188910a992718ec35a4c8f8d721ad2646d213040d322e2c18c698a62125256acad50901301e60387a098c70ccc1e44c5d89ea02a2603c7e924b608125ffc58309292ebe21d846e96e700dc2384b6d8e461dc25b0c2ed0cd2447c12c4b5f8af2057a5aec89523212ce64189179100e2ce25a0c1591682066a5a9c37108252d3e3b686f4968f10ec24e4b3984ae27641504b278aee199424e4b19878a0662589c5f10ee12c26112824e960f484403c4ae78a6610ec24b4ae38f2a206a263c895098d2b6e218848495ab1fe441683ae95a30c44170c53301d50b76170876d05b92b2e90a886c957f016408282d903af075c05d4a7386221062529c31101d528860ed81dd0ee1285e2bd8a07910a1c024edd1b310a527661b889af878a104a4d4d21124c9269e9088076934b10ec2394987a30201da0ecc1d703b21dc2283c441087e1c8216dc05905b6141c05f47b585b61ed24a0c0772302214a1d0c58b09290e661cc8713074124b68ed8484925701a48bb492180d226a2470c0f123d9237e0498dbc8f2701ac3c948dd83da46c246dc0fb2599234e28d9250919b0bbc92948cb8126360a464c52123a104ee08a813a918b023467748c38eba449a04fc1ed013d23060f6929e917f07b492f48bd8a324b0a45cc08d242d01de032807680fb019403e407980ca01e20ccc08f0331095e034825681570234055429d81220a720cdc08f0335067e047819e890b01ac24240a7811a029a265c0930995120e0358482891301ac244448780d6121a12dc06904b5097e034825e84bb01a412e415f80ce057a0acc06702b1056e033815a82bb019c0ae415780ce055a264c0930991133604984cc8153023405440ad811a))))) (q (q (q (ReplayFast.packedGroup 6 0x32b43e480db003603fc10387e5036606ec0da8e2d1cca02f405d8d4122014a360dd928ca5530114946c0f10151400e015801b0bd64a32497c06d00e624bc75485b3030e1fec954892e8fcb01b4039806f1ca207b408980711d0603940319003040e1f9c3f291c3234a027c69283711d6e104c1e283d30f623992801c07300da400a954c06d00e63b3c73880ff00de39440f6861f195a1f2495485ed0d861dc437692ab23861f9c10390038376400c71652ab80da01cc0378e51022601c47418063013e34941b88a731d6d400e06d807300da009c00d81b3036a400c05d4ca9837632a2954c49f0056006c23792a6925f01b40398ecf1d52061c73892a90c4601c4039806d1d0601bc7288ea901ca0edc20c892f06fa3ada954c07300da15dc073861b1da139be7378e73094239c2953c07300da4aa49538ec2a5533b1c76584a11db94a9e76784ad1da53b1e2538ec69cb3128c72c52a586fa22fa646cc8d00ed430615f80aaa17f42fc25990c0a5471b048f552a18c0e224c3e6529f8b6611ba94ec87f104a0d727e7c4a91f9d4a6e07c82ed112a439c3cd800500ed461e8c3804aa53337d42578de2a52f087449552939f9619628f7c2f323dd4a362f6846ea00739947c7c3eb0351391627984c89c831b143b84e3f8056006c393872508e51fee71f8e451c82400c7c747cf8ff61f3a801c06d094e060c7564e459c7e01cc0c18e45212e3f3e25590a09c8b01cc2548e449f2b00ac00d84730d8e11ba7c8d003095240127c7c06d03063ac2720ce3f1c8201cc03681831d523916259909a9c8338fc0c18fce9c7f01cc0368e411c7e3e3c2598f909c83390425484ab1f2939060368e451c814a2e42791df222e478c0068158a50f187c4da4ec789463b1a942c6390cbd43ce39490f291c3023c470468985f24b92342c6890e1e1a12849c4a52125444600884889f9f01cc84b4f1b807a44440544f0d9e1a3f3c0dc8f1a9e1b06ec0da8f0ca5071c948d452818d9602e4289527f8432495a72dcd87099138ee1f684169c7310e42644e239c4638ec70e81b71c71388e93f8e230372396a93fc1bb036a388293ec2350cb149ee8488ea8a4ef11fc80e50efa1de01e293ac07300da3aa42538eb09c8b01cc0368e4487730ee47014e459c8a129c71f4d45802e001c6a2527380e601bc0368e59094e394273bc07300da39dc2538e70a4e31b0432e526f808601e422d88450f39424625484af212149b63cd91a3090549a6039806d1dbe43542598ed09dbf12a42538edea4c71b243b84255a4d61e6c12a88949a8f10c46a34e0b9bbe382a930c84508b1497e12f918502bd26d692f89b50f0a25d292fc77d0efe258a707c3f31c1d49761f48770a1e70fc4879525b8bd21dc27aacf550f11496631c8686980b1e8442784a91809495e176892a8f271e4c12c5255856a0abc1a1925387d60f82928c219249f0bec12c524b8a7e2c1e583886ca48f14cc24b5241861a4bb291fc0df01ba1ba291ec4ff247710f4271518f83de107c8c75239822a06e40cd523785e203cc8f15235817602fc918c3ed21e548b62e2819ea45707cc08d815ea453019c0fd8830a44f04140e380baa44b07e40898d30a43f156c90ec44b0e4148662eb90f8a42f0bcc12f520f86020b2c11382ae8b1f04a42c78168a41b072c6fe4b4183e6046c0da8b40a40714bc353844b09c947fe6ce91f891b312fc34f464f903620943ca88d90c9e1d528eec0a523b947f63a5872086b311542b5887b10fe227441286570dfa0d6289cc4550df318cc32946f78dee1be489c51f98bde18b28fac3b51c3547ce22986930ca547b63b6876b03ca078c02b80bea3d718e432e51e990ca227a6f2c65f0cba01846f245c78bfa171a8f3c8ad0d3d47961f986cb01720b8a8f0c45f08d200e28eec1c3228e15a20d8c01f0361476e02d80c2997b026c04c8cbca3b340ac81e869d2089377e6ef88a08497025404c86c904960b92683cd0700f1474e04d80990e1e323a8e8c91d026e23d24d1c7432285264e4c989970bfa268a826c74122853ed68468fb506ee41328e7c0e30136025c388861b0bc1473604d80950d7a143a8e4c457238b1c048d8c87d0ac946ae43e8700a3531b043b85031846a06b27b3c5f50a1d3d6e7b48f5b036e3bba7aec5ed1e131b0c7b34f019e123d741e38f009f97227441042dd84860b727e2c33106ad3d067a082bd20353c0604a80971e023d727b3c09b012a143a789c6330ca93c2604c8f091e2606dc0dc8f669e273c2404a80991dd606d47894fa98e3a0db2781c09b012e17947814f978526130c8388fa906fa40c27aac82510fd3c0e2a985de9e033c0c1be8f551f2e06ec7804949929200b40b485ad1eaf25cc3bf89c69e07025404b8fc51eae06ec7814fc7915e20da7acc89d0ca53c2604a8099012e3c147e381bb1eb125264a48f091f9624ec1fd89269f970fe47b5c40512ed356628f8d589e1346c48e280e1082646c44a4802d02d2026c04b8f09239215642c385e09ebb025404b8f179e2e46aa784c02d02d2064c2d38095012e3c2406c82151f9606ec0b88f5c9e2f46a47b581b91e2d47263c18960a35746ac7e551c58f0623a28e0c78112cd46fe04d80970ab2177a8dcc03d00f247cc45c51b792e646d63c289b2a363025404b817102ee077a4a4c02d02d216b44a885a71291) (ReplayFast.packedGroup 6 0x7bc67b42cb843e09ba129c2a705bd08e6165816f80b602ea09ac66f249d0066037806d003204d49398e54826b0b4400c806f095212ac7e14133838e02f204fc54d0ac9018e0228ca880330b443fd87f102de22143c68239094e01c40368e8b0ff60b443f8816f110a1e3411c81871cee127c442802b00361ef42d9846f09da1fec16887f102de1e3411c8f952006143c30f8c071c7e01b400c80630126023c733892f0ee1018e07f81ed0a32018c263401985a21fec08987f102de22143c682390a321ef424f802b003616cc23784ed11e611ec07f81ed0c3e018c06682d70f9a1fb404f820704a6006409a8133077a244a16bc2d101fe13b430f851905ad23ce07f81ed0c3e23ca3dec2d10ff61fc40b788850f1a08e428c81870226127c015801b0f7a15dc2d0846f09da39dc0f680ff250e23ce0ac82d70f991ef63fd82d10fe205bc442878d0472039c94389950af2186c934456f840e11f63f682d790e6150a11cc1870226127c038806d00c600ac00d82d7011a011476b8e871ce6147c21c81ed037603c423e84ed08de158c2d985b7027a08e43de91b30f0e094c04f447d808a023408981ed01e211f494642d7980e127c0c3806d1ce638c44798ea3180e26d42b7818700da39cc0f680711d0e38fc07280290b663e543b882d7191a0edc15684131d32334475d48f3893e15bc0f6806d1dae147c04980711d0e38fc089806301fa0bb447991bd06e20df475d89b50c3e16cc1038f95036a1dc47168e688f1b221424f802b00361e3423785b313691e36442816f0fe2061c3fd811305a201c4036806309da13fc71a8d831ea63a1c73981ed037603c4954847d8f5647dc8e1847d02b2035423d878c9ea71fec022816f0fe2061c07a8e7703da4a1c6544d8382de0b440368d829c6b01b40468d839c62129c71a4d258bae06aa166c3d1059932363b4876d01b6006c1f59234980f03948c3447d8f8a11f49214b4186e2363211cc11321ce22542bb87bd047123ce3f387e32386225423ec47d02b122160b792a68473301c09e416f85a21fec01f87f1030e05bc47980f7168208e403b84a9094a01c4829803f0226127c073879b0f3a46cc420917d0fca230444290610aee11ec23e84ed09fe185482d87618b86132211cc76101ee12ac25484a5007e044c24f8063219240a403b82190f361e7411c91b309fe230486c847b01261e2a3b0c0630ec212a4255827d210d1d860f680f702261d84176879b242246cc8d388c108fe11f46c14b41895212ac5a08f52980f158c2e04b4181ee00fc03b81bb03da03dc60348f3895212ac80648bf894a43220b7c4a9094a061c24f80e70056009c0b785e30bda400c2f786270356138c80290c71fd6430c2bc85c5168105be2d9861f094a12a4255818702de421c864849f095212ac06d80710036418c80688bf036606ec7a98ded017609f486c82cb2052024c28f88f3210122fe0f680f7007e32320b7c0f90b66187c25584a9094a00fc0b781870226127c03880770f3646cc8649063201a38347ca8d2503da22fc6468771216a0dc40da8e2d1fe51fc60368f8f24ea3ab23e0c4ed08dd1e36022808d022607b494680f10f561e9c8e1878d112a094c0ab423981b600ac00d8471017e221432682b70f821fc411c456f8056006c282856e9f1f3f3c16847e583f615e40ac42d18fca01cc168909b0966425a442c0db0056006c05e846f03662212168c18705a13d2e0fd81569e371e0c18e4e71a17e12bc25890d29a8309f432f48ed8962378a475c1f90d110b463f282d100e6401c03984b3201522162b1813c85a3221494387e509660b443fd80f7007e23ac039806f1f81221616887e50ff601cc84b806f00e63ef40f6811301ee00fc24f8077191a1e6c3ce861f236645f4460813d0aee158c1e185c0910703dc03b42d18fca1fec07b80db00e601c40378027003606cc0dd81b505a2415c7de8f4b1fde07b405d81a9056e0f144418d290596409c83e926b04320bcc8714883804e06a41e2806f00e63ef40389057210a22143b092e50f3642b43ff9177209641f2168c7fb03661f942598883037601cc1688f4e8adf15bc23748d78bce143a168c2d10fca235c06d801b017a02ec36580270356179c039806d0f9213fc94c877091af036c00d80bd01761b2c01381ab0bce01cc03687c9093e142471f8770910b01cc01382ed05f20bcc841917720cd220e0da80731fe10b463f287fb00e6036c038806f0036220c46b81b3036a23b425784b3110a3c347ed8fe9017a02ec27f82d105b23fb47ee8fd50126145c7cd88f385e62372476c0731e9624bc7f748d7936a187c3f287fb01ee00fc039806f11ae3ef4475c1ed1919235e3f287fb136a220c30f80f7007e01cc03784b3110a01dc3d087e9040e07b40f58f9a910b01cc4978f4e91071dbc4da862d0bf21db43f287fb0262127c0158027003602740dd888307da077c8af85d722122214257929f037603dc03990bd09e23c6a442c07300de35047de48838fca16cc2d385bd11d623b4479854b0e6215ec44188850f7e235c3aa84b1225538b607283d308253506038807320ae07b407b80e500520fb41f982ad20fa0bcc972918316a642b2497c0db004e006c0e88f8f01751f96039806d0ff63aa449781871ce226d4767861f00da01cc0378e5103da044c0ac91c30fce)) (q (ReplayFast.packedGroup 6 0x4b861cf8418941b1df45064c0b98161df460e52db904a0d6a523cb0d0efa2c2c96d8a46961b292458692db846a0cc41ad52d58a5e03aa604cc090efa305a513ca2b0efa289a54aca990efa2a5255bcac30efa2ada964c287239a139401b87c38f860aba8e6c52f0dd93f0e01980351f850a1e1f5875d2216473414392c916da17441f1911d06864b5420c52c9a186442c14383cb239a0fac5dd92b725921c9496d813725bf4b4c927c783249d4b6e96f92d125c21dfc96d8bc0a5c34b6c64052df8f061dec5c98bc325b7115c96d8cd125bb227c450882510fa420e841835aa5b708cc96cc32905bd4b5606e80e906461394171802301794b36194824305bd420e37f8568916f1b3437645cf90fa15aa152c73117550a8e66891e909f50a1e14390c30e464b2490b4287a21647341f5875d116e1c8c5b692c90b9e17449668acd051e12fc53f9235137a22cc43c92d5050e28443bf89e2850f12fc1479235137a22cc43c881f026e0a1c3a0908322850a1e09b84bf051e48d44de88b31136207c152864b05461f4496b8af317163f141438cd0a5af1dfc8c68b2085470a8c1a192808c97112c32552d58f0a1df44f58b93026e115c2b548b7916e1c949648bba850f0e941198329050d22de1e5828f2216473425f8bbb0bc64b2438485db031a4adc6e392d1116e4b4e50f92cf8efe27a245bc137116e4b3c5e048b7826e1dfc64089bd08ae22cc45b881f10f21f842b481bd0dfe10b41ab52d197221dfc60f4dc78ef61e0c95b8b9313d62f0c22b81371b8e26f2967c9bd08ae371e6e388b2a59b1bd4164865f24061bb2965c28d12260b9a964c5e31b414b1e2b081a70bb54b1619486f4a587115c89552c1888614ac27251cd8bd206948e652bf8a5e1ba2663c1ab198d43865d990e117554aee18886f09b431d746d0511f8e7e447a86bc6cf21ad48064c08937074e0062842c971124a42144aa4ff39fe61bb2863d0c70efe1dec5d850c797661e0c63550c3a18e1dfc86150c797461e0c6204c2fa18e30ba1e5d2010efe0f2a5ddcbbb18f31e043c1877b17792eee5dd877f0f0a31e25ddcbcd0efa2eea95bd2b725731e0c84052b7959e1dfc54352b3875a0ea457a40e78056039a958c55b00713fce29792e9087a3fca073c0e725d11a9631a87350d494abe43e889ea55714bc18592aaa55b112c21e865ca5570ad401b92e8a55311948f552a7889e197294fc12503554a76468881d0f7e0d5c37f8566a53318e4943528da53a159a86bc60521ad4a1e3a08680a5031c8c3ae872124a61d1420c50d788fe435a93ac81f06b930862fe86011841171e2a685c6a4e700e41a591418aba1c826f9c6331be644e22e4c54d0b9245042b252698c0a312a927c77b13d537362ae81671b993ed63028fb4a497040442452378a5e1bc28ffc30923fd48d691a877f0f0a31ca91acbc30efa2ed2916c77f0f062dd26f9cdf30d451a9688f86a4a42f485c3bf87851861485e5cc877d174530fe5ca877f184d2e7e61f877f173d473e551877f14f11a9631a86cf0d4942fe5d5877d174929fe85f8abd0efe29fa8b4c45522552b3656688778efe21da566d16917712a165428acca39b176c384875b1b4146361d38fc4a30f018428951698efa2f2a8a3c3a91f8944b623284bc93ff15ac2b281370a96169c4ff511f916a22ca885c329200930be61787831731440622a9166a1c704dc2b591470379436694e856aa18f1e143c08ba0a1871dec5d050c18ef62f0a85fc7850efa2a22843c227060e0ad2709c11f02a5353e6a78e130c463832842c3a90031420e2b383a50dfe0d5a840c77b151141f607d924aa0cf1d7491a4d0b83ea342a22ec1f508b9018e0788062980b03ec60249b185de26c2831c08d246d4186080831ca0b701a48c6504b81f644b26abc1fb1aad34ce2938d329a3314cc68c43a385da0e8a720c71d1c81265604a8994a05300fc03b42538d7e094a813c04721813b1e2558ec6a01b07dc9164c5d81ea3172805c3031b2534c60fc8d30a00b1b0c37a4ce581ea3392469c0ff11a5233607e88cc9197147c46548c980d62322462c03d11891fee28b87fa9c0f0fc47034239820e08e2801c04525193fce2fa92809fe317b48e64fef8e86473a7f6c30f223d3fae2f49168917303bc45c4db58d7636d2166c3090599092e1f7824a9fd3051c8fa483d8d5220f2400c30710013f7636286b90d863d4c7ee80df018202fc7cd802309d13f7636286b90d863d4c51e84e51f36008c0614f539ea63f3c05f4fdb80b2093a7eac2af06160bfc3794dab947a139401b84491b560aca7e7c02100463f0e15780e909c93f0633787929f371db43b58f95834a3e3e2ed871f22393d4e06e80df055e00dc2724ea38a6a0c2c0754e8b8a62160c6b74e77846a0b12739c343073539061f083e707d620f20ebc10503ad35166a2825a9c7f1c743434e358c761aec32f4e3181f21e4a716c71f073d1e4e6a287929b0714d430c4d3f843a485a67bc05d02a5334622b916699531cec3988737190932362548e70980f447416488c28f1b00f43c6499580da040c64b492f84320be412b4913820634fa479c5530bb5221639085071053191401c47fb886613bc26447f1844e20a23dec2f906e624823c6c0ef221601da027c04f095a194422d447b8d7a191c26c86ae85af17bc1f98e4085a3) (q (ReplayFast.packedGroup 6 0x1bfe08686f48a271d241cf43d581361d7415185e7258e0b1c39284d7097e29fc5dd8acd0ee204dc28987010efa258c37f85590e8638048a183d5074a1c8431f863900722edc2358fcf0cc622cc11992748dff1df45dd90bf0772152c39b8af30ace0cc443a887f0f2a209437f47018a262eec53f81370b5a2eec85f83b90a96382457e887f10fa0cc439f88250e021bfe1ad862f0466197a289cbbb14fe16b43bf8785026e313c1dc854b0f324b5a1acc4650a261974911871d225a01cc39284650a261974331871b0e1e016469542c78546179c143835908421bfc4f289c9058e273237fc2a30bce0d64210829f0f061dfc2de8a1e853f1bfc14f89e28dff1dfc3c28a10858f08d44f384bf0c660b1c4fc889688570cb407544218eba0fb40d292e4858f18cc8b3844f0a261bb437a809d0d9a0c4c34f8dbb058d0dfe059820d03c90d6614381b3163a04dc1ac8427181647ec11a837f08422f2457c8acd066216e41ad8b811046115443e89fe88430dfc1dc8bc886ff21dc2de83ca86b30a1c1518b1d026e179c26984bf1812302c1ac842106fe08d4215862d03fe1f7c2b58567089e152437f85130bb60d6c04e8d9a885704dc25f88b706b60cc457e877d15e50dfe1bf85bd147d0dfe3ae83c506fe2db46cb910288431dfc3c28421046a208431681ff08560e9c2de8b3090431e14319813710424b5a210c1371462299c52c918d0b72208c522887d08aa15aa1acc137097e0d642108235113a1d1452488b78c66208645b8820949329241ae489d977618b40ff87df0ad6159c22a854b1706168c5d447df90f621fc44e87e11806459a215c13706ba4364411844f0fbe144c04e81c288430ee451f435981361dfc606823507721dfc5dd89c50c5a0d64210842b02fe084c0758411064a3dfa1acc3590b762fda606c3b914cd302e6058bc30efa2f042de8bb498171dfc91a85bd1901302609b84bf0f061dec5e18633148208d437686cd0d3e22cc40f889b06ba1d4c32a4c038386113c04e851296cb0cb45b24c018d2644e258ed2b70b7a29fa586cabd0d9e2ae2585c331074e0d5252fc4fb23d2195a52bc457014a2182523c633116f22bc45b4a2b865a3bb24fcc8ad116f22dc34f477789f647a437c42a3a592206c151877713bf27e43bf89de8eef4b8415191cf0eee28aa519c05901851dde3bf92c910360a1c3ae90c3242e28d48e68b871736178c27280a5046a2db401b80230892030c12785db1e4a0f4c3bb8f2094570a8c14392c913ba473c40d8bfd1882293461b80a5046a30dc5fe9217239a139401b8023087a030c1278f2308a616e45ec49dd8e9e430a151d2c910360a8c4ee89f5943a1dfc4f349dda5c20a1c964881b0546209c51589c9097e272c4ee877f13ca18cc11a8457239a33442728897006e008c21e88ad049e40843b9869e93bb272c50f8a1513d608d422b878519a2284444f85a510fa44ac50149cb93ea1dfc4ee49c993961dfc4e44a2b9036493a4e9c3a91bbe3342413c9d30efe273240dc5e907da3e52151d2e1050e0a8c5428137036612fc213881b23f60294413877f159a2efc2f1845710c1209e63f845710c2178c566481b850e302c5198c13183a178c586473988924872213c74f07950a8e97082a286ff299c3be8a5686af4a1434282710de50a8e515813725924b0414384bf25e6109c52f877d18061dbc2f185d107c644741fb832f0e261c741a18a47014a0a8c6388b1d0e7229241ab8821103622bc4138fcf06fe31b41288686948f1df46068c091616291c31982350e72208440d8795113a152c8b38c0108aa16a45e74c03850e28ac52f877f084e12fc97981370366300c05282a310c211447bad235178216e45bf4c038efe2e34586c235258e0a1c3ae92d1239a2db42728037004611240a9824f0bb63dec1e987771ee9297e21384bf050e4b2451592f3026e297c3b785e30ba24474197871306862c3405282a318e6300c1ab88211046218c3ef84f989f218940e14c03874a4b9a586cc1f182e2c3411a88211046227443e91671c12115460185a917a9297e21384bf050e28ac979813703664b1c52f80a505462184640845117e216e491a4a5f983e305c11a8b93239a1e142728c0f006e008c21e8153049e3ddc22a85b917a9109e25f8287259228ac97981371466109c3b785e30ba24474197871314be1dfc6cbc77d1471297e5338a5f08ae365c524c3a52285109e1438a2b097e4bcc51981370366109c3bf8a3b08ae29226cbd2ef06ad29263bf92c7050e1d7451f91cd16da13940118449087a054c2ed8f8d07a61ddc7c44427a58e0a1c519813703661d745338a5f16da115c52091cd09ca008c224843d02a6176c0c683d31f12109c8714861826e13ec430886710f21f842b48d970a9206342ed4a3394921dfc51952f38f061dec978d21b172602945e182a3846a115c1514d9b831a366c411521b8ef6486a977c5cf10454bb659183a717814b9e8a18c80945728ac970d2ad239a13927e7c6350d9e1a7a515ca2b0bc629fa515c2870eba12fc95b8b6d1f8618cc54c84571446029427d885f115a1a7c3668d14944728ac3bf8a2295332a643bf8a769f872a043bf8ac29ea7029427d4dab9f863f3c7a987f1013636ac1f681a503ca03a426e91130bb6079c89d822d0e2205ac0be92e0a5cb176c971c7090ee1) (ReplayFast.packedGroup 6 0x1dcc3bf8c3717fa293461d8c2708a608d493b4773972e2e8c5ce90d717291a96511852f250e03a439184bf0d8a0fac6d092170bde16943b981ab051e4a0461f832f144a1dfc5cb8b9d0a9e1a92512cc2d186e2c442a78633223e26f2511c7230eba0d0c3a28720943f1b0495684e8943b1c4c3434a1581ce430a506c41907bd27d61a183e693e3152c22a91392362227a4f1c76f0bde27c24efc54d104f152c62247e1826e47723efcc710f0a2f02310c5f522a9070e3c087831769039e07381bd0d861dac0e1862d0d8a1db451e80e909d200dc1578035041e1dca0ebc86725a1070e56681bd01ce1b0c274844b147a14bc8908bbb250e1b140748037055e008c360824f087a3f7425f81c303ae1dfc3be9235176e28e45c586cf046a115c81241d783ae225c3be8ab7144e2a54586845719a241ec15e8f4883871b0c274844b147a14bc89092870d8a00dc01186c1049e10f453f92350d861b144fa82350386303c63a8457203a4094333902283871e145c9845703850a7e95a8c5e83874084310901e81cf06f4073829f0eba1f8441040e7837a039c14f87230386209c3ef8a0c904f1c8c50e87df8b8e273a14fc3cb01cf06f43ae80e70e460a7c4ef85ed1b42208214fc0e70e46070c4ef829f0b8f1d7491841d7910e22b42e340e7837a1f7c0e181bd03ae2eec41385ed0c5a47340734827977613a401b8023087a093c95b89e3142a1dfc3ae92cf147e4b444138bc0942b1d7460f8c8114ce209c50f49e38f061dec3ae92df14822e4c5e1882787da17bc22b82351ac21dc20ebc1c3037a12fc863854d25be3fcc0eb92d1104e22de640877f1781075e3bd87831786209c5c940e781ce026c9748d67004604140eb9067244e02ec385911d23fe0f8244ec06108e5218622b8dd8904f115c523887b0ac9070e3f081c3037a1d741e58acd104347344308a3c838706f40e187dfa55a473497441c393be1f840e189e3026e06f43ae84bf0fbe1dfc3be88210bda209c09b8bc1147e08d444e4821a46a2eec51c8235116e0d6c52483310e8a2bca3efc9df0fc2070c4f181bd0eba06cc25f87df239a4ba401b80350046093c0a988611041209e413862c904304dc91a89f5046a3dec7bc8621177a0ee441049f594821e1452c47df826e431c5dd8c8114ce15342f682350c5a07fc3ef85668fc306f48858a3d065248da0e1c9e3037a1d3c4fa8a15026e431c5dd854d0bda18b40ff856710fe1f840e1809d239a359a50ac7830ef612fc27492ad25e127d63a781b3037a12fc1f5910b147a13a40749237006a112c21e8773051e0b243308dc6904f17b48e68b6d25d2209c6b349f1835644724f1c1bd0eba277c88592b714fe21868e6886093bf06f44e7d1cd1479273638187070d0121961ea92be90c34ba46b385ed0c5a2db4413c02303ad1dce0d587728b8f3f3c55885c715711dce66383e2837f1e0c51a8b9b173a2bb411a868d06620ea470541bd837e2e7c0de86c50d8627340df89df0ee606f40df84bf104e18cc430823510ca029452f84531397485c86185b917b21dfc5bc48658d862ff43bf8b8690c31b14526877f1469209e3608c370efe2e6a3b9c1bd0d8a1b0c4e681bf0d823f7425f8a2515262a7c4e78aa3153a0294319877b15421df454d85b908da2a2c22984fb1e8e217c3b991e689f30a3c4de41bf837a1b0c36284bf139a06fc4fa86c30ed62a1427c882714ae30743bf8b8e904f1b0c360876b182631fc052877b0efa218463e8c6f08a216e45f644f98d8a47ea0dfc1bd0d8a1b0c4e684bf037e209c4e584f9046a115c66889e7113e219427b89f10efe1dec3be89e90b7a278a4f8c9e50b7a284429c85bf13e127969278a1e89f306f436286c3139a1b0427c8a150efe279227cc9cb037e209c0de86c10ed612fc052886108a213e43bf877b1ee927fe447885089f306f43b581bf104e272c25f80a510c2114409b86c117e227fc64085b90b5231cc6298e0910f621fc43187e109f127fe0de86c113f31e0c5e149cb837a1b1436189cd139606fc41381bd0d861b044fc89ff046a279c22a877f0efa288c3bd92d094471b0c5bb85b9171527fe3bf8b8c93f31b0c3608c17046a219c60f89e708aa2f542dc8c0f0f0a2e4a4f3c13725ba459a433c7831725209e0de88270efa1dec3bf86c5147e16f451c4827837a1b1452086c50f0a1e0c52c85bd14cd173e2e7889e837f06f436286c3139a209c25f81bd0ed61db436089e71f8627e422b80a509f6217c43388ad0fc226f41478f8f031a06fc0ff876b0c5a29fa4fcc6c31531279e0de86c5144527363b58dab1f35272632f896384fa1bd240dc33115c646323ccc32d0de90b1e3478ac6837b06f416386ff8b7a430a163c1bd242d0a8e331865f08d636a2143c33106a906f61518287037a0b1c927829f0b7a4b4a1ead22f0de90d6692686f4858f0fb42f384d3034a206c2ed871f07c20c24157837f005243da0dec2a30bce0b1c96384d3050e1d7404d84bf03660d641ea862d03fe1bfc2d387d70b7a061c0bb83cb256e04dc4b181bd0ef62ea44b8854b01d6159c43d88af1f9e2f143728356837b04dc5e68975175603ac2a5856710fe1f8441281bd228e06343cc8afc92c704dc3c1877f18b227142a580eb0ace21fc3f08825037a46340c68b310f33176c1a184110e220e72380cd412285)))) (q (q (ReplayFast.packedGroup 6 0x260204fc37f0e9e0f2c04f8343067a1c2c197837f0c6610843c183bb03ce13e4443854d0c9e28b43ba8aea910f28dc5788b89046a274a27cca7d14d229dc2a687332391079e3ae829f0bde1c2c1f687710776221a04fc37f0e9e0f2c1bf878306fe027c3bd8a40813f0dfc2108b0d03ce0a7c3a785ef07da1dec86392b709f208d4361809f089e11542848b8501ce30348eb4b0d8f061ca41dd83ed161a13e63a7877b218e13e45c94b0d87da0694461836707662e62210c9dd06fd079e1f681a50842079a531c3030831193e319864e90472e2c1b3437f86fe304c41148cf88ae2f4a411c75d053e17bc38583ed0ee20eec1a1833d110e45ac95b8823218e314c11a809f08ae4b42411ca631836319c59688231791221e1a1871f053e17bc1f681a50bbe026c5fe80dd041e47b21bfc887161a0f2c637888706fe2c3414f8c5f07da233c86384f90efe2e42637c887161a430a62fc60d1fd50dfe4438b0d07960dfc629ca3f0efe299a1bfc37f21861b0c3ae90f3218e4adc11a8c0d013e1154627cbf7187f1dfc5c1409f987e027a606c5a3053d2c362d2829e955b303448d4887910e304c55648cf919e31aa556c3ed21862ab486383cb09f24b42556c3ed034a079e60183ed053e17bc0d28a2f0042079c88e87f1006e2c3430784e502e2060c2ef8711073d221e44383cb07da2ab414f85ef0eba313c36183bb21e6108462f80b3218e4adc3bf8971147e2ea43028c6f046a2ab4461910d1ad91086361829f07da06942108029145d313e3ae8a6718b231042a586c321e62b3c11a8c5317ee11546274c6f838e31b6886862c98bf1b0c88480e70a5a359a629c5bb053d10862f783ed034a10841f0911d2266183c87b4c3181be18725e9c45517a5304e2de829e910f0a7c1f685ef110d30369008970977315342a78c24975b00644aa429f853e2eea5c7c115248920a632188288c9f1ccc327437f86fe2e3a442c7471109184e43987ec86ff0fb40d285591fd617a41f08a2f0bbe184c2088029006e13941bf915a971f0fb40d28c02971708ec122803895f3230c0e2836895c71064188830d0d09233e27c8c1e911343fc29f464f86620ea43ca91c50c9e233c1aa86510ea921de1de8e0687771b0c2e3429f87760a7c91a43bb8b5a0eea3bac23508ae334427bcaf9113d0eee2db8877186213dc1f683bb159a485c60687750a9a130c444834309f122263198a7f0eea2b8c3bf8ba515e618144444ae395c62ef2411c457046a2c2c4118af990fa027a43bc33d07da304c57c887715f21dfc19e8c3109ee0fb45c78bac95f30cf41f68c1309ee30c45dc833d07da2be45c54c4f8aca30fe9579166982705441e04b8f87da2be60d28c1289ef16dc27b48878eba2be227bc7850efa30c490b8c3f171e2ecc5c98a89159a290427b8457098618cc11a8b850cae16a44438896971f30fc61887850efa0fb419e8b8e987f0eec618c3ed0eba30fa609c33d077e304a1ddc5ad0775303e0ce885d0c0d28e61a18a391ce5222645a8888975b317c60784f918612b8e62f8a590c662c846278ae315792e661f68c0297172e2c5cc4ae3846a0cc42a7873f15c62c2a5c5cbad09f22e2a622c09b252922d6198873f116930fe2fa8af8971f2e4c5d98bcb09f22e8a57cc6c316d90eee2f481a507da2be4388871f145e447401087f103ce2c3430d8c0301be0eec05f839f02d60792586c5e9034a36ac2ee4af98bd206946d78af90bbd2a56297873925d10b8603982e08df315a495786f8850f08d414344f98986115c04f85c910f6063445784f922392a4e37a827f09792936687849c948b115c04f888ba55e196214fcbbb053e293454a83ed0eba2b3490b8a930bd21dd42a68c0d098616fc586818d21d2222c45785c9089e2e3c9518a44961b0fb45868713181530365c5877f181d0a7e54a9217149a30345dd87850efa2b3414f8b9309ee16fc5c24c378662309e39d8c1d8a96471260bc0df0c352c363608b0c947b14b451e455b8ab61c82609c8c306cd30363ae83ed177617a45494c0b8786450a604c7132285300e88e8df907c12ff620c913a97e314b42724bed88a244aa5ecc22115312f56360928497831b04331453991a21d5227bc54d08a214e4261856509ee218e431887a83cf078c0f38105017d2e7e010803708dd2c3658688c30cbd151e39286390a8d2e5e1248662971f303c2288bea97030eb45764b1d8c7e08f43304b0d8e3a18fc5174af98a5a186a535caa114f20eac535490f8032243a55cc34907bd2ade24a8684955b025c0178a2e954b2a9455a85fb15592a9630085fd15492ac61f083e301320d2254fc09701320f8a54ec5350c290d2e06f861486930d241a580389537025c04a81e695330bfc1574a958be60fb4392875d23512a4e3608b6c95171a1c3418a5f8a66125252bc6c72551293639286c70b8d292621e84e8948f015c05d46a58d8a3682073c0e70b6e1a92522c77f1f9e2eda51cc7f107bd28be88e83e106120aba443c88721c1289e38e83de944b43b43aa4a158c7e08f432f49cb972602945204821874e28ba352c0e7037b16cc5dd40e781ce2e7c4e586a5142a039c0de875d0d86208490b49cba2161a960de8a3d0a5e1a943b9c6c10dd91a960de8a3d142a13a4224844b0a5e4484943843d004600d401b80e70d4a093c2d691cf1396) (q (ReplayFast.packedGroup 6 0x287e3888713025d11ae360846b172d221619287518dc21bca00dc6c1142a1c9400d83f304860ca496692850cc6197c17380990e2a1c74387863d0c76016c6808bb9004e38245fe86f28b930cb4886401b977616cc00d443f8e9209a4545442196622f341d38ace8523040c05f41d7874a29a421041d18c7a118c32e402b830a07a200dc1d7074a1b0450a87251b7e006c95192850c724384894802b049237942378df900622eec2f7901f05660d3420a820f009622144c082910bbe11dc21f81d104fe442a148c6f5074a1054196827f04e202fc7cb81710522073660d92b680372eec36087250b92407c0eb83a5039a29a400d820f0dea1b04392875b1302407c2f78a15065a0c9405f90d7204244a47bc843e8b931b0437a872503ae1b045dd901f1fd6285415981cd00362ab450f8afb0ec60c9413890d708de196c21d87511702083c1e585c918b232145e68bf71b4211fc2168ff897030e942ad8e1517011d4639286c103ae2eec80f8feb039a0c9486b844f218e4adc861877b0ea21e0c2a68b451796331a57dcc67130209fc3e741cd839a11da148c2910efe0f2c57d90c68b931dfc2e48f2298371dec3c183a915f9073639286c1177617bc0eb8421203e3fac00d8aad1b7e0e94196827f04e202fc7cb8f7b027e1d8c0e685a702e21d34696809b0bbe10541d28a1f2206306c1484d378bd234da556c6630cbe18f42374421955a10841d6908494e30eac1d68a7092132424535401b8d82075c1d287250036007c1248b9700b60154144828d06020cb45dd901f1e4900665d687830031442e0ef8f990315440e3bd877f12e543ce3bd8c1a97972f1c31a8bcaa1af198c32e827104fa435a876c39904e2197c874c71d0e1e0e7260dc78312ed075e0de81d69733061c0c2828883af1b040eb86f4963b46943ce41d78d82075c331827d04e20c9432e870f0e3a2e6460d86c103ae2e5c19680bf0cc609f413f83250cba18f45cc8feb163a4a8c5dd8f97027e444c37486ec9f2f083c0ef818b0b4e3e6233dc67b0e412bee57d8b4317223e5c51f50e38306060414541d78d82075c37a402b803600ac237502183be025c87145c98c6a2f120ebcb9917760cb48ce81d7064a44a422786c1076e29a4792846f006218f432f82332042083c2e44f25841e007402f85c983be438c8af41d7865a0c945dd912917321b046df872503ae092432d823d04fe09c42378de5069a1f3c018802b08761c842e486850dc603aa2e4c5a70e99075e196919d064a2eec2278b991fd61b0439292850cbe18bc38a871d0e1e340400e801b00be083c0ef818d21c63c941e590c72186172426181d6a1c717bc075860f0c593fae360863b1bca3faa870c6c1250a18e413490dd04922eba69bcd3701d543763a486869c130d247044b998e4a1b045cc4e098be615547048038847f18fc11f865ea0f7421c83d8682a1af1c743878c1aa0f71b7437282b496eb2dd45e64f7b841e3dea812c63f1f85068601c81a11561156e3a5855a93a732a44e9432385ca0b9c19182b4887f017c0e6846f087e177a7cac6e11f2a1bc2811c6e10d6118363068e00a04304c495b90d921851ee691087b8a03f1d741f68980a03b1b743584ff38e8e4502443c801110d3fae6158e349fbb025c04c911c9f871b0432f4fbba47e1bca7bcc09b1ef128b63ad8c711f71221e34288870fad068e0d18a2c9f7315648fe4ab7910e2ada7bdcf7b0ee13e6e26285dc9f2b0bfc18286b09f1f0bfc1564f8d80c2197262ec04918b93e2611082b29eff0cf41b44f7ba2c207927bcc43d00713dde08981589eeb041c52a4f67a5d6012a7a4c44909c53d1e38d85de9e4b1dec3bf8f2397222ec45c18a8716862f145d0845106661cd42a691c4971f0bd41e38b8e9e430c443744e738a62125a6d0cda114cd2dd65ba83f9166130ae31d86c11b6a1ad41108cd09773444c01c80e518dd209e5dc8827185538260a183ed034204bc0bb81e29bf31b746da4b998eba0fb45cc4c29820e1bd260fc74918e21c82572cae518510a465988c87183e31ac261829095a70fec5694ddf807e01e26ecc8ad0d41371e5a2829317952cbe1fc8293165d36ee690818a9b5f1b041598cd11b6936ae1cf8da982521c826d0cc8705262dd26cdd0d51dbe43726cbc4a709663aa26a0c74b228134ae32f871d06cd334635a86e10559331e19991c4990307443b84c7f867e0d0401c4c71868a31c2534c07101ca29a252ad23f0de1294652c8a550bf62942638c347007131be37486f298cf26043778c5fa2ba012a622c069253530a65a1840515f530868d6839a961b30845864c1b882e0e6a609c161073130360e3812503152ff6360872506160c8415a852f006e46b40258d1308dd2f4e3a5855d068e1c825ccc7710bde2eea5c4c74b22ad02e605c8f66970305941cc4b2d8e3e0e6a56cc3fb07fe2b62586cc230c0a30a2576cb35080a2bb2572c3ff07f62b9257cc12102461c82578c6bf0eb21dc2575c20d01d529f62f485d888bb087422e4a6980de28de20b8398945b15842ed49d38e5e315a4c0c5ef0ee1243e1f68af906cd24368848d6709a2443a484cb810e9e0ea453548878e8e1a0a3bad29306a9193e7dd8e4f09523ee227cc63323e51086484890f075624321bfc1a50bbd027e14f85b3013d0cbe21d849883cf14bc62240198032) (ReplayFast.packedGroup 6 0x1e14391872919422a1a6a4c7030e16455c0b282790315346e6a484291b7132863c18ca09a0b32ec9758e0c99431ca48404b23893e2c8a648cc9108523282591c4b1096612ac6f492ff1be92c3e25484af25ed23a63b38769153623a248dc91b126d1c163b38705098a265e04b80ea926f1d9437a491b932e16ac48d8353126e05dc1b88a631a0a09c468183751ab924de6ee891b06a60e94381870b0e4605dc0c28d1b164609c41cf8937161d2c8e64a8d691a0603ec81481132302056a587d1d10e4a1c8c3938b0116462c3c347813716524b9c4ea4d1b9c1a35c468d8cbb0226056c07d91170f42301470492f7a60237ea975c4a91bf537764cb891b06a60ea41d692eb04fe09e46ee8d70a5d7246c1d492eb1c1a32ec07d90290f3646cc98381771a354bae48d83ad0752265c1a98ddd04e232546b480fb20521e6c8d9930702ee340a6eec3a50e1637745c48ae89bbb1c94381870b0d26455c57a4aa9874e2c0248dc91b0ea638340bb81851a3632ec08980fb20521e6c8d9815b25ee0dc45318ddc92371c8c394899723a2246c3b286ed03ae0434381870902ee169c2cc853325d52a3608981fb02b1265e391872926162aac0bb8185132e383468d8cbb022600fc07d80770f3646cc0ad83ab14f5265e394872315561c945548693151a16ec3c08996a6171c8c98592f1041e4c0a985c3ad1afb1dec5d54d0d87520eb45774d059a0a35f41bb8d0c9a0b0dd41b98d04a6074c0c62653098bae1852983c11302b54c1610c825aa6071e145d443558dfa0d52980cdef25ff018497752fd9b6601f297dc137152d4be639287230e522b0409b8a12a5ef07e47bb52f58e4a1c8c39492ed15814bce07d8e08a5e31c8c39492f094d713c483e4909921229ac58783a717414bc655587230e4e309409b8a00a5df1c9439389a4a3a304c43b387690e461c9c3948a9b23a2263a625c77f18b131263c28c4c98470c94132828a932f1c946248997136a308c34692e718954bae1928aeb042910263b3876908114b9e3b283d50dda1b8c5754c238e4e1ca44fe8aa7026e308a972c7270e522e5453d813713c148260809208a5c34ab427252d7a0863ebc1be908ea59f1c9c1f98d12a59b160c3eb44498892174c9744b7380422dca964c05701854afe12186c90cbd2ee65dc803883af14d40eb52b58a6a14b46a652af8bce1762955c4750b5e11c2104c62304114aa603280f905d6067294dc76b0eda0792148c5e30bde06aa028c051052144f6895854b22794a06202833507913fe63208ff89e0f4a0478381b91f914a563638662a527047c09185daa51717cc2ba4cef876633ba943c6dd1a994a060dd8f06a1b742243359036a19f0be412e4b2d8e222cb2866c66b23fd2cfe5e38b3f080a2bda7e0c5271f81417e0778078a0bb0c2c15a505588a6194a7e6cf1920ba433433790da9e333c6482a866720bd3c663358669219d3c2e78581b9036a3c62785cf0b03763f3278acf151de9250e4a1813712153d867af81b71ed93c567b781b71ec13c1e78a81b51e0d49de2028f16a4eb010403c40a7807a029a926c11b02b1491608d819a8dcf1b9c15486b0a46f466415652318a5a175c91d522f9da2171476652278a5a48ea910c44108e1487621c851f0909484e0d49049803e4122904c2f124110c5e10d82b9062d412601a8470a08f0bac18e5019a03240ec1be9088a0330ddc1ba9048a023404433590190ca2429a808d0110ca2411a900c52b088612728ffcd89090a47f600891fb802e24aa8f9c43d17e147a629486daa3cf136c6ba51dd826e3f128ebc5170a81473e030824e9bc30efc1238c0906ce1db46f04e1b877a386a1b4cc7f007205041b4436d87d20db28e4c24717a946f61b3876d0cbd386e3608247142a43d432f836b0882017c0a0803882a3054470d51b18e36176c2ef844b17e146a63ad85e916d9463629684e2a2d719043414de19bc2450a8b0c4e10bb145760308f789c630bb47184ac796522f141d38ac6a2b710e428f806b012607cc3dd9243032e47c48fb84c923aa064c056515582021502532c06514c9451e01f8115036a03dc0cd8b1d00f14506277804ea2770ddc240513381320c1c075512d8a3e10e4241511f822a07ac0cd422f85620ab411786aea20704946924b5f83f62d7a479c5e511e5435e4cd83ad12b9421607c80788afb1e8403c4551822615442be43e187da0f82496c527043224b2830c6ab09c915ee2a5857aa04f03dc102921300f11e561998794a0430c2c8cc9254980b1464602501d85e241821d1c37707453fe635c901c86ff17a41bf4feb8d822e5a7cbc6ab2555094e1f582529eff03cc813460d8bc618320d1c5e9034508fe364823e9ef70fa47bf425580d20952792c06723791436033928a8a1714343b5850a9e470bbc41891bb136124b6337892d026938560f68f769c1312bc02180789a8730142549117118200540028d429bf3407c14f46438c861252696c3ef04820d9a663c65d142a4782638c1370f11319e1f7877086b3017c23741d7860a364a00dc3590dd90066360801907e2091c1de8d2a80331b043928bbb203e006c0eb80188037006c2fa8bbb1eba1b0437a832d041e31b260dc095013614425fec0970136177a5dccc711a8129c65388afd07522a225c0c161073d2cc61ce8afb84ca105a534c275073d))) (q (ReplayFast.packedGroup 6 0x399c76c852503ee17c40b485ad138e17f42d389b28be3199404d808b06e20e4474282f3124203d476b438582fa21641a1802d0be2130c42d81690e920e141c890dd0c82450c4e0485b90b6216607084190136025c3a483850722437438d85e1228626b22f8c3430872147c0be8665005a17c446484c910b2477c90a8489090a15dc251816906e20e4469f8e80919310e428f8665005a025c42d816911921ff492484850946398c2e28ec890b710e428f8665012e15dc244885122f2232457145f1868610e428f817d0cca00b404b885b0be2127c242885122f223242d581688be300c400e847108e617c478448c986e20e4469f8e5d0b8a3a2242dc4390a3e00c400e84c910b2477c242849f08e63c0c2db89ac8a6f19941a1809b012a00c400e80971c8e387c72b8e530b8a14940fb84390a6e132442c885b23be1f542429239093e128c71b8e4f0ae611ca29bc09b1ca6025470f84f11ca905f63328343013602540458099012e3d5c826817b189a23246af817d1c3e392c72b8e5305ea149421c8e5500d603d429b48c9a09a05ec62680e300623d9c04d8095003a026404b860b1e0623244c98e271d2e25ec262861b0bce16a423a8c491d3125ee04c809b1d2e02547138031003a16e4239897b1d25264e3058f0301360254018801d012e0f1c7108e67132616e42398e6312f7142c763897a9327038c2d6861a9193182c78180e300623d9c012809b003a025c46484c50c361dbc2f385a9156211d4763893e91933c0c04d8031003a026404b85b90bc611cc2ef871f1d8e0f9c49f460b81c644dc30c417da09a05ec62681f90cca01ac04d80950116026404b860b1db238cc7358e9b0a3e0f1c17a88c91096477c8d291e3033203c40dc8e7502fa390a464c09b1db210e428f8031003a121424f84a31d9216dc239460b83f2199404d8031003a026404b85250af2182c7338e97078e0bd44648489090e10c424f8ec508e63c0c2d8859f1325232604d80991d2e0254717852500d6022c42591df23e2478c7d680f31cf209f4750460b8cca025404b88c9109646943058be91c420f1c08d900c8c172324427885d222e15e429281f90132025c72f811b0b8a48ac50784050c152fa633288c923be14940fc806b0116025c17a8be923c603d47344c4d8cca026c04b8eb91cc231347268be91d79313604d8eb9012a38ac018801d189a16e42d884731d8e3ad4285897b89e625ea626c09b1d72025471580e300623d9c00e8097098a186430d85e71e0616a423a8ebb18933b1c278897a97d307cc08d85791192213c88b8158965f2cbc4834ba58efa26ca591c3ff074e3a9258fc099012e0fac1f14b0f930626748da4abb8132025c1f48dda941f026404b8e5f1c963a6c4a2c8c9128a4032474c3c71d6d1f26070838308310d0e474899b01c21f243b68a0f082e283c04b8099223a0d0c5714a0f812e399404c8e95004a00c400e8eb715620f1c4a847c991d2266c65e89c101363b344db87c91eba26744c58a0f1306114c761499b8e82302a474c8e914d20f0c4cd4a69936e1a3c4c1899d236d283e018801d131611d42618f0313592676018801d1eba4aac25e47c9938e26dc3e480e3013600c400e80971366267426286190bce3c0c4c58475131e115c761499d812e399404d8ed1245e18044d6899f0ab217824cdd14301c6038401791d30e8a1ba4137891b9daa19a474148e99376038401783b904de24cc74183c301c23aa420c83731d6d22d61a980991d2a026c7668ed50d3a270494c89b885471b1c15148b38eda4b123d9c70f0e2646f234fcdf70a1d0d3601b8035069910262a784c3116a22cc34f43538132026c649420185ca041c05e413982621c8c3938729074a246c55d8139075a24dc10083531a9224221a9c7271729080649b8abb02720eb41d4891b02621d9c3b48723026e080447490d725ca07a408383530f022e921a9c7670eca31b2100c5a7074a04c46a4878115e504e649b82010e461c9c5d082011576246c391813702722ea41d2813104fe062c13887670e4a1c1c381870b0ed21c8c39387290b4e455c2d5858b0b0e1a1c1a981e905aa01647ed803708e610246a78d0517d1102697a8723170611545918ec71d850d4e39192f9141e27bc50c868f1a9d04e655d8353026e04e4100891b074a04c43b387690f66078c9788c4908111ece1d287230f6635245d447b38e46102458a8f99133510266b48d3d0b4e10244cd81790b0e32546b681f10f65266e1d2818b1a0609e41bb8d5488131c8c3128b1e8403246c09883a5157632845348c9118922c3c1a98d3d083e35741818d6901fe1da43b381e9020e04e48e887231a9226744cd84090a2a346c24f85bb011231340c58c950402188c1c88a651ada355464b82fb1ae5346e391899b0e4a31443b387070e4e1d945ef85c108aa18b46b08c970a5a105c23686af0172027a587ca690ed2246c0988767074a328462481e9020e474439187270eca2c3c6dc899b18da1702648c3a50e461c9c6a48c24989304c46a492f0961f1c8c5874a6999422aec1a9891b0e46346c6ad8a69161f16ac2dd8c4894d30e9409887231b722f7c5348c9109662c3a534c7030e1605e45344db98e061c2c8ab816504ea062a6adcd5b085234f2650cabb074e1c8c58a85a70f0a2c7a55dc7230e52328455585a71576) (q (ReplayFast.packedGroup 6 0x9407180311eae16942dc8494804b028401283b912e5009605083b9236a022c55d80250f9202841dc895107660cec6968905137601d40518353048e27041468d0905260c4c47a82c31eba02944c540a38f9226ec0128075136e1a3c4ce898281431f240458abb014225444a68de112961a3c2df893e8143022c3e4802500ea028c4b980a112d9028e3e4808b004a01d436780a1077a038404587c9005e09bc01280750512091c1a140a181c22aec209802f04de038c04d8099012e0efc144860b048213148a1874323a614dc30e86e91f9a028485c85c5014623f2367c0e101162aec20987c9005e09bc0128075137624cc1df83f905121b3c1208901052626e4404d1d322851f260458f570e030efc826460b8c163dac493460b8c160fe449d46cf812a0264795803d01de026c04c90711ab241ba1a1c9b70d1e2c3a16ec03d0d32417c45587a4858718d404a809905863cbc40486671bb10a661db828c811700947ab83c307720b7482680e10772106414c808b00ea038c00e8099005e025c137828b05120d0c194824f06a61ba405084c50c162cbc4a9460b87f60ffc49144c59fca19ac7ec43438efe26fa045c3c301160ee416ec977053224f4070841701c600bc4a48927228610143a087430a6e09bc30e895f1f6a2582045c77f07860a64045891e8533038404c80971c06106460483e681170f0c07084170772254c032809b012a022c04c894912760fe41d3908b21123eac8348f350956147c21c81f3023603bc01e90ef052a2992125c4ab1ce105f60718f030b62167c30a40a3928e0a4c4d540a1814219a4333902e814341fc3359032804b131401280a3014205f413f8bd482fb1f245ea827d048e0d0c49c891d12e62c8c4e340a18532216401280a304960d4c07180e10dd202840be88b48533009405186c10496026404b87c911920f9c389871d0e01092e04c80970532092c95f82830e3a1c3c1f282dc85330384017826f06a6026413f82830532378455d8939138224144a889bb12922164149897307f2436c7d3837720590a66360865f0e3a1c3c14c82dda2860384209802f04de24e44b9891d12a226ec1d383f921b50a660708099012e10641f342979e1a3c52051c7c9004a0d4c04d80950116026404b82dd10b6238c49c89c112e62324367894912a2182c1fc8e611d2238ac75c8e9f1c9a0a5c149829901e6147c21c81f30236456c0ce919b09861f54051819a8d9f25cc49c8353012a026404b8abb07c62c7c367891d0eda24141d3928504e63a3c71482bb1d39232605089ba90b700941a980e301c20d0c37486c10ddd0286070802506a6038c374802f04de028448d43438d820d0a0bec02506a605f405089b88c17026404b8e9511d23992050c66b01410d0e31c87410d0e4a14139914285bb3d5c1a1860b0efe24ec42d82dd120d216e1fc83531386025404c829321ca3cac8328835057e207c8098b0b048e247a305c3430c16248c070802f1bc2242c1d383c32286254c3a083ff04de436c4a643438c160d0c49e460b8132025c1f383e30e261c743b691430502197a1a1c92705ba0d4c4b788f705260f0c4b780e301c202648a189770e8210141a1896c85bb025404c82dc804b0094262860a90b30384209460b8c163d5a3e4c0e108311c163898e3e8d9f1a1404c809707ce390450e460b81c6038404a8031003a02640178097078602248a181850e261d048e98179030216dc0ef841907ce09bc37484730de609fc30586cf11e226fc4a6927712651b3e3479011125224fc1fc89588c17025404b81df126223bc780894a8a6f026c04b87110a6e3fba2e5c61b0a6f178c2ef44c587723d5a1a1c6e90d9e41d2012c343004a13141dc8a68898b0ee44dd4343804a0d0c050866b137e1dfc4b640a181c200bc13780e30132025c73d8e5d01421ba41c2871d083239fc1f383c7127a248c1ff895281430384017826f01363a1428f80951c4a025c72e80991cf601ac2628e8d0cce26e435986bf0d7a24044c484190a6e02940508d0b1cfd14de04b8e5d022a046c71e81711c910e1604d8099191d05f64a480e1005e09bc07180990d361ba40be8385098a19ac49989bf080a2532262ce7b0d3a3a321c2ce910d3a3b020bec0e1005e09bc04d8eb91ca63a1478c837d12650096070817d004a1d2420c4025804a182c1c2815502fa0d0c07084c50e36166420c83b90c82026c4e389ad1382267c2bc8ed90986262c7ae8ba4898b1a1c0be80e10a6d00960be809b012e216401285e10e221c6c34387c9228646da012c17d10b21d6c07180e1004a036404d8097098a186c382876f0b961d1c070885b0e3a3f7420b485b8d0e1c841c58ae290b3038404d80970bc6177c388871b0d0e14de1348418870b19941a180e301360254018801d070a14dc70f8e530c16170c78188590c36216c727899d08e5216e21c851f094613cc72d848490b33c0c2e1809b1ca610e428f80951c3e00c400e80970aee15642448d75109611d46748e451c9d182e1a180e30062007430c861d0c16166c2d184731d8e260a29bc17d0b0e14da2f8c1b7040d14de071809b005a025c0b4861b0c3a0e442f18f4721b90e160be809b0132025c1c28e5f1d2e392c74d85c510b10e160be809b012a025c29b8859070a38bc71085c51c650e160be88590686026c0168097070a) (ReplayFast.packedGroup 6 0x89c1ed82b50d523ee46a0915e997b468c8d98ca106e20e440ae8ee0994320143e88ef50cca25b42434c9b8a3643ea648c51d1df131b63558c4d8b961872624c69b05692fa61408eee90b701b442d4ba586e20e444298ee08817440c2eb8d4b07da45d2066c08f019a000c771840b204e0f140d981a896fb03b49324b7580ea04341d2818b16ae059477c80ed01be2dac6b78ef5257a12a441d4b6b9df2043477280ed01be3bcc8a58e09095e1e6c3d2884110e61fec29f85c30c3e188c30a8efa952b07bc177889490af12ac242883b9b6649922e8c3911de20e24777830f071e0e5c5ab816100de0dc46628cc3013614bc07580ed02ee3b9441d85d11dd520ee20f81ef01220bd40ce918f107606cc42b840b1dc60f140d445d1861e089c3558a9524aa0abc2e8905c96c3024417a91e296b712047754b5782f2387406480d50a2a05941b88ef90a32145c28e8ef51dee3bfc6b792011de6199433e8e091dd245fc12e4b3f8a0e3eca59dc071198a330c93580771dce00ec10f80430072141c7794b2f919a3bc4823842908320e0c7774b2ba3c62c960f68b1e9647129c77e4b1f82f23b8258bc485162319ac77e4b0f95be3bb4080804100f21e6c8d189771dfe14d42978efb1dee44b42bc8b0782ee3b8257ac0411ab12b960b48ee095c703ec03c4ae18202151256fc4a90d4b061470e45d18ba21a9218cc2b906312b765268ef495a714b4224401780d21eec4958197002e133a534c52b0d0928760489296941f3634771425185f619bc29386cd04a211e4342896b05023bbc0c281791dca3b8407e81ed06ee24824e3c0170269270e08082fb09523f024dcc0251df920562eb91208da7031433491ef0ffa20fc369869d10e23bda369c66905da1b4c40a821d1dd60c244dc825d11570dc420c48158cd20bb412c87fd242a22ac40a89bf9e361a5a4dcc7fd11561dec34b42b18cd20bb44ce8091011e003c7758ee316c209641ed8309056e1ff4158883f13671a6c36a499d85da01a4495883124fe472c10b821d11223b9c15b8eeb0daa0b3470b88130d360f5c51742e58cd226ac17248718cd2034c1768ef910323bd4039852b088621c44d98ef1133a43dc77591ef0ffa21cc41f91550daa13b434d84e4936707f40fa8efb0bae3b8a438c4430a5643e497484ed0d36150464d889110e1267677c88191dea14ac039831305da09444ce8ee303d607cc7728ee1021205d4145499d8cd2034c2eb8efb03f607c47708ee5024a26748bb8eeb23de1ff4439883f0a8a180c36c499d81ba0094575407f9df2199417689ab004a01d41898cc5198601ec28c851d0a363bd477f8efb00e62674772810f192e3bc49528ee10b2601fc3eb49ab8006003c683499d8cca14c4039867d1dd23bf417680250dca03ac77c81091c3a12cc4c48ef7133a4b324c4c0930a2e01ea03fc48d0cca26241b890cf234e01fa4cec48d0a623ff24c9d2651c3926260b4858f024e345a4bdcefd1033206480e82f10202199c253851912f621b445d85450efa1b624bdc667094e22a43c186969033199c25382f10202146440a88111032477c42a88731f3a121c69986d922aa151421784390c021a6c2768ef717e23bea4bbceed05e2146408084a91f823ba477e897704e63bbc4c491bb06320adc4d8897b1de1262642887a31aca3e724bdcfc11dd20c3410f8667111e1a543268d47082e3bcc7bd91ce92ef3bb477e8667095214640808ee7008201e43d187a5111e21cc34b87810a8925ce4b6896f82f238724b6c4ab1df9258628c8ef892bf04d477a43d187a20fcc40940b187e602c40f447df8d8647b20e1c1c30fbd25667838f5a92a72cfc5b783f91655253e5928bc307f22daa4a6c94d15ea101459e494d87fe0fec56f494b967e0ffc1fd8ae0929316242c087208b1b16342c89158928f0b2c146493f95ca2dd249ecaf3080a2cea49dcba113d204dc54349398b2e1c82499c9331f2613cc77c493389ea13bc77b493181f62c1c48f492981de46e2493c05702a5248e02f8152923f13bc8eb42e585f601ea045c08b05c924760f991170faa1fa40ac8cfd0335246e48d86690cd637fa48dcd950cce361248cd0ff0a81245602d92ee9223341425384b31959242e21e8472920f0bdc87e49018dba45aa47ed0e70a1a23de00a848291e30fec1ff8adc91df04ac0d448e9846a2902472c3ff15a5238e5888b5707f22e8a464cb5b162e0fe45d548b58d723e520bec5bd02f910ae2158b8487a70f4c8b1417d82fa17262e48b850f0a2faa2e4c77f08571df45be417d885605f42e4442b8d721bb436e8f71085622d476387c92192129476e47c989521284765442b8f921b3c35c86ed0dbe0f5437a88b51da639c4215817d803a00c41a9817d08e522d635c86ed0dbe1bd414191430e8616f430d485b821603aa42cc5bd0b5a185a3e4c0250b931ae437a86cf0b911d5e76d84ab21a11b3e2de89b48c171b343b943bf9eba0efa262c269051510fe03290ee83270a4c04d80950132025c0528f311e0a130c0c9894e8687245447289111232130c04d8095012e1d5c1a18fd103763c3a1dfc78323810d0e04d8095012e1d5c7b1408b803a00bc04542c38b3610fa012d0f30049022e194824e804b009404591b681471b0c37640a18eb6038c04d80971f3500960718031004a16fc2d684948117)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b849748ee31dee1ba4332867d1dea251430e8efa8fb30ba4013802d00663ba417682f31dda3bac49587d906560aba3eccee905e63bac17c8ef1156e0f6c01a802d004e007c1a4892b05f63bfc0198cc519861aa43ec8efb193615749398595025d326e63685610c391f6677482f31dd60bec77f86ab1dee1a6c17c8ef1156e0f6c77183c505da3bb4016892b004e402c7728ef901aa034408886230b8a40343ec81971126133c26686070872452c58bc5771ade3bd255bcee905f23bc417991ad1dd524ae77482f91de20ba420b82fb1dfe14bc77b85331dea10e429a8efb1df20bcc77582f91de2035408883c507b63b8c80687d323be2c8c58b483f8a5e1a9c8c9460383e2326a2c7c66905f609643fe8873107e180a014c6450d9a00dc0198cc5198600a477081690b1e124c3a3848d22b22ada014c6650052098c774402980521a9410b802f05f624ac04880931dd63bdc17f82210a563b9c42d8e1d04b2469c3cd926a92570bec28e86a5042e24aa014c02f005207ec0f681f91df63b94778853120150ec677e802507621822206c2f51dd505560aa818a876314cc0c78ef485a31e84416879b107207e420f82d1076210341d74c8b8d4a2c966d9807892f3147417e91e2908714cc18289b910b51fe617681851dca03f429981ed00d212e43fc8665092e37dc7b8842f08763bdc77d8ef32322452c421804f1df91fe617680fd03da086412c87f50ff245e4422885d12f23bec28d92290c4628740498eeb1dee1aac3eb91210aee170c30349798a66160c9668e8b092a3bdc779842f22823bf2499c2790d09143677e818f1dcd0ce604883388a17143424141899dfa322c2218ef7012610ec77980310a620614772806d1df2142c49986a50a2e12b47b88b25031219947778979021637ac42d8ccd1dd20ba450e8eea92f325e477c86a500da3bb47918ef10de6020c64b4db985d20bc442d8eec9b6712cc77e4da98f4a365643988d29b0b21cc29f46a581f603fc3524d75894232e2172c2fb05c935ce8cc82b49acb12cc6b24d6d81fa03e4352c6a51dc935a625980fb1acb146c5324d5f80823b9a2f5c5eb0ae935761ba8d5b84ee3bba369c073004a03ac87b830d06063bac7748eed0122087456880f924ae1b4c2598ef88c070bec28a85310a561b6477d8ef91dee12cc07d89890c0615126aac66709564bf42434d4f81f629926a4c5330939346e64b8efa9a1712ac3358d44905f3bf413c83b7031604344178d0784e23b9a42fc1f916c120be70e8301004a01c40c780ea89f70434667418f8a3201042598ae30f4a21cc3d1888f0f3621548d180fb031e3bfc3338f9d0a8a150434a904b257a10c477b84fb0a5a217c77d88ad0c021b4436c82f71379063e28c804109662b8c3d2887301f614d40c78efa8fb7145c21984ca8f2f09e44bd8eec884b199c77e420580d6061477281ed0a3203fc6858ee906ea107c68d87970f96470c212882f0fce2d841d883af040a1034047819d05de341a206c1c10fb6481469d877b08191e5e0c28ee503da01ac0ae81570af200348788efb033a025c17782fd1dda3bfc08587969a37061477280ff03da1fa4312820a9a170dd410c82f904ae1fe490a911723c600340ab4d0784f23bb24ffc27b1ddd205e4ff86968747162c7708d0b1df607ec2bb807302ba1f2c8bc88171dd244ec1d18eeb1dda02646f848178b163b846858efb03f615dc0ae91170f42331466185810b12456468d8eff0cfa341c7f68eed102e03e477892650716127c68784969a3707ec0ae91170f4201cc2948d491dda3bf4012900b1a363bc26a4c0f905e2471c00180769a7b09c4773804100fa3bf4699c49f0962125c21d8ef29a37205c6838eec9a17160c7fe4d07821a3bf40128dea902f07e4177841d030a387407c881695a3009433586691dea2b4477f4d03860e3bac04883011dda0c3c77f806705d203a4080851d0f76490c41f91a50daa1b6434e87791dee3bec30e85c30bae3b8c8788cfd878e067a1d0ceff0a3a040433282e901d215dc24683a11dc2019c0fc825f1dd20c1c775919711221b643bc8cf484bf07e4033837d0922478c90592150026097a248c00d001e497a1d0c491074133d62c18efa98ef07b40f78b2f9dc20e44778431985d60c62572c39102d2049c6d4458da2fe01e2114c10b1c3a01040868ee51df203b406e81ed15ca3ba411485170a32163477b8ef504de48041b8857700ee46040ae422981da042c70e8ef9021a3b945728ee903da010404880df01ba33146618b2f1dea08a4137837100ee23743cd82f523663bc40ae838b072615dc5264b2f821a3b940858e1d1df203b406f84a91a8615e493a85771df62c3e3d2822b90e631dc30d422981da042c70e8ef9021a3b945728ee9045208ac01b80df198a330c4a4849c8b1b331466185170a32146c77b8ef51df616349004ae5812207b41798cf511ba1a241b8851d1de226be5398efe85730bac15c89af23a9264e2bb857915c905ce0fd81f11dc23b940b98b0f1c39056e1868cc5198600cc095815b0e4235043a3826e82b7044401a8033012e15dc1868071198a330c33a826f06e233f4775815b0f961f3488b91bb24921e844c98ef51b9a325c91f80ed065a1a9c7768ef7165e44b47728adf225d264e04b8533092e03ac24f808701da264a67ec38b061a) (ReplayFast.packedGroup 6 0x1fd42e18ef723e24ba434d82a08b2b0abc35486ab0e421d1c2e5859488bb25143ea82131266049477181f507ee0bf47748129024e044401a80331272165c22e8ef715ca0abc8878eeb0b8633f222ec0350426165c5588ef512660494771808f018e07d417e8ee900d2049c09489390f76065c21c86e900d23314661869b099e170c2ca87210d5211722cac5950c39165e1098933024a3b8c04780c703ea0bf47748069006a049c09489390f76065c4a287d507ee04440198cc519863bec5918ef70b8a40341e38eeb055e1aa434d8721099e10e477a85971a912c8e7718ae515eb4ba427285e70bb52b96034869b0d56117622e8eea927333146618ae51df614942908ef51dee20fe6a4883f12712b965588ab792c23bd2558c5931a9125161098933024a3b8c0fa82fd1dd201a40478129024e031c6628cc3033a251477d8ef90a32145c77a8ef70b26345c90049458a363be2109c93304251e3e34d82af1dd51b6e0bb8ee484273bfc0928ee303ea0bf47748069011e031c10986db23c6477c3c785770b163bd433791fb09111e3e0928ee3011e031c0fa82fd1dd201a436d88311122251477d878f12db19a477e478f8ef2031c8f4869b0f1d251617e8ee9024a3b8c04781f50db600d467689419dea19bc0bd87bd1ddd1b6e09381250a52149c2918efb1dea3bdc892920084273bfc17e8ee900d2049433289410e1e1d1c3c78c910d36199477f8ee303ea0fdc04780c7006a007c01380331062067444887d50fd21b6c3bc8efb042614b495a86b70eda1afc55882ac842707d40888027005a03ac30e861b0b86187c109819f1dca0fec105478f824a3b8c0fa83f705fa3ba409380c700661e3a4a0c6651dfe049477181f507ee0bf47748129024e031c0198cc519861c84320878f855e3bac212cc9114390abe15a9253055d103629387971c3a12a4212878e85fb0584094812700663314661826f05fa3bd41c1c6770cfe1c8217eccc3198a04a4093803304de19d477f81251dc6031c23c82fd081a3874499838303ee3bec2968ef71df225044bb49338d4a3be23ecc4cf078a31221c1ccc3198a19d42068e1d1dfe149c332808f0705103677f852700d611e40478185126609ec7728eed1dde07ac21480fd106246ec90342fd998633140948127006609bc33a8eff05fa38743cb8ef885fb00b401380eb01da330c6628129024e00cc13786751dfe149c33281251dc6023c06382fd070725b43c742fd805a009c07581eb1dca44bc6c98976818f0ba420682fd1dfe00cc3ec80c70dba09ba0aac27702a9031e1a3837105fa3bfc1c18ef5081a1a6c3ec80d501a2031c0888035003e009c0168033198a330c4a28eed05d60bbc7758ef10d521aac1c883930e423bdc7708555025a10e47718ab71c3a09d471a8ba50f8a022467484730996452c77c4ab782ae445c3d08a2b92da49924a2c27104f23b9c70e83b11df10bf61c18ef50fb2035406382f11dda0bf477b843904f2387477e866710ad250677a826f04e219944998ee71c3a2bd477e42fd85fa3bc41748419081a0bdc77586ad05e23bb417e8ef10fb2031c6628cc306e20d1c1c883930e423b840968ee304e209e47738e1d008225021c1c40d0fb2331466183831dee0e8c77f82fd128a3bc21d1c03500663fb433e86a7068e0e8a4a2c02d05d2009c1c18ef70a5603ac20687d9006a007c0198cc519860bdc1788db91dd63bb4356900b128a09bc33f8277064e0ab49398ae5031525161c18ef70a56103417b8eeb0d5a1f646628cc3068e0e4c6a0826914990e0e3ec80d1018e04444a28371068e28ac778839107063b8455b8eff05ee0bc47758eed22e23b9c13c8e1d130f01044c38156956f3b8401a867d1a9215740ad812e94570d1c20687d9006a331466182fd05ea3bfc775867d0d520e8e6a08d4887070f144a283710fb2034408883911dc20e0c70e81570f8a46941d185330a623bfc77d82f7201a3bac1ed8ee287471f641748035004e00b40758db9010e3bfc33e849687073be406889450fb20e44770837102220e0c7778157222e1e8403a8f7b097e0ba401a8027005a28ac77f85330cfa03ac6a48d3d0746043a515c40d003e00cc36682f71b6a3bac1538c8b049e357a4a2c4bf081a1f641748035003e009c0168033198a330c1378fed0c82353433f8eff1b6a1adc35e86bf1dfa0bc41568eed069209c413c87211df23b9c70e85550966010449884751de510363ec82e90222009c016840d1dfe0bf417b82f11de23bac77690870fe20f6c1e282c91dc63b9c19382791dfa03ac70e80411df212cc0c78ae31dea1e6c298852b032224ae77d900d1ded19ee4a2815e881b1f641748111006619ec29985350a5e3be477a8efb1dee24ac137837116461034770857916be251688c912c881b00cc3ec82e9125609bc6628cc3024a04a41cb83911de24084206492b8cf614cc77a852f1dee10e429a8efb1df21f6406a8111006a007c013802d198a330c3328efd094e121442591a512560f141a4900d0cea04b4771492b8cf619942978ef70a6a3bec2998ef50fb20ba40888033056a3bac17a8ef1083649041b88d571dc119ee1748027005a00cc075867b056a3bac1758a2a8cf700b417480270fb200d400f8cc519860d2449586e90ceb19d433d492b806a0f143ec82e9022204a42b0812d0aba)) (q (ReplayFast.packedGroup 6 0x444013802d01d6216c076810d1df2387477281ed02ae3c9488b80030f422c92157c02d004e03ac00b8ee1006a331466181fb03da07cc77d8ee51dc6175409583830b061272109c0171aba3b820afd1c3242a057c5938d3e82eb14c42958efb0b8a3bda094cd511df901ee1be8256802f031c0888035198a330c092812702523b8c0478017042601ec77f830506220c2c1878eed1de23bac7748d6d078e01a415781751dea2ac477d883f1dee4034290919e82eb005c03d8eff061e3ba40ba830b1dd608740638b1104b105d600b807b1dfe0c3c7748069024a3b8c1888ef106163bac1e3821d060a3bb46b6821301d2023c0638111006a1fd490a91f1234a478c150819f0a3e1a6c0ba42af802e01ec77f830f1dd20c2c775821d060a3bb46b683111de203a40928ee30252049c0638cc51986199468b8ef50b2e0de412c407b802e01ec77682ff06023bac77482af0fea0c5c33291ee862f0abc3fa801700f63bb41808ee905fe3bac10e895f002e01ec77683011dd2049477183031de20bfc77583c7024e0f9c0748035093a449477d8efd0ef219a45b742af824a3b8c00b807b1dda0c0c77882ff1dd60f1c1808ee9043a084c07480c7022200d48f891a50542067c34d869d02eb170c9748ef680f705d477a807b1dd2005c074803504ce162c24e417580f63ba41578e1d00ca04947718017061a3bc46b68213011e031c293883123760c5c211841d1dca05d477743179ada481a157c1251dc6005c03d8ee9061a3bc41838eeb078e3bc40c28ee5084635b418b82751dcd01ee6b68213002e0494771808f018e01ec77d8529055e38744b68d6d24fe28747738eeb06123bc43de8be884a335b4337927f04a23b9a157c21300d20494771808f018e20c48bc82af1dea04d417ec007235d0abe1098069024a3b8c04780c723c6484400b80e9006a058c932849f092901ee64880691ada084c0928ee3011e031c41891bb055e3bc403d8e1d030a2334772407b84260494771808f018e005c07480351282164c24e84950cca127c03d42af9ada0ac477e4213824a3b8c0f586da832b1b4c77e4017824a3b8c01a8027005a0bf4774821301d603b40ca8eff055e3bdc2678ef50b2a3b9427d8eed002e07dc77d8593092a127c4388efc802f00b4013821301d61654772912f032a3bfc27d8eed0a3a03b400b8ef105fa3ba40928ee3011e172c4ce4595832a3bfc64885948b97133c77a82af1dee19942c592008b2b049477181eb05fa3ba40ca8eff12da0bf47748069024a3b8c04780c7005a009c10980eb01da20c4448819d0faa0abc77b81951dfe005c7788111006a24841b8841b078a067c2e189b325d1133e0ca8eff005a009c10980eb01da0bf477481251dc6031c3378527099e3b940f58594899f03b40c2912f07ef2b7c7e08e1c855f065477f8523005a009c10980eb01da005c77882fd1dd201a40928ee3011e049c0638111055e3bd41fb8167224a106c77d83c503ee467c80643f7855e3bd40ca8eff0a4612fc0168027042603ac07680171de20bf477481251dc604a40638111006a127433284cf189a3bea157c1951dfe0bf4774866f0b9506560168027042603ac07680171de20bf47748069024a3b8c0478129024e031c01a8cc519861d1c34d878f1dee1f6415789390e421aa420c8eeb06e2059c10e84810fea48548f88ce923c60a840ca83f6855f005c1578ef08fb3330c66281270252005c77887470f1e3bdc3328d170b963bd23c7c6a7055e1c823a3c02d004e084c07580ed002e3bc417e8ee90252049c0638035198a330c79086651a2e3bd477e85cb1dee13942768a731df20dc428c84a70a822b2c12e45cb805a009c10980eb01da0bf477481251dc6031c28f859503d63b940c2912f15be1e4c70e459592e647fa267c069011e07dc490819d06e21f5420d845d878a40321fbc69b0c82133c6a484391de90abe1ca841884270bf4774893304263bac28a80171de2049477182af1dea14c429585331df63bdc77f81f70d3a2ce2157cef905fa3ba449982131dd6145400b8ef100d20494771808f018e04441578eff0a6a14bc77d8ef703ee067441887d522f240344ec8480855f087428a81251dc6031c09a866f0ffa287492481f707ee3bec21c852d1ded084e28a82fd1dd2049477180c7042607dc0f58efb1dca14d429881851dfe3bd477c8e1d0cde2b7c3c942138a2a0bf47748069024a3b8c04780c7033a20c48f187bb0faa45e48ef819704263bfc157852b1dea3be433789c707ef22f44b742af824a3b8c04780c70a2a0bf47748069033a1f543dd819704263bfc8f191df022200cc77b82af056a0f148068efb0a623bd4337843912e61212157cef71dfe145404780c700d21eec0cb883111221a6c6da82af0b8a3bec2988cff1de90abe28a8035003e133c2668439086613b477a8ef3096a11c2109c515022200cc29985350a5e3bd477d8ef70b8a403421c87d8802f0bf47748069024a3b8c0478127018e044401983f703ea084c49989450faa005c28a85330a6a14bc3dd8ef51df63bdc0cb85c5201a10e41e3878f099d005e4a287d5042624cc0928ee303ea0fdc17e8ee9011e04a409380c700663314661845d0cca345c77a85971dd60abc2ca869b0d563bec77b85250b8a005a2cbc1f5018e044401a821d078e28748f7819f0a3e) (q (ReplayFast.packedGroup 6 0x24417e400982be3bec0648ee3025a04ac00b8ee1018e0444013802d0066331466189330012084c77f8675025e14d413780eb06e2482c0fc8ef102b630c40d384168427002477c8933018a3bd400b8ee1042638746a18ee5042638740628ef5004e00b44bb82710a1a364a004cef912660324771812d0256005c77080c7022200cc6628cc3001238740c28ee503da084c77f8675025e09bc1b88f24842703143cb8ef48013031477a80171dc215dc77c815f1df624cc0648ee3018e04440198213001207b4772862904a23bdc2068eff1df2031477a80170066106c137882f12ed106e0628ef5087224cc33288571df9103629a8ffc84a314b49844213818a3bd4254815f1df6032477180350126000c77b80790a5a175c27187a50c2a13b4439861f0a7d00260338f250f762d641b89249001209bc33288bc82bf0324771812d0256031477a80171dc200cc6628cc30af20944774815f061a084c1b8826f0cea3bfc2068d6d1dda09c413c8ee71dfa38740208d54881b0324771815f04260dc46c68eeb0122005c77081fb018a3bd42bc82fd818e0444873421384a23ba40af830d002e3b840fd80c51dea15e40648ee3025a04ac0638111006633146618b5f0f9a4924499920b0122024c0088eeb1dee12241ed8665210e09bc35683930e41057e4998ef10426031477a8111002e3b840af8b5f0f9a49248e182511dd207ec2bc80c91dc604ac03380c70066482c5b080111dd612241838665025e09bc77f8dcb0ef22682109c15f018a3bd408880171dc22d7c3e6924904a23ba40fd8579018e09dc17e8eed090635b4008920a82bf094477480171dc207ec0628ef50af2031c1b8821306ea3bb47778d6d04f609cc17e8e1d1dce010403c87a502be2994924866522210bf613d8efd09563872128c93304a104be0648ee3006a00cc04880931dd604bc77b42af8d564172128c0171dc207ec0628ef50af2031c09acb11025104be29786ab056a069c97441299b1247f424440c982523bfc0648ee9002e3b840f9808f018a3bd4063811112663be428c8f2506e20aba094c933018a3bd429380c91dd2005c77081f3011e019c063883122f204a47768251026a0bf470e4129802e3b840648ee902520ddc77780c51dea149c0f980c7011e019c41891790cde09f49288ee68253031477a8527002e3b840f980c7011e0324774866f1241032649980c91dfe023c00b8ee103e6031c0628ef5081a3be2064c08f002e3b840f980c700ce0324094819d222e0444019830f04de0dc40ab4129818a2ada064cef904d2032449980171dc207cc04780c51dea031c20689ae81933bf477880c51dea258400b89330cca3b840f9808f00ce031c088819d222e055c00b8ee103e6023c0628ef5018e0dd4777827b25123872062c0171dc2019c0638cc5198603240948665025e0314774867d1dfe1124771808f03e624cc41891bb1122106c77882131dda481c1ff86d88837005c7708067025e330c6628129018a3ba42248ee303e6031c04789331062224492191a50cfa3bfc133867f0cee19940648371022200d400f8027005a00cc20d83c5069249cc1c18561033e1b540ba869b224218744954449825604b41c140c588923874094866501920dc400b8ee1006a0df424e8ef1018a07ec0f98efb1dc614c46c68eeb23de469c3cd9265093e2ffa24ec0171dc203241be8ef1018e04a4332812f11560c0c1848eed1dd635b450e44498192005c7708449002e3b840c28ee503da04bc09480c906e2019c0638ef90d4a1274774867d04f609d413c8eff1dde3b9c776842906724824267ceeb011e283a24ec129025e005c77081851dca07b477c86a50cca03246628cc306ee3bbc14182811dda3b9c77e927f0562023c77f8ee30cf219cc8a244499de20df41ba89ff1dd10e8e77c851b1df504be28a80c906e2005c7708ef90a2e147477b8eff025e3ba4157c37d14e63bc2094cef9006a04a424e82af19e90de602186a51262150477b84ed24310abe35280350252125c00b8ee103f6146c15784b91c390abe01a8129092e127c24e8577002e3b84063811102b2439c88b80030af908ae1ed8eea82bf031c3e88eeb01222992094c0171dc2031c08885150a6214ac77d8ef71df207ec04986a521ce3be435280171dc2019c28a85311df607ec063852b1dee024c44a879b006a15dc24c84b509723bcc7048e1c819303242988efb002e3b8428a81fb1df21a9408880c70a563bdc0498f2481933be401a80c9092a33d435280350192125c33284950aba15dc00b8ee1018e04446628cc303f6146c905808f09223b8c774812b0705032611591170f4212e470e80c91dd2057c77684b502523bca097c01700663314661851d0a363bfc77d8fed07460d1c40a8449025d057e0168608819312e470e822b222e1e843e59179093e031c1bc82af1dda03240af42af893e031c157807886f34214157c00704ad08ae24f80171dc200d46628cc306f23bc426780c501a607ec0f681f31df63b947718185025604b470e82af1dd2160c24e822b1a2e44bc0cac1951dfd08ae0638035093a199412e822b0ff90abe18682ae899f005c770811102ad0de600b8ee1022207e40ab4317935624820afc0171dc2019c0638111006a0c5c180830305fe3ba47788eeb03f202440af893323c50c5e00b8ee1018e) (ReplayFast.packedGroup 6 0x3b8212dc043025100a60148eec825f12a4571402980523bf2094c4af126100a60368e1d004a00a4332812900520094334866b1dfe3bd418282e0805300a40368e1d00e63bd4255812f12fe063e2dd89b4825f01b470e802900e63bd425580711dd201bc4998705025e0dc43a4839f04fa3b9c98280410b1904be014812f01ca1062097c06d1c3a01c4774806f12663b844758ef08053096c77f802500da387409780291dd21a1413a8ccd01d63bac4998303012247bc7789215234e1e6c932806d1c3a12c47798e8b1922416c77d4029825e096c77f80251bd600a477a818f1a0d00a628a80090a6214ac247848b1df23bec77b827b0076444c135802884f7024c0368e1d06023be425986a500ca33146618ae312621e8c3d292111de6223c439869511a615043268ee509da11b42b6838302ee3b840fd8a6512f20bdc7788eeb07160f5c209412f804a01b470e827b02533ba4094830104e23b9c0c78ef5025e3be20c7c06d1c3a063c77c427b84b63bfc0368e1d05f609d46668eeb126647bc8d3879b04f63bd4293825e84f701b470e8d3300da387403c80431de610ec25a849684eb0bec0368e1d0a2a24cc12f8ef50a6214ac77c8efb1dee12cc4c4858f03ee07f410e8ee31de23bac1ed917104323b9a12fc4ab0f25096e012806d1c3a0c1477c80eb0d4a1454299852f0a6a3bd477b8efb257a024c42891df22f235640208ee704e23ba40368e1d20b6342c4558ef0840b00e421d84431de63bdc0c4c4ad123d033e17891e280db24cc0678eed04fe3b9c13c8ee90432042c77e8025030a3b9403680090312216c28a820501a20bec17c82f31df23bfc7788eeb10860bf429a8ad11dea3bdc77d84a70872188c242884f10a221748bc825b06e2264c30385c5141d081677e8025019e3bb40c4885b0a2a09e477481851dca081477f88430a6a3be477a8efb094e19ac0f891fe840b3bf401280cf1dda062442d851504f23ba4034827f1dce0614772866924a248545958efd1dd219a4366809312d629a477b4189819e3bb413c8ee91dfa061477282e9060a0c0c17f8eff1de23bac33481ef0849033e77c8d6d1dfa00940c28ee500da033c774827b04ea3bbc773842902f23b840f681891dea2064102825f1dfe3bc431180831a3506266b681851dca062410587e70fd6470c8dd9047119a0c7c9038eeb1de20adc77f8227100a385c5d28ee283130614772862303123bea12fc4a70a32082c3098ae0819f2c7c1768d6d1dfa061477281ed019e3bd428c84a72199033e0c28ee503da0bb40348efd1ada033c25c825f106246ec18e88cd08523bc477782b105023bfc3fc8ee684bf145c28d8ef7259a3bea067c0931dee023c77180911dd6033c0c28ee503da0bb46b684b90fae37dc2bb86650922097c1b88d8d1de1062625c818885fb14bc182885a85a33b940f881eb1df63b8c296840b261108a628c84a115b5084e0f88ee482e70c4c77f85351df601ac3528515043e089c7738eeb05d605cc19c41978a661bca09ac4b30269057e0fd81fd165d04d6032809305e214549258a65229600ec21d9112825f04b477d86a5198a330c1388ee7008204bc2958ef71dfa12cc03c89310f363bcc8d9843b096a12642bb858b0b021624770915903f609bc1b8815c825f26e4094412d9d1636cc2c18ef32402010c4988ef6825337ac064c2711dce01040868ee51df203b400480c90fa23bac03b8efd04521e942598ee110e6234c6908efa81933bf477c810d1dca09dc7778c7706e209c4773806501da002425992650f36484441c80c91dc20e44778841f019a25e41d88efe819303b477c84b304e23b9c932879b2366043477282771dde0dc4020822910a63bac77182d1044e3bc41938e1680ff0bb46b6866513123bdc03f8efc818f18ec33040c58d7e0b9a013c07122663bac3d191bb0f362154032802501d637ac187830d1dda3bfc7788d6d0a4635fc9038401120d005e3448ee88013031477a89611df224cc06480091dd2031477a80171dc2031c0138ee503da04d2013c0c51dea00247748adf005a009c0948eff02be3bec0eb8eed030a38745888e3082533be40628ef500123ba433789330192005c77080c7025207b4772818507ed032649980c51dea005c770857700123ba40af8efb018e03240f68ee5030a103470e8eff1df22b7c7e040c980123ba40968371025e3bc40628ef5032e002477480c91dc6031c50e8d8d1dd5065e1b8866f135d04b60628ef50aee00240968ee8825f031477a80171dc215dc0048ee906fa04b609681971dfe04bc58880c7001224847744197825a002477480c51dea031c337892102be3bec0648ee3004e00b40498ef70a5a175c61880ea825b057c77d80c91dc603a409680931dee056e2eb861c825b002477480171dc2019c06391e3242a04b477f830b16b504b60628ef5018e19bc12e400982be3bec00483071dd60c3c77f8091018e0c047768d6d002e3b84033830d1de207e43dd819702b622543f180e9022204b4772842321ce07e42bb86150c3e082a0adc0c91dc6031477a85c30bae232c77b412d80120c1c7758091018e0c047768d6d002e3b84033830d1de207e43dd8197061e3bfc074815f1df6032477180c51dea04b42bb862904a2185477b85c3119504b600483011dda35b400b8ee1061a3bc40fc83071dd6)))) (q (q (ReplayFast.packedGroup 6 0x1b470e80271dc23bc40fc80170052009c7708ef103f201b470e8065002603b400788950f3601ec779807f0076010477380cd843e004c06e80db01b201b470e800904de199401c8f7908763bdc77a88df1df901fe0138ee11de207e40368e1d00ca004c076800f235d01ee0368e1d00860332007cef1004e3b84001800d001e01fc77380cd0f3646cc8d3807b1dd209cc6988eee819b004c076806d00ee387203fc0131de201fc772912f00da387400180ed1dfa12cc6cc807880ff01b470e808f1dc6024c77b800d0006009c77081f9002603b400484231a4e49ac0d9879b0f4206a4692883923661fa41e28efb1182082c300840e8053009c7708ef103f2004c07680db00da3874004837100fe3ba40148091012600347758ef7044e0334779915d130e3b9a094c62904a10336014800d00060dc40138ee103f2004c076806d1c3a3be425791a100f100a60138ee103f201b470e83710052471c77640c9843e2cfa014c029002501fe0138ee11de207e400980ed00da1a2470e402980da387413480c8804f009c0148ee8804f009c0ba807f23463be4013857700da387425485191622121a014c02900da38741388ee70082004c0368e1d005203243328ef9004e15dc825817480ff1e6c0098ef9004e03b40368e1d0b163bd425492648053009c0ba80cd0f363bb40148ee905da009c2bb8b110b0e01fc77d40cd80da387400980ed145500a60138175002603b40368e1d00521e6c515402982f6468c01381651dda15dc0368e1d00523bec29280cd05e20bac77f8ca11dd50336036801301ba01fc332894680ff14948d1801301da01b470e8065090e12242548011225e084c44a402980123482013c01301da03640368e1d001205a40148eed004e3ba41c88389072e0e3c7788eef05de10743cf8b3a804f009c77a8b1100523bb4176806d1c3a009c77a800902d22d5c00980ed02e500a60138ef5001205a45ab8371002603b40368e1d1df212a40148ef107223ba4932879b234e2c446a24029804e3bd4004816916ae0dc40148ee91622004c076806d1c3a0be40868ee503de3be425483168053004c0868ee503de009c77a806d1c3a3be4254800902d20dc40768065071203247778665083e2dd477b8b7d0ba21e6c9088eff107203344bc4027801205a45ab8371002603b406f806d1c3a01940bb8d6f02f63b947798eef1df2043c2578e0916d61e6c9088ef71072469c90082d10cca009c778841f219e033477489790ba23bfa013c00900da38740b48b570026037c6b78177021e2dac77b8efd240219941688ef301da3be4704879b234e12bc1b88391071a3ba4240930505ca3bac7738eff22e20b3435583db180d004e0af8ef50026009c2988efb03e207ec5838ee4804f057c77a806d1c3a004c0138ee103f23bc403f81f31dc6025c03981fb1df6325c0ca4027840a3be40af8ef50052009c77482ed00da3874004816906e2097c3cd91a704ae0974003866524022d1c77b81291de5097e1028ef902be3bd40368e1d005235b497992651de6127c10ec43b09290816009815f1dea081477081fb19e908160af81758b163bd2009cef900fe057c77a8029004e3ba4176806d1c3a35b40098ef3008612bc53289ab0126199477b8df70b564802009c21d1dd6026477c807f02be3bd40398029004e3ba4176806d1c3a35b4032843b0026478c0498ef70a5643dc0758ef106163bfc0ba8665074226ac24f87d682eb009c774896d12d5004e10e8eeb01323be40af8ef500e600a41028013092e43dc07584951de20c2c1d04013a42a01b470e8065005235b403f80271dd20bb40af8ef50a563bdc0499243234a03a410e8eeb04be3bc420c91ad06e20f141ed82571dc6004c0ba819e84bf00a40138ee905da35b40368e1d00ca057c77a852b1dee14c477d9191102226c44668eef030e3b9210ecef900fe057c77a8029004e3ba4176806d1c3a35b40328091043a28748cb91e30cca201c448921125e63bcc21d82051bee491c24b8ef71dfe03a434e920905421b5c1fd8b391de108160368e1d1df248449798ef302be12d477a419783da3b9203fc3a302be3bd474585831de63be40368e1d01a6057c77a8029004e3ba428b84af1dee01fc900417384be3bf20afcef90052009c77482ed00da38746b684a90a322c443c941358b9a06aa013c029062601b470e8135061e3bfc77c802712ee3bd2013c173026a00a477c83071dd635b40368e1d1dfa12cc0af82671dce37dc0134173826a0c3c77f80291df214741838eeb01220c3477882e901c201c46b6806d1c3a002424f815f1dce087c4bd8ef51dfa05cc77d812d0cca123413681691dc207e4681417380da3874032800903fa359444a803b10d208120afc04100f21e8c8dd8318804f087c014806d1c3a04d41838eeb061e3bfc17480e901c201c40048ef70d3a009c6a88ef300c200e421d84411dea1adc255866704ce2fca09acef900e200a46b6831300da38740328efd004a12cc0758515026a065c77a88191dfe05cc29a852f04de3bec77b837102be024c1318ee107120e447778f231de1098e2bc867b225a001492487a5025d04d60368e1d1dfa00a46b6800904ea3bd433e85310a56124c77f8efb1dee09a4131816904d604d213ac66500da387425980291ada206477f852f1dee20ec95e426b83f6) (ReplayFast.packedGroup 6 0x17946d2444b838a097a224c6bb19ad10a635c928683430fb40d04425868e36aa210c6b919a1107e08f8c0c883b0cf4487441b8bc6278a207d2b325d910363ad8fb888171cb44e9440197b62f9c3008be287ef4a847bb43d18fae143a1e4c1051ad504ce0828132878f01748a640f181e217c21dac5a11bd90ec60f9924c814f0aec05343a380b610f427f8470826b047c0e781348743175c887439386161aac69c438b8e2238b21abc6c10dc6122c1ab4389a4f6425a1c3c70f0e3a1c5412b43218c621a3419043818e824964139928486430c84895437d864245a21bcc7d709d50db610791f886ab4384951430f861e0a2a19cc7271c090c9e2f6862c86433d6443d431f85f61f441ef431d94e2108218cc377244a46144974317974604dc4f5430d9a6e137c075430787da46a217ec46524e10bee186826e818f1aec06342ed8a321502172c235113220741aa865480db01b438d91e685c31ea464742d18a32350a14dc1ed040d079618882d103ca105c0d28d830a6a0a6a0f2ce3b03c90b462f485ef1b050b3619987748573119494a42b18d1a382a150cd0f09290a060198037173e0a8c239427b80be329a13ac13721b109b61fc8405170909ae2909122825f04bc28c926c8247048c95842678d423f1c1e4426386423c841ef425f823e06aa12ec057017909662db8bba84af343c24c425595b22bba115c52f2479089e01b82ad05660c2c23d42258c9201b210fc6c50fbd086e22584e884331b0c87542138d7238d40308cd6840b1d6466c4197998e28546d391e1172d06563708cb682f7115c32941758dba028a0b9c33b076a052c1b5416586760ed46db415f87e6078a0aec33b076a2e220aad08f20d60f1c7f0412d8e9e431a06dc3ef048233ba069c09b00e20c3c96a40cf813614b407540cd9886180462d40cb8e4a498a064c6b91b6a488435740c5826e3d542b540b98eb6179c058c72918cd01fe149928080f7063469d40778d7e0a9c35a406d89b6337201dc3ed0eba1c9c68940298d9602e2013c71d0e1e0e6a00bc51b03fa2252009c0fd019d003607f8cea8013016c7bc4005800a3ba40138ee100da00240aa806d00120032007c3db22ee385c8af85e901610016002801301ba0be41798ef11dd6003c77183db082d003e0138ee1001e3bbc0098ef900da38740768ca3222e1e846d99264801f001417c8ef105f63bfc53980051dfa009c770806d1c3a004c076800f1dce49ac3cd91a723660be477880d501a2037c6628cc306e20e1c1c0815d260a342c2bb866515b9003e00282ed04fa3bb2004c0050026043477682ef1de20bac77582f11dfe0bb477480d501a2009c770806d1c3a002477a800f0f3632f42bb8579081a3bea007c013225e01b470e810d1dda002477a84a916f9002600282ef1de20bac77582f11dfe0bb477480d501a2004c07680df01b201b470e8009198a330c33e880507160e4c5268577167632f43cd400d821e004a002c00f000a034c0138ee1002603b40368e1d19223be477f800d1dd229cc3448ef0801f001406980271dc2004c076806d1c3a0dc400791831dd1003e77c800d92c23bd40368e1d0a36147477d8eff0cfa04b2003c33d06d900160138ee1000a065c002807f0f4646ec3cd91a3004e3b840fd8efb03e63b8c00780071dd2003400b8eed001200a41c5839300763bd403b8ee700f63bac11383db22ee385c84383d1018901ee00980ed063101de009912f01b603640368e1d0012331466180c91de612bc21884830aee25dc2068efe8077004c89780271dc207ec77d81f31dc601b470e8cc5198604b42ea83828053004c897800500fe1e8c447879b0ffe009c77081f31dc6003c0038ee9001a005c77680dd00da38746c68eeb00523b9c13982cb1dde199477e84b30ea61a5a014c21b0571001600780071dd2003400b8eed004e3b8400980ed00da387403291af0076001402180411e4a3bcc7738371019900360138ee1002603b406e806d1c3a024404780cb000600347758ee300ee0f6c3cd91b316a6055a003c06d1c3a001c7738219002603b406e800f02be1e6c8d3825706e21ffc0148eed05723bac12c80271dc201ec6c6825503e63b8a0afc0071dce01b470e8041002603b403b400780523bb400780271dc2004c06e806d1c3a01ec00381f303da3b8c772912f00fe1e6c3d291a710e6057c77a89c31dfe29cc1b88417090208aa0afc013004e3b840f68ee5225e07ec77d81f31dc6037c06d80d900da38740048cc5198617540af816506f23bca0b2c061087600e410b822504b216443328b4682bf004c0138ee103da3b9489781fb1df601b470e84af1d163bca03fc013004e3b840f68ee5225e07ec77d80ed00da387470492651de62b7c7458ef4800f00a477680271dc2004c07680df00da3874032889523c646bc622879b242a001c2bb926504b2127c23f866509363bd203dc0271dc2004c076806d1c3a024404780cb1dd63b8c5a091828053003c0138ee1002603b40368e1d021a3b940f6918306e2005c04884ce802f009c7708013021a3b940f68ef901da037c0368e1d00ca22548d7879b000a010c93290e71de612a458b400f804e3b8400980ed00da387477881f9002e009c770806d1c3a004c0078eed021a3b9477880ed04e23b9c02088dd00ee00343cd91b31a62356a007c01301da)) (q (ReplayFast.packedGroup 6 0x27666cb8ead0956425a4e3c9c70d821bb43718025135d01fe51d8bbf00fe2cf213ad2b704ea4b7a4e9c2191775272e2f1855c90ef0ef441ac72910ee0fc40a387191069271e3498986938b0fcc06549c380b201740f449b9920e07a24dac63924b210ec54549af927211da4c9c76d032d257631792a691df15842ec4493848e33ba11ec249047a00e2230c17f0c59074663c85bb03a10b0e3c189cb249d07464ae8c7908c21b040e889930c720b0a230c95d0ba231e44ae874f0032264c3a492a30c7209a41aa846109262a2a3dcc7b90095124e5ea86c10dea34a44b692a300c21d2c31c84930e4a00944d788ef1ace19d214cc089053126ce55183ad174526c66a486ec935f1b049388caf0cbd26ae5f880e6934300944cec039124a265e230927093271dec3c18bc70d222e124c4c0df0429236605186c311b219d2438c75d10e1261e3c190c08fd71d743f5486581461b0c432867491b31b3446c497f92721bd24bdd13517a5094e194825292ef305c0b749758bc61dc24b9c77b17e908be11786b292e31b3c90988f292df154c2f286818aba047c2ef44938dc6124c340461981be18624b6c6b90dba1bb23dcc7cf0f7125ae3b686ee92d3104407546438d0a1a0c298864292c31dac376495d92be1e0c3bd895c92bf16ec63c477586521dd24aecb850d262f0a4aac11f035d0d1e1a38b80929f2b0c1d68bc291cb098411d828882e709140b948af8efe2fda44dc5d5189d20d61a08834906f138435748358bde083c6a582d7043201446dd862c8c0b10042fe860517b917563bd85d48f231b141f992d88bab1e0c5c240b18bda02c2136c5d515d217541368b328bab17541fc88e516051a2e3458d4c8d47466415944f38c6620d441b889b0f2222bc32b8e7709e61a8a4a6c33105612516175902a8daf041c060406f80de1b5a4a0c06f132d1d1e03787468ac301bc2b0455b80de156a1e3c06f078d0c36037830c927301bc5b242e180de0b82067c06f019d0a060378280824701bc091482980de20a20cac06f032900260378008926701bc59f493180de4572497c06f14a524ae0378c1e924b01bc6d3492180de2ae2487c06f1c350da6037836883af01bc0eb419780de065a0d0c06f0341241e0378aea91fb01bc7bc48ef80de28b2475c06f18fd237e0378b8a869301bc1a442a380de0a8a46ec06f23c1233e0378ccc919b01bc6c948cb80de43da460c06f20150cae037832a917f01bc6bb48bd80de3672455c06f192d21ee037910c81d701bc075403980de00e22aac06f0aa91fae39487ea90e317bc1f682d7040a027a430d1310ad1217619e83bd1a5902c636580b090b708d44f348578a961cec31891c490ab030408386f08d171f5c345485196ee4b0c5bd484f9a3a1772421c2331b7914e64308538907f01bc8f381a71b62136c35c83db05c21acc64b80af11ad0a9e1538a2700ed001e1198131000d20ee1f6925a90732f5c4678bee906301bc2b0916100711ea603787a8905f0504411c06f10452066037823b1716191c3a34815808603dc87748118d864412403c3db2315201625290528ffb10c422c47f99cda3abc3118eac8feb1294803437d88aa18c41be47ef8c6230723eec89b0fb91d162f182048d9f17946eb439182360e422e6c51909050e462e1819a86eb1c7c2ba43738d924b3a0c7c1f1040d01be03786cf0b990396318817a80e70dd41b98fa480e30e44827406f80de1dec4ba406f831e0394039807100de25c43f78bad12aa26d42d2895d0fea1d043a2841912d2249423f90191f620dcc7d047f5831e450c4b847ef92e216e44da418f874a063c5d647eb87d208623efc72107ba48da291c5231dba22fc86945898d5e1ad4185923686130c242c44523991a148c76947dba17642cc34e90728fb313c445c47cd8f9a06e40db8f728f9b00140da8f1e8f9728144fe860514211f261b685c08f7b244c91185ed09d51aee55286bb155d142e239846f0d8e4a12008c8fd0022142a3cfc5d30a5a3d223cbcabb082d1e4e1f583de8f1f145c278853f21fe02aa3bcc091011a024c79847758d8a1bd22adc55b17711d1e3ad87210ac315843a34753841e17bc0af47478abe00e2373c51d0a891b6e67b89230cc11a562458b1d0d29106e20d862c8db314bc83041898202062236bc0991d450f661ec88ee8da72f445fc845518211aee55e8605154d1ade2fe85fb17c11ab68a887548d4b1c9c58946a1a19641e434e90c487230ddc7db41df827e077a17dc39105f51a5e28e924a8d2b00fc4414677894a19da344c09105d6478a33dc235056119de65c804325f919d62f686458dea143c083816e82f7115c2e7817a82df143c0b785088c2714bc91d46098d1e18c482a45f1868e1c5a2eac8e5169508de3f782368ba30ca423b45cd8efe1e0c4e245cb882e165e18192ba8b2b00d401181528b2744a449143cf90660f3a2c8c0f711d5031e3b7876d0cc2031c8d8458fa092157217ac2f905ea40aa2c6c94d129d1626389870b0e321c7c6b9457d824e05a22b6c71d0e261c6438f919920f515760d485de81e307ac078452983d6451a291c4a70f91143604892a881f303e493244e98a3a4552267c51f1c71127627787da870f1c1c1c3449b8a3235d205cc6cb0171124632286e6891b00f482f448b836a447a244c0712265102e3a7840a8903) (q (ReplayFast.packedGroup 6 0x1ca41b3871f0e261a8c2e744f789ee18264c388b689ef226c1b485b308da1ca410285e311c62024061841509ee1824861845521551826349868f153e3cf460c8a61014a286227bc89b1296254c1e0860908aa13dc86348e386d216ec1b485b312da257423688e31135257603f88b691c701fc49f880901860da42d98415153e42ac79e8025104600dc15985cfa0da0ffe6d0836fa5be1dfc51f80a517210c2e40489dd1fe20dbc411823b0c8e0c2a1e0c8e315da0fec1ff8ad686d309645dd8de106d216fc8a1871307820d9c0988233246a1724566921708aa173c8804809848a4622180c28d06020a221b4cbbb06d20dbc11d824513ba450c387842086df1d641b7836702961c7c389871d15310da65dd895d154a08ec122880906d12a96604836692bb09643948647006e10844ae820486171af466e830b0d5d2a8e228845518292a7e229845517f52a6639489dd0d7a162254ac6bd22092a062ed85e10ed6473457a45558e360e142aa49538b1a254c49f4a7786521b149654a75894242aa507c4a7094642a24bac75f1f75194e3ad89748c1318c4329860908aa283c58283f9170d221e4a5868f0b1908be24b92471bee03a411746dd9ff2190421486dd110d108635c84210d5d29ce270855c94e306ac601482b95321fc4145464f870a156a26cc4d919b918160668c650bf6315a2ccc0cd18e90ebe0b8859886ef18141c4864f06ee0ebc4154a2b852e388c2528f0b000a28ac0db8f5e94a737dc9238db494573db42528f6e944b00d423949e1840a31ba46cca5f0dd91a2e35c86dd0d15222e46c8e7c8c9f193c4458e591ca11c1613c870493bb026c26c882293b7353c53280ef1e7119a64ed86690cd642724edd03b0cce41124ecc6b90dd9257627085f691b340ec46ac4a9207d1f3e3e7917286170c2c15648c78d621acc04d87a891631b04695482d80be11ca33ec67d22e51f3e3eb8a5f0cf21f3c687482b86ee20aa1d7cad5075e20b43d08ccb1e5a12bc7994805a2e61132302c8050c0920ae1d78ad51056392c4ed8e5e879b1d241e642c985922f62302c8b11d0d100630284010d6e2faa458ce8109423a0a402c805095e12a48284805900a415a452c03f007a0012291c0f70415092e1258522911712bc2528fbc8f7f2764445438987121efc8498eac91173ac485084a92135214622a85cf227120d61498a4a8f7f42442508ea6884f1154445916880ff271c03f84268df722643df86530df615a2305c5a71775022e3628099012a022a03fc07f09f3169c63c42758b760062045c08b05c501fe3c1807e83d30ef46ea4147877a091c3f9407f89f231e403f823d048e243c2dd8bc1003a00c47ae846e80ff1d3c3bd831d09f231e403f86cb0ba208f4399874f0b761d5446888d5103a229413a81e911621efc36088350c16051c5f686fd0662236453b460b8c162e7241acb7914ea0cc40a34275a5462f54227823304e907a60f48b9490671b0453946358a5e24e20f4c1e914f513e64c3877b18f20f3c5d586cb13e20cd21e7c23d13b90cd62dd85d4847b16cc63c41e9a3ba278203fcc7900fe0e9441a807f01671d3c0e6407f98f202cc03f41e3847a4a120a3c7bf0a9644ac4ae88c6816716ec541407f83c61b2c63c820f028e16ec399875511a222643df83351c1e20cc05983ed0baa300403f8bc2816731e410786cb03c6051c2dd87330eaa234444c87bf066a0c9c7ae86c30bde07a4059887a866b158c31a913910a1051e39986cb0262051c2dd875511a2226440e8fc5150244e453a41e398f217bc10787330d9628ac51283f103c606342dd84f90b662e6c04f8755166a29c44688335079d28963658c790e6628ac2dd84f90eaa234440e85b314a513e61078e0f0b66289427c8b9a94571ccc0988149028e28ac53c4a838e9e006231acb9b174e2dfc5f68b8c89f32e1c27c8b788c1718d4305414f91661dc20a1c14f02862492539c675200a028c1ea832d0a5e03aa097c431025d29c659a8293146929be49c900494d31dec5c94a53973628d41438a7886030c0413749978d8243d2305c47f0c1619c2417c33d105d21de7f4887691cb0ecc472483b8eba20ea373c1010dcd15b6385856c814f03bc0534281805e0a02104c0ff04110b4607b82d0854715f415142a787d60a9a441c041110515f631e899686130f5c184438d871a15f248ec11b1239293629a8c6c8d2f0bc434b412f895204ba140c021050128ee07e8a94801b07c4006420983e208224ffc9ff158d248654f8920945b1dec1614a2b8662454c3aa4a27a1623afc25290aa93f3472463c85b30b7617542d386cb0e9e1dec4fc8783143b430c1e589f11755284680286e31271283e22a8453169928160b682848f2f03843cb4823877a23ac1b480331045264e1238a05077a0dac1b3814113250b5616a8e10905f0ef41f4882f1ef5254e346894a8d2b3f7c8458ea5211a3fec7c085c50d29252e4a58952928f251c14540cd819a17f49344a058e3a0cfc1a088dd24e127fe4ff83a907562a0a4ffcaf7075a29ba4fecdc714811b2e4af86ca87bf106419e83e90fe634e41ef49eb80ba00e213ac2752185279e2d78bba93c7115c5c949c78f061dec57e490f848e3f0c38e890e8da7114436946cb8baa1b2c348877b22d91b2e4e385d48d4b1b2c352424b84963b1c76184ad1d9d) (ReplayFast.packedGroup 6 0x1ae48a7876f07de089c0b08347143e0e6438783d31c2e14460ca86b089b309c48024385861e0574122823b077a0e14426814d229e1dbc2da84d904ab11c482488fd04a90e160ae830f070a0d9411987290a221ae43a7865317750e16187815d04660ef47bd914f0ede0e14370856d0aea14460e885108aeb3fa41228383082e304c1f841b1836211d449882548adb05742adc2710ebd0e1618783bd02ba091435c83850ab6231c358870f068d156e187815d048a0ef47bd914f0d720e143b78fe9047608cc0e8809910260e640b083f10a231dec3a789870f06431c8618a4517250e1613886ee82bb0c3c677876f077a36f419d8d090fe61ae4394817302820aa40ae838504630fbc3d4822704c208c43b786b91a2a3e5c32243ef813603640b742278f52089c01c415d82e61d6419d872902ca05743cb82610f52156a1c2c3bd0fe61ca4187833b1b7a3424677876f02e605041548385006e192435c83ef0a221aba1f7d18d07dd0e161de87f30e520c3c19d8dbd1a1233bc3b7817302820aa435c8385118e144636f861d07df118463c43859002204c7c78a0507310aa61c187a907de1c4434084e109be00e413082310552105c1cc816d0d450e0e1c1838485c300e427082e088f7231c04c87a9106e00e21efc33b073636f43f9919507bd0fc611d856114e6237a1f7c74704c2308411843df940a0e7a1c1c71b17f90ace15988f112790dbe4b0820486d7097c517435f84be447218fce6f1f2212bc3fa430f877a010213dc9390de5051e69c8a0c81a714d430e40b1828e163a020c0410b760c7c02040818d2212f2020c0b10eda09640208081048e243c00e8f5d1559020605883e9008216f444d876d0ede0fc41f7825904f6488c0408083068211b4187841501a60d7c1b083de86834414485816e84f701042de80d306be1d3405883e907e20fbc12c830f113610543b1876d06c21624236860504f60d044324361a2e61bb213dc7630e520d8413d435f8b4e0102069c0b107d20fc41f78259008216f4187889b082a1db436e807f01a6488c1b586051f122044185835e86d702c41f483f104b201042de83ef061e1b742d380d3244606043b6836b0ada0dbc80286750fae1c121b7c07f11361054185846d06bf173c79e40d381620fa420a8259008216f41f883ef061e169c44d87630eda1ca4069835f0c0a162446c83830062123c49c828a81a702c41f4841504b201042de889b07e20fbc18785a70a221b743b6836b0f320a242b6836f0146034c33a436f80fe226c20a830b08da19c479e847b06de299a288c3ef07e21d8c3b6872906c20d940a582890706162423685750a150e0e33f8d0f11b10c3e44d893f00fe1b742d3858c808317240588bbb22861c4c020836b0eda1b4c05883e91776450c389804106d609141f887011bc209642d68383082a1dbc3b68729061e34a432a851108e610f428745118b1237dc288465588da16243e78d148b131954513404181620fa41f883ef17761c046f082590b5a0e0c20a876d069e0d940a5817f03021e641808289017600dc10b82810fa2236402086550b910d06394836b0e3e1c4c38e833f0682089c1c28589007213540408939050a1f44811826e845f37dc117803704a909662d982588da709fc37a46a392720a12187c6ef061e251a348d2011a9214cc01b84470842006a338c7990181195632a8eb50956429a32ac4b109463ada1c1c58d04d908de18583830d221b4a020cebf2002406c839888300823d0411b879c8c0b091c122846d08e615d621e86748aab3e2c7ff8fe702763af21bac3750aea08ec1228554848311ec120458d8b1a252c44383c106fa048a1bac37506d516661238e3485272da41498a5c89b315542ba4147949247cc4b840b1816221dc0a3447ba0da405c15e8f3c883303a420c44058c6219c4451865487f330f441a8b5487bf0f7c50790a7095a42b21efd0b114ea42d2113c22709b10ace5b38bbd07f22c82015c051005509563238420828f2eec0588c091c0d048e09188c8826b1aac159412384aa101456c8b36816302c40a387eb0162217409a8147157620bc091833d0eba1ca4223894907bd048e0a381230fd602c2091c135028e02c455d882f10ba048c1efc035067a29c42f3855f0bb2186c074853508f60f7a27bc6050b310ebe3ab84b31dbe3b4218fc5bf1775048e0588abb101220bc0a381230e862eea09ac14701622aec4178035067a135c538412395763dec01b8123067a1d7439483af180604d46594147863e16ec0a344d1978a1dfc64243838d221a4c6194147863e051c058833d0eba1ca455d882f1a1e11142218f7b10ba06042688383051610a419283de89a3169c2de874c828f0c7c2de80b11ef6051c426818108da092c44d43698ef630fa18fc0b1157620bc01b8f7b028e213442e833d0e522eec8a185bf0e221c3c3a18741030211b418f828b064a0f7c10285f713b2138440242199d7e42d425490b0816308646968713228602c2120ceb51e7a3f8c3c640b1843234b438c8bbb016208641208a768403080416f430b953e2a8c61a421986d216f410c8247116108661b4841510121ca427b8f5d04320c2c36188230eb6012c03f84d11ace24fc91187b689ef20241b485b30b76226c23680c3082a13dc03f895d127e2a7c79e86a31f12173a351ca9f1ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc11d8247016225ec325855c816301048a7876f237e36f4122874b06761ca41cf881904ca059c1c24027804e02041de804101b605cc06180b1018e11b40e7814d028205740b2823304763e240b0816d1396157c2b0911301c200944e086e90d4105b60e78293038505960ae814d028204c401380b1077a010404080c7039e11b406d817301861d6c19d872919de1dbc0c6826104ca1fc420b81b104ae0e740b28d3502d605b48d882410e8e1c841178025131e152437c41b184ca09843b787110d022ff401c84dd0dd234520c6c3bd008233bc3b78081029a0f7c388868117fa06341cc8d3502da176c142852d1271063620b8311060625aa0aec14d0282009c1de804101b6020405880c702e60574119823b0d7211ec36686e122de0b84012899f130626ec4db8ca908fe10120aec14d02820ef4020808102e60cec3948cef0ede0aa20a6c027077a010406d80810162031c0e781730186453c6de876d0ede08cc11d814d1f12172c0b0818d0bbe157469a815d0b2e0e620c6c5610f2e2cb20b0c4bf240205940c68897115a134418583ca829b01046de914f0ede05cc1c183f102c2053438790e915f60d1a0a6c041229e1dbc1c18dbd04761db406d842109be25fa063c1730eb60cec3948247092607a40a080c7058a3402058c081077a010419d814d04aa07a40584193984a30e423f8bd682cb30545098a5d18a231ec1488bef014a11fc7974081877a0104040833b02ca2e22040c3bd00820ee40d88081077a010406d80270532064c12381310381064e013829901020ef402080db036204c40c981c1868222dc13d90c3063e277c4304193877a0104677876d004e020406d819303620cec0e08197023a1ecc1ce8afb07bd07061de804119de1db414c81b10382265a18fc4d10796431c96884c306173f3c6d089bc853305340d8427b916e4b442298c4e845f321c5e483fb16e106c61de8041077202041de804101b636f4123914f0eda009c0de83411f1228cc23681cf139e06c20e7c30b107106c61e590c725a2130c7a283ff20ed02061de8041077208bc0e7831f077a010406d8599004e1ca47ab8081047609141b281b1011205042dd87a90bee0fbc3af4081804e0ef402080db1eae08bc0e78cef0eda02240b98141053223943d480391f1e1084358843d010108be1de80411c060d9c2ad83bd0082036c2cc831f06ce073c35c822f0eb21ca41b286b90ee217dc020823b01b6009c7ab824502821ea4236895525920d3c315818102e222d41568c4f04f60e221b3c3bd00820ee41de804119de1db406d8599063e11b40e78027045e313c0c0824a839f0ef402083b90682009c1de8041067636f412283b91eae073c38787a902c22cc41a341cf877a01046de823b229e1db43ac833b01b61ca421081cf0e72138c36f86ec839f0ef4020833b0e22073c8c58716839f0ef402080db1b7a08ec0138599063e453c12283b90eda06bc519822f0362313c185824b030a073c96f431f863e0ef402083b913cd0c7e0a68255877a010406d8599229e36f43b7823b048a09541ba40c78eda031c330809712490b1638887130e1e0d9c3b6876f0cc21a045cf88fc8527063444f8c2f10fa44ac9814291852631f2058c5b50aa6179405886ce8327270447a8951120a262c0c989ac84f70c7c2168376839f3c2c7b08004831b195c8b386311905009e01380db061d009e013818d077e243a0c6c027132e009c123818d076636f4249876d029a070487989928383017c556418d804e091c0bdce3500fd009e1de802713f201040a8c74904d22402013c3bd0e520c3c19d8027058a1d7455d83e90fe63dec461823b048a047c01c817b0e96487c499818d06d605442f386c30a1106361f4874b1472104419d87f31ef6230c55d8729083a0a7c0e791f90c2224e44f0417b804e0c3c19d82c507d20ef43f9823b1ef6230c08f8abb048a00e439481510d861fac6fc836b0bce135c2b089770bb105461de830f058a009c19d83e90fe63dec461818d026208cc0e8817b02a21d3c96f89870ef60f2c1618f130fba07020bdc027061e0b141de8f7b026205ea131c8c3023e0a44230860f04c609ea1a0c5bb17750b1611e82c50d86009c1878fe902e631e42f685bb0aea0d042c6c32d14a915d67ba80ba873748cc02542c5804e0c3c1de839b02a207443a78bbb130e1dec3c183cb058616bc4fe8bcb172629045c2905508a622843bb880f097e1624162896f108505ee0e8817a82cb09940b2439b804e0c3c0e8839b23ea04c40bdc74f130e1dec3c190c3179605ec5c9439b861e0744013858f18f209142dd858d0bc608ec1de8575097e0e6c34090f30ac10e6e122823b229e0e6c2e5c271169d15d60e885750ba90e6e8a7876d07361c444e581610b960e621cdc33b07360d1c3cb85611395163e013830f03a2163c63c85bb0b19163e18783bd06763424677876f0eda009c63c86ed0036183c297884e82cb105c0b2458d8baa15d42c4c74f0ef61e0c86383cb09862e4a2bac74f0ef6261c3c190c3079627f46f9456d865a06521f7c6b90eb21bac25e92010d5d0e7e122823b0eb20cec394874b0c9e0e7c1cd864702ce1e5c46f4385882e372a0aec161146d009e1c2830f02ba0ef43a78027044f1fac5dd4027848a08ec26c83d306ca05044ee822708421e5c01343d39fd2) (ReplayFast.packedGroup 6 0xd40cb4005810216ec146826901020ee400c8833256e099c36082550032430c0608c53061e313c21692d125be134449d8004861f314c627854b25a24b7c22887e0851b027c1dc88b684d316cc0404151a4461b5c519828c800b11fc0528451000a164c7a14035806a1c943a4835714ae0544134863909ca0e6c212430b8d822854235899c85f71d249518269136904d620386a9026a36ba16ac3af1b350b1e3bd894e84ab0e1c197865c84a723f4287423d8d72094a04fc09f047a09542de8f5684ab0ee411e91b7013f02042dd8775013e02042de8259004e08f42d390c304aa0b541638a9085ab430c12a82d514861a3c5304255a56e095416ac23505a909565218a4f06fa298204fc77504aa02042de8259004e08f432681510616073c861809f256e314c1e5885b25bd095604085bb04aa0b162d3808084ab08f404085bd189e08f412c808104aa1bfc2de802708aa134495b826705aa18c41a88c2684ab09541d286c506521bbc26286e30dca0b1212ac0810b7a009c95b823d04b2020412a85bd0dfe314c11a85a705ab134413382fb05aa0da212ac5bd004e169c18592b70c9a073c4b682550796099c629823522ce227c43e9169189d0c2e50880a284cf312c5d44255974231045258b5507f230f41fd83330c66099c63186cd04aa028c5fd42fb97ee316464282d58d1e109a166c73508fe180489e414b8d8614440ca82ab02961aba153c917075a259a11ec4f9004e31e419a823d18f20a9c3c1877b08aa0b34158423d8ef608f44d942a7847a16ec15342a58e5a0a92166c32117550a9e3a481d104d2240415342c5810603aa158cac9075a2f1a153c74f0ef61e0c50e85d483d300740188473183500a60f480b300fe0ca48f286bd00520a4635586ec83d301fc01381e884a7065437640b78bea02dc8c342479b0e4872122c5e90346091a0f0cb7320920022059c0b30ef605d63a78027063902ce01381e10d1a01fc059877b0f0605d45e341e1848a02cc03f875903c222cc352424580fe07a63bd896d048901de26d8077054e1c6c41f41cd8c0227ea059c0270165063601a81aa81671e0c059877b2102022403f8233138e0cc4158896d178d02263c1816d01124302072c18d064502261488c790b661e0c3bd8253074a07340e8874f01ca1d2413480890baa009c86181e910a224041e540e5804e07340e8874f218607a40728bc684a7009c3a781bd04a50aa63ba8a3484a707340e881e0839b073463c42419a1a29ec1d58a6c839b1d3c01381cd048201fc4b6877b0d1a45b2120c24104a60a463bd886684a701fc4b6877b00fe094c01380c105520a441988783178e19ec52042a98f062a22122c74f0f06271c95b8bc7048a2902120c77b10ce1dd403f86b90eb2009c1fa833905320aa4120878311d10aa63a7922d16890a6601392b8852702942618f50852328c414889d6811302241444291846a0294793427b80ca2052132ca9b1371098e0138b0884c32b143ef425781fe180a12ac23509e5091e1188830848b08d44a6424186660b34158845712da30ea11dcfcb24f908c604b809b0bb9030636b8975018105b65ea895f02d908be47e88ee82db2a0c0b6422788161d52101c0f50f1d0806398872f1331063602b818c82db1d3c5dd85b30ba205b20f4c317151107863a792b721860784927417b81ce0fd20b9c01d127105b63a78bbb0b761d3c5dd8bc1004e164c0bd8e3502e61b040b690250d960edc556802300aa0a240f48dbf05f6062c8ca862b0c5226ac2ec8589145a3d420b9cbc10e9e2eec8948b9f23b638d40bd87250d823f0c38d87150e3a1c3c680801d00aa0edc2c6828d21da20ac376887b240605dc20d89cb02e5050e38d8143251500ae0c0802a83d30a3455680550cc50686234845f0341078609b86f7253a1d520e1c8631ea50706091826d08fe252a0d8c20316ed0636100825d01ba0ad20b9c77b0b121e0c51689fd1e6105b6060923f10a9059e5fd80a5149505960fd83f682c32d442618b6282bb179c0f0414b89aa03aa0a0c141029600e20a6c9130495036e5c88bc909862ec2063c05905a9030e0618b150e762ca2061c73d0e7e3152013c02701860fa419e830f076609a42898171229d030e01380c3061e0cec3a48269079a05cc1a38797082e20a4188868281870ecc1874027804e0ee41874027804e089c0618fe9061d030e18780db004e030c4328bba8187009c39487590186031c1b289d2818f030c01386c3061e036c19d83b30e5233bc3b7814102960aa411840c3804e0c3c1d980db1b7a08ec12284d907a5010669486f4804f0ef40208fe9004d02c6483910a804f0ef4020802701030ee45dd4027804e0fa41de87f3067a34b40588f7b1576098c04040b1877a01041dc8729004e0fa404087451775020601383bd00820cf404087f3047634b47bd83e906d60914394875d0c9e0d7c41e836e81030ef404080c30162031c2dd85f6818f279c061c027077a1fcc11d833d1a5a3dec1f4836b06be091c55d80b1018611b4020882f0c8e1dac0b886ed0dbe45cc1c9844d071612241388974818702c41de80270ae23dea058c3bd0e52009c19e87f3047634b47bd83e9040a0daa013c3bd004e02061dc8040804f0d041de804107720ef4040802701622eec6fe860c81631ca4020833b081a15643ad914f1b7a)) (q (ReplayFast.packedGroup 6 0xda440140f385760bac035829d1f46085c807893106d203cc0fb81fb1fae04947cf4203811a01ac81f835b04ae0cec81f851b06b60dac73e810b206a0bbc17590372056080c436886b23be33a48fb8221207a10e4278912d04d613242bc8fd70b863e7c1ed9174844340fc07680dd0d560dd47bf900f044234e415782b707b609a4056437589da13d436c843d20710cee822833b206a042c73e810d1fea0d6c81f88d306df21b41b3c35b06d10cee046806b207e0d6c17886e704ae21b47fa921102120cea07cc10702060a2a001d03f2082146c00180f9207a110c1b78f290206041c73e903505e20bac1019045205621b436c921109fe0d9a1b7d041207e146c1b787af10e6080a1b7d041000603e481e844301b20dac73e810b021240d47fa82f105d6411481586d90d5613b48908f7f2006179c8078f7d252608844f5436ba07e146c1ad820310da0da6908848c84d306dc7eb40f9a07e146c1ad826910da21ac9088ce923ee03e481a810702163ca419dc48d1cf903e61ad903f1af235ec17782f105d640dc822902b01f23ca42788f7f201e08841b5903900c2123473e810906d20cec7fa436b8ff631742e185c50366201c7eb436981be036421d84b70072125c88d867315f103e61ad810301f239f21b3d2f3207109a61ad903f01da14fc2788f29020e2b8481a4003a07e410428d800b1e52040c08282031cfa3fd481f835b01da0194436886924220034001807884070d6c81f80ed0a89002e81f90410a360d6c07680df011a002c7cf806703f622543dd8869112614fc27684f509e240e481e90f90b86181c2bb8d6e801740fc820851b06b603b406f80dd01b2002c7fa810909f639f481a803d00f209a43d240879cfa00f481f851b06b629aa005c08d207e410428d835b01ba0d9c2bb8369108200340328001001639f40859035010e40f4278820309960adc15f82bb0d36403c69c902a810f019473e80870fad0da61ad903f01da037c434853f09ea35bc81c4367a08207c4046903f0a360d6c0768369112a303c43485c30a7e13b4278836686d30d6c0328e7d010e162c4be435f9efa0d0481e435b893e40fc06f80d91af235ec1ad9043096612b473e90390216040c0848055087635bc74590351e523fd424b85770b161604820862303e23e7c033836905de0bc41759037208a40ac3398d1707ae24ac1af4369a07e146c04680ed098e303c27684f10b860d9e87c903c86bf0bbc8b2903686b740fc81d8357894e410a1a8c1791f3d0d1e2589042868306cc0db8fd7023e349219dd0031ef90ce667d8cf90ee101ee147807a8647295c00c432192722d3a18fc1ef03ea3f22170c54d026e206a0d3c1a705c103060608018860f03dc5ae42fd804e2a42179c00512110906002824115562c541d38ba88597175c8c642c18372011408a808f00d6149c178819d24861f548fb819b0152170c27684e280e702446644071a5ae01cc03841e5932a0792155c479055609e413f8669202a410c49690a485573acc3338eb0852339f47368eab1d5e3ab43fc8e8f00d2024c0f880ff05e62d72139d09f09e23cea108c8d722121862102c005040a0eb45544205800a2ba41d48b8283bf18e43a08273151506865bd87830f0a2f7c2de8bdc8193044c7a540b7914a01e2058c09b0d8211dc31a86ec80b303fc2a2405380d6024c28f91e28077088401d80530d8602dc18f82fd0c763f52029c0b1063e014c03080230076088402c8fd512da1ae42d1813480b300ec058831f0192008c35c805300c22eec2d48059085204d64d884bc81631c943608135203e02c209ac03b01921124110809903be06848b881350de5077e064803b0d820264110844911ba385c37686df0dea031c46081de8077088401d85ef01621d741f69283063e270c1088fd501321ae41028059032a363a01dc03b1775084e00289fe81930a7c7c440598d720a4201dc0590d821b4c013805901621b043918df905560eec01d8dbf0c76288c6f284290596112410980c90dbe11bc21d844f02fa407c183823301320a3c19081310b5a438c18985c905aa1aec1918a510582202c40f88792106485a19acb21074e2ef2191cb0d0ad621fc412835b0efa1dfc1988af2864316b41e189070516031c88540b184420ab48b887511f1101661dc831f00b20174029822101323f5435c875f110a1bb413e86df0b5a02c218fc221004e093a18bc46500310c3e3eb832f0a1103ce079868885f7145c27788da85db128417641018202472c42482b709da0142162d1b3234615e429288f70fc90b0e021807925e603dc7fb404b8eba105402584bf0f6e07043fb42b18966129c75b42a7803e2892151c1ab145d027e711809f09520a5a146c06500d63aa2134c87315c109560028371211e41ac7c38b8f1fc10016013800504aa16f48798f5684ab00141dc91b70f020a9a002c0270009070e3bd87830385064e4fb819307f2059c79740db97062e845c889e9175228fc06d81968387070c5e341cd97ae28ac4fb414389ee11fc20040c188ce050c32e409f8f9a3f4c3e68f111ec902062fe81cc800b1dd416280810b760204002874f013e1b0417d827506c220cc06081d10ef60ac40e1c7830baa0b0c5d5847f1e9d027e002809f130d065e5f68451038500d605d801f00b20a8a002c2c5051a0e94360800505f6) (q (ReplayFast.packedGroup 6 0x1fa40248fd7024e317481382071e52187c083834b206a170c211819b206e046c12f4127824e03e2024c00f20720d6c13080831cfa0b0c3cd88410092000c81f812b035634941064127801e40e41ad8261010639f4161879b108201247fa8003207e06dc0938fd7207a04ac0d580858b861fea041c2611fea040c794808303760dba041c00f207240fc0818f290092000c09782611fea098c62e87a70322020c1c683d918623e7c1c88fd68107042c024826106b602141604049801e40e41308ff506b640fc0d980831fae0c6c0858103206a3ca494d804909ea317431087af10e613a482281e5206e108c177895b16ee238428c84b920750c6e0418fd70366003c81c8003025e09847fa826306b640fc0768e7d0586010c672879b0f42409c79481910fd2041c10390350c3e108c1a590370b860e340cd811b1f3d020e0d9800f207240fc0418e7d19ca03e2041c1b3001e40e41308ff506b640fc076810b020640d479484f518ba08843d687af237621cc274904503ca40dc211831a801f003c0418e7c858340d47fa84c1206d098e0f781ed206e097e1c68f9e824f06ec12f400f84c23fd40938f9f03da01d40328003207e03b4745903b0a320cec083903505824844344902b045a003c049808f207a3f5c0958008801f000c03a82611fea3a2c81d833b020e40d403281271f3e07b481f851901da0b049088689205608b4097871f04c640dc009904506120f5c526812b241a003a131c07504c23fd4745903b0676041c81a903f0a32019451d879b06d5049e03a806504c23fd4097800306b640fc076838d024e05a481b834502e23df401f8e8b00f240ec3cd85190676041c0049035207a024c51d426184c240e406c80df01ba233481a88bf1e52042473e80030e261c7c1ad903f1af235ec246879b0ffe098c27684f1207a10f41658bf11fae1a6c1a488c503723df4090805f00720f1c116900f1f4640aa1a4c00301ba036415b82bf0576403c815822300c20d24156426386b612343ce91f7007a000c389871f01da037406c8d791af624a47bf80a9056e0aec110900f036640ac7eb822300c2098c15681b90692118c19e85951ef9098606c80df01ba233481a88bf1e52042473e80030e261c7c1ad903f01da35e46bd84f504c23f5c672892903720adc15f8f7d201e048402e83c704c610bc326926e84c3037406f88bf1e5240fc27a80d9119a40d40848e7d025e088445c87a7108218a41a58251041b170c106422180061c74389871f01ba35e415b82bb04c108363fd903c825f04bc106858320750836106903902063ca4024903f09ea15dc24d884b19d247dc110412f8aee083481c903f1cfa160c81d8043025d083681f820d0a323a2c81d426184c240aa1b5ce7d05830d6c933420d8aee000c81f82c10b06161c81d8f9f06d639f414e8c051fea445c1d88fd7041a0f621b5d03b00060d6c076810b021240d47fa81ed00220bac81583d723590d060d9802702a50c4e73e803d011a0d6c0768a64858340dc06c80df01ba0c4c7fa88cd206a0bbc1608f29021239f401e808d06b603b42c38f9f03f22992189d0370aee0d6c07681ef062639f4085903505de160c2c3903b00223e7a189c29d207d0b0681f8103020a39f47fa829d8b060a7481d42a18a2e40f212fc3411ef908860818f2902123fd48018f7d01da02a418981b3036e170c087c25f1fad000e001903f01da043c81d82a11e5208840848ff5058240e427a804905da21b443591df19d247dc24d83130aee170c61842c1844204247fa810b206a0a84794808d207e043c81d851900d6000c07680df00aa12ec1b584ed09e240f421e9227059611bc2e18fd70ae607ac7be848b05821f54822819d06ea25121b5c221021640d41508f29207e043c81d851906b603b41b5900f12323dfa1b5c22105423ca4087903b00060d6c6bc8d7b06d604247fa903f0a320d6c0768c170c3e14fc43591f720060dbe0c08f7c86d712ec02a85850afe1c8432d8ca70b3e226a110c2a11e52043c81d8e7d06d640fc28c835b04410dae1508e7d1e520d6c1b484ed00060a84794903f09e240f427a9039087a0b2c7eb91f30f3e036406f80dd021e40ec19d8ff5119a40d428c806b1ffa35e46bd85850b0e1c847cf86a703e6418c822433b9e5239f481f851906b603b41b387e710da0abc81c833b0a7e03c427684f106bf3f5c918903c8677189481f431381da400c05484cf06bd0abe28c84f50a810a861ad8103020a39f47fa9267207e000c087903b020639f40828ff5053a14641ad80ed01be2c3a14ec5770b0e0b447cf42578846255c51d410f821e03e607c8f28821f000c74590390b060d6c81f80ed09ea043c81a810b1cfa0dbc12d904504ae4804134c91f2079096e28e854084af40e481f84f5013a000c1ad80ed1af235ec68b8257207a145c29f861f182d095e2e9879f15a62a541a5410f80063a2c81c903f09ea02746bd8d7901be160c1898269097239f408782570c52185412d851d207a411490085d31a2d09a678e82a10cf21bca12bc35b207e088607691150919000e0018203a07e41043118ff5021204341454003a082000c81d80f91e52080c7fa810901e6021c81e40f3821239f401e833b207e146c1ad907d021a40d40848e7d207e146c1ad80df09da13d41ba9039205610f4272869b01e6) (ReplayFast.packedGroup 6 0xa6a056c00109da13d412e8f28814304240c08e7d01da40e409580ad068e0282056c0ed20720004276825d1e5213d481f40a1825605c47cf81050b5a06840508bcf036227b2050c0ed207215dc050843101b902860568577030239f40769039008603dc03c879d108a1e6c420812b026211642a5856710ea2204050903b0fae40f406c8fd71a5e04bc20085210ec104be81d85771af235ec820857b1ee2155c3958d170c85036642091b310a609ac39f857a8143060473e80ed2072010c07b80790f3621040568105058a410442c85c30bce133c050903d04a2135c7eb8141011e046c10b827a815b02b409581711f3e07b408285ad0002060473e80f701da40e40218065026240fc06c92f303421e6c3ce87a523662114439812f00ae09744938e1309da04447eb8157011e1cfc09f903d0fae0bb481d413f908210cc24e87fb08b611643c386330a9a452419b91aa825f40e481f92f30f4a21cc07b8f29055e40ec3eb82688257060473e810501da40e40d9903f02563394794412b83fe00046bd81db0396077410f8b6c824f48446919042820b02b40c08e7d02fe3fd42e080ed20720d1c02180f700f21e94439903f053a234c82040ed824e13b4056810502fe3fd40b88f9f030239f407b85c101da40ec81f888b0a320b442bc9041025620b421e8859207a170c2678841252104ae08785c0824f060473e80ad020a05fc7fa81711f3e1704076903b08da40fc16885792082043e360877302fa14d4826801a820b03b481d8577030239f40bf81711fea04147cf410982fe3fd2082c2d1207d03ce296801a81db017c0568d791af6269421d846f09da03b47eb80f301f200cc0888121023a3e7c08186391fe62be43a085c0820707cc21d8df70932125c7398ae714a640f42bb80e90a2a41041d885c50f8a4694674819f099a0f1415a91d881f3009c49140f381e6009482140f3827e02b402f89a5087600e449280ad00be26940d980ed1fae35e46bd8e8b030205c40bf90411cfa3e7c7fa80f7123a03cc1118949065e17043a089b481e71e8407b926b201d03b6056805f134a025c08f8925087611bc36380ed0bea072c0f1869e81db017c4d2843b08de1b1c01386da81cb0ec47cf40ad8b6a039427685a10159039681f8573207203642b185a1030239f402192f30f3a21143fe845901bb40ec21987d72079036625780d1830239f2056c573207240fc2b180d1207606043eb8e7d207a12bc02192f309de10cc05640d18ae640e481f85630002128421881490302097473e8f2900864bcc27a80ada4c21e72055d03b225a121c81e822b0cd1024617a8d68810f2304145408381ea24640544049895a410a023c1771f3d003e28e851b208a075c820400ba076411433488171f39000600080f8800736a49334001801e41040018ff5207e188c28d835b01da0234024853f10d621a443791f70fd2002c10480a90002011c01e800d201e39f413f9035062a02b2005c0831efa000c7fa800b036606dc0874049a07e13d40249038810740fc007904100063fd4311851b06b603b402281bb025e40e4024888901510126005903f01be13b4278923b2079000e00790410006037c06e88bf021a3ca481a80491efa020c3e98087056e0aec110902b1fae07dc11682ad0372045458c408781061eac06e80df117e3ca40848e7d007a002c81f80ed1a3e1f640559039207a13b491d408381ba037c45f8f2902120d9c73e40498016003c820844b1fae07dc00180490446037406f88bf1e5202340848e7d007a043481a903f001e410428d835b091a276c3ce82ef05e20bac8fb9037208a40ac18483d7055a1aac15b87d92079012606e80df117e3ca404681091cfa00f40869035207e003c820851b06b603b4807848d13b60afc3ce82f105d647dc822902b0fb202ac1ba903c8017170c00580491fae020c79481b703723fd47be8109021a021c02e8284810f000c2e1800b00923f5c0418f2903723df4090800f11e60d02041c00f00061c7c2e180490bb6179c3b7876b11e617847eb800b036603640828ff5036a3df409080572592249c1b1833d11d60cfc27080e48093002c0d9903f001e410428d800302560f640d4903707ba07f481580491e52040c08381051cfa40d47fa850d0c46108c3f485228093000c00581b307b240dc09581a907ba40ac007904103fa40fc28d80ed009240d40858e7d00ca0d9c5b040498006002c0d9812b03520f74815809107b240dc17a800f208207f481f80ed009239f40848ff50c46020c211820a809340fc00790410a360d6c01e8d4e8017002c00782028017049c7fa810900923ca40079041035603440058087207603cc81e41ab81da40fc1ad800f2082146c0248f29024e3fd40848e7d021a40d40f2812f2072000c303857703563e7c1c6903705de0c4a0f2c369111906ae007904101be15dc2bc8d6f207504be27a888918b9049e007904103e240fc31180ed040e020e0079041207e0d6c6ca87ec809340fc00790410a36000c1ad80ed0206041c0828e7d206a3fd403286230092020c81b842305de08243f18257002e16ec4b2408383e20e342bb860711261fb41034049a07e003c82081051fea188c08180ed1f3e0a6c3f3921106d5003e001835b207e03b409782611fea098c0079039010639f416180430f361e743d0819123ee)))) (q (q (ReplayFast.packedGroup 6 0x13fc8ce8d6b00b6013c25a8df7259a43e496086bf048a1244186404f800213fc6b5804f1bda07842cf8018809f40ec02d84ff000235ac8ce843d0aee00347be849f0976167473e903f208611d401f80fb0a3208fc03c810500121e6c4368111234603940558f9f0b0e068a00ac43d0aee026c000808d009e127c25a84bb207639f4146903f208603ec2468519020a1e6c43691a30906121c00a866901ca14bc7cf8587208203f4667404f887a15dc0068f7d010a013c966858b20823e7c0fd8f770f8a445c8fb87a1091a39f402a81851fea16843e09002810b40fc06e8e7d0b42021206ec577087a40ec06e80f5001a3df402280790f4a21cc28c879b2346120c00a80e51f3e161c820806b011a026c00080ef0a5e03ac07ec92f05d2005c81b40efa07614642bb800d1efa011407a80790f36468c24386692085039660291170a320ec43f28fd7208249e416540859bda3ca406e843d207614642bb805508de13b40068f7d030a05e47fa8f9f200607b404287a681bb10f42bb800d1efa127c4458055076a06142d0846f1e523fd40bc84ed20063e7c3d591c31c29013e24f92cd093e1f5c2bb8df7087a026c0068f7d208203747eb80ef009e13b427e84ff00aa40fc7948045037203d42d080a908e61eac0f191c302c6039206ec49f0a561f5c07e90f90b8640fc2bb800d1efa000428d858b1f3e059429d862301ba3fd479481c71ad503f624f87d70aee14ac27f903f1e5203d428d80dd01f3162c7cf40dd811a00347be8001022607ec87382e91281013e73e80dd093e1f5c2bb800d1efa00fc7eb80ef09da13fc81f81091e5203d47cf81b9009e02a2077cdf7087a14ac3eb91930c8243e44798e0108da1dac6f240dd893e4b32053c00d1efa06e408a879b0f3a06448fb819b001a3df40dc800103ee07d482090370a5a232c46080a6815b0c141889035206e03f427340a39f3e044c3f2400ba07e015c81d85192086129c0d080a3085e02b406890410a6a19a43428973001503462bc8350815b40fc28c9043094e028c2209043004a02b4537846c815b11dc13f8fc28147410c02a861f207e11cc237864d09da14f4031c86d11521b2c34c405780ae10ec0318055096e11bc52f80a280c740fc02b843b096a1f5c81e805d1cfa03ec0068f7d007e187c88389a710d9017627684f108de016c7944057a072187c81f80570c52410428d805d00bf061473e405d895e4bcc07d8cde80af40e430f903f1fea015c73e803d207a16ec3eb405789721f5c1a89039207e40f4277851701fe187c0068f7d03da018c79487bd036611f414d403da5e64a3c17d40338a62056a006c03d001a35e46bd80d1006602b402b903900be15cc21d80f9134a0d6409085ed0d8e0f4434f86391fe5015e81f80ad01a2060473e805d0a36145c82092cd207900ce81f800d000200f412e85ed148e034401985af0b3615cc1bc4033801a000401e825d0bda291c06881811cfa00cc81c84eb00ba146c82085bb259900ce06e8001007a0974276805701a210ec25a80f908e600cc088811d023e3e7c7eb850b020503760068001007a09742f68a471af235ec3da40d1801a060473e861f207602b481f888b0a3203ec02e90390ae60344276853f020a21b2068c05d207203ec01e800d0c3e00046b583591e5210f4246903d0f4a13c46c240ad8b76003202ec03d001a187c05692f3251e236a01ec05d207200f479481d31fea072c7eb81eb001a06cc30f81811cfa03dc06e405d81a200f479481d31fea072c7eb81eb001a187c0d9903f01fe081c3f3921103b600046bc8d7b00ba49d480782db130103b627684ff054214fa02ec075007a3ca40e9811b001900f600681b30c3e03b481c81811cfa00f47fa903f023603bc246805d0f4241043f4818e814f40ac0539034823747e4745888a807b06040769039036600340e28fd7007a05ac7cf41098b16222a01ece7d0c3e40fc01e904281e307cc8d98191112a214c0cc82e908060dc41e28413206d00f60f9803d01de12cc06a848d09da13c43cd87a5207a064443992450b8648ec28a854481db06040d98e7d19ca40fa06ec207024e1f9a06ac48d01de338a050c2e901d501f603e8e7c810b468c8d98483002a056202ec0ff007a12343ce87a123ee1fa4054912701e213b41af405981fe26a4436404f9aa60ec2006d03f0142127c2d5817f030205c47fa8e7d1f3e037481d84b52072410c979879b1082013c8208043001a3f5a027d2f30f4a21cc3d087e901fe188c28d829b11b606cc05640438a62094481e80850c290036979879d108a1e6c8d98025008640ec0f6806501fe00046bc8d7b011e046c1d888530e7e016400688952082147428b9045207a22ac68c8443206e0dec06a878b042e00e402e8145201e02b402740d5886a10dc50b4059a5e61e94439800105d2035402c8623208214c407540dd82fe3fd40b88f9f03da060473e8065207e03fc05085ab093e146416885792082037402f9043004a03b47eb808f020a1f9c8f18013206a0424794862501e1004e000801305de411445590368213060406e80011af235ec5108288820b26a473e40eda08639f403280a1093e094481e89a900a7009428c800110da014c17480eb0a6a411412d807305e213b4278902b206a45ec79440dd830211e425e80a081b303fc31182c50fc6) (q (ReplayFast.packedGroup 6 0x40d2022c003207a10e40358093208a0aac34b9034801300340048f7c8087000c81e801520720114021886b207e03fc48f404783da0d42022d039000640f4007903b0a3e00347be861f207e03fc277803d0a7e39f4435886f23ee1fa48018f290f7a06cc0bc829b1f3d010e001903d207e00ce67487fb0b86185a00ac00f2076000c81e800d00663df2008c00f2076000c81e800d1efa127c00a85bb002200ce2bb8587225a02f47cf4015893e000c81e800f207610e428f806b001a3df400084bb207e39f482180ff007e01e401281050f36468c2428669115640dc0f78b6100de40aa008c00f2072000c81e903f09de03fc81d904305da21b443591df19d208a43fd86690b862a72007c003207a024c0068f7d1d16160c81c804d086640fc07f851709de003c24f84b91cfa410c01e92f324de187c3cd87a50ca206444208873201e132c02181890d363f5c81a82c9022a07ac3d88b59087e0a54815400f801a160c7458531092a111400785eb00ad003e7b8904d0b0614c40068e8b0b821b3c30a4003801a3df40078ff500063ca4004c1bb0089000e0078ff5006641040f88003207e00cc2818501001240e46bc8d7b00ce06cc00880150f364bcc73e814f24450046001903f001e3fd401990410c46146c008903b01fe13b402387d70a7e12e402c8e7c8067004481d800f1fea00347be92cd0b0600cc24f84b91fae39f429485c30105019e0078ff501fe41040538623040d00ce2c18032809f019c0328f9f02f239f2008c00f1fea00447eb81eb011e02ac001903f09da002481c809b00020284250851900d603fc42440118006140c2808d791af6320405580010136013c07582e90bae40fc0049039094214640078ff501fe440c7cf81ed002215dc30e404f800640fc0049039094214640078ff501fe13b482086230a7e21b402c91df009e39f2055c003207e002481c84a10a32003c7fa80ff09da00347be852d09a6410405381f10c46081c29f81b3036a21a47eb82c5253e3e7a001c00f1fea002481c903f01fe02ac295852d2076410405384a103e2188c10381b31226000c73e40aba07e003c7fa8009207200347be80ab016e15dc2c1858720763e7c28c84a1197202f688c8e14816f02ac81f800f1fea00347be8047016e40ec87c87d72432170c25c8fd70a5239f205bc0ab001e00346bc80b71cfa244c02883f3017a189c0af8af10bae28f205ec0b71cfa014448980ab001e0034128815f0bd2185205bd03f0a32002481c843100d6011c05585f9001e3fd407f800d1efa013425f92f31a8e1e6c8d1819109361cec05b861f04a23f5c047811503d606d409d819b0f621e1c86f854f066618dc89f40b7a07e146403580ab001e3fd404d800d1efa000407582e9016e056c7eb40b7811e07ac0da83068157003c7fa903f01fe002481c904103e2188c05382070366244c73e84af0005029e00490390fce1f8c908801525e639f4053903b09721f5a053c00920721f9c90892f31cfa477c820804f81a2126a023c0092072127c25087d72075003e04d8001207e011c81d852b01d6026c81f804f030a011c81d852b2402410c0bb8f9f0cca002481c8e7d25e61e8c44791bb242212bc07d806505d2003c4df9034801f00040078303119e40dc42f902a810f40fc73e80fb00ca0004043903703f20a2c00788cf16c240aa023c0a7008d02a6276917a814f1464027808d001240e40c28e7d25e61e6c8d9921101f6019400087e5208218a412880cf1fae0ba404781f323c502360068f7d0226011a027c009207200543cd92f300bd00562bb80092072468c8d9849b2076160c0429040801300347be80091e520054055903b207e011407a81bb03723fd47eb81851cfa222c05b879b02ee3e7c16281292081002621e84ff00b602a400485b508e9002602d800109fe02f48ce823f0012013c91e85e90119013e06080a9093e40fc053804f015640ec73e80fb020a22ec28c904300b6000427f80bd0a5a14bc82081a3208a19a43428a49019a1a6c368408d800213fc8ce805b017a10f404684e48183016c00084ff017a467421e8d7b0bde271495540a980b6000427f80bd233a10f46bd846f06e60e8a053c05b000213fc05e919d087a026c25d846f074616dc36480c0811b0fcc6bc8af0810714c430e4045a07e03d40068f7d008a0234053857701aa40ec0419039030a00547fa8179207a3e7c2788e151aa602a2041c5190105035607a800d1efa011425c85830b1641047cf808502261f148fb917d18ba02a409e903909da158c02a8bae814f023481f80f5001a3df402280a7207612e43eb903d09e2145c05487a70f5e2104439854301aa06147458ff50c46410206ac61f09721f5c81e903f20721fec2e180d52082188c06cc1851fe903562988614814f40fc0068f7d008a14640539039010713d42508082814f40fc28c800d1efa0114053903d09e20d5c04140a7811a05e47cf81851fea12ec02a903f06ae10f481f8519001a3df4022808301b213b4820846f0a5a16cc30d408da07e03d40068f7d008a39f46729039011a123406a879b0f4a13b4278819110e640f404d8015015640ec28c85450c3e03748208251244e3f5c2e1848b014e3fd206ec8d3058a011c7fa40ab896a1f5a046d03f1cfa12cc8214085801a3df42bb858b151a3e7a027c09b0002) (ReplayFast.packedGroup 6 0x1bb41ea85bd008a1c9403f8065203e22f467385330dc6000a032c6c10dea012413e805f04fe01142e8805d021a1bb41ea85bd00fe16cc2dd85a701d6036c29987bf115d017e02e86c10dea043437683d50c5618a42de8049008a001410785b30b76169c69480eb00fe14bc62f850f250636fc16985d901b6009c3bf831c80bb1b0437a862b0c5216f40248045012a026c7ae823101ae4a0c169827d00ba001403f820f00ad0176012809b012a025c85190a1213e3f8413985c5130901668798057804a241447a89c113160a4c4d6405382aa427c0b08b70809316f4024404f882a06840918032809301243b9404d82f605ba024c20f17aa011402385bb030a061c2d380490ba220ca024c16d204a2f548b98301000a1efc627404781c2038c374404588ee02c41a9856d1b69010e4b489f4807b010c01e86c30bce136c1c1806d044a337435981a70e3606542ec80af042100f6022803d0d86010c02385e70c89011e0d280491bf101162f386c300861d6c02280e70bae011c024c7690e164472023c75b0bce1b0c269809b06421dc2022c72924b9010e02184d3013229ba021c6c311ae179c01e86c3008620ec0b786c30086179c3ad8771020e2d3a021c6c311ae1c241bf803d0bce1b0c614816e807b1b0c1f5803d0652010c17382df016a01bc378404380861b0c2f383eb0eb61dc494180b9007a011416788d6808b0ca438583eb01161b0c1718793016a22ac378404389a6026c1959004807b179c118803d0bce1d6c1f586c325c6176201ec0770172039a01bc0df01c621ea019c219056242b42558eba802b18e432e8d6f0701004e23b827f0d8249c454984470269003e500847f13dd003601b8023049d002e3a091eb250a450c1c08061175d002625a83808007134449f90db211d0006008849f001a3df40078e7d007e002c0048ff5000640f40498001096a40fc821903901f64bcc01e84ef004a10cc937879b0f4a19444208873201e12743fd818904b61a6c2e19035208a0b244068533125e410481b85ff012100460078e7d002240e41a380152082004c0068f7d001e39f401f800b010a445c3d0807c802b004c2c1800a802740fc001903d002240e40078e7d095e4bcc01e879b0f3a187c42080330ff61adc8204011801610ec0088577092a297c19780091fea02340bb800b0a62410481f85150cca3e7c009800f1cfa03ec8228003207a024c81591d905ee48a444886d48027002c29890411f3e07ec0078e7d01f641140748065000640f4049800d1efa004c3cd9211236606444bc80c9206e0dc46c6841308ba3f5a009c00f1cfa03ec00690291ef9004681f9043001e39f400584b3034203e40078e7d208612cc0068f7d007e03ec03c879b23664844012800b00123fd47bb81fb208214c4043400b80123fd40bb800f1cfa002c81d88d5001a3df401f8003207a40ec28f903f01f6445403c400b9f3e002c81f400f80120362005c4ed000640f40048ff509e213bc794903900b60f2409981b31fae002c07d805e801700347be8003207a40ec28f806b00123fd404981851cfa222c01f807901e21e6a004c00d1efa000400581f1207e002407f86231e52004c81c801509da35ac0d982070fce470c007903b0022028a007d03f00123ca40099039000200542768d6b00b602fc1f9800f000640f46bd843b00ba11c42f980ca802b013c005903f0c4603fc001903d0a4207c404984c700123ca40099039001e002c81f862301fe000c81e852103e200547cf80430022011482282f105ee40d48158239036615ba008d03b002205e44454011800640f421c921123be40fc07f800d1efa17340088ddf1cf9011621d858b14bd010e005903f0c4603fc001903d10da441a00ac00d1efa044c0099039001640fc31180ff000640f429081f10a8621b443791c30fd238540ab87e5041615dc1b8903b07fa35bc20c90368027003c0048f29001640fc3118003207a14840f8800d1efa10cc277803d1cfa0124013804d089e03fc29f886d10de211c3f48459040e04dc0d987bd151d003e005903f0c46000c81e80132076003c81c803d097239f2009c49f0026003c81c4013800640f421c800b207e188c07f852109de00f429f8e7d10da00448ef85cc801f127c0048f29001640fc31180ff03e2000425d81050fce21b4007820680230344005400f836603b46b5400ba082003c81d800b06ae40fa005c00d1efa41040058e7d007e03dc03c87a510e61e6c9088043001e40ec81f80091e52016c0088f9f03da004a008d04100860024794805b012a40fc00880150342003c81d8003207a147c21c800d1efa002c73e803f01ee01e43cd91a3090a1cec3d28873242201ac04980011af235ec00981eb04c607bc7eb9037024a3e644558395208a141c3368039042e1e1c08b8119140e1542009c095000640f428f806b0126000444a82e9002603ac81a8535208a01cc81580a90a81002e02180150022003c81d800100ea011c81f80091e52002c02981b31ad613b4001903d0c2e186c2e18535099e0114123400b8b66002a029c0091e5240fc07f8043008e015403a8003207a003c81d84390a3e01ac04980570a6a411402c90350556410c90e91df00a50166178810080af025407f8075000640f421c851f00d6024c00080eb05d21eec0ce92490fd2121405682ab0202))) (q (ReplayFast.packedGroup 6 0xee4004874f0002193400b81e70015005e23c876f0bea1414020804f02860b541368064801711dc8a1870f1f8609fc36080490e1a11e41dc8009065a174400087252506143c0b7800b20ce107c027814305aa09b42aa8017211900e601c87cb0102280a032cf3f1d7a0b7485b40638ba2010a030c0b10901017e54092ad0bc100de01b861a80274b1c009405da42e1dd4000805d0b7a2e8202ec027173601745ce868d0e9e28d453c82f305ca06fc468805880bb009c02e8ba1242e00045cd8a7905e625b403f86cb00b2234417282a880bb16f490b405b818e041c8ce866280b31dec3c18781177a074400285a70f060a943aa40578c821a2a029cbc313c62e8a026c12d18d6014c0268c6080a704b463583c3004e2ad42db83b90b5a41346168b1b188e319422a833110ad01362d68c470786009c55a85b70772450c6168b1b0e1e152c9388fc3089e08cc2b2887f104a2c2c5d94043816230aa00fc2c7003e2b02020c921031a0f8a01cc5770f96180401c403f84760a1a01cc5fb1415002e16c81db148d001e44c86fb000e1962004c6c125464134004800a8043001418e401f800a103a00cc00502e9005624f8236802708c4117400b8d820054951801308c6002a00bc0170002001457f877d1605005e1d38001085500563a0914317aa15f40ef4013a09a077c9424011876e373a007ccbb1bf612946f7400382ce029497d4001800611dc00a8bd50c724a8c25a80010e2209c434340018002003c2f184770c5a183c5fe89388007003c2f186c10006004c00885d90c1e2ff44d740118d824ab40084015801e178c00080450d8218b4307801a8027154c6df4011801e178c0018001008a2fc4316400f801e1b0438789c90d82003c387865d000616cc2dd804908de10ec0189129173e379432f87130e1a36fc2de8043002600040228725002a00142a38019004e090c4158c230b1a054467b877903164a7c64f839701d6256434a80110a2a0be418f82910f7e22944ed4015804e169c2d980030b761b04007870f0cba44a4024846f0b7a010c0008169031600642ca400f801e005436089c8802b1b0400780030b6616ec6f280430f721c9400985a7000616ec36085b31b7e003c02180010cba44a4013865f0b7a0124237827519ee062c94f804504862e7c4158de502a21de421d80310c9a1c841c68017000a0d54611838f12b21a542c680eb063e0bd428a87bf002a0a4401f89da802f004c000834d07c61dbc316400f80260db42d980030d8216ec00b8aad0086000400f800f253e258c0c5401f830605c438a80030e4a1c742d985bb002e340431c85a7070e011410d80430026007c365807f000a3ac484f90a3213642547d785210af219da00fc1310b66000c36085bb155a08cc2d385bd0086209c00f824b040a4a345eb401f8b7a16ec17e80430495003e2d980030d8216ec00b8aad04661c54392871d1a0218e42d38387008a086c31f863d0c5e36fc2de80430002007c01c85f100fe1344061802105fa053451581cd143628244f9800f0986114485e402180422f5c5f289ef17060b845804021829a28ac0e689f313aa28042288c36803f18e41c3821b0e3a0094010807f0402001411388d1103a009c1a1807f000a009404c834f003e1ab41ae83e51286239a010c095130628ac47a401f812a016200bcfeb0b7a16ec00c85bd0c72000c030816d00b618f42dd85b306b218fc0218001002e062c94f8301000a25649694017800601840b6805b0c7a16ec2d98359089e007c31c85a7070e18fc38e862f0d8216f40218013000201141d2862d0dda1dbc3668021076e005c2e887c3054601040c981af018a027c5a440499f1a197a010c023003a008412681411f52197a021c5bb00061b0439280430cbe2f0438a871d0e1e01542d98d0080871b043694041950a2a445598a9714522a8455584c3032d005e50d8a0113a228244f9840913a900567c28f831f0e3da403188d2802716ec0018045147a1b0437686f50a6a0ca400b80130b3624e400c801b06aa025400a40178d821bb429a86f5000616c4087827d02e62ab200ac07f00ad004e36080d30dd9000e0008327008a1b0400185a50b721dcc08783d50a6a005437440038006006418b83230b46004c15c4003808a000c5ea85d10d82005c7ba846b0175005e0018001064e01143608bd50bda03cc287400380020c9c7ae85ed008a1b0439280030ec6005c2878811121a10f456983a10a5a196c030803d10f6006c2e8916312560fd403f893f06ca3c5c96940178d820102001c001064e011436087250ca60104486400180be1b0437a810d0092011431586290b7a009c13e85d104fe1f1c9418abf0002013418b881080031b043768045000214bc9704001809209243608a1500ba18ac31488ef0c561b0437a804904fa017c13f87c72506011416485d1004e017408683d5000600041fa80171282010a00bc00300921b0437a85d10c5609f402f827f0f8e4a0c55f86ed0b7a14cc37187bf0b4e16ec62781d10385000602e8003009218ac36086f504fa017c13f87c725062afc138804505921bb41ea86290b7a1c9432681b3203e07540e488bd1982006429986e3093e00040e8878304a900063bc800100d2014c268869921b619ac45382f521323cdc84b80f5002d000e36086f5009209c413e805f00ba) (q (ReplayFast.packedGroup 6 0x329400b800505020c02008c023006600b43b283610046000c019800b0e4a1c8c008891b065213443498a5a8023004414180230e461ca46fd8e191b22373c33782128023004c008402b894e32d2009c00d0d9632ea008c023001a00cc01687670e461d942688011061e004a011c7070e061a0c00789cc8023003401987250e461c9c008400f8eca1c1c01680330fae1abc00687670e4a1c8c393827904e232fc65d8c950d96003c1e8801188da073c655400f8d96003401680330fae32c43928723122a483c6558c9d0ca21a7463e400d806600b400687d700061c8c3b2832906c210a40088c52801b01d4019800b1a0a00cc00584b3095637d2001c033001600b439287070e061c9c39482b70006003413f889d04e22a2c24c800f002f005c4768cac802f128c2558caa8007000c15b8033005a1d9c3b280170062008c13c828300a237240158d8b1c1a1c1c38187230e5237d4343866b0425008e0188003002e0adc019800b004632d46fa84ab1c1900c60018017056e00cc005801f1222008e0838033005a1d9c3b287d7122a142405f86d7004631a4019802d0e461c9c3e4401f806600b43b3876500a2007c015c7d7122a142200fc28304f200cc00587250e0e1c0c39187290d0e00ac6fd8dc504261a3c00f402b850600cc00587670ed21c8c3b28729094e373c0c083390272009623f8212802f00cc005802d0ece1c94393876519b6005c669846d07a2143c66a843d095211cc02a8c88802f00cc00584ad19c1000e04e82b70066002c01687670e4a1c9c3b28031006e00bc1e8846d0006005400b8caa802b12c42568cb480071c9439380330ece00b43b2809d056e00940188037005e0f4423687d705fe002c38387030ed21c8c13c8003002a073c54580890302123c1324003856e1d9c3b487230e4e1ca46f48de709e200ac0c0808913e6000c679402f80161d9c39287270eca37d425684b31bc600bc656403780620274019800b005a1d9c39287690e461c9c3b28e0d1bf60f442368def095e073c65d802b011100c6019800b08f200c403a84ab1a0900c604e80310066002c3b387250e4e1d947068cbb094200bc6f74031813a00cc00587670e4a1c9c3b284a3094e37a465a802f88da0a9c1408038804b0274019800b005a1d9c39287270eca00c423682a707a2009401784ab050200dc01cc05504a500de64e82bd192900c604e8033001600b43b38765006e00c41e88025094600ba018c0330e4a1c8c39381cf0d9600be6b882bd1b5900966b182bd1b45007601987250e4e1ca40178099003a00c404a84730652093c0128039006e334a01cc0330e4e1c943b2876703d2002c39181cf0ef62644228898c806f358415e8d9e804b0ca439380330e4a1d9404c870701361ad4012800b005a23fc48188fb13e223e201ac77b0031004603f86cb000a0042019c5bb0e462eea016c7230c15006e39187291452208451f4017896637a2009cc99195a19bc65f400b8b9216f444d40098012000436085ad006d00262d685bf08ee009c2e8872500161d6c004827d228614dc009803d02ba0c2c0d183f4802711dc004827d22861c3c938800b0a6e1c4c12486c107720c941968a150ba2005c009876f028e06543b9401788ee002413e91430e1e49c438886c1002e002c1dc832d004e000403180610162017c53e8f99042a164c0c5400988ee1b0400b8a15064a0ee4004826f07860a2200bc27f050633c47e1400b877211dc53186c1077200241b0800b142a11dc192826f065a009c2e880010e4a005c2db83c318161c4c38780491f8649c413f844f006a062c019801b008e171c709892307ce00b40a5882a80673b448578fbf2012164482c401b8802013c00d8032806b302c3879271089e11dc7e1827f0d82012438985b7002e0ee4004836100160cb42e8874f000219340b88f99006a0f84027801b215e00cc200403581760a5c01c82d521aa3b4416e8f4c802f011423b86c1142a0c941dc800904de2e6413e91430e1e49c4227827f00960d842e880010e4a19342db8017131237e40ec874f009e010400dc26d0782252c15982d5059a17ec02640178d82006a005c6c1142a11dc19283b9001209bc0058b990b7e11dc360800b04fa450c388832d0ba200043928017006a010c02f8215039246a201ac83b0429005e23b83b90d82002c13e8a6322861c3413f8009065a17443a780010e4a193400b8035007607042e38214806b1c9404a81d90069005e23b827f0d820ee400485d10e9e0004326805b002e10540e0803a802f11dc2e8827d22861c3c938800b065a00043b98613002e0852005c00b08ee0ee453140479f8617443608de5002e164a005c3c3001500ee23c804080171b0450a8477064a0ee4004826f22861c4c387804924e216dc00588fd0b7e00ec18589a1012e02648e9804707ce05a40e080710fb624d201dc6c10002009c50a8477077211e48a1870f009249c47e1827f0b6e002c2df88fd0e220cb42e8874f0c9a02fc01d81690316054c53e804180661004032403b88ee1b048a1870f009217440138a15077249c47e1827f0b6e002c2df88fd0012070400b859302d2062a00bc0010076324c14f400b8b7e00b423b91430e1e49c438891291272002c26992ae801700b423b832522861c3c7e1827f0ee61b0450a85d1065a08f47ea92710092) (ReplayFast.packedGroup 5 0x800f0006003400280070016005c00a8009002600643be8bb7176a00445794019804e29fa006c01504b2485a004c77f000f005c00380150011001e006800700250036002802715fa2f1c5448bc3066218c400b825900ba003461340018786000200bc5bf000100562de8000801716b400040098f0a00040048c73002a002c4cd8c74802b00042db8001001231cc90b800d004e29fc01783b9164200fc3ba8a5880230cc439e800d0fdd003e1dc8000800f268c0004005a09a0002001c009000306f40018031004e4adc5dd90c30efe0014000802110ea21fc3049205104a001c9168775001e00ac00b8014800f2eec000860918e21e240d692df026208cc11a802b0f2201ec3a940038062009c02e8019003a008c00f860b00522eec2a5873700021824002887510fe48143ca88250c6218cc00383cb1ff20a3c631800300490016305912b0051000e00086090046007c013801d00ba00c40028c710f1206b400881310b7608d4107801b1c1e0edc001846d1b85008e02e87750c16004c2a5801b004e00740188bbb00021824007823500464b74016856880632eec86180010b7600c2007c00f177500c60068608802f005c09b89e4805f001419a400f801e1822016c65710fe1bf496d4007800e1342015c00718a500a60038266804b001c49f4023800e24ea00fc007168500760038a868037001c51f4019800e2f3200bc007159d004600389e880171a3c005400798f200044c3877500221e0c00340118c9a234402c895f0021001e40e800705321dec90d801920622d12003c3cf18f2003c3bd85630f06290400c874f18f202cc0e8805911a20b9495b80070fd619343bd8052802b08d41ae4013a17e16f46be8ba88007000c16b40118f0631e42d980350016261c02e80110d2600a429c8a6880231cb43998afc801f000c438400d88aa002a001c937005a00cc005800d001e00440098533043a000c00a8caa80070a0c0198013005a003c8b980170036000c6e4401b806600b4007801302160a0c13f8533043a005c008801d00161d9c3918727095a36046b08dc10b8206040c281790c5a33cc68888ab06323742009c0170022003401987070e061a1c1948013195a37d413f801f005d004e0198011001a002c2538013196a0a0c6e440178022003c0068033001600b433e8279005632b2008c011001a09e465d4011801e0034019802d002245cc65d8dfb0506373c009c033001600b43918729004a0902008c00d19760a0c6e78003800a000c019802d0e060ca402b807f0035003e011800d0066002c393801104e209e413b800f1976)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39638 : (runProg 6 (evenMask 217) (s39638,get4 s39638 0) p39638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h64 h76 h79 h84 h96 h104 h108 h116 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39638 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R Z7459 u116 116),(R u1 Z3 1)⟩,⟨Z768,Z5027,Z768,Z768⟩,⟨Z1563,Z5718,Z1563,Z1563⟩,⟨Z2407,Z6652,Z2407,Z2407⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3716,(R (R Z7680 u104 104) u116 116),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1010 84),(R Z5346 u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1779,(R Z5862 u127 127),Z1779,Z1779⟩,⟨(R Z2660 u116 116),Z6810,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4236,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),Z5452,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1959,Z6176,Z1959,Z1959⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6901,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4506,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1368,(R Z5594 u96 96),Z1368,Z1368⟩,⟨(R u108 Z2217 108),Z6418,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7128,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3568,Z7543,(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z5193,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 Z1613 64),Z5753,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u64 Z2462 64),Z6715,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨Z263,Z3783,(R (R Z7761 u104 104) u116 116),Z263⟩,⟨Z1049,Z5380,Z1049,Z1049⟩,⟨Z1819,Z5986,Z1819,Z1819⟩,⟨(R (R Z2741 u54 54) u61 61),Z6833,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z4313,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1209 84),(R Z5493 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1992 7),Z6236,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2964 121),Z6950,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z631,(R Z4619 u127 127),Z631,Z631⟩,⟨Z1392,(R Z5615 u96 96),Z1392,Z1392⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6464,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3355,Z7220,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,Z7594,(R u1 Z38 1)⟩,⟨(R u84 Z901 84),(R (R Z5246 u96 96) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1695 65),(R Z5788 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),(R Z6743 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z297,Z3825,(R Z7801 u116 116),Z297⟩,⟨(R (R Z1098 u30 30) u54 54),Z5406,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1876,Z6028,Z1876,Z1876⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6855,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u76 Z469 76),Z4380,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1271 121),(R Z5517 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2053 u56 56),Z6304,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3046 121),(R Z7007 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4716,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u76 Z1436 76),(R Z5641 u96 96),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u108 Z2289 108),Z6538,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3418,(R Z7276 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3674,(R Z7624 u104 104),(R u65 Z71 65)⟩,⟨(R u84 Z945 84),Z5305,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1744,(R Z5827 u127 127),Z1744,Z1744⟩,⟨Z2611,Z6770,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z325 71),Z3881,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1125,Z5426,Z1125,Z1125⟩,⟨Z1914,(R Z6094 u116 116),Z1914,Z1914⟩,⟨(R u120 Z2855 120),Z6884,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4440 u96 96),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1320,Z5562,Z1320,Z1320⟩,⟨(R u121 Z2128 121),Z6370,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3198 126),Z7061,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z700,(R Z4982 u96 96),Z700,Z700⟩,⟨Z1496,(R Z5679 u127 127),Z1496,Z1496⟩,⟨Z2347,Z6600,Z2347,Z2347⟩,⟨Z3458,(R Z7360 u116 116),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3527,Z7471,(R u1 Z7 1)⟩,⟨Z782,Z5034,Z782,Z782⟩,⟨Z1569,Z5732,Z1569,Z1569⟩,⟨Z2425,Z6672,Z2425,Z2425⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3737,Z7734,(R u84 (R u76 Z187 76) 84)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5351 u96 96) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1791,Z5954,Z1791,Z1791⟩,⟨(R Z2664 u116 116),Z6815,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4254,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),Z5456,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1971 u104 104),Z6188,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2952 121),Z6923,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4536,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1375,(R Z5600 u96 96),Z1375,Z1375⟩,⟨(R u108 Z2223 108),Z6428,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3318,Z7137,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3575,(R (R Z7559 u104 104) u116 116),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z5206,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1623,Z5761,Z1623,Z1623⟩,⟨(R u108 Z2487 108),Z6721,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨Z269,Z3795,(R Z7771 u104 104),Z269⟩,⟨Z1062,Z5384,Z1062,Z1062⟩,⟨Z1825,Z5996,Z1825,Z1825⟩,⟨Z2758,Z6841,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z428 65),Z4324,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5501,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u7 Z1997 7),Z6252,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6961,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z646 u79 79),Z4632,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1398,(R Z5623 u96 96),Z1398,Z1398⟩,⟨(R u108 Z2276 108),(R Z6476 u104 104),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3373,Z7232,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z7598,(R u1 Z42 1)⟩,⟨(R u84 Z906 84),(R Z5267 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1703 65),Z5796,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),Z6751,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3837,(R (R Z7810 u104 104) u116 116),(R u7 Z306 7)⟩,⟨Z1103,(R Z5411 u127 127),Z1103,Z1103⟩,⟨Z1893,Z6040,Z1893,Z1893⟩,⟨(R u126 Z2816 126),Z6860,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4396,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1279 121),Z5530,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,(R Z6330 u104 104),Z2083,Z2083⟩,⟨(R u121 Z3059 121),Z7015,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z681,(R Z4924 u96 96),Z681,Z681⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5648 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6550 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3427,Z7297,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3689,Z7643,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z952 84),(R Z5314 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1754,(R Z5834 u127 127),Z1754,Z1754⟩,⟨Z2620,(R Z6774 u104 104),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z332 71),(R Z4072 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1129,(R Z5431 u96 96),Z1129,Z1129⟩,⟨Z1922,Z6116,Z1922,Z1922⟩,⟨(R Z2877 u127 127),Z6888,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4450 u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1337,Z5575,Z1337,Z1337⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6382 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3206 126),Z7072,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z704,(R Z4989 u96 96),Z704,Z704⟩,⟨(R u126 Z1533 126),Z5691,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2384 126),(R Z6610 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3472,Z7370,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3545,Z7492,(R u1 Z14 1)⟩,⟨Z799,(R Z5041 u127 127),Z799,Z799⟩,⟨Z1590,Z5738,Z1590,Z1590⟩,⟨Z2432,(R Z6688 u104 104),Z2432,Z2432⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3756,Z7741,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1025,Z5361,Z1025,Z1025⟩,⟨Z1805,Z5970,Z1805,Z1805⟩,⟨Z2674,Z6820,Z2674,Z2674⟩⟩,⟨⟨Z387,Z4272,Z387,Z387⟩,⟨(R u71 Z1175 71),(R Z5472 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1975,Z6202,Z1975,Z1975⟩,⟨(R u121 Z2956 121),(R Z6927 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z606,(R Z4588 u127 127),Z606,Z606⟩,⟨Z1384,(R Z5606 u96 96),Z1384,Z1384⟩,⟨Z2232,(R Z6442 u116 116),Z2232,Z2232⟩,⟨Z3323,(R Z7156 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,Z7572,(R u65 Z30 65)⟩,⟨Z859,(R Z5221 u127 127),Z859,Z859⟩,⟨(R u1 Z1663 1),(R Z5773 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),(R Z6726 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z287,Z3803,(R Z7780 u116 116),Z287⟩,⟨Z1073,Z5392,Z1073,Z1073⟩,⟨Z1834,Z6006,Z1834,Z1834⟩,⟨Z2767,(R Z6846 u116 116),Z2767,Z2767⟩⟩,⟨⟨Z440,Z4348,Z440,Z440⟩,⟨(R u57 Z1239 57),(R Z5508 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2021 71),Z6268,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),Z6976,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4648 u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5630 u96 96),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R u108 Z2280 108),Z6492,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3382,Z7258,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,Z7605,(R u65 Z62 65)⟩,⟨Z917,(R Z5284 u127 127),Z917,Z917⟩,⟨Z1723,Z5805,Z1723,Z1723⟩,⟨Z2576,Z6757,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z314 7),Z3859,(R Z7824 u104 104),(R u7 Z314 7)⟩,⟨Z1110,(R Z5418 u96 96),Z1110,Z1110⟩,⟨Z1898,Z6068,Z1898,Z1898⟩,⟨(R Z2846 u56 56),Z6866,(R Z2846 u56 56),(R Z2846 u56 56)⟩⟩,⟨⟨Z485,Z4416,Z485,Z485⟩,⟨Z1290,Z5540,Z1290,Z1290⟩,⟨(R u57 Z2099 57),(R Z6344 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u64 Z3078 64),(R Z7025 u116 116),(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z686,Z4950,Z686,Z686⟩,⟨Z1475,Z5658,Z1475,Z1475⟩,⟨Z2330,Z6570,Z2330,Z2330⟩,⟨Z3443,Z7301,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3694,Z7654,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z997 84),(R Z5326 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1761,Z5841,Z1761,Z1761⟩,⟨Z2634,Z6786,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z336 7),Z4104,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),(R Z5435 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1928,Z6136,Z1928,Z1928⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6892,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4462 u96 96),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1341,Z5582,Z1341,Z1341⟩,⟨(R u108 Z2175 108),(R Z6394 u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7076,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5001 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1545 126),(R Z5697 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2391 126),Z6628,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3495,(R Z7381 u116 116),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3551,Z7532,(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z5049,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z5745,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6710 u116 116),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3776,Z7751,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1041,(R Z5372 u127 127),Z1041,Z1041⟩,⟨Z1815,Z5978,Z1815,Z1815⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6824 u104 104),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u1 Z396 1),Z4300,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5484,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1984 7),Z6224,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2960 121),Z6938,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z620,Z4604,Z620,Z620⟩,⟨Z1388,(R Z5610 u96 96),Z1388,Z1388⟩,⟨Z2241,Z6452,Z2241,Z2241⟩,⟨Z3337,Z7179,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3606,Z7589,(R u65 Z34 65)⟩,⟨(R Z887 u20 20),(R Z5240 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1672 1),Z5781,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),Z6732,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z293,Z3818,Z7795,Z293⟩,⟨Z1077,Z5398,Z1077,Z1077⟩,⟨(R u108 Z1853 108),Z6020,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6850,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z460,Z4364,Z460,Z460⟩,⟨(R u57 Z1254 57),(R Z5513 u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2041,(R Z6288 u116 116),Z2041,Z2041⟩,⟨(R u57 Z3031 57),(R Z6996 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z657,Z4696,Z657,Z657⟩,⟨(R u84 Z1429 84),(R Z5634 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2285 108),(R Z6514 u104 104),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3388,Z7265,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,Z7615,(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R Z5297 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1734,(R Z5816 u127 127),Z1734,Z1734⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6762 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),Z3864,(R (R Z7835 u104 104) u116 116),(R u71 Z318 71)⟩,⟨Z1119,Z5422,Z1119,Z1119⟩,⟨Z1903,Z6080,Z1903,Z1903⟩,⟨(R Z2850 u56 56),Z6871,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4424 u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1312 u58 58),Z5551,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2121 121),Z6356,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7056,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z693,Z4971,Z693,Z693⟩,⟨Z1485,(R Z5671 u127 127),Z1485,Z1485⟩,⟨Z2342,(R Z6584 u104 104),Z2342,Z2342⟩,⟨Z3449,Z7323,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3710,(R Z7665 u116 116),(R Z163 u12 12)⟩,⟨(R u84 Z1002 84),(R Z5342 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1765,(R Z5852 u127 127),Z1765,Z1765⟩,⟨Z2656,Z6800,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z340 7),Z4216,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R Z5439 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6162 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),(R Z6896 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4469,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1351,(R Z5588 u96 96),Z1351,Z1351⟩,⟨Z2207,Z6410,Z2207,Z2207⟩,⟨Z3231,(R Z7090 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z722 7),(R Z5020 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1554,Z5712,Z1554,Z1554⟩,⟨Z2401,Z6644,Z2401,Z2401⟩,⟨Z3503,Z7427,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,Z7461,(R u1 Z4 1)⟩,⟨Z774,(R Z5028 u127 127),Z774,Z774⟩,⟨Z1564,(R Z5724 u127 127),Z1564,Z1564⟩,⟨Z2411,(R Z6656 u104 104),Z2411,Z2411⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3718,Z7698,(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1013 84),(R Z5347 u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1787,Z5864,Z1787,Z1787⟩,⟨(R Z2661 u116 116),Z6811,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4240,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),(R Z5453 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1960,Z6178,Z1960,Z1960⟩,⟨(R u121 Z2949 121),Z6919,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4508,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1372,(R Z5596 u96 96),Z1372,Z1372⟩,⟨(R u108 Z2220 108),Z6420,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7132 u104 104),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3569,(R Z7544 u116 116),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z5195 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1614,Z5754,Z1614,Z1614⟩,⟨Z2463,Z6716,Z2463,Z2463⟩⟩,⟨⟨Z265,Z3784,(R Z7766 u116 116),Z265⟩,⟨Z1051,(R Z5381 u127 127),Z1051,Z1051⟩,⟨Z1821,Z5988,Z1821,Z1821⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6834 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z4316,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1212 120),Z5497,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u7 Z1993 7),Z6240,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6951,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z632,(R Z4620 u127 127),Z632,Z632⟩,⟨Z1393,(R (R Z5616 u96 96) u127 127),Z1393,Z1393⟩,⟨(R u108 Z2273 108),Z6466,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3357,Z7221,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R Z7595 u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z903 84),Z5256,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1698 65),Z5791,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z6745,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z298,Z3830,(R Z7803 u104 104),Z298⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5407 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1879,Z6030,Z1879,Z1879⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6856,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z473,Z4384,Z473,Z473⟩,⟨(R u121 Z1274 121),(R Z5519 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2054 u56 56),Z6316,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3047 121),Z7009,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4720 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5642 u96 96) u127 127),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2295,Z6540,Z2295,Z2295⟩,⟨Z3422,(R (R Z7285 u104 104) u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z88,Z3675,(R (R Z7625 u104 104) u116 116),Z88⟩,⟨(R u84 Z947 84),Z5308,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1746,Z5828,Z1746,Z1746⟩,⟨(R Z2612 u116 116),Z6771,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3966,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1126,Z5427,Z1126,Z1126⟩,⟨Z1919,(R Z6096 u116 116),Z1919,Z1919⟩,⟨(R u120 Z2857 120),Z6885,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4442 u96 96),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1322,Z5564,Z1322,Z1322⟩,⟨Z2136,Z6374,Z2136,Z2136⟩,⟨(R u126 Z3199 126),Z7062,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z701,(R Z4984 u96 96),Z701,Z701⟩,⟨Z1497,Z5680,Z1497,Z1497⟩,⟨(R u126 Z2377 126),Z6602,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3469,Z7362,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3530,(R Z7472 u116 116),(R u1 Z11 1)⟩,⟨(R Z783 u12 12),(R Z5035 u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1574,Z5734,Z1574,Z1574⟩,⟨Z2427,(R Z6680 u104 104),Z2427,Z2427⟩⟩,⟨⟨Z194,Z3738,Z7735,Z194⟩,⟨(R (R u84 Z1021 84) u116 116),Z5353,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1797,Z5956,Z1797,Z1797⟩,⟨Z2665,(R Z6816 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z366 71),Z4260,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),Z5457,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1972 u104 104),Z6196,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2953 121),Z6924,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z593 76),Z4548,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1378,(R Z5601 u96 96),Z1378,Z1378⟩,⟨(R u108 Z2224 108),(R Z6430 u104 104),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3319,Z7142,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3581,Z7568,(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z5207 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u64 Z1624 64),Z5766,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u108 Z2493 108),Z6722,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨Z270,Z3799,(R Z7774 u116 116),Z270⟩,⟨Z1064,Z5388,Z1064,Z1064⟩,⟨Z1828,Z5998,Z1828,Z1828⟩,⟨Z2761,Z6842,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z430 65),Z4328,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1224 120),(R Z5502 u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u71 Z2016 71),Z6256,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,Z6973,Z3018,Z3018⟩⟩,⟨⟨(R Z647 u79 79),Z4636,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1401,(R (R Z5624 u96 96) u127 127),Z1401,Z1401⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6484,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3375,Z7248,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,Z7599,(R u1 Z43 1)⟩,⟨Z908,Z5275,Z908,Z908⟩,⟨(R u65 Z1704 65),Z5797,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2556,Z6752,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z308 7),Z3840,(R Z7817 u116 116),(R u7 Z308 7)⟩,⟨Z1105,Z5413,Z1105,Z1105⟩,⟨Z1894,Z6048,Z1894,Z1894⟩,⟨(R u126 Z2818 126),(R Z6861 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z480 76),Z4400,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1280 121),(R Z5531 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),(R Z6332 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3060 121),(R Z7017 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z683,(R Z4936 u127 127),Z683,Z683⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5649 u96 96) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2322,(R Z6552 u104 104),Z2322,Z2322⟩,⟨Z3428,Z7298,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3690,(R Z7650 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,Z5317,Z958,Z958⟩,⟨Z1757,(R Z5837 u127 127),Z1757,Z1757⟩,⟨Z2623,Z6776,Z2623,Z2623⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4082,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1132 7),(R Z5432 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1923,Z6120,Z1923,Z1923⟩,⟨(R u120 Z2908 120),Z6889,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4451 u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1338,(R Z5576 u127 127),Z1338,Z1338⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6384 u104 104),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z7073,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4990 u96 96) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1535 126),(R Z5692 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2386 126),(R Z6612 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3473,(R Z7372 u104 104),Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,Z7503,(R u1 Z15 1)⟩,⟨(R u76 Z802 76),Z5045,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5739,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2438,(R Z6702 u116 116),Z2438,Z2438⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3757,(R Z7743 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,Z5363,Z1032,Z1032⟩,⟨Z1808,Z5972,Z1808,Z1808⟩,⟨Z2680,Z6821,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z389 1),Z4274,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z5473,Z1182,Z1182⟩,⟨(R Z1976 u104 104),Z6208,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2957 121),Z6934,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z609,Z4592,Z609,Z609⟩,⟨Z1385,(R (R Z5607 u96 96) u127 127),Z1385,Z1385⟩,⟨Z2233,(R Z6444 u116 116),Z2233,Z2233⟩,⟨Z3326,(R Z7158 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,Z7577,(R u65 Z31 65)⟩,⟨Z864,(R Z5236 u96 96),Z864,Z864⟩,⟨(R u1 Z1666 1),Z5774,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z6728,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z288,Z3805,(R Z7785 u116 116),Z288⟩,⟨Z1074,Z5395,Z1074,Z1074⟩,⟨Z1837,Z6008,Z1837,Z1837⟩,⟨Z2769,Z6847,Z2769,Z2769⟩⟩,⟨⟨Z457,Z4352,Z457,Z457⟩,⟨(R u57 Z1242 57),(R Z5509 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2022 71),Z6272,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),(R Z6977 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z652,Z4668,Z652,Z652⟩,⟨(R u84 Z1422 84),(R (R Z5631 u96 96) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6500,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3384,Z7259,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R Z7607 u104 104),(R u65 Z64 65)⟩,⟨Z928,Z5287,Z928,Z928⟩,⟨Z1724,(R Z5806 u127 127),Z1724,Z1724⟩,⟨(R (R Z2581 u54 54) u58 58),Z6758,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z3861,(R (R Z7825 u104 104) u116 116),(R u7 Z315 7)⟩,⟨Z1113,Z5419,Z1113,Z1113⟩,⟨Z1899,Z6070,Z1899,Z1899⟩,⟨(R Z2847 u56 56),(R Z6867 u116 116),(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨Z491,(R Z4420 u127 127),Z491,Z491⟩,⟨Z1302,(R Z5541 u127 127),Z1302,Z1302⟩,⟨(R u121 Z2115 121),Z6348,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z3089 64),(R (R Z7029 u104 104) u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z689,(R Z4951 u127 127),Z689,Z689⟩,⟨Z1476,Z5661,Z1476,Z1476⟩,⟨Z2332,Z6572,Z2332,Z2332⟩,⟨Z3445,(R Z7302 u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3696,(R Z7658 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z998 84),Z5332,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1762,(R Z5842 u127 127),Z1762,Z1762⟩,⟨Z2651,(R Z6788 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z337 7),Z4114,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R Z5436 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1931,Z6138,Z1931,Z1931⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z6893,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4464 u96 96),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1346,(R Z5583 u127 127),Z1346,Z1346⟩,⟨(R u108 Z2177 108),Z6398,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u64 Z3219 64),(R Z7077 u104 104),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u7 Z716 7),Z5010,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1546 126),Z5698,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2393 126),Z6632,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3498,(R (R Z7390 u104 104) u116 116),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R Z7537 u116 116),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z5052,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5748,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6712 u116 116),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3778,(R Z7752 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,Z5375,Z1044,Z1044⟩,⟨Z1816,Z5980,Z1816,Z1816⟩,⟨Z2719,Z6826,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z398 1),Z4306,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1206 u56 56),(R Z5487 u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1986 7),(R Z6226 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),Z6939,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z621,Z4614,Z621,Z621⟩,⟨Z1389,(R Z5611 u96 96),Z1389,Z1389⟩,⟨(R u108 Z2269 108),Z6456,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3351,Z7181,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3610,Z7590,Z35⟩,⟨(R u84 Z892 84),(R Z5241 u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1689 65),(R Z5782 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2538 121),Z6733,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z294,Z3821,(R Z7796 u116 116),Z294⟩,⟨Z1079,Z5401,Z1079,Z1079⟩,⟨(R u108 Z1859 108),(R Z6022 u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z2803 126),(R Z6851 u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4368 u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1265 121),(R Z5514 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2048,Z6292,Z2048,Z2048⟩,⟨(R u57 Z3032 57),(R Z6999 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z663,Z4704,Z663,Z663⟩,⟨(R u76 Z1430 76),(R Z5636 u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z6516 u104 104),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3390,(R Z7267 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,(R Z7618 u104 104),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),Z5298,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1735,Z5818,Z1735,Z1735⟩,⟨Z2596,Z6764,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z319 71),Z3866,(R Z7842 u116 116),(R u71 Z319 71)⟩,⟨Z1121,Z5423,Z1121,Z1121⟩,⟨Z1905,(R Z6082 u104 104),Z1905,Z1905⟩,⟨Z2851,(R Z6875 u104 104),Z2851,Z2851⟩⟩,⟨⟨(R Z517 u12 12),(R Z4425 u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5558 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),Z6358,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7058,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z695,(R Z4979 u96 96),Z695,Z695⟩,⟨Z1487,Z5672,Z1487,Z1487⟩,⟨Z2344,Z6592,Z2344,Z2344⟩,⟨Z3451,Z7325,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3712,Z7666,(R Z164 u20 20)⟩,⟨(R u84 Z1004 84),(R Z5343 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1767,Z5855,Z1767,Z1767⟩,⟨Z2657,Z6806,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z341 7),Z4220,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),(R Z5441 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6164 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z6898,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4472,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1353,(R Z5589 u96 96),Z1353,Z1353⟩,⟨(R Z2210 u44 44),Z6412,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7092,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z723 7),Z5021,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1557,Z5715,Z1557,Z1557⟩,⟨Z2402,(R Z6646 u116 116),Z2402,Z2402⟩,⟨Z3505,Z7444,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,(R Z7463 u104 104),(R u1 Z5 1)⟩,⟨(R Z779 u12 12),Z5029,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1566,Z5725,Z1566,Z1566⟩,⟨Z2413,Z6664,Z2413,Z2413⟩⟩,⟨⟨(R u76 Z185 76),Z3722,(R Z7713 u104 104),(R u76 Z185 76)⟩,⟨(R u84 Z1017 84),(R Z5348 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1788,(R Z5868 u127 127),Z1788,Z1788⟩,⟨(R Z2662 u116 116),Z6812,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4248,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),Z5454,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1968,Z6182,Z1968,Z1968⟩,⟨(R u121 Z2950 121),Z6920,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4524,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1373,(R (R Z5597 u96 96) u127 127),Z1373,Z1373⟩,⟨(R u108 Z2221 108),Z6422,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7134,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3570,Z7545,(R u65 Z24 65)⟩,⟨(R u65 Z847 65),Z5198,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u64 Z1615 64),Z5759,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u64 Z2474 64),Z6718,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z267,Z3789,(R Z7768 u116 116),Z267⟩,⟨Z1054,Z5382,Z1054,Z1054⟩,⟨Z1822,Z5990,Z1822,Z1822⟩,⟨(R Z2745 u61 61),Z6839,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4318 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5498 u127 127),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u7 Z1995 7),Z6244,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6956,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z635,Z4624,Z635,Z635⟩,⟨Z1394,(R Z5618 u96 96),Z1394,Z1394⟩,⟨(R u108 Z2274 108),Z6468,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3359,(R Z7225 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,Z7596,(R u1 Z40 1)⟩,⟨(R u84 Z904 84),(R Z5257 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1700 65),Z5794,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),(R Z6746 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3833,(R Z7806 u116 116),(R u7 Z304 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5408,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1885,Z6032,Z1885,Z1885⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6857,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4390,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1276 121),(R (R Z5520 u96 96) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2055 u56 56),Z6324,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3048 121),Z7010,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z679,(R Z4730 u127 127),Z679,Z679⟩,⟨Z1447,(R Z5645 u96 96),Z1447,Z1447⟩,⟨Z2310,Z6542,Z2310,Z2310⟩,⟨Z3424,Z7294,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3677,Z7634,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z948 84),(R Z5309 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1750,(R Z5831 u127 127),Z1750,Z1750⟩,⟨Z2613,Z6772,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z328 71),Z4060,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1127,Z5429,Z1127,Z1127⟩,⟨Z1920,Z6100,Z1920,Z1920⟩,⟨(R u120 Z2858 120),Z6886,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4443 u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1331,(R Z5565 u127 127),Z1331,Z1331⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6376,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3204 126),(R Z7063 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z702,(R Z4985 u96 96),Z702,Z702⟩,⟨Z1498,Z5685,Z1498,Z1498⟩,⟨(R u126 Z2380 126),Z6604,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3470,Z7363,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3531,(R (R Z7481 u104 104) u116 116),(R u1 Z12 1)⟩,⟨(R u76 Z795 76),Z5038,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1576,Z5736,Z1576,Z1576⟩,⟨Z2428,(R (R Z6682 u104 104) u116 116),Z2428,Z2428⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3753,Z7738,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5354,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1799,Z5964,Z1799,Z1799⟩,⟨Z2668,Z6817,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z368 71),(R Z4262 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R Z5463 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1973 u104 104),Z6198,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2954 121),Z6925,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z599,(R Z4552 u127 127),Z599,Z599⟩,⟨Z1379,(R Z5602 u96 96),Z1379,Z1379⟩,⟨Z2226,(R Z6432 u104 104),Z2226,Z2226⟩,⟨Z3321,Z7149,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,Z7569,(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R Z5209 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u64 Z1625 64),(R Z5767 u127 127),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6724,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩⟩,⟨⟨Z271,Z3800,(R Z7777 u104 104),Z271⟩,⟨Z1070,(R Z5389 u127 127),Z1070,Z1070⟩,⟨Z1830,Z6002,Z1830,Z1830⟩,⟨Z2764,(R Z6843 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z431 65),Z4340,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5504,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u71 Z2018 71),Z6260,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),Z6974,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z649 u79 79),Z4644,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1407,(R Z5625 u96 96),Z1407,Z1407⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6486 u116 116),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3378,Z7251,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,Z7602,(R u1 Z44 1)⟩,⟨Z910,(R Z5276 u127 127),Z910,Z910⟩,⟨Z1706,Z5800,Z1706,Z1706⟩,⟨Z2560,Z6755,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z309 7),Z3854,(R Z7821 u116 116),(R u7 Z309 7)⟩,⟨Z1107,(R Z5414 u127 127),Z1107,Z1107⟩,⟨Z1895,Z6052,Z1895,Z1895⟩,⟨Z2825,Z6863,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z482 76),Z4404,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1282,Z5532,Z1282,Z1282⟩,⟨(R u57 Z2089 57),Z6340,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3069 u127 127),Z7019,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z684,(R Z4939 u96 96),Z684,Z684⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5652 u96 96) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2325,Z6560,Z2325,Z2325⟩,⟨Z3430,Z7299,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3691,Z7652,(R u71 (R u65 Z115 65) 71)⟩,⟨Z961,Z5318,Z961,Z961⟩,⟨Z1759,Z5838,Z1759,Z1759⟩,⟨Z2625,Z6783,Z2625,Z2625⟩⟩,⟨⟨Z334,Z4086,Z334,Z334⟩,⟨(R u7 Z1135 7),(R Z5433 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1924,Z6124,Z1924,Z1924⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6890,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4452 u96 96),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1339,Z5577,Z1339,Z1339⟩,⟨(R u108 Z2164 108),Z6390,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3208 126),Z7074,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4991,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1536 126),Z5694,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2388 126),Z6620,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3475,Z7377,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,(R Z7529 u116 116),(R u1 Z16 1)⟩,⟨(R (R Z808 u79 79) u96 96),(R Z5046 u127 127),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5741,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R Z2449 u79 79),(R Z6704 u116 116),(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3763,(R Z7746 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1034,Z5366,Z1034,Z1034⟩,⟨Z1813,Z5974,Z1813,Z1813⟩,⟨(R (R Z2689 u20 20) u56 56),Z6822,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u1 Z392 1),Z4284,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1184,Z5479,Z1184,Z1184⟩,⟨Z1977,Z6212,Z1977,Z1977⟩,⟨(R u121 Z2958 121),Z6936,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z615,Z4594,Z615,Z615⟩,⟨Z1386,(R Z5608 u96 96),Z1386,Z1386⟩,⟨Z2234,Z6446,Z2234,Z2234⟩,⟨Z3327,(R (R Z7165 u104 104) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,Z7578,(R u65 Z32 65)⟩,⟨Z882,(R Z5237 u96 96),Z882,Z882⟩,⟨(R u1 Z1668 1),Z5777,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2518 57),(R Z6729 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z289,Z3806,(R (R Z7789 u104 104) u116 116),Z289⟩,⟨Z1075,(R Z5396 u127 127),Z1075,Z1075⟩,⟨(R u108 Z1846 108),(R Z6010 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2770,Z6848,Z2770,Z2770⟩⟩,⟨⟨Z458,Z4356,Z458,Z458⟩,⟨(R u57 Z1248 57),(R Z5511 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2023 71),(R Z6276 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3029 57),Z6992,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z653,(R Z4670 u127 127),Z653,Z653⟩,⟨(R u76 Z1423 76),(R Z5632 u96 96),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6508,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3385,Z7262,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,Z7612,(R u65 Z65 65)⟩,⟨Z935,(R Z5291 u127 127),Z935,Z935⟩,⟨Z1726,Z5809,Z1726,Z1726⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6759 u104 104),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z3862,(R Z7830 u116 116),(R u7 Z316 7)⟩,⟨Z1114,Z5420,Z1114,Z1114⟩,⟨Z1900,Z6074,Z1900,Z1900⟩,⟨(R Z2848 u56 56),Z6868,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z493,(R Z4422 u96 96),Z493,Z493⟩,⟨(R (R Z1310 u30 30) u58 58),Z5549,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z6350,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7037,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z690,Z4964,Z690,Z690⟩,⟨Z1479,(R Z5662 u127 127),Z1479,Z1479⟩,⟨Z2334,Z6576,Z2334,Z2334⟩,⟨Z3446,Z7313,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z141,Z3707,Z7659,Z141⟩,⟨(R u84 Z999 84),(R Z5340 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1763,(R Z5846 u127 127),Z1763,Z1763⟩,⟨Z2652,Z6790,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z338 7),Z4116,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),(R Z5437 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1937,Z6144,Z1937,Z1937⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6894,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4466 u96 96) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1347,(R Z5586 u127 127),Z1347,Z1347⟩,⟨Z2187,Z6400,Z2187,Z2187⟩,⟨(R u64 Z3220 64),Z7086,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z5011 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1547 u96 96),(R Z5701 u127 127),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u126 Z2394 126),(R Z6634 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3500,Z7413,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,Z7539,(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R Z5053 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1611,(R Z5749 u127 127),Z1611,Z1611⟩,⟨(R (R Z2453 u79 79) u127 127),Z6713,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩⟩,⟨⟨Z247,Z3780,Z7753,Z247⟩,⟨Z1046,Z5376,Z1046,Z1046⟩,⟨Z1817,Z5982,Z1817,Z1817⟩,⟨Z2735,Z6829,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z415 65),Z4308,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5488,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u7 Z1987 7),(R Z6228 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z6940,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z623,Z4615,Z623,Z623⟩,⟨Z1390,(R Z5612 u96 96),Z1390,Z1390⟩,⟨(R u108 Z2270 108),Z6460,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3352,Z7185,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3611,Z7591,(R u1 Z36 1)⟩,⟨(R u84 Z894 84),(R Z5243 u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1692 65),Z5784,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z6735,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z295,Z3823,Z7797,Z295⟩,⟨Z1082,(R Z5402 u127 127),Z1082,Z1082⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6024 u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u126 Z2806 126),Z6853,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4372 u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1268 121),(R Z5515 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2051 u56 56),Z6294,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z3033 57),Z7001,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4707 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R Z5637 u96 96) u127 127),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6524,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3412,(R Z7273 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R Z7621 u116 116),(R u65 Z69 65)⟩,⟨(R Z942 u20 20),Z5301,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1739,Z5819,Z1739,Z1739⟩,⟨(R Z2607 u116 116),Z6766,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3868,(R (R Z7846 u104 104) u116 116),(R u71 Z321 71)⟩,⟨Z1123,Z5424,Z1123,Z1123⟩,⟨Z1908,(R Z6084 u104 104),Z1908,Z1908⟩,⟨(R u120 Z2852 120),(R (R Z6876 u104 104) u116 116),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4434 u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5559,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z6366,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7059,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z696,(R Z4980 u96 96),Z696,Z696⟩,⟨Z1490,Z5673,Z1490,Z1490⟩,⟨Z2345,(R Z6594 u116 116),Z2345,Z2345⟩,⟨Z3454,Z7336,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3713,(R Z7668 u104 104),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1007 84),(R Z5344 u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1770,Z5858,Z1770,Z1770⟩,⟨Z2658,Z6808,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z342 7),Z4224,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R (R Z5442 u96 96) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1956,Z6168,Z1956,Z1956⟩,⟨(R u57 Z2946 57),(R Z6899 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z584 76),Z4477,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1358,(R Z5591 u96 96),Z1358,Z1358⟩,⟨(R Z2212 u44 44),Z6414,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7097,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u7 Z725 7),Z5022,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1558,(R Z5716 u127 127),Z1558,Z1558⟩,⟨Z2404,(R Z6648 u116 116),Z2404,Z2404⟩,⟨Z3506,Z7453,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R Z7469 u104 104),(R u1 Z6 1)⟩,⟨(R Z780 u12 12),Z5032,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1568,(R Z5731 u127 127),Z1568,Z1568⟩,⟨Z2423,(R Z6668 u116 116),Z2423,Z2423⟩⟩,⟨⟨(R u84 Z186 84),Z3733,(R (R Z7725 u104 104) u116 116),(R u84 Z186 84)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5350 u96 96),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1790,(R Z5871 u127 127),Z1790,Z1790⟩,⟨(R Z2663 u116 116),(R Z6813 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4252 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),Z5455,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1969,Z6184,Z1969,Z1969⟩,⟨(R u121 Z2951 121),Z6922,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4528,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1374,(R Z5598 u96 96),Z1374,Z1374⟩,⟨(R u108 Z2222 108),Z6424,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3317,(R Z7135 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3572,(R Z7547 u104 104),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z5201,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 Z1616 64),(R Z5760 u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u108 Z2481 108),Z6719,(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨Z268,Z3793,Z7769,Z268⟩,⟨Z1058,Z5383,Z1058,Z1058⟩,⟨Z1824,Z5992,Z1824,Z1824⟩,⟨Z2757,Z6840,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z427 65),(R Z4320 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1220 84),Z5499,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1996 7),Z6248,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6957 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z644,Z4630,Z644,Z644⟩,⟨Z1395,(R Z5619 u96 96),Z1395,Z1395⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6472,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3372,Z7229,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,Z7597,(R u1 Z41 1)⟩,⟨(R u84 Z905 84),Z5261,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1701 65),(R Z5795 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2550 121),Z6748,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3835,(R Z7809 u104 104),(R u7 Z305 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5410,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1888,Z6036,Z1888,Z1888⟩,⟨(R u126 Z2815 126),(R Z6858 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z478 76),Z4392,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1277 121),Z5524,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2056 u56 56),Z6328,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z3058 121),Z7013,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z680,(R Z4732 u127 127),Z680,Z680⟩,⟨Z1461,(R (R Z5646 u96 96) u127 127),Z1461,Z1461⟩,⟨(R (R Z2316 u46 46) u61 61),Z6548,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3425,Z7295,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3679,Z7636,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z950 84),(R Z5312 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1752,Z5833,Z1752,Z1752⟩,⟨Z2619,Z6773,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z329 71),Z4068,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1128,(R Z5430 u127 127),Z1128,Z1128⟩,⟨Z1921,Z6112,Z1921,Z1921⟩,⟨Z2864,Z6887,Z2864,Z2864⟩⟩,⟨⟨Z535,(R Z4444 u96 96),Z535,Z535⟩,⟨Z1336,(R Z5571 u127 127),Z1336,Z1336⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6380,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z7070,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z703,(R Z4987 u96 96),Z703,Z703⟩,⟨Z1499,(R Z5686 u127 127),Z1499,Z1499⟩,⟨(R u126 Z2382 126),Z6606,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3471,Z7367,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3534,Z7491,(R u1 Z13 1)⟩,⟨(R u76 Z797 76),Z5040,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1577,(R Z5737 u127 127),Z1577,Z1577⟩,⟨Z2429,(R (R Z6684 u104 104) u116 116),Z2429,Z2429⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3754,(R Z7739 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z5356,Z1023,Z1023⟩,⟨Z1803,Z5968,Z1803,Z1803⟩,⟨Z2669,Z6819,Z2669,Z2669⟩⟩,⟨⟨(R Z386 u104 104),Z4266,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1174 71),Z5471,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1974 u104 104),Z6200,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2955 121),Z6926,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z602,Z4584,Z602,Z602⟩,⟨Z1381,(R Z5604 u96 96),Z1381,Z1381⟩,⟨Z2230,Z6440,Z2230,Z2230⟩,⟨Z3322,(R Z7153 u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3586,Z7571,(R u65 Z29 65)⟩,⟨(R u65 Z856 65),Z5220,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1659,Z5772,Z1659,Z1659⟩,⟨Z2507,Z6725,Z2507,Z2507⟩⟩,⟨⟨Z286,Z3801,Z7779,Z286⟩,⟨Z1072,Z5390,Z1072,Z1072⟩,⟨Z1831,Z6004,Z1831,Z1831⟩,⟨Z2766,Z6845,Z2766,Z2766⟩⟩,⟨⟨Z436,Z4342,Z436,Z436⟩,⟨Z1235,(R Z5505 u127 127),Z1235,Z1235⟩,⟨(R u71 Z2019 71),Z6264,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z6975,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z650,(R Z4646 u127 127),Z650,Z650⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5627 u96 96),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u108 Z2279 108),(R Z6488 u116 116),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3380,(R Z7255 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,(R Z7603 u116 116),(R u1 Z45 1)⟩,⟨Z915,Z5283,Z915,Z915⟩,⟨Z1712,(R Z5801 u127 127),Z1712,Z1712⟩,⟨Z2563,Z6756,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z310 7),Z3858,Z7822,(R u7 Z310 7)⟩,⟨Z1108,(R Z5417 u127 127),Z1108,Z1108⟩,⟨Z1897,Z6056,Z1897,Z1897⟩,⟨Z2836,(R Z6864 u104 104),Z2836,Z2836⟩⟩,⟨⟨Z484,Z4408,Z484,Z484⟩,⟨Z1288,Z5534,Z1288,Z1288⟩,⟨(R u57 Z2095 57),(R Z6342 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,(R Z7020 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z685,Z4942,Z685,Z685⟩,⟨(R (R Z1472 u30 30) u61 61),Z5656,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2326,(R Z6562 u116 116),Z2326,Z2326⟩,⟨Z3441,Z7300,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3692,Z7653,(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,Z5322,Z969,Z969⟩,⟨Z1760,Z5839,Z1760,Z1760⟩,⟨Z2632,Z6785,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z335 7),Z4100,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),(R Z5434 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1925,Z6128,Z1925,Z1925⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6891,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4456 u96 96),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1340,(R Z5580 u127 127),Z1340,Z1340⟩,⟨(R u108 Z2173 108),Z6392,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3209 126),Z7075,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z713 7),Z5000,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1544 126),Z5696,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2390 126),(R Z6622 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3489,(R Z7378 u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,Z7531,(R u1 Z17 1)⟩,⟨Z811,Z5047,Z811,Z811⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z5742 u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6708,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3775,(R Z7749 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1038,Z5371,Z1038,Z1038⟩,⟨Z1814,Z5976,Z1814,Z1814⟩,⟨(R (R Z2691 u20 20) u56 56),Z6823,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u1 Z395 1),Z4288,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1203 u20 20),(R Z5480 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1981 7),(R Z6216 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2959 121),Z6937,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z618,Z4596,Z618,Z618⟩,⟨Z1387,(R Z5609 u96 96),Z1387,Z1387⟩,⟨Z2235,Z6448,Z2235,Z2235⟩,⟨Z3328,Z7173,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3594,Z7588,(R u65 Z33 65)⟩,⟨(R Z885 u20 20),(R Z5239 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1669 1),(R Z5778 u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2522 57),Z6731,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z291,Z3809,(R Z7794 u116 116),Z291⟩,⟨Z1076,Z5397,Z1076,Z1076⟩,⟨Z1848,(R Z6012 u104 104),Z1848,Z1848⟩,⟨Z2771,Z6849,Z2771,Z2771⟩⟩,⟨⟨Z459,Z4362,Z459,Z459⟩,⟨(R u57 Z1250 57),(R Z5512 u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2024 u104 104),Z6284,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3030 57),Z6994,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z654,Z4688,Z654,Z654⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5633 u96 96),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6512,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3386,(R Z7263 u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R Z7613 u104 104),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),Z5296,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1729,(R Z5810 u127 127),Z1729,Z1729⟩,⟨(R (R Z2585 u54 54) u58 58),Z6761,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z3863,Z7831,(R u7 Z317 7)⟩,⟨Z1116,Z5421,Z1116,Z1116⟩,⟨Z1902,Z6076,Z1902,Z1902⟩,⟨(R Z2849 u56 56),(R Z6869 u104 104),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4423 u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5550 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2119 121),Z6352,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7055,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z692,(R Z4965 u127 127),Z692,Z692⟩,⟨Z1484,Z5670,Z1484,Z1484⟩,⟨Z2336,Z6580,Z2336,Z2336⟩,⟨Z3447,Z7322,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3708,Z7661,(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1001 84),(R Z5341 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1764,(R Z5849 u127 127),Z1764,Z1764⟩,⟨Z2655,(R Z6791 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z339 7),(R Z4204 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R Z5438 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6152 u104 104),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z6895,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z4468 u96 96) u127 127),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1349,(R Z5587 u96 96),Z1349,Z1349⟩,⟨Z2189,Z6404,Z2189,Z2189⟩,⟨(R u64 Z3221 64),Z7087,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z720 7),Z5019,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,(R Z5707 u127 127),Z1553,Z1553⟩,⟨Z2396,(R Z6636 u104 104),Z2396,Z2396⟩,⟨Z3501,(R Z7418 u104 104),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R Z7541 u104 104),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z5056 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1612,(R Z5752 u127 127),Z1612,Z1612⟩,⟨Z2454,Z6714,Z2454,Z2454⟩⟩,⟨⟨Z259,Z3782,(R Z7757 u116 116),Z259⟩,⟨Z1047,Z5378,Z1047,Z1047⟩,⟨Z1818,Z5984,Z1818,Z1818⟩,⟨(R (R Z2740 u54 54) u61 61),Z6830,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4312 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5492,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u7 Z1990 7),Z6232,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R Z6941 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z625,Z4616,Z625,Z625⟩,⟨Z1391,(R Z5613 u96 96),Z1391,Z1391⟩,⟨(R u108 Z2271 108),Z6462,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3353,Z7217,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R Z7592 u104 104),(R u1 Z37 1)⟩,⟨Z897,(R Z5245 u96 96),Z897,Z897⟩,⟨(R u65 Z1694 65),(R Z5785 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z6741,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z296,Z3824,(R Z7798 u104 104),Z296⟩,⟨Z1088,Z5404,Z1088,Z1088⟩,⟨Z1871,Z6026,Z1871,Z1871⟩,⟨(R u126 Z2807 126),(R Z6854 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4376,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1270 121),(R Z5516 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2052,Z6300,Z2052,Z2052⟩,⟨(R u57 Z3034 57),Z7006,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4708 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 Z1435 84),(R Z5639 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6536,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3413,Z7275,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,Z7622,(R u65 Z70 65)⟩,⟨Z943,(R Z5302 u127 127),Z943,Z943⟩,⟨Z1741,(R Z5822 u127 127),Z1741,Z1741⟩,⟨(R Z2608 u116 116),Z6767,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3875,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1124,Z5425,Z1124,Z1124⟩,⟨Z1911,Z6092,Z1911,Z1911⟩,⟨(R u120 Z2854 120),(R Z6881 u116 116),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z519,(R Z4436 u96 96),Z519,Z519⟩,⟨Z1319,Z5561,Z1319,Z1319⟩,⟨(R u121 Z2126 121),Z6368,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3197 126),Z7060,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z699,(R Z4981 u96 96),Z699,Z699⟩,⟨Z1495,Z5678,Z1495,Z1495⟩,⟨Z2346,(R Z6596 u116 116),Z2346,Z2346⟩,⟨Z3456,Z7353,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3715,Z7672,(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1008 84),(R Z5345 u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1773,(R Z5859 u127 127),Z1773,Z1773⟩,⟨Z2659,Z6809,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z343 7),Z4232,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),Z5447,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1957,Z6172,Z1957,Z1957⟩,⟨(R u57 Z2947 57),Z6900,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4494,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1363,(R Z5592 u96 96),Z1363,Z1363⟩,⟨(R u108 Z2216 108),Z6416,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7119,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z758,Z5025,Z758,Z758⟩,⟨Z1560,Z5717,Z1560,Z1560⟩,⟨Z2405,Z6650,Z2405,Z2405⟩,⟨Z3517,Z7458,Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39638 ok39638)
