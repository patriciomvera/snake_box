import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s26653 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864774695634141208) (lf 90117) (lf 90117)) (node (lf 8265006124671490523280) (lf 136347495727148) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 58829979639883) (lf 666607517547266056) (lf 58829979639883) (lf 58829979639883)) (lf 2023635)) (node (node (lf 1155085) (lf 1008892084880736284) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 900822185156345914) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 7453160222693544607756) (lf 14698569923) (lf 14698569923)) (lf 3326231)) (node (node (lf 117108525670547) (lf 123151745122344) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 1035933474257403968) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825607806998102042) (lf 747687704002871332) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3473749)) (node (node (lf 981871590655615122) (lf 126450683117608) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 55530505183301) (lf 8043744303011894837332) (lf 55530505183301) (lf 55530505183301)) (lf 1892455) (lf 1035911486239457304))) (node (node (node (lf 1335431) (lf 819738701776470040) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 7896107283534492270646) (lf 55528357437477) (lf 55528357437477)) (node (lf 12249052438445024641036) (lf 738665111585325064) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 2040055)) (node (node (lf 1187975) (lf 7379535384781250838556) (lf 1187975) (lf 1187975)) (node (lf 1958063) (lf 9150539925943575281722) (lf 1958063) (lf 1958063)) (node (lf 1761367) (lf 7453367388276404027404) (lf 1761367) (lf 1761367)) (lf 3260711)) (node (node (lf 84023517546404981246148614) (lf 1035930175722176552) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550824091) (lf 954873078876897352) (lf 12550824091) (lf 12550824091)) (node (lf 6510321693) (lf 828759099868315690) (lf 6510321693) (lf 6510321693)) (lf 3490145)) (node (node (lf 87971467575436) (lf 102261292744748) (lf 87971467575436) (lf 87971467575436)) (node (lf 98531217785703672605851654) (lf 1117009263874310228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1108016365720846502) (lf 954863185621057590))) (node (node (node (lf 13221601413) (lf 900803495069286424) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981061849222) (lf 8043735279319965663286) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040730831) (lf 1071957875511640072) (lf 16040730831) (lf 16040730831)) (lf 1007723)) (node (node (lf 3288604689) (lf 900805694495195164) (lf 3288604689) (lf 3288604689)) (node (lf 1466531) (lf 8043681241621995257920) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951430) (lf 6272631657866327261206) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3359035)) (node (node (lf 48929945346057) (lf 1008916274136809512) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581215) (lf 8486511190180933402696) (lf 1581215) (lf 1581215)) (node (lf 14967070935) (lf 7674737355146901635140) (lf 14967070935) (lf 14967070935)) (lf 3162479)) (node (node (lf 14966579355) (lf 109958276907052) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 1008926170010091610) (lf 1646665) (lf 1646665)) (lf 13282196221107966115880) (lf 109958276907015))) (node (node (node (lf 79791760533807327459983364) (lf 9150566928849641881624) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884478223274941366282) (lf 9150566945342316298294) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085524113) (lf 828743704692031500) (lf 123709085524113) (lf 123709085524113)) (lf 3178761)) (node (node (lf 1812127763) (lf 9150566931048665137180) (lf 1812127763) (lf 1812127763)) (node (lf 1396180759362289702) (lf 954868680830386240) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 53332287332425) (lf 7453250302382673575962) (lf 53332287332425) (lf 53332287332425)) (lf 3260743)) (node (node (lf 828746454143238280) (lf 116555346772008) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115221553312) (lf 1008923970718318668) (lf 106115221553312) (lf 106115221553312)) (lf 12986944728738332016672) (lf 3506553)) (node (node (lf 123705863954585) (lf 1117009263874179116) (lf 123705863954585) (lf 123705863954585)) (node (lf 4899512329) (lf 1117019159478976612) (lf 4899512329) (lf 4899512329)) (lf 16040911055) (lf 1035951068658057312)))) (node (node (node (node (lf 155659) (lf 1008889885857480728) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 837769592960401462) (lf 2886000675) (lf 2886000675)) (node (lf 120410416439491) (lf 675614716802023432) (lf 120410416439491) (lf 120410416439491)) (lf 1728691)) (node (node (lf 85771571798148) (lf 1116978477548240924) (lf 85771571798148) (lf 85771571798148)) (node (lf 3154468903) (lf 8265042167208377647162) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369429) (lf 828750301761896460) (lf 48933972369429) (lf 48933972369429)) (lf 3277083)) (node (node (lf 10268876933) (lf 837769590141796392) (lf 10268876933) (lf 10268876933)) (node (lf 12953526425) (lf 1116998268758081600) (lf 12953526425) (lf 12953526425)) (node (lf 120410684874907) (lf 828759099465662500) (lf 120410684874907) (lf 120410684874907)) (lf 3359067)) (node (node (lf 1286173) (lf 1117019159478976552) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 963886875604074580) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 6912794663) (lf 1035913683047514123))) (node (node (node (lf 1597603) (lf 9150422813661565763608) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 8486403093894271664182) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465223) (lf 7674593206973476683784) (lf 5436465223) (lf 5436465223)) (lf 2023639)) (node (node (lf 1302663) (lf 8043645193033766928412) (lf 1302663) (lf 1302663)) (node (lf 35737416605713) (lf 1008908577824047162) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232641470535) (lf 675621313871790100) (lf 52232641470535) (lf 52232641470535)) (lf 3195179)) (node (node (lf 118209782145171) (lf 105558217064488) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124077) (lf 8043744296414825070664) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 999900283755282474) (lf 1826911) (lf 1826911)) (lf 3424613)) (node (node (lf 2214846491) (lf 900825483422728236) (lf 2214846491) (lf 2214846491)) (node (lf 127007083520195) (lf 8265123247394833252438) (lf 127007083520195) (lf 127007083520195)) (lf 9076870067985174806694) (lf 963872583899070522))) (node (node (node (lf 73735) (lf 1116976278525280280) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 954863183674900534) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972615) (lf 7674737322161552801800) (lf 14966972615) (lf 14966972615)) (lf 1007677)) (node (node (lf 10805715085) (lf 981870486714155036) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 9150485886046581620800) (lf 12550824099) (lf 12550824099)) (node (lf 1108007568553853078) (lf 6494019608349008805910) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3506491)) (node (node (lf 10330573015638421454868) (lf 1117002666804314152) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1499311) (lf 109958277136456) (lf 1499311) (lf 1499311)) (node (lf 14967038159) (lf 936857580050448454) (lf 14967038159) (lf 14967038159)) (lf 3342703)) (node (node (lf 1318945) (lf 119852807847980) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 1035947767908565082) (lf 40136939708425) (lf 40136939708425)) (lf 13355992209000575352874) (lf 126450682920971))) (node (node (node (lf 110510650499205) (lf 1035911484024848408) (lf 110510650499205) (lf 110510650499205)) (node (lf 12483649698) (lf 1035927976699265078) (lf 12483649698) (lf 12483649698)) (node (lf 1728595) (lf 7674512144379207122956) (lf 1728595) (lf 1728595)) (lf 3326217)) (node (node (lf 14161191059) (lf 1035913683048103964) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 8043744292016778559552) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972287513) (lf 828755800662294560) (lf 48933972287513) (lf 48933972287513)) (lf 3342667)) (node (node (lf 50031738724379) (lf 117654455762984) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 1035947767908483148) (lf 5033746499) (lf 5033746499)) (lf 15101313184) (lf 3375485)) (node (node (lf 106113677893777) (lf 1117010363385823276) (lf 106113677893777) (lf 106113677893777)) (node (lf 5973286921) (lf 666609718919331852) (lf 5973286921) (lf 5973286921)) (lf 1712305) (lf 126450951569419)))) (node (node (node (node (lf 548883) (lf 954846689523761176) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 7822284278442500816950) (lf 15235063971) (lf 15235063971)) (node (lf 14631395522) (lf 6125039683181291503624) (lf 14631395522) (lf 14631395522)) (lf 958549)) (node (node (lf 253969) (lf 85767007600668) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 9150485882748046737466) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726246480931749908) (lf 828755799320117260) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3490077)) (node (node (lf 117108525670533) (lf 1008906378532012072) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 1008916274136842312) (lf 1531963) (lf 1531963)) (node (lf 120410617757850) (lf 828755801064947750) (lf 120410617757850) (lf 120410617757850)) (lf 3490139)) (node (node (lf 18143888187405) (lf 954863182198259756) (lf 18143888187405) (lf 18143888187405)) (node (lf 954873085387358340) (lf 981901274113589332) (lf 954873085387358340) (lf 954873085387358340)) (lf 131407143526599) (lf 123154362794024))) (node (node (node (lf 4630585349) (lf 8043645190834743672856) (lf 4630585349) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 963870381587398710) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989323) (lf 828755799051681800) (lf 6375989323) (lf 6375989323)) (lf 16577650871)) (node (node (lf 1695903) (lf 9150449837458353291292) (lf 1695903) (lf 1695903)) (node (lf 12953460911) (lf 102261695742010) (lf 12953460911) (lf 12953460911)) (node (lf 103367511405016791359471638) (lf 101165002588180) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3178801)) (node (node (lf 7896026205551489900678) (lf 1008911876090232872) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094009373) (lf 963880278534307912) (lf 4094009373) (lf 4094009373)) (node (lf 12913153249393488019486) (lf 101166881636400) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3309929)) (node (node (lf 6375596059) (lf 1116998268757737516) (lf 6375596059) (lf 6375596059)) (node (lf 127007486173379) (lf 1008923970986836054) (lf 127007486173379) (lf 127007486173379)) (lf 8121016393) (lf 1035933474257109003))) (node (node (node (lf 1122439) (lf 954846690597830680) (lf 1122439) (lf 1122439)) (node (lf 2751782921) (lf 963870382527004726) (lf 2751782921) (lf 2751782921)) (node (lf 53331750395977) (lf 999873890375893000) (lf 53331750395977) (lf 53331750395977)) (lf 1958111)) (node (node (lf 11879456905) (lf 1116978477548535836) (lf 11879456905) (lf 11879456905)) (node (lf 12013838485) (lf 1008911876090331200) (lf 12013838485) (lf 12013838485)) (node (lf 66526426882133) (lf 7674728322658879438870) (lf 66526426882133) (lf 66526426882133)) (lf 3408193)) (node (node (lf 101715631349911) (lf 6711509032) (lf 101715631349911) (lf 101715631349911)) (node (lf 175926223011888) (lf 1117002666804592712) (lf 175926223011888) (lf 175926223011888)) (lf 53332690018385) (lf 3424627)) (node (node (lf 53330676293661) (lf 7114162220) (lf 53330676293661) (lf 53330676293661)) (node (lf 5973286983) (lf 1117012562409242714) (lf 5973286983) (lf 5973286983)) (lf 13503516619794991923246) (lf 1008922873824018516))) (node (node (node (lf 7379382255801213173892) (lf 1116976278525526040) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538124898341) (lf 9150620988537844842550) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107586579) (lf 5682272791614206427148) (lf 6107586579) (lf 6107586579)) (lf 3244303)) (node (node (lf 12013756563) (lf 1116978477548781596) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 9150548936441364922432) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769369) (lf 909828290536620064) (lf 66526963769369) (lf 66526963769369)) (lf 3211601)) (node (node (lf 102815008792731) (lf 119853479051304) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235326147) (lf 1035951066443415628) (lf 15235326147) (lf 15235326147)) (lf 6913040483) (lf 3473789)) (node (node (lf 123705863905425) (lf 119853881704492) (lf 123705863905425) (lf 123705863905425)) (node (lf 114912455598217) (lf 87969185333280) (lf 114912455598217) (lf 114912455598217)) (lf 1007735) (lf 6862891440528599253016)))) (node (node (node (node (lf 1204357) (lf 1116976278525018136) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 864791191127326774) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 6272631650169745866760) (lf 42336231399437) (lf 42336231399437)) (lf 8121147447)) (node (node (lf 647179) (lf 7379517370382741323804) (lf 647179) (lf 647179)) (node (lf 1433771) (lf 1116994970222952506) (lf 1433771) (lf 1433771)) (node (lf 14295908500) (lf 792710506137124876) (lf 14295908500) (lf 14295908500)) (lf 3195173)) (node (node (lf 30238650343447) (lf 1116992771199516712) (lf 30238650343447) (lf 30238650343447)) (node (lf 11585104750433446281242) (lf 1117002666804346952) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6241869901) (lf 909828290939273254) (lf 6241869901) (lf 6241869901)) (lf 3318163)) (node (node (lf 85837127663781805736230924) (lf 100062672109612) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 116561655931012) (lf 1008922871877861460) (lf 116561655931012) (lf 116561655931012)) (lf 135805726941351) (lf 109960223064108))) (node (node (node (lf 11074084997) (lf 7822320290746845429784) (lf 11074084997) (lf 11074084997)) (node (lf 127005875298467) (lf 1035927976699068470) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 882806691161735176) (lf 7449862223) (lf 7449862223)) (lf 2040054)) (node (node (lf 2214731789) (lf 8043681221830785957916) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 1116994970223198266) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068487) (lf 828750302432985110) (lf 135804653068487) (lf 135804653068487)) (lf 3326257)) (node (node (lf 13745439023113) (lf 1116998268757737512) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953510063) (lf 8486484168583169130568) (lf 12953510063) (lf 12953510063)) (node (lf 123710025195679) (lf 936856486981271620) (lf 123710025195679) (lf 123710025195679)) (lf 3441003)) (node (node (lf 1319071) (lf 981894675969933356) (lf 1319071) (lf 1319071)) (node (lf 8486430125394151096454) (lf 117654858530902) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8120999977) (lf 1008916276754251848))) (node (node (node (lf 1122313) (lf 8265105198911463276568) (lf 1122313) (lf 1122313)) (node (lf 3288670217) (lf 8265123229802647207990) (lf 3288670217) (lf 3288670217)) (node (lf 123709085573321) (lf 6051198665889813790732) (lf 123709085573321) (lf 123709085573321)) (lf 3252619)) (node (node (lf 14027202705) (lf 8486457122796149047324) (lf 14027202705) (lf 14027202705)) (node (lf 11946721428) (lf 1116998268757835840) (lf 11946721428) (lf 11946721428)) (node (lf 53332287348761) (lf 828750302701420570) (lf 53332287348761) (lf 53332287348761)) (lf 3195205)) (node (node (lf 101715094446217) (lf 981901273039798312) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526449) (lf 116554944118860) (lf 12953526449) (lf 12953526449)) (lf 53332555735073) (lf 3375481)) (node (node (lf 87046201075363972919787536) (lf 1008922871206674476) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5436416069) (lf 1035951066711900256) (lf 5436416069) (lf 5436416069)) (lf 16040911055) (lf 1035945571099918422))) (node (node (node (lf 106507) (lf 864776894657396764) (lf 106507) (lf 106507)) (node (lf 33538124849165) (lf 864793389747929146) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295916691) (lf 6272568601973985820684) (lf 14295916691) (lf 14295916691)) (lf 3162391)) (node (node (lf 46731190542357) (lf 5100634152) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 9150566950839874437184) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961290) (lf 6494001601647080685604) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3342673)) (node (node (lf 120409073885339) (lf 123152013983784) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161633475) (lf 136347495727180) (lf 14161633475) (lf 14161633475)) (lf 15504007331) (lf 9060024331)) (node (node (lf 8264866511433774596240) (lf 123152416636972) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 114362699792520) (lf 6272523563778688778248) (lf 114362699792520) (lf 114362699792520)) (lf 811091) (lf 702645111867277336))))) (node (node (node (node (node (lf 155653) (lf 900803493189976088) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 1117019159478976556) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 5682272789415183171592) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023603)) (node (node (lf 42334217805837) (lf 85768618180636) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 7822320309438543102010) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 7674521151578461880332) (lf 14698569875) (lf 14698569875)) (lf 3490073)) (node (node (lf 14295408787) (lf 6711246888) (lf 14295408787) (lf 14295408787)) (node (lf 12953526455) (lf 105560230625344) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066955) (lf 8191102056431446442020) (lf 122610245066955) (lf 122610245066955)) (lf 3490133)) (node (node (lf 981886983952629915) (lf 7114358824) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 55531042054213) (lf 8265105231896812109908) (lf 55531042054213) (lf 55531042054213)) (lf 7986864231) (lf 1116976279532273688))) (node (node (node (lf 1597575) (lf 8486322012608304431128) (lf 1597575) (lf 1597575)) (node (lf 10773096719422698307588) (lf 8043681236124437119030) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12249052440094493409292) (lf 8191093033839028895752) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 16712130791)) (node (node (lf 1302673) (lf 9150422815860589019164) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 9150548933142830039098) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 882782498684698636) (lf 52232775721031) (lf 52232775721031)) (lf 3309863)) (node (node (lf 84023517546408279848181766) (lf 102261695397928) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550758555) (lf 8486457146985404858440) (lf 12550758555) (lf 12550758555)) (node (lf 6241820749) (lf 792726998811541546) (lf 6241820749) (lf 6241820749)) (lf 3514795)) (node (node (lf 86321998758028) (lf 1035930175722176556) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217821732469624815622) (lf 1035944469642133588) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1071983720075411622) (lf 963870384875814966))) (node (node (node (lf 11074183301) (lf 8486403077401597247512) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981531652230) (lf 8265096208204882935862) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893198023) (lf 7305793433487435923464) (lf 13893198023) (lf 13893198023)) (lf 1007707)) (node (node (lf 5436088337) (lf 9150485866255372320796) (lf 5436088337) (lf 5436088337)) (node (lf 1466515) (lf 900825485301841984) (lf 1466515) (lf 1466515)) (node (lf 999917328870719638) (lf 6493992586751244533782) (lf 999917328870719638) (lf 999917328870719638)) (lf 3391803)) (node (node (lf 18143619751945) (lf 109957874253864) (lf 18143619751945) (lf 18143619751945)) (node (lf 1532087) (lf 1008916274808094792) (lf 1532087) (lf 1532087)) (node (lf 122610245099679) (lf 891820484265033796) (lf 122610245099679) (lf 122610245099679)) (lf 3244399)) (node (node (lf 1302679) (lf 1117002666804314156) (lf 1302679) (lf 1302679)) (node (lf 44535120453701) (lf 8486511200076538052698) (lf 44535120453701) (lf 44535120453701)) (lf 61030076604459) (lf 109958276907019))) (node (node (node (lf 79791760605864921497911300) (lf 1008889886126374936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102266259726498) (lf 1008906378800791606) (lf 102266259726498) (lf 102266259726498)) (node (lf 14027399313) (lf 7231790286609372577804) (lf 14027399313) (lf 14027399313)) (lf 3227913)) (node (node (lf 10134659219) (lf 1008892085149630492) (lf 10134659219) (lf 10134659219)) (node (lf 1396180759362289686) (lf 8486457142587358347328) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 66526963769429) (lf 6125057710773940551712) (lf 66526963769429) (lf 66526963769429)) (lf 3293511)) (node (node (lf 828750302635278472) (lf 1117009263874179112) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1597507) (lf 1117010363385823308) (lf 1597507) (lf 1597507)) (lf 12986944727638820388896) (lf 3539321)) (node (node (lf 123708011454623) (lf 981902372551442476) (lf 123708011454623) (lf 123708011454623)) (node (lf 5973352521) (lf 136347495776356) (lf 5973352521) (lf 5973352521)) (lf 16040911023) (lf 1035951066443415563)))) (node (node (node (node (lf 286731) (lf 83569594925080) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 9150422830154240180278) (lf 11208532131) (lf 11208532131)) (node (lf 119860593516738) (lf 5903651732698609958920) (lf 119860593516738) (lf 119860593516738)) (lf 135255098540210)) (node (node (lf 9664831620) (lf 837755296490553372) (lf 9664831620) (lf 9664831620)) (node (lf 7449468971) (lf 900822186766958650) (lf 7449468971) (lf 7449468971)) (node (lf 46734814781461) (lf 720652912099065868) (lf 46734814781461) (lf 46734814781461)) (lf 3375389)) (node (node (lf 117108257235077) (lf 100060658843688) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711688377) (lf 954873077803089992) (lf 16711688377) (lf 16711688377)) (node (lf 122060489244874) (lf 792723700276658212) (lf 122060489244874) (lf 122060489244874)) (lf 3391835)) (node (node (lf 18143888236565) (lf 136347495776296) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853827) (lf 9150548947436481200212) (lf 117111478853827) (lf 117111478853827)) (lf 56631493189671) (lf 105562176487464))) (node (node (node (lf 873787397950718084) (lf 7379562404179991855128) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003282983) (lf 900819988146356278) (lf 56628003282983) (lf 56628003282983)) (node (lf 6376005711) (lf 747672310840082440) (lf 6376005711) (lf 6376005711)) (lf 2023607)) (node (node (lf 1433735) (lf 864776897073512476) (lf 1433735) (lf 1433735)) (node (lf 91880723694654925561987088) (lf 1008908578226700346) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641372183) (lf 693635712381304852) (lf 52232641372183) (lf 52232641372183)) (lf 3391789)) (node (node (lf 6715326495144419672198) (lf 954868679756480552) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094124061) (lf 8265105225299742343240) (lf 4094124061) (lf 4094124061)) (node (lf 53332690034775) (lf 7453367404769078444074) (lf 53332690034775) (lf 53332690034775)) (lf 3457381)) (node (node (lf 2214846487) (lf 963875879145439276) (lf 2214846487) (lf 2214846487)) (node (lf 118211393167559) (lf 981902373222563926) (lf 118211393167559) (lf 118211393167559)) (lf 8121016421) (lf 1035930175722176523))) (node (node (node (lf 188423) (lf 7896161310237346398232) (lf 188423) (lf 188423)) (node (lf 2751782949) (lf 9150539923744552026166) (lf 2751782949) (lf 2751782949)) (node (lf 16040714439) (lf 891787498916200456) (lf 16040714439) (lf 16040714439)) (lf 761917)) (node (node (lf 11879456909) (lf 1008892084881031196) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 954868679756578880) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 909828289865531414) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522875)) (node (node (lf 88520954929301) (lf 116553870311464) (lf 88520954929301) (lf 88520954929301)) (node (lf 1499295) (lf 1117002666804543560) (lf 1499295) (lf 1499295)) (lf 14967038111) (lf 3482023)) (node (node (lf 53330676293663) (lf 123151745384492) (lf 53330676293663) (lf 53330676293663)) (node (lf 48933703852103) (lf 119853881786458) (lf 48933703852103) (lf 48933703852103)) (lf 13355992207350703931434) (lf 136347495530503))) (node (node (node (lf 110511187370117) (lf 83569998069784) (lf 110511187370117) (lf 110511187370117)) (node (lf 102266259726498) (lf 100062672486454) (lf 102266259726498) (lf 102266259726498)) (node (lf 5839167571) (lf 666609716570521612) (lf 5839167571) (lf 5839167571)) (lf 3178765)) (node (node (lf 10403111059) (lf 85769021325340) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 8265105220901695832128) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865689) (lf 765699903489130528) (lf 66526426865689) (lf 66526426865689)) (lf 3457357)) (node (node (lf 85231410240267290920763402) (lf 1035945568885194792) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13356277955) (lf 119853881704524) (lf 13356277955) (lf 13356277955)) (lf 123709957996704) (lf 3391869)) (node (node (lf 123705863938193) (lf 1008926169741606956) (lf 123705863938193) (lf 123705863938193)) (node (lf 114912455614661) (lf 720652914045222924) (lf 114912455614661) (lf 114912455614661)) (lf 15973613744) (lf 1117019160485757030)))) (node (node (node (node (lf 548899) (lf 963853888912719896) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 7896071254737473241142) (lf 11476983971) (lf 11476983971)) (node (lf 119860593516738) (lf 828750301493461000) (lf 119860593516738) (lf 119860593516738)) (lf 2023543)) (node (node (lf 385041) (lf 954848888547016732) (lf 385041) (lf 385041)) (node (lf 1450159) (lf 1008908577555447866) (lf 1450159) (lf 1450159)) (node (lf 102762974726248130400518164) (lf 7453250294686092181516) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3522845)) (node (node (lf 14295474325) (lf 100062269456424) (lf 14295474325) (lf 14295474325)) (node (lf 33539064422427) (lf 109957874286664) (lf 33539064422427) (lf 33539064422427)) (node (lf 999919527894007962) (lf 7453250308979743342630) (lf 999919527894007962) (lf 999919527894007962)) (lf 3539291)) (node (node (lf 85837127663781805736280084) (lf 981884780365135916) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 109964384813188) (lf 9150566961834990714964) (lf 109964384813188) (lf 109964384813188)) (lf 131407143526567) (lf 9060515880))) (node (node (node (lf 4630618117) (lf 864774698050256920) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 981884780365316150) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731147) (lf 765686709349597192) (lf 7449731147) (lf 7449731147)) (lf 2039929)) (node (node (lf 1695919) (lf 900805692481929244) (lf 1695919) (lf 1695919)) (node (lf 12953460881) (lf 1116994970223149114) (lf 12953460881) (lf 12953460881)) (node (lf 122609976631495) (lf 7674755343157132083220) (lf 122609976631495) (lf 122609976631495)) (lf 3211569)) (node (node (lf 7896026205551422750854) (lf 105559827677224) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953542831) (lf 9150548940839411433544) (lf 12953542831) (lf 12953542831)) (node (lf 12913148743045081579550) (lf 1071957878195994672) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3342697)) (node (node (lf 6375596055) (lf 109956263641132) (lf 6375596055) (lf 6375596055)) (node (lf 127008023044291) (lf 1008923971389489238) (lf 127008023044291) (lf 127008023044291)) (lf 8121016361) (lf 1116998269764829248))) (node (node (node (lf 1237127) (lf 8486457120597125791768) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 8486466144289054965814) (lf 26940786647049) (lf 26940786647049)) (node (lf 101553310987325458780586000) (lf 5534689831825006821388) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16510730462)) (node (node (lf 14026940553) (lf 8043735265026314502172) (lf 14026940553) (lf 14026940553)) (node (lf 12416491669) (lf 105559827775552) (lf 12416491669) (lf 12416491669)) (node (lf 48934106603545) (lf 882787996242837526) (lf 48934106603545) (lf 48934106603545)) (lf 3440961)) (node (node (lf 101715094462601) (lf 126450682921000) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223011872) (lf 963886874261880908) (lf 175926223011872) (lf 175926223011872)) (lf 53332690018337) (lf 3506547)) (node (node (lf 53330676293657) (lf 136347495530540) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933166964745) (lf 1035951066443448416) (lf 48933166964745) (lf 48933166964745)) (lf 1648378493627121710) (lf 1035944471588290644))) (node (node (node (lf 900799099506311300) (lf 85764860084252) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741897609229) (lf 1116992771199942710) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 5903633720499123699724) (lf 14430150867) (lf 14430150867)) (lf 3260687)) (node (node (lf 14161240211) (lf 100059182366760) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 8265123235300205346880) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426767385) (lf 101165807894560) (lf 66526426767385) (lf 66526426767385)) (lf 3244369)) (node (node (lf 120407194837147) (lf 1035947767908483112) (lf 120407194837147) (lf 120407194837147)) (node (lf 13624729795) (lf 1117015860944044108) (lf 13624729795) (lf 13624729795)) (lf 7181475939) (lf 3506557)) (node (node (lf 123708011454617) (lf 1117012562409111596) (lf 123708011454617) (lf 123708011454617)) (node (lf 114362699792580) (lf 130850138996824) (lf 114362699792580) (lf 114362699792580)) (lf 974931) (lf 7084252369413516525592)))) (node (node (node (node (lf 1335429) (lf 7379517368183718068248) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 9150449851752004452406) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 6493992579054663139336) (lf 44535388872717) (lf 44535388872717)) (lf 7986798679)) (node (node (lf 647199) (lf 819740900799725596) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 8265096210403906191418) (lf 16040452267) (lf 16040452267)) (node (lf 117112082825364) (lf 882806691430170636) (lf 117112082825364) (lf 117112082825364)) (lf 3162407)) (node (node (lf 47832447000599) (lf 864793387331960872) (lf 47832447000599) (lf 47832447000599)) (node (lf 11585104750433446215706) (lf 7896161336625625464904) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 6241869853) (lf 101166210547750) (lf 6241869853) (lf 6241869853)) (lf 3342687)) (node (node (lf 88521223397525) (lf 1116992771199516716) (lf 88521223397525) (lf 88521223397525)) (node (lf 1630279) (lf 9150593983432754987092) (lf 1630279) (lf 1630279)) (lf 131407143297191) (lf 126450682658827))) (node (node (node (lf 13221568645) (lf 7896107267041817853976) (lf 13221568645) (lf 13221568645)) (node (lf 127005875364007) (lf 100062672289846) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448523) (lf 909828288926007304) (lf 14027448523) (lf 14027448523)) (lf 16712122552)) (node (node (lf 2214731785) (lf 8265042150715703230492) (lf 2214731785) (lf 2214731785)) (node (lf 3691405347) (lf 900825483691229248) (lf 3691405347) (lf 3691405347)) (node (lf 122609976533143) (lf 7453205264187376533526) (lf 122609976533143) (lf 122609976533143)) (lf 3359031)) (node (node (lf 48929945346069) (lf 109956263641128) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953510047) (lf 981894677043822664) (lf 12953510047) (lf 12953510047)) (node (lf 15101321431) (lf 107764488273988) (lf 15101321431) (lf 15101321431)) (lf 3457387)) (node (node (lf 14966595743) (lf 1008916274136809516) (lf 14966595743) (lf 14966595743)) (node (lf 8486466154191170060422) (lf 1117010363385938006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 6778593321) (lf 1008916274136809483))) (node (node (node (lf 22541129293829) (lf 963853889852588056) (lf 22541129293829) (lf 22541129293829)) (node (lf 1400875) (lf 981884781036519478) (lf 1400875) (lf 1400875)) (node (lf 14027448521) (lf 6124985642184786214924) (lf 14027448521) (lf 14027448521)) (lf 3318163)) (node (node (lf 7674638256168252833928) (lf 9150539909450900865052) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12349374612) (lf 7896161332227578953792) (lf 12349374612) (lf 12349374612)) (node (lf 66526426882121) (lf 720660608680460314) (lf 66526426882121) (lf 66526426882121)) (lf 3162439)) (node (node (lf 101715631349897) (lf 1008922871206674472) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526433) (lf 1035944469373550668) (lf 12953526433) (lf 12953526433)) (lf 53332287299617) (lf 3408249)) (node (node (lf 88521357631641) (lf 116554944118828) (lf 88521357631641) (lf 88521357631641)) (node (lf 44535120437257) (lf 9150621011627589025888) (lf 44535120437257) (lf 44535120437257)) (lf 16040911023) (lf 1035945568885194763))) (node (node (node (lf 221195) (lf 900805692213231644) (lf 221195) (lf 221195)) (node (lf 11068316686594672508964) (lf 8486367067296275890234) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14698602707) (lf 6493929530858903093260) (lf 14698602707) (lf 14698602707)) (lf 3227927)) (node (node (lf 10268876947) (lf 116553870049320) (lf 10268876947) (lf 10268876947)) (node (lf 12282290327) (lf 1008911876358930496) (lf 12282290327) (lf 12282290327)) (node (lf 104576584825608357357961242) (lf 828753601907441700) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3375445)) (node (node (lf 120409073901723) (lf 1035951066443415592) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235375299) (lf 126450951569484) (lf 15235375299) (lf 15235375299)) (lf 126459072495778) (lf 126452897726475)) (node (node (lf 8265006124671624773784) (lf 1117015860944044076) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 114362699776136) (lf 6493884492663606050824) (lf 114362699776136) (lf 114362699776136)) (lf 679987) (lf 9150287705672744402968))))) (node (node (node (node (node (lf 286725) (lf 83567984312344) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 136347495776300) (lf 2617548835) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 5903633718300100444168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1859795)) (node (node (lf 81000833945388945089052676) (lf 1035913683047612444) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 7896107285733515526202) (lf 3288719399) (lf 3288719399)) (node (lf 8043744303020015894674) (lf 693631314334793740) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3195163)) (node (node (lf 10537345173) (lf 126450682658856) (lf 10537345173) (lf 10537345173)) (node (lf 12416639129) (lf 1116998268758032448) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066907) (lf 828755800930730020) (lf 122610245066907) (lf 122610245066907)) (lf 3359063)) (node (node (lf 981886983818403986) (lf 136347495727144) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 55531042086981) (lf 963886875201421396) (lf 55531042086981) (lf 55531042086981)) (lf 7449927751) (lf 900805696441352220))) (node (node (node (lf 1335443) (lf 9150404799263056248856) (lf 1335443) (lf 1335443)) (node (lf 11074289796) (lf 8265042165009354391606) (lf 11074289796) (lf 11074289796)) (node (lf 1695823) (lf 6494001586253917896712) (lf 1695823) (lf 1695823)) (lf 16712130775)) (node (node (lf 1433745) (lf 7379562406379015110684) (lf 1433745) (lf 1433745)) (node (lf 35737416622125) (lf 981886980462428218) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232775720983) (lf 6124994653782087483412) (lf 52232775720983) (lf 52232775720983)) (lf 3326247)) (node (node (lf 84023517546408279781031942) (lf 1116994970222805032) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 102816283967642) (lf 954873079279550536) (lf 102816283967642) (lf 102816283967642)) (node (lf 6241820701) (lf 909828291207708714) (lf 6241820701) (lf 6241820701)) (lf 3375461)) (node (node (lf 87971467526284) (lf 102261695397932) (lf 87971467526284) (lf 87971467526284)) (node (lf 98531217821735768226848774) (lf 9150621005030519259220) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1108012517094375590) (lf 100064618692662))) (node (node (node (lf 13221666949) (lf 900803495471939608) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 954863183272247350) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972619) (lf 7674728314962298044424) (lf 14966972619) (lf 14966972619)) (lf 1007675)) (node (node (lf 5436219409) (lf 954848888547278876) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 8486403099391829803072) (lf 12282388643) (lf 12282388643)) (node (lf 1108007568553951382) (lf 6272640665065582018582) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3440955)) (node (node (lf 48929945329673) (lf 1035937872303685672) (lf 48929945329673) (lf 48929945329673)) (node (lf 1532079) (lf 9150593976835685220424) (lf 1532079) (lf 1532079)) (node (lf 14967070927) (lf 909834882774548548) (lf 14967070927) (lf 14967070927)) (lf 3285391)) (node (node (lf 14966579351) (lf 116553870311468) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964805) (lf 1008926170412744794) (lf 48933166964805) (lf 48933166964805)) (lf 13355992209000575549514) (lf 1117002667811340360))) (node (node (node (lf 79791760605869319544422404) (lf 8486511163792654336024) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11678343330) (lf 8486511180285328752694) (lf 11678343330) (lf 11678343330)) (node (lf 15101206673) (lf 7305577262904345001996) (lf 15101206673) (lf 15101206673)) (lf 3260681)) (node (node (lf 10403094675) (lf 8486511165991677591580) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 954868681233039424) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287332377) (lf 738678305724858400) (lf 53332287332377) (lf 53332287332377)) (lf 3342663)) (node (node (lf 828750302635262088) (lf 981902372551442472) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4765294659) (lf 1008926169741606988) (lf 4765294659) (lf 4765294659)) (lf 123710025113761) (lf 3187075)) (node (node (lf 106113677893785) (lf 1008923970718318636) (lf 106113677893785) (lf 106113677893785)) (node (lf 48933703852041) (lf 1117019159479009382) (lf 48933703852041) (lf 48933703852041)) (lf 1958097) (lf 1117015861950873696)))) (node (node (node (node (lf 548875) (lf 1035911484024356888) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 7379562420672666271798) (lf 11476967587) (lf 11476967587)) (node (lf 13826089154) (lf 693629115311538184) (lf 13826089154) (lf 13826089154)) (lf 991349)) (node (node (lf 10470162573) (lf 864776894657429532) (lf 10470162573) (lf 10470162573)) (node (lf 7449468967) (lf 8486403096093294919738) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632900) (lf 738667310608580620) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3440925)) (node (node (lf 14295441557) (lf 954863182198259752) (lf 14295441557) (lf 14295441557)) (node (lf 16711622809) (lf 963880277192048712) (lf 16711622809) (lf 16711622809)) (node (lf 122060489244826) (lf 101166076330020) (lf 122060489244826) (lf 122060489244826)) (lf 3440987)) (node (node (lf 18143888236557) (lf 900819985864507436) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111478853765) (lf 8265123246295321624660) (lf 117111478853765) (lf 117111478853765)) (lf 61029808136231) (lf 109960223064104))) (node (node (node (lf 1089541) (lf 7822284261949826400280) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 9150485880549023481910) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449747535) (lf 8191102041038283653128) (lf 7449747535) (lf 7449747535)) (lf 16577781975)) (node (node (lf 1695879) (lf 8486367050803601473564) (lf 1695879) (lf 1695879)) (node (lf 11215841098488869093392) (lf 9150593969139103825978) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151174) (lf 828750302298767380) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3457325)) (node (node (lf 7895918115861830975622) (lf 963875879145439272) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575917) (lf 963880278131654728) (lf 4362575917) (lf 4362575917)) (node (lf 12913153249393756520526) (lf 882798991359115306) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3506533)) (node (node (lf 6375612447) (lf 105559827677228) (lf 6375612447) (lf 6375612447)) (node (lf 127007486189767) (lf 981902373625217110) (lf 127007486189767) (lf 127007486189767)) (lf 6913040457) (lf 954868683179196480))) (node (node (node (lf 319495) (lf 8043735262827291246616) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 8043744286519220420662) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040845519) (lf 909801897425715208) (lf 16040845519) (lf 16040845519)) (lf 1711434936395464764)) (node (node (lf 14026940557) (lf 85768618475548) (lf 14026940557) (lf 14026940557)) (node (lf 12416606373) (lf 963875879145537600) (lf 12416606373) (lf 12416606373)) (node (lf 53332287348821) (lf 101165136805910) (lf 53332287348821) (lf 53332287348821)) (lf 3350935)) (node (node (lf 101715094462613) (lf 119852807847976) (lf 101715094462613) (lf 101715094462613)) (node (lf 864793395251757214) (lf 1035937872572366920) (lf 864793395251757214) (lf 864793395251757214)) (lf 8265145767599913156766) (lf 3359091)) (node (node (lf 35736342732825) (lf 6711509036) (lf 35736342732825) (lf 35736342732825)) (node (lf 5436416071) (lf 1117012562409193562) (lf 5436416071) (lf 5436416071)) (lf 1957999) (lf 136348502523980))) (node (node (node (lf 110511187435657) (lf 1116976278525476888) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131685) (lf 1116992771199893558) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 8191020978444014092300) (lf 6107603027) (lf 6107603027)) (lf 3260685)) (node (node (lf 12013723795) (lf 1116978477548732444) (lf 12013723795) (lf 12013723795)) (node (lf 12416639143) (lf 963875880085143616) (lf 12416639143) (lf 12416639143)) (node (lf 66526963769417) (lf 828759099197227040) (lf 66526963769417) (lf 66526963769417)) (lf 3490125)) (node (node (lf 85232590831888008332066826) (lf 1117010363385823272) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 1117012562409111628) (lf 13624713411) (lf 13624713411)) (lf 123709957996704) (lf 3416479)) (node (node (lf 123708011454621) (lf 119853479051308) (lf 123708011454621) (lf 123708011454621)) (node (lf 110514274869385) (lf 720652914447876108) (lf 110514274869385) (lf 110514274869385)) (lf 958563) (lf 136348502524010)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008889885857513496) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 8043645207327418089526) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 720650713075810312) (lf 44535388921925) (lf 44535388921925)) (lf 8121147495)) (node (node (lf 647185) (lf 85768618213404) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 102261292892218) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 765688908372852748) (lf 117112149942421) (lf 117112149942421)) (lf 3178785)) (node (node (lf 14295408773) (lf 1035927976698888232) (lf 14295408773) (lf 14295408773)) (node (lf 32439015923739) (lf 1035937872303718472) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321755) (lf 828759099599880230) (lf 6510321755) (lf 6510321755)) (lf 3162463)) (node (node (lf 85837127663781805736280076) (lf 1008906378532012076) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 954873085387358340) (lf 1008922871475208276) (lf 954873085387358340) (lf 954873085387358340)) (lf 127008828350631) (lf 126452897726504))) (node (node (node (lf 9463472261) (lf 864774698452910104) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952419553286) (lf 1008906378532192310) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989319) (lf 828759097586614280) (lf 6375989319) (lf 6375989319)) (lf 8121147481)) (node (node (lf 927837191354318982) (lf 7822320292945868685340) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 105564995960976) (lf 1035930175990972474) (lf 105564995960976) (lf 105564995960976)) (node (lf 122609976631447) (lf 6272586621870053474326) (lf 122609976631447) (lf 122609976631447)) (lf 3244337)) (node (node (lf 1253401) (lf 1035933474257109032) (lf 1253401) (lf 1253401)) (node (lf 12953542815) (lf 8265123239698251857992) (lf 12953542815) (lf 12953542815)) (node (lf 123710025195735) (lf 882802289893998640) (lf 123710025195735) (lf 123710025195735)) (lf 3359083)) (node (node (lf 10805829787) (lf 954873077803057196) (lf 10805829787) (lf 10805829787)) (node (lf 127008023109831) (lf 9150593984532266614870) (lf 127008023109831) (lf 127008023109831)) (lf 6912811049) (lf 954873081225707592))) (node (node (node (lf 1368199) (lf 9150539907251877609496) (lf 1368199) (lf 1368199)) (node (lf 3288670245) (lf 963870382929657910) (lf 3288670245) (lf 3288670245)) (node (lf 12396576851988690042896) (lf 5682263784414951669772) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3187075)) (node (node (lf 11879587985) (lf 8265096193911231774748) (lf 11879587985) (lf 11879587985)) (node (lf 12349489316) (lf 1035933474257207360) (lf 12349489316) (lf 12349489316)) (node (lf 53332287348809) (lf 7674755344256643710998) (lf 53332287348809) (lf 53332287348809)) (lf 3522881)) (node (node (lf 88520954912905) (lf 136347495530536) (lf 88520954912905) (lf 88520954912905)) (node (lf 1441187618913386528) (lf 981901273039798348) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 53332689952801) (lf 3539315)) (node (node (lf 87045020344130017658339344) (lf 963886874261880876) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4899528713) (lf 123152416669792) (lf 4899528713) (lf 4899528713)) (lf 1648378493358686254) (lf 1035944469373550603))) (node (node (node (lf 900803497552822404) (lf 819740897712603164) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 33538124898317) (lf 7379562422871689527354) (lf 33538124898317) (lf 33538124898317)) (node (lf 14698586323) (lf 6051207673089068548108) (lf 14698586323) (lf 14698586323)) (lf 3293455)) (node (node (lf 7748434236364146507923) (lf 102258474057768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388647) (lf 981890278594658368) (lf 12282388647) (lf 12282388647)) (node (lf 1794139) (lf 882793493800976416) (lf 1794139) (lf 1794139)) (lf 3260753)) (node (node (lf 102814874558611) (lf 119853881704488) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161600707) (lf 126450683117644) (lf 14161600707) (lf 14161600707)) (lf 7181492323) (lf 3539325)) (node (node (lf 123708011454609) (lf 123152013983788) (lf 123708011454609) (lf 123708011454609)) (node (lf 936859236700815496) (lf 5460866824533992112136) (lf 936859236700815496) (lf 936859236700815496)) (lf 974899) (lf 7379400274593406222360)))) (node (node (node (node (lf 1597573) (lf 7822239225953552613400) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 900819986133090358) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249052440094493458500) (lf 828752500516749320) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 7986798647)) (node (node (lf 647215) (lf 9150404801462079504412) (lf 647215) (lf 647215)) (node (lf 1433767) (lf 954865382295502906) (lf 1433767) (lf 1433767)) (node (lf 117112082825364) (lf 909828289194442764) (lf 117112082825364) (lf 117112082825364)) (lf 3211559)) (node (node (lf 84022336846697872777953286) (lf 900822184887795752) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 94905178115550791936065562) (lf 8043735289215570313288) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510321749) (lf 1071957877524906022) (lf 6510321749) (lf 6510321749)) (lf 3408225)) (node (node (lf 88521223348365) (lf 864793387331960876) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630687899719) (lf 1035944469373681748) (lf 56630687899719) (lf 56630687899719)) (lf 135805189808295) (lf 900819990092513334))) (node (node (node (lf 10000375941) (lf 8043681219631762702360) (lf 10000375941) (lf 10000375941)) (node (lf 819750800901554310) (lf 1116992771199696950) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027448519) (lf 936849886690279432) (lf 14027448519) (lf 14027448519)) (lf 16712122552)) (node (node (lf 3288473609) (lf 900805694092541980) (lf 3288473609) (lf 3288473609)) (node (lf 1499315) (lf 7822320312737077985344) (lf 1499315) (lf 1499315)) (node (lf 135804653068439) (lf 720658409657204758) (lf 135804653068439) (lf 135804653068439)) (lf 3408183)) (node (node (lf 18143619768329) (lf 954873077803057192) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581239) (lf 9150566955237920948296) (lf 1581239) (lf 1581239)) (node (lf 15101321423) (lf 936859785516154954) (lf 15101321423) (lf 15101321423)) (lf 3506539)) (node (node (lf 10671579287) (lf 109957874253868) (lf 10671579287) (lf 10671579287)) (node (lf 8486466157489772093574) (lf 9150621006130030886998) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 8120770601) (lf 109960223293512))) (node (node (node (lf 40134926082057) (lf 8486466127796380549144) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831877675) (lf 8486484158687564480566) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101206735) (lf 6272559594774731063308) (lf 15101206735) (lf 15101206735)) (lf 3514795)) (node (node (lf 1204243) (lf 9150548916650155622428) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 8043735284817523802176) (lf 1499191) (lf 1499191)) (node (lf 48934106505241) (lf 7453232287984164061210) (lf 48934106505241) (lf 48934106505241)) (lf 3211591)) (node (node (lf 6789122479188201341064) (lf 116554944118824) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953460897) (lf 116555346772044) (lf 12953460897) (lf 12953460897)) (lf 12986944728738600517712) (lf 3424633)) (node (node (lf 106113677910173) (lf 1035944469373550636) (lf 106113677910173) (lf 106113677910173)) (node (lf 5973286981) (lf 1117015860944126048) (lf 5973286981) (lf 5973286981)) (lf 1958095) (lf 1117010364392734806))) (node (node (node (lf 352267) (lf 85767007567900) (lf 352267) (lf 352267)) (node (lf 11068316684945203691532) (lf 864793390150582330) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14430134467) (lf 828744804203675660) (lf 14430134467) (lf 14430134467)) (lf 3277079)) (node (node (lf 117108257235091) (lf 117653515894824) (lf 117108257235091) (lf 117108257235091)) (node (lf 16577388711) (lf 1008911876761583680) (lf 16577388711) (lf 16577388711)) (node (lf 104576584825608357357895706) (lf 7453232293481722200100) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3391829)) (node (node (lf 120409073868947) (lf 123152416636968) (lf 120409073868947) (lf 120409073868947)) (node (lf 1613893) (lf 1117019159478976588) (lf 1613893) (lf 1613893)) (lf 6778560549) (lf 900803497418096664)) (node (node (lf 8265006124671624773776) (lf 126450683117612) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1663051) (lf 630578720528236552) (lf 1663051) (lf 1663051)) (lf 111830139851395718072385586) (lf 83565836828696))))) (node (node (node (node (node (lf 548869) (lf 963853888912687128) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 7379535399074901999670) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 828744803935240200) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1859763)) (node (node (lf 85771571798148) (lf 85769020833820) (lf 85771571798148) (lf 85771571798148)) (node (lf 7449485359) (lf 8043681238323460374586) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 6272613637970259607564) (lf 1744981) (lf 1744981)) (lf 3244315)) (node (node (lf 117108525703317) (lf 136347495268392) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115288719513) (lf 9150620994035402981440) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245001371) (lf 765702102512386084) (lf 122610245001371) (lf 122610245001371)) (lf 3424599)) (node (node (lf 981886983952621714) (lf 126450951569448) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 55531042021381) (lf 8486466160781729382484) (lf 55531042021381) (lf 55531042021381)) (lf 7449927719) (lf 954848891969896476))) (node (node (node (lf 1597587) (lf 7379535382582227583000) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 900819987743703094) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 828753600028393480) (lf 5436465227) (lf 5436465227)) (lf 2023655)) (node (node (lf 1695889) (lf 864776895462899740) (lf 1695889) (lf 1695889)) (node (lf 35737416605737) (lf 9150566947541339553850) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106488855) (lf 828744804740546580) (lf 48934106488855) (lf 48934106488855)) (lf 3162411)) (node (node (lf 118209782161559) (lf 900825483422728232) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362575931) (lf 9150539933640156676168) (lf 4362575931) (lf 4362575931)) (node (lf 6241755165) (lf 101166478983210) (lf 6241755165) (lf 6241755165)) (lf 3391845)) (node (node (lf 1302559) (lf 1116994970222805036) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 1117009263874359380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1108016365720617126) (lf 1116992772206690358))) (node (node (node (lf 13221798021) (lf 9150485864056349065240) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663461) (lf 8486457137089800208438) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714443) (lf 882780299661443080) (lf 16040714443) (lf 16040714443)) (lf 1007709)) (node (node (lf 9731940489) (lf 963856087936237596) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 900825485704495168) (lf 12282388627) (lf 12282388627)) (node (lf 1108003719927611542) (lf 828753600967917590) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3473723)) (node (node (lf 48930482233353) (lf 109958276907048) (lf 48930482233353) (lf 48930482233353)) (node (lf 1532063) (lf 1035937872303915080) (lf 1532063) (lf 1532063)) (node (lf 14967070879) (lf 936856480538820676) (lf 14967070879) (lf 14967070879)) (lf 3309935)) (node (node (lf 1826975) (lf 117653516156972) (lf 1826975) (lf 1826975)) (node (lf 4899528773) (lf 9150593986731289870426) (lf 4899528773) (lf 4899528773)) (lf 13355992209000575549482) (lf 126452897726540))) (node (node (node (lf 79791760605869320014209030) (lf 9150593950447406153752) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12483674283) (lf 9150593966940080570422) (lf 12483674283) (lf 12483674283)) (node (lf 1008921229322158224) (lf 7453151215494289850380) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3293449)) (node (node (lf 12013707411) (lf 9150593952646429409308) (lf 12013707411) (lf 12013707411)) (node (lf 1396180759362191382) (lf 9150539929242110165056) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 66526426865737) (lf 828753601639006240) (lf 66526426865737) (lf 66526426865737)) (lf 3195211)) (node (node (lf 1269787) (lf 1008923970718318632) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 119853479051340) (lf 5033730115) (lf 5033730115)) (lf 15101313232) (lf 3219847)) (node (node (lf 123705863938201) (lf 117654455762988) (lf 123705863938201) (lf 123705863938201)) (node (lf 5436416009) (lf 666609718516678668) (lf 5436416009) (lf 5436416009)) (lf 16040730801) (lf 126450683117579)))) (node (node (node (node (lf 286739) (lf 1116976278524985368) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 864791189114060854) (lf 12013838499) (lf 12013838499)) (node (lf 14631420107) (lf 6051252706886319079432) (lf 14631420107) (lf 14631420107)) (lf 958565)) (node (node (lf 10470137988) (lf 900805692213264412) (lf 10470137988) (lf 10470137988)) (node (lf 11879702699) (lf 900822187169611834) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400632852) (lf 7453232280287582666764) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3473693)) (node (node (lf 10537312389) (lf 981884780365135912) (lf 10537312389) (lf 10537312389)) (node (lf 1116998273120780440) (lf 981894675969966152) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122060489179290) (lf 882795692824231972) (lf 122060489179290) (lf 122060489179290)) (lf 3473755)) (node (node (lf 15944730714125) (lf 100060658843692) (lf 15944730714125) (lf 15944730714125)) (node (lf 116561655931074) (lf 981901273710936148) (lf 116561655931074) (lf 116561655931074)) (lf 65427854647335) (lf 116557292929064))) (node (node (node (lf 2483101701) (lf 7896071238244798824472) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 954863182198439990) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302214727) (lf 6494019600652427411464) (lf 5302214727) (lf 5302214727)) (lf 16577781943)) (node (node (lf 1433759) (lf 864776897476165660) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681310224) (lf 1035930175722520634) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 103367511432038939215151126) (lf 720657310145576980) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3522861)) (node (node (lf 7896026202252887867526) (lf 981890277923356712) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575901) (lf 8486466154184659615816) (lf 4362575901) (lf 4362575901)) (node (lf 12913153249393756520478) (lf 909828291610361904) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3539301)) (node (node (lf 2080595991) (lf 1035933474257109036) (lf 2080595991) (lf 2080595991)) (node (lf 127008023060679) (lf 9150566962934502342742) (lf 127008023060679) (lf 127008023060679)) (lf 6913040425) (lf 1035933476472012864))) (node (node (node (lf 581639) (lf 8265096191712208519192) (lf 581639) (lf 581639)) (node (lf 3288670247) (lf 8265105215404137693238) (lf 3288670247) (lf 3288670247)) (node (lf 1712209) (lf 936823495189987336) (lf 1712209) (lf 1712209)) (lf 2023647)) (node (node (lf 10805715081) (lf 1035913683047907356) (lf 10805715081) (lf 10805715081)) (node (lf 12416606357) (lf 981890277923455040) (lf 12416606357) (lf 12416606357)) (node (lf 48934106603593) (lf 7453367393773962166294) (lf 48934106603593) (lf 48934106603593)) (lf 3375425)) (node (node (lf 88520954929289) (lf 123151745384488) (lf 88520954929289) (lf 88520954929289)) (node (lf 1581121) (lf 9150620998433449492552) (lf 1581121) (lf 1581121)) (lf 1843297) (lf 3391859)) (node (node (lf 53328528777241) (lf 126450682921004) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120453641) (lf 9150621008329054142554) (lf 44535120453641) (lf 44535120453641)) (lf 1648378493627318318) (lf 963886877550231636))) (node (node (node (lf 684626317392527492) (lf 9150620972045170425880) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055131661) (lf 1035927976967716918) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 8781316788803793485836) (lf 6107619411) (lf 6107619411)) (lf 3162383)) (node (node (lf 14161207443) (lf 9150620974244193681436) (lf 14161207443) (lf 14161207443)) (node (lf 12416639127) (lf 963875880487796800) (lf 12416639127) (lf 12416639127)) (node (lf 53332287234073) (lf 792721501253402656) (lf 53332287234073) (lf 53332287234073)) (lf 3178833)) (node (node (lf 85232590957989897410068490) (lf 1008926169741606952) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 123152013983820) (lf 14161584323) (lf 14161584323)) (lf 15101198496) (lf 3441021)) (node (node (lf 106113677861009) (lf 1035947767908483116) (lf 106113677861009) (lf 106113677861009)) (node (lf 114912455614601) (lf 101165808132128) (lf 114912455614601) (lf 114912455614601)) (lf 958547) (lf 702645107438092312)))) (node (node (node (node (lf 1106053) (lf 83569594957848) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 864791190724673590) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 6125057697579801018376) (lf 44535388921869) (lf 44535388921869)) (lf 8121147479)) (node (node (lf 253963) (lf 1116978477548273692) (lf 253963) (lf 253963)) (node (lf 11745452199) (lf 1035930175722324026) (lf 11745452199) (lf 11745452199)) (node (lf 14295908548) (lf 828759097855049740) (lf 14295908548) (lf 14295908548)) (lf 3277089)) (node (node (lf 7822122132367603810436) (lf 100062672109608) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11585104750433446281258) (lf 109958276939848) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 6241869909) (lf 792724799788285990) (lf 6241869909) (lf 6241869909)) (lf 3277151)) (node (node (lf 85837127663780156267462668) (lf 100062269456428) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 116561454579844) (lf 8486511196778003169364) (lf 116561454579844) (lf 116561454579844)) (lf 135805726941383) (lf 136348502523944))) (node (node (node (lf 10000343173) (lf 9150449835259330035736) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 100062269636662) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 792708307113869320) (lf 7449731143) (lf 7449731143)) (lf 1693419988264583256)) (node (node (lf 1187857) (lf 7896107269240841109532) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 9150620990736868098106) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 828747003898052630) (lf 118211661586583) (lf 118211661586583)) (lf 3309873)) (node (node (lf 18143619768341) (lf 105560230330408) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581243) (lf 981894676641169480) (lf 1581243) (lf 1581243)) (node (lf 15101321435) (lf 909834889216999492) (lf 15101321435) (lf 15101321435)) (lf 3391851)) (node (node (lf 10805829783) (lf 963880277192015916) (lf 10805829783) (lf 10805829783)) (node (lf 7896134315035445444742) (lf 1035945568885309526) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8121000009) (lf 963880280480464968))) (node (node (node (lf 1630343) (lf 8043744270026546003992) (lf 1630343) (lf 1630343)) (node (lf 2751766537) (lf 9150548930943806783542) (lf 2751766537) (lf 2751766537)) (node (lf 12396644407632502259728) (lf 5903624713299868942348) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3195139)) (node (node (lf 14027071633) (lf 954848889621086236) (lf 14027071633) (lf 14027071633)) (node (lf 12349489300) (lf 105560230428736) (lf 12349489300) (lf 12349489300)) (node (lf 66526963769431) (lf 6051252716781923729434) (lf 66526963769431) (lf 66526963769431)) (lf 3547567)) (node (node (lf 101715631349909) (lf 963886874261880872) (lf 101715631349909) (lf 101715631349909)) (node (lf 1441187618913386528) (lf 1008922871206674508) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 53332555800657) (lf 3252619)) (node (node (lf 87046200935750735069642768) (lf 981901273039798316) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933703852101) (lf 1117015860944076896) (lf 48933703852101) (lf 48933703852101)) (lf 1958119) (lf 1117009264881107028))) (node (node (node (lf 900803498022609030) (lf 837755296490520604) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26941055082509) (lf 7896071256936496496698) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 6124994649384040972300) (lf 14295916739) (lf 14295916739)) (lf 3326223)) (node (node (lf 1220629) (lf 105557411594280) (lf 1220629) (lf 1220629)) (node (lf 12282388631) (lf 981890278997311552) (lf 12282388631) (lf 12282388631)) (node (lf 52232909840411) (lf 6272640672762163413028) (lf 52232909840411) (lf 52232909840411)) (lf 3293521)) (node (node (lf 120407060603027) (lf 1117012562409111592) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235342531) (lf 7114358860) (lf 15235342531) (lf 15235342531)) (lf 15504007363) (lf 3383707)) (node (node (lf 7084274890716363292816) (lf 1035951066443415596) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 110514207752328) (lf 6051162634893771505672) (lf 110514207752328) (lf 110514207752328)) (lf 1007699) (lf 8486204919017992585240)))) (node (node (node (node (lf 1204359) (lf 7896026202248525037592) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 7822320307239519846454) (lf 1351717) (lf 1351717)) (node (lf 12249052440094493458444) (lf 7674584199774221926408) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 7986667575)) (node (node (lf 81605370723245044590002182) (lf 7084387479601361141788) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 8486457139288823463994) (lf 16040452263) (lf 16040452263)) (node (lf 14295793812) (lf 936849886958714892) (lf 14295793812) (lf 14295793812)) (lf 3227943)) (node (node (lf 84023517438318590189256710) (lf 102261292744744) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824107) (lf 8265096218100487585864) (lf 12550824107) (lf 12550824107)) (node (lf 6510321741) (lf 882796792335859750) (lf 6510321741) (lf 6510321741)) (lf 3440993)) (node (node (lf 87971467575444) (lf 900822184887795756) (lf 87971467575444) (lf 87971467575444)) (node (lf 98530627489893313900199942) (lf 116555346903124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1108016365720846534) (lf 100064618446902))) (node (node (node (lf 11074117765) (lf 8265042148516679974936) (lf 11074117765) (lf 11074117765)) (node (lf 1035923583015338118) (lf 7896161326730020814902) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966989007) (lf 101164197281800) (lf 14966989007) (lf 14966989007)) (lf 2039992)) (node (node (lf 5435957257) (lf 8486403079600620503068) (lf 5435957257) (lf 5435957257)) (node (lf 1532083) (lf 7896107289032050409536) (lf 1532083) (lf 1532083)) (node (lf 135804116066455) (lf 6125057705276382412822) (lf 135804116066455) (lf 135804116066455)) (lf 3506487)) (node (node (lf 48930482233367) (lf 963880277192015912) (lf 48930482233367) (lf 48930482233367)) (node (lf 1581231) (lf 1008916274405441608) (lf 1581231) (lf 1581231)) (node (lf 15101321375) (lf 114361558040656) (lf 15101321375) (lf 15101321375)) (lf 3539307)) (node (node (lf 1302683) (lf 1035937872303685676) (lf 1302683) (lf 1302683)) (node (lf 8486466157489704943750) (lf 1117010363385987158) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1621351947657871400) (lf 1035937874518523976))) (node (node (node (lf 79790579942186610048679940) (lf 9150548914451132366872) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90067113590792198824411146) (lf 981884781439172662) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101206729) (lf 6493920523659648335884) (lf 15101206729) (lf 15101206729)) (lf 3383707)) (node (node (lf 1543675923) (lf 981870487385358364) (lf 1543675923) (lf 1543675923)) (node (lf 1396146124410372118) (lf 8265096213702441074752) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 66526426882073) (lf 828755800259641370) (lf 66526426882073) (lf 66526426882073)) (lf 3227975)) (node (node (lf 720660063086346376) (lf 1035944469373550632) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115288670369) (lf 1117009263874179148) (lf 106115288670369) (lf 106115288670369)) (lf 12986944728738600517664) (lf 3449251)) (node (node (lf 123705863954589) (lf 116555346772012) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933166948361) (lf 126450951569508) (lf 48933166948361) (lf 48933166948361)) (lf 1958063) (lf 1035947767908483083))) (node (node (node (lf 614411) (lf 954848888546983964) (lf 614411) (lf 614411)) (node (lf 11068316686594672459788) (lf 9150449853951027707962) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14430134419) (lf 7231799293808627335180) (lf 14430134419) (lf 14430134419)) (lf 3293463)) (node (node (lf 10537312403) (lf 119852807585832) (lf 10537312403) (lf 10537312403)) (node (lf 16577388695) (lf 9150593972437638709312) (lf 16577388695) (lf 16577388695)) (node (lf 104576584816600607743361050) (lf 7674593222366639472676) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3424597)) (node (node (lf 837756402579759250) (lf 1117015860944044072) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 46734412161093) (lf 136347495776332) (lf 46734412161093) (lf 46734412161093)) (lf 13134604253569890156580) (lf 83571944226840)) (node (node (lf 8265006124671624741008) (lf 7114358828) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 58829979623499) (lf 828743704423596040) (lf 58829979623499) (lf 58829979623499)) (lf 2023651) (lf 819738698689347608))))))
set_option maxRecDepth 524288 in
private def p26653 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d4e3b7864c8bfb1d542fe474d8ea617f232bc74d0bf9005632b80149be301346f84e0381c2012c7014e2180aa38826d4c6431b513976312863a9adb015c6b64d5d80aa357211ec0550479091602a824484830154120423f80aa08fa121c05504850ee602b83b88257014c095413180a604c2099c053026501c6028807080ef014403b412f80a604ba096c053025901ce02880728777015c1dd43bd80ae0ef21dbc057076d389e0a68e268c47188c31c4d8586e636126bcc0391af1353602a8d4c9cb70a8470e4dff80a606dc0a8812a829706dc029814b1bfd1ab63a586ac829f014c0db814f025537be3128638844709b411143bf80ae0efa374c6cd0dd119be01c8d9c83af030403f8def0ab6075c3374e598382393272bc055036e0bc40954e55836e02d2729c20b044919ce028803900e5027e339809e9bdf109c6f74e5181b2393e21e80b49c9b0364725c43f0169392634a86608d0b1a1436e469b8d36027a6f8c2891be1391e2938d649c8703647214e458dba1b9e3b386e69c870a3c05a4e418092027c33787650cc2018c0028df49c1f027c707811e9c7f015414880b49c7b03542b74e2f817a10bc7174e3b884e01241b483cf074138e605e84350b1238ba338c671013d38de37784548ce319c433180628cef19dc04f4e35809204f408f4e338aaa1322718c6630de538be12c83d50cb3012432c4e2d8cde027a6facdf504651d3e3b6874f0bf938ae0248249005e017a35ac6630d69384e024803107c201826fec55508ad1a8e0248e130e321a8c118800f000a37f2709c0490cce19fc709469b8d3608d2343c67b0d0d38a607182d69c4f038c70b46e58d9a1b92264c09f08ae13243374e078416381a6d4c51508de14ac27d46c380aa36a212fc07d04bd0d5e19682a706ad032e3b686c2810f032c0434e258eba1b4a711c21f05b13886148823c9bcf19343ad876d0ed518de306846d09d6145c31b465d8cba1c0a6d4c2911bcd2ac66d4855e8e171db4385475d8ebe1d7233ac675013d1bf63b686fc8d8316ac558465f86a2197c360419d86c203240ce4e1f804a006411282d89c3b110405a4e1780a6070c177812a8d4f1d9435347578412163411b469f8eae1a7a331c7570cc5075609e81d49c1b012c04f8e0f024937be062809e8d671ddc36046a98d521acc1564d91806e36426f5cdef055935962fe864d1aca1d32043c03f010d1a6e706869e8cd7013470b465b8352063404f80850cde1d9433546558d361a8c32a865b0cc21b8c6f546df8ce2027a32cc09f0cde19c432a86590cc21b7c6f5cdeb00c5386e3ab86de9c331a8c38c86e29c2f08241194e1586d212ac1d34e1380be000c08e46b38ece1aca708c43b0169382e705809e8cf71d5c33d4e0f8cf638363ab86709c1719cc6c6811c8d6f196c35b4deb800e0e820cec19d1bd519e63b286789c13012c01780bb027a37b602f809f1bda1982703c29d00aa0bb411e46898e8a1a22702c2ed05a937e66fc869a9c0706bc08e46db8eca1a6a037c05100dd1a163b386848d2b1d9436d41d78caa1a540eb4e0181460ad26ffc0e3025519f633e87450d4137f608e805f1bf719e46fcc7650cc137de32d86a28e6f1db439b4df58d46027c32d86749be70a641334df1841208c26f7c09f0d6237b63b2866e9bd700f40434de980aa0a746f3c20b047901d602880749bcb015414e820b047d35ce01d8d729bc7085410b860a8c6f123c38186370cbb19743b04de18a42073c2af4ddf824e0c026eec169032536fe6df86c09bb70af416b46cf9b0e00aa32fc65f0d9d376623981130931375e36786bb8eee1aea6eac1d106a5374e2398dd1820e12626e6c3091b99373e15f8dcd821a0b5a6e5c60d0c6d372608d82e28ea31d442fe4dc78d1a1bfe3af86fe8e131c243bb868a8d07197434146c98e221c8c3644dc58df6370e3bb87089b831c246dfc7770eb136f606a82b4895b12b46ddc6fb0e0b1ddc3824db99b6a182a6dbc2b3056202d26dac025004e15ea6d9c21b053609926d8c61f09b2046c2574daf8532098a6d6c29704c936ae2ae8da98eba1d7c38f4da78032009c1c84da5994609dc69a420f841e08341924da3864a08346d0c29904c9367e25d84b301e9367602880d100dd366e2218373082536664a58b5f0b722d626cbcd97189e0f346254d9787c60f44624463d8c4218f26cac0a7016207e26c9c057077218b41db4d9180a2033c0aa80709b1f1b846c6c7450cf9362e15f82d4815b02b40154d898c9a1ca43af876e9b0f083c108860a9b0b015c22183b69b07113405a4d8181d212126bfc5ff0c0a13126bec0cf00a2056c03747158eca1c526bdc0e3022d080605080a903f907ee10080a303f535e602880d100e535de36d84c98eca1bba261c4c90c02130a6b7c36d1add35d621e805707d60dac1dc4d7380a2034c1f880729ae3014421e83ef077135be21d840a9adb10f41f783b69ad719341a8876b0eda1b426b4c61909e218da6b3c5190c860ffc27c864d0e1235963bb87689ac70a6c13345c98c860ffc2e447278eda1c9a6b0c64d0d5a1d2c3b84d5f8c8614641ff84fe9abb166c6a64d5b8a2a13ea6acc45908c202d26abc60d0c2e137c31b4d5581e606026a9c60d0c3218da6a8c47708f200aa6a7c64505720c9c18b4d4d84260a5c1224d4b8a2a190c295846f09f1) (q (ReplayFast.packedGroup 6 0x3c4e1918dae9e230d84743856e9e1f11ac266848e9e1b15c432b4f0b88f61432784c0e502fd3c1e23a84969e0b0dcc1dc43998e521ce21c7c38f003a0e62781c7030edd3c0623a84989df711d424e4ee5857e0b62770c30905b5324e093863109951fa6239849a8fc7117c2b747df8eaa1cec2e547db88e612623eac6910edd1f26318812709891ec60bc850c8f571c0c3b08dca8f371bfc247477b8e3a1c7c37e85098eba123c2f98dca8a031cd43b4431b88ea142a0f5c6010a1501e603c87db0e1d01e603d81eb08d21fa403c87df1abe1f2203cc7b10fc614040f586010ca617743bd807f00f201f4240831b081a143a18dc4830c02194c2ee85df0a1206fc77f80b502fe1194191856b1dba324a0f5c07b00fe07ac3ea878906361f7a3c4c5171dc10c6e77287890f621f8c280807b00fa14340bc87ab0f363bec18d4eff8bbe177405a81df08ca15aa772c7b10fc614043cd8ee483d71ec43f185010f3607ac7804ef98c2e372c712ce2506a507ae3d887e30a021e6c77f86530bba177c3bd81df0bca15aa0efc1eb03be02d23cdc7b10fc614043258ef90fbe1e6c286832906621eac0bc87889dff180c3d887e30a023bfc780c7891dcb01ec03f80791dca1f2439f873d0a4e1a4c376841f032a113c0e4856a9dff01e403e8ee50f361cfc357827d043e3bf608982d89df71b1c3edc73b1dc9140603d807f0a5214dc29d87df0fb611bc2804ef98f621f8c03d807f1dc213f427f87d50a5211a423787db0c5213042b38d75092d3bce359868a8fcf19342f88dca8f633bcc77287350fce1fa430786410f621da277bc20d04c91ec63d8879a9deb01fc03e8ee28f630ca419687b10f553bce28f87c88f630cdc3d84ef183a20652777cda91ddb1c34775c75d1b953ba621f8ee788ca02d2772c07f00fa1f9c3f48ee38ae6172a770c46d09fd3b7e02686e31c3637dc36f800b04653b7606480b49d17035c7454edb86d20f54724c3a11c92018a76cc449036a12cc764850503d6153276bc1bb01ae392a76ac04b09561d7c6c781249da700c405e825907c2018a768c03107920e84767ce4900c1053e075814e9d9b11ec2854ecb837a03ac0bf4ec98a0a3552763c0f1057e05fa762c1bd029a04aa761c47b0a6a142a760c0e5036a066c0bf4ebf844a0b0416b4e7b86d612ec73d4ebd82fe060c079850a84c309b410382609d7706dc1ae81fe9d7316442cb860a9d6f15ec3054eb58a76159a759c37706ea182a758c6e5073d3abe6fc82329d5b10f41dc4eab8aa614c2754c5dd0ca53a9e14980d506ba0ad2752c05701693a8e1028e2b1bf208c2750c2bd05a93a7e22483be9d3b014c0e180b48acb15940ff4e99836e3a6274dc1c502553a661af815103ed3a5e0dc80b49d2b0d641a64e9382a6385c00c806e9d23070c149835905de0d32739c0371ce53a3e0a9866e9cab014c72a4e8d89ea05ba745c56503f93a260e3834c9d0f0a4c0e38e4c9b07071c6c14e8581c604ca741c1c300a6396a740c36f072939fe1198013074139f616e82349b070a846c14e7b88920eda73cc43d076d119e21e84669cef00a41c945c18e4619dc33086e50b811b666c382248b83018c003839e871308cc34e86a50db21b943998389074613442e04e378e4638da73ac6cb0bf939ce0ac806e9cc7398c1a64e7186d60efa737c311069939b618a8d649cd716041df4e698cc6018a71ace350255399e01c806e9ccb0d343148e638542194a730c3650741397e21e83be9caf18a43294e5181c604aa71cc6d50c991aa622580b484c30a0c35482609c6b03b416b4e2f854202d2701c6791c0538b6188834f06993866066808a9c2b19341b8c6d506a50dbe1b8836f0c15382602f8dfb1c0537f61a682a11beb18a46adc53b0ca51dde0678155006e01ba2aec76f0e4215723bac0d708cd1dce70c83a08ee301346fa469b809a1a6a32dc0b90cb51db603f8e2e8ed70a1471c4655809e19523b3c1ab1c111d962158dfc8eaf013c3ab475f886238523a8c0571ca11d2e0d58e3480c70124031405f8092017a032c04900c90186024806080cf012403345cb8c82172a2e3c6410b8d171632085c48a03190c28044fd8c8613f227cc64309f115fe307857e82d701ec0b54231809a08c2130c07d04c105b603d816c82df01ec0b743a3809e0e8a1d0c04f0741101603f8404873f013c1cf43a7809e0e9a1d2c04f074908de0268236846701341194235809a08d2092c04b0249047e025811e8243012c09041238096048a08ec04b0239100e03f8402810b01e404244938c22124a248c6110921123e308848e880f01fc20343178c8a0c5a27fc64309fd13ee32184fa8e93190c6ad431d8c8a0c7218dc64506350c663228318891b1844246474782a2395a3a2c75f0ea11c1e3af87068e531d7c39447418eda1daa355c76d0d551c8e3b28e2c8daf1d943a046d58dae1b52365c6d70d951abe36b86ae8d271b5c34947218e461c82388c7230e211c0e39187028ddb1c8c37646918e461a4239dc74b0e751bae3a586ea8e571d2c39546578eee195a39ac7770e691b3636687488e671b34399471b8d9a1c6a37cc6cd0df11c6638c87468e631c6439847178e8a1c5a34bc7450d2d00563b380148db31d9c36c46998ece1a62326c7750c991dbe3b9864c8ed71dac32647698ed219323aac7710c99) (ReplayFast.packedGroup 6 0x5ba7a9c4371ea53a5e1498e969b7711ac6dd416b81c205aa3b2c0c30ec91d5e14587568ebf013c3af42e9842a0ba2803c1c1200d3e363148f8c9ab70a7c6ad4f0f8a3a3c3a762c0eb1d893a2e0dd8e8a9d33035474c4d698c1a35a27e1c1c11f853e760828f9c9f6f00d47db4ec983823b2281dc40f081a11d41b6849ca073163432a45f98bf213fa32ec65d1aad40de0f6856aa06b05e480c5033841608f26a5ceed1a9540c6148824285d30ba4120502f86be07f2816c20b048140ae2fd848ca0531824180462586b61892813c365074540960988e8502c93926066808c8cab392432a50238c5211ec2a084c099b71504785418f8a2e063a464c3851e65063e29285231191062e0c5818f19b53f9e06c80d50ad9365e6cb83d51fcd40861c283831275407e5d2838516f93f0e0798fc2a03b0f942ad8456a0370834112501988ea143280bc1c11e11377628d8ddca02b182c1b790138af200aa6d6c2131b593c8e0df832305320bbc0758133069a061c23d8f230c521302808c0eb1c2d403e8078adf09a22bfa807c4cd09ae2b9a806c4d309b2137c5cd4fc98b1a3f22805c2bd05b1402628b846d09193fae1028fea9e573cac2b150078a0e0602802c1ab01821a1a801c2dd1e29400636685d4990b1d0c2ea4191890a182a0c5c1910316321236bc6d70ba93ffe0d98ffd8956047a7fdc35b1dca0d3200ac07d041200523f2cfab0fc93fe612e8d4e9fef185c6e54ff58cba12327f9c0bd049a0a1439186870cc2000c02f4ff187a20f746214fe987c20fa46a14fe59fd20f547f24fef84121dc27f2cfe90782015c7f783e11fca350a335c2890cd53fbe1f48fe89d4709247514fe98782015c0288fe907a20f747f28c429fd3014402b8c4b07823f947f44fed9fd2312a7f5c2471f993dfe28b8f7e9fd30f1c6234fe787ce0fa46a4465b8e3217522d3c07b0cb5168e2d385ff0b4532a609e8ca89fcb008c00b839299ff189c67f4f51835e3d427eec6291fb9392600980051c913f8e7158661045e1c8a7f0c46b09193f7e185863c9da30d947684c37848e092461b4fdd80ae014c23984c69fb730fc09f8c069fb304dc6034cad995a04f40a18ca6995b32b409c8cb89faf08dc33e812499ff015c02a85d70b4d307e67f8251183d3f5612682491a113f4e02a8053057a0c027e8c01b04793f3e33286e1079e0e7c00380609f9b0a143b846558caa08ca6ebcdd706a53f2e1028fc9851a08ca734ce690de53f1e01a80c700e13f1622583b89f8714140c34f23866e3c8a7e0cde3047905be27b816e9f7f0dec3054fbd8a0e366a7ddc04507f20e4a7dcc0ef096e04ca7dbc0c700e53ed62b38f351ab13ece06b85689f63111c1bd840c9f1b14ec6fa87db1ece3e342b3814b05ee11cc26084971aea16443054faf83be15aa7d6c7550e761712411c73b0e1d208641185ab10411c2638481949d5f020c1988eae9f57188431c4fa98bae3e9e31386529f4b11cc7d1c6310c15397e1fb8e5f07f53e8601b80749f3f11dc1c94f9d860a376a7cdc47b0a163c142654f9983723c9a245c5f9091615fa7cbc1a1033e00f40454f958dda1cb27c9c2c302060b62757c1991b8e124268ec32d04420a9c13f4d118082023a668cd111a32170c68e4c839d5e018a63fccd11906105463f4cd1882e10646684f918c120b5a7c7cf2b0abd3e36239853b0c5213123a6c74d0e0612327c5c5231f053e261c2848c9f0f14a42894f858baa1c6433a4f839dd61d4a284c51d0c1a138c3b787530e0614227c0c3ff09f13dfe236848e9b93187c6e44f7d88d6134c2474dbb8a4a187c08d84d301f212bc6dd848e9ef715cc12e83ff0b953de623a85109eef0ffc6704f758e761b1a7b9c73b0b8d3dc630385a49db710bc76d45018a02171a7aec64506523d727b7c6451eb93db606586bc9ed735e41b04f698ec2354a7b3c53b0ad11e6e3cd875299173c0c246418f831e322a7b2c297042608fa7b1c2911c893d86020808a9ebf25744a5838112793d7612e87690d660c5a10cc2190436182a7adc60b04360c927acc07d050619d2722c20b047d101e2178369074e39142034f5781aa0d7c15a4f5588660da42c683a69ea716341d24f5181c21a1a7a7c07f08621c8a7a6c5510a613d2e0df832302fd3a5e06a8e969e9303540dd80b49e8f34ec1ed8d3e9e8b0a3c7a1c20d04c53d060138f1f1aa2045a733c0cf1ccd3cfe01c80709e7b0cb41a94f3580a63cd279dc47b0f613cce2b9857e9d4b105c20a8c628c4b18941874de78c1a19b66a9832d1bcd1896312866d057e3ccc312866d037207fc0fb863b064a05d46ff8ea49e733b3c1cf4f3798d605046294ea5868a14ec3298567098611047524f33837207fc312853b0ca6159c7418f331e6b015c2614f338c4a06e40ff8f270a76130c798c44b0ca50b9e06b80c918d10b7e16f85f505cd09862e182609e5f0f3c1d24d5b8b360912336c1b9069a356c05281fe810b1a2433680849e5b11b46b34f2b8e421dba794c0bf084e1a1a793c29901693c9614e823c864303c41908f238a82061a06fc0df01c23152707c0f1030d1a1e0258e0e82d706bc0b58687023d3c86023802a9ab70d341508d5a9e3f15dc317860a9e3b10dc2c283a09e3702cc053823f003601ca78cc1bd01d604ca78bc44907793c162218f049e2b06fc19182990699))) (q (q (ReplayFast.packedGroup 6 0x127c16c804706de0e4a821c385208545d61c290baa2e720444ea81d30a56157a87cc46f21f121ae4c190ab10d545b68728325004a45b287cc52b21f236a28b8cdc30e4945be75983bea2db00a424282189a8b1904308838511921cb439587030eaa123423589e299470dfc6a38d45082e328a8b5c29f1f8145a623180b4a2cf05e46d182d9020a362c1a1833722cb3eac187482f89ca133441750b98c8242e28b1c4ef164d37066e08da89ddf185c7774995a27e1c343ae8d53068626528b0c60d1ad5457e19690d3131517be306832d21a5107e1ff8641065a17b420f860d0bde258c6af82a70e25107e19687410ed21dbc6b586d11b861bb41378f3d09fa155420f515d86860c3a844c47d211142ae19681d3215619328adc445081d456623e860aa2af370c27d5155865a359a8a9cdc3227d278e574832d13c5454638686ff2011453e8a0914d8082068a8a5c4d70cd94526222840ca27b0ebc1fc50b1875e424a845c57520c6195c12d90b0a0cf185c8334b658a52422a375cb652279107623683ff09c20dfc228848d083a1bac38051478a523ea23d5c7ab201145162288dab9b56372a8a1c46d0e9145060cf81a30192022a89fc46d1abd2f163218641178944f689e851f0a2a2d5289ecb570a322e3289dcb0b0a3e2c7a89cc5411e7544de1968752a25b44b4830513589c6139c275883ea267190c3208b90a263186430a8a46a25b13942748b44a253147428b8bc6a24f0a9c1a8506190ce211c2708854a08711ac645477d9fca1df2595cb2b2086418489347898a2e1e22595d12d165644a2897c515172544b65c18b9b09b62c7a595c4d109ce2caa895c3b70b4544a65a284cf1769449e5c584d5164d44963068f82a21f443c0dc819ea247206426c89e8a243218426c8baea23f13c426b84ed107544762399088a2370b2c015817521c9446688c84df09e62caa88cc83f09b6216288bc0a70a9944564f98da913d10b2e16482cb00553ca603f8f28a227372c888c6190c2e284a839cd9b081e41cc265510f833e068c06481fea21b190c3208bd0a217190c3208a5e8fcf1d8c3f34a4f8c2e1864527510981661532883c7691b86357a882c36d0819440e083849ea203059c6af50ff8b4a168487ec44b076d43ee3698350a177190c85d501580560b2480a50f98e1a1c1c6d850f78e0e1c3287ac12b099543ce153897c99db0a9c67650f189ae13b45984c73823631ca877d0ef0a3214545b950ef978e43b628f8b6ca1d718bc874c5790c15439e8738bc70a36239a873c5150a422382870c6050c024382872cda10649438e2db8926a1c308e42d4473d87c60f741e88d40832f1cfc39e86930dda0cc40cb490b8b72242a86fc475092e3c041b68045072543760418ef0884318b43054197810610840cb837d01ee127286dd0db11a2147c47350db8a4e14845b948e391c6147c29088cca1b3149c44048e396de149c47150d78c5e405286ac475008e010c24e50d3854e35aa868ca410a2a290a867c46f13a943366b590cb854617aa864c2b50bd5352e26b8d4aa187145c86150c788da43162358baea1870e143c450c18a2e148c5b350578a2e14745e24713a0ae1c4a85fc385191542f60b3825b064942ee2368c8aa1730cb43b750b78b7225ba85ac5b9126142ce2dc892e96cb145c291851d16c942c615b8324a15f117c2f5473984b63b8a398c7310dc509e61c285230e721cf439486ed119209e421050ad8c3a195a855c6d506ad322e3088c8a910f16e44434333866602d23e4c47b0f9142a631086529f2b10847ca857ea14f00fc04750a5870a18443b78753207e1bb4394842104e623227dfc3791f7d2ec626884e31761428e06c82b4a143020c13e509f8e52232284ecd6104f92356041876f0dda1082465c8cb213a231428f88d4a13b14842938b569197148c28e85251195426e46d852716bd42660e88e1481130334044502ba0560b8284bc48302fa143284acdcb0eb61c9c37e848b09193c0e7818492a12718b42cf509186e6423e221840ca11b0fcc01d83f8a117059c27e4fad8c8215cc7d650898c52182a835c0a5014e41aa2d8c5bd0b622602843c1d1039a218a842c62d0b512eb65e284d71759420e6a8849709320db4080802aa10314ac7c7507f8e523cca83ec4ed09e2210283dc1d10ff141e67608568a0ef3f943e250758d920c72839c0b1025540f630b903ca0e3034c039506f8e763b8a2fcc7030e5917b62fc85ed0bde172c41184fe8bf31da43ef8dc30bf141b631385a8a0d709ac0148412a0d3138c2738b42a0cf13447c147d58faa0662832cf030921418e2ba87dea0c3135c2768b1aa0bf3604305505d80560b2c82cc47f0c151e2623690590f11416e45585b910f141666e2848ca0af1b541a84e37818a38da7a3cf47187d4096812816286ab38e41aa4e758aea39d282ac7ab1e1d414e3a287390b9538967128d52a0a31b2c18e47df8c821f7a795c1d11e55413e27084e316951e167f28784a09b3f943da504b8c1e40fa824c6171dd5411e109829704d5411605280a304d600940bf504389c2138c2668b32a083135c425503f8c8215cc3ef503d89ae3e0a757c5251d5d407605f901c9f9f02fc7e74f4d88563d32190c1c706413b560d98ed4a05f03548174ddd8656377275dc0d51d75005602680149fd30f547f4416f8362) (ReplayFast.packedGroup 6 0xd141a387d10c1e16ac5cb8fa90bae16dc2a490cd22d22c7a113c16b1f562e6c20f91391f560cdc894870682d7107c0b5833704e2138c89c834304ea089c4f882799332354c3ad89d10dfa461a113c34309c60afc28e86290b56089c39c898f139e18642eb8fa91dd609e4294870d02ce450a113c5b70b5644e44c989ef137218646a985d7075e1d6c3ac89c90b461bf435d8385044e40aa13ac34309c6147489c860f04ea0b7c19682e30c8642ec336838514750b8e3078a5f1aa619b43ad85f716d61bf47c442df89c62bdc50c861915ae0e143d542758686138c15f851d2272183c3208275065a42e433687030e2216ac1528a3308da123c07b82d91b46059c27d85291f5228e2152c3850a12388c24942758686138c15f91390c5216ac2dc892f0e7209d456a827902ce3ea450785290c323bb48a14279857e3d6c19286051b5a168213ac2bf227224bc39c85d715a909c615f91391f5609c450289f313a60e148c18819020a0b6410f8da31e66059c8a9872484e33eac89c910d0a3a183c138915f161109c689c910d057e1474314860f0ae609c419690b90e821d4c3b487550dda1c4436887290e6a1ab46b58f3d04ea0a8c15281d30fbe171c2e684330bd6194c227852904f2087c2be827705b2108c082884884f314742848f3304fa2db43e583870b4e450a13ac60f0a3a0cb46b582a704da14244aa42718ae62be456c83ff070a3e5413c85cb04e209d20b5c337083e44e4375816a85771d7487d416b905e107c1a1816a855316e4495416b82d616e447d416ba27244cc30782a902d62b941968d6b054e2582154ca11065a35ac153890c82d7183c89c9133057e20c431484a1062218643d687410ede1da435e86d10eb61c4439a8d691dea3e0c0b585b908d217ec238892b1eb60b8c17083511e7a059c1428553200a100427e416b8ae618643078d6505761da439a8ef50e821d6c6b4876f0e221b4435e81891f0616ac2dc892b06a23cf415481cb0aa61d2427c816b08023f3416f47ad865a1eb41a283470b6e16ac55e8ae3075e3ea42eb90930a9215dc2bc80b52236118c846483193ae2b741968d6b054e2562417c41f1f5644e45c99133066e14544f0860f15ce0cb46b582a712c520b62d585b912f51e262d78bce883f0cdc20f45098c1e190484f448b88c617aa20fd197083e2f1415f860f1f56122c3758707105a20bc7ce8105149e142416c8da302ce20c42688bb313ca1e245b048319f060cb44fc8995139520be3758bc5057e183c1a1852b149e3bac3a9832d15e627e2416cafd15d6403c568470797ba2f1c4fd8aff0f122dca295c4eb09a22162284c9eb17522964268866c8917465c20f8bc5057e183c5cc918b17062e3423786eb207e2d5a20fd197057e183c7d586eb083e1c1c7ce810505b2087c6d181670916142427189c7221643dc7778a550e7228c2284d10d0a1214ac2668b63177e27a43c4c32d1f2914ae2958b630e722efa295c60f0a5636a48a88711070a1dbc19689d28a132f445d78b6d099a3512245c6eb057e1e24271911314261d6c30c87270dfa1424245848d070a2b3c7778acc8f132be45788b0915b2403c39c4707857e183c1a187890e0e138c8c68167138e442c87b8eef14aa207c8c18a308e0f183c886882d08da20bc27281d3106214ac2af8f8f0e3e0cb43838db1133520c65b19183177d20be424887110be133439c482d93e62ebc8908b6d065a410a3c4c2bf105e138c8c6816714261e247778acd0e722bba3c4c4e315d220c4567846b1ad20e147fa441fa32e1bac15f860f1f5644cc3c48f9d020a0b646d18167105a43444268a411596135c5c489d5083e2d4a565c66d1aa637044ea4a419702452c4eb484d972627845d3841f16bd20b65738adb15ba2b94565861707fe352a3c4d1331f560d0c4168789109a42548b9816721a218645205173a12a44cc15f916d0c263e0c520832d1321425627890409483372c33687610e4245ca426cb8113ae2134520900d0cd91e2642a8b8b172627840e9900d0f1120b65738adb15ba20b4508846f0a5635a46d887050eb1271e271860f0c32142407b82d9043e42541c291990c863bbc33689c6a33327245b586410cd9463615f916d1b46184c16c80f70a1120be57c8b09105e2b6287bca4d13260cb48334a158c3e046c8c64a13942a3bbc5094e39861e0b5a4f1c32d1c723cf2284c51d09c6372c3ad86fd1e1e123c2fb846d13c61422868d0d1148228fc52490f713214636295918ca32f3eac0bc8343057e368c6c582d9232b0414187519382f20afc7ad91918c9e1ec28c7c3fd1dc545c68b88f328bf317e446450a5870a42928c6c4af09f542961c18b109f2b1904852427584ea3e5285ec3af0b4540fe3b483ff1b8613fc85e903e95e727ac4e589d913ca2054269873895a32bcc39c8ad0a31727641968adea313187c3a25187870a4022852c3ff2149388e07b8e22a30b010c729482f905e1ce28c1c4e50e71434628e90d08b8f15cc2e34f5b9eb643928c0c6af0e5d45fe1c190baa2fb190c3208bca9ee71d542b98f72a1ef36a438890b88f1314543c444afa1ee12ba1d5c5490756130a8bdcaf5065a27b2354c0570d5145468a891429ef305e47bc509fa13e1d4a8bcc72921f51e26295832d1f1d1ce61ff838520121e2438081670e761ce419251778226)) (q (ReplayFast.packedGroup 6 0x45dc31c87e303ce457213cc3ff16c5096e1ab894882e30cdc15f8171068e459c0b583430552096c21182e304f2145c321860f065a45d427e42e393e22dac29182e288470d1c30786410846145c39c84fd0b7223e227ec32d0cda1d4c3cf8eeb105e185c51844238e16108c29184fc8e1716e447f44238c82183c196866d21722134519425b82d60d0c8b3860f2266096c4ef87cd0cda292212dc7ed04b621ac28c85b91295096e4e2899107fe354c3ad870b0e6e16dc77189b504b6108c1928401220121ae307832d0cda42e43aa8a2f0e221cec1ff85ab1dc6291c12d8fa916ca0c923f6c5b912b10aa615487ed0b7224da417c53b0c521eaa3f6d16721661ce42dc89288f9b2d7428c8b908f970b648ca82d48f6311b42358ae882e30afc0b84333870a1f2a15dc53b1f510a9629b87b082e305ac15d8def125e21ac1528a050fda2f44236833302e2243a199c92f221a1f443e6417188ca11740f68f9702e20cca152c2bb1bde05ac497886b0fa20cdc0b582a5084714ec1a383451f690a960b5892f221a0a9439c89d315b220bc58c42a58c1e108c5b687530dfe0a92435c2bb1bde05ac75a845f10d62c9a497c5351e75243e0b5890d83da15ba435c5bb12c521666d28d0e90af079c312484d8e060a92418d1570ed120be196917e8577459c15d8fab0fa31f4428b851916bd1f465c9852316d91f2e1c18b188e270e143e542bb866e459c389862105760b7c41791670c42443431386130c1e1f343e8873916fa16bc4aa47d195ce2d7c5d2832d07fe1bb43b4816721150aee310910d0576108c5c99043175d1c4e3e886390e2620be4f08a050e72274a389c7d10c720b7c32187130f9b2e9c5848b7f065a42fa389c7d10c720b7c8b3816b0c1e1c4c39c8ad90f9a42e48b6871102ce05c4417471385be2b9c5af832d0e2645b2417c4fb0a521eaa3e8d1670c72108c8868b93175e410c5b647cb87062c3a3d5ceff0ca5100623690ce85bf11b42378b8a857718845b6416b857e05ac16f82bb08022f045ea89f51f562f5c306811305b212646d1846902ce0cdc57d832d0dda2dba2e3c8231abd0aee16f82bb02d61eac5e58fab17c60afc08982d91b46059c2e38dd917710aee19b82ba8f5b135c5c242bb857e0aea389c1670dd9169e306903c85770d0c3d6816b0e26183432082df1f56044c16b82d9043e368c0b387d10f960aec28a85c715da279c3a0875512d21b4435682a706ae09fc0e4808103490aee08982d70fa22bd44f68bab0b4e135c6e582bb12e11f2e8bd85c70f951f466e9830e8f972bb419689e68f5b05ac3d5c47523251c4e16f8fab057e05ac08982d91b4605e45e6816705ae280419b8985160a4574153832d1ba62eec3898da885bf0afc16f4749a2b641ca383cdb706c11bb63208519220d1aae316860b083f15dc80942df883e0b7c355841f02d615cc16f811305b23c0424c849f043e368c234837d02ce15fc3928dc3216e357c16f85b9129d1aae2dc897c8c6f011c1c985f78052089220fc2df1f5605ac08982d9043e0b5c4fd8bdd066e25fc57f832d054e45748bc841f1e65124e023849c880305e423a90350c9e3d6a16fc16b066e100408982d91b46059c16f85c70926374c2d585b9093e12644b580470c0218142f7c5d71ca616822e3c4d71ddd0b7e200811305b2368c0bc84931f3a374c16f89f115ee25d452f8bad065a354c15dc2a705750b7e6e9864109fa16e428f82df11fd169e30b8619149913f62dc894c85bf0b7c26b896489270d0c089916505ad11f626b84f110ad100619b840088e311bc50a44019f56044c16c8da302f244340b3860f08022f445848a050a2a0cb43b4898b1b8642ac6d488711ba62efa200cfab02260b646d1817908021454876442395f20cb44f944018ae63eac08982d91b4605e40b3821f05ae10041a18573221a183c1878dd30846127c1be857f0e4a1cac6e187551b520cb457844239ba6445438687290afe107e1be910288033eac08982d91b4605e4886821f05ae183c57c89f3065a1d4c394857f06fa0d0c881830e85bf1834497866d121d09d609a830e84e31aac368422788fa15dc210416b82d609c41138b95066e25e44fa8bd50c8209d45e085170bde2bea13acafb0c1a44e41a18bb114c619b42918b6e844f0cdc138816b04ea0b7c1134387a28e13e2113c343057e27fc271851d132e354c3ad86fd0e16089c4f6846d091e03dc16c8da302ce357c4e64227857e05e489c8da3044e279a16fc27102d609d4271851d0c1a0b7c581838722fa19b45358f9d10d50e1e271838706861c0c7b48a6a870f0afc0bc91391b46089c5dc42df89c6147416f83430c1a190419690b90e221c0c3a9866d057e0e1c52d846d091e03dc16c8da302ce44fc51b4387a272412452842df86860afc2718a170c320b7c57a8eeb0e1a0e1c6d18167227e2b4a1c3c2bf05b203dc082863710650b7e15f84e302f244e46d18aed05b203dc82a427584ea147c5ac427593b62e7c3068ae1065a1904869895c84e305ac7d58ba1066e3eac5008be30c822f5c28e8611160a0cb46b582a71309089e16c80f71e1d05ae19b822702d609c42dc890084e309c4113841f02d644e45e2860f216a0cb413a905721e635aa13ac32d0c1e1bac869896f1f2a253a138c33702d6462c113841f22722f1456f91390dd6) (ReplayFast.packedGroup 6 0x27e64fc802a980b06bc0d48c04915b02f412c88ac85573fb412982aa818f183c4764035806a031a81fc03f1c313f863ed8045092d12b67f0846b09593e062378f80a07b11cc24b5039977a21bc2698ba4a05716247a85013886e40e2807c29b04d50b8630e822d05c1345621e83bc8cbf197c6a74d099a1209541258d149a1334241278cfa9f673ecc2b35007803a01ca655cc6b19560634657500598c6316c6328437040a0d941e287729fdb00bc7f64ff584b2019a7f9c02f00c13f6e7ed8147027a333235ac21904c50aae35a82aa9fdb094c02f4fe38c32185c5104fd981de04ca7eac43b22093f3e4e1808316313f3630b91249f6b0ae418c4fa3838a04c27cacb63023628f2456c283055d1fde47287f703a622b214bc213052e08f20dec0eb03793e3e06781fe9f172f4c5ce84e317c13e262218373077d3e0e7298f73857a0c0c02182d69ed30fbc0394f5b8b0e3f2c35287330b7d3d4676f83a11e83003400987708a1b14dc2864f3d829a3cee071812e9e730a7c1214a5f838604c20f9c1f30a76297c2b64f0b8bae167a22ac42708a92b362908f8e939b27bc01580fb05ad23e622f85668c4723e431189cd13a5188e31188f9139e16cc7d589d293270c1415e8993159927362dc89cc9e07043424d4eff8c0a1434288837b2291102e31486530a8211142054ef58c12180c262496182263c02408c961102a138c40849d993c227ec272881892c313c427589d891ff258447f4ef18606376a777c32b0e813bb61818ea09d9b0ae4290832b1de21a2c3598318959b0c1456646c98a823b3227dc6c909f53b9e3078f72836b06d40bf4e9b897212cc10c4671809219c273dcde304810bce57b8dae85d30ba41df916f00520bcc1204e2381a601440e38e4a9c170a5c05a4e01885e0da41cf4def87d639ea6efc0eb200d371e0d7811e9b8302f40314db18cca01826d4cd8d023d369e30091909b4b18843d947e582d236a23a7c74f0d7a0b922ffc05500a6181c2ff83008f231f9467f879085c30ae41704d6980523d026a5c04d1fc535160258e0a8ee716343b98fc89a630f6c01880609a471a84332805f000a08ca3a5c13d1f9e0f3c6c6874b0022000c79c4d1b80f63d4265ec0390d9d32c63078740995b191428e8611064e3c0a51dc0451b4e045a3d2ca3b0f4932662bb83b694df073461f4a3b88be28ac7d58a3b14e5297e6fa8341067e110405a80d906c128ee2db8a6a8f4b1e942b74a1985860b5a4ccc1b90542159c06b8e1c8f4b29bc3d289990ca63aa415081b9016a035c2b3499994de326429b910b14be14f40e487a50c1a28ec4cc8519192a278c50c4a6f8c4229cc3138a6f0b5629aa654c5dd1c5d326631c8a72992b07d461a4c8d8a7a3aa261fc51b08da03e42478dc71bb930d61a0833f0169300629b856a8abf0744290855e973341a459284ed173104e66588c3f027233325eac03b00e92f2e7f48fec93f327b44fc40c7818e022a5e2c51721752f062cc860a977307b40d24bb3a27614742918b10975b18bc2d24bab8a3e169a5d4c47508f2061a5c8c1b5030d2e3631891589327082c4c94b8993e206923dcd04d1fca138c3dc4b8184ba09ea5b7c5351e152dae89189fa96cb32b46098fd917fd2d865b08b9b0a3e2d7a5b0c51d0a462dca4c7c98f1a4632641398d0a931f263c13682771929263e646826f1a0d05de0bb898e96bb0a3c1334b5788f63e8a497c92f22552bf60598afc837b06f40964b53815e380257ec0a705692bee106826895ef0afc16b4af5837a03ac0954af3837e061a13ccbaf04f22efa575c36d0055284e5098a8909ce2a6a509c4e314252ba609b8caf195230020a1c11f00121c8a09bc1371812050c65e4137826e04e460a4ae586f2102a56fc301038604b256bc32d224d2b4661f8d31049a346a566c99315970a7411f4a5988920ee252ac4ab1ea1294615e8fa284fb097413e4a4d890605dc5268a4fa2921442526c50b0a1a10340bb80ac94930b7c8628b92948305cc2864a3381fe0b5a518c36b13dd25f64be8c1d1faa33ea50ad11f2231284e2768a8294230c04507c0ef0c1527e6318905893e303fc01549ef85820b0c01549ed858a27b24e3c0411c3113864e189fb09c227824bec9c712f927b6163802a93d70a7c11f49df93be20e42788b1e93bf13ac271883e93af01347f949d58be612324e8c2db05b20af418749cba25a41848b18b9a93933e4c16c82c10055271e1298247184d27161938e24932b044c16d41db82e6076c0cf49938c62377a4becd151faa30d2073c0e701d2182a3f0c0a7016207fa3d7c97d1a2a094461a47918f2216cc3f0478b8f1616cc3d7499181da131a4c7c4830a1925f61278259184d25be30684d11f152596240840c921f005c011805100ae0e5c1fb44e988920fe2267c90f099e13a42698b329097139c279884a92c3258426884eb102525864ea84df102125664ac84e709a22cc24accb2509b62e224a6c5b9127924be31685a0921f2e2c42a84dd164d133e42384cf10bd23fe4f089e909a62062435c4c71d361302426cabf141a046c41547ed9fca1e623e6c1790a211ce68b88d5e8e17079c2b7466d8ace179432944fd8ace15bc29e81de884711747734171866e05c2154c5ab0b6e16e487f894482e30aa40b842e388be0fe2154c16b057e044c16b84990c02)))) (q (q (ReplayFast.packedGroup 6 0x10dc0078aa5074e318c1b1803b0fb60e42007c6e10dc636346fb811f001e08ca3b9c3c107de0fc46328c6306ca10dc55287730dc2003c6d4467b80a219ec1f784c3049e459e7438c5e8cf7034c339824b18b1050e37986ef0cf6050a721c05101a202d26efc1a51bbd0bfe17f916902a305446304e23850a0a2462f8e4318b90bfe093916718d20bdc17f917518ca10dc7119177854231ba8baceb31ad9459e0938053084e459c633517385ce45c6215842d22db016c636516985de05928b3c425085210ac2168c6518da31bc1b983b700da360a8b1c24918c20bc462d4f2186de3c828afcc6105e2314a78cc1c50259031689a804f18be0314129802f00c6198434a86db22be316c1428205223208c463782dd089a111c6368c671e9e38040d981b10942314c78c8c54a2bf44d462f80c504a600bc03186670d6e198434a915f0b02458c637844d088e31b46338e0122cb128c635516398be094c06282871eca0ab41368c5ca2bf38ec63384470cb631ba8aec0cf05ce2fd489a8253005e451a8acc257005e3b6a8abc13318a5454e2168c6e842b082c10a82d8a2a3317462c8c5f04da45428a5c21318ba087c05380cf01a6034462f826d22960fb42be915184aa240a8a5c21318ba09b46358c6918ae156c01483b7182615b412a89009c4710d47118c6ca2930d7c6305147817e018a89fc0cf0736113c89f83f300ee450e0ad8c60a27f00ec6be8c60a277031422b5135879631aa123c26d048e0ab2899c2f118c11cc62c28c630afa0f1c78e87310b7d44b6032825104ae316c895d03318b1449e14b912385da318288fc31f1b453fbe03e8feea237317478a8c54990b034c64283c10ce5321614684370b1a093c642858d086e386c34f83a100263f2288cc0c5051a09341e79012a22b3f546315113818206b48854e238852388c634510da21a317433586a50d9a17442e1910f9f7a319a886c449038e014414c8f270646033c7e18c570356314c25d8f1905fe1ad22e7c587049e19ac35286cd0b9e170c8488c668b9f161c14285cea217161c12790cb00fa01ec62e8c55064637ca865c2850ee2368610182091b423172617c587190630ba7a9c5cd21953c8e06d8d82990700040058c829d9f01fc2138e409d7704cc7dc80ed1d713a6600a8c608cb7196c6ffc24f04aa2bd66308c5b0daf381c62c465b8b0a0f3414384290dae0e8432d86e28daf0a1c2c28429190a0d946318013000e0a1c06286d7055a16141e686630d3e018c1198bf518b600ec7298c5904da215e6d68c5c8daf161414384290dae1ac23abc3d118d51b7663084bd82a62fd4190c3d318d500560d3801518ae37fc0a880eb026231540d88c6d06b614ec88781fa802b06a40d68c5518da3c6425a84bd002a41a462d40159e3212ec7918c5d18ca2bd40a98bf518d60f4c2508135002a016e3288c6e802b00547a980071d9d005621b858d041201f41468053009a1dcc1d0824d04921b743718e1b0dca317c62c8df70cd21d5c16e80150dbe215c09a81511da2018462b8c63005a06a40d68c5518da03ac78c84bd096a361c190836f0055005605d805b18ae005406e8dfe90af2bd462a81a7035204c462b80d51d32215c75d510782a63182552c58d06ca10dc1d34223840e088a1e4c3c9188e0f3c6a343c987860f2462749df8c822a924e5c9cb13be44d427984ed109d441616a8ddb1edf010c08b4ee789d613c45ca4cc384ba3b9a63dc3291edd304e25984b91bc527666798c13028232e20eac0bb03a909be137827304da31ea137cc7504de330a408c81113b12a963218645154932ce8828cb3083231a2882c41b082a319a734c0bf1cd2115280fd01f17c133ee214855b0796115a671c01d07711bc602383968dcf105422a85c3080b1bc4373840488ab105422a4c2f851a0944720496b977a16e44b54c25865e30ba60ecc2504a2092c60e4c2599f6095c6134c1b837e0c920f0c1e10ad921e60f08568900321e44004c119262303e6718251181d24c612b824b1821220628e852110fd21e644081d3039e21e2440c931039a2202400c809100207443f74c1781e205fa5fccc2517f2305c6128bf91835309612a82570496309260bc24f182d440e196832f111d440601d8072a1f70f646a450f78a4a149c5ad442188e61082879c1e70fc543b61938f6f85723dba4b7c61712dd3c2e30286011e1543a623584d1091d36fe23680f9091d32ae6a98dbf1a9d062e0c58caa9f5b14548924cad870a32b27b8c60f1f593cae12e906299f3180c303859e97f71acc6a74bf984a2096412b8cf886ab1484195864503a20d525fbcbf91e562fdc1368bfa9e5709bc1398c1a985f14847954c198c063dc22becc590afa318a3afce1b07411a163af868502dd2fe65fc8c1904ee30ba869c47b0a25434631390e8a19f236c28e88e6a19b148428e88d69caf150472b50c584fe46042bf4f3f819e3cfa85dc1ed0ad142e6330805ea16f152475450b588ca4252859cb9709e2214a84fc4e309d6219242dc4eb10b542560f8856ea127097418e4d6b8c8a0c9c6b54991932221aa845c047008a2742839c29d1bd208f410a82d4a0d30a747e0437986f2140c2094b8186522e02256c39b095939de00d8e76a0c300f40475059853a0bb47e05057a0ae3eac433505790c616e440450559c421b0c824c2c105a9) (q (ReplayFast.packedGroup 6 0x3c8a33dc44b0182179e14a8e428b7f0a8402880c101a2177405a43f1852a38721e8c0bb028e018206fc0df18d5075e03e826d1bd5037e0618c6507a2037c3288c5f01a631946378d730ce6316412a873081bf014421f80d3018202d46328e3f052a316c2c485a301be2512061c0c306e60dac63181d7196631a41ec838918ae31ac2ad856f1621075e06180d3200d030e224838918ae29641db84a1097631ac62980c318b6166c6378223034e075c63441a7885a069a111c0c105020a1c11141d780a203040698d730ce6382c71f906a834f06ac02580bf0ab60f8c0a184568187069c0618c6908920e2462b80c101be075c14082850447390c62f41d794b2160422483b7094212ec62981ab017e3fbc68d8c5d03ae31520d3c0c318d210b402d40df8496093c62c8d7918bd030e22483b70976016c1c48c5718a606ac33d82228183030463481a70372315c0e181bf038e314c06f8c6d232e31ac252811f0d021c6c7a640bf817e030c8ce41c58b12316a060d18318b6028c6e38bf50712315c0608c5f07e2092c6308c590ce63a3c63583ef038a314c63286e11b1a35c21f8c0c118be371c5fa838918ae460c62d80a30b7e31ac1f886810386314c3998d7118ca0fbc33e85e718dd35c609f8ffc8e67371c5fa918318b6028c2c48d7118ca00747b445bf98d61a941f8c6e5038a371c5fa918318b6028c6b9807307e200746b843f19b8e2fd40608c5f0dca07146bc873318c615f41ee85be838b371c5fa918318b60f041f783f118d631946318589204e128c25381c518d903066e38bf50712315c8c18c5b034e093c14280c1231a0f041f78c650b12464c7a84d718b0216246b88c64a31b460c62d824f1b8e2fd40518d730ce6318c2be894307ba31aa0e2c1c518a5371e6e380bb2329371e8c68dc718d5197e193865e9b8f460c62d8251038e31b41f480670cc219e40e181bf18a6315425280df1b8d30be128828d185d464e21a91929d1b09ac20983111d19467e06080bd233b315c1c48bf49ffb069c0e181bf038e314c06f8ffd18d9460e8919182a337314c8ccc38918ae465e09f8c6aa32b06e462b5193838e31b2883d10700dd464612b8c58a31b462c62b81b71e6d462e0a38c6aa30f12ac1d25183815e085411e5181894a31aa8bfc2dd0479173e02b80b51e4e0a741498c5d18b6173c62f5179851a10942ea516398a645662538c6aa2af084c62e820b18b212840148021051631bc2988d8318da12ac632859b0d73112c1df4531851631bc1418c5f0d7214c289fd13f0b023ce28a1c1c3026544fe049913f18be1b0c8ac8c58a27f0a0c7cc4fd190ae0a0c1458c5f18de03642208e3e9f330a5c62e4f5b888a31b272ac0d51ca91cc663183650e61399e1f790071ae10e267e88c5b019e3e64637838918be450c337807700de31641e0803b04963d6a1c4d1430712319412780cf00ee399c1e083ed208f31647adc57d1eb53e6662d80cf208e317c1c48c651f32450c03b8e6707da41ae2be91508713450c1278c6b227e31a46b98c6306ca0f442c48285019e01bc733802d18b215f41028388a08f01442f38c69227e31942258e969fa3318414e82ed1fa235f27ebceb307713e6622580cf00a23e62004c00900163f5a822cc6f086e10e42198c6518da319c2a08d9a9d4706ac8af46b98b36319405b80a7014602947518bf501a6033c7218c6918ae317c141826d04aa0ab435c86f919f631aa751c59b18ca02dc01783d504ae018c3338ea30d6e317c80ec283202309b41564ea381b231a47518429085a31942cd8c6e9f9712ac75dc65118d9283e17d813301da283a751c0d518ae0364634802f07ce451c33486f9203a31aa6fcc0d117ea00bc06c8c69016e028c04e8427085210ac2168c6718ca31b46378373097643f47c483c11d76166c16e916318b608c46fc80628a6303445fa80d518ae036463480a51d46316c2988fcb047d14c60688bf501b231a406a8c571d46316c052901118ca14c411f501181aa315c0688bf5027a06ac03e804901b231a405b83cf0e9612ac7f98c6d0cc21c8c145805a8a6302dc0688bf501b231a406a8c571d46316c014813d0356029c1dc83bf078212846098c6b1fe631b42ad86610e2a14c27e5c427085210ac6338c6518da304c7c44ea380fa0a2412491710ecd38b60958c5284bf0a0c13682ab1c5a097a0a7c4a10956455a062c1b3036206b46298c5518ae053c0628bf49d2b1a548918d5d1a9a31942c083d5074938ce1f480bd0cc21bbc7fa814718ae0b9c6ffc42b0aa244ea098c2a3016e113c1e081c901b61a740368c5318c20bbc80882970262315462d807b0352013414287731b5312ec6364773885638ca36bc42d18d11ad61918fc30532193c35a46a18646411a0ebc3231f86015c0e384491e4e02dc14c81d718be03447a28bf518b204f43508c5b1d460b7474a8c608d430a5c7b2862f05ea1654305469d81a2317c6ff83908d331b5c6304391819e315c0698c6900da31ac09f855b0fc620220ebc3230892071c79381d718ce141c83541d78892071c7938c6b00960c8c09f81d703124112111c4a101a61dcc1c88c65087a088c2c3867c8447014434e86a10d32363408f800301be19cc0df8f2718b202d462e82930446317a33ecfcb0ce63162008c0110026047c33e8232872312843b9828d0b1a) (ReplayFast.packedGroup 6 0xa0406e8061084a1124221843d18da319c63481b300fe02fc8c08e0c80c30064079806118d203ac8388bf481d703ac62f919f004e03cc1db809f18d63cdc0908d8d0cca0fa47fa40eb80c231a401380f3076e007c06082f101b20fc48224061804e03cc1dc8581076e027c6298281017e03c46368c6b0b9e2fd418881211e6e0f9462f867f1b1a03ac6fb866518b6018400282368b9f0e24061813f18ad0c4601380f3076e31ac04f81211b1a3cdc1f286650cf903c605f802701e60ee42c083b708fe128404f8c53050203740d9842b1c1a01ec0048c5518b603c42ce40f3813e0f040798d8d0cca173c5fa831118b603ac62f8f370cfb467c7fa437987d63cdc7098c6281eb027c012842d085631bc6368d5b058e3ef41bc80f481d7009406082f1052203aa188c5cf17ea03cc6c686650cfe37dc1e0828102520c4462f809505e1173e07986810df20f041c483ef07da315c6348c6318d6156c229867d18be0bc433d915286230f041408251023b04740314129849a1cc408ec005046103ce04f8c53023a026c0d581af05e2315c62a8c5f071203c40798bf50252316c126812106210c4e2e78c6e8243027c62980dd09423cdc09043118502009c1df85811d7208d463790010d4904a614e8128823b027c62980dd023a466479b8bf485e30a4c04f8c530502037400f80c1016a1d4472180b701aa31a45fa8c57027a06ac08e8d451b1a000433287328253007c06080b5013e314c01281b3035606bc6368c5718aa3b64078859d047d03ae52c8c6f0b3608fa04fc09f22ee027c07580ef8526317a075c09f016603bc0768027004a0c4462d80eb18ca16741df8129048103ae1888c5b233e0c4c5fa825918c203ac62a80ed01de0a0401282f117820902189c09f014a00648834311849e0c4404f8281062631b421c8587233e3fbc344c29918b9163e8cf858d1fd6316432d8c8518d1162e1f48c6a8627009c00c8025062610b421b8c6918ca12ec73c8def07820894823431386220c4a296c3c11c810c4e8cf910a8623027c05980a501d63154140801f012206c40d48c6d18ae360c1c48e97053a31bc5fa8c5f18b609340b78c6507aa404a0b7c0c10b9d027e00f80c1062602d40b78c6f013e315c06b8e551ea6317a04fc31118ce346c0758c55035214b41888c670b16007c0608313016a02dc4978c5b009a01ec14080dd004e009404f86891fde3a3462e452d82de31bc497858718b50c460b78c6f0b16007c0608313016a02dc4978c5b01d6315414084330a5a31942c6858f18ae06a4188458f816e0e24173913520262fd2296c16f18de10cc2c58313125e316c14080270a5a0efc2c085d50e861a7c6d082328a5b05bc6378433003e030418980b5016e24bc62d804d01d6315403d80ed050212846cf8c6d036213dc296809e86231d5c7a8416f8b16007c0608313016a02dc4978c5b009a03ac62a807b0502037401380250ca231b40d8840d18ce10c47a7809f0cea1ac43448df702de0c441358c5d1be20b741a6834f1b6e0abc62f458b862624bc254cd8f18b5100e1778c60862724bc62d80eb01da1b34189824f18be31841928e9086271b3462e80eb18aa03bc1898c650892110c2258c6d0a26319c63784f70b8625d2189cde318d224bc62d8dc70d9a31741048425009a03ac62a807b050203745f38be91b8231bc226844718da319c0d884f7226a0da404f86df0cee1dc43448e1b0dd2162c2c7816f02da38042018313062a12a47234dc1841210940758c5505023f242c686a51fde1b940d88dc118da0da42228c669bc7371c3668c5d084a029c4978c5b01d63154140843d1d0610fc6328c6f18da16340d88fee9b8f029c4978c5b01d603bc05f8d7118d210fc21d85131b8e315405f8c690876319c21f8c6d09ee10f463785a318b602fc634843d18ca16344b94dc784a22fd47498c609b83109489a83a09b1f0304127825118be390c5fa4d71803e030405b80bf016a11046344d1b804e1094206492fa26624ba2cec5950b3a182a5e0cbc118de10dc2c0807b07aa3a6432c492f804a08f2140c92f0502009411e9123125d04960928d8f1c012f062c98bc0925f316c1448c5d05021b3601282648ba30a3463780c10882388a296c7170a6500561778014880b2fd41f285510a5a317c05f84051fe6019c62c82511ec6316a202c42b0cc21c54202452d97ea0f942a8842b017e3fd4718913a880b366c27a852c86cf10b42278c671966114c2e1836708090ed62c3828d04a208cc35286cd22f10a3e31782390b4109262bc85cd00520094060824918a604cc7dc83b50c5a0ebc6f1892e849310b405f85810052012c68d824918b6084c62e807d051619d438c85d10b86423c63342499a3602fc101802101820a346b8807d00fe3174633828f041a110c62c8e43016a2fd406a824918ae08cc09e86db0cc238aa6b8c28d009610b405f8f849a3700840d981ab18da315c2248e96858b0b1487090ea94b310b421b8c690ea23192399c3e700c11cc61268dc08cfb02fc2818cfb18c9140e1e0855b0a0631b4215913a8a070dcc02b83c10ab6113c1fd913b085a31bc7d88d9b0cfa140c62c80390e621ae44f78eb88e63015c25c8cbd0586182a229c0bf089e319c659842708a519f602b867d043e015c15180c107da15f46c1813122a119f60e4844f0546))) (q (q (ReplayFast.packedGroup 6 0x5f602c8c65013e458a075c01f018202dc05f80b5087e31a2004c0250012316c14e917f0012316c14e809f18a606cc02c8c650956012c62a828101ba03ac706807d02eb1a8462e40eb804a03ac08fc581047d00260ba817d18be0164632811f18de1634149809f18a606cc255828101ba03ac0048e0c82eb05d462b817d18be0164632811f052614a40258c55013e314c14080dd0032007c06082dd18c20d6478a8c5d215201f40d380b7017e02ec05a8c6917ea116c03941a7836612ac13a868682eb05f462f829302fa317c7ab8c60823f05f462f809f18a606cc02c8c650956012c62a828101ba030414a8d71023e1a1c70681a7026a0b7462b835d01aa0d340ba81f6823f012c62a8027004a01f403f8c5d023e319a0d3c17d18be0a546b8809f18a606cc02c8c6509560a0406e8687027a16fc5fa417d813e314c0d9805918ca12ac14080dd233e05f45fa838918ae0bc463781a7232e1a1a0d3c02500fa31740d3900e85e3467c04f8c530366016463284ab050208de2c6824f01e1069e025832318a905f68cf809f18a606cc02c8c6509560a0412681218b1203c208fc44704d605f420940f19dbe3d041d3404b823e03c4637809f18a601ec02c8c650502007c06082951ae2012c05a8e4301aa03645fa8c5718d204f42148a551d75012e0788c6f013e314c0d7807b00b231940258281084a111c22684410cee319c6368c690dca069a08fc0f118de027c62981af00f60164632804b0502317c8cf811f0cee1b940908447089a11046338c6d18d2069e1b484ab226a0e7a090c05918ca027c62980f118de317c3288c6d0956467c0d7828100f6012c08f86770e36009c29984f509ee104c633411f81e231bc02c8c6501eb10d475d40f18186316c04f8c53035e01ec02c8c650502163421b80f1023e317c2c780f517e9047e14980f180b231940618c5b0b1a027c62980dd003e0304078811f016e02fc8cf80b518d2317c21f843b18c231b463383591cde1a1208fc09f18a6030c62d805918ca10dc0d7828100f6012c33a87190b1a1752078c05918ca10dc0618c5b0b1a027c62981af00f6012c14080dd003e030416e80eb0cea19dc706869b1bee1b94255824f046e31b462f80131c9a0e841e68c6881d70164632809f18a6037400f80c1016e02fc05a8c69087e10ec6368ed518cd030e0128071853a0186891823c80b3030c5fa80710b02018416e809f18a60a0400f80f118b6318402c8091036606ac0d7811918da315c62a844906b63c5474b8c5d18be082412682330db61984075405981e2316c0618bf504a2018414080710b0201640618bf501ea0b740608c61023e317c1ac834d0ea231a405f8fef18ba3c5462a807b0ee2081488f8c58823f027c6298c6101862fd402c80710b020a0406e8027233e0934090844b034e0d6c62b813d1a46363408f84a1076e0f046418e40834f01c409085910b2e112c140919f00b216040618bf5049a3fbc62e806101ea0b740138019003e0094060834d1e2a417462a83b700f614b2090d19f00b2442c63740f585260a6462f8c5d233e09347f740f180c20b740128f248187030c04f8c530712315c0d5805900e2007c06083ad07de1a7463480b5017e0a84149829d18de317c8858c5a818703c404f80270032030c03980a7076e364c23f84c480b3027c629805917ea466402c8bf5084a027c6298027003e030407a80b5054241146378d6d0dad03d634e80d3018631a42158c6c81e3027c8cd4059813e03c479b805881e3109403082dd004a030407880a504b2094462f8e3f18b503c611e812080b3016404a80eb8b16019a02cc05922e231a202cc027084a037404d809f18a6198433c811f09420edc02c80c118d6129463680eb18be0964078846122e615340af8f011f56415c26684d710a903c633086db084a007c06080b501e20a7462d40f180e2160400f80c10cd63c9c62e40eb803e3a1a038c09f18a603740138071077e0ee425080f118d20fbc5fa8f3701d6026c04a811f1bf60de2075c02700e20ee40788c6907de2fd41f58c630062027c79b83c1077e128462980dd003e030407a8c6d0366047c0758d8d016e02f433280b518be0194148812081eb03c4634801f22ce009c03883b901e231a41f78bf5013e314c00f80c1233e03ac0d58c5705ce03ce6c1831281e3009c03883b9013e314c140801f01e231b40798bf51e6e03d404d81ab035e315c62a8e9718be1ad40d38c5c855b00c4734910e834f2fd463580bf07822f9c5f48ff504b2199c33486b70df222b415684570aae278a07ac02700e20efc04f80f317ea3cdc05f83b907821284629828101ba047c0758f291b1a319c33280f500ce04861288c5a81e7009c03883bf18d60ee41e084a1013e314c14080dd07120fb48cc8c5718c606ac2ad81a7023e31bc340867b0df2317c281845281e302fc013807107720f041df84a1013e314c0258281036610ac0758bf50712466462b81430ec903ae013807107720f041df84a1013e314c14080dd01d6047c3438d8d000236c2075c09f1e6d01c603082dd013e314c14080dd004e006401280b3014e10942248443087a112c1228c6d18ce31a46378c5b036601fc05f8c6101d61a1c09a80f1077601c43128bf5027a315a078cc53078246646178bf481d7027c6298449230231b2030c09f18a6) (ReplayFast.packedGroup 6 0x34c62f8c69050609b412a84291bd501360388c6f035202640268c590262316c8a589ea826301c4637867b18be06a40698c69009a316412a838918ae071437b86b70de61a7c04c80a5233e112c0608285040a091c157823118ba0d3c16e81311b660d341de83b9063e4222026c09900e231bc33d8c5f0352034c63480a5233e112c1c48c570072391462d804d050a093c0e2815318a606ac34e8f05077a01d463384a1026a109c0a141c5813201c4637867b18be06a40698c69233e112c1c48c57038a0ee435c83c107221d946d48c52838b0dac1b98c6318ce0f6422a409980e231bc33d8c5f0b36316c12781a901a631a41c48c5702a6314c635855b013106a60388c6f0896014406fc0c11c5d01c6028800900e216042c3858518b631947b28c5d01be31a405f842d038a316401c820b1c8a00ac052836306d60dcc0d48c6318ce0f0437341c580e21614632858718b616040e280a5229608fa0e2c0710b02161463280df18d210b405f858718b63d9462e828b0712315c06081a907820fb46318c6b0ab6115c1b386f708861adc71f8c5f04aa40420d4c0731e36338a06fc0d31ccd01c603881a918d235cc63581c518b6037c62c824b2009037e0d48c6900e2319406f81c518b6034c02880c1190a317c149845b0169071610a807901be01c46328437035231a46b98c63078e0d941d086e501a6013c1c48c5701823d9462e828b04463a8c33b919f038a317a111cf6518ba40c48168c5f18b209541368904842b01c42e680510012168c10a8039041600ac2bb859f0c5e37a210ac5cd00e2168c89381a918d235cc2be80df01a603048a881c588b638fa06fc1a918d201c46328d7318c60f1c635843706ca0e84370871701a60e2462b8077026a037c63681ad09463aaa0d4cc6b035201e40388c65079a02fc21b804f0712315c67d86f30df2386c1d083a506d2128c2538c6718da314c0e28445044619da0d4c07118ca196c62f80d1079a02fc21b85cd0712315c06085a31c7e31ac67d86f31c360e841d2836909463d6c633407180e2029c21e844318d2319c0d48c5f042a0eb46bc910118c63a942be83d916250856038843d18d206a462f82150712315c2248c6d0aaa110c2b581a513ee2f4c5b88bd911ca0cc411085731966431210ac38918ae1124636843d18d2155410a856b12f508562218c67087a31a405383ad1af244042be8ea512a106a6038843d1ea501c6028800900e20a0462f824f04aa316c62c8c610072082c015837506ee0b342ce860b048218c417440718352316c10a8070835306a463684390712315c060911304ea317a0d4c2230712315c14c809b0352443462a42998502317c8cf815318a6442c2168c6918d60fbc2e74281818209d61498e4282a7002463081531c2d04fe1428429079a162489d86f31c361a7c73f409981320e2462b81ab050a01348cf805107c61dcc63685cf072204fc130c42d1b0631ba09fc285009a132204cc38918ae06ac142804d233e01fc04c800b18ce0dcc2218c6b07c604fc89d86f302861a7c2508e6b0465075e22385e6838b315c0d681a918da377c62a41a78712315c2ad8c6a82fb10a41e18e60823b0e2462b8429089a31b489a85552275024e6328c5b050a02fc212865b18de111c2268c6718da44d48158009018206b40d98c5718a60e248b28bf51c021b8c3728df70cd2019c08e8135012503161518c6f089a31b402780bf084a082c1098c5918ba0a0c0eb80f10189048e62f919f0896110c6378c67047e082c1098c5918ba095413040f18366457a077c0630cd21be422b855118d503ae22480eb077e304c56540eb98d60f9405f802906c60dac1b98c6318ce109c7b289eb18ba1b9c63740dda24640c2061c6610d4e02947228c59016e030417682451a9a080c12f8c5c817700bc05b83d100c6315c12980d518bd02561268285233e002406086630d3e019c09481351e6e024e16e812a81233d2c62a40118176315c0a8919f18be02fc63480c101861d4463283d5016e014c1f88c6f0b0a393405d8c571caa0024096812b01ba1f8431884c11ab218142cf8842801f467c62f80bf18d20304061875118ca314c8ac8f3718a6467c62f80bf18d20304061875118ca0f5404a8091012603ac6368e4d087e015462d8d8f0b12004400783a081d73cdc629919f18be02fc63480c101861d4463283d5012a0244075809f230e01540e240eb87aa1b843728d8d0cd2048c7ff82dd000644b206ed19f18be02ec8a48c568187467c077409f818202dc05f8c69233e317c1f88c6f0ea202d4632843b00b20da463340618522018202cc3d51e39012e0d68f4e803f03641f84009804e0164632804b18aa00242128435085e31b463385070825002600f8c6f00123aea00fc00918da069c075817d0096315402c8c65013e314c14080dd0032007c06080c318be396463480f118ae06ac3a58bf51c860344222806f18ce04d403f868681e3069c0048c6d003e030c62f8f4906ba2bf2061c05918ca030c62d858d001231b40d380eb02fa027c6298281003e093c07881ab18ae0e2476b8bf5223231a20d3c17d0186316c02c8c65034e0a84637858d05260a6462f8c5d049e196c3358c690d4a1b947aa8aa518ce35bc63141a7a2ee012c62a800918da141c63384f502fa030c62d805918ca163420385c30d11)) (q (ReplayFast.packedGroup 6 0x319c03f86770e36013c634844918da3d34635409b809e31a4016803b18ca003c0268c5b050a00345fa824d233e012403e8fef1eb21b7c2c087190cc6024c631836b01323c147e28c6718de170c2e94099801a2fd4007804d18b60f0404a409380620f6c8a3404f809e00ec6328057087a037a038c1ab18ad013e0278c6e80b30024060813502560bac630404f8076319421e816e805b00ec6328057001e013462d800d17ea09348cf80c1084a00b479b8f2718ba013c634805900e231bc6ba8c630062017c33086db0b0e19aa027c04f18da00ec632805704c101c6060803b18ca015c02c8c6f0866319c212800f009a316c8cf800d17ea09340168f2718ba1604822866b1b0a1b6c330837880b3013c636803b18ca015c6c1404f8076319402b80c1085610e42188c6918de319c1508e10805b00ec6328057001a2fd4007804d18b6093400480c1009e04ac09682dd096e12ec6358c6d085610e42188c6918de319c1b98e1107d20a6c62e8df10db619843988ed3005a318c4f690d71ae9013e01d8c650012030417f8133097631b4215843918d23a0c637403b8012030401d809b00b2013c250812d05fe04ca032c2dd0012030409a81191c5900ee0068bf5001e467c0268c5b050a09342c4803a809f01640298065085e013c6334065801e013462d8285001a2fd4126919f0241013e0278c69001a2fd40608e110642003c0268c5b050a00345fa824d233e404c637829b0b12317433586a50db61b9433083a3000e1cc202cc00f009a316c142800d17ea09348cf80590b02019463780f5007501960068bf5001e013462d8285049a467c190901280b3314c007804d18b60a140068bf5049a467c024805918de163421b823700f21dc434d8723000a046c85c4059801e013462d800d17ea162403c876b1d75013e1cd800f009a316c142800d17ea09348cf80c12232024c1e7842918de013c62e829b016a014c62980590ef2012439186df0ce21704330869f000a019c08d8230809f013462d800d17ea003c126911918de0e6c04982a1009e016474e8c5280b306cc75d404f809a316c104807d085200345fa83cf001e0a14126919f0092002406087230dbe1704330869f0942019c1188135023604b4629404d853a0154060804d18d238446338059009e319202cc04d18d201540608e4e809f013463480550182013c7258c6c809f01346348055001e467c0068bf5018202d42208c6f0b0a0a1c3b68015802a3182026c055001e0a8c0068bf5018209641f380b5009a048c632865b18de03142268447048a31b463382dd01e2457c25581251c02000c3728669003d0136007844f05460134632859b0bd501362c08425001a2fd41f3800f233e030432d8c6f089a111c6368c671c761b8c70d86e50d6e1bcc334913b0eca3fd42a78c57026a07fc1a788ad10ad003e0078c5e802b00540d98c52803f0f3c8a3401187b639a2007c00f0b0201c400780c10b0e16246378c65052a1aa2007c00d17ea003c02a8c5b04a21e5467f800f801a2fd4007825104ae2bd2007c01f18de0304007801118b5003e026801f18de00345fa8009018238fc212809918ca33e41ea809f18d210ec21f8fd118ce31b41b480590dca19a405686c318b200bc0278065001e04d409540ad801a2fd403f83d501e2196417d800e813f00345fa83d5001202fc0278c590d86082c3178f2118c605f401886e50cd2451a04cc42505220024060875108920ec46348c6d013200b40568239049102660068bf5052203043a88c6907ce02fc077404d809a01c606e8c5a809f00345fa83d5005e109400480c11db6018c6338661088a1a5463683a5230e457c0a7404d803e31bc060801180220a4c05a4011851a00345fa80c101661094008803b18ca1d44224844318d231b463383e71d9e0ed40d8820918aa31741918f45040a316201dc3d50ca900460068bf500120304007809f00221b8c09a8df71cfa04aa00fc00d17ea030400f829518d202d405f844b088e31946338e3b0dc637dc2f0803b1db600bc62c8f6318b619ac62e8f450646447a01dc00d17ea094412b8c5b1ec63162006c0c100a201c46378099001a00ec62f82950bb202d201dc00d00e231bc02880c10262003404c8581009a31940388c6f00a2030421483cd02860a7c05a8447023a319c37983690ebd003604c807118de04fc62d85990b26034462f80d318d2013463283cd08521604060800d18a6069c89d86f31c360e942508a0e801b04fc62d80d118be034c634804d18ca0f3421480b701321604027838918ae014400481ab02a644ec37986ef1c360e840be83a5001a0da4631872318ce00ec8ab8aea82a701c463780d318d20e2462b85551d7504fe026813f18c902660268c650132316c0a9813f814a029c06880d31b1e317c63481a7027d054e0268c650132316c2c4807118de0e2462b80510182050c62f801f052a075c63480b518ce10a41e6844d06d231b41d08d770ec9050e62d804d00e231bc02880c1049e050c05a8441012631a20a1c07122ed04c672d8c68813301c4637838918ae0144060829f1e723d944f58e451d46317400d8c59013202d40378073026a0f041c48c5700e231bc2208c69089a31b42aa80bf084a01f40268c65009e115c3b986f505061a5c62f81d9069e2bf204cc07d009a319402780b701a2) (ReplayFast.packedGroup 6 0x345fa80c1000604f46308c5705da381c7fd4003800e314c00180710006012c33386b70cc21a540038c53035e31540008c5b000a004c62f800b05ea0bf400a8c65001231640ba800f016e4072004c00f05ce0294050800904160044631811f02f9005600782e7000e314c0d98c6d035e31540068bf501d63b642ce400b801e000c02586610d4e001c62981af18aa000462d80050026317c05b80a5001a2fd400480c1002a31740058698802b3d2c0f48f148017081c12f40038002316c002800718a6003c05b800d17ea01246f68003005e351462c82dd0029001603e807b18ba1a8462a4001800e314c00780b7014a00345fa80090182007c0008c59040a002c33086650d4e1b6c34b823105ba3184002802d18be097c62e8031069e0d6c62b81ab03aa1d9c0c4807b012100c60068bf50182000462c8205001e02dc052801f0016198436d823105ba0014353802d18be097c62e8233000e314c0188f151a9606bc62a4005800e314c0008c59040a007c00586610db608c4630800f016e00345fa8049027a019462b872306b60012005c00118b200345fa802f003e001c629800f016e017c031813d18ae0f9c1734001800e00345fa8f370001001603e807b0016317462a90030461000600f800f016e00b462f803b069e000433386b7055d000600f800f016e00345fa805f00960004002403b805a317c00f800718a6003c0068bf5006200140d981ab18da315c173804b0cc21b6c01d8c652232016a01dc00f000e314c0d58c5705ce06cc63681af18aa007c05380a1001a2fd40048ed9007601341568c62809b011c1b5802b0406361c11984b90b0239c201dc00f000e314c0d58c5705ce003401d8bf48097003c0038c530356315c17380b7001a2fd4033803b87ca31aa002c02d18be007c0038c53001e02dc053800d17ea012439186df1bda275c330869f000a1284033823307820e742c083bd18c900c60038c53001e02dc0068bf500fa01ec04b8c5d18aa400c351402d803e001c629800f016e00345fa80d518ae06ac3518c6105ba0d64009807d00f6446a009c00718a6003c06a8c570356036463480b7001a2fd402487230cc2004a00fc00f014e02946c740158416003c052823c8023082c7904007801e00345fa800701aa315c8c58403000e004400a8c5b01ba18b400f4015801e001c06a8c57002200b463284bb18da06b406c8c69085631ac2ad800d17ea0f947f38015016e0124018804b075e250451287bb0075012e4bd8a6500f200ee11487228063003c00380d518ae03646348011005a3194635855b09763f9c6368015094202dc0068bf5009216042028c67009608ac1178910805b005434a800f000e03646348011094200345fa83cf085216241d2401f802a1a54007800701b231a400884a1014a00345fa80dd0d86160462c8fc11c4212dc1018c651bf23cba00acc6b0022003c0068bf5000e005462d80dd0c5a198406a8c5701b231a405b80a100120f940a380bb1a62316463186c304160be479040158cc200345fa8251001e001c06a8c5701b231a405b800d17ea004e63583e5028e019a003c011001e00345fa8c5f000e319425d8c6b18da38cc635800d17ea00541f2801318d10056008800718ca12ec6368c6b001a2fd462f801518b6025437980131bfe31a2009c7150022001c63284bb18da31ac62f801518b60a140068bf50942003c05b804901ae315c0d685530096319c29784f51b35001e62f801518b60a140068bf5049a004425080070cc21a5436d87570b1208cc00983a2800f00345fa8c5f002a316c126800f016e00240608007025604d436e8066800f00345fa8c5f002a316c12680110942003c05b80a100120b74318800718da12d463583d30176018c0338c59006201646c38f2118c5001e142800d17ea09340078435005a06b462b82e7226a007c09480071d621a92016c00f016e048200ac00901820054899812a802b004400780a5024e005463284b7097e3f0200ac011024e04d462f800f016e02940068bf5002a19847f6912a802b0044093813518be128400780b7014a00345fa80090d2a31843a384bd2066036c7008c5918ce3fb40618581204e4452008c009018204cc096800f001a00441739168802300240608133025a003c006801118be03548b44011801a113c00480c1025a003c151815101b5003e007919f0076319403f80110892005463640118076319403f801118a6030402b8098802300b40278c6900763194007804d18b60a140068bf5049a00240608133025a0b7409a80930cc21b6c1188235000a16047c48e7118ce00446314093805a013c634803b18ca00345fa800f009a316c126919f0126019c63183c106d60eda016c07f0076319402b80c1005a314c04cc1b301e631b2016c04f18d200b401d8c65009a316c007800d17ea12ec6358c6d07ca154404a86f3227501fe0278c69005a00ec6328057001e013462d8285001a2fd4126919f0182026c62e809918c600c41ed807f0ce1026604d8c5d005a00ec6328057001e013462d8285001a2fd48cf804901820dac04c86df00ff01fc63384431e4d026604d8c5d0076319402b80c11e4e0264016803b18ca00345fa800f009a316c126919f0886319c03f809f07761604865409f8942003c0268c5b050a467c0068bf5009200b401d8c650886))))) (q (q (q (ReplayFast.packedGroup 6 0x355218cc6170c321e8a189c3290656225a188c1ef06c10bfe17f831117c216ec5a743118b6a16bc5a542ff929226142d6898885fb181c30186090b4a45ac67c416180a2058217dc60909310be60238ebe85eb0ca4195888e85e72d247ae89bc85e3373430482f11e050586029816085e3043477082f1008e0892178c2c11b9908ae314822b098d0bae0e38fa685d3170c69742e78c120b62140c28109c10b761e390fa858f0ffc86142af8c1e18445d0404b971a27e201dc04b00750ab607e849a853f11bc56e429b8c160a6624184810055027e63f809f1902106c66a4209918a2344463818f04110a5626884e312cd06ee2b781bb0acd0a464cc8568851b3a7c1fa428b8a3e43620d5cc05181606ac6014289837e3b1a141c283111216ac44242838b5e16e4477428189ce138c4dd427f8a4e148c45a42779626149c45e4275a136149429188d084df00e475f426b84d609bc41284d1103d09be26984eb14ad09ae40e8a3f09be292a130c42d1c6d097e2508a15168a13644234259992a0d8212bca1510be2ccc2778bb484ab180c30385a084a302e42d4424b839e139461f42499f6a3db4170422b8c520dac11583b8848f073c27881691bba1a34345875d0d66372c2fa8318848b033c3394243848616e42de8ac28487438c499423f8a4a05a423684fb1f6908f66cd8ae5098d08de7d981f70ad108d629090988467305c6dc817e846311ec2a0822f99b618a476584c48457152479840ed81da450a05dc0bb0a21042e83485a081fb03f4085802a8453145c6df42238a323e020ebc1bb0ac9009601281d680b718b402d42158c5242da109c4731fc1082e0288cbc8413184483342078c221d32102c6430bd9080e1638a1083e318343f341d9865a43720ebc0191499075623e9120823b047426741c58a2e10720e0c5b70b6106ce02186ce82231804814403180620f241e983cb078a3112018c03102220f7c1eb8c48822335041f28c42806300c46a141018222040420f41b1815a3ea20d7c1af039e074c45741afa0f620d2044c60d09c602220d6c10d0fb506a62d58b4c811311b43b78bc50e22022427c41a78bf60c620c6c5412046424418d417d8ed21acc7da417595623fda0b7c5451d5105b61fd8e7107f1054e085838d0935054615c8dc8829f18443cd41479fb23a1424c41458a3605a4418404f8c22013a0a1cf071faa0c6a0a0c1e70ad504fe29280f90cba43a209dc38508d603e475740318062352209cc47521aa1b62098c56f1ae6057a094c305139a04246ed41278a862902092c3310106149c6b0827e824718ac56f41218c1e1844590411f8af209aa08ec11d09b6212a08ec11d09be13ac58d411d9072134441d4081810209bc63c4119898e038c43540f5853a090a079cce7198e04f461340ef861603ba078c169065607346ee8ef31f6903be16a86030c7503ae0b48fb481bf264c75040dd8a821f2206ac4cd001503262b8861b0bf90316313853d0bc2194a061c0c3111a0c9c44540c3865a0ca444f40c186620cac4d340bf80ae28c205dc17f030a0704285409f98fe333a04cc099013e2542040c08104de330413b8cc881733acc1db40b78036009408b40ad853a3a2204fcf5f01320dfc4a1409d821e03fc20f409b808a3a0204cd0211ebd025e064808c812b1914777409393aa372a048c30905a9022620a855c810b010c01f81a280ff03940c0407d807a022203dc539148100ce01980b9031a02140b64079804a00641124071807201d2033c64506564492032c065181e019c2aa8c1e80cf340c1288c2280cb24c412b824b185a155461440639ee63bb2030c1cd06a61b54293864c80bf0c14750405b8aee0ecc2cf405983e215b2027c52501f21e6a025d00d009613ac2788b82809b427c859404ba01a2ed480684e5171500ee01d886710aa133442f4049827201246538145180d01260a0813b17fd00ee01d852b109d00ee271904080630f241ed8c4a805f07445f88c24805b2fac5f687d4803f323485a80b4802b3f6c4ec401386622352008c3310106149c84e400f8b72259a006c4d1001711ac1c28523091900261968cb0800f045486a8ee4800b433c29285211735000e894912f1735000600282dd0016316c0038c530002003c00186c318b214c47cc4003800a0b740058c5b000e314c0068bf50012315c09e8001013a003c05b8c5f01b60a1c141800318de31746328d4d227e16046338ed1222900160058c5b000e314c0068bf50012315c09e8001001e02dc0028c5f0506000c62e8c6504260f547fa8f130cc2380c62a40058016316c000800718a6003c0028c5d0a6231641058060800b002c62d8005000e314c0068bf50012315c09e800f016e084c7898c551c1200bc62c8e0705e5002e0038c53001a2fd40048c57027a003c05b800b18b238ac33486f900020a3463780a10ba231a41f387651d75002e000828918ba003c0528ef6800b003c05380a5000a12a2004c001001e035462f828318ba0a1c637828518b602740038c53001a2fd40018c65001219847e58e948013003c06a8c5f00063194000828518b6457434c400380020a0c62e828718de0a1462d91231ab90006000800918ce000c8488c64801310cc218916c800710dc21a916c8003000462d8003000b448c0068bf51bd24642001c00118b6001c629800f014a) (q (ReplayFast.packedGroup 6 0xc360ba8acd0a520bee2d582fa854b13e44118f7a81133eac04482a485e7097c58c42a59626099e58c85b91275097e2d58b1481130e3c090825f01120a941798fa9067a456c1338b3b163a288c29182b91eba26e2133c33d0a32099c5928a1f05723d744da42678a323ea4294846d04ce2d441ff830c84cf11b41c28519067e3ea4294833d02ea16e4133894707fe15cc27c8d2b0e1a09744c68333857218643a242f3854a0b9e17f82c98b7216ac4a242a582422cdc28c833d144e0ae41794261854a2d1a044c25f024205d40448b37163a2cf43898ac10a460c9c3a9875d0dfe003459485ab16720aec59a84e30125022612f81210a320b240448b25157a0ffc2b983270fbe09744da40898a32048423682e71f5214a40448ac707fe13e4387873b1ef626a2044cfa90a5211b41c2851902ea0c9c04483ff04c20c3627c870f0e763dec4e140899f5214a428c817516a202245e28b4305762562173c12105ce11b40ba8327061a2d441998b4e858f15cc1ff846d070a1464163800b040e1c0418a906e866715cc1ff85190fbe3dc437683150b063592186c17504c206a2173cac9059716ac56242c98a32097c090817516422d2c561846d064e2d241ff86ed1ace14a47d48b470c2a15d47369062854b16cc4a1425f95162a0c5438a910a460e142368a8f07fe16ac54685d71f52097c29490091b8a13e2143ca75065a267a130c57307fe11b41c28523064e322c376904b0c6a39b212fca83142613446fa8a8482f70ca419389a882eb3eac0bd830d0c822d440ba8b9912b2072e314829082eb19045a8817b164a097c56387c10f860c3432385f10c920a945a686270bae3ea45a483191cae14a45a18b311dd6372c0ba8dab17e61b4c3ad81cb06a21bf414380d504c10a963208b510b66251a123cb2706662d2a0d7c5ab137d05ee0bd8f01061905ee0868015061a11d41738497008a05ec0bc90351ef2420c164836682f70c34173836502f60a9412f81fb0c8221145988b43035e091a152c621052105ee186847504be0b9c086817b0a6e0a941a3823682f700541b8830d08ea0b9c24b804506da0b2c0bd8179206a0d9c841417b821a05ec12b825f0c8207ec1b4437182f60434186847504be0b9c320831b0f9a14dc0fd825706d32fc40d7c1af168505ee086830d05ce001c00a8cdb02f6150484b862908ea0afc3558f9b068639421b2c0150a82425c18d862908ea125c811804506da0d920a1c5370286159a1b3c3250c9e0862148c0150a6e0a4418c4365a02a3c1218cc5370ca50c3632186411675097e19b82e684af097c12b41758c8e19045a18b3121e205d217dcfa915190b9e3228641151d0b8e1b881f0848f13645f842018a8213120b0cb9103490516197851b106104de00a810f13e10146071812c802b0054028830b0c7a0142088c5370ad102ae235814e80a301443cb81610f250146028907700a23f9410040a98a42019a011c02305b1015e08980231df9015608982fb1df9014602b805500a20fe408885e917f10286195814480a70cac11f40498656091a010c11705b1005e07c8ca4802b005405580a100aa014400b8021056a08945fc40238c12127200ac023002a3f941b380a90142015c029805119fe3eac3df87810fd60fe4024844f0f2207fc3e381d309e2147c09b85630e3e1dec3ae87d31fee3f743ec402380463eac3cb40238b561e4a00ac0151fca008c171830d0f890b8e7f280230f1a08062dc87bc8047008c088c01700420892011c36700460444171878700aa01443c780490f2208040e88c1085c704340ebc2e70931008e0eb80230222015c02a87d70f1e041416c85b318321f4a0ebcdd10c123bf20b0c5ab19fe1e52088c487121d012602b805105c5008e18680158c7a005401187830efe16ac67f878080470584086890f0045005600a8135004618f4050805700a2012408887dd1e6a075c1fc41118c7a044402487d70632046c1b487a68633134c0298ccc809302a4050813503ee01240cd80f7039204441b380ab06320d941b98377057e362c77b832486ef18646e587610d06052408d89c50f510d9605480a1026a0d940ff43198152028409a81ff06ca04d402480f7022218f41b4831886e713ac26f87ce86330c643d187a104d6372c3ad86fd21d2148c3cf404980a601440244111826a02a4050805300a200540fb81130091008e0118110802b014c02880148223014c02883768047008c1be863d20ee0d9c05480a102221df40fb837306f3044c1bacf9109390dce0e48fe5209a13ac1b9879d0fda0cb471243739fca17fc1b9832d0f310dce7f2805700aa0d4c369875d175a372c30a87be822302a4050837506f20dd41c481c906ce18f483b8fe503ce04443c287b706e60cbc77c43758712072431e90771fca0d9c3ce839103ce1e1419783751c490e4605480a103fa04140b04389821a0582011c36900450de67ce81fc86ef058c00a877c80473f94011904d1fba1edc3ce80ab01520d341bc811b06ed0de605480ab069a18f483b8053199a137c1bbcdcf0ef9008e31e90770046005c24383951a761ee41bac36506e70dcc27384db0f9d0dce3db84d10f69044602980550222015c29d8c9286d318ac7e9436786ce1ecc6d2863886cf33fc3c543658a763cd2129c25318550d8e0868f00864301148a6431f88ea) (ReplayFast.packedGroup 6 0xb621e9c18100fe01e477243d1842a0ec21e7c1f50add0f2e0fa80b480273eac0098b21129a2c9a009cfab00262b2414dcac30b72249a009cfab0025005600a829a8533005414c404b802a012a156c015055906ce00a81b281fb005407e4259802a0962080c015020104a600a81288793005478843c7802a3eba1e2c015083d0f0600a86aa813b005404e401f802a007a1dac0151e410ec600a8c34874f005464a41f3802a07ca1d1c01519510e6e00a8b88871300543d54371802a27ba1b3c01508450b2e00a89c8850300543834267802a35a2111c0151db9077e00a81de83d7005477441d9802a3b5a0ccc0151b6d02d600a80b4832700546ac402b802a00aa090c0151aa1013e19782348027013c09081751766004c1b3822307220a0432686930d5e07645a28b191186064c0e88083091206620ecc28109c622ec58880831a3a2502009c04f176607ac006812102ea099c16583910ea619343a0875d0d261c741b889c3168a2c6412388c30026076485f8bc50abe0ff40b384691f0e2cf21b8c5ab1aa60dc4294854107922f141a18a2286e33ea41a18a28859700345a58b3f117a0cbc0e8838884cf013c111c16b001907ae0f5804f1656088c1e38b3284472ecc133846b02ea0e140058c8b0e060cb43b08ff7138507ae0278bb306e22d2a027cfab001a013c5618ac903d6229455d82cb1056016455f83c10b561bec5628dc30c4e175c7d483190a522b041118ac685970e6c55f82bb05950e6e2d58ac51f5214a41a18dbb141907ae1d883a6809f0ed402783a3001a048402c81eb0736230c1238b3308d60f1424880f71dca087c4a4832f13863f3c5a882a70ae643121e2c7010d5a270c7e78d1d1291064e58c800d032603dc772821f0a122d421cdc1eb00b205d41e2875307360f1e2dc893e878b0cbc1e1c5b910f50ed6027800d0763079c0828ee5034a40fc3854193824205d412390648127005429b8da7068e1eaa027c00d07460e9c0f5812102ea013c42387f5065e1d4c1cd883b057616ac421404f87460e440f5812102ea1dbc3a986910e061d740278247118603e40e68491032611a423681670a1a2cf2027c1eb02ea13ac0499125070a17cc02788b2874f00541a38171105e04721d1c00d16960e8c45e832f0a4a0e9c4208b4b001a04840ba805920ce2cb202cc015042a14ec1a283470846016405a43a7865e13ac0e6838986860e221d1cb4b001a0e9c1d1884103ce3d9c1b8cb2d024205d41cd8370874f148c58943a3802a13ac0ba8347137a2c4c196852312de449459686130a761eaa1cdc61709a23baa1c8d103114a0cc44d44377802a13f21b8d137137909fe848840d0996009c0954089837e05fc241823280f714dc28689650a1d00367d58377011204840068b2116162c9c1c8839b116a09fc195807b074e15041b8407b802a01ea1cdc39105ce2ecc59283a307360e9e5938b1f02ea169c58d43a3865226d21c8cb2702ea2af419383a3116a0e4411a8b1e87472c9c55e832702ea2c941c88bb30ea61d741d1839b9cae0e6c36443a3964e2c6c5958d571aa620e47ce8a1e872314dc1b8400d811200341c883a308f618a42a08fa9068208cc1d3851287470ec41c881eb001a0ddc09082f507460bd459581eb024205d45a58b13117a2cb45a489bd08d60974027879b0022210407b821f1dc10ec600a800d011201ee03d839c872302241c886c9074f42448114391811200341738bb306ee04845958391076a0e8e19e81750ea61bfc1d183b118f60e9a1dac1750652270c4d989c1136e0cf41c2857308d6185c4c682b9040d0e460ba8b4b165a185c4de832922490b9e00a8537206e01ee232845d186900361bb80890242003403d8391076a15047d482e6876b07ac0ba83c70e821c743a986ff16560f0c2d583b51f5214a41e083c507930e141e490a487830f0455d43c98abe22ca1e3c327065622921e2c1750ea6322c37f85f3224a0f0e58c8b3301aa2d121dacb151682035459743a7943a289406a8a20872307ac5a588bd06ce0e441188b2c8723185c03343899c4a289a03dc00d03d60ddc04481210a6e3ea4118807b0a6e3ea41c883a683d7149429188b280f705ec29b817504ee2d245a389bd0aea097428087df0b9a0ff40f58318801b0224006847b0c52150472b86c914823ec45288e62801b01ec595837702f604845d98389071e05d43a986ff0762003412e8df31eba34b42fa8eeb048d00364e189b3001a26da1c4c17516962b0c59f8367064e1d4c3ae8d53144e26f41c483a583a6278a179c0150c560d2c3d5407b874a022429b8fa906ee04841c8807b074e148c17943a782f60e9c0ba87530ed21bfc35983b515762b241e0c00d157d01ee23d807b1bf90ed61d8825d1a9e28b450e800d14410ec658b8b51001a2cc21d3c1af13850e961bb812102ea2c4c5618b490a460c9c3b486b301120ddc1c88a271ff226f21d1c175138226dc4c6857308d60ae48c443a185de297a1cfc1d310810e6e2e6839a873b14dc2b3439b87fa3dc21c8c62b05210e267ce884086ef3eac5458a910b7224721b9c2bd01710bee29b82fa834f186489241458a361da435981691f5214a40d3814486e316ac7d48b2286d305d47d48369137e2d342e68cc286d33ea4329862b14510d9e8278b3e86cb3ea40d440df860a037a027c4eb009d))) (q (q (ReplayFast.packedGroup 6 0x13c00682f108760bd405480a1012a050c28d81690c1a05d40be419784ba33820a1c619001a004c178843b02ea22ec2148fac815318340ba8899144a206c27881cf159a14a42d58fa91451019e27880668143004c19e8a07012a2a2428a844111421864009800d02ea0bc441384f1224a0cc44cf4095809e022404a800d00260bd47c682f1067a02840548197057206bc0d48b29161a2cc423a85370a1a149c12e814283530ae405481bd04ba06a415c883d1b923db418b41bd967614dc1b241af918222e412e81a988ea14dc286831b02ce0ff418e8f751dc5065e2178431143a28ac511825d08ea14dc28681438636059c1fe81971dc502a64dc85371f5206ba050c33d1fc60bd40548143014222dc5868b3102d2146c7bd844b07fe11a40cb40a1857218340ba846f037a05a405081a90ae6097422341bd82ea22cc46083ff0ae605ee12e9052828710bc5108a1d145604d60b4846f089502a63068175111e26dc4d989c1131a05a42378d5f0ae60ccc38640958112004c02788a1001a3e3454282f1067a209c5038a81151e149c17d811b09be185c23783ff0b562a347d48529095e13e2044c00d003e004a027ca8b0026003417884330c32013c59f843b084e02a445e404f951610cc15c800d1f1a2cb45898b49137a0974194801f117a09dc0208b3708ea14dc2868fa90636059c5a383fd0aea065c2e5404187fe11bc0b4907509fd007e17381ed02260f7c0cf847915e5004e00980411696183c0448847159200340ba810d003e05ac5a2804f1185007e24c8601003d004e00980890082211c5a58b450c1e04d44e188c30c1e2a445a28521012a1b4456481d104b504d65488f9d138628b45a882b91eba147c58c4013808200347c68b330112211c2128b3d08de2a4400988c302d22d2c086849f1292270c1be822116a21ce458c404180820a6a00fc145003d01060208135011200340b583910286043477284070019050e41f825f037904d6020800d026a050c0838145057e043477283d31b4504d609a80890b72200a09ac60d011204d200fc345003d051629f8878826b003442089bd02ea04d408681d71626250c10f82a7024902867d4852901410106020800d021a126420e849e808301040a2817b011220ac41f825f8c1a05d411a404184be02240a281bd02f60f0c0208414878718340ba87690e6a16ac02088a1111e22ec45f85a70bae22dc72b88b911663dec4604041801a043402042a9860a107a12fc089028a06f40068175117a2cfc1f28dd3165a2eac58941bd801a10ec3fa4145811200340de8145158629d441589a9021a3c0424c849f158211a41be892702d208845638739157505160de800d02f6097c0868f01028a108c006810d0932180464684770c0a3e3430681751c2a07242b4856f0a7e119405a829d0551051600681bd04be0434780817b0c1a05d45458b37028a098212fc089001a21040bd88270c1a05d42d584251086051441e41bd801a022409a81bd00260f0a0dec00d01121fd41ed811307ae126209ac00d117a041c4204089882602240de80890826062420a829b08260cbc09a41bd968a14845648b4b0c1e05d44e190ab129104d60e6860d02ea3852044c4130112149c58c84130112149c0c48277084614dc7d4825e812f463c18d4089880600347c68413031204d41c88089037a2b247e781cd08562d4458c8b33031204d459e846f07fe0fc40b38343012e046c51643f18e1213fa04bc2bf21ca297c01484111902025c65d41bd9f1a06241c88437026a0fc455d8083088611d42868007068606f4047884d061e31f2221c343158e2b0455d83ff026a21342d58ac51f523e8c187915b19950fc63078175039a3852044c403088600342098a9108323e3459981890722113423a850d0a6e0fc47d48a2d0c560222226c00d08262a4420c8f8d1666270c59e846f16a2112c58c4443801a3e3420981890722110c201444b8b8e3dea223d0510bf9110e30781750e821d6c6ab85ab157e2a1459781450c4e175c18c8b28886f26dc26f8436880700347c68413026a05d45618b4b08062cb41978fcc888310ec00644138826110217dc2fb150d0da629483688883230c1e188bc8877044c0b58040887307ac1bb443782ea3f344e14413882600321edc3db05e510d60b4847088670cf45134431867a10bc2938a1c885f0cf444c441982ce05a420c8b3c885b425405a442b868e14dc11b442991861fd427888ba884f2d2c83e8b3e884b11d4780850d0a6e41e2211c51b0a4e2c3a20fc10d1bb5106623a850c882b105429385211621105e0e391090699105645d851f11650c8605380b103ed068e0d18321082e105464d43219a6e106c64e41a3993e34f420c8d3882c305840d140419e02126424f847908ee0e4c190804102c10f7e5dc849d1ec2029405180a707bd1076300860908f239dc1da82d8820f041c0f381a50ade271c24f441382260154203c49f080b12640238f9e88072d2c42084df16590b2e36c82ca87e33ed47b6815087db074c6eb815086430c841c943e595160c9c561428784ba197a0bdc17b050d0f5e08983d684a31814304825087bf12640ef8ba9033d0f6e08980130a7a14dc1ed834903be27440cf807915e50f6e089801309320f5e3048e388027374408381e70ad23f0c0cf400d801a0cdc00943d5816e) (ReplayFast.packedGroup 6 0x39e6da80e682eb05d442d8b8487930cb419788948787344401a83fa86cb0d945c384df10a50d9627584d110b90a0e29188ce84df26b41948a7883bf147428f8b5a81bb26bc1948a7a80c3260c4b8890308de4552006c343001a018c19e83c301ba09bc2ee85df05060d941e485b316022abc1938645059201840ef88e88793018c48f89330c8a0c9c16480611106077e0ef87e285070f0c006833d01ba09bc2ef806308be18cc2d585b9130e24844068935064e254c1e4837705050f2632080618c1a0182137c0dd0786003403185dd0bbe05f210cc6d50431037619e800d0c1a03741da826f06ca07741e485b316022abc0e983270c8a0b2428f8e148793247c49989810c8a0c9c30a82c90a3e4492137c60d0b5616e44168921101a24d432281d3064e09bc70a40dd867a0f0c2e6800d0c1a0f240ee83cf0b662c045578bdf064e1914164851f17561da419c873501ba2f242e4825d13f90f3e1e185cd067a0034306891f126626044c18645064e15d4164851f17561da419c873501ba17141ff897087930f0c006833d0b9a16ac2dc8921126a261c322832704de254c1b48f7107fe03744b943c3801a018c19e83c308be17ac57e8b530c56194c14982e68787003419e860d078617ac15183cf03ba0b2428f83c8879f18342d585b904de24846b5893487930f242d98b011ad62aba1e4c91f1ad624ca1e1c00d05f6018a1dac3b50b5616e441684f110190ed61b284f103b90e4627183911f150e962d585b9105a138c4af40c3960216cc499405b8186016c195833113390e7e014801d04490e462d9895c86e70da419c81dd11c6169a1b4c5ab0b7220b40f68bab12a507760ee897886cb202c2d98868867325a42d98bb6862327f42d98902860f4064222835285932dd42d9895084df16ac2dc882d0a3e254a130c8e30b5616e4145895283db18cc2d5896a83bb16cc5e941c183ba05cc7cb412788f6049a026c04d0b6616ac773880a80c7070416481c104c1003600681ed060e0ce419d83110bb2018c7768e5304dd0c460cc8311016907b6006833b03d90d4e23a83338176039428841ed801a0ccc31782bd06063bb403180791f060f1418085a1175a07b475c4333801a18bc15e83031dda3e0c096c12d06010c5e28e8523129d0c3628c88d2855b02d40fa856a84cf07a40cf400d801a0aa400682ad022a040c1e28113057a175c133828f03110bee1a5834905e90ab615e862f055a175c14d85a0855b0af4006862f0c6618142bc89d1093a01e41da429b85da0b5a094c5a10b4618142bc857707d60ab2034c38d07f600dc24f400d801a01a42eb826f025208e4317829b0b3d04a611c83a902510bd622d84630169003e007823b0b721eb45ca423b92ae135c4ad400f97621344271800e80d3003403480b3014e116c2ec90c880d30c3411c823b001a0bec17a85d700d10bee7d4800d08c60bea186cfa9001a18bc31981c705f6175c1a484630b4217ac2bb8e4307f6422c1cb42fb838e0d2405a40698c5e003415e85eb0b3e0ea415a80690056089407382d880d3006c00c806907f60ed402282d885eb16542c983f9211a36742f5421395e63af407f8e1e84071204241840d036a143a096c2bd05de38a4096400d840600347d485d70c5e084c11d82f5014e10fc86442f5847218bc17a83730b3d0bd6302857703121262101c5d704060af4317826f047204a42bb8eb30b3d09be15e862f0b46168475985790251080e7d48203014e10fc224807704b7365c02742038c5e00347d4825f04de080c15e80b90b3e0bb412d809d05ad09be2eb8fa9001a18bc109823b04de14fc173c1eb016a38f42f54189822a062214dc577025109de084822481fb15e407e41018c0a040424c40fd8c0a15dc07e849884df029c22e90c884bf168c2d084491931080e101825f0b722cb42688b2084bf24fc268893c8427168c12a85a10aee02e473c80b3014e4322006c5d70426003202dc32f018500362eb82bd1f520aec121862f0c66183402d825f001a434472b83430b7a16dc4ef81290dd625e440583a51205097e30284b30b3d096e0fd8cf3048620042dc85bd073e2cfa109c05b0426096c08183c5051e00aa12dc4730726126a10cc353039215ba101c5bd0b6e139c4ae41ed8c0a12dc5d641bd8bb20eb42d141af83260f3c05a41a981ca061204ac6450129065629d866c8313040c015417d828a064c216417589be134442841438c8208d2054c20315bd02860728116812f079408283091dc209bc0b24095865232c2044c1ed079242ea020c25d0081019e10c8268805b0744041802c809f3eac0064013882e3ea2006c00d066e004a006c04f138602244618b190106019c5a2852115220ca45a58013001a0bc4423817d039e2cf40b481950d1e1cec7bd8b5081131104033c04f15222d2c009800d067a28b44e182b90112230c20c83291f1a2ccc58c8b510a4e0974020831d167a1b1c29b873b012d013e009833700260cf4009804f012a02840548189001a0bc420a814302ea18640be8b3500ce20f20bec4751e02437c08180ba82eb0cac0c4841502ea289440d8cb109e21c746f085ab06d1050e3068a89133e209c19884f1039e0c32054c095002600340ba82f1015210ec2148619082a228417a91248143004c19e80a08153004c006843b085d028600980a1012a)) (q (ReplayFast.packedGroup 6 0x10a20f1c45f1d6905f632286410d8210c20aaca45173e276c7fc8ae080d7003c00f800d0c6607c422f81e301860ddc035830f05620e9415f845680d7007c0f8828b08be003c0be805902da01ac3f18d7d02aa2bda0bec01f001e07c40f180c306ee05f422f860d04320e920f1c01f03e20a2c22f825906b217ac2ef8651055a078c2b542b182fa183410cc64504321932145c45f0a7a1774145856a84b3096415883ca879332341a08351874e0a020f8c00f020208bc1e4842f074a0cdc061837703e210a436a86411baa0d42217c6450852108e195842288530034209d1250be6186430a9131087642fc53443c9a19a16e444043af8c2a10ba1d4c6510bd50e961d2891f0b5624821d2c5b90b662aba1c8d0f711b10dde21483c88187030c2d585b9126908be1d2863307220402010c029004e0074112802083bb11ec1174129851206fc78482d6820320b40ee400f803e0034094800f020205ac1a2845f06ed04060de8100853b044c1bc82d703d70e341c58370836318b41d7847302321f6a007c129003e175c007845f0bd60a4c1bb400f9f5207ac3758541001e00340f584130c323ea4375812902d614a40e385d70c4e192c00f81bd069a06c414982550b4616842f583a90af23bfc2278025026e059c01582d91b96087c203875b0ec2072439380cb0e4215847da829c8827104c51a85231485104e28f851d145d0b8e093847b02ee43d20f5c129003e003431982e308be43cc2eb8fa903d614fc2f5830f052611a41a64403870a081a127c24f17010f3e304899085d70b5416d810f06e10b8e225812902d6007c00686270bae3ea40d882eb069a14a412a85a10b460a4c2bb8579075e17ac009800f089e0094015809d05b2101c0e482e3048611bc88883291b561112171c41305c6100a151c1c70386130a14eca9315362aa44648aaa84870cb41938442825304a400f824308be1f8c2eb828b9d4e17aa0bec633079e16e40be424391c616e4145894f0a4221f20bec17d1b32149c46b417d8a4a148c46641298896007c006863308e20c3c31385d71f52071c0be8243088e416c30c83c906a219048b09125054617ac17a829d0b4604a42294351910e23aa0bec5d708be03140be8295852617aa121cfa9038e007c2eb8627089600343198471061e090c2f582f5068a0a7412a85a30b420ebc8488605002602ec1998e1e848710a400f800d05462bf42f4844d0a9a0d8c00781f10daa0d4414a91110b72090c58143c9865a0f242dc887288530cc419784290b7226b2238c01f001a189c2eb907304aa168c2d082d505ae0ea42bc8079008600aa220c4410866097421b446f923616e453c44699b162bdc03c86c300860f14313845d8bae168222bc2d505ae115603c8f6e88a70ebc007444d875e44f40688e431c7e176c2d1444b801a06f400f442388460ca42dc8894888f003443a85b9113506f62eb8341067e0bd42f58359033241cc0de4445920216e44fa444391ea16e44d043d585820f521e5c45f0fc606ec1e54441801a24242dc8a08887700344858a3687d70eb42a643cf87d614941e74437801a265c2dc88f2878739241e14433801a29ac2dc891682f70ae40bd435783a20d5a218c6450c822ad2217c6170c32294a000c08300010f7e5bd83df1471106628c851f17850f7e4e78ad5083a2a5a121c60d1b960f7c3ad401f80c6007c02741c59cf2168a030cee51b160434187401f8b6e16f4306801f038a189c2eb8fa905760c64294824312a201844b441c58832007c0e2800d02d6040631385d7036204042d04419803e003420c86270bae3ea415d853f0632097c6d681b1057e0f4c192442591be14644664419803e16dc0e2800d1f5214a4218841911c600343068433085e22544758425115510be471842f0c32372c3ad860d07be2c0c8438e248867265c5358a171136298c1988641210e2b32218cfa90bae189c08681ad04be06c414e90331dc910be1e48331135910b628d8b66883313cc276886283d7189c64685d71f520d0419f819903d617aa00fc1c5083210b419b801e885b106421d81c48833071417885b70b7a240c20c89831106202c30c8641066213cc892852712a1000607c800088572bcc0b985371cc510a6198832f11ed109e15c804088470cac1948872838b071421144258c82379a211c04f084616dc2de800d0832257430c8fa90c4e175c12f829d0a5225a404c89511f82148c2568f0a884716dc26d84e71709107e193832d1341107612e8caa838b013c2db81c509ce13b415d8b94838b013c2db800d042a175c7d482bb1cae14a42a586eb22fa071430c841d0b6e16f40cc85eb089e36ac4bc441d8b6e16f44818de7048507165228a6b14c628dc0e28a5a8833003448985bd144d105e0f78280882b191432089a48827183470a8412806b3e3c01a81a4882718343a9875d0c1a372c7fb85f515de29dc7ae89aa880f00fc02181a487b720042d983da843b0bb410e44038c8a190453e43f18d923ec472b41df83be2dc42918b9687d7252c293887e879f148c43e4295926e24a449583cf125908ee14a823a8347068c49d43e5831212721efc6410e810c5e18b81df0a3a147c2d9894a862f0f7c18b85230b662dc21efcb970b66256a1edc7f7039a074443241fd814e02c40fe43d793fa0cb45db8bdf16ea2e741e7c64112dd) (ReplayFast.packedGroup 6 0xafc6c58ee521ca0d640728bf9022e0c8c01e898f0012241a0f6c02100920f54077811d04d2013c02e82cd071e012401080ef023a3bb41ea8f25009e2f2c0f685d71a290b361c78253813209366a383e7188d07b65e5843d077a09541b4405d8b7601345598be3140221b412e805d186501ce0398c371842093468540739a2e094c6804021809201c4024807303da0b341af83910bd6008487e825a872301247ef811d03da0e44166836906f72f2c0274369804239e20f6c073009207b422b82c1044a013c00e81c51b2d07b60248fdf023a179422b838f0c12180c15e9069009e09541d241c5876e0da46ca4073809201cc0f6830b059a04741bd83a115d207142f5802121fa0e5a1d2cd1517950716024807303da0c2c08e83a115d2071468a828917960e460238390838b07b470382cd0092179401081c4872f365c144437b86b207b2144c009108d07b6039804903da2d941b082d7010e0a24301863b023a09160c580090ff501ce22a804986120124039830904890d76184837a831f102428940498612012431f806306ba063a024c30900910e56122807285d3010c36c429f85d2093414f42e99a420ba469943918bee0e521c6c027003a045a0fcc0a5015e07e2024c33d009107b60f682bd05610cee1db8030825b0cec15e862f025901ce16d80371b2201cc0688360848b09147b5437b85ae03b40ae4377808a011c16d4373887a0db631380b886d311242b342ad855a0f9c1ec8c3886cb0d9427784d510bd0d9643384dd17690ce67d0807105b50c5e7d0807117aa008a188c6070aee15e4186c18905ad0c1e08d896c85ff046c53642f99716046c52542f792aa0ffc4bb42f390ce046c53342cb84ba2782164c5250a2e2382029c8ed156629b40298bcc85630b5416b80431af50abe1d583a6855b30f41f08d38855714ec17942a388322da428a8b70851f0aac567851b114d080623a828f06da1442093d139024d078e0a681e188f618a410041278c52049a02cc53b00b2078422f81e280b318a429d80591cc5078e3148c8d057614ec02c8e6503c63f5c15141dd8a6a0ab46c581dc855b2dbc7618535212207742618ec51dc90aae293851911510a6630182c30855005601282990f9a369c00a837b00550a7e61d8c410b8630c214ecafd1b7a390c812417d8f6205f214ac325183601fa147c475149e4062145c0bf079d0a0e021901a84df265408982f906f1039e073811684c3117c0dd4259864e0fb2124c6290329090e193824880c7018c17f422f8af20a3a012c0270049086630682ae81db0bdc07640c78c1a031a109c2bd2209032630780c884130d9481c40bd817a0aaa0f8c5230a1107b679d8a19025d078e29d8dfd03863bd20efc353081a02c4784830683b31824144850c83830dbc0d3c045072d04860908496831f175c7d4833f03b217aa0c6c0bf078106061a38345016905f614f8ada82430e341c58189024212620bac0a3038105c629b80c51f4e178c1e34163804e1032024c1630092450a0b2c53b02ab0d6c2b64153884a149c21640e3831e038c293851b16a904061c890f70505038e323864b031e0c3410440cb88b211841d8404982ca038c0b1401f8c12180c7e08254801f116c2ee85ea80130134007801f001a18cc024800902d605f408081530186090c0658dd30c5211cc81e87db076a0c3c03381191a4e35d42208d3f034e15647124153801e007c0268049001205ac089829d02a60d04053845b0bba17ac1af8f97034a2ea47b0849c82a70d0408987db02d640ec780854d0762099c70782128197032c080836917560b2206dc21507a2028c0f482808013007c007804d0012012622f8f8d0ace1f8c145816d0a7e033c1d1829501690026026800f003e040400483b509ae032c314847302a60434781838b05950026024800f018600343198009061e07ec1ed8cf280130124007804d001a18cc004836300c201a615f80791b460d1c0c0400984c2030c1bb800d0c1a05f400483a50eaa186430a83630e7610ec219843714ba3dec5344049809a003c00f804908be3e343f1828b04b201a46be816c8093007c00781010092135c1da83c301960f4423181ef056601b406d40cb83da0ce2024c00f009a0cdc0be83a505e2108c0808261001a0dcc89287db031a186430a80f7088e20840248a5c812715d41ff817a80d719143208922809b003c00f806b009a117c87981e3121a032c049815502e243045ac8519171d05c6007801f00d6013487981e308be2434065815502e2024c00683af22fa05d40068dcb224a1d6c3ac917b0e6e1c140f8832d0c46265c40b89ff13ce10040ef41f190662b845768a1715a62c0c3d881df823615d41ff84b10b0a17120b8c3d7160105562d5836502e1032e00683af03e205d40ef8dcb0eb6032c10c81550a46188c51b8ad3083a2dda10cca9d0a462a520efc1f102ea077a0f8c00d0b560d941ef81df0a460ab20efc17d001a0ebc00440dd833217aa026c00f01ba0134035816b02fa077c00683a5062e104c194831083bf003c035816b0b5616e40ef800d0c1a0e9448a890518f6261a06ec00f045e08640f840099b961d6c8928009083e09ba004c5ab01ba0c9c00489a2855b2a7c5d18a4715c610744ee41f1801e07c210cc09700d5049e09385411cc507c6035816b02fa0e940618327062e)))) (q (q (ReplayFast.packedGroup 6 0x6ee0dd8bd6837f06fc0c141918a8e2902091c36f032102a631581231b6a02a2111c3bf01130fdc04441f98af6417a0fbc6011d8214320e1c5410c5207840e18e6283eb11d4089833283a70bd41f941cd83a6073447341ed934e206412c89e8837721b45368ab304b22eea06dc0db03d2074c473414b88be06ea070c0e1029626c2057c295043601fe87280af00fd052e070814a83d320dc06d88b0815f02bc1328c1a834716ac151411984ea068c08c41e5974e27845508a4b1ff22b9a0eec86d17422f3455988ed14de2c120d1cb09065e23c20d0c1a30341075e230856e837706ec0fb856e83732acc12e8a00833b067454c41ab835605820dbc20904d6187478641ab8116028c0c341a386520cb453f41a1934e0c9c4d8419d95b228f44e98ff916fd063e5d382cb1541063619390be82970cbc44b413d8e7a0b746a383cd1a85042e0b48ecc81df03bc0858ba0825b1d4c83f811882530b245c9851b11b504665d38b7f20862efa085c37f07062de2077c38107062d7a070c331065a22c206dc1cf039a2bfa04cc1b7013103464688a99147a2db40788ad8817b21c43fd885f10c220a44368849026a206203ac8db154227845af8b9305f2020c0b48c7080bb0ec40948545031d015653388e700a708fc5e3404980a62e82018c6430c8a2a9a010c38516fd00764378ba509ca2f6a00dc0210062006c024833900ee034c0b2401b8062008402a830306160c240388bd500ee3edc7d08075014a028c06780d101a63b9416c801b0032007409586090c0606947638263014e013c02e83b9017901762eb840b0936272c4c7818b1122328c4494055872a00c602a803101b6008202ac05d0062008402a836103ea0f42060c3130182228a066c29f19a1017601880211cba017205fc377017d017602a803106c201740f783d1004102f61d484ca80bb0cf4018836103720084314809900ba0ddc05e828b05ad02f63148a3b08e6040c08c818d04550176010803106c206e40fc80991b2a1dd4111903d139641cc568805c8133052c71a405d8c52078411e8f470345015604c8020806300c402a803106120c2c0108dd9017a24344e5805c817b0084124835b017a022423380cd00620694010803101fe05ac3648af3034102f6848808881731d24013841080630d64018409985660f42047c033009d0226026804e80fb0bdc4c5403380660fa41ee83e3188901365e58fe91fe100c6010803102ca00c4010846507a100c61ad830b061201f401882d300f2272c70b8ae90512013440785bb10d901f601882d3004218dc3f4405d871e0172018c3090062008403e82d90586385c29d8ef480fb023c1c7830907aa00c4185830300420d3c1ad8e271e4a2fe404c80890ade077412b807d009e09a41f4804d17ee241a044d0610111023e0188f8d004100c6010830306160c2401882d90586023c4e588cb0c0618241ad8e1720b23bd457480730a52203c3ff88051012200c30c9144811f075c018c35b06120c0c01883d51e4a41841858309139601cc51d8e27069e0264044ccd3188e347c69a8cf510b2343c142813d017900c608a8f93004211cc167830b0782018a010c031004202240828fa081130224018802105b635e41b081e51e7d0226018802106123e8403b8fb703d2069202ac055071d01760278033849a0f641f08c4e806300c4010803300ab044c202805480670e3c018c021011e00c4019805d01123e0c1cf812d0775022602e80210062022402782ad01de02e202ec0210062023c7ef8379023a0dea019c021011e3f7c0188379023a02240b58eed05aa013c1608bcb01de093408e8099183a03840ce403180423f7c047803305a6127c08e839f009e2f2c73c8359006100ce18180211fbe023c02b811d009e2f2c02e82d91dca1824301860700ce00cc68a85e5021500ce08e8032833b38842f540ef9a2a119c2f280a5003d0176010808f1fbe015c08e804f17960b3c02e90bb121a10fc1b68f1680bb04745e5816b0172093404c80e10bd62d7402e40e19ac6017205cc3731a29023e0f2810506b900ce02e82528043008417883170066023c02380e105a600847cf8498811f0084070830300660c2c73b80ef093206241b58f2504b617942d180628067038401982d3093e0082019c0e1061600841788033092e18043028477009e07b40ce85e51cf2167c031403381c2008401182cf022a0bc41818f93025e3c1c24b8477011e1044019804f03562f2a019c04f08ee18045e580b91cf202c42248d95049a0c7c1f0803284af0afc872833500fd07164078307123106ae73c819d833a365a077c60908ee062416c40e181c23bb416d802105aa06ac0778115058209cc1b582fd00c5027e04f88d11532274c5b6825d02d232d20cec1c50add00c601890fd0bd5021e043819c8357038416a80210c12125a092d0e7103227cc4cd89a713f627a421a889681c318dc0108375059a04547298225073e084487f8601092d00ce6068c09189a2ff46238c51024a06ac60a84f701c200ca0f6c1ed04ad0b367ef806284e70dc418641ed942a0d92092cc4717fa106c62740e5997e33141398c7680930c241ca403d8c220492010c021009200f47e383d506723e8403b830b05b23b9405182b3019e047476382690316263c0048896807b012401080ef023a0f547768f2503da) (q (ReplayFast.packedGroup 6 0xd4c14f41f181d6006c22f811511f2075c0f842fd91c2020c5b641538182054c17e436987323dea1a9c5af203d075e3bb81d700dd03ae07b830f02ae05640868111001203ac027845f03e215b2185c0c106150a1e08d80e5845a039211dc0c106a5027e04f82d68263002412b8287026208ea01ec99b149628f4153803c86a70d4c483435b8b5e2c1a098c2a706ae0d5408cc5af156d027e04f813106b60c241b180959196086404a800904ae0c4c181823b0442046410c800906060d5c26683658b5e2ef211dc05b112e26c411a89fa812b0254061c23b12fe25b42668962812b232c02d8095130a25b4492895512c611ac32290be812b232c02d83af06ca372c3ad87630daa02546ea80c2812b220c439809510ed0d96416897886c322c4143c897054e0a1a121ca6717b6090c5564145854e197a035c00900d624e4483800502890d762d780d486b70e7422f80628263027c184813102150d5e5ed85af17ad042e02d800913be09cc873810b028e183c09a8353054e193414386d506ad04c604f83090012016c139814706a604c410c812905f20b7412d85af061504c604f830902610d4e4bb88890a360d4a143c8a3113a0a1c478425b84b62ae21a9c977131622244b68919124a109c4aa425b84b629ca1a7c25b15710c8e4bb89631112246411f892485bb00c447088d111ba228c477889d11e20b7c1ff861b0645096e5e880b117c9051e19a8906828b262c4b18919124a097430882dc826312643008477093e051473181470a7a3a7c098815b1d1605b412d43359336280c4d38897016227ca100cb9314962e944b18aa1016305a4121409f85ae027c16c80b1061e006c1cf86f11cbe19bc01c800f00de0efc0eac46307e5055629b845f02a902c623a8efb073e01e405d840d040202c40bf409f85ae0b64187801b03aa002404f83338076049200bc01710c1027e03c8185025e08641cf812900620304816845f214e1bc457d82fd017a104400b82df0662010404f8573038a3e542d783ff156e29c40bd8a0286632f942d7898a864715d40bd417d82fa21b2020c0c10bea010430d861d14ad005e5c9897714c22f3c5d788e1045a046c00b41d585ae0c3c00d82d9205a0c8c03c839f0346061420881250012030405e82fd026a075426c896d177a295c46e8aa304f208b4197c16919b904d609a89fa824b068c00480c1024a02f417e8135065e16bc4b58ab711de29c421a8bce826b2ed45568bc717ba239c09a8b72865f25dc4b68919111210d449241a3a1b6068c471432b867e3d0a191c4990c0219b40d7c53d0a7e0cfc0d7414f87fe33c2001c0030062053c58240f195721e9443888f101e22f42129c25311620cac53f40d181a221220a8cab90f4a21c40a88bbe850b2b641428848863f187c103c46b0ae6081a18bc61f058d0bce1798bb4851f2b9c147885483f30e3405b81f88627086412b80051542292c573818f05b90be60188219160a2acc5f08ba114da0be45f190c70c3a0ae473a430d91b6237478788e685ff2ebc7878bc685332e2c5c987e51735098e5508aa31e1e2ab2123d0c709210776436826303b9058e0b189b083e313a40b640c99bea14ec10a85df0bca0f1a049c7d101260324863848f0e021bec39586b305f20bfc0ce412d85ae0a648a040ef871e03bc5958d3a80230864077827500b62cac096801081df03bc123411980b609d412b876902321acc0ce81f103c903ae077805b04ea09cc17e80c9218e124437d86b30b5a03aa020c041156d0c2e55b88ef177a2f3c5388b7d084e280a06acbbd174a2df406a8bda860f2eec5d08f0f17ad03ae55b88ef179e03ac538401184ae2de44768a0103720042102c05b16f22f8c55988ed179a06e40b483ff04090c0e5828be3156629b48768a00837306e45f142ff870a0a7a17cc2f914d90bf65bc8be3156623b45368bcd1402109c5dd404191de2ef45e78b7d0082280a17ccbe315663fe450042f7977a2e942668bda82172de455988ed14da2f5c5e68a010106042a171c1df1f7e0d4a016c1fb00590b761298bfb0ed10b365dd886d03ba134c5d042cba1220b8a0a7c86d179a2acc5d0826308da053a057c0af223a02dc03f42c980622d84582883714362c1c56c8ae714fe2be457f83850ae2187415c846d09ca081a156c04f07720132000c001106d0a8e308823482fb05f4412428f94962e2c5508259173509365058a6d133629847bd8a7282fb20a415c828e819300c45258b9317162e945d08aa1049a0b7c15c86cb0191024e01889b114362c1c56c8ae714fe05f457c8b090c3a1844049424d94962e9c4f08ff9154105de29b81770c12180c126429f8afe3ccc2b88be4851f2094424886f10be215430e828b8ae211ac201420386ce15aa0dac1fb136222c450d81b515b107b60e688dd11ce238426c9080805b00b441b41b595e207a40418c7282c7266c0f689fa80f7044429b8321040601ec285816303690a2644e88dd11460964473428596e62a6451e825916c509ce07089b11162286c56c8af114fe0a3c57c8427161100064d888b115b20004573402da1b6206442487fb005a219a135c2ff1775053e193814e84c72e842728bd684af19143208ab8837706ec5824253865e0c9c451424d8856143211ecbd7179a2eec43690f914d908ae4d889a71032266c44b80f113e5) (ReplayFast.packedGroup 6 0x23bc2d788ec826304c40588131028e052c4e98a05140604ec4f9414b866209742d78b7d179e05a47bb414796f22f845e68be3037208b41ff8d12826301f44bb898b0262241a097ca99156e249450588a3154e2ae4559812f134d04ee11683ff065d04c60b48196825f020c1ff822d0442323c8538cfc804707ec0118cd919d22fbc0b4831517a23d744f9412594fe2a644518aa7157207440a7412183f6008c66c8bef02d2046e11a8af881fb03f45334101820223b2085c1a70de20b62080cbd7179a2e84125886c81fb2984125882481db2f3c4378ba511de092c5ed4099803637d429d82a10682064c0b2856d03e6026415740e384ae262448c89251316258c4bb807d120e18742ba8611017711b40bd40b395ce2c1457f8ad915e211ac26690be80ef038c407402b931624644b6896312ee0c5c4aa4005800a00ac0de801a805700ac00286271f52175c0e380ad069a0a4c03b801300d617ac2d085a304aa42448ba860517f201e405d40779f52071c1a682930c4e02b42eb90af04bd00ae0028fa90bae071c015801b067e0bd42f583590332415418883ad20d900ae00480051f52071c31380ad069a02cc149802b0a9a04e41b1830f1f4634240fa402b800a3ea405685d70c4e00ac07e85a0805700143138fa90a6e06fc0e3834d052602cc05280ad0bae00241878a5f0296094403b80ed12fa0e7c03c8d870366124c01540ed924a22244bb81c502d232da071c97f123224944b68259127103462b98575130102060408ab6819f034416b405d80ba2aca066c241205a4122058ca6d013f16bc5384095931225b44b180c305162552048c11b15cd02062d78ab280bb2f344c288ed17c229b40588b0480430084556402383a207a2010caff178e25fc47381690485005e00b8a570c3629c200bc61d0c3e2ef2002c017012a001430180090042008c02e8309013d017612b82c104d2436c30486031cf60b0c097803b02fa01041af814906a61cb4381835c808325fc4aa890712da258c4448985039e04ea011c005058200841348009012a006c30486031cf60b0c178813903d604bc01180bb059e41840ef840900ba0d041598281019e25f448381c50101008600b800921b6030404a80050c12180c73d82c305820adc018826902a608ec30780e3066603b40a4835305ba0884392872d0e5e1c0c35780d5010e15c486380210cae01040984021a18e1cb438190db012203dc066802109190336184834105b60e7c105841102ba07bc75383a30199038e004801702a604d411d8005058209a404a801b0c12180c73d82c305e207ac09780bd01c604945b584d906ea09e41689061049d038e00d81eb0c120b3c24d409f868205bc20b83b0802f02540028603079200140ec80090476054c018809500360b0430481210432180c73d82c3056e0b3c184812f017a005c16f814906a6027c0db8724813f054c060821906a60b74110872d0e5e1c0c3578229010d02560028603012a002486d809f02de0404071806a820300241618609017640ec167810d028d027e0858095800a0b0430481d90012054c11d80f100c616bc090810106150246392872d1b861c0c186826305323dfc17f4005813e025407b800511960024060825700e9021e4f0818f21422d7a03ac2190ede1c0c18380d50b5e08044b64005800a01d404f82d5010e0254178832b073e077c2088009017a08f409a81f716d613645b18aa3177e097404841f780ea001416a809f073e025417881df024904c65df8bdd099a2e9a002c1f7013e03dc04a800904b6001410c822b02620c0a12dcb0506b624e2123cb9b11b62a844f082a706a908ae061897f12aa24944c28cad12c50806061892512c6191405541f7812a01d404f810d0012051a0fac1fb1002071465c414782c607ec79d805b01ee4184142802d036a0a240e68083191103c60048a7316120d3c478409580ea025400d88f904c214f41a84095813e0254068c11103ee0a4204ac09f012a043410c800905f208ec13a8273028e0b7412d85af0615025603a809f01ee07d41cf90610012104403180d1045609cc11d814b0fc603c415380a51b7a02520fac07505a9046e10088da81cb0cd44d840919922024469240959a5e325c048c3ff05f901d604f82d300ea025400d809101ea091c00480e500763c1c1c581de81cb418416980911e7a039405b8269058e0d7c08d81498b5e280a08dc221050e341c12e82f281cb418416980911e7a03dc0fa81df05c60ff4014861304d20b1c1af80e5049e266c50189a7112e27a440c82b9045a073c08d82e502921a0c35f424f84420bcc2b9828704ba172c67b873f0d5e093a143cab7141620a41438aa285e723c45df8a7310e22dfc041811b18e903964fd8a6717b60bcc072435f97c22eec536886d037208b408d8cc4858f07144c5895512fe241c4928889101e0204041825d039e0d7c643423d847a2f34559816911d9091e00480bd02a608ec092813509b20d920f8c1f109e2135c40941f1902a137c4f2415582aa13c426b880682ab259c26f8808812b0c3c086809481d72f5c47681d11609038e10c830302620d6a03ac09f05a63cf407b80eb003602440aa9061035207c407189df03f2184c00480bd0476054c03a82470e021cac1a989a713d223fc50289d3058e27ca123cf7d048e0e145b143538442))) (q (q (ReplayFast.packedGroup 6 0x1f2c1cf807915ee0c3c0f38107034a101c2428e19044a361c327814080470cb413d827115ad007e4b1896d018602aa00bc017000a0afc00f82950506001415f86271b16018418780fb02120f143058d81005201fa00bc017000a0afc00f8295021a418414b802500d201fc0048d8b0052055c0ac8411034e008c5fc8b5315fa17a42a683bf027a01940b68b44804b005c00f810d000a0afc14a807f005208346c5815702b2069c012804f07760132012c45f051a15b2011c963120e22244aa807d130a020c1c28ca0803f00140348ee4803b280c116899a80370afc1928c1b07a5005e002830f1b160afc57b82830529004e6c38eb6800b004c002801b002e025c093401b800a005c04b8013000a005c08281db004a04cc00f800904ae068400e801b0c4e3ea42eb80ad069a0a4c2f5825f0b460fbc0af81c904322d8470a80b28037002400d8b6104320c0c0d0825701021dbc3b4809f0e061aec17080d480372d8412b80c300362492010c0852281007e0028017020a004c0f381771802069481f87ca803724644aa898512da258c4c582b9070a0c7a00bc013000a008400b8013000a007400f803b00360c3c004828f03760a140b18077070a088469d8d0d073e1bc200dc627003605d419f82f50bae05bc06e401f8c4e05c42f28318803b004c4b08004802f0014009801d003e006c0ba80090046009412b8021025600ac5b0803b010205f401e80b1002e0ae40188be1203e2ef41038ba4806316bc116857504322e845dd826b08d61d3a015c1131df6453c1be81eb02ce3bf410f902d15f60d7c14f87250d6600f42d78ab714e2280c15c83292125008e004801f000a004c00d801d12fe24644928955120e26244c282b90c3a191428f83290042262c04a825d02263bec1be914f03d6059c77e831d043e1b14394829e804318a436485410595007e00e800500260c3c137800916c2049c12b80770046096a00ec013000a14dc85d800500260c3c0bb80ce8027001400980970012007c8778013000a008400e890713a627844f98a051022280423683ff070a12342d786fb1406370c1c3401d800a004c00f80210012006c015833f003900ae01880e3010200f4024802b16fa16bc5bc402b84320ffc0158a6d17c22e842ba861d017501263c48bcc807b0cc45f1402b86d20d4a010c1130042058401580a3030e099a015c08b1ec200aa00fc0050026006c0d780cb206d00762eb8341003a007c17a809d0bd60d6416b402b807e015a010c0791f2500763138fa72162167c0e383ea8027001400e80090042189c7d4802b0a5243bc0098dd304320c0c01e8af914fe2b6457389b1161211b41ff82a4807b43bc10c81a113be1d043b486d10d6607940ce803d15ae27cc7968a048043002402990ef034200845838af914fe2b6458289b116120ffc02a4021a1de068402e80210c1e2acc53681b9028a2802010c1a113be0c0c3a087550ed21af439d86b30042067412681191ff2012202ed0ef131224944c2890700fa262c02ac60f1e55014e002801d21e6018a024ca0305c2266a01ec919124a24e44838ff9131500ae08281e7033e10ac1618e1e8043014c55c401d800a0c3c010801d1f52004c2a5834d014a07fc7cb81871c1e28ca00ec00500120084187826f13be0334164802b042a103c05c803d064e08643e887410ea61af437f8049013e0b8400e82e100ba2e9480f900880a729cc1708be4809329b41708be0807b0c9c10c87d1131224644b189771316034430e82b908da3592015c2c90fa2277c1478077010200ec14281bb14920632011c2190076058c1ab90ab02f90086002830f04de0024064802100463ea42eb853f069a02b414990af06720474568402380460014004830f04de0be407180cd00520e7c13487cb0c06052464683530442103c3928d0501721aec12e815080470014004830f04de0be407182eb043e01e401180f7012616bc1044023825a00fc0b0402193be24944b68963101e2614269802a800b0014010803d0386008a01ec21507a20c2405184168047008401180091f5214a40028059035a012412983230432277c189805500a604c40338a1b1336088401e4067847e046a029ca6700a62ab202ec2e1179d008e002802100b20024873825313be008c048861100d6039402e8d8906a501560048360804700140d68021800a0854314802108f615047d48023068208cc13f90d2804700140e18021800a08540108fa90bae152c011801b07a206642454023800a008415d80671f52002412989df043214a4098831300460152010c021000a019c10c809901ea0854207808d0012030407180ed020215c40a4835304421c9439787350d5e02fc04388d11ef623c2043c9df010e03f423682b9215902fe5e882fd04f90236004812e80470024094830f037e37cc035802306c10086004825313be0c3c00281bf00ce0854207808d03f60084092806b02420d82046c005042a103c004830f00ce37d429d8dfd1e72028c05c8009037e37cc04680e301e2039412e8d2519be324469484f705f902e654c8ab7124a282c5538ab9045a0ffc68c4067800a08c4002862908e6019c2eb906901720c3c05f413184a629fc4518235155902fe23983110842421416080bf07660f9205cc1b10035019e0028629037e11cc73d80b900ce002409781311112) (ReplayFast.packedGroup 6 0x18c05a82fb00da05b2006c0050c560af40038079073e00342428012801b00041548004801745bc0444007800a017c000c005068600040039185000a005400040078002001415e829a8003002c0008005000e18ac19e834b05763ea42eb81fb0a82004485e81830c0a01c436c8079007e010c023800d1396084c177800e801b181424e400b8016001c000803d0bae42f400280011dda0aec0fd8349009e272c7d08a3b0066428c039800d004900460188a50801700140008007057a3e942bc8227031200f2003c00b1bca00440058007016e2b2a008c00b0002001415e8fa5042e2b2a005c001000a18ac15e800b00220b4c18082b108e60ba2008c00b00220e3400280010c56039c01b8045042a0ab417d83fa8023001477680011f1a07ec10a823100160d2c1a480f700b641840088e43001200b406d8c1100b900460028001057a3e940058ea11c4e018c17d83a91afd002e00580051de2000402d80110432007400481dd13be006a00ec005000218ac0ca401b826200bc015401183c20bbc6ed400b8002001415e8fa5000e084411280470fd10006002834300020014315800b0086004408b80e90db1004616980430c560af40818e5315bd002e00282bd1c0a00040088005069218ac00e800b1f52117408f90170002001431582bd06960144180845d1f523bb41a4801b1dfe005a00dc2b51ce6006a005c001002202dc6d7801d00020e340d380051dda0d2431582bd01ce07e401b816f003645bc15a80d900150076002862b191a0d2c00e83490bae0b9c7d4401d800a3bb400880010c560af403d81f88023001415e8e05000a0044000862b022a040c1e2845c802300143158001057a004417181a91dda277c00490db017a081409a860f00b607ec0118131136222c449c81e915f208840b48cd68023000400282bd0c5632348b780110c0a00743bb87e31f41007608a80050c560af424b836f0726117c7dd4011822a001431582bd0c1611dc24a8011003d00561768ea08023075c7d04001800a0d0c00e8605000a18ac0008ddb05da1172007cae90489002e1fa8062800300740028ef10c560af401480150072120400482570002087c378800f002100060028ef10052005401d800903f6018c1e18001001621b440785af10dd002e10c8041039a091c6578ce501f2002a01cc029002a00147788009059a02f40208081005f16bc076401580520014778801d08ea11e44ef803d214e068c01c8015005e002405e82050c1e04d426c90ab15e100e64ef818503f6016c0c580c7001202f40f688b0801f397c01c800e807b402c002402f83e22daa014c0050c5632341a4834b1de208dc32882e6804708d40f6401b807607ec039880100363394675826d19dd0076002801d06963ea40038499005e232c01d8ef103f60af410f90d100b6429c03c82251e3205fc01c8ae9031600a43fc87ef0fe61fc4153825d004500be00e80c5000a0d241a582bd1e3e001c24c86f121a2089401c80b508ca0fec19d804e8053415c20a88190b4e204a00ec0050c5612640038d870039007e1fb802e803b0e7c11286f10072397c017401b91f621cc47e87fd027e241a00bc0a3222d003e038806f014e034c8b783f2800f001477889d0800b0014007816b0492001a007c0070c52001400f800f08f6005c0f182e91b15005e00282bf000e18a4007847b0a823b941cf8fa90025003e002801b000e001414b834504ca003c10d8fa90bae3a6c836400f800a001c1a383451dee3b9400f8337002e099400e8159029a055c0148061052e003c74d803d05ea0fe201ec0070c52001415f804f01360132007c00901c218a432984c31f8a0bd410c802b001e01942d78bda806312cc836402f809e0134756808e803f001c3148005057e007c19b8325061e362c57b8043052a028423a82e8803f001400e8337061d00766c5828315ed005e003800501320afc00b8059061e02bc57b40178396001e0028337000d00560aa880f12da13644bf400b912e08844764007800a0afc00b80070f9605e410780850029001e0058627003e001c0028017057e0e7c085834700f2368c6f483451f52175c282825f04160bd41fd400f80922f5a005c01f000e001400b82bf003a0d1c03c813300620d1414e8005057e007c00b80091bd20d1c03c8133000e007410f802f0062002c3d7800f01dd00c6017834705a600f457e902f068a00c2024c0e111da2c140a18be2807b0b4c017839f057e042c01e815f00c6003e007806d030100f60fe815b0445002e061800a805f0d1c1a283670739007618784568017262c4aa898512c625b42fc800a800f001400b8347003e01e409990a7073e37a400480e1000e04e401e862715ee373c07b83450c9e0c6c20680a715fa0c84037820303ea00b407981b5039a33b400e401f800a0afc6c58ee5061e042407d801f0c4e3ea42eb83c50c163b2419282970b41007e07a800901c2001477280f700c209d400b8d8b061e055c088801f043205640318c1117f203ac57e85af02da23bc5838bdb05ee113c017403d86c60c3a018ce4302bd00ae4c58963111224e44bf8641054500964aa8963111224e44bf894908a21844017401f9316190400f4017804a00140b58016804b001415f80170f960d1c1cf8da3004a044c09b8d810336361c32783450405009600282bf002e)) (q (ReplayFast.packedGroup 4 0x1415e8007044e3ea42eb8009013a04dc11c80108013001c006800500020cf47ce800913a10036002833d00023e74315801901fe11fc36c89d0800f001419e8007000600047ce8fa90bae0d2c00b854d03fe11247cb82c5030e0064013808b0735002e31582bd05aa0b64176809d08b9000e00283430016000408980050c560af40e0800306923914169834b01fe3e7456f8301021e1b6425b81d300c5002e0018079000a3bc40008003001a3e7431582bd004200241cf817302de04e4009810b006a11ec005400d869239147ce862b057a0d2c1cf80790026003416982ab0151003601080090a0a0e22004c02102c200fc0d54003800a0d0c0008005057a0b6407b8efd1dda3e743158007069200240e0800f0c0a000c0b7819107e202d48b781d500c5000e00a8b6104ae06840068002802b068402e400f8002001415e82d91dfa001c0048b6104ae3bb40d080f7001e2d5c03a400f9be6001415e800105b2043c16a800f043a012a007c00500020af477e82d901fe0b54315860b024612140318eb307ee0fcc0698e72800f0004002862b06920d2c21c8388800300140008007001e017a003c001000a037c003400d84321d5439583530291001e0068001000a001c007c5d7060a0af4117827705ad0036002834900020d2c315800d02de) (ReplayFast.packedGroup 1 0x7d580050686000c00280010c560cf400383490696002c004810f013a17ba004c16f016a175c7d480210a0a1b642038dbd01ae17aa003c0030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26653 : (runProg 6 (evenMask 217) (s26653,get4 s26653 0) p26653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h52 h64 h69 h84 h90 h94 h95 h108 h118 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u116 := (R u52 Z2666 52)
  have u54 := (R u118 Z2772 118)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u63 := (R u127 Z3211 127)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2812 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have good : Claims4 f s26653 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4755 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z810,(R (R Z5301 u86 86) u114 114),Z810,Z810⟩,⟨Z1885,(R Z6744 u108 108),Z1885,Z1885⟩,(R u121 Z2956 121)⟩,⟨⟨Z247,(R Z4914 u84 84),Z247,Z247⟩,⟨Z1129,(R Z5521 u102 102),Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z6911,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3430⟩,⟨⟨Z473,(R (R Z5066 u84 84) u86 86),Z473,Z473⟩,⟨Z1391,(R Z5638 u114 114),Z1391,Z1391⟩,⟨Z2321,(R Z7497 u108 108),Z2321,Z2321⟩,Z3712⟩,⟨⟨(R Z647 u69 69),(R (R Z5178 u84 84) u114 114),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1724,Z5753,Z1724,Z1724⟩,Z2613,Z4030⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4807 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z877,Z5445,Z877,Z877⟩,⟨(R Z1949 u54 54),(R Z6802 u108 108),(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u71 Z319 71),Z4967,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5549,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2189,Z7010,Z2189,Z2189⟩,Z3503⟩,⟨⟨Z517,(R Z5110 u84 84),Z517,Z517⟩,⟨(R u95 Z1485 95),(R Z5666 u114 114),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u62 Z2364 62),(R Z7633 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3762⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5229 u86 86) u114 114),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1788,(R Z5777 u114 114),Z1788,Z1788⟩,(R Z2661 u116 116),Z4330⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4843 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z967 u84 84),Z5465,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2013 71),(R Z6847 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z342 7),(R Z4998 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5590,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2236 u108 108),Z7203,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3589⟩,⟨⟨Z555,(R Z5131 u84 84),Z555,Z555⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5688,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u127 Z2439 127),Z7798,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3818⟩,⟨⟨(R u71 Z746 71),(R (R Z5254 u86 86) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1818,(R Z5817 u114 114),Z1818,Z1818⟩,(R u52 Z2690 52),(R Z4497 u117 117)⟩⟩,⟨⟨⟨Z163,Z4881,Z163,Z163⟩,⟨Z1046,Z5486,Z1046,Z1046⟩,⟨Z2074,(R Z6891 u28 28),Z2074,Z2074⟩,Z3351⟩,⟨⟨(R u1 Z398 1),Z5034,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5611 u114 114),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2253,Z7337,Z2253,Z2253⟩,Z3647⟩,⟨⟨(R Z596 u108 108),(R (R Z5153 u84 84) u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5718 u102 102),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R Z2479 u64 64),Z3863⟩,⟨⟨Z791,(R Z5275 u86 86),Z791,Z791⟩,⟨(R u52 Z1834 52),(R Z5855 u114 114),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u127 Z2868 127),Z4654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4761 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R Z5425 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1908,(R Z6760 u108 108),Z1908,Z1908⟩,(R u121 Z2963 121)⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R Z4919 u84 84),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u7 Z1141 7),Z5525,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2140,(R Z6936 u28 28),Z2140,Z2140⟩,Z3446⟩,⟨⟨(R u90 Z480 90),(R Z5088 u84 84),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u90 Z1432 90),(R Z5648 u117 117),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2339,(R Z7512 u28 28),Z2339,Z2339⟩,Z3733⟩,⟨⟨Z652,(R Z5185 u84 84),Z652,Z652⟩,⟨Z1736,(R Z5757 u117 117),Z1736,Z1736⟩,(R u52 Z2623 52),Z4103⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4824,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z922,Z5449,Z922,Z922⟩,⟨(R u7 Z1984 7),Z6813,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u71 Z327 71),Z4983,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1196,(R Z5566 u114 114),Z1196,Z1196⟩,⟨Z2200,(R Z7049 u108 108),Z2200,Z2200⟩,Z3519⟩,⟨⟨Z535,(R (R Z5116 u84 84) u102 102),Z535,Z535⟩,⟨(R u62 Z1509 62),Z5672,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2401,(R Z7649 u28 28),Z2401,Z2401⟩,Z3778⟩,⟨⟨(R u7 Z707 7),(R Z5235 u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1794,Z5789,Z1794,Z1794⟩,Z2665,Z4386⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4857 u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,(R Z5469 u117 117),Z973,Z973⟩,⟨(R u71 Z2021 71),Z6864,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 Z3183 62)⟩,⟨⟨(R u71 Z362 71),(R Z5004 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),Z5596,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2240 u108 108),Z7227,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3595⟩,⟨⟨(R Z569 u28 28),(R Z5136 u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u127 (R u95 Z1597 95) 127),(R (R Z5694 u114 114) u117 117),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u127 Z2444 127),(R Z7823 u108 108),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3825⟩,⟨⟨Z758,(R (R Z5260 u86 86) u102 102),Z758,Z758⟩,⟨Z1822,(R Z5823 u114 114),Z1822,Z1822⟩,(R Z2743 u54 54),(R Z4535 u102 102)⟩⟩,⟨⟨⟨Z180,(R Z4889 u114 114),Z180,Z180⟩,⟨(R (R (R Z1074 u69 69) u86 86) u117 117),(R Z5494 u114 114),(R (R (R Z1074 u69 69) u86 86) u117 117),(R (R (R Z1074 u69 69) u86 86) u117 117)⟩,⟨Z2083,Z6896,Z2083,Z2083⟩,Z3359⟩,⟨⟨(R u65 Z422 65),(R Z5042 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1369,Z5617,Z1369,Z1369⟩,⟨Z2257,(R Z7424 u28 28),Z2257,Z2257⟩,Z3670⟩,⟨⟨Z609,(R (R Z5159 u84 84) u114 114),Z609,Z609⟩,⟨(R u1 Z1672 1),(R Z5727 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z3873⟩,⟨⟨Z798,(R Z5283 u86 86),Z798,Z798⟩,⟨(R u52 Z1838 52),Z6031,(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u120 (R u118 Z2920 118) 120),(R Z4695 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4774 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),Z5433,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z6780,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z304 7),(R (R Z4926 u86 86) u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),Z5530,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2161,(R Z6972 u28 28),Z2161,Z2161⟩,Z3456⟩,⟨⟨Z484,(R Z5095 u84 84),Z484,Z484⟩,⟨Z1447,(R Z5656 u102 102),Z1447,Z1447⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7568 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3739⟩,⟨⟨Z663,(R Z5212 u86 86),Z663,Z663⟩,⟨(R Z1760 u102 102),(R Z5764 u117 117),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2651,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z938,(R Z5455 u102 102),Z938,Z938⟩,⟨(R u7 Z1992 7),(R Z6819 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z331 71),Z4989,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1217 120),(R (R Z5573 u114 114) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2213,(R (R Z7133 u28 28) u108 108),Z2213,Z2213⟩,Z3545⟩,⟨⟨Z544,(R Z5120 u84 84),Z544,Z544⟩,⟨(R u62 Z1520 62),(R Z5676 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2426 u63 63),(R (R Z7693 u28 28) u108 108),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3799⟩,⟨⟨(R u7 Z720 7),(R Z5245 u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1803,(R Z5796 u114 114),Z1803,Z1803⟩,(R u52 Z2674 52),Z4451⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4862 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u52 Z980 52),(R Z5475 u114 114),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2041,(R Z6878 u108 108),Z2041,Z2041⟩,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨(R u71 Z366 71),(R Z5010 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1322 90),(R Z5601 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2245,Z7267,Z2245,Z2245⟩,Z3615⟩,⟨⟨Z578,(R (R (R Z5142 u84 84) u102 102) u114 114),Z578,Z578⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5703 u117 117),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,Z2459,Z3837⟩,⟨⟨Z774,(R (R (R Z5264 u86 86) u102 102) u117 117),Z774,Z774⟩,⟨(R u52 Z1826 52),(R Z5833 u117 117),(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R Z2848 u56 56),Z4562⟩⟩,⟨⟨⟨Z189,(R Z4899 u117 117),Z189,Z189⟩,⟨Z1081,Z5501,Z1081,Z1081⟩,⟨(R u57 Z2102 57),Z6901,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3385⟩,⟨⟨(R u65 Z430 65),(R Z5052 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,Z5623,Z1375,Z1375⟩,⟨Z2261,(R Z7447 u28 28),Z2261,Z2261⟩,Z3690⟩,⟨⟨Z628,(R (R Z5166 u84 84) u114 114),Z628,Z628⟩,⟨(R u65 Z1695 65),(R Z5733 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2509 57),Z3877⟩,⟨⟨Z802,(R (R Z5288 u86 86) u117 117),Z802,Z802⟩,⟨Z1857,(R Z6335 u108 108),Z1857,Z1857⟩,(R u57 Z2938 57),Z4737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4782 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z5439 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,Z6794,Z1931,Z1931⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z310 7),Z4954,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5540 u102 102),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z6988 u108 108),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3489⟩,⟨⟨Z499,(R Z5100 u84 84),Z499,Z499⟩,⟨(R Z1470 u31 31),(R Z5661 u102 102),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u62 Z2356 62),(R Z7591 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3756⟩,⟨⟨Z678,(R (R Z5218 u86 86) u117 117),Z678,Z678⟩,⟨(R (R Z1764 u102 102) u114 114),(R Z5770 u117 117),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,Z2657,(R Z4206 u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4839,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,(R Z5459 u102 102),Z958,Z958⟩,⟨(R u7 Z1997 7),(R Z6840 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z336 7),Z4994,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R Z5582 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2232,(R Z7192 u28 28),Z2232,Z2232⟩,Z3551⟩,⟨⟨Z548,(R Z5125 u84 84),Z548,Z548⟩,⟨(R u95 Z1584 95),Z5682,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨Z2431,(R Z7743 u28 28),Z2431,Z2431⟩,Z3805⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z5250 u86 86),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1814,(R (R Z5803 u114 114) u117 117),Z1814,Z1814⟩,(R u52 Z2681 52),Z4486⟩⟩,⟨⟨⟨Z141,Z4869,Z141,Z141⟩,⟨(R u52 Z989 52),Z5481,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2061,Z6887,Z2061,Z2061⟩,Z3322⟩,⟨⟨(R u71 Z370 71),Z5016,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5606 u102 102),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2249,(R Z7297 u28 28),Z2249,Z2249⟩,Z3633⟩,⟨⟨Z586,(R Z5149 u84 84),Z586,Z586⟩,⟨(R u95 Z1637 95),(R (R Z5711 u102 102) u114 114),(R u95 Z1637 95),(R u95 Z1637 95)⟩,Z2469,Z3858⟩,⟨⟨Z783,(R Z5270 u86 86),Z783,Z783⟩,⟨(R u52 Z1830 52),(R Z5843 u117 117),(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u120 Z2857 120),Z4602⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4908 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1093,(R Z5515 u114 114),Z1093,Z1093⟩,⟨(R u121 Z2119 121),Z6905,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3422⟩,⟨⟨Z453,(R (R (R Z5062 u84 84) u86 86) u102 102),Z453,Z453⟩,⟨Z1381,Z5630,Z1381,Z1381⟩,⟨Z2316,Z7490,Z2316,Z2316⟩,Z3696⟩,⟨⟨Z635,(R (R Z5172 u84 84) u114 114),Z635,Z635⟩,⟨(R u65 Z1703 65),(R (R Z5741 u102 102) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2548 121),(R Z3903 u84 84)⟩,⟨⟨Z806,(R (R Z5294 u86 86) u117 117),Z806,Z806⟩,⟨(R (R Z1869 u108 108) u116 116),Z6719,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u57 Z2945 57),(R Z4747 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4756 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R Z5305 u86 86),Z811,Z811⟩,⟨Z1893,Z6748,Z1893,Z1893⟩,(R u121 Z2957 121)⟩,⟨⟨Z267,(R (R Z4915 u84 84) u114 114),Z267,Z267⟩,⟨(R u7 Z1132 7),Z5522,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z6912,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3437⟩,⟨⟨(R u90 Z476 90),(R (R (R Z5067 u84 84) u86 86) u114 114),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 Z1421 90),(R (R Z5639 u114 114) u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2332,Z7498,Z2332,Z2332⟩,Z3713⟩,⟨⟨(R Z649 u69 69),(R (R (R Z5179 u84 84) u114 114) u117 117),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1726,Z5754,Z1726,Z1726⟩,(R u52 Z2618 52),Z4042⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4808,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z885 u26 26),Z5446,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1950 u54 54),Z6803,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z320 71),Z4977,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,Z5557,Z1182,Z1182⟩,⟨Z2194,(R Z7012 u108 108),Z2194,Z2194⟩,Z3505⟩,⟨⟨Z518,(R (R Z5111 u84 84) u117 117),Z518,Z518⟩,⟨(R u95 Z1487 95),Z5667,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u62 Z2365 62),(R Z7639 u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3763⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5230 u86 86),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1789,(R Z5779 u117 117),Z1789,Z1789⟩,(R Z2662 u116 116),Z4334⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4844,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z968 u84 84),Z5466,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2016 71),Z6856,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z343 7),Z5000,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5592 u114 114),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2237 u108 108),Z7204,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3591⟩,⟨⟨Z557,(R (R Z5132 u84 84) u114 114),Z557,Z557⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5689 u117 117),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2440,(R Z7799 u108 108),Z2440,Z2440⟩,Z3821⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z5256 u86 86),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1819,Z5818,Z1819,Z1819⟩,Z2735,(R Z4499 u117 117)⟩⟩,⟨⟨⟨Z164,(R Z4883 u114 114),Z164,Z164⟩,⟨(R (R Z1070 u69 69) u86 86),(R Z5488 u114 114),(R (R Z1070 u69 69) u86 86),(R (R Z1070 u69 69) u86 86)⟩,⟨(R u120 Z2075 120),Z6893,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3353⟩,⟨⟨(R u65 Z415 65),(R Z5036 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5612,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2254,Z7398,Z2254,Z2254⟩,Z3649⟩,⟨⟨(R Z597 u108 108),(R Z5155 u84 84),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1659,(R Z5723 u102 102),Z1659,Z1659⟩,(R Z2480 u64 64),Z3864⟩,⟨⟨Z794,(R Z5277 u86 86),Z794,Z794⟩,⟨(R u52 Z1835 52),(R (R Z5858 u114 114) u117 117),(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R u127 Z2869 127),Z4655⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4762 u84 84) u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z5429,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1919 u69 69) u102 102),Z6764,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R Z4923 u86 86),(R (R (R Z296 u69 69) u86 86) u102 102),(R (R (R Z296 u69 69) u86 86) u102 102)⟩,⟨(R u7 Z1145 7),(R Z5526 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2145,(R Z6942 u108 108),Z2145,Z2145⟩,Z3451⟩,⟨⟨Z481,(R (R Z5091 u84 84) u102 102),Z481,Z481⟩,⟨(R u90 Z1433 90),(R Z5653 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7518 u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3735⟩,⟨⟨Z653,(R (R Z5188 u84 84) u117 117),Z653,Z653⟩,⟨Z1740,Z5759,Z1740,Z1740⟩,Z2629,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4826,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,(R Z5450 u117 117),Z924,Z924⟩,⟨(R u7 Z1986 7),(R Z6814 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u71 Z328 71),(R Z4985 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1203,(R Z5568 u117 117),Z1203,Z1203⟩,⟨Z2207,(R Z7064 u108 108),Z2207,Z2207⟩,Z3528⟩,⟨⟨Z540,(R Z5117 u84 84),Z540,Z540⟩,⟨(R u62 Z1510 62),Z5673,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2402,Z7661,Z2402,Z2402⟩,Z3780⟩,⟨⟨(R u7 Z710 7),(R Z5238 u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1796,(R Z5790 u114 114),Z1796,Z1796⟩,(R u52 Z2668 52),Z4403⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4859,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u52 Z974 52),Z5471,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u71 Z2022 71),(R Z6865 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z363 71),(R Z5005 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R Z5598 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2241,(R Z7251 u28 28),Z2241,Z2241⟩,Z3596⟩,⟨⟨Z573,(R (R Z5138 u84 84) u102 102),Z573,Z573⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5696 u114 114),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,(R u127 Z2446 127),Z3830⟩,⟨⟨Z768,(R (R Z5261 u86 86) u102 102),Z768,Z768⟩,⟨Z1823,(R (R Z5824 u114 114) u117 117),Z1823,Z1823⟩,(R Z2744 u54 54),(R Z4545 u102 102)⟩⟩,⟨⟨⟨Z182,(R (R Z4890 u114 114) u117 117),Z182,Z182⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z5495 u114 114) u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u57 Z2086 57),(R Z6897 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3372⟩,⟨⟨(R u65 Z424 65),(R (R Z5043 u114 114) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,Z5618,Z1370,Z1370⟩,⟨Z2258,(R Z7430 u108 108),Z2258,Z2258⟩,Z3675⟩,⟨⟨Z620,(R Z5160 u84 84),Z620,Z620⟩,⟨(R u65 Z1689 65),(R (R Z5728 u102 102) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2504 u110 110) u128 128),Z3874⟩,⟨⟨Z799,(R Z5285 u86 86),Z799,Z799⟩,⟨Z1845,Z6041,Z1845,Z1845⟩,(R (R u120 (R Z2929 u116 116) 120) u128 128),Z4702⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4775 u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z5434,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6783 u28 28),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,Z3018⟩,⟨⟨(R u7 Z305 7),(R Z4927 u86 86),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5535 u102 102),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2162,Z6976,Z2162,Z2162⟩,Z3458⟩,⟨⟨(R u90 Z485 90),(R (R Z5096 u84 84) u114 114),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1455,(R (R Z5657 u102 102) u114 114),Z1455,Z1455⟩,⟨(R Z2347 u125 125),Z7572,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3741⟩,⟨⟨Z675,(R Z5214 u86 86),Z675,Z675⟩,⟨(R (R Z1761 u102 102) u114 114),Z5766,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,Z2652,(R (R Z4166 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4832 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z940,(R Z5456 u102 102),Z940,Z940⟩,⟨(R u7 Z1993 7),(R Z6825 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3071⟩,⟨⟨(R u71 Z332 71),(R Z4991 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1228 120),(R Z5575 u114 114),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2226,Z7158,Z2226,Z2226⟩,Z3546⟩,⟨⟨Z545,(R (R Z5121 u84 84) u114 114),Z545,Z545⟩,⟨(R u95 Z1581 95),Z5678,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R Z2427 u63 63),(R Z7696 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3800⟩,⟨⟨(R u7 Z723 7),(R (R Z5247 u86 86) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1805,(R Z5798 u117 117),Z1805,Z1805⟩,(R u52 Z2675 52),Z4462⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4863,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,Z5476,Z982,Z982⟩,⟨Z2052,Z6884,Z2052,Z2052⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z367 71),Z5013,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 Z1328 90),(R (R Z5602 u102 102) u114 114),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2246,(R Z7268 u108 108),Z2246,Z2246⟩,Z3616⟩,⟨⟨Z580,(R (R Z5143 u84 84) u102 102),Z580,Z580⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5708 u102 102),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,Z2461,Z3840⟩,⟨⟨Z777,(R (R Z5266 u86 86) u102 102),Z777,Z777⟩,⟨Z1827,(R Z5838 u114 114),Z1827,Z1827⟩,(R (R Z2849 u56 56) u63 63),Z4570⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4904 u84 84) u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1082,(R Z5504 u117 117),Z1082,Z1082⟩,⟨(R u121 Z2112 121),Z6902,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3386⟩,⟨⟨(R u65 Z431 65),(R (R Z5058 u84 84) u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1376,Z5625,Z1376,Z1376⟩,⟨Z2262,(R (R Z7449 u28 28) u108 108),Z2262,Z2262⟩,Z3691⟩,⟨⟨Z629,(R Z5167 u84 84),Z629,Z629⟩,⟨(R u65 Z1698 65),(R Z5736 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2512 57),Z3878⟩,⟨⟨Z803,(R Z5290 u86 86),Z803,Z803⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6699 u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u57 Z2940 57),Z4738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4801,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z5441,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,Z6795,Z1937,Z1937⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z315 7),(R Z4960 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),Z5544,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6993 u28 28),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3498⟩,⟨⟨Z503,(R Z5102 u84 84),Z503,Z503⟩,⟨(R Z1471 u31 31),Z5663,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u62 Z2358 62),(R (R Z7593 u28 28) u108 108),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3757⟩,⟨⟨Z679,(R Z5220 u86 86),Z679,Z679⟩,⟨Z1765,Z5772,Z1765,Z1765⟩,Z2658,(R Z4235 u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4840,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z961,(R (R Z5460 u102 102) u117 117),Z961,Z961⟩,⟨(R u71 Z2007 71),(R Z6842 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,⟨⟨(R u7 Z339 7),Z4995,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1250 57),(R Z5587 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2233,Z7196,Z2233,Z2233⟩,Z3572⟩,⟨⟨Z550,(R (R Z5127 u84 84) u102 102),Z550,Z550⟩,⟨(R u95 Z1585 95),(R Z5683 u117 117),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R u127 Z2433 127),(R (R Z7744 u28 28) u108 108),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3806⟩,⟨⟨(R u71 Z740 71),(R Z5251 u86 86),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1815,(R Z5805 u114 114),Z1815,Z1815⟩,(R u52 Z2682 52),Z4487⟩⟩,⟨⟨⟨Z153,(R Z4870 u114 114),Z153,Z153⟩,⟨Z1023,(R Z5482 u114 114),Z1023,Z1023⟩,⟨(R u120 Z2062 120),Z6888,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3326⟩,⟨⟨Z386,Z5019,Z386,Z386⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5608,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2250,(R Z7303 u108 108),Z2250,Z2250⟩,Z3642⟩,⟨⟨Z589,(R Z5150 u84 84),Z589,Z589⟩,⟨(R u95 Z1638 95),(R Z5712 u102 102),(R u95 Z1638 95),(R u95 Z1638 95)⟩,Z2472,Z3859⟩,⟨⟨Z785,(R (R Z5271 u86 86) u114 114),Z785,Z785⟩,⟨Z1831,Z5845,Z1831,Z1831⟩,(R u120 Z2858 120),Z4603⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4909 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1098 u54 54),Z5516,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u121 Z2121 121),Z6906,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3425⟩,⟨⟨(R u90 Z469 90),(R (R Z5063 u84 84) u86 86),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u95 Z1384 95),(R Z5632 u114 114),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2318,(R Z7491 u28 28),Z2318,Z2318⟩,Z3707⟩,⟨⟨Z641,(R Z5173 u84 84),Z641,Z641⟩,⟨(R u65 Z1704 65),(R (R Z5743 u102 102) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2556 u114 114) u117 117),Z3955⟩,⟨⟨Z807,(R Z5296 u86 86),Z807,Z807⟩,⟨(R (R Z1870 u108 108) u116 116),Z6720,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R u57 Z2947 57),Z4749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4757 u84 84) u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R (R Z5308 u86 86) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1894,Z6749,Z1894,Z1894⟩,(R u121 Z2961 121)⟩,⟨⟨Z269,(R Z4916 u84 84),Z269,Z269⟩,⟨(R u7 Z1135 7),Z5523,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2131,(R Z6928 u108 108),Z2131,Z2131⟩,Z3443⟩,⟨⟨(R u90 Z478 90),(R (R Z5068 u84 84) u86 86),(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R u90 Z1423 90),(R Z5641 u114 114),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2334,(R Z7502 u28 28),Z2334,Z2334⟩,Z3716⟩,⟨⟨(R Z650 u69 69),(R (R Z5181 u84 84) u114 114),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1729,(R Z5755 u114 114),Z1729,Z1729⟩,(R u52 Z2619 52),Z4074⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4811,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),Z5447,(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z1977,Z6807,Z1977,Z1977⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z321 71),Z4979,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1184,(R Z5562 u117 117),Z1184,Z1184⟩,⟨Z2196,Z7040,Z2196,Z2196⟩,Z3506⟩,⟨⟨Z519,(R Z5113 u84 84),Z519,Z519⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5668 u117 117),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 Z2367 62),(R Z7646 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3775⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5231 u86 86) u117 117),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1790,Z5781,Z1790,Z1790⟩,(R Z2663 u116 116),(R Z4354 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4845 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,(R Z5467 u114 114),Z969,Z969⟩,⟨(R u71 Z2018 71),Z6858,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z344 7),(R Z5002 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),Z5593,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2238 u108 108),Z7215,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3593⟩,⟨⟨Z561,(R Z5133 u84 84),Z561,Z561⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5691,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u127 Z2441 127),(R Z7804 u108 108),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3823⟩,⟨⟨(R u71 Z749 71),(R (R Z5258 u86 86) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1820,(R Z5819 u117 117),Z1820,Z1820⟩,(R Z2740 u54 54),Z4506⟩⟩,⟨⟨⟨Z165,Z4884,Z165,Z165⟩,⟨(R (R (R Z1072 u69 69) u86 86) u117 117),Z5489,(R (R (R Z1072 u69 69) u86 86) u117 117),(R (R (R Z1072 u69 69) u86 86) u117 117)⟩,⟨(R u120 Z2076 120),Z6894,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3355⟩,⟨⟨(R u65 Z418 65),Z5037,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),(R Z5613 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2255,(R Z7407 u108 108),Z2255,Z2255⟩,Z3651⟩,⟨⟨(R Z598 u108 108),(R Z5157 u84 84),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u1 Z1663 1),(R Z5725 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2489,Z3866⟩,⟨⟨Z796,(R Z5278 u86 86),Z796,Z796⟩,⟨Z1836,(R Z5864 u117 117),Z1836,Z1836⟩,(R u120 (R u118 Z2907 118) 120),Z4666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4763 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),Z5431,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u117 117),(R Z6775 u108 108),(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z1920 u69 69) u102 102) u117 117)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R (R (R Z297 u69 69) u86 86) u102 102),(R Z4924 u86 86),(R (R (R Z297 u69 69) u86 86) u102 102),(R (R (R Z297 u69 69) u86 86) u102 102)⟩,⟨(R u7 Z1148 7),Z5527,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2157,(R Z6955 u108 108),Z2157,Z2157⟩,Z3454⟩,⟨⟨(R u90 Z482 90),(R Z5092 u84 84),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u90 Z1436 90),(R Z5654 u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7527 u28 28) u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3737⟩,⟨⟨Z654,(R Z5210 u86 86),Z654,Z654⟩,⟨Z1753,Z5761,Z1753,Z1753⟩,Z2632,(R Z4142 u84 84)⟩⟩,⟨⟨⟨Z35,Z4828,Z35,Z35⟩,⟨Z926,Z5452,Z926,Z926⟩,⟨(R u7 Z1987 7),Z6815,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z329 71),Z4986,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1205 u56 56),Z5570,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2210,(R Z7072 u28 28),Z2210,Z2210⟩,Z3531⟩,⟨⟨Z541,(R Z5118 u84 84),Z541,Z541⟩,⟨(R u62 Z1515 62),(R Z5674 u114 114),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2422 u63 63),(R Z7663 u108 108),(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3782⟩,⟨⟨(R u7 Z714 7),(R (R Z5241 u86 86) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1797,(R Z5792 u117 117),Z1797,Z1797⟩,(R u52 Z2669 52),Z4430⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4860,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,Z5473,Z976,Z976⟩,⟨(R u71 Z2023 71),(R Z6870 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u62 (R Z3194 u54 54) 62) u64 64)⟩,⟨⟨(R u71 Z364 71),(R (R Z5006 u102 102) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u90 Z1316 90),(R Z5599 u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2243,(R (R Z7253 u28 28) u108 108),Z2243,Z2243⟩,Z3613⟩,⟨⟨Z575,(R (R Z5140 u84 84) u102 102),Z575,Z575⟩,⟨(R u95 Z1600 95),(R Z5698 u117 117),(R u95 Z1600 95),(R u95 Z1600 95)⟩,Z2449,Z3833⟩,⟨⟨Z770,(R (R (R Z5262 u86 86) u102 102) u114 114),Z770,Z770⟩,⟨(R u52 Z1824 52),(R Z5826 u114 114),(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z2825,(R Z4546 u102 102)⟩⟩,⟨⟨⟨Z185,(R Z4892 u114 114),Z185,Z185⟩,⟨Z1077,(R Z5497 u114 114),Z1077,Z1077⟩,⟨(R u57 Z2089 57),Z6898,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3376⟩,⟨⟨(R u65 Z427 65),(R Z5045 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1372 95),(R Z5619 u114 114),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2259,(R Z7434 u28 28),Z2259,Z2259⟩,Z3677⟩,⟨⟨Z621,(R Z5163 u84 84),Z621,Z621⟩,⟨(R u65 Z1692 65),(R Z5730 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2505 u108 108) u128 128),Z3875⟩,⟨⟨Z800,(R (R Z5286 u86 86) u114 114),Z800,Z800⟩,⟨Z1848,Z6043,Z1848,Z1848⟩,(R u57 Z2935 57),(R Z4714 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4777 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z5435,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,(R Z6789 u108 108),Z1925,Z1925⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z306 7),(R (R Z4931 u86 86) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R (R Z5536 u102 102) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,(R Z6978 u108 108),Z2171,Z2171⟩,Z3469⟩,⟨⟨(R u90 Z486 90),(R Z5097 u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1464,(R Z5658 u102 102),Z1464,Z1464⟩,⟨(R u62 Z2351 62),(R Z7578 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3750⟩,⟨⟨Z676,(R Z5215 u86 86),Z676,Z676⟩,⟨(R Z1762 u114 114),(R Z5768 u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,Z2655,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4834 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z942,(R Z5457 u102 102),Z942,Z942⟩,⟨(R u7 Z1995 7),(R Z6829 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u52 Z3079 52)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4992,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z5577 u117 117),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2228,Z7176,Z2228,Z2228⟩,Z3547⟩,⟨⟨Z546,(R Z5122 u84 84),Z546,Z546⟩,⟨(R u95 Z1582 95),Z5680,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2428,(R Z7708 u108 108),Z2428,Z2428⟩,Z3801⟩,⟨⟨(R u71 Z733 71),(R Z5248 u86 86),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1808,Z5800,Z1808,Z1808⟩,(R u52 Z2676 52),Z4474⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z983 52),(R Z5477 u117 117),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R Z2053 u56 56),Z6885,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3318⟩,⟨⟨(R u71 Z368 71),Z5014,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5603 u102 102),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2247,Z7278,Z2247,Z2247⟩,Z3619⟩,⟨⟨Z583,(R (R Z5146 u84 84) u102 102),Z583,Z583⟩,⟨(R (R Z1630 u31 31) u64 64),(R Z5709 u102 102),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,Z2463,Z3841⟩,⟨⟨Z779,(R Z5268 u86 86),Z779,Z779⟩,⟨(R u52 Z1828 52),(R (R Z5839 u114 114) u117 117),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R (R Z2850 u56 56) u63 63),Z4571⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4906 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1084,Z5509,Z1084,Z1084⟩,⟨(R u121 Z2115 121),Z6903,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3388⟩,⟨⟨Z436,(R (R Z5059 u84 84) u86 86),Z436,Z436⟩,⟨(R u95 Z1378 95),(R Z5626 u114 114),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2295,(R Z7464 u108 108),Z2295,Z2295⟩,Z3692⟩,⟨⟨Z631,(R (R Z5168 u84 84) u117 117),Z631,Z631⟩,⟨(R u65 Z1700 65),(R (R Z5738 u102 102) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2518 57),Z3879⟩,⟨⟨Z804,(R (R Z5292 u86 86) u114 114),Z804,Z804⟩,⟨(R Z1866 u108 108),Z6713,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u57 Z2941 57),Z4739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4803,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R Z5443 u102 102),Z859,Z859⟩,⟨(R Z1945 u54 54),(R Z6796 u28 28),(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z316 7),Z4964,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5545 u114 114),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6995 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3500⟩,⟨⟨Z514,(R Z5103 u84 84),Z514,Z514⟩,⟨Z1472,Z5664,Z1472,Z1472⟩,⟨(R u62 Z2360 62),(R Z7596 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3759⟩,⟨⟨Z689,(R Z5222 u86 86),Z689,Z689⟩,⟨Z1773,(R Z5774 u114 114),Z1773,Z1773⟩,Z2659,Z4322⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4841,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z964 u84 84),(R Z5462 u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2010 71),(R Z6843 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R Z3121 u108 108) u116 116) u122 122)⟩,⟨⟨(R u7 Z340 7),(R Z4996 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5588,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2234,(R Z7198 u108 108),Z2234,Z2234⟩,Z3574⟩,⟨⟨Z551,(R Z5128 u84 84),Z551,Z551⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5685,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u127 Z2435 127),(R Z7754 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3808⟩,⟨⟨(R u71 Z742 71),(R (R Z5252 u86 86) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1816,Z5809,Z1816,Z1816⟩,(R u52 Z2686 52),(R Z4490 u114 114)⟩⟩,⟨⟨⟨Z161,Z4871,Z161,Z161⟩,⟨Z1032,Z5483,Z1032,Z1032⟩,⟨(R u120 Z2064 120),Z6889,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3337⟩,⟨⟨Z387,Z5027,Z387,Z387⟩,⟨Z1341,Z5609,Z1341,Z1341⟩,⟨Z2251,Z7326,Z2251,Z2251⟩,Z3644⟩,⟨⟨Z593,(R (R Z5151 u84 84) u114 114),Z593,Z593⟩,⟨(R u95 Z1640 95),(R (R Z5713 u102 102) u117 117),(R u95 Z1640 95),(R u95 Z1640 95)⟩,(R Z2475 u64 64),Z3860⟩,⟨⟨Z787,(R Z5272 u86 86),Z787,Z787⟩,⟨(R u52 Z1832 52),(R Z5848 u117 117),(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u127 (R u120 Z2859 120) 127),Z4614⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4910 u84 84) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1101 u54 54),(R Z5517 u117 117),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u121 Z2123 121),(R Z6907 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3427⟩,⟨⟨Z470,(R (R Z5064 u84 84) u86 86),Z470,Z470⟩,⟨(R u95 Z1385 95),(R Z5634 u117 117),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2319,Z7495,Z2319,Z2319⟩,Z3708⟩,⟨⟨Z644,(R (R Z5174 u84 84) u117 117),Z644,Z644⟩,⟨Z1712,(R Z5745 u102 102),Z1712,Z1712⟩,(R u52 Z2576 52),Z4002⟩,⟨⟨Z808,(R (R Z5298 u86 86) u114 114),Z808,Z808⟩,⟨Z1871,(R Z6727 u108 108),Z1871,Z1871⟩,(R u57 Z2948 57),(R (R Z4751 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4759 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z5419,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,(R Z6754 u28 28),Z1897,Z1897⟩,(R u121 Z2962 121)⟩,⟨⟨(R (R Z294 u69 69) u86 86),(R (R Z4917 u84 84) u117 117),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R u7 Z1139 7),Z5524,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z6934,Z2136,Z2136⟩,Z3445⟩,⟨⟨Z479,(R (R Z5071 u84 84) u86 86),Z479,Z479⟩,⟨Z1426,Z5645,Z1426,Z1426⟩,⟨Z2336,(R Z7508 u108 108),Z2336,Z2336⟩,Z3719⟩,⟨⟨(R Z651 u69 69),(R (R Z5183 u84 84) u117 117),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1732,Z5756,Z1732,Z1732⟩,(R u52 Z2620 52),Z4082⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4814,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R Z5448 u114 114),Z917,Z917⟩,⟨(R u7 Z1981 7),(R Z6808 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u71 Z322 71),(R Z4980 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1193,Z5564,Z1193,Z1193⟩,⟨Z2198,(R Z7043 u28 28),Z2198,Z2198⟩,Z3517⟩,⟨⟨Z529,(R Z5115 u84 84),Z529,Z529⟩,⟨(R u62 Z1504 62),Z5670,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2368 62),(R (R Z7648 u28 28) u108 108),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3776⟩,⟨⟨Z705,(R Z5233 u86 86),Z705,Z705⟩,⟨Z1791,(R Z5784 u117 117),Z1791,Z1791⟩,(R Z2664 u116 116),Z4362⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4847,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z971,Z5468,Z971,Z971⟩,⟨(R u71 Z2019 71),(R Z6859 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u71 Z361 71),(R Z5003 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R Z5594 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2239 u108 108),(R Z7217 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3594⟩,⟨⟨Z564,(R (R Z5134 u84 84) u117 117),Z564,Z564⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5693 u114 114),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u127 Z2443 127),(R Z7808 u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3824⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z5259 u86 86) u102 102),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u52 Z1821 52),Z5821,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R Z2741 u54 54),(R Z4534 u102 102)⟩⟩,⟨⟨⟨Z166,Z4887,Z166,Z166⟩,⟨(R (R (R Z1073 u69 69) u86 86) u117 117),Z5492,(R (R (R Z1073 u69 69) u86 86) u117 117),(R (R (R Z1073 u69 69) u86 86) u117 117)⟩,⟨(R Z2078 u102 102),Z6895,(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3357⟩,⟨⟨(R u65 Z421 65),Z5040,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5615,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2256,(R Z7413 u28 28),Z2256,Z2256⟩,Z3663⟩,⟨⟨Z599,(R Z5158 u84 84),Z599,Z599⟩,⟨(R u1 Z1666 1),(R (R Z5726 u102 102) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2501 u108 108) u110 110) u128 128),Z3868⟩,⟨⟨Z797,(R (R Z5279 u86 86) u114 114),Z797,Z797⟩,⟨(R u52 Z1837 52),Z6029,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u120 Z2914 120),(R Z4675 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4766 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z5432 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u117 117),Z6779,(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),(R Z4925 u86 86),(R (R (R Z298 u69 69) u86 86) u102 102),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,⟨(R u71 Z1158 71),(R Z5528 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2159,Z6965,Z2159,Z2159⟩,Z3455⟩,⟨⟨(R u90 Z483 90),(R Z5094 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1445 u84 84),(R Z5655 u102 102),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7542 u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3738⟩,⟨⟨Z657,(R (R Z5211 u86 86) u102 102),Z657,Z657⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z5762 u114 114),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,Z2633,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4829,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,(R Z5454 u102 102),Z935,Z935⟩,⟨(R u7 Z1990 7),Z6818,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z330 71),(R Z4987 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1207 u56 56),(R Z5572 u114 114),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2212,(R Z7078 u108 108),Z2212,Z2212⟩,Z3534⟩,⟨⟨Z543,(R Z5119 u84 84),Z543,Z543⟩,⟨(R u62 Z1516 62),Z5675,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2424 u63 63),(R Z7691 u28 28),(R Z2424 u63 63),(R Z2424 u63 63)⟩,Z3783⟩,⟨⟨(R u7 Z716 7),(R Z5242 u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1799,Z5794,Z1799,Z1799⟩,(R u52 Z2670 52),Z4450⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4861,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u52 Z977 52),Z5474,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2030,(R Z6874 u108 108),Z2030,Z2030⟩,(R u127 (R u95 Z3256 95) 127)⟩,⟨⟨(R u71 Z365 71),(R Z5007 u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 Z1317 90),(R Z5600 u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2244,Z7266,Z2244,Z2244⟩,Z3614⟩,⟨⟨Z577,(R (R Z5141 u84 84) u102 102),Z577,Z577⟩,⟨Z1606,Z5700,Z1606,Z1606⟩,Z2454,Z3835⟩,⟨⟨Z771,(R (R Z5263 u86 86) u102 102),Z771,Z771⟩,⟨Z1825,Z5830,Z1825,Z1825⟩,(R (R Z2847 u56 56) u63 63),Z4554⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4896,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1079,(R Z5499 u117 117),Z1079,Z1079⟩,⟨(R u57 Z2095 57),Z6900,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3382⟩,⟨⟨(R u65 Z428 65),Z5049,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u95 Z1373 95),(R Z5621 u117 117),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2260,(R Z7440 u108 108),Z2260,Z2260⟩,Z3689⟩,⟨⟨Z625,(R Z5165 u84 84),Z625,Z625⟩,⟨(R u65 Z1694 65),(R (R Z5732 u102 102) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2506 u108 108) u110 110) u128 128),Z3876⟩,⟨⟨Z801,(R Z5287 u86 86),Z801,Z801⟩,⟨Z1851,(R Z6309 u28 28),Z1851,Z1851⟩,(R u57 Z2936 57),(R Z4733 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4778 u86 86) u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z5437 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,Z6793,Z1928,Z1928⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z308 7),(R Z4935 u86 86),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),(R Z5537 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z6982 u28 28),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3472⟩,⟨⟨Z488,(R (R Z5098 u84 84) u117 117),Z488,Z488⟩,⟨(R Z1469 u31 31),(R (R Z5659 u102 102) u117 117),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u62 Z2354 62),(R Z7584 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3754⟩,⟨⟨Z677,(R (R Z5216 u86 86) u114 114),Z677,Z677⟩,⟨(R (R Z1763 u102 102) u114 114),Z5769,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,Z2656,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4836,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,(R (R Z5458 u102 102) u114 114),Z943,Z943⟩,⟨(R u7 Z1996 7),(R Z6835 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z334,Z4993,Z334,Z334⟩,⟨Z1235,Z5579,Z1235,Z1235⟩,⟨Z2230,(R Z7178 u28 28),Z2230,Z2230⟩,Z3550⟩,⟨⟨Z547,(R (R Z5123 u84 84) u117 117),Z547,Z547⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5681 u114 114),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u127 Z2430 127),(R Z7742 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3803⟩,⟨⟨(R u71 Z736 71),(R Z5249 u86 86),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1813,(R Z5802 u114 114),Z1813,Z1813⟩,(R u52 Z2680 52),Z4478⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u52 Z986 52),Z5479,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R Z2055 u56 56),Z6886,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3319⟩,⟨⟨(R u71 Z369 71),(R Z5015 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5604 u102 102) u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2248,Z7293,Z2248,Z2248⟩,Z3620⟩,⟨⟨Z584,(R Z5148 u84 84),Z584,Z584⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5710 u102 102),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,Z2465,Z3854⟩,⟨⟨Z780,(R Z5269 u86 86),Z780,Z780⟩,⟨Z1829,(R Z5841 u114 114),Z1829,Z1829⟩,(R u127 (R u120 Z2856 120) 127),Z4582⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4907 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1088,Z5512,Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z6904,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3390⟩,⟨⟨Z440,(R (R Z5060 u84 84) u86 86),Z440,Z440⟩,⟨(R u95 Z1379 95),(R Z5628 u117 117),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2310,Z7489,Z2310,Z2310⟩,Z3694⟩,⟨⟨Z632,(R Z5170 u84 84),Z632,Z632⟩,⟨(R u65 Z1701 65),(R (R (R Z5739 u102 102) u114 114) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2547 121),Z3881⟩,⟨⟨Z805,(R Z5293 u86 86),Z805,Z805⟩,⟨(R (R Z1868 u108 108) u116 116),Z6717,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u57 Z2943 57),Z4746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4804,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,Z5444,Z864,Z864⟩,⟨(R Z1948 u54 54),Z6801,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z317 7),Z4966,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),Z5546,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z6996 u28 28),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3501⟩,⟨⟨Z515,(R (R Z5109 u84 84) u114 114),Z515,Z515⟩,⟨(R u95 Z1484 95),Z5665,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u62 Z2362 62),(R Z7608 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3760⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5223 u86 86),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1787,(R (R Z5775 u114 114) u117 117),Z1787,Z1787⟩,(R Z2660 u116 116),(R Z4326 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4842,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z966 u84 84),Z5464,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2012 71),(R (R Z6844 u28 28) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z341 7),Z4997,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5589,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2235,Z7202,Z2235,Z2235⟩,Z3578⟩,⟨⟨Z553,(R Z5129 u84 84),Z553,Z553⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5687 u114 114),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u127 Z2437 127),(R (R Z7759 u28 28) u108 108),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3809⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z5253 u86 86),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1817,(R Z5812 u117 117),Z1817,Z1817⟩,(R (R u52 Z2689 52) u56 56),Z4494⟩⟩,⟨⟨⟨Z162,Z4874,Z162,Z162⟩,⟨Z1044,(R Z5484 u117 117),Z1044,Z1044⟩,⟨(R u120 Z2073 120),Z6890,(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3341⟩,⟨⟨(R u1 Z389 1),(R Z5030 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5610,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2252,(R Z7333 u28 28),Z2252,Z2252⟩,Z3645⟩,⟨⟨(R Z594 u108 108),(R Z5152 u84 84),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1649,(R Z5715 u102 102),Z1649,Z1649⟩,(R Z2477 u64 64),Z3861⟩,⟨⟨Z788,(R (R Z5273 u86 86) u117 117),Z788,Z788⟩,⟨Z1833,(R (R Z5853 u114 114) u117 117),Z1833,Z1833⟩,(R u127 (R u120 Z2860 120) 127),Z4631⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4911 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1102 u54 54),Z5519,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u121 Z2125 121),Z6909,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3428⟩,⟨⟨(R u90 Z472 90),(R (R Z5065 u84 84) u86 86),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u95 Z1386 95),Z5636,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2320,Z7496,Z2320,Z2320⟩,Z3710⟩,⟨⟨(R Z646 u69 69),(R Z5176 u84 84),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1723,(R (R Z5748 u102 102) u117 117),Z1723,Z1723⟩,(R Z2585 u54 54),(R Z4026 u114 114)⟩,⟨⟨Z809,(R (R (R Z5299 u86 86) u114 114) u117 117),Z809,Z809⟩,⟨Z1879,(R Z6738 u28 28),Z1879,Z1879⟩,(R u121 Z2955 121),(R Z4753 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26653 ok26653)
