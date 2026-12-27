import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s26720 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1106016) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 963864884029161516) (lf 11476967587) (lf 11476967587)) (node (lf 14027399305) (lf 7674701301061115166742) (lf 14027399305) (lf 14027399305)) (lf 13503516619794991923246)) (node (node (lf 106507) (lf 119855827910746) (lf 106507) (lf 106507)) (node (lf 95119165653132) (lf 109959216431168) (lf 95119165653132) (lf 95119165653132)) (lf 101553901283135817486237712) (lf 16040845503)) (node (node (lf 7674638256168252833928) (lf 819740901605031964) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642742935) (lf 1026938370301657174) (lf 105015642742935) (lf 105015642742935)) (lf 104576584816600607743361050) (lf 3244337)) (node (node (lf 8043492070650799079562) (lf 14362001472) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161633475) (lf 891813890416492552) (lf 14161633475) (lf 14161633475)) (lf 7449927751) (lf 3342697))) (node (node (node (lf 1138823) (lf 954857688062918700) (lf 1138823) (lf 1138823)) (node (lf 11611185285) (lf 963864886311043116) (lf 11611185285) (lf 11611185285)) (node (lf 8634058124478159274122) (lf 7231871362397781671968) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 974947)) (node (node (lf 6346382602072256233604) (lf 85769960259608) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 954873078608461896) (lf 16040468655) (lf 16040468655)) (lf 14295916739) (lf 3326217)) (node (node (lf 15944596496389) (lf 954848890426392604) (lf 15944596496389) (lf 15944596496389)) (node (lf 94905178124558541550665754) (lf 1053967664647323748) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6510321693) (lf 3440961)) (node (node (lf 86322065875085) (lf 116561923440716) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377215173) (lf 7305577262904345001996) (lf 125908377215173) (lf 125908377215173)) (lf 1108012517094375590) (lf 3252619))) (node (node (node (lf 1409392645) (lf 100063074762763) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981061849222) (lf 837769593765707830) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713499443340) (lf 7674737335355692335136) (lf 112713499443340) (lf 112713499443340)) (lf 958565)) (node (node (lf 1302673) (lf 100063611633688) (lf 1302673) (lf 1302673)) (node (lf 11879694480) (lf 954875279242330188) (lf 11879694480) (lf 11879694480)) (lf 14295802005) (lf 3490073)) (node (node (lf 84023517546408279848181766) (lf 112161729380396) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564735) (lf 101166881873968) (lf 1564735) (lf 1564735)) (lf 122610245099679) (lf 3490125)) (node (node (lf 6375858207) (lf 14362214486) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768226848774) (lf 7674638245168773726220) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 59930564976683) (lf 3539325))) (node (node (node (lf 581639) (lf 981894678989979720) (lf 581639) (lf 581639)) (node (lf 8633913991695816810634) (lf 1026920778115612726) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 16040730831) (lf 1007707)) (node (node (lf 2214731785) (lf 94568469331996) (lf 2214731785) (lf 2214731785)) (node (lf 12349489316) (lf 1053954471044661324) (lf 12349489316) (lf 12349489316)) (lf 135804653068487) (lf 3162407)) (node (node (lf 1261025489527685128) (lf 125356540198966) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1441187619047702576) (lf 8191029983444245594120) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15772475619) (lf 3473755)) (node (node (lf 53330676293661) (lf 15301804132) (lf 53330676293661) (lf 53330676293661)) (node (lf 40136939708425) (lf 7674566191972782178324) (lf 40136939708425) (lf 40136939708425)) (lf 7315742821) (lf 10470121500)))) (node (node (node (node (lf 155659) (lf 15435874315) (lf 155659) (lf 155659)) (node (lf 12013854883) (lf 900814489917128748) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 7674755344256643710998) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16040911055)) (node (node (lf 1155211) (lf 119855828107354) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 116555749425216) (lf 3288719399) (lf 3288719399)) (lf 114912724066449) (lf 3252619)) (node (node (lf 1812127763) (lf 1035913683047809052) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 119854821277786) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 120410684874907) (lf 3522871)) (node (node (lf 1286173) (lf 15435874368) (lf 1286173) (lf 1286173)) (node (lf 55531042021443) (lf 7674728314962298044424) (lf 55531042021443) (lf 55531042021443)) (lf 61029808136231) (lf 3457387))) (node (node (node (lf 1204363) (lf 1035922481624170540) (lf 1204363) (lf 1204363)) (node (lf 1026915284114751620) (lf 94565516967980) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 7305703374689027883040) (lf 42336231399437) (lf 42336231399437)) (lf 1007699)) (node (node (lf 253969) (lf 13422362648) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 8634103157169387765832) (lf 12819226791) (lf 12819226791)) (lf 14430134419) (lf 3211535)) (node (node (lf 10537312403) (lf 1026906483659112476) (lf 10537312403) (lf 10537312403)) (node (lf 105015911211163) (lf 126451891175526) (lf 105015911211163) (lf 105015911211163)) (lf 1826911) (lf 3195205)) (node (node (lf 86321998758028) (lf 128656551526476) (lf 86321998758028) (lf 86321998758028)) (node (lf 117111747289221) (lf 8781316788803793485836) (lf 117111747289221) (lf 117111747289221)) (lf 8121016421) (lf 3449251))) (node (node (node (lf 11074084997) (lf 102263642062906) (lf 11074084997) (lf 11074084997)) (node (lf 58827831877675) (lf 7822338321638029361206) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 7674737337554715590692) (lf 5436465223) (lf 5436465223)) (lf 8121147479)) (node (node (lf 1433739) (lf 1053952271081603096) (lf 1433739) (lf 1433739)) (node (lf 1532083) (lf 981896877006602316) (lf 1532083) (lf 1532083)) (lf 52232641372183) (lf 3244315)) (node (node (lf 118209782145171) (lf 125355869110316) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356211743) (lf 5903588682303826657288) (lf 35738356211743) (lf 35738356211743)) (lf 53332689952801) (lf 3293521)) (node (node (lf 14966595743) (lf 126458467762266) (lf 14966595743) (lf 14966595743)) (node (lf 127007486189767) (lf 8781587004781436207116) (lf 127007486189767) (lf 127007486189767)) (lf 109412288176133265261412394) (lf 9060483083))) (node (node (node (lf 1630343) (lf 1053952271081603083) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 900822184887844922) (lf 26941055131685) (lf 26941055131685)) (lf 14966972615) (lf 1007677)) (node (node (lf 5436088337) (lf 109961632350236) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 8634058127770183745620) (lf 1499191) (lf 1499191)) (lf 14430150857) (lf 3309863)) (node (node (lf 85232590831888008332066826) (lf 12214796342) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1441187618913386528) (lf 828750301493461000) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 15772442787) (lf 3342687)) (node (node (lf 87046201075363972919787536) (lf 15704391786) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5436416069) (lf 7674737328758622568468) (lf 5436416069) (lf 5436416069)) (lf 7584194637) (lf 963856091224653852)))) (node (node (node (node (lf 548883) (lf 1106032) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 7822338316140471222316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 7674566195271317061658) (lf 120410282221763) (lf 120410282221763)) (lf 7584210993)) (node (node (lf 1155085) (lf 9060679776) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 8053850176) (lf 4228243499) (lf 4228243499)) (lf 114912791167120) (lf 3514795)) (node (node (lf 14161191059) (lf 7822338307344378200092) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 1053962167626055770) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 120410617757850) (lf 3522875)) (node (node (lf 51129505521691) (lf 112163608428616) (lf 51129505521691) (lf 51129505521691)) (node (lf 97926681079912863791333380) (lf 5903624713299868942348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 127008828350631) (lf 3285391))) (node (node (node (lf 1597587) (lf 94567329038380) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 1026915280557473836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082885) (lf 882806692772347936) (lf 114912724082885) (lf 114912724082885)) (lf 2023651)) (node (node (lf 385035) (lf 15301640216) (lf 385035) (lf 385035)) (node (lf 35737416605713) (lf 1035937873511891016) (lf 35737416605713) (lf 35737416605713)) (lf 1744981) (lf 3326223)) (node (node (lf 14295408773) (lf 8486529180390187106332) (lf 14295408773) (lf 14295408773)) (node (lf 102816283967642) (lf 666609718919331852) (lf 102816283967642) (lf 102816283967642)) (lf 53332690001999) (lf 3260743)) (node (node (lf 2214846487) (lf 119860995244116) (lf 2214846487) (lf 2214846487)) (node (lf 8412634141899923931268) (lf 7674521151578461880332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8121016393) (lf 3187075))) (node (node (node (lf 13221601413) (lf 9060483136) (lf 13221601413) (lf 13221601413)) (node (lf 102816082665643) (lf 954863183003811894) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989323) (lf 7305766433879904206896) (lf 6375989323) (lf 6375989323)) (lf 2023655)) (node (node (lf 1695879) (lf 126450683084824) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 8486529206778466173004) (lf 12282388643) (lf 12282388643)) (lf 14430134423) (lf 3391773)) (node (node (lf 963870385950048390) (lf 11543707692) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015911309471) (lf 828743704423596040) (lf 105015911309471) (lf 105015911309471)) (lf 1585320401323032608) (lf 3424597)) (node (node (lf 12819095703) (lf 15301640288) (lf 12819095703) (lf 12819095703)) (node (lf 7896134315035445444742) (lf 828744804740546580) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 131407411765419) (lf 94567060045848))) (node (node (node (lf 79791760533807327459983364) (lf 981901276059746388) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90673421238059478307602444) (lf 8634058113476532584506) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1712209) (lf 2023647)) (node (node (lf 11879456909) (lf 10469769244) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 1035944469373648980) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1753288) (lf 3244331)) (node (node (lf 120407194837147) (lf 125356808634426) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033746499) (lf 7674584199774221926408) (lf 5033746499) (lf 5033746499)) (lf 107598678076771388835266596) (lf 3490145)) (node (node (lf 88521290514576) (lf 7379517379178834346028) (lf 88521290514576) (lf 88521290514576)) (node (lf 114912455614661) (lf 828750302432985110) (lf 114912455614661) (lf 114912455614661)) (lf 7315497005) (lf 12483387450)))) (node (node (node (node (lf 1138821) (lf 1138808) (lf 1138821) (lf 1138821)) (node (lf 1315106069256880132) (lf 918828890037256236) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8043708269824413548682) (lf 7305649331493499338784) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 62129722499121)) (node (node (lf 95118293082253) (lf 128652189499498) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 128650914381888) (lf 7449600047) (lf 7449600047)) (lf 6107603027) (lf 3211529)) (node (node (lf 12013756563) (lf 918820093944234012) (lf 12013756563) (lf 12013756563)) (node (lf 33539064422427) (lf 128650914381920) (lf 33539064422427) (lf 33539064422427)) (lf 6241869901) (lf 3309887)) (node (node (lf 85837127663781805736280076) (lf 126457259802696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125907840311491) (lf 6493920523659648335884) (lf 125907840311491) (lf 125907840311491)) (lf 135805189808295) (lf 3482023))) (node (node (node (lf 872488965) (lf 963870384875814966) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 1053936878321745964) (lf 127005875298467) (lf 127005875298467)) (node (lf 114362968260804) (lf 7674701306558673305632) (lf 114362968260804) (lf 114362968260804)) (lf 1859763)) (node (node (lf 647215) (lf 963864884028997656) (lf 647215) (lf 647215)) (node (lf 11216124835161333678096) (lf 8043735291414593568844) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 12544308438262509764628) (lf 3227927)) (node (node (lf 47830836387863) (lf 100067101294636) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124061) (lf 747685507328426016) (lf 4094124061) (lf 4094124061)) (lf 12913153249393488019486) (lf 3195211)) (node (node (lf 4228112411) (lf 128657088397396) (lf 4228112411) (lf 4228112411)) (node (lf 56630687899719) (lf 6272613637970259607564) (lf 56630687899719) (lf 56630687899719)) (lf 8121098313) (lf 3416479))) (node (node (node (lf 1105927) (lf 9060679744) (lf 1105927) (lf 1105927)) (node (lf 129205167055019) (lf 8634040096878999814198) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449862223) (lf 7674737351848366751806) (lf 7449862223) (lf 7449862223)) (lf 16577781943)) (node (node (lf 7600842271574581133446) (lf 126451891093528) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416606373) (lf 8634112166567665778764) (lf 12416606373) (lf 12416606373)) (lf 14430036119) (lf 3244321)) (node (node (lf 13745439023113) (lf 116560447045686) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292319) (lf 6493929528659879837704) (lf 12819292319) (lf 12819292319)) (lf 15504023779) (lf 3359063)) (node (node (lf 53330676293663) (lf 983136) (lf 53330676293663) (lf 53330676293663)) (node (lf 8486466157489704943750) (lf 6272613642368306118676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 130857655943338) (lf 125353386082328))) (node (node (node (lf 900799099506311300) (lf 116557293158484) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390243469) (lf 1053944575440011322) (lf 97318390243469) (lf 97318390243469)) (lf 62127843418185) (lf 1827007)) (node (node (lf 14026940553) (lf 10469965852) (lf 14026940553) (lf 14026940553)) (node (lf 101717107859607) (lf 1053958868554301524) (lf 101717107859607) (lf 101717107859607)) (lf 52232909840411) (lf 3457325)) (node (node (lf 102815008776339) (lf 12483231802) (lf 102815008776339) (lf 102815008776339)) (node (lf 15235326147) (lf 7305676339897124077576) (lf 15235326147) (lf 15235326147)) (lf 125909249589412) (lf 3506533)) (node (node (lf 2617548835) (lf 7379535393577343860780) (lf 2617548835) (lf 2617548835)) (node (lf 114912455614601) (lf 855785094336987158) (lf 114912455614601) (lf 114912455614601)) (lf 13503521126143666995246) (lf 13691347020))))) (node (node (node (node (node (lf 155653) (lf 15301927012) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 1035922479140831276) (lf 12013838499) (lf 12013838499)) (node (lf 936859236700815496) (lf 7453367393773962166294) (lf 936859236700815496) (lf 936859236700815496)) (lf 16040943847)) (node (node (lf 221195) (lf 1035947770391609434) (lf 221195) (lf 221195)) (node (lf 96768634421388) (lf 981896874993221696) (lf 96768634421388) (lf 96768634421388)) (lf 101553901350691461298487312) (lf 135255903944894)) (node (node (lf 1204243) (lf 837755296893321244) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 117655798153302) (lf 135802505322663) (lf 135802505322663)) (lf 122610245066955) (lf 3309873)) (node (node (lf 8043618172539944263818) (lf 14630469696) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235375299) (lf 936849886690279432) (lf 15235375299) (lf 15235375299)) (lf 7449927719) (lf 3359083))) (node (node (node (lf 1204359) (lf 963864887317676076) (lf 1204359) (lf 1204359)) (node (lf 15369347237) (lf 8634058105779951190060) (lf 15369347237) (lf 15369347237)) (node (lf 1679437) (lf 7305658338692754096160) (lf 1679437) (lf 1679437)) (lf 974931)) (node (node (lf 7526974222789667537028) (lf 12214255640) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 8634040106774604464200) (lf 11745452199) (lf 11745452199)) (lf 14295916691) (lf 3178765)) (node (node (lf 46731190542357) (lf 954848890963263516) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178115550791936065562) (lf 1053967665184194660) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 6241820749) (lf 3506497)) (node (node (lf 720662262378037388) (lf 13690994764) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111478853765) (lf 7453151215494289850380) (lf 117111478853765) (lf 117111478853765)) (lf 1108016365720617126) (lf 3375481))) (node (node (node (lf 4630814725) (lf 100064618807350) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652230) (lf 900819987475267638) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114362968211596) (lf 7674755349754201849888) (lf 114362968211596) (lf 114362968211596)) (lf 958549)) (node (node (lf 1433745) (lf 102262634922008) (lf 1433745) (lf 1433745)) (node (lf 11879678096) (lf 963882477960216652) (lf 11879678096) (lf 11879678096)) (lf 117112082825364) (lf 3522841)) (node (node (lf 84023517546408279781031942) (lf 116559775957036) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244535) (lf 855780694075883568) (lf 35738356244535) (lf 35738356244535)) (lf 14967038159) (lf 3178833)) (node (node (lf 10805829787) (lf 14362280022) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821735768159698950) (lf 8781442889593360089100) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 61030076604459) (lf 3383707))) (node (node (node (lf 1122439) (lf 981894679258415176) (lf 1122439) (lf 1122439)) (node (lf 8633913990596238000266) (lf 8634112154473037873206) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 13893198023) (lf 1007675)) (node (node (lf 3288473609) (lf 100066027552796) (lf 3288473609) (lf 3288473609)) (node (lf 12349489300) (lf 112158240014412) (lf 12349489300) (lf 12349489300)) (lf 122609976533143) (lf 3211559)) (node (node (lf 1269787) (lf 126456051843126) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702560) (lf 7305604282303086018568) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 15504007363) (lf 3490139)) (node (node (lf 53330676293657) (lf 128658296356966) (lf 53330676293657) (lf 53330676293657)) (node (lf 5436416071) (lf 8191075026037589147668) (lf 5436416071) (lf 5436416071)) (lf 7315742797) (lf 819740903148535836)))) (node (node (node (node (lf 286731) (lf 15436177510) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 8633977040986658373676) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 8781587010278994346006) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16040911023)) (node (node (lf 1269899) (lf 125353386082400) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 119854284357696) (lf 4228259887) (lf 4228259887)) (lf 114912791199944) (lf 3318163)) (node (node (lf 10134659219) (lf 85769423683612) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 8486529214475047567450) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 122060489244874) (lf 3359035)) (node (node (lf 18143888236565) (lf 15704342592) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734412161093) (lf 7674737322161552801800) (lf 46734412161093) (lf 46734412161093)) (lf 65427854647335) (lf 3162479))) (node (node (node (lf 1335435) (lf 1053936879865249836) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 94566053838892) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 7674638256163890004000) (lf 44535388872717) (lf 44535388872717)) (lf 1007667)) (node (node (lf 385041) (lf 13690830872) (lf 385041) (lf 385041)) (node (lf 16040452263) (lf 1026930673720262728) (lf 16040452263) (lf 16040452263)) (lf 14698569923) (lf 3244303)) (node (node (lf 14295408787) (lf 1035913683048071196) (lf 14295408787) (lf 14295408787)) (node (lf 104466155454634) (lf 128650914431082) (lf 104466155454634) (lf 104466155454634)) (lf 53332690034775) (lf 3162439)) (node (node (lf 87971467526284) (lf 13691125836) (lf 87971467526284) (lf 87971467526284)) (node (lf 125907840311429) (lf 5903633720499123699724) (lf 125907840311429) (lf 125907840311429)) (lf 6913040457) (lf 3473785))) (node (node (node (lf 13221568645) (lf 116557292929088) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 8043699250522946633782) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 7674737338654227218470) (lf 6376005711) (lf 6376005711)) (lf 8121147447)) (node (node (lf 1695883) (lf 112158239719448) (lf 1695883) (lf 1695883)) (node (lf 1466531) (lf 1026932871938179148) (lf 1466531) (lf 1466531)) (lf 12618104422856248672278) (lf 3277083)) (node (node (lf 118209782210711) (lf 126455380754476) (lf 118209782210711) (lf 118209782210711)) (node (lf 96111964126363120197550110) (lf 7305541231908302716936) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1585320401457348688) (lf 3342673)) (node (node (lf 10671579287) (lf 128657491050586) (lf 10671579287) (lf 10671579287)) (node (lf 127008023060679) (lf 5682272796012252938260) (lf 127008023060679) (lf 127008023060679)) (lf 109412288167125515646877738) (lf 9060679691))) (node (node (node (lf 1122313) (lf 1053952273296474184) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 102262098100282) (lf 26941055131661) (lf 26941055131661)) (lf 16040714439) (lf 892989)) (node (node (lf 5436219409) (lf 112160655638556) (lf 5436219409) (lf 5436219409)) (node (lf 34638307680295) (lf 981901274516242516) (lf 34638307680295) (lf 34638307680295)) (lf 14363033800) (lf 3326247)) (node (node (lf 85232590957989897410068490) (lf 12482773050) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 7305631303900850290696) (lf 1597507) (lf 1597507)) (lf 8634112179769926238370) (lf 3375457)) (node (node (lf 88521290514576) (lf 15704457322) (lf 88521290514576) (lf 88521290514576)) (node (lf 44535120437257) (lf 7674755343157132083220) (lf 44535120437257) (lf 44535120437257)) (lf 7584194605) (lf 85771236016156)))) (node (node (node (node (lf 548899) (lf 917515) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 8043699245025388494892) (lf 1351717) (lf 1351717)) (node (lf 129206375243971) (lf 6494019610548032061466) (lf 129206375243971) (lf 129206375243971)) (lf 62129856716849)) (node (node (lf 42334217805837) (lf 126452897808486) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468971) (lf 1035953265466703936) (lf 7449468971) (lf 7449468971)) (lf 114912656949392) (lf 3547567)) (node (node (lf 10403111059) (lf 918820092333621276) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 119854821408858) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 999919527894007962) (lf 3162431)) (node (node (lf 15944730714125) (lf 116561655005256) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853827) (lf 6051198665889813790732) (lf 117111478853827) (lf 117111478853827)) (lf 135805726941383) (lf 3309935))) (node (node (node (lf 1597603) (lf 94567060668460) (lf 1597603) (lf 1597603)) (node (lf 10847144912192639614982) (lf 8634112148975479734316) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912724082829) (lf 891813892027105312) (lf 114912724082829) (lf 114912724082829)) (lf 2023635)) (node (node (lf 385031) (lf 15435874328) (lf 385031) (lf 385031)) (node (lf 62126769446957) (lf 1053952271484534856) (lf 62126769446957) (lf 62126769446957)) (lf 12544308438262509879364) (lf 3195157)) (node (node (lf 954848892909928580) (lf 1026906484464451612) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855786745484361882) (lf 720652914045222924) (lf 855786745484361882) (lf 855786745484361882)) (lf 53332690001951) (lf 3293511)) (node (node (lf 4228128799) (lf 14227865684) (lf 4228128799) (lf 4228128799)) (node (lf 8412670170696942895236) (lf 6272586616372495335436) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8121098341) (lf 3219847))) (node (node (node (lf 11074183301) (lf 126452897726528) (lf 11074183301) (lf 11074183301)) (node (lf 129204361732267) (lf 954863184077553718) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731147) (lf 7674737344151785357360) (lf 7449731147) (lf 7449731147)) (lf 2023639)) (node (node (lf 1433759) (lf 8053850136) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 8634103159368411021388) (lf 12282388627) (lf 12282388627)) (lf 14967038151) (lf 3440925)) (node (node (lf 963870386419851398) (lf 102266795671606) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819325111) (lf 7305577260705321746440) (lf 12819325111) (lf 12819325111)) (lf 1859683) (lf 3473749)) (node (node (lf 14966579351) (lf 15435874400) (lf 14966579351) (lf 14966579351)) (node (lf 8486430125394151096454) (lf 8191029990041315360788) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 129207851638955) (lf 109960223064088))) (node (node (node (lf 9740205138888510980100) (lf 116557293027412) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292645) (lf 8486529196882861523002) (lf 97318390292645) (lf 97318390292645)) (lf 53331750412361) (lf 2023615)) (node (node (lf 14026940557) (lf 125354795368476) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957927) (lf 116555749523540) (lf 101717107957927) (lf 101717107957927)) (lf 1736904) (lf 3260715)) (node (node (lf 102814874558611) (lf 126456320278586) (lf 102814874558611) (lf 102814874558611)) (node (lf 13356277955) (lf 828753600028393480) (lf 13356277955) (lf 13356277955)) (lf 125909316706469) (lf 3514795)) (node (node (lf 10805821584) (lf 819749697698054188) (lf 10805821584) (lf 10805821584)) (node (lf 13490512069) (lf 7305631311597431685142) (lf 13490512069) (lf 13490512069)) (lf 1957999) (lf 1105984)))) (node (node (node (node (lf 1204357) (lf 94567060209708) (lf 1204357) (lf 1204357)) (node (lf 11611185315) (lf 8634031084182186917932) (lf 11611185315) (lf 11611185315)) (node (lf 8634004080183119200394) (lf 7674584212968361459744) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7583965233)) (node (node (lf 112710479126669) (lf 128651921129578) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702699) (lf 8053981248) (lf 11879702699) (lf 11879702699)) (lf 6107619411) (lf 3227913)) (node (node (lf 14161240211) (lf 954848889352650780) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 8053981280) (lf 34638576050203) (lf 34638576050203)) (lf 6241869853) (lf 3350935)) (node (node (lf 85837127663780156267462668) (lf 128656283091016) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125908377182403) (lf 828743704692031500) (lf 125908377182403) (lf 125908377182403)) (lf 1108016365720846534) (lf 3359091))) (node (node (node (lf 1409359877) (lf 981884783385329718) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 1053936878858616876) (lf 127005875364007) (lf 127005875364007)) (node (lf 936861435992506508) (lf 7305793446681575456800) (lf 936861435992506508) (lf 936861435992506508)) (lf 1728691)) (node (node (lf 81605370723245044590002182) (lf 94565516541976) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318457409680) (lf 954875277631717452) (lf 97318457409680) (lf 97318457409680)) (lf 14295916741) (lf 3277079)) (node (node (lf 47832447000599) (lf 102266124582956) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362575917) (lf 792721503199559712) (lf 4362575917) (lf 4362575917)) (lf 12913148743045081579550) (lf 3260747)) (node (node (lf 6375596059) (lf 14227996756) (lf 6375596059) (lf 6375596059)) (node (lf 98530627489893313900199942) (lf 7305631306099873546252) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1621357445350457416) (lf 3441021))) (node (node (node (lf 73735) (lf 918844284475113544) (lf 73735) (lf 73735)) (node (lf 129205167022243) (lf 963870383332311094) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027448523) (lf 7674737355146901635140) (lf 14027448523) (lf 14027448523)) (lf 16577650871)) (node (node (lf 1187857) (lf 128650377510936) (lf 1187857) (lf 1187857)) (node (lf 12416606357) (lf 1035940071998275660) (lf 12416606357) (lf 12416606357)) (lf 122609976631495) (lf 3277089)) (node (node (lf 18143619768329) (lf 117659958689846) (lf 18143619768329) (lf 18143619768329)) (node (lf 860289795624386718) (lf 828744803935240200) (lf 860289795624386718) (lf 860289795624386718)) (lf 15772459235) (lf 3359067)) (node (node (lf 35736342732825) (lf 126459138850916) (lf 35736342732825) (lf 35736342732825)) (node (lf 1646665) (lf 6493974571253223391252) (lf 1646665) (lf 1646665)) (lf 129207784521898) (lf 126452897726488))) (node (node (node (lf 900799099506311300) (lf 116557293224020) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 792728653582860428) (lf 102262635364410) (lf 792728653582860428) (lf 792728653582860428)) (lf 62128917192781) (lf 16577847519)) (node (node (lf 11879587985) (lf 6862963500321660567580) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669479) (lf 1053958869091172436) (lf 135802102669479) (lf 135802102669479)) (lf 50033349713947) (lf 3522861)) (node (node (lf 120409073901723) (lf 13422362688) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624729795) (lf 7305703361494888349704) (lf 13624729795) (lf 13624729795)) (lf 125909249589412) (lf 3178857)) (node (node (lf 2885984291) (lf 837764096207568940) (lf 2885984291) (lf 2885984291)) (node (lf 13490512009) (lf 882806692101259286) (lf 13490512009) (lf 13490512009)) (lf 110620845065368920025317422) (lf 14228185172))))) (node (node (node (node (node (lf 286725) (lf 15301959780) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 94565516705836) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 7674728322658879438870) (lf 1663051) (lf 1663051)) (lf 16040943823)) (node (node (lf 352267) (lf 1053962168632688730) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 112157702848576) (lf 1433647) (lf 1433647)) (lf 101553901350691461298454544) (lf 3187075)) (node (node (lf 1543675923) (lf 837755300114546716) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322647) (lf 1053962166686449754) (lf 135802505322647) (lf 135802505322647)) (lf 122610245066907) (lf 3326257)) (node (node (lf 8043618171440365453450) (lf 786496) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8338874188302428700867) (lf 999900281473581064) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 6912794663) (lf 3391851))) (node (node (node (lf 1335431) (lf 981879285827190828) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 981879284283686956) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 7674593220167616217120) (lf 44535388921925) (lf 44535388921925)) (lf 974899)) (node (node (lf 7527046280383705464964) (lf 12482723864) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 109958679756872) (lf 12819226795) (lf 12819226795)) (lf 14698602707) (lf 3244301)) (node (node (lf 10182728842672787832836) (lf 8412697168098940895260) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015911276715) (lf 125352379547748) (lf 105015911276715) (lf 105015911276715)) (lf 6241820701) (lf 3522881)) (node (node (lf 87971467575444) (lf 125358016593996) (lf 87971467575444) (lf 87971467575444)) (node (lf 125907571875973) (lf 7674512144379207122956) (lf 125907571875973) (lf 125907571875973)) (lf 9076870067985174806694) (lf 3408249))) (node (node (node (lf 9463472261) (lf 900822189384204346) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 8633977046484216512566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 8781559994178788212768) (lf 1695823) (lf 1695823)) (lf 2023543)) (node (node (lf 1695889) (lf 7516717080) (lf 1695889) (lf 1695889)) (node (lf 3959873587) (lf 981896875395989580) (lf 3959873587) (lf 3959873587)) (lf 1761367) (lf 3162395)) (node (node (lf 100615985488019) (lf 119858310889516) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356244511) (lf 909823889604427824) (lf 35738356244511) (lf 35738356244511)) (lf 14967038111) (lf 3211601)) (node (node (lf 10805829783) (lf 14630518874) (lf 10805829783) (lf 10805829783)) (node (lf 118210990497987) (lf 7674701295563557027852) (lf 118210990497987) (lf 118210990497987)) (lf 109412288176133265261609034) (lf 1105931))) (node (node (node (lf 1237127) (lf 1026930675263766600) (lf 1237127) (lf 1237127)) (node (lf 8633913991695749628042) (lf 1053942375879884854) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14966972619) (lf 1007725)) (node (node (lf 5435957257) (lf 102265050841116) (lf 5435957257) (lf 5435957257)) (node (lf 11946721428) (lf 963886876006727764) (lf 11946721428) (lf 11946721428)) (lf 135804116066455) (lf 3227943)) (node (node (lf 50031738724379) (lf 128655075131446) (lf 50031738724379) (lf 50031738724379)) (node (lf 11806208975238779502624) (lf 6125039683181291503624) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 15504007331) (lf 3277151)) (node (node (lf 87045020344130017658339344) (lf 15435956326) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 44535120453641) (lf 8781442893991406600212) (lf 44535120453641) (lf 44535120453641)) (lf 7315742765) (lf 900805696441352220)))) (node (node (node (node (lf 548875) (lf 15704612970) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 900814490990870572) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 6272613645666841002010) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1076488969238724782)) (node (node (lf 1400971) (lf 126452897726560) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 119854821228608) (lf 7449485359) (lf 7449485359)) (lf 941365585509941392) (lf 3350935)) (node (node (lf 10403094675) (lf 85769960554524) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 1026940569324912730) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 122060489244826) (lf 3391803)) (node (node (lf 18143888236557) (lf 917568) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 5534689831825006821388) (lf 55531042086981) (lf 55531042086981)) (lf 131407143526599) (lf 3244399))) (node (node (node (lf 1597579) (lf 1053936880133685292) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 8486529189186280128556) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114947140) (lf 8781442900588476366880) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 679987)) (node (node (lf 647185) (lf 14630469656) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 1026930674257133640) (lf 16040583343) (lf 16040583343)) (lf 14698569875) (lf 3260687)) (node (node (lf 10537312389) (lf 85769423945756) (lf 10537312389) (lf 10537312389)) (node (lf 104466155454618) (lf 720650715424620552) (lf 104466155454618) (lf 104466155454618)) (lf 53332690034767) (lf 3211591)) (node (node (lf 1302559) (lf 13691191372) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 7231799293808627335180) (lf 125908377182341) (lf 125908377182341)) (lf 8121098343) (lf 3506553))) (node (node (node (lf 10000375941) (lf 117656804573248) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 918834385984782390) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 7305703380186586021930) (lf 7449747535) (lf 7449747535)) (lf 7986798647)) (node (node (lf 1302663) (lf 119854284357656) (lf 1302663) (lf 1302663)) (node (lf 1466515) (lf 112157703012428) (lf 1466515) (lf 1466515)) (lf 12618104419007622332438) (lf 3293467)) (node (node (lf 819742003734659206) (lf 128654404042796) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732417495893667069982) (lf 5903624711100845686792) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1585320401457348640) (lf 3375445)) (node (node (lf 12819095707) (lf 14630649946) (lf 12819095707) (lf 12819095707)) (node (lf 127008023044291) (lf 5903633724897170210836) (lf 127008023044291) (lf 127008023044291)) (lf 131407411962059) (lf 85770966892568))) (node (node (node (lf 40133852209157) (lf 109960223457352) (lf 40133852209157) (lf 40133852209157)) (node (lf 90673421238059478307651620) (lf 102262634971194) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 16040845519) (lf 761917)) (node (node (lf 9731940489) (lf 116558702215196) (lf 9731940489) (lf 9731940489)) (node (lf 34638307581975) (lf 981901275053113428) (lf 34638307581975) (lf 34638307581975)) (lf 1753300) (lf 3162411)) (node (node (lf 87421711769747) (lf 109963645616186) (lf 87421711769747) (lf 87421711769747)) (node (lf 4765294659) (lf 7674566185375712411656) (lf 4765294659) (lf 4765294659)) (lf 1876069) (lf 3408225)) (node (node (lf 88521290514576) (lf 983152) (lf 88521290514576) (lf 88521290514576)) (node (lf 4899512329) (lf 6125039690877872898070) (lf 4899512329) (lf 4899512329)) (lf 7315693645) (lf 11543863340)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138800) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315075282931302404) (lf 8633995055385167888428) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 129207314784459) (lf 7674737332057157451802) (lf 129207314784459) (lf 129207314784459)) (lf 7584194641)) (node (node (lf 80999653353768227677749252) (lf 126452897874022) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 125351842578496) (lf 4228243495) (lf 4228243495)) (lf 1728595) (lf 3383707)) (node (node (lf 12013723795) (lf 8412634117704157593628) (lf 12013723795) (lf 12013723795)) (node (lf 1515702) (lf 125351842578528) (lf 1515702) (lf 1515702)) (lf 6510321755) (lf 3244351)) (node (node (lf 18143888187405) (lf 119860189937736) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571876035) (lf 6124985642184786214924) (lf 125907571876035) (lf 125907571876035)) (lf 135805726941351) (lf 3342703))) (node (node (node (lf 7158066364012550996100) (lf 900819990092513334) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 1035922479812231212) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 112713566560397) (lf 999900283084193824) (lf 112713566560397) (lf 112713566560397)) (lf 2023603)) (node (node (lf 385055) (lf 917528) (lf 385055) (lf 385055)) (node (lf 11215908654132681342992) (lf 1053952272021405768) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 12544308438262509879316) (lf 3162391)) (node (node (lf 1237015) (lf 1053928082228723740) (lf 1237015) (lf 1237015)) (node (lf 4362575931) (lf 720652914447876108) (lf 4362575931) (lf 4362575931)) (lf 105784551419033653416149022) (lf 3342663)) (node (node (lf 6375612447) (lf 125358553464916) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172895966150788) (lf 7305604284502109274124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7584129097) (lf 3375485))) (node (node (node (lf 13221666949) (lf 128651921014848) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431523) (lf 8412679167994082541622) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 7674755358550294872112) (lf 6375989319) (lf 6375989319)) (lf 2023607)) (node (node (lf 1695903) (lf 1053967664244621336) (lf 1695903) (lf 1695903)) (node (lf 12550824099) (lf 1026932872743518284) (lf 12550824099) (lf 12550824099)) (lf 14967038103) (lf 3490077)) (node (node (lf 7896026205551422750854) (lf 109963377180726) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819325103) (lf 7674512142180183867400) (lf 12819325103) (lf 12819325103)) (lf 7181475939) (lf 3490133)) (node (node (lf 14966841503) (lf 15704342624) (lf 14966841503) (lf 14966841503)) (node (lf 8486466154191170060422) (lf 6272586620770541846548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 130857656139978) (lf 112159246352408))) (node (node (node (lf 9740205143287027277830) (lf 1035944471588290644) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318390292621) (lf 1026922977138868282) (lf 97318390292621) (lf 97318390292621)) (lf 62127843434569) (lf 1958111)) (node (node (lf 10805715081) (lf 126454307012636) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091751) (lf 116556286394452) (lf 105015777091751) (lf 105015777091751)) (lf 1794139) (lf 3309867)) (node (node (lf 120407060603027) (lf 128655343566906) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 7231871349203642138632) (lf 13624713411) (lf 13624713411)) (lf 15369781444) (lf 3391845)) (node (node (lf 10805805200) (lf 819749698234925100) (lf 10805805200) (lf 10805805200)) (node (lf 110514274869385) (lf 8191075027137100775446) (lf 110514274869385) (lf 110514274869385)) (lf 62129856929895) (lf 13422878792)))) (node (node (node (node (lf 1335429) (lf 900814492534374444) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 954857686519414828) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634058124478226456714) (lf 6494001599448057430048) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 13577312605488510795824)) (node (node (lf 112710479093893) (lf 10469212184) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702695) (lf 7822338331533634011208) (lf 11879702695) (lf 11879702695)) (lf 14430150867) (lf 3260681)) (node (node (lf 7748434236364146507923) (lf 8412670146501176623132) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 1035953266137808996) (lf 32439015923739) (lf 32439015923739)) (lf 6510321749) (lf 3375425)) (node (node (lf 85837127663781805736230924) (lf 13422690376) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117111747322053) (lf 7010429357724455305228) (lf 117111747322053) (lf 117111747322053)) (lf 1108016365720846502) (lf 3391859))) (node (node (node (lf 2483101701) (lf 1035927978913873974) (lf 2483101701) (lf 2483101701)) (node (lf 819750800901554310) (lf 94566053969964) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 936861435992506508) (lf 7674728328156437577760) (lf 936861435992506508) (lf 936861435992506508)) (lf 135255098540210)) (node (node (lf 1187979) (lf 94566053412888) (lf 1187979) (lf 1187979)) (node (lf 11879694508) (lf 8634031101774372962380) (lf 11879694508) (lf 11879694508)) (lf 14295916693) (lf 3293463)) (node (node (lf 84022336846697872777953286) (lf 11543248940) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362575901) (lf 891800695404544032) (lf 4362575901) (lf 4362575901)) (lf 122610245099727) (lf 3342667)) (node (node (lf 4228112407) (lf 14228062292) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 7674566187574735667212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1621361844068073544) (lf 3473789))) (node (node (node (lf 188423) (lf 954873081225707592) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 8412697182392592056374) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 14027448519) (lf 206716307161204)) (node (node (lf 1140957193) (lf 128650914381848) (lf 1140957193) (lf 1140957193)) (node (lf 12013838485) (lf 1035940072535146572) (lf 12013838485) (lf 12013838485)) (lf 122609976631447) (lf 3178789)) (node (node (lf 18143619751945) (lf 119858981978166) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356162593) (lf 7305586267904576503816) (lf 35738356162593) (lf 35738356162593)) (lf 15369789635) (lf 3391835)) (node (node (lf 53328528777241) (lf 128658162139236) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120453701) (lf 828750302298767380) (lf 44535120453701) (lf 44535120453701)) (lf 1071985919098699946) (lf 9060679704))) (node (node (node (lf 109960357789828) (lf 117656804786262) (lf 109960357789828) (lf 109960357789828)) (node (lf 96768634470564) (lf 109957605818432) (lf 96768634470564) (lf 96768634470564)) (lf 62128917192777) (lf 16577847487)) (node (node (lf 14027071633) (lf 774704902110019612) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841255) (lf 116556286525524) (lf 105015642841255) (lf 105015642841255)) (lf 104576584825608357357961290) (lf 3178801)) (node (node (lf 120409073868947) (lf 13690830912) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 855785093397463048) (lf 14161600707) (lf 14161600707)) (lf 15369535652) (lf 3228009)) (node (node (lf 2886000675) (lf 837764096744439852) (lf 2886000675) (lf 2886000675)) (node (lf 14027399365) (lf 891813891356016662) (lf 14027399365) (lf 14027399365)) (lf 13503521126143666798638) (lf 14362402902))))) (node (node (node (node (node (lf 548869) (lf 15436144742) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 94566053576748) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 7674737329858134196246) (lf 58829979623499) (lf 58829979623499)) (lf 16040943791)) (node (node (lf 614411) (lf 119856096477274) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 112158239719488) (lf 3288719403) (lf 3288719403)) (lf 114912858317001) (lf 3227907)) (node (node (lf 1812111379) (lf 837755300651417628) (lf 1812111379) (lf 1812111379)) (node (lf 135801968320663) (lf 119854284406874) (lf 135801968320663) (lf 135801968320663)) (lf 122610245001371) (lf 3359031)) (node (node (lf 8043618172539877081226) (lf 15301640256) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1613893) (lf 7305793433487435923464) (lf 1613893) (lf 1613893)) (lf 56631493189671) (lf 3441003))) (node (node (node (lf 1597575) (lf 94567060471852) (lf 1597575) (lf 1597575)) (node (lf 15369281669) (lf 981879284820557868) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921869) (lf 7305676353091263610912) (lf 44535388921869) (lf 44535388921869)) (lf 1007715)) (node (node (lf 7527046286980775231620) (lf 524312) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 8486529204579442917448) (lf 16040452267) (lf 16040452267)) (lf 14430134467) (lf 3162383)) (node (node (lf 83418980732527781374738436) (lf 981870488190664732) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015911276699) (lf 1053968764158951526) (lf 105015911276699) (lf 105015911276699)) (lf 6241755165) (lf 3547567)) (node (node (lf 87971467575436) (lf 126457528238156) (lf 87971467575436) (lf 87971467575436)) (node (lf 125908377247941) (lf 8191020978444014092300) (lf 125908377247941) (lf 125908377247941)) (lf 7584145509) (lf 3424633))) (node (node (node (lf 10000343173) (lf 1053944576715079738) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 900819988549009462) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 8781587015776552484896) (lf 5436465227) (lf 5436465227)) (lf 8121147495)) (node (node (lf 1302667) (lf 8053587992) (lf 1302667) (lf 1302667)) (node (lf 1499315) (lf 8486484170782192386124) (lf 1499315) (lf 1499315)) (lf 52232641470535) (lf 3195163)) (node (node (lf 118208171532435) (lf 11543511084) (lf 118208171532435) (lf 118208171532435)) (node (lf 35738356211759) (lf 5460866824533992112136) (lf 35738356211759) (lf 35738356211759)) (lf 1004422578034032798) (lf 3244369)) (node (node (lf 12819112095) (lf 125358956118106) (lf 12819112095) (lf 12819112095)) (node (lf 127007083520195) (lf 7674737324360576057356) (lf 127007083520195) (lf 127007083520195)) (lf 109412288176133265261609002) (lf 116557292929035))) (node (node (node (lf 1368199) (lf 1035937874518523976) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 100063612108854) (lf 1417261) (lf 1417261)) (lf 16040714443) (lf 1007709)) (node (node (lf 3288604689) (lf 10469507100) (lf 3288604689) (lf 3288604689)) (node (lf 12349374612) (lf 981901273442500692) (lf 12349374612) (lf 12349374612)) (lf 9076798001593970114710) (lf 3260711)) (node (node (lf 85231410240267290920763402) (lf 12214730806) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441187619047604256) (lf 6493974564656153624584) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 15772442819) (lf 3318163)) (node (node (lf 87046200935750735069642768) (lf 15436021862) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4899528713) (lf 7674728321559367811092) (lf 4899528713) (lf 4899528713)) (lf 7584194661) (lf 900805696709787676)))) (node (node (node (node (lf 286739) (lf 917511) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 900814491527741484) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 7305631313796454940698) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7584211025)) (node (node (lf 1663115) (lf 9060614240) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 7516979264) (lf 3154468903) (lf 3154468903)) (lf 114912791199888) (lf 3482023)) (node (node (lf 12013707411) (lf 8633977032190565351452) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 1053962167089184858) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 122060489179290) (lf 3506491)) (node (node (lf 33537319477275) (lf 983104) (lf 33537319477275) (lf 33537319477275)) (node (lf 55531042021381) (lf 5682263784414951669772) (lf 55531042021381) (lf 55531042021381)) (lf 131407143526567) (lf 3260783))) (node (node (node (lf 1335443) (lf 94567060602924) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 8634103141776224976940) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100344827939109294114897932) (lf 855785095008075808) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 111830139851395718072385586)) (node (node (lf 253963) (lf 786456) (lf 253963) (lf 253963)) (node (lf 1450033) (lf 1035937872975020104) (lf 1450033) (lf 1450033)) (lf 8043744303020015894674) (lf 3293455)) (node (node (lf 14295474325) (lf 85769960816668) (lf 14295474325) (lf 14295474325)) (node (lf 104466155389082) (lf 666609718516678668) (lf 104466155389082) (lf 104466155389082)) (lf 53332690034719) (lf 3227975)) (node (node (lf 2214846491) (lf 117661971955796) (lf 2214846491) (lf 2214846491)) (node (lf 7822338331541218279556) (lf 7453160222693544607756) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7584145481) (lf 3539321))) (node (node (node (lf 11074117765) (lf 119855827861568) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 918834387058524214) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 7674737340853250474026) (lf 5302214727) (lf 5302214727)) (lf 7986667575)) (node (node (lf 1433735) (lf 119854821228568) (lf 1433735) (lf 1433735)) (node (lf 12550856883) (lf 112158239883340) (lf 12550856883) (lf 12550856883)) (lf 14430134471) (lf 3326235)) (node (node (lf 963857191810515078) (lf 11543642156) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11732412989545260630046) (lf 6493920521460625080328) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1585320401457250336) (lf 3391829)) (node (node (lf 14966579355) (lf 14630715482) (lf 14966579355) (lf 14966579355)) (node (lf 127008023109831) (lf 6493929535256949604372) (lf 127008023109831) (lf 127008023109831)) (lf 131407411962027) (lf 1105944))) (node (node (node (lf 9739988966106397196292) (lf 981896878013235276) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90673421238057828838834188) (lf 900822186498523194) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 8781650092566125297862) (lf 14020074998952721350716)) (node (node (lf 10805715085) (lf 119857237147676) (lf 10805715085) (lf 10805715085)) (node (lf 65425170161703) (lf 1026937269984690260) (lf 65425170161703) (lf 65425170161703)) (lf 14363033800) (lf 3195179)) (node (node (lf 102815008792731) (lf 116560715481146) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033730115) (lf 8191075019440519381000) (lf 5033730115) (lf 5033730115)) (lf 6778560549) (lf 3440993)) (node (node (lf 10805821596) (lf 819749694476828716) (lf 10805821596) (lf 10805821596)) (node (lf 5436416009) (lf 6493974572352735019030) (lf 5436416009) (lf 5436416009)) (lf 7315693613) (lf 12214255627)))) (node (node (node (node (lf 1106053) (lf 1106040) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 918828889500385324) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314768067) (lf 6125057710773940551712) (lf 129207314768067) (lf 129207314768067)) (lf 7584194609)) (node (node (lf 81000833945388945089052676) (lf 128651921064042) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 128650377510976) (lf 7449468967) (lf 7449468967)) (lf 5839167571) (lf 3178761)) (node (node (lf 14161207443) (lf 918820093407363100) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 128650377511008) (lf 1531963) (lf 1531963)) (lf 6241869909) (lf 3277119)) (node (node (lf 85837127663781805736280084) (lf 125357748158536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111747289283) (lf 6272559594774731063308) (lf 117111747289283) (lf 117111747289283)) (lf 131407143297191) (lf 3457393))) (node (node (node (lf 1089541) (lf 954863185621057590) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 1035922480349102124) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 7305766425083811184672) (lf 114912724033677) (lf 114912724033677)) (lf 1859795)) (node (node (lf 647199) (lf 983064) (lf 647199) (lf 647199)) (node (lf 11216124826914795126800) (lf 109959216758856) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 12544308434414017740820) (lf 3211543)) (node (node (lf 30238650343447) (lf 85769960947740) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124077) (lf 720658412006014998) (lf 4094124077) (lf 4094124077)) (lf 12913153249393756454942) (lf 3162443)) (node (node (lf 2080595991) (lf 126458065109076) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 6125039685380314759180) (lf 1630279) (lf 1630279)) (lf 8121000009) (lf 3391869))) (node (node (node (lf 13221798021) (lf 9060614208) (lf 13221798021) (lf 13221798021)) (node (lf 129205167038635) (lf 8486466144289054965814) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731143) (lf 936857586492899398) (lf 7449731143) (lf 7449731143)) (lf 16577781975)) (node (node (lf 1695919) (lf 125351842578456) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 1026932873280389196) (lf 12550824083) (lf 12550824083)) (lf 16577650887) (lf 3178785)) (node (node (lf 18143619768341) (lf 112162400469046) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819325087) (lf 8191020976244990836744) (lf 12819325087) (lf 12819325087)) (lf 7181492323) (lf 3539285)) (node (node (lf 1318945) (lf 917600) (lf 1318945) (lf 1318945)) (node (lf 8486466157489772093574) (lf 6125039689778361270292) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 130857656139946) (lf 9060483096))) (node (node (node (lf 79174032212100) (lf 1035944471856726100) (lf 79174032212100) (lf 79174032212100)) (node (lf 95119232770189) (lf 1053944574903140410) (lf 95119232770189) (lf 95119232770189)) (lf 53331750395977) (lf 1958079)) (node (node (lf 11879456905) (lf 10469900316) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091735) (lf 1026937271326900308) (lf 105015777091735) (lf 105015777091735)) (lf 51133398212635) (lf 3375405)) (node (node (lf 120409073885339) (lf 12483166266) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161584323) (lf 7305658325498614562824) (lf 14161584323) (lf 14161584323)) (lf 15369781412) (lf 3457381)) (node (node (lf 1335331) (lf 837764092986343468) (lf 1335331) (lf 1335331)) (node (lf 14027399367) (lf 828753600967917590) (lf 14027399367) (lf 14027399367)) (lf 62129856929871) (lf 13422911560)))) (node (node (node (node (lf 1597573) (lf 900814492802809900) (lf 1597573) (lf 1597573)) (node (lf 15369281699) (lf 963864885774172204) (lf 15369281699) (lf 15369281699)) (node (lf 8634058123378647646346) (lf 828753601639006240) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1007735)) (node (node (lf 112711552966797) (lf 1035913683047514136) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 918844281589432392) (lf 12819243183) (lf 12819243183)) (lf 14698586323) (lf 3293449)) (node (node (lf 1220629) (lf 8486457122796149047324) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 1035953266674679908) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6510321741) (lf 3408193)) (node (node (lf 88521223397517) (lf 13422755912) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840344261) (lf 7231790286609372577804) (lf 125907840344261) (lf 125907840344261)) (lf 1071983720075411622) (lf 3424627))) (node (node (node (lf 4630585349) (lf 1053942377423388726) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 8633913996089433210934) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114362968260748) (lf 8781532972581023940640) (lf 114362968260748) (lf 114362968260748)) (lf 991349)) (node (node (lf 1187975) (lf 100063074762776) (lf 1187975) (lf 1187975)) (node (lf 97318457409680) (lf 954875278705459276) (lf 97318457409680) (lf 97318457409680)) (lf 117112149942421) (lf 3326231)) (node (node (lf 84023517438318590189256710) (lf 109962706092076) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094009373) (lf 936836691678330912) (lf 4094009373) (lf 4094009373)) (lf 14967070935) (lf 3457357)) (node (node (lf 6375596055) (lf 125358687682646) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821732469624815622) (lf 7453250294686092181516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1925227) (lf 3506557))) (node (node (node (lf 319495) (lf 963880280480464968) (lf 319495) (lf 319495)) (node (lf 8633859947400709554314) (lf 100063075106870) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14966989007) (lf 1007723)) (node (node (lf 2214731789) (lf 8053981208) (lf 2214731789) (lf 2214731789)) (node (lf 12416491669) (lf 1053954470507790412) (lf 12416491669) (lf 12416491669)) (lf 118211661586583) (lf 3195173)) (node (node (lf 1261025489527685140) (lf 12214599734) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 35738221944865) (lf 7674521149379438624776) (lf 35738221944865) (lf 35738221944865)) (lf 15369789603) (lf 3440987)) (node (node (lf 53328528777233) (lf 15301738596) (lf 53328528777233) (lf 53328528777233)) (node (lf 4899528773) (lf 7305631310497920057364) (lf 4899528773) (lf 4899528773)) (lf 7584194667) (lf 10470088732))) (node (node (node (lf 109960827576454) (lf 117656804851798) (lf 109960827576454) (lf 109960827576454)) (node (lf 96768634470540) (lf 1053952271081603136) (lf 96768634470540) (lf 96768634470540)) (lf 101553310987325458780586000) (lf 16577716415)) (node (node (lf 14027202705) (lf 774704905868115996) (lf 14027202705) (lf 14027202705)) (node (lf 100617327796375) (lf 8486529212276024311894) (lf 100617327796375) (lf 100617327796375)) (lf 104576584825608357357961242) (lf 3211569)) (node (node (lf 6862900449933387776138) (lf 14227767360) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235342531) (lf 882806691161735176) (lf 15235342531) (lf 15235342531)) (lf 1892455) (lf 3309929)) (node (node (lf 11208532131) (lf 900814488306450476) (lf 11208532131) (lf 11208532131)) (node (lf 13490495625) (lf 999900282413105174) (lf 13490495625) (lf 13490495625)) (lf 13503521126143398363182) (lf 14630871130))))))
set_option maxRecDepth 524288 in
private def p26720 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x73c6a54d8187f6166a6bfc067038a0be40a64c83838a03623cdc1ff04511bbe377824e8d5b023464144fb80c6012403d44f789f613dc3cd40bb8d5a02ea650c049194135f607f845d01b1352e07f86b988be0362355c05b0176016c35587a10d72352c09e4d7b8c2612026bcc0851a4535de39586969aeb016c043868d1ab135ce363872c9ae30dc46a64d039a0602ea6b7c28f19c935b6293879a9ad703fc6b34d698e5a1ce63d987389acf023414d80d8883b023c20e46a780b602ec35387b10d2e01cc0028ce69a1302ec684813e8e5f02ec35386ab0f621e8434b872f00e2001c1dd4421811e10826b2c067053a03626b0c1b9010635826b1c2ed19e135860848d5f85da348a6aec56d04511bc634d86f09a93038c2278d489ab3111c02d83711ab1356e02d8d5987ca0ef26aacd550175355e3a184809aab1aac34d80728d631ac405d4d5385be0c326a8c4c109e5353e02d815b027d35362e1840e9a970ba411e4d4987ce1a2602d86889a8f0e642bd4d1582b634526a2c6a70175339e67382308f3b04bc261462f8f721e743174d4380b600f40374d418d361c0269fc15b01c20a246784d3d86ba0ae269dc549090934e606080d3058133c602d8d0f0ece1ba4117800f000a33c2687c05b0d3e1af46874d039a0608d238bc7910e2d34de13382ba8deb1d9c37a4cf780ca074c26a814e8e6b1c6c39a46cd8ece1b32354c6a901751ace18d80bb19ee059a092c6b30249349e698836883cb349c0f24cff83fe33fa125c31b049534d628a849b0a5613fa3aec0670eb934ce042824a8e1b1ee43864d1580b603840d881e5027a342c36c4279811203c413c8d149a631e9c390468b8d161d2a697c29d04791e5e33787a50f721eda03bc0c1019a01da32ec63f0932145c32e46918d221d523aec29d0f2d124e249854c8e3b1ee43ae470b8e161f0c38e47a78f521e9a357c6af01751d3e3dc874e8d2b0d8434a870a8d671acc3d986989a5b118406c4cf580ca074417b814c8ddf02ec67a86ee8ddb1ec43764d2b83fa162411b4d298f421b92693c6d90d371e8434d4d1d80be3472692c15b03c9348e02e80bb1a12050a690c7c30e15347e07e81f28dff1bbc37f82b69a3b00ec0374c8599c60ada3cdc62f0cde32143cd4d15809e0282683c7b30ddd340e68386e48dc3017c68a468d8e6a1a2e05d868d0d611a1637086e90d0a1a2c34b87331a05346e35580ba8d1302ec35386ab0d0a1a2434b872f1a07340c0394d198f421cba68bc6e90ece1cca68ac1fd0461344e1b884c9078534464f4824912ed343e037800302791bfe3d986fe80ef011c03b4d0d811e116c06c4d059a0a02ea685c7a10d71342635c8d078f421aaa682c6ad196204f2381c68b0e05340e00383bc8d6b1ec435a4d0180ba00f4070815b19c301bc05d8ce10d2d33fe154806705ea08f2365c7910d9533b667686e099fb06dc09e4cfb8f621b82363c7b30d8d1cae3d8872a99f302ec67bc6c719eb1ecc35441838116060a679c10b02991aee35d87910dcd33c609e806f19df1ad4676c7b10d2d33ae3d986b2994f023c6534ce98d161ba23c2c7b90f09339e37480bb0d161aba672c1fd045d338e05d86fd19c31ec4353479783fe08f203ec06300f91c2603382a903fe08fa347c68f0f2d061e04581868d271a4c3844cdf8412082c31e465d896a1d5432e86918d221eb266ec52103ba153238ec71d06c5336e04d8442832f05940cb4cd9858e0b8a66bccab00691a5634a871c99ab0804027822899a71c74383c7c30e0d334631f865c85e304ec178479f8f3e18ba369c6d30ea31ea43a846c18d221b02387c7630ee61c3a3a6c74d0eb71f0c3ad47598f861d622b5c02f006215aa667c20f054e097a666c64f0276132a665c2a504b93326151825e998f0e9c21c4cc58a96124e3d387a90edd122e24580c50925330e32184970965330600d8031075d080e1018201066132fe1968331011a0804152825e997b138c26d811c992f018c07b807695bb0dec64b4ad7811e118c1bd842095a32b4456b85a70b662b7256bcae30b522b6a568cad715aa16b45684cbb856e32e637087b10df91c4e3d88712996f031406a81ec996b01a41e9865707a132ce3988cb18f221aea657c2c905c132b606580d1006932ae10182050c7932a6034846307a1329e2328420994b11b406c44af822212ba651c1c90a8d328607a8c9f80c601da03cc0f500c60ffc03c41f5821604ca0f7c1f5018207ba64ec45f0921326e03180f700f5326639587b10e85325e04784630831324604783751921325622e806907e20dcc1e94c9380c611741fc83d2992310c422d8418991f11741fc83d0991b129c254863b19120b82645c66f06c21edc3dc871e9913089c10f8034990f146433084070bc613f4337875b190b1f0c3da4c83854e0982640c20704b931fe33085e3080e17223bac7b90ee931f633085190be209b433786f90f321ef263dc6610a32101c2804c798b2e318a63bc51509fd31d631f86490cb931ce08d818098e318dc31985a10b360aac11e4c6f8c7e31b6325865c920b31b419a833d120931b6485833914d531ae544833b143931a625084a3006931966328c678bca27a2632c223129d0c7e33182c506860cd418f4c63840e0a8c1224c618a2a1984295849b09f9317e2f4851f0859317615985eb04d9) (q (ReplayFast.packedGroup 6 0xb241724e41874e130a2e4c5e50f6a1e0c2e44e3f8cb6139a71ec65b061938ee1d3857a9c73156c2ea4e37882a142a71ac6d50f7938ce3b6854a9c6305dc2864e2f8abe00d2716c75f0ea31d4425a47458e521d12715c76d0ede1d3c714c7a7096a188c6684e278abe157401a4e138a42384a712c7830f69388e25a84b3023e0e1c0d5844303ae11c42a84e21893e142a704c5171c1134c669883629c3f04bc1724e1d84ae175a70dc66f0c3e33423b0c73f0ec13866164832a9c2f1e9c3c34e158cfe0cb2709c08301020cf4708c1e10331383e69a875f1c1b1e9c6684e0b8aaa172a704c4990a01381e32986829c0b017c3998d1919d2346c00582309c07021c22987729c030dcc1f983d09bff0c6c1a74dfd81fa07c26fdc37107ce37e61de8d779aee01ca6fbc4690386136c28285468f67072407e86b881bf017426487b71966050a020c04100ba037c6fb87b30d6a1a8a6fbc19501290d2e145835d069537d601f80e307da01ca6f9c5610ba937c6145835d0d5e1ba41a54def9aee01c26f6c1131b1114f629e8deb894a142a6f4c1cb022605fa639c50518e5379e30785810bf537960e5814c9bc706f4176813c9bc308a416582e29b5f0dcc2718dae8dff09a40fd86fe9a3b15a468e4ddf85420b026eec58d0b2618f26edc08903513766200807e86ff0dfc1be863c9baf1cd41dd46b3810a0a4435946ef810a0a4418d86ee9bab33b411845398eca14e26e9c52b03cd3746676822e9a2f345c1194dcf858e0b826e6c46907b1372e1b984d91b51372603281d101b1371e00d8c9e9b8b156c2ba4c8380ca320a6e1c4f502d5370618d81b902cd36fe14f81d51a9532960ea8ca49b7b04cc08782e09b7715842ed4d8d83a201946c64db9829e00c41e84db78462004c1de4db58512160c30885fa994b0ab46524db38ab6176a68bcd17078136c667581269b5f11a41e84dad87fe01f26d5c3ef00e536a622e83d09b4b1dcc35886970e6a36926d3ccab045136960398da3800e0eea65dc2890b06184465d82309b4313240a14d578ee6355a6cfc4d502a536761b983d89b370b241984d99898a15fc1ec4d978d3601ca6cac5851b270db41de4d9183a233ca6c2c7250cdd35f61568d7588d6036237fc2870dfe09326b8c3f909f533f635a8cfc9ac30c5c1ad4d5b8de201ba6a7c66f1a9b1c941b14d4986f20ddc31e4d4580de33bc67e4d3f8f7a1dc42a547418e821ef2389c713069934f60ad8cfc862313641e84309861218d41884d3b846a345c1de46ab80ce1aaa673c05f19cd340e02f8d029a57021c6a44d13889e35d2342c0610d0934060d88d008dcb017c372424b810a092a63bc44b1a75317e1458d3c98bb021c6a647c3810e35c23e0c4590a751efe14a8d608f73018469547b788a2344a3d9c1b11b091ec60348d7c8f5306c46a747a1836234fa3cfc4491ab501ce02d807280df016c037407180b601c203ac05b00e9172632f85c88b97197c2e545c78cbe171a2e2c65f0b8913f633084fc8ae319042b841678106059a117c05f045d0936042824c82d3020c0b4416b810605aa1dfc061077d0ef603083bc812b020404a440b810e102a1ddc06107750f0e03083c2878301841e0423380be08ca11bc05f046d08c602f8230846b017c11a414380ba050a09fc05d027d050602e8140827b017409e4409810e1022206c0870819025e04080968f3311ec62f44b78c8612da25cc643097112d632184b4849f0214127440f810e103a280c6610a0113fe33084fe8f2b198463b43238cc60c8a190c663064112ce32184b28f270cec62e47918f521e7a3c5c7b90f6d1b463dc86d0802b1e8400a477d8f421df23b9c7b11a891cde3d8878a8e4f1ec439b47258e4e1c92388c7270e211bee39386fa8d871c9c36147718ee61dc23b1c7730ec51d563b987548e831dcc3a046d58ee61b523c4c7990f111cfe3cc873e8eef1e643bb47838f861e0a38dc71b0f291e0638d87808ed31c6c3b4474b8e361d2a3b3c7670f251dfe3b3877e8ecb1e443b246db8f221b6a394c7b30e511b7e3d986de8cdf1f0433747bd8f7e19ba3dbc7b70cdd1ed63da866e8f771ef433746878f7619ba00ac68700290796070805b03c935be02f8d6e99fb042402e8cfc9a5f019c6974d358cc234d2667c08d199d33260468cc8999702346654c8f80d2323a6c7c0fd193910660478418814f022405340a58112029263cc06718f108f6033823c8837023c20d441f811e107a122c067048909060338240847f019c11f424380ce090a132c08d04c90976046825c84bf023412f4261811a0982640c08d1901098e046826287a701a41e9414d80ca05320a9c06502a50556032815480ff018c03f40a38112028a050c089014105460328150829f01940a7407b80c601ea639c08b18e50606045818082ff022c0bf4185811606121eac06907a90f5e03483d687a301a41e84ca986f632a264dc049193501e6025807898c7019c6314d8d855a34b20f2c1e500dd33ce0328cf29a3b159c01a41258076038c0928d1c8df31e6437c4d8b81c634726c4c065038a05326c3c28b01ce0d7415a4ce5808a03b464f41ed839207b21ecc06907b11c6668786e98ece1c62366c6cd0dd11b9614a81b9063633941a786e50f421c5239ec71b0e79325e0248c968d8b1ec43624d85820a055c09e4d838116) (ReplayFast.packedGroup 6 0x1a2a5a9c2ed0f411a2e1f382c300d22dd41d9c3ef18b50b0e1ed8b810d16130400b82df004e0ecc16185290aee130461984ee8a7314e4398468b8d162d4c1ed83e700c6034405f849116a91a2e1f18b5289071a2c2414b5380d2018c5ba8c5717d20fbc5a94c5787b63542619c06900ca18dc31884e69707194c2734b8187b6034405f849100c62e0461983e7170530ce1f18b8180c601a45c083ef18ad224607182890ee6342434b800300dd21f60fe8ce68dc30a3c370484d90fa21341598822911b05dc781488b8caa30ca3ecc5171d850b0e161889107b613c42d885b7111a3c9444542c380c62ed43ec82c316ea2d5278bc7311a3232c468d8009027d2dd61ed8b7181a202fc24842c38fb22ed41ed80d1017e01a403182c309222e2a161cb750fb22ed416183db01a202fc031849105be2dc21efc7670bfd0b0e1ed80630fb22ed40338b73004e005c1ef858516fe130427583b31e4a0b0c43a46458fba33442d886450fb616dc78b4b758fb2084c1ed83df16ea3cc440b85b710063cce2ac857696eb019c0318d5116e93cc62c2880697130f7c5c44f2f8e721b8a791c2951ac51f663ec8bb507b60f9c1f680d1017e01a46a8849118b51f661f38bb507b6034405f806909222fa22d1c5b70fb1167e2d186310b3d30c606680bf03e5303e0d88b8c97f72fec0ad8c30976b0fbc7914193976a303c0c98bba976b06540c58bb49e5b1ad409e4f2b80d201945f98f2982b22f7a793c6df0431390624e8e409e4b195c7884f2380d20f8c03180cd017e3c8c0f98b6a9e470f6c03483e300c613cc0328b5d08ee0fa45c38d5116a6055c3ee87d50b6e0e9c3ec4f21813e110a750c1b71d413c7e28e854c9bf3004c0028df89e3b01a4032806307c62d725eec06500c62f7278dc6970e560eea61acd430d2e08b43b94bdd97a22f745a8806500c62d6e0ab8b5a97bb01945e8806316d12f465ee815b02ba2f425eecbdd02b22fc25b7c2370d76050a5b0c15b18692d5e032806316c22dbc0ab8b569e3320040f187f29e2f3c443ec4c3380ce01941a982cf06252ff6034806500c62ff45c0815b18653c561118e4d9c9a0b82789c06700ca0b1c1874f1180d2019c787c5590b413c3634e873107ca0eec00380709e1717442e9859a869706cc1a54f098512339a783c6850461334e6698362842318dc31d82109e0b0994781c2cf06593c0626c814e9dff07e477ec29704613bee23f8d979b2e1d1a6d6c04b1b593be665683d29def11ac1e94ef581aa03140f94ef3886a0dd420c45058a0a061a778ccdf04793bbe27c816a9ddb070414c834e9dd706dc08481429dd301740df86ae9dcf129c772c3830c793b8e2838adc9dc30a3c11b44df822e137c0aa4edf837a050a76ec4670b9a0e0c20d4edb80ce08fc01580d89db3127476bc65b0c793b56023807c9da712942858e5109cd3b460e38e769d9f15642ba4e4f8aee15d402b8e4e885f1eec39f842e8f330b3409582e48e83147c3a087988b8b17d42ab85c49bab027c13f4dbb872a0e9401a4c05811e02346dd480b8b5a202a5d8cdd500e5193e091864e975b15dc31c82e08a1f023c045850e884f109c5d884251759109e213842918093b3623d8d3e9d9718ec1714ec99cf61532763c52317713b1631f8bb8981b18fc60648998112023444c4e298112022c09781a897b3114c5eac5ff0ece1aba5dcce0d0d0d0636124808d17aa2ee40c6819317b12ee65ea8089011a2e5c0c58bb898db147431f87bd0d0e1d547144c0d8f2e31b25e6c40709f92f2e047808b1819193e5e58b8d031a2f32178c64f05e13b0e24c84b4981b127c2884bd5811202340458bb3181a06545ea4ec18f12171a712c08904fe02f41604dfb889e37ea44cc22305011a3e1248e250b8d18763dd868f0c3920c631c82e4905b20c444c85eb105920c62ef85e510613afe2d988149d7b1d543d68c6e9d77124421f4eb9811e022c75a47518ea21a1a75bce4b09653ad6252853f0a253ace1518207047d3ac6677813c841f0a74754405180a20292106c20d041e18f2757c63d041e0cc2756cc610a561c743b6854c9d57021414386ae9d5307fc11f4d69889e0dc41e18d69081d3a9e07d82ba9d4b114c1b8858907853a8e2c483c09d4304246844e9f9cb2108274ec2950382346a10ac1f904293a6e0e6832902fd3a6607d81c701b13a5e07d81c901b13a5623583d69d270a6c7494d5d84ce3572749c2731d23080412e4aaf8b6e16cc5574aab8b5a16c42d48aaa9d1f12947184e8d8aaa15c2745ce7701b2022c1984e89884e10945cf4e878c7e3a16637833b0f2d3a0e19d82b3191537be6f783ba9d0303f40778ba49aef11241f28d77078139fe2e186fe9cfb1cdc2fe4e7b8ee21ef273cc5c30bf939de04682a501b139d60828109171d342602e8d088de31bc4699426b84d639ce0fe8d329ce3015c01a4e6f8ac639b632c863c849b0a1c0fd8269049939ae22b8581077939a606b80c5047e007403d4e678c260ae2732c1cb02260552728c4631ca1398e0e683291cc30a941ad4e5f8652332a161c51d0a961db43a783df09710af616180c30579397604f81aa9cb7125c25a4e59894a143272bc10d02fd39561cf85749ca703cc2474e5186f60f4a727c375075d393631c857a9c971d543de4e498a2a1532723c49f0985391611182e49c87))) (q (q (ReplayFast.packedGroup 6 0x312c2d0491192263c34488851f12353c3629085271575244e291851d0a4a244a783c1e11a9d3c0e3aa84b89dfb0d041b04efb895a05f42864e4b9c9612e2777c6570b353b861bd846308352f261c0811b195a10825e1cbc90c362f0a761c6530c79110e210845b08851c3e01d886c86471c3c1914ea38c922ee2719c02f0062099406b84208e3b1c747194e9d81f201ea74ccc6f14c9122624480d89d1b129c01a4d279a4e3342705c5e11c1539ee1a98e7a9c471e943d6874f0ee2388a73dc6550d05169632885a49717191c5c585c49ce70e7c7674e67861a39060e58113030138d6328859a9c2f38d40ce4dff81fe0b026fec03505ae3616254863c8e9b1264704874d09651e4625481491c7d1dae3ad876a8f0f048c32e43659b0a0d922e5c7910f0e172a6f3c2010af534c66988c6e844b0eac112857a9bcb078421b4db18bbe2c926c5c29b05811f9601d87e490bb00ec42e4d878c9238326bbc207054609926b1c3f70b3d356e0e181f096472cac2f38b229aa3039477d46b383721aca377c1b90ddd34de0728f0c9a2703ac7334ceb80be3a72667c0e51aed037e0df80de99930a446ff4c8188ae379a63bc0e51a252b4e2f08ad2832f0ce40cb4c7383763bba10ac03d0429317e22b8ea2955f16a45574c5b853e3a62125c291049531660748c7698af039c62f47c3889e1f0a3e0c1c10f811ee614987b88f6f01843db4bb584122ed22e2c5df0b89314e28e8e5a98a3044c6f24c4f839237f2282c1cf0a0931360e78c729897173c6674c498546320261dc58916b930de0bb850d0c760cc2614c0c3018a097c019841a984f11a42698e00982b1a4463a4c0783fe08f25e3c38708052eee14e82428e5f1cbc000800d1bdd2ed617982409717385c6684b838ab615da5c0c15b1e452dee0718b5c96f318ec1874b7799de01c25bac2c906592dc61b683be96c709a46c34b5f88ce0a9c2e8860c96bb37e47834b4b83fa3b8258fc53f1cb12b563a784b494e716cc2d68a7295a70e3474645ed95aa17b42f485e715a517b656a8b210bda2b7a56ac5df0bc6178456a4aad943617ac57c47d58b6a1f522d7c5b50b5e16e458f4aab8cb215642cd4999933e16b44cc4aa781ee0b024cbc33104e632fa3ebc9970fab16e44f047cd8b4e16d42d98ab08f932ab45558aa68a0b046c2824723840208a2378c49f0a191b660e78e56832f146c0cb46a58c7a3524345c565006919161b98da88b47081c664454b80860fa42b783908963044c67a447d8ace104c2ea42c3853a08fa0c5c5891df900ee0328063031600ec1ed83e716e23c745af418b83160b0c1ed84f109e6047c34544758a2e1264259418b83160b0c23a847d02b20f6c06880bf00c630c42488b6c88fb0f6c279847503160f6c034806509761f5c27886450f5a1dc423e854e88eb0b0c08f83db02ae13c427987dd08ea39042d1447588ea0b0c0ab86450f5a1dc41ed84f3097613c40c5806900ca1f5428f854b08fb14a45c144758586055c3eb447383f23c2221bce7b0aa10ece27a8546857706c40738d0884f30ba473142758e3617fa135c78d0bfd079e39b85fe83270da42a887710e45062e1f1803a824f132409f403b986200ea092ce4306b50416159833b06d102561f683b28077079c1618069024e0414614803b012a01a41ed80d1017e0fbc2468c40812b01a40c5403b80d200ec5dd80dd03260494352809504ce033c05f82ba824b01a45dd80dd023e3cac01d8124832701a45dd80dd00ca2fcc0338c23023e3cac01d8189032609ac61b81bd1e4509ae01180cd02fe0c5c06780bf00d23a6c6138d3700ce01a461181fd051e03746ad8d32824b1a6c0374105858601a4032812717e604140338c23023e079c79580cd0046362c14486970dda1ad46f18c37024a062413a8bbb03263a6c0bf8c27062e09aa13ac2c303ce049c0348125031202fc00b80a303170fbc1f68c41086e30ea092c06900ca2fcc082811f1e56019c0928c22824f2dd40c5827503ce0b0c0ae83db00d2019c03284751896301c62981271b1509d623a827503162dd40f382c3023e01940348c07020a0574070803b07b6033c05f8027002e0aec72e83ed18b601bc1d78699096236c213ac18b03ce0b0c0ae87cc824f04140ae803b0d2e1a6435a8ceb0f52049c26284b109d5062e5ba81e70586057407080cd017e01a403380650046005c0c48195031611d46258c07178e30540d880a102fe099c18b847304f209d46248c4f1a8607e414786f088e7008c066817f062e01940348c0700ce312c62984731b16358c34b8c590dda3a6c7398c4e88eb0fbc0f3447380d2008c1448295051e314474d8c4c83cf018c034806516ba0b0c5c08c3116d606c40828157027e342c36c83db16e22e2c0748bb503ce06240ca8b4b01d2018c034806516ba06c40828157027e1af43818cb100ce2ddc05f8059002e0284133847316f2315c13a847d08ea2dec3e48289017511ce074806300d201945ae81b1020a055c09f8d0b0db21adc683806716ee03340118085051e07f46848d3308e60c5c0f3817f03162d8a62bc0bf002e0284133806700d2018c5bb827516f60a2407382b6971315d45c3c63709852e0626283db09e10b0e1ed80d1017e1244161468b893a130a161c2c30d1601a40318b5596aa2e1c1f48b8a96ab0f8c5c4468b87da) (ReplayFast.packedGroup 6 0x1c7429487d11eae2e2c1648fa31bce1d04500881b13de280c7b58c6f0d223eba3e8cf4f1ebe3cd40b183870e991d06203847b1eae0b243a082c91f46379c18a87d111723dac51d474183c60c542a882e3023e38aa39fc5c5142a1cfc32f897d0c7e014455c833b1d0a3e3c4ab473f8b8a13740288ab9142a0b247d18879114e014455c8a150e7e171432f863f06761d047428f8f12a921e62038b8b08f6197c31f82c91bce3b944c08fa513121fcc32985591ef913764e6865f0b8a18fc1648fa31bce28540288ab909ba2afc43c8c6b080e3dac3c587b50f4a1d6c6308ae51d86125463d81631e9e31bc52944dd8cbe171431f8a1500a22ae426e8a17150a0cec7428f8f149d13760288ab9080e137445d82c91bce3e8c4178f6b140a078c7568a1f1d86323418a84d11e89137620384dd118a014455c8a150b8a197c31f833b1d0a3e3c45f44dd8b8a197c1648fa31bce28540288ab91432215c7b58a8d1e9e3d147b481631d8613743a683871e692a361648315158628ee6468ec2943318fc50a805115720cec7428f8f12cd17162e280511576285455c8b1b14562bd4548864305660cec3c587b50e3e1d6c7c381631dfa2dd22e2c5c51396197c2e28a1500a22ae45648a2715da2c4c546847b10da233a2e2c051157217143308a1500a22cac57d8a3b15c22a6423d88dd10db190c77245c58b8a01444de45c58b8a22f42e289ed00a22ae44368a1911952a061a082471c3128664638741880e190c33082c91f46379c50a833b0e821ed41c3875b1ee62b9c7b58f7490db27b40288ab9091626b4321866105923e8c6f38a150e7e11ec540886d0c3a0acc7b585f30bea0af462a8ab115ba38d23c2c5f30c3917164f682c91f46379c0288ab91f62281c50c883303c6101c23d8f6b0aa23d5c3b68a210e9e1e147d785c5146d3ec650a89ad0c86198423d8ee5131d2606330840708f63d5c77289809f4b190c330873f08f63b944bd4c55880e11ec62a4c87894e3b0a561c4990c862b0c4c689c10676321a561c661150a3e945614f7d879618f42d084a7191a3df418a4faf8cae18f424a84a9094e12d4644811f05c91876159833b0c393ea619d87b519161d6c1a08fa915cd1c7628a871d09f93eb6253863c9f57116c20e4fa982c62dd27d3c2c91cda05cc7d18de71ed615d42bb839919113e9619d852b03c63b227d1c12d044e0b927d0c49b0a5633327cfc3a50af13e762918acc9f370acc4c24f9988ca106a7c6c5591f193e5e2d08f959dde3e4e155823c9f2315642bc4f8f8cc2014455c8f4f02c628543de8f250ec60e1c7c585291e6a3d7a7c6c3cb1ddd2b1632c83cb0b412ae65628ab88e7f1264203838b08ee12cc216873f0ea533161598368957b33146684a11942217c42f18a1a94232af42f28a109f1712643ca4f87959e3e0c5848c7b16312c160d281a901de0292573c49918f52aee330865f16092ae655d851f0a2a2ae255dcabb0a322b9a736cf87197e15da550c5591cd92a7654e851f15413dae2af855d1ed53a3e29f8e8e9f1318e42af832b1ed619e46194aad955a177c2f28a1c95d3198432f8ae88757007c04e83ab08853e1e31c855f1e853e1628e851716113e0e584849915e93df617a8f7c9d77022404780bd01963aea3e9c03b0fa53e0628e84b88e9b145c3a64f7f8b7222d27bec0670b463dee7b3832a9ef314545764f779eee3daa6f3c08b00563d0a66dc0fd19b501466f383ad07360e9c164812f1bb60b9410f805118623daa6f3c2c9025e0b8c261849f1bce0c527b9c06300d202fc0688f729eef033c12f4f758af2058c65f4f73891e100a7b8cf63065a071c0d2432f865a0cbc0468f669edf022c046832e9edb12747614f6b9ece00d40b98f429ed33d3c0b98f4f1e8a05bc0a740519bb606ac0d2805102e602fc01a4f6785aa0b5c01a4ddb8116376a7b2c1f3034d3d8e0d281a901de07ca7b0c6610cbe2c42643c52b190d386e3d78e1a8887110c2204de7859e0d4c32a8f4f065605bc7b0825f1bce08327b0c353059e0cac7a280d7054e39ec26a85469e8b0b3c1a986551e8a0c4a7afc2cf1cf60d4c32a8f5d8656312c31e4f358c7639ec1a9832b054e3cd26f3c63b0c6e0d4c6f3832a9e6b18ec79a832a9d9b147c7664f5b86ea106a7acc2d50abe18f27abc52b0e3a318250aca150bc63d562f285df142d288e5118b0f0bca2892511c5df0bd6288a56fcadf0bca177c51e4ef98abe156477c4f538bbe17945144f51847216842ce846b07a13d3e167835306593d36167835306553c963308f249d331e2c590c71f06d1298e323864b14c52b7e59585eb14751a9632886a4942b285456f85f1147128562f485eb142928be59085eb0bce28ba590cb210bde28e23cbcb2114723a642f787969e9705342734f498cb23d1e2b2863c9e8b168c1954ee586763b927a1c331065a0a9412f4f4189263342708c0931c213cfe32b863c95972b2c48c851f125d2b2e2938521159d2456565851f0a422452565cacb0a4e24a279ec49f00ae014c2614f359e6a097a79dc2cf06653ce62f7878a9e6f145c1c6874c9e6b157c6f34f2b8a2e14745824f2589323ada78ec33b0f792b1628b85230a3a2b12786c4c9174d382e1238e0a9e071dfc39947799e061de2717c57d0aee0eac7174ee583c610da75bc6431d6d246e1c08ee49227)) (q (ReplayFast.packedGroup 6 0xb1c6a44795829638fa087c10f022218f23c4c1fd0ddd1e16256850c8ef318fc76347538cae16722d5c5ab16511d062db85b313391c9e18a82e08e3f1c7c28b851915811c7e576852315910d5e1ab816f06591be62d388948d47139c345c3cb09e5171631f8ea28b6b04bc41f40278592009a296c61b190910ee32b863d080b158c345438f9e9200d21c4c17706590d5624e84c309d2015c1d880330451009e013812f05c60c547a28f69093a13547af42b1894e158c79f4097871a1de45694051894e39ba013c0971066025c0288027129101461aa8027012e26d401389dd0a3a18fc013865f0bca0e2419d805106a619547a78f4d02c605dc1238bb9138e188431182b080a318fc32f85e506761eec37c80510eaa1a1c74282c9071e297424c84b5023e0b941098a610f262a04741438f9d1e361c52a4389804e261a1aac097004e2782137c11f18a5025e04b8947071209bc2768e8f012e2aec329838f130a0d542d98b1686ab0d5428b884a86ab15542f786410b662c1c24c8354871f3a3c55d8985068217bc32085b3160e145c4134389812e09bc2d98af284df13b474780971576194c57a8b091f063e141378b190aaa1784515864115220d565ba8e1902c6091c158c33b00a21ed43b1878309fe214c2e3426f812e2bd42768e8f15220d0458c85e11f0a28ac55d86411d062c6a04bc4ed0e8216d404b85b3129d025e01385b506aa38641238b7502c614747478641031217bc2d98405067610ec58786611e4a1ef43dd838d07120e3c2b787630df209bc1368e091f160ac4296809708161c9c351443b867617bc28e86410cbe01443da87630f061f442f98e070a523b247c581e31199101623785b486ab1c7c2d98a390b660b242d485b70f0a171450b835306aa0d5c1648de70ca620bc4f98a35141a192c63783cb090e38343d287530ebe1d3c0b18e091f1611d42028529070e10ea3c2ce8f14491c7e1a9851d1d1e19042d9871f152e0cec58786610f2d1c7e2d985ef06a61474320865f08de3a144b3446f8b66263221dc43b0c1211ba2dac7891c321c7c51e86530b46169c2da8a37141e0f2c489859e8e3f1e2470c824716ea058c7478f610e3e2cac2f7851d1d1e190454d833b00a21ed43b187830fa217cc70385291f162c4a38fc5ef16ea058c7478f610a3a194c320879515322c4419d84990f161ef438f876309fe331429485490f0a1a0a3cace8f1ec2263c2f78e19048e2dd40b1851d1d1e190419d80510f6a1d8c3c187d10be6381c2948f8b10411e264a889ed0bde0d047478f610a3a1904741898e8ea70b243c483310c6e168c2d04741937a13b474787410b661d4a3a0c9bd09da3a3c574884d004e213c1a98f4f1e9a058c12389b9136220ec3a085b314391d06320833b00a21d043b185f31c0e14a43ca86231771214e29485f30d05213e427894290a303ac309828d1909213e4ac86411d1e2134574864b17720cec41d484d8bde178450d484b8b662c1a410c8cf144e2c4c0f1833b104120fe18a82e2907716cc5444761862a32ba216c761085920ce01389d090570f2c2cf48279d06275a412c09d0355208e23d843690431e2c38f8cc4903728bc2ef85e50bc228c23e8c5550b8d1e267578f428ea7147428a8aea8e9b198432f8b0e8e8326d43dd85551d8110ee0b7808b090e3a2c04d843a8e7f11942a3448988ce246c2104487890e122238ec0691ae91a460bb8f708b8b101c1c684750e9a1d4c0b187891c160cc226ec37f07b10eae1558ef08123148c4d140518cbe179478e4027804e05dc1648cbf195e3d3c18a402780a2009c4dc802709ba02444428fa68123024401384dd11363e9a048c661004e3cac3218691111620ac44b883f10aa17ac742402789ba014401383ab012221c47d343ab89ba014401388731f4d024601384dd00a2024443d8fa681231454556865f0c7e3e9c4458821106e3a14425402789ba009c04884dd11023e9a048c091104a3e9a048c51d1446190c32f8fa71112222c41d8e85109d009e32f84dd01223d4c01388271f4d009e28b864309ba0b246f383ab0d220094013888f10a23ddc159833b0b891a467d384dc8123137404885df0bca20bc7d34091812213741648de707563e9c7368025004e20cc0b18f7704e200ec411881d1f123952138c6491c1d024626e865f0592379c1d58fa71cda0094013806700d2058c7bb8e190cee167c048833b10ae21642d68852812300941d580271eee145c3218f250f6a19bc1c3875b0df615d42be84431a6a3e241098091109a09c230ec0d50919171664583411c31137626e89d509ba01444d984dd138a13744d180511572171426e8abb0c3a28544a38abb0c7e3e6c7d489848cbb129c644461d8c7e0b2450a8acd14522a3c19d87b50eb62b9c0b18f4f197e297c172864b023e197226ec5c5142a014426e89b9139625344c586610c7e0b247d18de700a22ae419d8e850f7a1a1c7c7883f0eaa38347b5864914c63ebc52c44dd8b8a28540288ab90cbe137430e89b10c7e0b247d18de70d2221bc5098a831ed60cec74287bd14961d542d68f691f5e2b1a348c94508f6260c43688ac8c3b13742e28a1500a22ae434889a100a2250c4bf847b080e197c31f833b0c3a1ed42f985f50eb616e44db8c6113263e344d7469189ba17140288ab90e7e2504203849908f6) (ReplayFast.packedGroup 6 0x1fa0cdc49d1e7d031e28f8822804311ec2a840199d460c5c00c8805018e206401086f70b92221c2d68f331105008640288991d4615b4063802080333a8c0638019100a15b444c8020831b0cdc12482b30d290086044808b03461f843f6818d0ffd00660638021011200b400c802b03361b544ac87ea8dab066c18b84f5100a36cc40c85ad0daa226441685c91e6615f443b8829070e0cdc50945c9900a226410985c88dab04bc3f0419b823e19844028db3103218fc01480190312146c19c81650266226441687bd0daa066c3fb881501261fe240ac8990fd920167418804901b048c25a480b8492023c044808d0116024c5df8bb3080e059442347ff901a36cc40247f7874e287a063c0c7017a07ca1b2c33506c917266d988190c7e1ffc40688150fe21fb4124880b0b720cdc3fb8e730ff2101c63e85190c221722741cebf10311bde5e58021011200b401480190056256409945c78c6a18e42cd426d84da09242e386f69a4317ac7414c2f9a420c7a5fccc2f02b62fe204ac3e701293a8e6b987f09d33148419c866303c23a62750cebb073e287a6f2c5211bc93a3e5c9856f173d366e68c83bc9ae702340458d9a8f6f1edc6b98c729bd719442b08dea970f0e9c5c38e3a9d17197c2f185270f153a163288f46969f00c42558511169e142a491c9230a3a24ba48ec5210a3a2472197c32f04aa3dea197c03502fa0cba6d9c08d011e36ca10ec55f043a38ea737c65f0bbe3b12736c33f0a421e2a465c8d308f6232a72ac5071945394e34b806e9c6b08045dc4ce381d6338a70ec5610bad385612b825b0451383e30185d69c17134c6544e098702140c2104df1821e00d236cc5110db2142a136c33704d937be106825e9bd7180c2cd40a7809a029a69ac2231e65286e50d8034945f11b45174945839e25122cec6510c0616725b6c0e301ce03ac5b640ed9a6a350a022c04501d92f3624d8bcc9bcf0a5411a4dd9851236be2c28c609a77161414a8d3a9877115c61d40dd81ba01ca6d0c2a704c91a5618f83430d29361632185250f1535ee00f807a8b4f276c4f089ed0b4e279a4edcd7b13be16b44ed4d7b8b5216cc4f24d75807a01c26aac243047e0bec66f4d41841a097269bc20d199534d66a082b49a27116c7ad4cc980363322682c2c506412d3e0e7817e82bb074c0a9415782ba055c5a74ce3851a338c54c4cc980620ec2484c0f91bb1227e495889f03c62422662c207054608f2660cc07009232b60618c9e834b3d8c0e281a4919f044c4674c7b81ea07ca635c46306f60f623c0c5831dfe1bac3c085ba98c338141de8c55801a004c6734c3588b218025ffc4150a212fd6155824297c707440a94bd98a4a3b125e9c52b1c912f462238480870718dc286851107063e6220cc46508312f3e20b850a9773015c45c44338866394a5c5c53f1bd52e1633181dd067210da5bdc28916f526a62f489a884b3177c2f189aa84a30964128802696c303ac6bd4b5b80b635525acc8bb1995152e212854a8d7303e403181d50d712d5e04682a301b12d46227837107752ca61f88dae963306fc6d0415d82ba056c5e74b178ab6175a588c0e300e52c3e2b08e1c961301945ab8b0917c6056c5e94b0982b205745fa4b078c6a18cc0bb8e151c612bb65ff8b6117092bae28e8f4095d3194c0348065094a14fc2734ae780ce019431c8631061d2b9607180e106cd2b862648a4e959b19647894ac7870e2b0e238840295630a9c1068f04953b165c4254a99851a344a547c1b919912a3604f84409507017c61a44f78cc213da540c08717b1298e02e8d0494c306cc6f845c98cbe172252ec05d1e2d29661f5803f00e12956373869d00de00141184a4f82b634dc1f28cb10f5200440018dee9497020c7504a3d8092335a51dc6411e7128e628c8686946f015466081328da703f469641978a36126409184b50da6065a517c2a11d2d28a60f085210a99289e5138b2b0bd22b82513c5df0bc62b8a512c04b00f9251e0458089128d287e044808f08812876045808f0a21286e4268856943318cc31a811c81db03b40524a178aba0e6c2ba4a138a2e3c920abc15d02ae2d62507c6c70d31280e2ca863c94032a7428e8523153d27be32c85a090670eb441949d58a3e17124dcc55f043a15da4d7c1c3030d268e01a8173065d262e32d8fac90e7089c43949598356069c094895893070b1c737426d849209b24c0cbd116d22d6c5a8497f87361284261497d8cae36124acc08b006925362f884770a3e10da4a3c0bd018e3d9245cc08f117125160ea832c928704a40ba81a88f0b05d43c24913894a3b5a30ec0c10c39233e0e5814e919b080413148bb85920b8a45cc375006922b6152826491370e0420c4897861e0c2c0e8814e9123221432ec8570cb9223e154823e911713247504885858e3b5a440c4ad02ea22047cc85109103142c286841b02ea32b20b8c1710a1921ce644884f10e521e632c884d0c7921ce09482e28b8f1e0c2e3486f861e216608b863c90af196c6c248558aee18e42ae855f05ca214e0948034909f0b2c166803490670e6c419484d85a20b4c01a47f580761fd2425c2ab047d20ee02f8890906704bc413482f85ce0b941638314904f1e6417282cb0069208609782e68fa3196c25482d30c791eee11182828f2f027c21f472f80c21cba1d7c055075e)))) (q (q (ReplayFast.packedGroup 6 0x2e540618d7517423d6c11f4d7581f62e4407b8b4702b606c4042805b01fe2e9406d83e5149e13246ba8ba70d2e1a6c3b98f03052629c45ce4f5b81b603dc5a380ff174a03ec5c88f57172a08241058033018a22bc1ec44db888e11242258ba317422e9c26d8c6a9eaf02140ad81b1051e3404791844b089a2e745388ba69ea7056c7a3c14d17193d1614382691ac234ca756c4c509923ab26f6c1bf037606d45c68b8f1bda2e427a0c72b1b1231e46318ba10afe0f9c1e041d7855e11c40eb83fb02013ce62718ba68a0b0fdc5d242fd865214140ea82a506b63acc32c82fd0b2218f279acb9b19fe2e4a795c5bf04c93c9600782309e3b018c07b80d89e2f0c5c786c18902fd3c0e04282911a3528be05680b70892111c225844d17422e8c5d38ba9011e31ac517860b173135ae144828f173235ac5cb4c8f86f6323a738cb9b05f22e526a4cd491ce13bf60338d4300de2e4c01b81ff007e00d46a48b9e9de32e6c772c2f9171939ae1de8e6b0afe16145d48b951096007464f4ed7835a06c40d78b8d171e1354089814e9d93184c5384ec787ba2e7c02583db00f93b0607a8e81168e3a8c757c03d1d7d3ab60aa8b8c9d0707fc10482e48e8b0074019820b04120fec45783d1018a01ea35ccca51e1915be22a86b9174d010e1b68ea3089200647568eaf0ade2e64075861b1bca16145ca82ab00860eec7418467174620143a2854a9d0703d40318c8301b22e340e48f0c808715bc021836d0e5a1ca42a58ba30e6a1a84399877f1d463afc5a38ead1d5e119c5cc861b1d0616ea75fc0e500e53a0e2c08ba90b0a2e5415580670e6a1a8468c8019089201840758df51d062d1c07a80d9035a071c68d828b173937966f283bc9d5f3ab415080f505813ab65d481d91732325c417448581d6186c2424ea387ca0f745a3807980f22e7a741c57f010e2e8c0428b9703b22d7c5d44e7984d20ada716c2f91735379678185ba9ba7301c5c944dd8c7618cc2bf858109ba2e826cbccc51b130bd45cd43f586e20dbc5d08b9f07ea1a526b8c273057d21f6042887c9a4b2e5c7318b8e84d703e413583db09f509ae308829708ae1624135858908ae346469483bd1a27004c0c54ced81d60a5c1f28c3a997710c46894c8181ce06d413046b9889e11245d18ba5011e1ae263ec431173d0c161828b970dc21bac38d85fb0b7e170c5d1850715ad0c1623481d500c60a9473b832901ea14145c881b1171a138c6f48e65060a02646a04add8152160c37086eb0e362ec42df85c317462b7456b48518c22160c00c828900be07dc0058013000a07f45cb82a504be09941338329056e2e3c3808d190d3639ac0398ba1168e21445d3845903762d82428c069054a11a40ea86b91cee2e9407a844d10a206bc5c84bb18c22160c14485f884c318442c1828916c20214041800b172e2e3c65d823106520a9413386eb04c21c6c2df85fa96c30a2402f8ce70d5e32140fb81fd0ece099c5cb85fb1cbe332c2df83251e851ffe2c18a990ffd2b760d680b7096211c42818e81172206bc0da8adc8a07118c03486110b060a2473b8b9703fa1b8465d86eb19f609a438d8697172617ec2df8ee108622e7c6fa8d71168d12c605b8ba503b22e842818b6109622e725b0c1c103722b765d38507171d140e1bd84630c222b7421084230b7e12046da87670e9112c65d281d917420dec0348583016e06b400c828909622e3c0db81bb171a2e9c271850318d6053c0a9801b05d221e411a85610dd60e0c3a5842316c112c62838ba7037e2e342588b9a89bf2e942bf82891532006403582af0d4e1124226844b17422ea45d380690c162e440808ca5173a2d4c5c681d309c6137c6544a998002002c5d8460b8afe072423480690b2e2e5414480190c161ecc06c8ba501ea2d1c1f78beb17462a647054beb810e111c3534a99974a03d45a383ef0b2e2e542bf81c90d022e7426f8b8d184e0bb45cf8de719da37d226fc3c7079600642c6857f00d2137c1748de719f61a5c0398037029e045c43c477d837a2e3427188ce89bf055426f81151bb9079e7598b9683b3079c54c858107c60a34309844903b21df41de41d98c260a342c083e3089207641e0877d87be1cca0ecc613051a1604224826b06da2e7c0098007001a184c14680eb03ce0adc19d82670b020f8c2248061165e2cc434d8d290efa01cc11885bb168e2e542b685ef00961e6c5c98269172e168c2df8c810e361cdc358874316c2121428f81d90a663b220f3c581051a184c22481e70df92f460e88d9e976706b45d98b911b12044c0a98b8f03762efe26a8ba6976706bc6288b8e94e31a045d44a1f8032183c3088ba517320a7c3d84a138b120db422b83c2813302640d548878cbe221a4c2c2e119b223c60298132915f135c267863c89b7136c2708cde914f0384692489d89ca18f2443c6610cc629c2212c42517d610a45d24425885610945d148838636093a43bc0e51b2e2012423c15b028120b61b68e6a905311ac54e859700660f62411c01f07a5205602b83b4900b10945e847ff852e1a9a3fcc1b719621b2c36d813f1ba605a23f6c2931cf1064e19e852103251fae19e8de48fc30cc40e6832a8def1f8437b44fd893238b427e47e18fc2078c0ee88e68fc326140ed88f08def22bc45381e111391b5608c817e8d2b012c03d45c981ee) (q (ReplayFast.packedGroup 6 0x2e72012c14117522e345a38151004a04fa0a0cb8d0182034c104823f047a050454e857f05d22e8413d8b4702b62e440e181c9038e2e3c73a8ba7173a090c58c427b993e109403f804900962e641ed8b9f1d1e24241b68ba50c3611246f242098182007464f8209004a2e32104c1ff040e2e5c10480c11722070c0e38b8f06662e7418d8ddf04f50a4e2258b5a84f72e5c5c98b9904f609a449d42438d6e1afc6838735048607dc0ff820717262e5c125826704d23a9c5cc4243847e2a742bf8ba108aa0f9c5da413f9722071c5ce81c9174e070c5c7813f02822ea422c8299115e35f209fcb91038e2e740e18b8f0412081c5cb833306362292012cb4701c2056c1218ba9028207fc5c9803d00de1a5c35a8883035a07340128e75027d090e5a3815b01c206b46da8d7104860004001803d14c62e4c146829311062e641a88b968487056c6b880e1035a090c03780091d61090e0a8805b035a03846b88d4519c22e3c14c81cd17390506069823f153a2e8411e82e90afe06b40608243168e0f9c26e8ba708aa38b45c684c9176a32cc0a044dd83a607540e48b8d11062e42121cc9f1b5a01247c88e8f116105465cd8db50be6034c69c8b9509ba2e3417c823d0486054410584d91ddd36d622b8459089a114c5d08ba7174a2e8c1fb8e0a9a73160c14b81ad1a722e340e28b9101c21ffc1ed83e707da0fbc5d08b9f1b962e9269cc297035a056c5c881c3038e2e3c5ce808305da340c457c0e31a722e6226ec15b17222e6c02e80c101a6137407188ae976b13241e044dd838e2e7414c81c9174e11640e18b8f010606b4358871b038e2e7414c81c9174e116406080d309ba17fc30888af85822e6226ec0d501a615fc2c0823f176a35545d0820b115e13726b8c2e9180f034c741823c95bb00345cb83c30afe3aca441cc0715ba2ea45a380e1173a06b406a80d300b635c4174875d172600f45fa823d198a01bc2bf85950b2e07dc5cb86970d36337c5d082911e061bb46fd845517462e9c70481cf0b7e220c5c74d7195ba2ea45a380e1035a03546b88b93007a35140378b8f0d2e1a640e786b50e522e9c423813d098a13240088ba10b2e3a547008c6b07ee2e7c5d1854b174935c656e8ba9168e03845ce8db517420f9c6b88075174e1a5c0e786b51da334f45c74c0795ba2ea45a38b9d035a034c5cc828b01da0ba41a640ed968e2e741ae828b01c2301c5c9803d01da099c1348b97040e31e4631825f174215fc2e88dfb17452b765a380e1173a06b40698add1a722e64308834d18ae0ba43808c070d36350c5c94719998a02145cb434d81c20d7438c834c9b6b034c2cb8ea89ae303840d680c101a60f9c26484550e5e0a2c1488b991ae22e5a6bec109010606b406986aa95bb035406080d3019a2d1c055829305320a345cb8b9d1732081c76881d1039a2e445c68b8f02b60d445c9803d1a8a1ae6174823c86a31d741a88e928a0701a400c80d91cee0a14154829f172e2e545cc808503fa35f411880e31e121bac56e871b07de36d45d285c30a062e8a015c297088a17fa012c207172e07fc5c9802b004a3dac2cb82170d722e827b5c4c50066365c7af8ba09cd7081c5cb81ff17261314019802b004a0a4c5d484db194a2e9c2648ba10b2e365e23583d889b70a4c5d482871732085c26d4c9380321cb45ce8c931b2e2e5a396c28b05321cb2649c28705261cb65cc8ba901fe11846b2442581ee0a7411f8c9f0cb22e340218b911aea007c01b804900963a3c5cd82f5173a24245cf8ba507d2010c5c880e900ba03dc03f83fb174211241b68e6b0e5a1cc468c87290eca3c0c1c88b97084610947858f99083e2e9c27a8549099214d20a8c23d005e0542641c0fb19051e061fc8d7b192503d61fc8ba480f32e4c7478780808703d4484807f19422e941fd8b931742010c03c4f6987b60fb41e98373173d35f600c85850b062e846be8ba897ab15fc1518b97053a2e641558ba900ba0a1475587670c2217fa5b7c2a3172e021414e8b9905562ea402e828501d611343098bd487bf0c6c0b543119752184c22680eb0afe0a1406b84c507960c445c6805d037a08dc5ca82a3172e0f7c7554237837a017417683cd1a36348c694800f046d0f36004800b16dd0c461e683109ecb0a1414e829f172a2e740fe82ed1dd708dc35d8eea9daf2ea422b845908a62e845d38ba31c3a14fc56b4d75836206cc680cb8d06022e7210bc0850b2e2e8403080db018a030406180bd042e2d1c07c80f51e3a2e945c88b990892186c1438269190a06d476b8ba6842f07ec1098597174215fc06d80c5007a0f9c0398dfb0d2e1a6434f8ba30dda340436f870317320a1c134824d042e0adc2df8e8f0c360dd45d284310835340607f8ba51a0211242268ba10b2e2ea2680c0fb172203fc5d280db018200f42bf80851aea2e8466784c51a020a441498b9d1752163c2ca8f57171a3d7e2648f5b8d022e9a7abc30102aa216608a88589a03016c6808773171a06bc0d98b8f173a0c047324d7581f62e4407f8ba501b6031401e805b010a165c5d4829307de34043b98ebf171a06d479c857f04261a5c34f8cfb0efe35d45ca859717520fbc30785bb1c023a3a6bac1fb051e08c226dc0f7168e03ec5c880ff174a036c0618f57172a35d426d823e9aeb036c07b8b4701fe2e9407d8b911eae) (ReplayFast.packedGroup 6 0x5044cb8b930d02183401e8ba70cfa152429a8117095a2e34210815b1746350c5078c728a6b15fc05c80ab0c7a37745d083e51bf635445d184231db905065ca8295173a0a5c5d48f5b172a0a3c5cb8297175217445d185bf052a2e740588329171e0c5c1448b99005200540118c5b17221b6c5d280b9016a040c2a484f918e61b3c39e8769081e103429a83711d1202ce2628e01174102c65ca8289173200940148285002a3c745a38295173a008c62d8b910db62e941478b97052e2ea405c80ab006200bc13285cf06b60b4c42b86810c3a180c5d381171b2e2e345708ba0802b2e5414b8ba908ce2e8c2358ba106e211b45d380230db62e941478b9705122e6414a8b9d017202d405980b1050a040c017860504be0994139831706522e4c5c781f909f231cc36486cf002a1da401e8537168e15240a046db852e2ea401284611ad5187633e85cf0c79152e3b2853a8a730bdc18a436b88ce173474f434d83822ecc17b8b9c8057160c14b82310dd61c6c0154293852e13242c48eea845b113422b8453174a2e845d1808f0f6101ae5c881b105d202f45cc802500d6056c0808b9b05ea2e74396834c83cb056c0d88103000639d478681e483cf0a445cb4011837a1a6c02e80e91e062e5c34b872b026a00240088773052a0a2c5ca8b9903ce2d1c759857f0b2e1e7c5d041e7840e109466241d3837a0174074815b03aa08b434b869b0e561ad4423813d098a002400881d3175220a45d084490f3e3c0c2bf81e6845b03a40f4c3ef00e107560de805d01d200040038003007a04f45c986bf1a16083c39a857f0f3e2e842cb8ba903a7113414c8d1a83a32e842c08ba106da11241ed83bd1a321d1c3078c5883932e7c5d0836d0892018404783db01d2009423281c9175207445c88ac300c603dc78e8d651ace0a7c5ca8b97173a16240d98d9b1e05074601280fb03e507262328471004a0a8478e8402835b11ac01282a100323c72073c28901ce06c40fc82310dc61b9c67487290eca06b45d3844b1dd2152443e8087172e2e8c2e88ca915ae131427a8534835b11ac2698e0b184e0f445d18b9f06d6152a0c8c2ad154d063e1508d2c82a302141348c84824f0094142828d1e3a2e6206ac681173901fe6748b4a804b0354012812707de2e92012c127174a03a4012844b174e01fc0e98b4680ff049c5d28025088e2e8c2258ba700fe2e841fd8e0a804b009406acb4700fe2e841fd8292804b05445c88127174a03a40128b9501aa020c0008009171e072c0e68b8d173a056c5bb8de281ab05445c88127174a03a406a8025172a06b45978b3103a61a9c5d38295051215245ce81d1039a1c4c5c68b8f1cea01d434e86a10db61fe43a581e90322063c62c8615191505460938ba501d203540128b95035a010c0e181c7168e2e3c5ce8083052a1a9a074c0e501d205420a0c043172103562bf807f174205045a383fb01a90716100827304bd035603f8ba101aa03046bd83d2828315fc03f8ba1035a03540a081c507a639441b98ba3173e021c01f8b5a828300945ca8295045a2e7438987ff028107162bf807f174200945ca81ad07e62e7c26e803f17522d6c0428087172e2d7c5d1407f804a2e5403f8b8d03a22e7414a8127174a07145c880e903922d1c1f284490c3a2d720e4c293024e2e94224807f171a072c5c78083035a00945ca805f038a2e4407481d1173a0a5468d8d19080101fe0938ba5089200945ca805f035a07245c880e900fe13245d381d5039e2e745c78e75052a0bb40418d1b14c634640ad8b47052610061ed83ff1b2a2e7a03fc127174a07245c880e9089200945ca805f035a03045278b4708022e740e68b8f0106187429c8d1b1a320f041ed807e8a7318740938ba503922e442008b9d03aa2e9c2a48449004a2e540d682891732220c1ed85390781220e0938ba503922e4422480e9149e17245a3461d804a16145ca4401824e2e940e48b91089203a40128b95052a161411b41c9824e2e942248025172a010c0e181c9038e2d1c5c78ba7173a039426487be824f049c5a38401024e2d1c149c0c100fd049e0128b950526049c0708b91038a2e340e48ba7038e2e74441861d174122961fb849091070bb42c283e7099234ec0098d16824f0a4c0128b95035a18745d0858507ce318414a8b9d0e26049c3ffccef00e91c4e0e381d11722056c5c6461d87ee0354060849089bb0a5c3ff4351841a0992149c0ad03a62e9c2288ba305260f6c1f68350852736d45d480ad03a62e9c22a8ba105261a5c2288ba300e600fc1fb8351973e10c430e41d3804a2e540d681d303aa07245c6835117390a4e67d86c50d6a02e40128b95052615fc3708231046a2e5c0fb800f09ba2e341768b9d038e07545c88ba70f5211442628ba307ee32a226ec1ad01aa034c0e581d3171e2e9c2288ba306f61744199c26508420c5c6e142938d6a02b40128b95035a0ccc5ce8293174e074c0e48b8d06a32e045c84333838e07440e681d517222e3473a8ba70f5211442628c6b17450a4e2288ba304f70fdc728424387de0a4a104c0e701c605465c88043168d049e0d681d1039a07545c68e75024e2e9a0a0c1c703a207345c88ed1171900960128e2d180d00960128c0702822ea47418425173218445cd8ba9051a010c5c882e9035a0bd45ce835d18ae1c4c37e413f9b12))) (q (q (ReplayFast.packedGroup 6 0x17c0898b8f0106045c08a8015020600c4017867d0d0218f45d381bb06322e8c22884f901761ac436587650e7a31cc29d8317098a0c741328b9710fa15fc306431d8b7e15842078d9706e22e8218cc5cd0ff10bae10b8b9508160f7c5cb8113171e045c18c8ba108d2118c2358ba70a262e8c5d481bb09f2170c17589ca863310345d28217172a102c1ef8b9703fa111402f8113171e020c00a8103165e2cc41b78ba908da119c5d38ba3037613e414883710176346c3588ce70d96346439e85870b1631cc0b48b51081e102418c831d098e17046b6436f83fa11140898b8f002a006c0c585890dd621f439a81bb06de2e9c1b884651745103620583df172e1114062815d173a085c5ca8113171e0054014845d1b1a117c5d08ba9174e16240dd887c8817085c089811701d2077c5d2845f08b6144c5c780e9174a116c5d1845f174e13e422e8ba90b3e2e540748ba508ba2e842c489c887bf05745ce83df17360bdc5d943df888a085c5ca805f02262e3c0418015003602ec3578d1b0d621b2c6748d190e7a092c5d483df08c6116c5d08ba50b12344c1b7c445018a0ef43cf836e87bf044c5c78083002a111410b8b9500be02ec36586b10e7a092c5d48d1b1a320314081801b005e2e8c1758265062e31cc5d3846908be2e845d2858906e235641de836f968e0f6c03d42eb97462ea42228083002a017c358873d1a36346435787670b7e38e417584f9174e11a422f8ba1174a16241b885fb077a11e420542eb888a00c400d840f081a0dc41b7842317422e7c1f983b084971114081802f08d611b42338ba1174e2e8c27c8c7306e21b3a0aec217172a017c0898b8f0106045400a8103005e0d040dc815d03be1414365824b088a11ac23684670d622e845d38ba30e7a13e46398371063614dc207424b8a0a1b2c0ae81df02262e3c1a08217172a045c08a802f049615fc6ee8ba105de0bac5cb42ef83720054081803103fa0c6c43e86e102d6113c37184f51746341c21085bf049d0bae30186da84971414365815d03be044c5c781b90682085c5ca8117022a040c018802f0ed213941258ba30f1e1b6c6538b9709ea0f7a125c03102ba13940ef8113171e020c00a81b9042e2e5402f8115022e1da435786f50a0a1c5c3658341020600bc59787890db62e5c33d81fd06361acc547824b0c7a1bbc0b5833f05de0bac2a985e509ed1e2602f85bf0cf618f42e7878889cb05740ef8113171e020c00a81b9042e2e5402f8031022a045c3b486b10e7a14143658341020600bc5d387ff174613e4639831b172e1b6c2e785bf0c7a103c1b88ba109ca365a3ffcb8f0f1e1fe628684208f1f017c2df85d10f131e245cb47698ed22e9c22a845117422e8c1b5cd9706d622723b4c6f317421da42278ba28de7138c6cb450582ba077c0898b8f0372085c5ca805f0106045c08a8015006202ec3798ba70a0a11242238ba11746138c6ee8c6a8a0b00c408a811702ba044c5c781b90106005410b8b9500be077c05d84450de62e9c3738341005e14145d0844f17461da42bf86e1172e174436d47698c1a1cee2e6867b0c791bce2258455174214166ee85051ded077e0118029004a036c07480d908c22e920aec113171e06e41a08217172a045400a8103004600a401780251752057406d80e901b22e9422e845f08b62e845d38ba30b1213e40ef878f0e7630d43e185378b7e1b6c5cb41df81d22e9422f8ba708b62e8c27c80ad0d961d940b485370312077c65b8b9082bb2ea40898b8f0372085c5ca805f01060054379872d1a3634640ae84c509b22e845098c5f173e0f6c51283e7168d05760898b8f010600540dc8217172a017c39686af0ece33a40ae8ba70b060d0410b8b95022a044c00a802f004a30d42df86db172e2d2c174815282bb1cb40188dcd1742057410b8b950b12044c5c78083002a06e41748d028e5b0454089845908ae114c5d38ba1174632f463546f38ca22ea40898b8f03720d0410b8b9500be020c08b8115002a040c018802f0c7a158436d8b9703fa0c6c379824f0b862e8c38980bb0d9605ac27a8ca70d051c4e08a81130062008c0148025088a1164226845708362e9c5d28ba1090e32f46d446f38106005408186f31a0e1b2c354816b08ae114c27a8ba115ae2e8a36dc32d04c9085e71682168b3316442cc863c8d9f103c30ec3171e550c060588ba908ae15fc04183e717661a22055cba51d0203e45c88b4702b60f9c03a401586022ea40558603002a0a1429ac02f047d0c0600a8285005e08f414c8b9d1b12005210bc02f047902ae00a8285005e08f400a80ab17520a6409f41e78602050a055c015050a040c01780ab08c211ac2368467174a2e845d38ba3042e0914174829103ce2e342648b19060332cc5a841e7805e00541428217048a044c08b830706022e7455881e685230f947638b46842f1824055c015050a008c014802f004a03640558265172e0a445ce823f042e3cd2055c029050a008c00a8031003600bc7b380ab028308fc058c58f140502ae01880290046006c7b38317002a0a14081802f022e12b408d8b8d08422e3c5d180ab0afe165c5d0832d0f6e3d6a055c24506a63c1479d401581560a1408180310036008c0148025172a0a5c14a8289051e2ea45ce8b99172e1b6c5d2801518b63c745c88b4701620c5c7b38329171e) (ReplayFast.packedGroup 6 0x183c402427583d211a45d38079171a11140df845d174a03a400a84631746021c02e86af0ece11ac5d4857f0c1e17fa0f4c01b04ea0dac5d281e91d3a2d1a0f4c1e917320dac5d2803104ea0f4425484c507a601e45c68103004a134c5d381bf028632c4263815b09bb347c5c844c7841215fc03c8b8d002a29545ca85990b2e04645d48b8f08b2292a0f4c36b174a00c413a83d307a2008c014802503d203fc0c78d671dad0dae018827507a20dac239c4d3174d0dae074803104ea0f4c2bf83d10952131403c8b8d002a040c0df844b1a46020c1e68b8f172a04642cc427584ea32c434e83fb168e11cc5ca836b17320fcc258cdf5173d0dae017802503d20a741b5447387f62d1c13a8cb10d3a1af467483db002a10342398b99015a07a2239c3db002a0dbe1b78072881b2c441b7c005045d09d603c8b8d006200942068b9d08e602dc0df81b1036e2e9c5c88b8f0086046408d8b4706de2e5426983d904ea377474084798a062ea213ac1e91732005401883d90afe377411a8ba90dd6184c13a436f85520dba239c40d173a0f6c03c8b8d002a040c01880230052050c09e84c507f60f645a3857f02b638041fb8b9117362e7c5d28c5b007e03a45178b990632186c5ca8b5b05ea2102206c3db00f22e3400a8103004606f476f813d098a0fec5a3815b1c020fdc5c88b9f174a28bc01f80e903d22e6430d881316b50c6654c8d0283d301e45c6805d002a040c01881e9053a0a7c14d8b95173a2e5c0de80850632346c0748ba507ee0f441e984c50afe3b7c204c6bb169507a603c8b8d002a040c0118029004a03643d88f1d01b603ec5d28b471722056c0d8813d14c632c4000869d03d10dbe03c8b8d005e06fc0d881b7174e2e445c78df70232166411f436b845a2ea42cb823e86670a7418ec02f0d710c666858d29028636645a543019a460bbe174824085d737d45a3424f855605766da8ba882a71b2469481fd022b0bb41174079802a040c0188113022a045c5c7808302ba0bac03c8ba905420ab415382ab17322e745cb8b9504120c6c02f82ef02a62e843798ba706d62e8c639845119f1054e0ae807917520aac5ca8153054e2e5c0fe80150b0a08c20a9c15d00f22ea41558b9500be044c5c782ad173a0a9c5cb831b03fa0a845cc820905d6035c0418015020600c43718d291a0e1b1c68d824f02d6113c2df815285df057403c8ba905562e541538b9703fa0a845cc8209055a2e7406b8113171e045c08a80150afe37745d082ef0d9a08c203cc15d00f22e6414d829d172e2e5418086e3063215fc370431986021b8c0ae807917320a745ca829b172e07f418c818b17410c660ae80791732044c14f81150be6035c01883d9197a381a180c113171e057403c8b99053e2e7414d8b9706360a745ca81fd05d6035c00a81030062341c363824f02d616fc2e1815389ea10845d1407982ba035c08b8115006200bc03c8b9502a62e842cc83d9029209020a9c079172a08240a98b471736044c5c78115022e005401782f9060209020a9c15d0186371a03cc20905d605740898b8f0106005403c8ba708b2054c5a3858300862e4402f82090d5e1c0c43e8b97054a0ccc5ce426b841216242398b9303b209ac5d2415385d6017c0898b8f0106005468d8d190d5e33a40128319174216240c58d0300260ba41e184c502a50c66175815d01ae009426e83db09b236e203cc209002a00c400d802f0632113422b84530e5a2e945d08ba30afe138c6d48b29191e0f6c5cf8b470c2237d403c869f0e061dfc15b8d5d0b750c6602f820905d6044c5c78083002a1abc3818319173a0c745a3804317220cce3088c56863b0bac0898b8f010600540ae80d70062009418e8ba10b12340c1748d9e863b138c1ec83d10afe0f6c353431984120982175c15d01ae030c0898b8f002a008c01480a9016e06ec0d781b9174e2e445ce8ca500860aa45d48b47172a085c5d083e71875085e012850282bb044c5c78031004600a40128217172a0bac06c80db06322ea41b78ba3063a2e841998b9101fa320c5cc815d03762e9c27183d107b612c20aec0290046009417580d906662e4474083191752320c5cc8613089a036c0ae8b9d042e2e540898b8f010610245b0433386de2e8c18c8ba9042e0ccc3968713081715842ce433382262e3c0d7840906de2e8c18c8ba90052008c01282eb01b2036c10b8b9500be020c00a8103006200bc05d86af0d961d9c43e8601172e16fc199440986322ea410b858317290c761b78ba306322ea40148023004a0bac06c80db02ba2e7410b8b9500be044c5c78083022e0054018858908ae10245c881af0d5e0c743b387f90b7e18021b7c319175200a4011802505d6036406d815d173a085c5ca805f02262e3c0418015020600bc229836f174216242048b91035e02ec357831d10fa1b2c3b38ba7172e31cc30e86008813036c0218e8107bf3a8c61d8b4686df0c645d484530052008c01282eb01b2036c0ae8b9d042e2e5402f8113171e045c08a801500620dbc1ec83d10afe19441ed863d0ac2287c54085ff035e1e345c88d29190608c44288b9886df0c645d484530052008c01282eb01b2036c10b8b9500be044c5c78083022a00542628cbd174e06ec27c854b01750c760418d0305d22f4218cc0290046009417580d901b605745ce8217172a)) (q (ReplayFast.packedGroup 6 0xbc26281df027205045d482c3168e056c5c882931746090463b414181562e3c08d8119005e05020efc19101be2e9c0c580ab171e046c08c8079171a0054081802f03be2d1c0218b9103620b0c5d480b102a609141748a62858707a45d08079005e08f421281d91731077e03c8b8d098a037c5d3818b002a040c01781df0d5606f45ce802f06390a4e2328e5483bf037c5d380ab171e00940438ba308ca141c2a3419181be2e9c0c580ab171e01e45c680150206008c014802f004a2e943d9845f172203640d880f9168e056c0c884c50a8e141c5d180870d55064606f8ba701562e3c0f48ba100f22e3400a81031a121cbc04383e117462e7c2838c908317008c014802501b603a406c845f1749037e017818b172a064415486b903162e540c882a900f22e340df81e9174213240558b8f0236046400a8103005e2c6435f873501be348c0428087001a2e5c5d183c3065215fc6bb82450ba60c0c31e40df805e037a0c8c18b172a00bc0c881df04122e6414e80df81be09062bf823e83bf2e740ef81e91742040c03c8b8d03222c6435f87351a16062c5ca81bf099202ac5c7811900ba00540178d231e0600345cb83c3054615fc12286550619077e0f48ba1020601e45c6819116321afc39a8d0b03162e540df84c900ba00540ef8d231e062b720efc0ab171e046c1048b99053a35542bf80de8323062c5ca8333173208241748079171a06fc017824117aa08f20c5c27503162e640f48ba103222ea42c481df00f22e340df84c9002a040c06f83cd1a45077e0f48ba100f22e34081829b053e2e5c5ce82ed08122c620c8c18b173201e45c681bf03d22e8426480ab171e005408180250542077c0a98d2303220ba41768b91173a03ec1ad817303d5054e0558b8f006200bc0428087172e054c5d1419183162e6415081df00f22e340df81e91742132400a81031a12348c0ad82ed168e06445ce426b880201f2125c5890175062e1048079171a06fc0f48ba1099200540b3c5850175054e23385d104ca05f421040bb9c0a31541e140ab8176062c5d480ab172a01e45c681b7010607a45d080150206008c01480250542077c0a980d91e3a03ec07f8b4717222e940ad84491116298c2728ba682a7062c5d48079171a06dc04181e91742017400a844508ce11b423086b117462e9c5d2873506e2132414883ba817701e45c680ab172a02ec1768b9d031619dc5d440bb9732054c0558b9503d22e8403c8b8d004600a401280bb173a059c22284490ade03647408b470f422e420b3cb9901762e74104818b175201e45c681b7010607a45d0801502063d7c69140bb82a608240c58ba901562e5403c8b8d036e020c0f48ba100ba0054017802504d61aa43df80bb02ce1b1c39c84c509922e5c18b8ba7049609942df85d117460dc41d9840e84d707a45d08079171a008c0148025088a112406c8ba501f23a045a38b531721054e104818b175202ac5ca8079171a06dc0f48ba1002a040c01880d7055a0a9c5ce8b9705da0c6c0a980bb02d6113c27a8ba30c0e10820c5c0ab172a01e45c681b703d22e8400a858908ae062c1358b9904120bbc17684f9173909ae0c580d703d22e840558b950b1201e45c681b70206009414d829f172e2e740fe8f6506360bb414984c50f722e9c37186c7076605aa0c5c1e9174202ac5ca858900f22e34081802300520094161818b01b603a406f80d9174a0bb422f845b173a2e9c5d18d610f6d062e0f48ba108ae02ac5ca858900f22e340db808300ba005435786b119d21cd4177853b173209ac0c58b47002600141e1813b19c114ee03c8b8d01562e5417782ed173a07a45d08457036e0054041805d0d621cd435787670d521b1c1618589020600c4012835b062e18040b585bf09ea2a9c5a382c11bfe03145d284211ab22e8a177c1e91742115c03c8b8d036e005404180ab172a162468142c383d22e8422b80ab172a162403c8b8d036e020c00a82e91a06037e0f48ba100f22e3408180230052009406d80e901b22e9422f845b174e037c5d140ab805e02ac177820905862e62177c0ab0a7600bc2a582a305520a745cb8b9d17320bbc05d454b815614d229dc1e9174201e45c68023005200bc012844508ae11542248ba9174e2e9415586d31a96091406c80f900d62d1a055c02f015614de154831d9b1208f20b3c079171a020c0db8103002a017435486c714c2059c5c8818903dd02ee03c8b8d010606dc081801500ba1aa43638dc10636062453081ef172102ae5ce816303d22e8403c8b8d004600a401285370556077c05d8445089203645d28e81015603fc07c8b910d2e2e645a386b51a7a056c17480ec817701e40f481630a6e0aac0ef857f171a06dc0418ba100ba005408180230052009435786b10ee602ec37487350d2e32c418e8b19174e11b406c80ab07c60ef41b88ba3151e0d3c5cb83170ba235da29bca190b8e166c31b811c8a2711745d245058232046c2cc44f9853e0a945cc8b97041221f227bc3fb00f905762cb815c89cb0bb406a44c780f22e340118029004a36fc07f8b9d1aca0bb45ca4479994a11e21b5c03f01d221dc2408ba308463b8a0f4c1e904eb0ba418a8b9a83d301e45c6805d002a040c01881e9088a11a4231845d08d62e9c5d18ba5175206fc04380e90d62348c3a584c504ea0f541ed83f3173e) (ReplayFast.packedGroup 6 0x10c5c8802503be02dc0d981af173a2e3c50f830483bf006409380431722077c5cc82090c220c0462b8b9d1b6a0982180c05f0032018c00a87010dfa34a470182311dfe2e8c0fb8b9306f6012401a41df8032049c031802501ee359c78e8b97053e1b845ce86e70e2e1d940ef82ed015a2e320efc6e10dce1c5c371873901ee005401286e5069e2e3c18b818709ea141c5d1845307ea31720bfc1df02fd0bbe0218b91002a315c5ce8cf517350b0e144844907c6161424287471a3234a46db42bb88ce0a8478e42a580862e4400a854919ee2e9a148c44907ba364a0c5c043172211242368ba71d8e1524242413f97422e5414480e9088a07645d4846708da2e8c5d382911b5e005401281b5037e2e445c68043027e2d1c5a887330e6a33a4350818b06dd09ae0da8b9082a32ea42368ba700c203a422281ff040e2e4c5cb828704d6186c0a8426b846a37b2120cb990c360824235846317522e8c11f81ff040e2e4c73f8b96846b06fc0e08d0083d3083c5c9803d03d211ac2318ba917460fbc3078877173e0dcc1f983d5099e35545cd41e98322009476d402d88d2309c1f784d3173e0f64635803f005a2e8c0f28b990c3621da0f2c025032235920efc3170695074e0e98d7505d22e641048015004a36245ce835d03d2077c5cd82f905f60bcc5c68efd03ca3ac20f4cb9d172e022c5c78f3b06361fc20efc1d31aea0ba41048015062e0b3c1a587150dd21a6c6878efd060e2e320e9c15b1de106465dd80fb172203fc5d2818f97360ba417c82f5171a074c5ce418b85d205320a9c471051208242bf8beb09be2e8a0a0c55b0af504fe00a8025023313140a740ed81be2d1a056c015004a053c0a684c509c60ba45d38eed0f821b9418b84f50159037e0708b9101d22e940128d1e81770a7418e40ad830e2e3a055c02500ce2d5c5cb86970e6e006406c8d6505562e645d4861108a61fb2054c3f1173e00fc00c83db08ba01a401280d90f62121c06d8b991dc201cc2df86970e6e2ec203fc029174e11545d0845117462e445a3815b07ee122c2188b9f07da22a203cc0ff031d00a65c88b4702b600a406a80ad016e019c035cf23172900a600c802500520a846a5402997222d1c5cc8029088a009406c8079172a1a040358b470052056c076407996a60352014c2ab055a2e545a98b9c802b00c40f48ba101562e3c08c811b002a111422b8455089e2ea45d38ba30a0e1cec210401581562e3c03c8b8d002a040c0118029004a037c5d381df00fe02a45d4815308da036405d8ba51d02360c07c8b9117322d1c0ad82ba817704fc05d8b90827f07a45d08ea301522ea406f8ba700862d1c03c8b8d002a01740ef807f0316054c0c88da4817701fc0548ba902a6037c5d3818b03be04fc5ca81e9174201e45c6805d002a006c0d88a4f1a362d1c68c826a815301fc06f8ba7004602ac5c780a91732360c5d281e9174204fc5ca85890316077c03c8b8d002a02ec0d88b9100860f7a054c1e9174204fc5ca858901be2e9c03f818b03be01e45c68015004600a405d81b11722010c3d98b4719da2e9203fc1df027e2e540f48ba100f22e3400a814100fe08d45d48589046e2e7414f82a517322e5c0ec86e1174a1bac39a8ea514262e8c6488b9e80ff035c0ef813f172a037c5d381e9174201e45c68103015203a41048ba51732131c150829b02862ea45cb86bd0b1201fa11ac1df027e2e5403c8b8d002a040c15682a7173a2e5c0de82ed1af105060ef813f172a037c5d380ab171e01e45c680150206141c5d18087028208d45d482ad173a06f46af4235828202ac5c780df174e141c5d184f503be04fc5ca81e9174201e45c680150b1208dc6b48b9d0b860a945cb414181ae077c06f8ba700f22e3408180a901d208245d28b99098e0a8414d814317522e5c35b87390281077e09f8b9501be2e9c0f48ba1004a13140ef80e90412062c5d28b9901ae131c150829b0a8e2ea45cb858916963cbc0a041df83d22e8403c8b8d098a04fc5ca80df174e02ac5c780230052077c0d881bd17222e740218681168e2ea411a87b3174a33b45cc8ef51d2d08d606180d7194605d46ad41df827e2e5411a82e903be2e740f48ba101be2e9c120813f172a02ac5c7801510fa398c5cb42418b1229c211ac1df173a037c5d3823514e1077e0f48ba100f22e3409f8b9505da077c11a8ba902a6161400a813f1a062e5211ac13f172a07a45d080150b12340c0f48ba1027e2e542c485f301be2e9c0558b8f006202140438809172e2e8c23285070842174c2d241df827e2e5406f8ba701562e3c0f48ba10062035c0ef8085010e2e5c5d182a70a0e10845d485d30b12169440441df827e2e5403c8b8d00ba005468d8d2903be2ea41538d6f172d077e0f48ba1002a162411a413f827e077c14e8b99041201e45c682a9173a06f45ea41df81be2e9c09f82a3172e0aac5d48085002a0a745cc820900f22e3402e82a9173a06f4358873d0282035c081802f004a0c042628546828302ac5c781e9174213d428387c3174504fe06f8ba701562e3c08d811900f22e3400a8103005e062c0a0813f175202c40a9824505d2348c0c8c1bd01a904fe0a0819103d22e8403c8b8d020600bc1618b4707ca14d42bf83c10e6232c411e82e91dbe04fa0a0c19101be2e9c0558b8f03d22e8403c8b8d002a))))) (q (q (q (ReplayFast.packedGroup 6 0x37e1438e78805700ac5cc40ad869a06fc5c6407b831e2e4202fc3e51d7d012e7a98b908057010c5a38015004a0064015857f00962e540f2820f00be2e4c01e807b174216041f38ba900e6119c236869717462e9c3958b51173613247728eac80f70a740218b4703d2144a025c02b003200942c1858517522e84150871c805700ac06782c08057012c5d4801900862d1c012807b01be2e542cf82970056359c06c8b9701da0a7c04286e1173a1b9c69487170eca039c0568b8d037a0bb46da831881cf010c5a383ed173e309c6da8ceb174d037e03d804b0032010c5a380251aca111407a8ba10b8e03a45d2845b08be324c5d18ba701ee1d745c980df01cd03de0218b47010e0f9c11a80df0d1103a60218b4707ce006400a80e901ce2e4c3ae81ff0cb235245cf8291007e1cd43508ebe81eb0f3c1e484f080f700640218b47004a01ec5ca81e5053a083c5c9805f01ce2e843d881e91749039e0218b4707ce00f42228015004a37ec0398ba30d2e11943958ba707822ed47788eac80f7012c5d48043168e009414b802b1ace2e5c07686e119f61a5c03d8ba108ae018203dc043168e3da40218b4700e600fc5cf837307e60f4a015c2970032010c5a3802501ae111402f806117421ec42348463174a2e9c5d1860f07de2fac01581bb038207f45c78b9d172e0ca474981f9172501861f38b5c80bf010c076404b8032010c5a3802500f20a845d280d901d21114235846708da2e845d18ba71ab2021c3998d1919d218246fd803d1726083c5ca8ceb0dc22e745cb86051d260ca419289968087039c2bf8043009603d45cc404b835e010c073857f00be2e8403d8ba90032018c012844907c6186c0eb82ab01b2119c0c58ba30e8e0dc46cd404381ce01ec5d481ad172a16542c780f7173203e45d2861b00be2e841f184490afe010c5c8802500962e3415284850e8e1d2468c87030782315c2628f571739012e0d68b9501ee2e6407c8ba50c36017c5d083e30892036c073857f00c2010c5c88063002a06c40ef84850e8e1d243a18d190e060ef414883c118ae00341b88b9f173a1dcc5d1804b1cd622e20efc0e700f62ea407c8ba501ee2e6406d857f00be2e840218b91166215245d381df051603520efc1b107c6112403081df0e561dcc00683bc83bf06c430d83e308921bf43a1877b05720adc24085bd06be078c2f889d514ba0f020d6c05f174203e45d283e3089203dc5cc80db01ce15fc0218b910512077c16140e780be2e840218b9101ce2e542c281ad01b603dc07c8b99174a0b0c144844907c6077e1528c0f18c106b602f8ba101ce2e542c2807b175200640218b9100c600940d681d7173201e415082bb174a03645d1844907c611b41b88ba7077a326462c41d7972a017c03d8ba90032018c01281d701b2118409f8ba483af017c5d0858500f62ea40218b91054e0ab45cb8b9d0dc232e462b41ad80be2e840738b950b0a03d45cc861b035d03d602f8ba100f62ea400c80431722018c012807905420aec5d280d9174603a422483e308da0dc45d383bd0a9234643a3847f1d12012c64f40e780f62ea40218b9105562fd4759884b1d5235d45cb801d1726327c042805f1742018406d80f701f22e645d2828704d21124296405f80f62ea4073805f172a1d14425405f80f62ea40d68b9900be03e45d2861b01ea2e4c0218b9103be1d243818c57173a1d1c69480e7018608242358025051207e473c82b7045e2e5c13382e903ae312c1ad83d707a60c9464341df81ce01ec5d481ad1732017c07c8ba50c360824235812707f60f4a0e8cf391719039e03d8ba9035a2e6402f80f9174a186c104801900c600542bf8597172a0a2407387010e0a34a43a5823103ee07e45c98049039300d4093c37306f62e7c5d183e91009039e0938b9700f62ea40d68b990b2e2e542c9857f00be03e45d2861b0032010c5c8801505de2e340eb8b9b0392039c5c941c980c60124100803505b20dfa093c07b175206b45cc8597172a0a242bf805f01f22e9430d82090dc234a43808e79172603d602484f680bf01ec5d481ad173211ac00c80431722018c01280d9050a0aac15382ad172a2e5c5ce81fd00be15fc1188d290e022d8c62b8b930c3603d427d405f80862e4403d8ba9055a2e740d982a7172e02140d68b9905562e5402f8285041207245d2861b18ae1c0437e8d290ee635bc223844b05da2e8c5d38b8d06f61bca03dc1270b022e842c18b950afe01ec0618745047d01ee093857f0b022e842c18b9507f601ec7348822839303e43c04127824e06be4848ba4824f049c5d081d9173217240938ba103b22e641f1860f01d2010c5c883ff173e0a440e88d19174e1d1c0e488051745049e093845d174a183c0d78b9913ca118c5d1845d174a03141e48c9b0d2a3a3c21e8e891f2226920d7c12708c62e8c0438043172211a45d381b508ba2e942a4860f01d21114062828d13ca203c1e484830d2a3a22093c019004a049c5ca81af173203dc6b241af824e2e547418043172214dc5ce81b306ba24245d2844d0c222e94409880f19c5049e00c812700862e440d78ba7036a077c5ce830317320824308830118ad0c0e0d78ba700862e440da84590032049c031802501ee359c5cb887d01d22e941fc849083bf116400c8043172200946408b99053e3c720d7c019024e) (q (ReplayFast.packedGroup 6 0x940768b8d036e06fc5c78ba7011611e2076c06101ab13645d04037805601845d081bd03820742015c0d5174a02ac0308ba100d200ac01b8b950512010c5a38209002a009409b8b9701ea2e7c01f83eb01ee2d6c34b8087001633ec5d1822f08c60ba473b80ed173903d609b8b97011a03545d280ab00c22e84034802b006e2e541448043168e082402d802506e603d468d80871746118c73b80d9173a0a9c5d481190afe0c4454c83db1951046601b8b950b06202207ac137172e023406a8ba500c22e84034802b004a046407a83d31cee03641e88b9d054e0c4207ac11901aa2e940558061174200ac01b8b95041211ac2318ba91746184c043813f07aa15fc07a8b61173904fe0158037172a0a241048043168e016c05580611742118c5d180870d621c6c06a8ba508d62ea43098c8504ce035c09b8b970bfa16fc26784d71bdd04de06a8ba5015601845d0802b006e2e541448043168e082402d808510fa3aac68d857f0ece1a6c07b8b9f06e604647288ef717462ea42e186130bf904660218b4701aa2e9434d80f7173e01841f98ba081ef00fc1f58ebe81ab02ac0308ba100d200ac01b8b950512010c5a3820900b6009422e80d5003203641538b97010a03dc68d887d0d3615fc6fa8c95173d03de06a8061174201a422e8025003203641568b9d038206e45d3877d171d03d6055802b006e2e541448209002a009468182e901db0bb47a340d581da03545d18ba900c22e8422e80ab005600dc5ca828900862d1c104805b004a18442c1850315022e740e081b3174e363c5c840ed80c20fdc5d040d580c22e8413d80370afe358c01b8061174200ac5d480d5173a0dec22e80ab172a0a241048ca9196a131411b8b8d09c61a0a06ac061174211740558043042e2d1a055c44500c22e840558ba7089622945d240ab9b6a2ea40558b8d016e01845d0802b0412010c61384d3173e03545d283f70052182c74a40d580862d1c05b8061174200ac01b8b95088e0fac5d1815318d502ae0308ba1002a00947804061802a009403080b701aa046405540e785d2005401281371e8d01860218b470056082401b8b950512161403040df802a0094262813901bd02ae06a806501ce113c22a8ba301562e9a073c02b006e2e54144820902cd02ae0558ba508be010c5a380251a1a039c1ed83e118fa1232073c02b006e2e541448043168e082461d8ba9054e16145cb86e10dd633ec39a8697077e001c58840d581562e940158037172a0a240218b4704122e34073857f01da2ea41f380611a5611545d18ba7005203d406a82ed1bce1b9c67d8cb10d2e3b7c0018b1081eb131414981a903d903b60218b47005600dc5ca8b8d01562e9414482091876115c12583db099232745d340e7971a00ac01b8b950512010c5a3820900b6039c5d4858908ae092c4048ce71a061dcc002813b1ca5039e0558ba5005600dc5ca828900862d1c23085851a562e8c5af8b970dc233ec34b8df5173e0ff4218848c81570edc0158037172a0a240218b4704120094676813f07ca11245d480ab172e023415380d900ca2e3407387c501d3016c3b98d1b16b6369434b8d29000a01d409d822e81cf06f40748b9c815700dc5ca8043168e00ac6768ba9076e04fc0558b9d055a039c0748b8d1b92022c5c781bb1eb503a60df8f5a81cf00dc5ca81fd010a11240218b4707ca00ac144820900b6005401287731a36369434b8d29098a01d4117813b01bd02ae01b8b9503fa02142248043168e0f9401582890412016c00a80250156346c6d28d29098a08bc17680df829e2e32055c44900862d1c1f2802b006e2e541448015004a06f45c680ab045e1bac67d86971622001c0a784c51bad02ae0de8b8d05d22eca01bc03701ce0aac5d4802b01562e943098043168e0fbc4ce403781ce0aac5d4802b01562e94309844d05462e5c04282a9173a0a1406480670412010c5a38015004a0f6c06f8b9303fe07645d08037174e00b42bf83cb047605545c681bd16dd00de0218b4700b600540e082430ee600dc3a181c88157039c01580ab05562ea4308828505562ea41518b9705522e740748025049e39f437e8c5709b903a60218b4704120f6c042805b002a16fc2e18ba319762e7c01f80730d2e1a7c3818611056e315c133824917362e446bf8b8d037a1dcc22c8ba7189e009c4bb40df810a016c01e826903f601cc34b869f0dda1c0c1268d3301be0ad41a285f70ee502ae07382a3172e0aac5d4802b0412010c5a3861101562e4c37f80df0b7e170c3808ba30d3632ec25840ab8056039c1558ba90c22010c5a38067002a07fc0558bb9173e0fb44ce40ab83fe00ac0218b4701ce0a8c5cb82ab1752035c0648067002a2e8c2e180ab1bea2e7c02b803506e60de45d085dd07ce266a073c067004a039c5d28d0d174603b40748ba081db039c5d28067004a117407640e981ce2e94033802501d22e9c22f80ed80320362074c0e7174a019c0158043168e009400c80d908c22ea42c0828d1a5602b60568b9a81cf019c01582af00862d1c012801907de03640738241174207645d4815108da119c1228ba717460ba411a8ef10992079c5a880030e6a1a8402f40e780862d1c1f7802b0c36039c5d083c91339039e2bf8043168e0fbc015861b004a07645d4846d08ce2e9c5d18d591a321d1c62c81f31721) (ReplayFast.packedGroup 6 0x112c016815b174e2e543408f23173900a600080b7001a2e3401580db00862d1c1748029172a012c07d8b9102b633c2025c00105d200a45ca804b08962e9c238800f174200ac05f80430202134c517404b801a2e340158043168e2e9474080ff17221e845cc402985d2003c5d080b7001a2e3401580db00862d1c0148b93005a2e9474080ff1722056c0568d0f03a639d4381820700962a745d4404b805600b45d280ff17323a045c8800f1742184422c8c57174e0bf45ce402d801e2e840218b47089611345d38ba90b2e00b2014c02b0186003c5d081ff02ba08fa007c00d171a00ac021844908ae11545d28e8100132ea40148ba6800300245ca80010056030c0128b9b05ea33fc092400b83f63d12004c043168e00940258b9303f200ac06d80c30002018434b8cfb045e0ba400586ed00122e647a28b97046200345c6800f1cc62a0c0db8b8e8017012c5c981f900c21a5c67d822f000200ac06d8043168e016c073800b0ee501860258b9300862d1c01e800d171a00ac06d806f00e6056c5c883ef1d01012e0068b8d005602fc0218b47002a012c0ad8b911d0201ac34b80f7173e01843758d2919d21cd40368085010e2e5c71a8ba280db010c5a3802b001a2e340ad8b911d0203dc5cf80db00b6346c77480df174e309c5d083e51b46017a030c02b001a2e340218b470096056c5c88e8100d61a5c07b8b9f00ae01b43a180fb1732000406d8231045e15fc073813b00c22e84130861b024e0fcc77b8ba880db010c5a380f7173e00ac05f80bd002a07dc002803500be0dcc5d0406b8002010c5a3800d171a00ac06d805b19f6002c3b981bf0cf22e9a005c0850106002c5cb8b8f04f208ba025c009173200040068b8d0056010c5a3800f009606fc0d88ba717223a0403586970d4233ec3a5806d174233b4538406d805600345c681b117223a040df8ba7036e2e3c00080c5017e02f40218b47002a37dc0368071173e3b241b5407180ae0dcc01a81f7195608c4270857f1b3901b6015800d171a06c45c88e81037e2e9c0218b4707d6309c5cf406b805600345c681b117223a040df8ba701b6010c5a38a5900ea2e7c7518c271741012e0048b99001a2e3401580db018a010c5a3805b0ee6346c670883b0d2e34a400284c500ea08c41ed83b90afe0f5c5d0400f801a2e3401580db00862d1c0428083015e2e5c5c7827919e10026000800d171a00ac06d8043168e03ec5c881b119e20ba4004808501063492004c00d171a00ac07d8b91036203fc5d280db018a010c5a3805b0ee6338434b8003007e01d46848b9f07ca02ca000c00d171a00ac06d8043168e2e740de8001173203ec5c8815b009601aa000c02b01b6010c5a3805b001a2e345ce81bd0012346c6948d0b0ee61b5c34b8001018a00dc5cf804b172a0bb47918d03081a0454055857f00da003c02f8edf174213146ce404b8002010c5a3804b007a2e4c0ff802b018608f2025c001001a2e345ce81bd00862d1c02d802b01b600243b98697002a00946708f5317220354740403780862d1c01f802b01b6010c5a38015004a03dc0378e8100950026000800d171a2e740048b9505da1fba004c719000300345c68b9d037a00ac06d80bf00862d1c00a82e9006e2e540458085010e00245cb8ba3040e01c45cf8bb9172600047408b9102b602b2000c087174600ac0418b8f00120004174800d171a0314021847100f6040406a86970d6a3b7c2628e0117422c641498ba681ab010c5a3802b01b636aa056c13d19de350a038c08b00120004174800d171a06f401580db00862d1c0568b9901fe03ec5d28b9107d6056c7588070815b022c0418b8f010e2e8c0428b9700120ba40068b8d037a00ac0218b47002a00940568e811722056c1ae813d1a2a1af40c486e902fd02b6157802b01b603140218b4708e20fac0808b9b05e60bec056869f0d421c0c3a5861b09020adc211826703de30a462486910ba6226c31e40ad80860baa045c2e9001a2e340de802b01b6010c5a3805b0ee6346c34b86d71a1602ac03d808b09622e62055c00d171a06f401580db00862d1c02d8015004a2e9474080ff17222e6469e835d14c22e3c78b88a6811700345c681bd00862d1c01580db017e02f400a8b9b05e60bec0458b93007a0fbc5ad408b83fe352203dc02b00862d1c07d807a806f00345c68b9d037a00ac06d8043168e3c8c174800d171a2e740de802b01b603140218b4702b62e4474080fb173200dc0458b9f1c022e841f280e90002002c6e88b10811700fc07b83eb16b61a5c0058cfb045d00de006822b0cb60b1c189400d805600340768043168e00dc5ca81910cae134466f8d2f1ce200de015800d01f62e4407f8ba501da131426c84d517422e9c22481b500c20a545cd85391739003607680d501161a5c5cc8037172a0a2407684c50b0a13540068ba681170054012814d173200dc5ca80ed098a0ba45df828900862d1c015845500c206d45c88e811d46017c20680071bae1baa030c02b01b6059a01bc015004a38b40a6400d88aa1cac01580db00862d1c02d83c107860f940068e8104d61dca015c061174200ac01b8469015a2e9a01bc0611742010c5a3802b006e2e340de8b9d015600940db8b8f011601a40df8479174d00de01b80ed802a00940a74037806e2e7401580ab00c22e840348043168e))) (q (q (ReplayFast.packedGroup 6 0x260a149c0350836046c2b0863c849b2b3c5438ac1123209345644291878e141401a41a3998209ac16f82f30092327c0618ea90cb203e405e8ce519420ffc0ff80630522165c0588c69052600d425581a285270ffc0248c9f01f2030c75482910b2e02f40ff8063198209ac17980b118d20b7c6728ca10cb209cc0d1cdeb091210f408a88ab034623ac32789a08523018c0248c9f017a030c7548cc104d60bcc16f82430cb23602121c63704850a3e2a38682822b109c08a828f175d09ae6608049193e030c75480bd03fe018c13582c7016231a417180f509d90a3e2158c0884d733040248c9f01863aa432c80bd00c609ac2e3859b05c61014094828e84d733040248c9f01863aa432c80bd03fe018c2c883c7109a09ac171428f99421bdc5f841d99e16168c36d81d906a20cbc210428793da2544159898e846b0ba413382350c222f0c0208c0a846b0ba41338ce519b233fc11a898c850b0dd41cf8b17083509ee656823e80ef042c03b814e84f30be46604275897e12ba139c4ad023909b60e683270da909ae03180471be109a624f84ad0265065e0ee819684c30d0c3858240849f0e7c6e2424d9f161dac514424b8c7218dc0a4811c80e701cc15481d0848b14847834243823a1012120c3431a0906566c2876d0c860e2c23b81190aa206542174237846e30ac3088c46846f186c3078c2c846b0d745e28041180108c654a85e1152d08be11788d70bc2236a117c5e70bbe2352116ccc9098508ae769821789aa083e6f48e5880c314ac23d80608413145c27e41e788222d3a017c02f03cd081e1f78eae81bb09dc66a4039807203720fec45b086507ee163865c83ef018c51e41f185a621ba0f6c63f1c3507a619d8e1083cf006c44040978a46025a0f2c55d1df1077e1688f4883b314245e441d786e60df426140758a0e01d20eac05319ad074e2838ca683a318cc5bc41cf8cc60d920e4c64719a1064e0f081928043147c01041c7892631d20ddc1e31e3d06e616282f0836b19547a782cf06a6399a0d9c5591c7501fe321807e835f14940918c151cb506660498198835b127c79e8da683232fe45be41718a8205c20c7c6031be5062e32a889682ff15842b2826482cf17c4736415b983e2fdc0ad8b7282bb18ec25084a31912050425f82e482ab0b1c448415380a200d20a8c663058a18ba0a6c53f094a38da02dc05d00b6058209fc45f087d04f624f84150db2130a09bc39f0af9049e09388fd066a23ea093c33b066e240a092c33f067227f208cc6431c9504562138c02803b00740178132822304b4094840480bf017c2248f1a81ff014c02781a881ef071c0f880c306b503d60888e8c81db15d46e2855d0885039e1638983071d037e71382230af503561118826817704340c040a3809a028a05cc4ad09563222004c0090b5e02e42db85b1163902e62d78b250ada16bc2d540b78066097413182a708f902d641684570d1902ce017801b045101f6024807c815f198c19c8ec4810704b404140ad825a390a055c84f05c902a64188578813b0ea4261408b8ab23e7a043c6230c3e14943a8408587963c3a041c2211c8501fe29281230ea101ee2a2879480eb073c39f40738c6618ec18640719096175a037c0d3047d01b60f18e4880d72ccc59a8e1680c314642f18407085a2f32025c25b1b763712021c3fd098500de24b838d0a4612ca016c01b02522c12014c0350ad2096c014402b82623cf47214029882a176a012c22102620b9200ac9230a4a148457a4011817e336c07e8bb9087d003e7c28f7915e9003621c844101e60282005c5eb0bea155c13640098f922abc3e68ab68007022404e89a2800309d40058b95001a2e340218b4700122e440ad80010056036c00a801117320a1c1458003172e2e745d0820707ce01d4007869719fa2e3a008c00b172a00040068b8d005600445ce8025172e136c5c981ff017500960088b9d00162e540068b8d00862d1c0048b9102b600ac06d8015040e003c5c78d45007a2e4c67f827316b1004601580ff174a002c5ca800d171a010c5a380091722056c00080b9016a036c14c81d5175201bc34b80111e59003e74d80991cbd002e0068b8d00862d1c0048b9102b600ac06d800b1726350c34c86df00020a245cc82bd04ce0852005c00105122e641478b9704e60af2004c001005603ec5cc828b173a0a1c5cb828d17520a245ca80b9001a2e340218b4700062e8400486971ebe3d02004c02b01f62e640018ba100020a2c5ce8289172a3b0479a400380020a2c5ce8287172e0a345d48289172a362463c4001805602fc000800f1742000c7408a2f089611ca001c001008600b4015810100122e8c5c8800f174200345c680c3168e002c5ca80030d2e1ad467d8025015201fc5d4402599523944262857f1e4a1ea2004c00d171a010c22984510011000e5c8800b172a00345c68043168e056c016802b020200a4000800f1742036c037803707ee000c5cf8c950c8a15fc2628a5519621ea2005c0290056030c6e9800d171a010c5a3815b005a2e64014802b01b6030c0128d430d2e1a7c376870300962e5c5b1800b1739012e34f87030d2e1cdc0168b99005200040078ba10056036c6318c790afe2ea430882b704ce168c2df85f8805b000405b800d171a00ac06d80c300862d1c01280ff01f608b45d28b911752) (ReplayFast.packedGroup 6 0x4bc27640cf819a02fc0f9806700c62d940348c23102e01b401d84c109da0b7c2628c17007a081c667805f0d3216a40098f2680cb033405f81f300ce018c5b280691846205c3fa81b100760ff4610803f06da019434c872901a202fc2478423072216a40dd889280cb033405f81f300ce1fd41fe8c2100c62d9400b803b01a2033c01c8df5176e307424781fd151a0afa02cc4f502d1008e3f9805900ce019401180cd017e07cc5f640238362201c3f9802300b3078c4004023819a02fc03480650b0a07cc5f940178fea06c43f980cd017e01a40338023002e07ac10484e9026620043ef81e100b222543ee887b02462f5c2c28bde80b31fd410488010fbe14843f981e1067a13a406680bf03d606c401d80590c7e039411986471a4e33443d287ad0f5e1b443b887251c2628a42a88363089603ac14581c101d23b1430c8c8502ce355a119c7db024621d2072c7f5041220043ef85210fe6078419e8023002e13a409980cd017e07ac01d806900ce018c5a68bd717be08d47158a290aa21154072858516f61a146fc8d270c9608ca11ac7f5041213a43fd42098fe601b403380650f9e1ff478c88170fbe0c5463a833d058e1ebc39283630682195418940e980d2019c032806316722cf459b80e91659076631d84c28363205c3288f11036220420dfc661147106ee2d986f8836316cc4014191813e0a0a0adcebd1f01038e19a824080db01b43e740e181c2038c693406d84121fcc0d88c31032206ec03681d9106d01b63e3806500c62ff4033815b07b631bc3d687af0ee21c94036845509da2ba4400887103c614542978bf116d2154417680e5046e0d9a036cc6f0f5a1dc42768ae9100201b443841bb8fe606446188bdd023e06fc400851d1c5606ea0e8c2c9071106fe0d884ed0a5206446188bdd023e01940318bfd00ce056c0348c33100214740df865309ce125425a87550f5a31bc2c285a1107906fe034806700ca074471f419198622f7408f806500c62ff4033815b036208241ed87f310f6064416e880109da14740f18bf116d208d42948455037e30cc76187cb00ce019424a81d1096a210c3ab82ed0e4a0d9c5728237851203a211acbdd023e06ec3b6874f0fb22ba4444419198621fcc06780cd00ca018c6e78caf10860d6c4248343032106c606680bf03e608243f9806700ca018c5ee8bfd09d204bc40081e317e206c443f813b0992210c57683090cfe3c4a0d8c0651002078c5f8806317fa019c0ad823503b206c466887ad0ee220e43f184c919b908d609d82ed0fd20cf469842098fe6019c032806300761c3c11a83871862082413387e50fa60cf40ed815b17e208f441a82ed1a61082642e8209023e1c3c01d84ef04f208dc3d24279807631bc0ec8834846f1d3c3ec823684cf04bc76584c2847b00ec033806506122b9c1a0823d067620745668dcf0446219c2d48864847b00ec034806706c61c843d389ef19a2191c433423583b208d211bcae910c108d6618806500c6082411a885d09822dfc5fd87d2846b082408f870f007620d43258cd10f4a1d3c23a84b710c2125c574885e8413019403189810fa5076632a8f12837b127c1ce84c283631924325883882070cdc19c88fe81b718e431a863b0b420eac2e3405780ae378205ac5d50bb60a9c6a04097874e2e2203fc55f03fe15da03ec07d0e821f5c4ef407d93da1f544cf4077808201f202ecdc51c29010602483ff0082330464f80c31d520b7416f83fb192e196403b8135061a3b3c3cd8ce504fe37ac1a98d76808307fc020804904f5010611e81ff07fe325c02e847105b233fc65080770092018c05a8f6f1c320cb41518cc502c60a441748659193e339406080c503b210f40818aab0b361e6c70a856304ce268c197807f0d0614a42a384e9122201042f6874d01b6025c4908927126624d448b8143880e3cda04bc63f067a3b143da87bd0c461d6c3b884ff1452271203fccc515561e6c32c859b0ac60cbc0ff89a31c2a11c421e8213144e3d8434185290a8e13a41268097119611ec4978a9115ea3e0c19e807e8207163c058826b18d213b204bc8df15fa2c945958097126d0106238861b046e183c5f28041178502d6660823d03fe325c16c804900c608ec64f8ce5017a02d4135855902fe0a5a07cc6410c862bda06dc8c515122a5c5458a851216048c2038208812f048c04b405d816a012464f80f901b602f466082e919ca325c11e81ff07fe0b6467f8ca10afe01dc1ed8063098a0f2c13585590b1e10143cd805d020606c40a186bf0e6a06f45f38b7117d106f61338049193e03e466082e919ca325c09a8041046a2f0205ac049193e02f40ff83ff00c613b4040cc690985017602e8c3d177a311c61c8c411856020414681bd016909ae4c58a1a847b07fc024806305c60b1c11e80c90556171c1e3884e834718f40a9c4ad095600d208aca6715360d0c53d4077822a330417f82790092327c0618ea9017a07fc03182e30216054c03b4115998209ac1798cff0092327c0618ea901f2031405e8ce5192e0ffc0ff80630346076421e8115053231a414989ac85330ffc6728049193e03e40318c97198202f406180c51d5209ac67f82f3034607fc0ec8115087a26b4149811b006a01442764293954226942d989aa83b307fc1488659052a07641498e73052f09fc3cd42958702)) (q (ReplayFast.packedGroup 6 0x23cc4ed807d01a2006415c82c7057e206c2f6821709d200941ce8271002609a409580e6842f085c03e42bf81a201f447982b914ea0ce433185210b8a2c042748216857323cc15d89710cc60a420f8c791046d04f60f8889681a301f44e88217027a0ae431f82c3057e2b4416885ad14e617a4549893101a228b2168ca75126628c458e85f10c8e02ba15cc2b9042d04f648a85210a2a0e7409e89248587102c6248058857f13a41ce813d057e16b4549893116162bfc0f08108857f24cc138ca75160209c458642b980320b1c01289db081637ac11c815b0b31085e4da821713b637ac1e584ec845f24742928928842f0ae44ed88f3057629d410b8b15057e2c3210bc655045e06bc580853f0796129410b84e6857f065c46b42bb8bbe277215cc9d111e60adc53a89050cc631b409188d6856f0a4432f89dc85230a444c342b581ea3cfa157c4a704690ab60868132801b104c00642ab866e28ea154c4170ba90a8612482a080d7024c03542a58492172a150c40709360594191850084e30594138429f999a18b41784299893a08d214bc6170c2a064a149c651046e18f2148c52103c218fc19e81ed0fd61c9430d83688027130c00984a309420a36110821b006903a629f80e885131944301868284f7150c06c4043808606a20dcc34303c6334c0dc40cd8f5e1c943d2870d14de2a9453e80cd148509e630186ac84d7233c0d2406780ce29a419d89f8848f31440d2424380720c4a040c01d05c900160028080834700140d14153800a054a120c005048508f6002826a83ab00140ea415d800a0572025c0050095035600280d48157001405540b9800a02e206fc00501bd03d600280f4846f00142024235800a10ea088c0050221039e00280e6800700140014233800a3522115c005177101e60028078843300141974215800a21e2104c0051c4d081e0028dfc83fb00144d141fb800a21520fcc00503f507ae002895883b300144394155800a05520e4c005109d06ee0028832836f001441341b1800a21320d0c005090d062600286a482f700147174169800a36ea0b3c005191105860028c8c81b3001406c4035800a00d20adc00518d104e60028c708243159c643410b862a22ea084c52b038d03a6329822a81c3058c58f40d185663a62067c2f717c503361a1831f06c2091c15782b31baa282204bceb70c463b12036c09f0501019e19b833513fd019616a825b065500a632f899b00ce156c014806509d6129429f814d1c9e142a033c06500ce14fc01484ea80cf0024328860300ce1a0a031c00502a62f3c01a402980ca033432f8029156a033c32f88c914fe21a4032806d00c6199c31586290c3e199433481ed19a21b0c34987a3012e1d6432a8653160e2914551890f02760bc41a481db02be132c2668161068e048422a80e116b5033e32f8aa90cbe019424f806d09860e1c031861f0cca189c72182130ae21ddc3d58cd1156900a60028065093e01b45e580630052156c4bf8f671d8613c2014c06300ca127c5e5806d098600a41ba8e210a7e13c2014c00507622ffc0be8028819b00ac031409780c6001424f84c31796025c4bf83ad1eb23d9c01a863d02fa0e0a036c06d09e102fe0028d1c80db0194031802b000a2c7c0bd853f1df638843298bcb093e0b2421d8ee71da600d4679820d1e99019e033806305920194339806d0ac218f4252849f09d501b60028673133e019c0318d73059201944ed855b1706087c11381a280d3180c587405f8106017a033c65f13350196330899480c7198c4b6405f800a30dc718825502a501662b08e0e808726bc0d5403f800a04b4429403d81f6362a01dc10b029d00e642c814e804718a456a401784462eb2009c1d905c9001e09781d91c3d00163e7803f00461fcc40b87f50362033405f880103e6078c0028471000e13a4009811f002e15443b78e2b0f4e072443a40178a3a1fea009cf310025001e00287f31002078c06680bf03e6008c00b87f501a213b407280430ffa004c24f8064800b1fcc40081e3019a02fc0f98023102e005c00280e50ffa31d43d6877100261324003854e802701a40318f2916d5001e40b88010fe6078c00287fd18ea1ebc39280230272033405f81f3007e00ec03184490992071c336836916da3762002c7f31002078c06680bf03e600fc0d8806900c600147988b6a800b131403387f31002078c06680bf03e6008c00b8189007603440348159000a1b7436f872b0d8a1a6401c800717c2310461e8bbd16a206846218c111de606dc0848058800f1314036803b00d23afc003803d00262f7c16f8c18802711241dd4005804605643fa84e9098a1fcc40081e3019a02fc0f9803f00da00ec06780e9002600140fc805f17c20b7c60d40e9807e200406680bf03e61fcc0f180670fea13a40118159019e01b4074816705be056c5f041679836056e22485850fea13a42628817036200ec68b815b10e903a601f8801019a02fc0f987f303c61fd4274802302b2033c2628817036200f410a82190bde16a46678875167e147443640cf902e06c403687f300d22cf45ef82df183207e401e821504320cec2f785a918da21d2033c7f500d2018c5e340658a8e1324584403f8046005c01d87f3019a02fc034806700c620040f981e318462d940ac8bd700ca30940678c21007e0db402f84c501cb) (ReplayFast.packedGroup 6 0xa74109897b0042009c167802700ce07b4014863f012e28043c5866f1d8a1e9437d864b051a1e4c4f84097804e019c0f68029084615d406683870a3a025a14ecf3300f90a366378a4680ff008414081ed005224fc4aa88e90c9601fa140c07d0b720a04010898d05d60a344a78e8712cd0a2e1458335067627ea145ca05066e29aa142c4a902cd0a066328f3284d323dc19f894e819b009c5218a9f019a31ba0fdc6630cbe29da0f6c1ed1566179450641ed8bbe17ac50541e9867e0cf449e41bf858a0a820d7c65f1d0d04d6010896080ff0cfc5ec4021804204d403f81af0742195400c82c7043e089c0ad863d0aba057c26141af874202a203fc07f026a008400c8271058e087c11381e880ff008409a807f035e09c2083c573020d011663d8045035506c61cc857481e30a0413e80f1014505ae75982aa82d319541a98f4d1d6609a2087c10f026504d603f84ec81a306c42d6828a80ff008403f80d109d209c2068c49d0ab2221203fc021003205a415c8135058e088c0758155095206fc0a4807f05be0a5c08e816303f60d041a9827301a206c42d68c6481a30ae40b581ed0dee1c4406888871d8a1894323832112e507ee00c8021026a05a407584a902920b1c10f822302aa01fc16f811d02c606fc14b857300620ae4113865506263acc11f884b1e9a030c0698e0703e614a429f8ca70306039c052843908e207ec177827386760cd449d41fb955a288c24c84ff0ebe383432381b185d209ca09ac4f30042006416983a5026a05241048576826b0064279816900422e0c14b82d3074a04dc12c82b9026a0d041a981fb0dee05ac19e833511c905ae6a681ec826b0064279816900422e0c14b82d3074a0e540d88387026e096415c86550c7e38f41898eb30aee3d3431b855f041207ec1728d551096047c08680d7053a381c1428eb504fa14a4443812702d63b1408c876d0c8e2bc409a854c85a715f4010416989e6195401080190ab20f2c3e88f0f047205a40aa8f9084b30b4c2d6825913d10b4e1698b270bc62b6a177c2ef0c3e2af455d42ef8c7e3b143de8d3f0c461d8c27f89c485db0e9c2ba42eb8cbe27a2174c5df0bd628ca169c5df0bd22b62168c2d115e6147c55f42d18a3a3e72167c2cf0b7224fc4cd824912d90b3e688894e858726dc2d689ba857f3dfc45442bb821a32fa15cc2b9131902a600c8579015202be2ae80ae857316b44c442b789b2100a155c23f053a09f214bc28d0b5a274c28e89b6851b275c28e89ba8517319c4a74273964e179451a427184e226644ce42718b7216c44f2426f866e24f2020c0410af107a60ad8aa0835f156432c80191f220eb41cd8f51035d03560af80d480a3285c00c85750c6e18c402841c18cbe1e2c7458f54837f156c3e840719d6601c20cec01902d208242ba40918122147428f89a0812302444d9416b8e9e1e2c25c8a10826b227c0ed81e111a1041e25d863c80ff18e4318807e81d7059c2ae8154815f157c0af407f861e0c3403f888e812733443d787250f5a1dc43d286d10f4e078c31f8521067a33742a88d2706c6112c07581c1051632146ab86a90be2024c0f486c7015e06fc0ce810702d5049e093813506720cfc4fb4215893a139a0b8c4a502e1077e24f86d8838f056c31e40918a3a02420d7c15b0429010602084028333233c5ba415f8262057a09ac33d024d039e01f81aa806f0cf401b40878c6e1644273405183aa130a010c0210b4d00de0918086804300dc32d80210b66014403e89d7131a23dc1e588b501ce13a44dd40e783c20cf4290863f024638ac514852901ce021c2f08deb13d1039e091878719a227343d684a50d8204d42734051806e00842d9863f003201f44eb898d079613a44dd82c7116a078c073861f0c4637ac0ef805113d20b942f08199066a0cec4bb894f06a6020c10d81fc833306646728ca10355039e01085b3006e01f445a81e3058e14741e5801919a21e943d687750ee215442388deb03be01444f482e50cbe17842aa821301ce15c4569833b070e26ac790894e8333147475b8ac7086d042632f8ec480d304340c240378b4e01f401085b30b6e00dc4eb89c1116a11bc0ee86490a42204c40781af067a31d44dd87a50f5a1ebc0e381091a4e1b443b887250a5214cc29889cd0aa20d8c37880eb0516058c64281991aad00de01085b311ee270401085b313ae22d400c898d18ea078c3d6877117a6273401b89bb025e01a201bc0210b66275c45a898d03c631d43d6877117a627343d2874f0a3a314c01b85511986047c4d58471070e0b1c3488f2112ee253c33182aa82bf04ac01a4135826a057a134c2cf04d20cb2010c02113a109a64678312842f0d4c44641df858e00640968111056a08e44f740e783c614745758ec50a52206c3c8828c804300844ef40d182ea09ca034c49f03be130c1d1839d072600d410a8561005d0086034807d13b6261c45882c70c7e00640f18021137e0f2c6f580510576277432f80d1066a0cec4b889491e9a0d4c041825503f9034627489b50a3a10dc3c5861b1641008645881e3058e006463a87a50f5a1ebc3a787710e4a00845e98105134a271c4a4809f1286034470f82e504de26d2068c2210436039a034c9d113be23cc06889db130e1bdc14b8987067a14840f682b70e4a0414034894881cf054c07340d193a2)))) (q (q (ReplayFast.packedGroup 6 0x5ea04ac095000f38a400341899c520b3a0bcc37704e900be018802e82bb15740d840f98c7e03e2008c09b002105462908b8482730b1c4c241358c6e07e2025c08d0095048e6d9815c81bf226406f41099ede0862068c1d90549031e02a8dbc812b38a40dd409380aa0ed2033c65100cd02461d183930f320b140db84bf0311022e1ce84f080cf08dc0e3405f9d72129411a40418596057c04e81c88053253c2d6894a8047017c0108315002e008c0f48021062a017c014801900ce0a2c1648761117632fc7d181d9025205dc104804105720cec4a7404183620e540204067804200a401181e9062a017c33680190b5a019c1648761117632fc7d181d9025205dc1048395036206bc020c093078e01041c2406784e609bc4b5405f80be0b5c04a805f8b4e008c00c808b116a275c63787a30e0e1d6403389c11f422734048805f12ed024619a898c80bf031c02f88f680cf00a4011808b18de1e9404880210796036c00c80c700ce23da063c33d1319024632b83cb0042192c31f8977066e0ce44a788f709d226ec06380911399031e06d86570e9e1f6424c811f02a20b942a9821b1f2d022e011866b0cd200642d989d1116231bc3d187070eb2022c4df8fa1138e03444b880c711e6017e01381d100be0d04294829e81a30cd44c3408b8b662744011866b0cd200a401080190796036c0458971018e23cc033c02701060c5439382e30436019a063c5b30521022e32b83cb0b6631bc3d28021066e0ce44a488f309d226d404589c7012314fc155408b8042036c3a7864b0c7e1f6424c811f02a20b942a9821b027218f2033c1110569008e0108091004616b44b180210122022c0688d3500ce198c32f8109004e28fa033c0210116024406880291ce60afc69a80230b5a019c31f86870f6a1e0c4af88a312ca255c49c80c71d9a077429488e3004e361c4a9895b04923e341e586570be60aac63f895c808315647d5841d0082119c2cf408b81a200a401185ad01220084045896281a3024401180958b6604d201bc63f006e2f62048c0d10122008c2d98029024604bc04a89d10a2a147c4e381bd1349048e04a8023012216cc4e8852111e5034604880230b6602544da85b30a3a274204ac0910c96008c2d98e6f13b902460148021012a0244045c3a11f22156400c808b043e0bbc0ad82f08123024404a8029004234d4068802705390426014802101a3022c32f86610ab200644e582ef0ca2068c066c21f0101024601480951ce6024401480230b5a019c60640a9810a3e4c7c64095804616b44f1865f0052019c4e9864b0032025476283a10a42001c17540678bbe278c73982e8804700a4010806709d205e4054802300ce00a400c812f019a17b440d839d00250336014802300ce04bc27489c113d2275c32f8ec513aa14544d5839d1c8e2732054c0190046019c01483a1000f04bc00384c3044e0332033c0230052008400c80671376169c16b89e90c96197c4eb851d18de02a4762881b05da027c7118495092e12644e08b0d0cae0f2c4a180db0c7a08d4088822105c902a64f4865f05ae192c2f687791355019e0118029015239cc16880671a6a009c0fd8ec503f600a4010863f0c42192c0bc8a6513e629040e08f8c81530b5c4f4864b0cbe019c04ac2971d89024e08d816700b700cc1be81388047016c0118029074202a410f82270032056c0f6402380b6019c010822f0046240404a89348047016c03380210046297c5298a65117e197c0918c6c80cf00a4033825901a2088c09b40679ce634d450a40238c9608bc03382c3116a31bc0918ec500461e92033c64b045e016c0148e731a6a024c63780671d8a1e9457c86290e9e2032049c64b00ce236a02dc2d7116a192c47b89d719a21eb436087a50da200a41ed852103ba016c049823102122a5a049ce1301250bc6328863c85df0064177408b844e022a177c0db078e0722176c5e113d10bae47b85ad11e90b4e626863c845f00a448882eb05a639cc2d9822e85d70b4c2d682eb0a3a149449542eb95e2148448f42e98bbe26a216bc02112cd0b4e16989210a422bca169c51d0a4a24b20bcc6490c96296a0b7c3cb137215647ca8084828f2dd470c816f04a2036208ec2d70952051c0bc811c853b198c32f897484d3191c13441ed83da130a0f4c1e9053a239a136c26d039a395c17142cf825e099c17182c587460e4c0e442bf857e29342918a50857f147c28e8a48855705c425287851e950a9617082e7025a0722150c03f03920b8a14ec33b11c10a3617082e3016623c2040c2cb0101021632b8084845f24741178aee805300a41384281858a0a92134c6490c96295a0d7c94b134e278c4b189890be206ba0f6c12b00a107062f9868e812b192c08440678c7e33440e087a4805300a469a807c8053019c010801900fa00a4097809512fe0c540ec40cd843e056a04ac01903763e42014c067012a01f40668269012a0a34140864b03da00a4762428d927e0cfc4744281812a00844aa426991d2149c4c840cd8ab20bb204ac0951a6a0334013809500ce156417685b90c7e0bac4eb82bf1356253c13488f703ba2532066c5b903f60254033855905da2854010896713ae26ac4a789770a3e0cdc606409787360b2c0af40958b7216dc4ef407f812a2d52033c07d1a6a019c140899280cf01f42ac828100fe) (q (ReplayFast.packedGroup 6 0x23e44f585df02a200a44ec82230af602ac29081b3070e047c08c89bc82a3049c07b89eb0bbe23e440c82c5001215640568051135a149c01489d902de088c2bd899f055206544de412782a2002207bc1af001103563018cc51c39002600485a7018b031401bc22301a90026004802313da00240118028801300244f6800900530af44a889d912d225e447c8287131e17ac1a1852103c2073c59d80f716850026004863f024e26344bb89d712ce23dc3318343048a07240ac4009824e014401485eb001203a417582b90b5a25cc4db88b30cc600da004c1b9001206fa0e4c24f0b4d002602884e9038e00220dcc127005217ac0dc86630c7e1a1c3d385ad18de258a0e3c55b1b660aa46e241b98b5a25ca028c05101bf037c45b41b192d223e44c781d9139d014602881af804605462b086030bae331420540df93b225a44bc89c3035e263a04bc2bd12a227ac4bc88f9050e273c12481651825014604b80510b4e031618a80c4812f014404b85a680d727844f688b70c8201aa04bc89901be088c18a80968207088c5c140a783c20982028c0510b4d01ae4ec89ad12f223e423d815080a3014403580a70426089c0d881028143071c05041b19b660722053c6390aed01ae0358213014e040e011829c814f01ac02882cd059618e414f822b0ae901ae0288b83052218ec0818a1d0372391c16d806a80a3169c0538051107e047c13880230ab60b441348127122205646688ec50f4a198c314874f096a25ba0acc2c3129e17c44d540a780a20c54053883e827707bc37b813b17e1029e2d3806b857a2f2c09581df00460b1456f828f02b201ac0f38167015d01ae08f80a700d62b2c0d882b31681077e5e581df043e2e0a0cec19d1c9d014627685a7107e13c41d0812b03da014405741ed89e20e846e28102837f07b428d85251361040e0118103037d0a7616789ec8523008c14e89eb131e254400a85e505210b4620a829f170509c64c7827113d906fe4a889cf11f2146c4e789eb11f2270c4b48979037e26b2148c9eb137a25a44bc82490c860a42138c9d9137a23e44a88979050e190c2f58e98849f093c13842cf93d6279c4a88979050e002a0ccc0b303310b0e2f585e91281001610f8227000a0e8427842bf8cae1a2c15540ad857e243419c8a6c81232f2c723809109e1022e24f808b17963a140af408f9ae6390c0568129007e019412d8677011d076e59185e11b6105660ac8a068363049c161810503b606c214fc5db0baa181c7484291857e30bc3da422d9dc20aaa08ac49d09d208b2082c28b1a9e041408a41cd894a14fc58f86d91cae073476e8e0682b327d414f8a2a800300045a48159175501ae0f78acb052201aa162c6630cbe29e2161c8d311420b14122418d9186237c45e88c1118e063446e42bf867a0cd448342a1857e28da035c06b140d076e0ed8d210542353a0c9c47b03250a3e53d88df1536299c58181af1635076e0ed810484bb09746658c4b01a6035c14741db83b60b12082c66f1a9e1c9408289fd068627d2035c90d150e0b0c03542c591860d0c46042a1854222f20abc15717b62d9c0ac8bee857f0e6c0af42a983723db205fc08f011a02fc154803483bf077c0af41b5817e00d448d85d50bb6181c12e4139836a3d3c0be813881d313a407441478022051a006cd73026200340af41db83c6076c497429f93fa22f40d78a2083bb077416181e3125d0a46148829f140d02ee7a182bf01750a7e148829e8587231c0ee890c857f034c12f87e08543076c47f428b85420a2a0dcc3ad0371054e28781530a190ad602180a5055f03040c342a1866e0cec536428b93fa0cd450340b78ace02dc145429f867a23fa148c33f067624320eec1dd03b62a420e4c2c9039202dc148400d872e003214bcc511b220cb20efc41703bd0a4631c81c90517104c2ed4285810e08ba13ac2a5043608841504235980a08d2092c49d025632ac10c87f70451040e0818125120d031e163810f01e6031a03fc27500fd09ee24e879c84eb130451b427383ea27aa137c1310531099e21a827f0ba638ca12ccec3190e0a1211ac561045d08c610f8559045f25f41578034808338a4020826680cb0194013413b916e04ec4b44225844601f20ccc723011d033e0678198811f175c2ec808f017d087602a810e8433014c655863d03aa157411441fb90d6216c422881f0fce202c43141f987323932065c48b01960572020c4c1072e0102065c0bd0196124209dc13b138507d64d68407139d03ce17082e300a607d2063c591061d031678a8223018e0b9a050cb870fee0e9c4bf8443009e001410e80a1018a03cc2108cc683db23bc28b88ec83d30644036829b06a1022e0458e468157088c17280ab0c72351a055c22311320b940558639044907660b280e283a3030c36d41c7874e391a06fc8990446037c722897f075a07220e0c2d504aa05ee19887e1017505760ae816702f5010602082e2837b014c39140578376015a0cdc559033506c60ed81b0812f3c5404b82e0807b064401e806c8377099c714839b01a1033606682c9195e22ec7a18227055906e61cd81c880af2084097805704cd06de2a2827a815f38ec3fb80af170d06c648581e31259037e3cc80df0af618e401240d59132285c4dc857d075a0352020c63b0081021e3188086835f0cd40dc417b82ba) (ReplayFast.packedGroup 6 0xb1c76c80e9025604c427480af0412079403aced503f6032c03f406180b6169c00280090caa071c03a405b80120b1c03085a70012025c00282c700b6008c138405b9b66016a04bc097001200141638e4501a9025e002849d00120b1c76c882f040a022c1148093813a0d52045c005093a00241638ed90ae6130a03ac55b043a0502002c00509d9018e01b85a6803f00640af400580120014098812b058e12f40318e85003d018e2d38009058e195400284bd0c7a04c4095800d80320822002c009001a3d34002401f8032019a002c01f09da12ec00280190025001600f8637000a13b424f84a3030a00240068e0f00c5001641784ed0b4e006400240738c6e0b1c09e8073047d01ae1ac81450625018e0108096803f13b426180090caa13c400f82c70c7a0e7403185610bda00840354063803e169a01cc023012d007e27680090caa0b1c31e855b014239140108074801b003400482c705ca0884100808d01260024163800d05ca00e41a9865519b2033c1898f4f02d2095c1108e4501ba023414980b102fa13b4261801f070e00840204039801a002416382e50402391432a8063115a09946bb8da10d06034c06b83130a8e37a401c814f070600c42b5808b09d9018e00482c7001a0b941008221011a018c049c15b09d9018e0068009058e195431e825302fe0182006c0090caa0b1c006816906a63d3c46783130b4600ae2b082d30511003600688cd105d003662480090caa0b1c0068637105e08047488ccb01a6090a006cc490caa34dc31e820d062609742e98de90a210026006800900560b246b98727062a018c111809304e9018e004802b0592018c39380ab062a04a400686531ae6086431b8161004e383c2d3406380c600ac0048d73001a02ac12a82c9007e321c2ae80938562169a015c00d0ca60024164802b094a14fc049833102fa0b246b9831518a232bc45d84e706fe0752015c009059200ac049c00901560b2414b809304aa331400686531ae60c546578223044203d42d380ad0d460ab41968681105601f202dc55b00b5029e2b086030ea5024e006865300120b246b9806306620c5465788bb00a605ec08682ad093e0862031c00d0ca6002418a82c91ae632bc45d8053040203d4391863d0432156c15d402b82f6042a006c009059200340158727071205dc10180ff0cf2054a015c4ed0056029c10d806300120c5445d80ad0b4d00ae0318009059200ac18a828c805700240068063014e0b2401581ad0e4619cc195406380120b246b9800d014e088c0318cbf02fa059c7328023012625fc16f813a81270c5406640638012029c113821f001a35cc16480b90ab6018c31e4075935a27b447c898f13b20a1c0c9406380c619c477d400d8126003200acae3164a2cac589814315f9003e4a889bd13da00544c7400d801202ac00780b5001a002416480ab015205ea007c5a7001b003c0628009059202ac0bd8761040202ec00684ec803f0cb43418075128a04fc2a3400f801202ac007801f016b070427680ad859235cc012812b00cd02ae0858008815306f4053c7610011018672285a680bb190c5a281f515f5012e201807c803f002418a8caf001e005e11185a6801f002418a8caf059222ec0bd820100a61c8c05d855b001e043c091863c801f002418a8caf11760b240bd80530e46080405d800f00960434339832c801f08040298d7305420172004c01f001e00240568b8b0822053475c853f062a005c0118275054a0afc055405781fe2c12016c175005900ce303860501b1007e007800900ae007c03080328123086c11082d9034500ce02b80b7003f00240078947062a09d40198031003e018e0318675017d015e007800900ae024429f817100c20a2473080588123015c05384ed001e0024328812f035a0242053c00900ae194404ac00709d901863298b8b0a7e08b202bc5a700120c5402b800f128e034427686530a7e0aac1e284f280b70964172404193da26b44ec89cf138601844f54007812a06ec00382d9020d00563218d20801f029c443800900460c5400a86510082016c05480f9128e003c05b80db013e09d401882b1094e02d402140db83b606344ec898f03c6041205bc02301bd02d616e81e88153002402083151ce63aec054405b801200540208651014e008c44383150e3e02d44a3805b04ea263c07c8a27031a04140f189d880b7158c02d863d01b60f1c03e40b5801200540208315128e02a606884ed006602a42794041862a015c0978e290b6a09d40eb80da802b00542d34017862a010200ac009014e008c18a8017002a251c06881f90157084c14e4015814e002418a81bb0046005c56f8014814f02b405585a7001202b405b89470ca60c542ad8161002e034405380b5006600c400f819c816f194c18a8057025e09ec71485b504ea091c0eb83750c72085433a85d4815b0024049c09309d9029e08180b701a1024e18a818909e101466f5802311f225e44de89d9116e065c4e74029812620541724015858a279c4b4897913d626f44e7827312a219342ab864309320a02004c009120a014407b8a6714f624dc54d8b1b014e058c0b28b1f1625002607b898f01ee00a402880090156076c16280ad12f2035407c80150cde1c444b481b101c2038a06ac4e900f902ae2b0860301aa1d4a014c0f7024e0b140048559015a))) (q (q (ReplayFast.packedGroup 6 0x394006c009000a000432a8cd9105e024411082370ac200ba003c001128e00340028001000e0444004800b1a6a0b1c158803f0472003a003c00d001200041638005001620bc110821b045e195400382b1006a12a40a486a30a86092c0b68d35005213cc26980130806339465081ea8027347c04c848e800f04bc0038025022a0a62006c001001a38a4276400d89da002c00e800500120b1c32a82210436056c31e8561000204bc009838700460102005c00900021954163800b005a003400d801f800200140048655058e017c2528913171614fc0968edd1c0e1a8c17b8cd88037002400082c70caa002c00cc4ed001b387c00381ac80170064006800b002f002400280010caa0b1c00d81290952005c417400b80120014163800d05621954000800b003e044401f8239001e08e416382b10caa059c04283af0af5007e000801f105d00566ee804a801f2b1403e400d80120004163865509da002e0978e1f000e02cc00f40058012000432a82c7001a00140058d7306a63d3c7a6816902e63acc075830b0626094406e82df03563bd467b860d1cf5002e2d38001001e00340048ea1001604a400a400b801e0004004800d044619540028213058e00e4018802b1ec6046c08981750c7a15cc076819f001500c60698ea9006100e60078ea102b900c632a806a801f003c2d34021830e3d8a007c00d0012000400781290032005616f821f0446195416380eb0432062c03780388017008c15e828702ae236445e88c311be002c46e400f800200240068223000a285415e821f0caa001c1638fa300ae00540b68113006200bc022841f110e2ae400780a501de030c754831306820084145828700ba055c64588c6801f2ae44438655035607cc0618ea906260d04010800e807300ec0394015803e376c00a4005801a00240008655058e00146b983531e9e0d5c7a6816904b605cc7598121046603ac18981fd007e09ec06e8049035607cc27980fd056d00ce32a82c70066397404f8043035205b408d81f30c7a336c07d80fd04ce1e5a019c9470caa02cc021809b009e1e6c0cc867700660c4c0e581a48057339463d81aa800b0004004800d000a169a00fc0570086013c15a40058caa0b1c7d18223043e156c00280710c7a04a408b831302360d647b1400d8b4e002400082c705ca04b4094800d0aed00760048001058e387c27640179542369a00ac209034500166d981b48003005c0048f4d1ae63d3c1a980050caa0b1c000810d002a00ac137813902660b7c026801d05460be42d1801f0302244c29f8086803f03041608282803b000400b80091e9e043400282c71ae60054137813300aa0134023813905be19541a983131c82072c48984a50a7e156473d807d1eba16342018079050500567a68f4f06a619541638eb306263904489853f1cf60a9c2e78b5f0a7a1832000c009002e35cc00281ef1e9e058c7a683530caa0b1c7218201003a0c4c75982a300ee0ac4015825f038a088c1108277040e042401a82850b1e047429481b703a6040404b84f307fa06840108015049a22dc0f781dd02ae00043088c3f0852311200ecf4d1e9e0d4c32a82c71c82044c252853f1cf63d741108b8b00be2d7a00bc05b00120b1c00280170472007c00e8221046a35dc02982df0caa00e409980c70f2214fc0284039847208ec16382b11c4a057a00fc01f002e00140048063002e016c0298c4900d2016401c401f8012016c02980170472001416382b1003d014e004801700b608e400282c700a6336441782f9044201d4142853f00c101d602d8009058e001400b823900a620bc11082351aee08ec712406184720a1411e82410a8a060a029c07500c2016c00b800500120b1c02989130a7e0a3417c808680a701d4030800500a6005a03ac009002e00141638aa1105e006409a40618012005c02d8239000a0b1c76c849d0b2220bc03d80370442336403082f9050a090429f818280b7007402d8221002e001400482c700fe0f2c03a89130a7e3ae40f84075800a005c03f83cb00ea014203fc05b044a007203ac005003a016c11180d480c3023404480bd01920b0413f405b803a001400b805b014e233405980370012195403080a7030a00e202dc009058e007400b8005044e0064118403780121954163819b093a016c6d3401d801200dc00b8005003a018e32a8060803b00dc0028017003a014e029807c80c3129429f820f0d45014e1e58050806f00240028017058e3b642b282b1003e20ba00ec00500120b1c00b819b0ab21954417821d1f21005e00b801d1d5203240ff800500121c244258e070a7e195406981830b4e0b1c07581550292354c125401d803a005c03f808102d5007600b800500120b1c76c820b047e032400e8053006e0352029c009000a0b1c76c820b093a014c3cd805b8262024a029c009000a0b1c76c855d02be022a00ec009058e001476c820b047e032441787990262082406a401780a6005c2d3805300c60184004805b058e13cc2be813700aa0ab400e807501e222b414d86da80eb00743dd827d014622b40e8406380c6014e02d800500121954163807f00a60b7c185830f04da1354268814909b203cc3788da7043213a409281c700e901fe2d380610012016c00282c700fe13cc04e8913026e073204ec05b00c201fc034801d04c600e203fc0050012) (ReplayFast.packedGroup 3 0x14240bc400d800e0004005809f00121954163882f1c8a39740d4821b038607cc061801101f6250c08d8dd500660d42005c00100120014163800b0562005c006812d022200fc1498239002603ac00740138012001411c821104f21d4a006c00b002e001400482c705620004003865519b220bc0758037001a12945c5853f02e2017c74281f704561a8c41282f703e61a0c07e8014801b19540218021009e0d640a5800c8017002400082c70caa006400080e50012000432a82c7105e09ac00580b3008600840278359001b1e6c189400b8002002432a8094800f00044a38007001600040068129025e007c000800b000e)) (q (ReplayFast.packedGroup 2 0x8dc033822f09d9000e7a78173042e0d4c6b9802700ca063c144829508ca106400180e7028e023a003c001128e0004003800500121954163800b013e0034094812d0526004401e819100da003c0d3829b0582017c157401182520b1c10d803f04660a54546400f813e00f40c8806d034e0a6c6ff8f210f2e) (ReplayFast.packedGroup 0 0x241638001000a001c6b98f4f1e9a05cc001808304aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26720 : (runProg 6 (evenMask 217) (s26720,get4 s26720 0) p26720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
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
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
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
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h76 h84 h90 h94 h108 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s26720 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4162 u20 20) u84 84) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R Z5238 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1862 108),Z7260,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R Z2851 u63 63)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4622 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5596 u96 96) u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2053,(R u127 Z3257 127)⟩,⟨⟨Z386,(R Z4963 u120 120),Z386,Z386⟩,⟨Z1384,(R Z5804 u120 120),Z1384,Z1384⟩,Z2320,Z3547⟩,⟨⟨Z647,(R (R (R Z5118 u20 20) u84 84) u96 96),Z647,Z647⟩,⟨(R u65 Z1703 65),(R Z6841 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u52 Z2619 52),Z3800⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4214,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z907 90),(R Z5283 u124 124),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1923,Z7415,Z1923,Z1923⟩,(R u57 Z2939 57)⟩,⟨⟨Z294,(R (R Z4749 u76 76) u124 124),Z294,Z294⟩,⟨(R u71 Z1165 71),(R Z5665 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2117 121),Z3359⟩,⟨⟨Z451,(R Z5018 u120 120),Z451,Z451⟩,⟨Z1470,(R Z5857 u120 120),Z1470,Z1470⟩,(R u62 Z2364 62),Z3616⟩,⟨⟨Z683,(R (R Z5138 u20 20) u84 84),Z683,Z683⟩,⟨Z1752,Z6894,Z1752,Z1752⟩,(R Z2663 u116 116),Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4359 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R Z5428 u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7469,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z320 71),(R (R Z4811 u76 76) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5715 u124 124),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,(R u108 Z2177 108),Z3437⟩,⟨⟨Z518,(R (R Z5062 u20 20) u84 84),Z518,Z518⟩,⟨Z1553,(R Z6493 u28 28),Z1553,Z1553⟩,Z2440,Z3677⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5162 u20 20) u84 84) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1790,Z6987,Z1790,Z1790⟩,Z2729,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4482,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1073,(R Z5496 u120 120),Z1073,Z1073⟩,(R u71 Z2013 71),(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z339 7),(R (R Z4904 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5748 u124 124),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,Z2232,Z3498⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z5096 u20 20) u84 84),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6761,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u121 Z2544 121),Z3738⟩,⟨⟨Z774,(R (R (R Z5181 u20 20) u84 84) u124 124),Z774,Z774⟩,⟨Z1822,Z7077,Z1822,Z1822⟩,(R u62 Z2777 62),(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4171 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R Z5251 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,Z7278,Z1893,Z1893⟩,(R u127 Z2868 127)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4642 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5614 u96 96) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2069,Z3322⟩,⟨⟨(R u1 Z398 1),(R Z4986 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,(R (R Z5821 u112 112) u124 124),Z1388,Z1388⟩,Z2339,Z3579⟩,⟨⟨Z652,(R (R (R Z5122 u20 20) u84 84) u96 96),Z652,Z652⟩,⟨Z1720,Z6858,Z1720,Z1720⟩,Z2632,Z3806⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4236,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z913 u84 84),(R (R Z5295 u112 112) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1931,Z7437,Z1931,Z1931⟩,(R u57 Z2943 57)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),Z5694,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2125 121),Z3384⟩,⟨⟨(R u90 Z472 90),(R Z5036 u112 112),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1487,(R (R Z5866 u120 120) u124 124),Z1487,Z1487⟩,Z2401,Z3633⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5144 u20 20) u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1756,Z6900,Z1756,Z1756⟩,(R u52 Z2668 52),Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4414 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,Z5454,Z1032,Z1032⟩,⟨(R u7 Z1984 7),Z7547,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z325 71),(R Z4845 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5730 u124 124),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,Z2207,Z3445⟩,⟨⟨Z535,(R (R Z5067 u20 20) u84 84),Z535,Z535⟩,⟨Z1559,Z6716,Z1559,Z1559⟩,Z2463,Z3694⟩,⟨⟨(R u71 Z740 71),(R (R Z5167 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1797,Z7030,Z1797,Z1797⟩,Z2743,(R Z3947 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4499,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R Z5509 u96 96),Z1077,Z1077⟩,(R u71 Z2021 71),(R u62 Z3183 62)⟩,⟨⟨(R u7 Z343 7),(R (R Z4909 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,Z5764,Z1341,Z1341⟩,(R u108 Z2270 108),Z3505⟩,⟨⟨Z621,(R (R (R Z5100 u20 20) u84 84) u124 124),Z621,Z621⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z6783 u28 28),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u121 Z2551 121),Z3757⟩,⟨⟨Z783,(R (R (R Z5187 u20 20) u84 84) u120 120),Z783,Z783⟩,⟨(R u52 Z1830 52),Z7153,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u62 Z2786 62),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4178 u20 20) u84 84) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,Z5258,Z859,Z859⟩,⟨Z1902,Z7302,Z1902,Z1902⟩,(R u52 Z2885 52)⟩,⟨⟨Z247,(R (R Z4666 u112 112) u124 124),Z247,Z247⟩,⟨(R u7 Z1143 7),(R (R (R Z5636 u96 96) u112 112) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2081 u112 112) u120 120),Z3337⟩,⟨⟨(R u65 Z422 65),Z5002,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,(R Z5833 u124 124),Z1392,Z1392⟩,(R (R Z2346 u110 110) u125 125),Z3596⟩,⟨⟨Z656,(R (R Z5127 u20 20) u84 84),Z656,Z656⟩,⟨Z1735,Z6886,Z1735,Z1735⟩,Z2655,Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4244 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R Z5300 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1951,(R Z7445 u28 28),Z1951,Z1951⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1196,(R Z5700 u124 124),Z1196,Z1196⟩,Z2136,Z3390⟩,⟨⟨(R u90 Z486 90),Z5042,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6031,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2406,Z3647⟩,⟨⟨(R u7 Z710 7),(R (R Z5149 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1761,Z6912,Z1761,Z1761⟩,(R u52 Z2674 52),Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4442 u96 96) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1051,(R Z5466 u112 112),Z1051,Z1051⟩,⟨(R u7 Z1992 7),Z7698,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u71 Z329 71),(R (R Z4884 u76 76) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),Z5738,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u108 Z2219 108),Z3452⟩,⟨⟨(R Z543 u76 76),(R (R (R Z5071 u20 20) u84 84) u124 124),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1591,(R Z6738 u28 28),Z1591,Z1591⟩,(R (R Z2480 u44 44) u64 64),Z3710⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5172 u20 20) u84 84) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1813,(R Z7043 u28 28),Z1813,Z1813⟩,Z2761,(R Z3982 u76 76)⟩⟩,⟨⟨⟨Z163,Z4558,Z163,Z163⟩,⟨Z1102,Z5562,Z1102,Z1102⟩,Z2030,(R u128 (R u127 Z3243 127) 128)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4914 u20 20) u84 84) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),(R Z5769 u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R (R u108 (R Z2293 u76 76) 108) u112 112) u124 124),Z3521⟩,⟨⟨Z629,(R (R Z5109 u20 20) u84 84),Z629,Z629⟩,⟨(R u1 Z1672 1),Z6801,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2585,Z3762⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z5210,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1845,(R Z7192 u28 28),Z1845,Z1845⟩,(R u62 Z2792 62),(R (R Z4136 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4184 u20 20) u84 84) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5266 u124 124),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1919,Z7404,Z1919,Z1919⟩,Z2894⟩,⟨⟨Z287,(R Z4712 u120 120),Z287,Z287⟩,⟨(R u7 Z1149 7),(R (R Z5648 u96 96) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u57 Z2089 57),Z3352⟩,⟨⟨(R u65 Z430 65),(R Z5010 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1455,(R (R Z5848 u112 112) u124 124),Z1455,Z1455⟩,(R u62 Z2356 62),Z3611⟩,⟨⟨Z676,(R (R Z5133 u20 20) u84 84),Z676,Z676⟩,⟨Z1744,Z6890,Z1744,Z1744⟩,Z2659,Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4334,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,(R Z5307 u120 120),Z958,Z958⟩,⟨(R (R Z1971 u110 110) u118 118),Z7456,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z316 7),(R Z4775 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1207 u20 20),Z5709,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R Z2162 u44 44),Z3425⟩,⟨⟨Z500,(R (R Z5058 u20 20) u84 84),Z500,Z500⟩,⟨(R u62 Z1510 62),Z6299,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2426 u63 63),Z3663⟩,⟨⟨(R u7 Z719 7),(R (R Z5153 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1773,Z6934,Z1773,Z1773⟩,(R u52 Z2683 52),Z3875⟩⟩,⟨⟨⟨Z88,(R (R Z4462 u96 96) u124 124),Z88,Z88⟩,⟨Z1064,Z5477,Z1064,Z1064⟩,⟨(R u7 Z1997 7),Z7777,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z333 71),(R (R Z4896 u76 76) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 Z1316 90),Z5743,(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R u108 Z2224 108),Z3471⟩,⟨⟨Z548,(R (R Z5092 u20 20) u84 84),Z548,Z548⟩,⟨(R u127 Z1598 127),Z6753,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u121 Z2535 121),Z3716⟩,⟨⟨Z768,(R (R (R (R Z5176 u20 20) u84 84) u112 112) u124 124),Z768,Z768⟩,⟨Z1817,Z7070,Z1817,Z1817⟩,(R (R Z2769 u118 118) u125 125),(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4578 u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1114,(R Z5582 u124 124),Z1114,Z1114⟩,Z2042,(R u128 (R u127 Z3247 127) 128)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4919 u20 20) u84 84) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1375,(R Z5783 u120 120),Z1375,Z1375⟩,Z2310,Z3531⟩,⟨⟨Z637,(R (R (R Z5113 u20 20) u84 84) u124 124),Z637,Z637⟩,⟨(R u65 Z1695 65),Z6822,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2610 u116 116) u122 122),Z3782⟩,⟨⟨(R u1 Z814 1),Z5223,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1851,(R Z7248 u28 28),Z1851,Z1851⟩,(R Z2847 u63 63),(R (R Z4148 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4166 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R Z5242 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1867 u116 116),Z7266,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u127 Z2862 127)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4632,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5600 u96 96),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2054,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z387,(R Z4966 u96 96),Z387,Z387⟩,⟨Z1385,(R (R Z5814 u120 120) u124 124),Z1385,Z1385⟩,Z2332,Z3550⟩,⟨⟨Z649,(R (R (R Z5119 u20 20) u84 84) u96 96),Z649,Z649⟩,⟨(R u65 Z1704 65),(R Z6843 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u52 Z2620 52),Z3801⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4218,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z908 90),Z5288,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1924,Z7416,Z1924,Z1924⟩,(R u57 Z2940 57)⟩,⟨⟨Z295,(R (R (R Z4753 u20 20) u76 76) u84 84),Z295,Z295⟩,⟨(R u71 Z1167 71),Z5676,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2119 121),Z3372⟩,⟨⟨Z453,(R Z5019 u124 124),Z453,Z453⟩,⟨Z1472,(R Z5858 u124 124),Z1472,Z1472⟩,(R u62 Z2365 62),Z3618⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5141 u20 20) u84 84) u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1753,Z6895,Z1753,Z1753⟩,(R Z2664 u116 116),Z3858⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4362 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z968 u84 84),(R Z5447 u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7474,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z321 71),(R (R Z4824 u76 76) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5722 u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,(R (R Z2187 u110 110) u122 122),Z3439⟩,⟨⟨Z519,(R (R Z5063 u20 20) u84 84),Z519,Z519⟩,⟨Z1554,Z6497,Z1554,Z1554⟩,(R u127 Z2444 127),Z3689⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5163 u20 20) u84 84) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1791,Z6991,Z1791,Z1791⟩,Z2735,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4484,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1074,Z5499,Z1074,Z1074⟩,(R u71 Z2016 71),(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z340 7),(R (R Z4906 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5750 u120 120) u124 124),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,Z2233,Z3500⟩,⟨⟨Z599,(R (R Z5097 u20 20) u84 84),Z599,Z599⟩,⟨(R (R Z1629 u28 28) u64 64),Z6772,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u121 Z2547 121),Z3739⟩,⟨⟨Z777,(R (R Z5183 u20 20) u84 84),Z777,Z777⟩,⟨(R u52 Z1824 52),Z7079,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u62 Z2780 62),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4172 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),Z5254,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,Z7286,Z1894,Z1894⟩,(R u127 Z2869 127)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4650 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5629 u96 96) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2077 u112 112) u120 120),Z3326⟩,⟨⟨(R u65 Z415 65),(R (R Z4988 u96 96) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,Z5823,Z1389,Z1389⟩,(R (R Z2342 u110 110) u125 125),Z3589⟩,⟨⟨Z653,(R (R (R Z5123 u20 20) u84 84) u96 96),Z653,Z653⟩,⟨Z1723,Z6864,Z1723,Z1723⟩,Z2633,Z3818⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4238,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R (R Z5296 u112 112) u124 124),Z917,Z917⟩,⟨Z1937,Z7439,Z1937,Z1937⟩,(R u57 Z2944 57)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),(R Z5695 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2126 121),Z3385⟩,⟨⟨(R u90 Z476 90),(R Z5037 u112 112),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5869 u120 120) u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2402,Z3642⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z5145 u20 20) u84 84) u120 120),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1757,Z6902,Z1757,Z1757⟩,(R u52 Z2669 52),Z3862⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4430 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,Z5456,Z1044,Z1044⟩,⟨(R u7 Z1986 7),Z7613,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z326 71),(R (R Z4857 u76 76) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5732 u112 112),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R Z2212 u44 44),Z3446⟩,⟨⟨Z538,(R (R Z5068 u20 20) u84 84),Z538,Z538⟩,⟨Z1574,Z6724,Z1574,Z1574⟩,(R (R Z2475 u44 44) u64 64),Z3696⟩,⟨⟨(R u71 Z742 71),(R (R Z5168 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1799,Z7037,Z1799,Z1799⟩,Z2744,(R Z3967 u124 124)⟩⟩,⟨⟨⟨Z141,Z4500,Z141,Z141⟩,⟨Z1079,(R (R Z5518 u96 96) u120 120),Z1079,Z1079⟩,(R u71 Z2022 71),(R u62 Z3192 62)⟩,⟨⟨(R u7 Z344 7),(R (R Z4910 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1352,(R Z5765 u120 120),Z1352,Z1352⟩,(R (R (R u108 Z2289 108) u112 112) u124 124),Z3506⟩,⟨⟨Z625,(R (R (R Z5102 u20 20) u84 84) u96 96),Z625,Z625⟩,⟨Z1659,Z6786,Z1659,Z1659⟩,Z2556,Z3758⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R (R Z5188 u20 20) u84 84) u124 124),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1831,Z7158,Z1831,Z1831⟩,(R u62 Z2787 62),(R Z4112 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4179 u20 20) u84 84) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,Z5260,Z864,Z864⟩,⟨Z1903,Z7332,Z1903,Z1903⟩,Z2888⟩,⟨⟨Z267,(R Z4698 u120 120),Z267,Z267⟩,⟨(R u7 Z1145 7),(R Z5638 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2082 u112 112) u120 120),Z3339⟩,⟨⟨(R u65 Z424 65),(R Z5005 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,(R (R Z5835 u120 120) u124 124),Z1393,Z1393⟩,(R Z2347 u125 125),Z3606⟩,⟨⟨Z657,(R (R Z5128 u20 20) u84 84),Z657,Z657⟩,⟨Z1740,Z6887,Z1740,Z1740⟩,Z2656,Z3824⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4246 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z941 u20 20),Z5303,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1954,(R Z7446 u28 28),Z1954,Z1954⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1197,(R Z5702 u120 120),Z1197,Z1197⟩,(R Z2157 u44 44),Z3413⟩,⟨⟨(R Z488 u76 76),(R Z5044 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1499 u125 125),Z6041,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2408,Z3649⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5150 u20 20) u84 84) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1762,Z6920,Z1762,Z1762⟩,(R u52 Z2677 52),Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4450 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1053,(R Z5470 u120 120),Z1053,Z1053⟩,⟨(R u7 Z1993 7),Z7713,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4887 u76 76) u112 112) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),Z5739,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u108 Z2220 108),Z3454⟩,⟨⟨(R Z544 u76 76),(R (R Z5088 u20 20) u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u127 Z1592 127),Z6741,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2507,Z3712⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5173 u20 20) u84 84) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1814,Z7050,Z1814,Z1814⟩,Z2764,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4562 u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1103,Z5572,Z1103,Z1103⟩,Z2035,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R u71 Z364 71),(R (R Z4915 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1369,(R (R Z5771 u112 112) u120 120),Z1369,Z1369⟩,(R (R (R u108 (R Z2294 u76 76) 108) u112 112) u124 124),Z3522⟩,⟨⟨Z631,(R (R Z5110 u20 20) u84 84),Z631,Z631⟩,⟨(R u65 Z1689 65),(R Z6808 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2596,Z3763⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z5219 u120 120),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R u108 Z1846 108),Z7195,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2825,(R (R (R Z4138 u20 20) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4202 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z895 90),Z5273,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1920,Z7406,Z1920,Z1920⟩,(R u52 Z2897 52)⟩,⟨⟨Z288,(R Z4714 u124 124),Z288,Z288⟩,⟨(R u71 Z1158 71),(R (R (R Z5650 u96 96) u120 120) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u57 Z2095 57),Z3353⟩,⟨⟨(R u65 Z431 65),(R Z5014 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,(R (R (R Z5850 u112 112) u120 120) u124 124),Z1461,Z1461⟩,(R u62 Z2358 62),Z3613⟩,⟨⟨Z677,(R (R Z5134 u20 20) u84 84),Z677,Z677⟩,⟨Z1746,(R Z6891 u28 28),Z1746,Z1746⟩,(R Z2660 u116 116),Z3833⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4338,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,(R Z5308 u124 124),Z961,Z961⟩,⟨(R Z1972 u110 110),Z7461,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z4781 u76 76) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5710 u112 112),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R u108 Z2164 108),Z3427⟩,⟨⟨Z503,(R (R Z5059 u20 20) u84 84),Z503,Z503⟩,⟨(R u62 Z1515 62),Z6305,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2427 u63 63),Z3666⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1787,Z6939,Z1787,Z1787⟩,(R u52 (R Z2689 u20 20) 52),Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4472,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1067,(R Z5478 u120 120),Z1067,Z1067⟩,⟨(R u71 Z2007 71),Z7798,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3060 121)⟩,⟨⟨Z334,(R (R Z4898 u76 76) u120 120),Z334,Z334⟩,⟨(R u90 Z1317 90),(R Z5744 u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,Z2226,Z3472⟩,⟨⟨Z551,(R (R Z5093 u20 20) u84 84),Z551,Z551⟩,⟨(R Z1600 u96 96),(R Z6754 u28 28),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u121 Z2538 121),Z3733⟩,⟨⟨Z770,(R (R Z5178 u20 20) u84 84),Z770,Z770⟩,⟨Z1818,Z7071,Z1818,Z1818⟩,(R (R Z2770 u118 118) u125 125),(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4582 u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1123 u94 94),(R (R Z5584 u120 120) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2044,(R u127 Z3254 127)⟩,⟨⟨(R u71 Z368 71),Z4923,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1376,(R Z5784 u124 124),Z1376,Z1376⟩,Z2313,Z3534⟩,⟨⟨Z641,(R (R (R Z5115 u20 20) u84 84) u96 96),Z641,Z641⟩,⟨(R u65 Z1698 65),Z6832,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2611 u118 118) u122 122),Z3793⟩,⟨⟨(R u1 Z817 1),(R Z5232 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1853 108),(R Z7249 u28 28),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2848,(R (R Z4150 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4168 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R (R Z5244 u96 96) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,Z7267,Z1871,Z1871⟩,(R u127 Z2865 127)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4634,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R (R Z5605 u96 96) u120 120),Z1129,Z1129⟩,Z2055,Z3318⟩,⟨⟨(R u1 Z389 1),(R Z4976 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1386,(R Z5819 u112 112),Z1386,Z1386⟩,Z2334,Z3551⟩,⟨⟨Z650,(R (R (R (R Z5120 u20 20) u84 84) u96 96) u112 112),Z650,Z650⟩,⟨Z1706,(R Z6845 u28 28),Z1706,Z1706⟩,(R u52 Z2623 52),Z3803⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4222,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,(R Z5289 u120 120),Z909,Z909⟩,⟨Z1925,Z7418,Z1925,Z1925⟩,(R u57 Z2941 57)⟩,⟨⟨Z296,(R (R (R Z4754 u20 20) u76 76) u84 84),Z296,Z296⟩,⟨(R u71 Z1169 71),(R (R Z5690 u112 112) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2121 121),Z3375⟩,⟨⟨(R Z461 u26 26),Z5030,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1484,(R (R Z5860 u120 120) u124 124),Z1484,Z1484⟩,(R u62 Z2367 62),Z3619⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5142 u20 20) u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1754,Z6896,Z1754,Z1754⟩,Z2665,Z3859⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4376,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,Z5450,Z969,Z969⟩,⟨Z1977,Z7478,Z1977,Z1977⟩,Z3018⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4835 u76 76) u96 96) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),(R Z5725 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2189,Z3441⟩,⟨⟨Z531,(R (R Z5065 u20 20) u84 84),Z531,Z531⟩,⟨Z1556,Z6509,Z1556,Z1556⟩,(R u127 Z2446 127),Z3690⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5165 u20 20) u84 84) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1793,Z7004,Z1793,Z1793⟩,Z2740,(R (R Z3903 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4490,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1075,(R Z5503 u120 120),Z1075,Z1075⟩,(R u71 Z2018 71),(R u62 Z3181 62)⟩,⟨⟨(R u7 Z341 7),(R (R Z4907 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5758 u120 120),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,Z2235,Z3501⟩,⟨⟨Z609,(R (R Z5098 u20 20) u84 84),Z609,Z609⟩,⟨(R Z1630 u64 64),Z6780,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u121 Z2548 121),Z3754⟩,⟨⟨Z779,(R (R (R Z5184 u20 20) u84 84) u120 120),Z779,Z779⟩,⟨Z1825,Z7127,Z1825,Z1825⟩,(R u62 Z2781 62),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4176 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R Z5255 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,Z7295,Z1895,Z1895⟩,(R Z2874 u120 120)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4654 u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5630 u96 96) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2078 u112 112),Z3328⟩,⟨⟨(R u65 Z418 65),(R (R Z4989 u96 96) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,(R Z5825 u120 120),Z1390,Z1390⟩,(R (R Z2344 u110 110) u125 125),Z3591⟩,⟨⟨Z654,(R (R (R (R Z5124 u20 20) u84 84) u96 96) u120 120),Z654,Z654⟩,⟨Z1729,Z6884,Z1729,Z1729⟩,Z2651,Z3821⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4240,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,Z5298,Z935,Z935⟩,⟨Z1945,Z7443,Z1945,Z1945⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R Z5696 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2128 121),Z3386⟩,⟨⟨(R u90 Z483 90),(R (R Z5039 u112 112) u120 120),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5971,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2403,Z3644⟩,⟨⟨Z705,(R (R (R Z5146 u20 20) u84 84) u124 124),Z705,Z705⟩,⟨Z1758,Z6909,Z1758,Z1758⟩,(R u52 Z2671 52),Z3863⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4434 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,(R Z5457 u112 112),Z1046,Z1046⟩,⟨(R u7 Z1987 7),Z7636,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z327 71),(R (R Z4880 u76 76) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5735 u112 112) u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R Z2213 u44 44),Z3447⟩,⟨⟨(R Z540 u76 76),(R (R Z5069 u20 20) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1578 u63 63),Z6733,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R (R Z2477 u44 44) u64 64),Z3707⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5169 u20 20) u84 84) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1805,Z7038,Z1805,Z1805⟩,Z2757,(R Z3974 u76 76)⟩⟩,⟨⟨⟨Z156,(R Z4506 u124 124),Z156,Z156⟩,⟨Z1098,(R (R Z5519 u96 96) u124 124),Z1098,Z1098⟩,(R u71 Z2023 71),(R u62 Z3193 62)⟩,⟨⟨(R u71 Z361 71),(R (R Z4911 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1358,(R Z5766 u124 124),Z1358,Z1358⟩,(R (R (R u108 (R Z2291 u76 76) 108) u112 112) u124 124),Z3517⟩,⟨⟨Z626,(R (R Z5103 u20 20) u84 84),Z626,Z626⟩,⟨(R u1 Z1663 1),Z6788,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2560,Z3759⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R (R (R Z5190 u20 20) u84 84) u120 120) u124 124),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u52 Z1834 52),Z7189,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u62 Z2789 62),(R (R Z4124 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z5264,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1905,Z7378,Z1905,Z1905⟩,(R u52 Z2890 52)⟩,⟨⟨Z268,(R Z4702 u124 124),Z268,Z268⟩,⟨(R u7 Z1146 7),(R (R Z5640 u96 96) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2083,Z3341⟩,⟨⟨(R u65 Z427 65),Z5006,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R Z5840 u112 112) u120 120),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,(R u62 Z2351 62),Z3609⟩,⟨⟨Z663,(R (R Z5130 u20 20) u84 84),Z663,Z663⟩,⟨Z1741,Z6888,Z1741,Z1741⟩,Z2657,Z3825⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4322,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u20 20),(R Z5304 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1957,(R Z7450 u28 28),Z1957,Z1957⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z314 7),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1203 u20 20),(R Z5703 u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R Z2159 u44 44),Z3422⟩,⟨⟨Z493,(R Z5051 u120 120),Z493,Z493⟩,⟨(R u62 Z1504 62),Z6043,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2423,Z3651⟩,⟨⟨(R u7 Z714 7),(R (R Z5151 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1763,Z6925,Z1763,Z1763⟩,(R u52 Z2678 52),Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4454 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1054,Z5475,Z1054,Z1054⟩,⟨(R u7 Z1995 7),Z7718,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u71 Z331 71),(R Z4890 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),(R Z5740 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u108 Z2222 108),Z3456⟩,⟨⟨Z545,(R (R Z5090 u20 20) u84 84),Z545,Z545⟩,⟨(R u127 Z1594 127),Z6743,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u57 Z2512 57),Z3713⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5174 u20 20) u84 84) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1815,Z7056,Z1815,Z1815⟩,(R (R Z2766 u118 118) u125 125),(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4570,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1105,(R Z5574 u120 120),Z1105,Z1105⟩,Z2036,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨(R u71 Z365 71),(R (R Z4916 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1372,(R (R Z5772 u112 112) u124 124),Z1372,Z1372⟩,Z2295,Z3524⟩,⟨⟨Z632,(R (R Z5111 u20 20) u84 84),Z632,Z632⟩,⟨(R u65 Z1692 65),Z6810,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3776⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5220 u124 124),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1848,Z7199,Z1848,Z1848⟩,Z2826,(R (R Z4142 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4206,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,(R Z5274 u120 120),Z897,Z897⟩,⟨Z1921,Z7412,Z1921,Z1921⟩,(R Z2902 u64 64)⟩,⟨⟨Z291,(R (R (R Z4733 u20 20) u76 76) u84 84),Z291,Z291⟩,⟨(R u71 Z1161 71),Z5653,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2112 121),Z3355⟩,⟨⟨Z436,Z5015,Z436,Z436⟩,⟨Z1464,(R Z5854 u120 120),Z1464,Z1464⟩,(R u62 Z2360 62),Z3614⟩,⟨⟨Z678,(R (R (R Z5135 u20 20) u84 84) u120 120),Z678,Z678⟩,⟨Z1749,Z6892,Z1749,Z1749⟩,(R Z2661 u116 116),Z3835⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4350,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),(R (R Z5310 u120 120) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1973 u118 118),Z7463,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z318 71),(R (R Z4782 u76 76) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5713,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,(R u108 Z2166 108),Z3428⟩,⟨⟨Z514,(R (R (R Z5060 u20 20) u84 84) u96 96),Z514,Z514⟩,⟨(R u62 Z1516 62),Z6323,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2438,Z3670⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5155 u20 20) u84 84) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,Z6941,Z1788,Z1788⟩,(R u52 (R Z2691 u20 20) 52),Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4474,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,Z5482,Z1070,Z1070⟩,(R u71 Z2010 71),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u7 Z335 7),(R (R Z4899 u76 76) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1322 90),(R Z5745 u124 124),(R u90 Z1322 90),(R u90 Z1322 90)⟩,Z2228,Z3488⟩,⟨⟨Z557,(R (R Z5094 u20 20) u84 84),Z557,Z557⟩,⟨Z1614,Z6757,Z1614,Z1614⟩,(R u121 Z2541 121),Z3735⟩,⟨⟨Z771,(R (R Z5179 u20 20) u84 84),Z771,Z771⟩,⟨Z1819,(R Z7072 u28 28),Z1819,Z1819⟩,(R Z2771 u125 125),(R (R Z4042 u76 76) u124 124)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4610 u120 120),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5591 u96 96) u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2047,(R u127 Z3255 127)⟩,⟨⟨(R u71 Z369 71),(R Z4924 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1378,(R (R Z5786 u120 120) u124 124),Z1378,Z1378⟩,Z2316,Z3545⟩,⟨⟨Z644,(R (R (R Z5116 u20 20) u84 84) u96 96),Z644,Z644⟩,⟨(R u65 Z1700 65),(R Z6839 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3795⟩,⟨⟨(R u1 Z823 1),(R Z5233 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z1855 108),(R Z7250 u28 28),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R Z2849 u63 63),(R (R Z4154 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4170 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R (R Z5245 u96 96) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,Z7273,Z1879,Z1879⟩,(R u127 Z2866 127)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4640 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5606 u96 96) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2057,Z3321⟩,⟨⟨(R u1 Z392 1),(R Z4977 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1387,(R (R Z5820 u112 112) u120 120),Z1387,Z1387⟩,Z2336,Z3572⟩,⟨⟨Z651,(R (R (R Z5121 u20 20) u84 84) u96 96),Z651,Z651⟩,⟨Z1712,Z6856,Z1712,Z1712⟩,Z2629,Z3805⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4226 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z910 90),(R Z5290 u124 124),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1928,Z7427,Z1928,Z1928⟩,(R u57 Z2942 57)⟩,⟨⟨Z298,(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),Z298,Z298⟩,⟨(R u71 Z1171 71),Z5693,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2123 121),Z3382⟩,⟨⟨Z462,(R Z5033 u120 120),Z462,Z462⟩,⟨Z1485,(R Z5863 u120 120),Z1485,Z1485⟩,(R u62 Z2368 62),Z3620⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5143 u20 20) u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1755,Z6898,Z1755,Z1755⟩,(R u52 Z2667 52),Z3860⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4408,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z5451 u120 120),Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z7482,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4836 u76 76) u96 96) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5727,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2200,Z3443⟩,⟨⟨Z532,(R (R (R Z5066 u20 20) u84 84) u112 112),Z532,Z532⟩,⟨Z1558,Z6713,Z1558,Z1558⟩,(R Z2449 u112 112),Z3691⟩,⟨⟨(R u71 Z739 71),(R (R Z5166 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1794,Z7017,Z1794,Z1794⟩,Z2741,Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4494,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R (R Z5506 u120 120) u124 124),Z1076,Z1076⟩,(R u71 Z2019 71),(R u62 Z3182 62)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4908 u20 20) u84 84) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5761 u112 112),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,Z2241,Z3503⟩,⟨⟨Z620,(R (R (R Z5099 u20 20) u84 84) u120 120),Z620,Z620⟩,⟨(R (R Z1631 u28 28) u64 64),Z6782,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u121 Z2550 121),Z3756⟩,⟨⟨Z780,(R (R (R Z5185 u20 20) u84 84) u124 124),Z780,Z780⟩,⟨(R u52 Z1828 52),Z7147,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u62 Z2783 62),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4177 u20 20) u84 84) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R Z5256 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z7300,Z1897,Z1897⟩,(R u52 Z2884 52)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4662 u112 112) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5635 u96 96) u112 112) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2080 u112 112) u120 120),Z3335⟩,⟨⟨(R u65 Z421 65),Z4998,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,(R Z5832 u120 120),Z1391,Z1391⟩,(R (R Z2345 u110 110) u125 125),Z3595⟩,⟨⟨Z655,(R (R (R (R Z5125 u20 20) u84 84) u96 96) u124 124),Z655,Z655⟩,⟨Z1732,Z6885,Z1732,Z1732⟩,Z2652,Z3822⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4242 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),Z5299,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1950,(R Z7444 u28 28),Z1950,Z1950⟩,(R u57 Z2948 57)⟩,⟨⟨(R u7 Z308 7),(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1182,(R Z5699 u120 120),Z1182,Z1182⟩,Z2131,Z3388⟩,⟨⟨(R u90 Z485 90),(R (R Z5040 u112 112) u124 124),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6029,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2405,Z3645⟩,⟨⟨(R u7 Z707 7),(R (R Z5148 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1760,Z6911,Z1760,Z1760⟩,(R u52 Z2672 52),Z3864⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4438 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,(R Z5461 u120 120),Z1049,Z1049⟩,⟨(R u7 Z1990 7),Z7668,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z328 71),(R (R Z4881 u76 76) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1274 121),(R (R Z5736 u112 112) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u108 Z2217 108),Z3449⟩,⟨⟨(R Z541 u76 76),(R (R (R Z5070 u20 20) u84 84) u120 120),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1579 u63 63),Z6737,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R Z2479 u44 44) u64 64),Z3708⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5170 u20 20) u84 84) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1808,Z7042,Z1808,Z1808⟩,Z2758,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4522,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1101,(R Z5525 u112 112),Z1101,Z1101⟩,Z2024,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u71 Z362 71),(R (R Z4913 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1359,(R Z5768 u112 112),Z1359,Z1359⟩,(R (R u108 (R Z2292 u76 76) 108) u124 124),Z3519⟩,⟨⟨Z628,(R (R Z5105 u20 20) u84 84),Z628,Z628⟩,⟨(R u1 Z1666 1),Z6790,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u52 Z2576 52),Z3760⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z5209 u96 96),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨(R u52 Z1837 52),Z7191,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u62 Z2790 62),(R (R Z4131 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4182 u20 20) u84 84) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z887 u20 20),(R Z5265 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1914,Z7398,Z1914,Z1914⟩,(R u52 Z2891 52)⟩,⟨⟨Z269,(R Z4710 u120 120),Z269,Z269⟩,⟨(R u7 Z1148 7),(R (R Z5647 u96 96) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u57 Z2086 57),Z3351⟩,⟨⟨(R u65 Z428 65),(R Z5009 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R (R Z5847 u112 112) u120 120),Z1447,Z1447⟩,(R u62 Z2354 62),Z3610⟩,⟨⟨Z675,(R (R Z5132 u20 20) u84 84),Z675,Z675⟩,⟨Z1743,Z6889,Z1743,Z1743⟩,Z2658,Z3829⟩⟩,⟨⟨⟨Z35,Z4330,Z35,Z35⟩,⟨Z943,(R Z5305 u124 124),Z943,Z943⟩,⟨Z1963,Z7454,Z1963,Z1963⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z315 7),(R (R (R (R Z4766 u20 20) u76 76) u84 84) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1205 u20 20),(R (R Z5705 u120 120) u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2160 u44 44),Z3424⟩,⟨⟨Z499,(R (R Z5054 u120 120) u124 124),Z499,Z499⟩,⟨(R u62 Z1509 62),Z6175,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2425 u63 63),Z3661⟩,⟨⟨(R u7 Z716 7),(R (R Z5152 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z6933,Z1765,Z1765⟩,(R u52 Z2680 52),Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4458 u96 96) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1058,Z5476,Z1058,Z1058⟩,⟨(R u7 Z1996 7),(R Z7749 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z332 71),(R (R Z4891 u76 76) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),(R Z5741 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u108 Z2223 108),Z3469⟩,⟨⟨Z547,(R (R Z5091 u20 20) u84 84),Z547,Z547⟩,⟨(R u127 Z1595 127),Z6745,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u57 Z2518 57),Z3715⟩,⟨⟨Z758,(R (R (R (R Z5175 u20 20) u84 84) u112 112) u120 120),Z758,Z758⟩,⟨Z1816,Z7069,Z1816,Z1816⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4022 u76 76) u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4572,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1108,(R Z5581 u120 120),Z1108,Z1108⟩,Z2041,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1373,(R Z5777 u124 124),Z1373,Z1373⟩,Z2304,Z3527⟩,⟨⟨Z635,(R (R (R Z5112 u20 20) u84 84) u120 120),Z635,Z635⟩,⟨(R u65 Z1694 65),Z6811,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3780⟩,⟨⟨Z811,(R Z5222 u96 96),Z811,Z811⟩,⟨(R u108 Z1849 108),(R Z7217 u28 28),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2828,(R (R Z4144 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4208,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z899 90),(R Z5282 u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1922,(R Z7413 u28 28),Z1922,Z1922⟩,(R u57 Z2938 57)⟩,⟨⟨Z293,(R Z4746 u76 76),Z293,Z293⟩,⟨(R u71 Z1163 71),(R Z5656 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2115 121),Z3357⟩,⟨⟨Z440,Z5016,Z440,Z440⟩,⟨Z1469,(R Z5855 u124 124),Z1469,Z1469⟩,(R u62 Z2362 62),Z3615⟩,⟨⟨Z680,(R (R (R Z5136 u20 20) u84 84) u124 124),Z680,Z680⟩,⟨Z1750,Z6893,Z1750,Z1750⟩,(R Z2662 u116 116),Z3837⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4354,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),Z5427,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7467,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z319 71),(R (R Z4810 u76 76) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5714 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,Z2171,Z3430⟩,⟨⟨Z515,(R (R Z5061 u20 20) u84 84),Z515,Z515⟩,⟨(R u62 Z1520 62),Z6331,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u127 Z2439 127),Z3675⟩,⟨⟨(R u7 Z723 7),(R (R Z5159 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1789,Z6976,Z1789,Z1789⟩,Z2719,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4478,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1072,(R (R Z5491 u112 112) u120 120),Z1072,Z1072⟩,(R u71 Z2012 71),(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4901 u76 76) u120 120) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1328 90),(R Z5747 u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z2230,Z3489⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z5095 u20 20) u84 84) u112 112),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1620,Z6759,Z1620,Z1620⟩,(R u121 Z2542 121),Z3737⟩,⟨⟨Z773,(R (R (R Z5180 u20 20) u84 84) u120 120),Z773,Z773⟩,⟨(R u52 Z1821 52),Z7075,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u62 Z2774 62),(R (R Z4050 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4614 u124 124),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5594 u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2052,(R u127 Z3256 127)⟩,⟨⟨(R u71 Z370 71),(R Z4935 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1381,Z5802,Z1381,Z1381⟩,Z2318,Z3546⟩,⟨⟨Z646,(R (R (R Z5117 u20 20) u84 84) u96 96),Z646,Z646⟩,⟨(R u65 Z1701 65),(R Z6840 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2613,Z3799⟩,⟨⟨(R u65 Z840 65),(R Z5235 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z1859 108),(R Z7254 u28 28),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z2850 u63 63),(R (R Z4160 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26720 ok26720)
