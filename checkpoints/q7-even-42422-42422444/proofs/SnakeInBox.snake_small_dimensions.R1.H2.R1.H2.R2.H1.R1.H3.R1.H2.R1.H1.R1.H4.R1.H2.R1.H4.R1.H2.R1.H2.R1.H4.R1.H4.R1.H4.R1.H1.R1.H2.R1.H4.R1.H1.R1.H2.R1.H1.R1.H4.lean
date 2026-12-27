import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s26642 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7895909108658213191704) (lf 57349) (lf 57349)) (node (lf 12013854883) (lf 8634058110177997701172) (lf 12013854883) (lf 12013854883)) (node (lf 1531272257522516036) (lf 999917870841004064) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 8121147495)) (node (node (lf 684626317392527492) (lf 117658213859356) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12148170899) (lf 8855464092651374805076) (lf 12148170899) (lf 12148170899)) (lf 16711884953) (lf 3522845)) (node (node (lf 14161207443) (lf 125356540198966) (lf 14161207443) (lf 14161207443)) (node (lf 14295801989) (lf 999873890375434248) (lf 14295801989) (lf 14295801989)) (lf 15504007363) (lf 3391859)) (node (node (lf 5972893717) (lf 7527091331768779194412) (lf 5972893717) (lf 5972893717)) (node (lf 44535388921925) (lf 909808493555613716) (lf 44535388921925) (lf 44535388921925)) (lf 1117024664621465828) (lf 15436144742))) (node (node (node (lf 1597573) (lf 136349643374616) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 7896161326730020814902) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 122610110882003) (lf 8191327239711350259754) (lf 122610110882003) (lf 122610110882003)) (lf 8121147497)) (node (node (lf 112711552835717) (lf 8043591149838238384156) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691405351) (lf 8486529212276024311894) (lf 3691405351) (lf 3691405351)) (lf 1794253) (lf 3522869)) (node (node (lf 117110136283283) (lf 125358016593996) (lf 117110136283283) (lf 117110136283283)) (node (lf 15503909063) (lf 666609712812425228) (lf 15503909063) (lf 15503909063)) (lf 1044961022799544484) (lf 3506559)) (node (node (lf 50031738724379) (lf 8412634126500250615852) (lf 50031738724379) (lf 50031738724379)) (node (lf 5302214727) (lf 8191291198819703324692) (lf 5302214727) (lf 5302214727)) (lf 876621) (lf 1026919680415924276))) (node (node (node (lf 4630585349) (lf 8043600154838469885976) (lf 4630585349) (lf 4630585349)) (node (lf 58827831894059) (lf 9150611983537613340730) (lf 58827831894059) (lf 58827831894059)) (node (lf 9076798002144061571222) (lf 8560262138778398425162) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227907)) (node (node (lf 1187975) (lf 8855491083462813499420) (lf 1187975) (lf 1187975)) (node (lf 172627285393434) (lf 8486529217773582450784) (lf 172627285393434) (lf 172627285393434)) (lf 123710025195735) (lf 3178833)) (node (node (lf 1237015) (lf 128657222615126) (lf 1237015) (lf 1237015)) (node (lf 15638077637) (lf 7305604284502109274124) (lf 15638077637) (lf 15638077637)) (lf 135805324288199) (lf 1035911486507892760)) (node (node (lf 18143888187405) (lf 8634058105779951190060) (lf 18143888187405) (lf 18143888187405)) (node (lf 8781650092566125297862) (lf 8560199059796312801302) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 110620845065368920025317422) (lf 1008922874092453972))) (node (node (node (lf 1105927) (lf 8265105198911463276568) (lf 1105927) (lf 1105927)) (node (lf 95119165653132) (lf 8855473095452583051340) (lf 95119165653132) (lf 95119165653132)) (lf 14564384981) (lf 3211535)) (node (node (lf 9731940489) (lf 100067638165556) (lf 9731940489) (lf 9731940489)) (node (lf 13624729795) (lf 630578716770140168) (lf 13624729795) (lf 13624729795)) (lf 1585320401457315872) (lf 3391835)) (node (node (lf 7895918115861830975622) (lf 131956697071716) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 58829979623499) (lf 8781650055176219508748) (lf 58829979623499) (lf 58829979623499)) (lf 1908841) (lf 1116978478823964700)) (node (node (lf 14966579351) (lf 9150404814656219037748) (lf 14966579351) (lf 14966579351)) (node (lf 132506252353681) (lf 8560181047596826542106) (lf 132506252353681) (lf 132506252353681)) (lf 16175194345) (lf 1008926172627337306)))) (node (node (node (node (lf 548869) (lf 94568200896536) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 9150593965840568942644) (lf 1351717) (lf 1351717)) (node (lf 14564368533) (lf 8191327236412815376420) (lf 14564368533) (lf 14564368533)) (lf 974935)) (node (node (lf 352267) (lf 126454307012636) (lf 352267) (lf 352267)) (node (lf 12550824083) (lf 8855491114249139077204) (lf 12550824083) (lf 12550824083)) (lf 1558297154224275530) (lf 3260709)) (node (node (lf 1220629) (lf 136351656640566) (lf 1220629) (lf 1220629)) (node (lf 8412670172895966150788) (lf 7305658325498614562824) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8634112179769926238370) (lf 3375481)) (node (node (lf 5972893705) (lf 8264961094718503436332) (lf 5972893705) (lf 5972893705)) (node (lf 5436448837) (lf 1044916484389994516) (lf 5436448837) (lf 5436448837)) (lf 61030076604459) (lf 16107266160))) (node (node (node (lf 1597575) (lf 7895981166252251250712) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 9150539923744552026166) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 135804250415303) (lf 8781650085962545086532) (lf 135804250415303) (lf 135804250415303)) (lf 136905708339416)) (node (node (lf 7527046286980976582794) (lf 9150404801462079504412) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 100617327796375) (lf 9150639020528540401750) (lf 100617327796375) (lf 100617327796375)) (lf 1843357) (lf 3547567)) (node (node (lf 99516071190661) (lf 117661971955796) (lf 99516071190661) (lf 99516071190661)) (node (lf 8486466157489704943750) (lf 7231790286609372577804) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 61029942616163) (lf 10200743947)) (node (node (lf 102814874558611) (lf 9150503889449974857772) (lf 102814874558611) (lf 102814874558611)) (node (lf 7449731143) (lf 8781695095570539806740) (lf 7449731143) (lf 7449731143)) (lf 925741) (lf 1116991672695062580))) (node (node (node (lf 4630814725) (lf 7896125281440327368728) (lf 4630814725) (lf 4630814725)) (node (lf 129204227498147) (lf 8634031101774372962380) (lf 129204227498147) (lf 129204227498147)) (node (lf 1777753) (lf 8560262142076933308496) (lf 1777753) (lf 1777753)) (lf 3514795)) (node (node (lf 1695883) (lf 100067101294636) (lf 1695883) (lf 1695883)) (node (lf 1532087) (lf 8855491120846208843872) (lf 1532087) (lf 1532087)) (lf 122610245099679) (lf 3342673)) (node (node (lf 84023517438318590189256710) (lf 125358956118106) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15637979273) (lf 747674506507845644) (lf 15637979273) (lf 15637979273)) (lf 131407143526567) (lf 10470121500)) (node (node (lf 86321998758028) (lf 8855446056262632734764) (lf 86321998758028) (lf 86321998758028)) (node (lf 12396716465226540220432) (lf 8560262110191096102934) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 131407411994831) (lf 1053958870366240852))) (node (node (node (lf 581639) (lf 8265123213309972791320) (lf 581639) (lf 581639)) (node (lf 1417361) (lf 8043744303011894837332) (lf 1417361) (lf 1417361)) (lf 136904298930391) (lf 3326223)) (node (node (lf 14026940553) (lf 119858847760436) (lf 14026940553) (lf 14026940553)) (node (lf 15235375299) (lf 6051198663690790535176) (lf 15235375299) (lf 15235375299)) (lf 15101272273) (lf 3318163)) (node (node (lf 1253401) (lf 136354877866086) (lf 1253401) (lf 1253401)) (node (lf 99740291233317385788735498) (lf 8191029990041315360788) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 66528037642341) (lf 12080734260)) (node (node (lf 10625473221738958618640) (lf 8633995059783214399540) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 6107603027) (lf 8781650062872800903194) (lf 6107603027) (lf 6107603027)) (lf 974947) (lf 1035953267949748324)))) (node (node (node (node (lf 286739) (lf 116558433779736) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 8855491096656953032756) (lf 125905692565667) (lf 125905692565667)) (node (lf 52232775721031) (lf 8781559997477323096102) (lf 52232775721031) (lf 52232775721031)) (lf 16712130791)) (node (node (lf 1400971) (lf 6641602571436743295004) (lf 1400971) (lf 1400971)) (node (lf 3557072917) (lf 8486484176279750525014) (lf 3557072917) (lf 3557072917)) (lf 14698504347) (lf 3260711)) (node (node (lf 46732801155093) (lf 126456320278586) (lf 46732801155093) (lf 46732801155093)) (node (lf 12027736550504384708614) (lf 8781541966586139164680) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 57731139018789) (lf 3506553)) (node (node (lf 119307280490633) (lf 9150404810258172526636) (lf 119307280490633) (lf 119307280490633)) (node (lf 112713566560397) (lf 7305649324896429572116) (lf 112713566560397) (lf 112713566560397)) (lf 129207851638955) (lf 1026915282369413164))) (node (node (node (lf 1335443) (lf 8043591147639215128600) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 9150593966940080570422) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 122609976631447) (lf 8560226107782356140102) (lf 122609976631447) (lf 122609976631447)) (lf 16712007896)) (node (node (lf 647185) (lf 9150539909450900865052) (lf 647185) (lf 647185)) (node (lf 135801968320663) (lf 9150593986731289870426) (lf 135801968320663) (lf 135801968320663)) (lf 1008926177527169180) (lf 3211591)) (node (node (lf 117110136348821) (lf 126458065109076) (lf 117110136348821) (lf 117110136348821)) (node (lf 13356277897) (lf 7969660049559096819724) (lf 13356277897) (lf 13356277897)) (lf 57731273252903) (lf 819738704125280280)) (node (node (lf 8043492070650799079562) (lf 8634031084182186917932) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14966989007) (lf 972859988789952534) (lf 14966989007) (lf 14966989007)) (lf 1957999) (lf 1053944576715079738))) (node (node (node (lf 13221568645) (lf 9150503878454858579992) (lf 13221568645) (lf 13221568645)) (node (lf 1053936882281627786) (lf 8412697194487219961932) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 66526963769431) (lf 8560289168072744091736) (lf 66526963769431) (lf 66526963769431)) (lf 3260681)) (node (node (lf 927828394321723526) (lf 117659287601196) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12483739806) (lf 8855491123045232099428) (lf 12483739806) (lf 12483739806)) (lf 1008928926708908190) (lf 3490133)) (node (node (lf 100615582834835) (lf 136354072559706) (lf 100615582834835) (lf 100615582834835)) (node (lf 15638143113) (lf 972854491231813644) (lf 15638143113) (lf 15638143113)) (lf 131407143297191) (lf 837755301926486044)) (node (node (lf 6375612447) (lf 8634112148975479734316) (lf 6375612447) (lf 6375612447)) (node (lf 15101206735) (lf 738675003700281370) (lf 15101206735) (lf 15101206735)) (lf 131957436235982) (lf 1008923973335646294))) (node (node (node (lf 1630343) (lf 9150611964845915668504) (lf 1630343) (lf 1630343)) (node (lf 16107536528) (lf 8855401042256591503444) (lf 16107536528) (lf 16107536528)) (lf 136903762043033) (lf 3277079)) (node (node (lf 1812111379) (lf 128654940913716) (lf 1812111379) (lf 1812111379)) (node (lf 13758931139) (lf 675614713043927048) (lf 13758931139) (lf 13758931139)) (lf 7181492323) (lf 3490145)) (node (node (lf 2214797335) (lf 6862999537914772619308) (lf 2214797335) (lf 2214797335)) (node (lf 120410416439491) (lf 7305604288900155785236) (lf 120410416439491) (lf 120410416439491)) (lf 136904835916005) (lf 14228185172)) (node (node (lf 2617548835) (lf 8634031088580233429044) (lf 2617548835) (lf 2617548835)) (node (lf 14295916691) (lf 972886377069330464) (lf 14295916691) (lf 14295916691)) (lf 2023635) (lf 1117018059967332363)))) (node (node (node (node (lf 1106053) (lf 125354526933016) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 8265060179407863906358) (lf 125905692565637) (lf 125905692565637)) (node (lf 52232641372183) (lf 8560262118987189125158) (lf 52232641372183) (lf 52232641372183)) (lf 16577781943)) (node (node (lf 81000833945388945089052676) (lf 8264916049926136627228) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148162708) (lf 8412724221582542372950) (lf 12148162708) (lf 12148162708)) (lf 120410684874907) (lf 3195179)) (node (node (lf 86321931657363) (lf 116561923440716) (lf 86321931657363) (lf 86321931657363)) (node (lf 14430036163) (lf 8560289124092278980616) (lf 14430036163) (lf 14430036163)) (lf 125909316706469) (lf 3359103)) (node (node (lf 972861642219094152) (lf 7822338316140471222316) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5436465227) (lf 8191237155624174780436) (lf 5436465227) (lf 5436465227)) (lf 129207784521898) (lf 819754097556504628))) (node (node (node (lf 1089541) (lf 8855247886883911794712) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 9150539925943575281722) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 135804653068439) (lf 8781650087062056714310) (lf 135804653068439) (lf 135804653068439)) (lf 25636487262)) (node (node (lf 647199) (lf 8634085118581622439964) (lf 647199) (lf 647199)) (node (lf 8120623129) (lf 9150612001129799385178) (lf 8120623129) (lf 8120623129)) (lf 6510338135) (lf 3342663)) (node (node (lf 7822230220957885309074) (lf 119861129461846) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 15638143175) (lf 8559964867118130970636) (lf 15638143175) (lf 15638143175)) (lf 128108608643271) (lf 981868290979348504)) (node (node (lf 1286173) (lf 8634040091381441675308) (lf 1286173) (lf 1286173)) (node (lf 16040714443) (lf 8191102048734865047574) (lf 16040714443) (lf 16040714443)) (lf 7584210991) (lf 963886877550231636))) (node (node (node (lf 11074183301) (lf 8412670144302153367576) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 8855446073854818779212) (lf 1417261) (lf 1417261)) (lf 53332287332377) (lf 3244301)) (node (node (lf 5435957261) (lf 126455380754476) (lf 5435957261) (lf 5435957261)) (node (lf 13356277955) (lf 9150666050922397696102) (lf 13356277955) (lf 13356277955)) (lf 53332690018385) (lf 3424599)) (node (node (lf 118209782161559) (lf 131956428636256) (lf 118209782161559) (lf 118209782161559)) (node (lf 1044953874094915720) (lf 8560181039900245147660) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 8781695141208057757862) (lf 981870490002604060)) (node (node (lf 10671579287) (lf 7896026217641687826484) (lf 10671579287) (lf 10671579287)) (node (lf 14027432081) (lf 909811792090497050) (lf 14027432081) (lf 14027432081)) (lf 7584211025) (lf 1035945571368353878))) (node (node (node (lf 1188963496369373188) (lf 9150666008041444212760) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3959873587) (lf 8412724220483030745172) (lf 3959873587) (lf 3959873587)) (lf 136903762026649) (lf 3244315)) (node (node (lf 12013707411) (lf 116560447045686) (lf 12013707411) (lf 12013707411)) (node (lf 125908377182403) (lf 8559964864919107715080) (lf 125908377182403) (lf 125908377182403)) (lf 15772459235) (lf 3309929)) (node (node (lf 5972893719) (lf 8264952087519248678956) (lf 5972893719) (lf 5972893719)) (node (lf 8634058124478226456714) (lf 738671705165398036) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 136905372803301) (lf 14630871130)) (node (node (lf 11476967587) (lf 8265105214304626065460) (lf 11476967587) (lf 11476967587)) (node (lf 14698569923) (lf 999910174259494944) (lf 14698569923) (lf 14698569923)) (lf 1728691) (lf 1117021359509012586))))) (node (node (node (node (node (lf 90117) (lf 8412417942723020161048) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 9150566944242804670516) (lf 15235080355) (lf 15235080355)) (node (lf 1531272257522515988) (lf 1044953867785797664) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 8121147479)) (node (node (lf 1138699) (lf 119857237147676) (lf 1138699) (lf 1138699)) (node (lf 12282388643) (lf 9150611997831264501844) (lf 12282388643) (lf 12282388643)) (lf 9150593986187843240088) (lf 3178785)) (node (node (lf 12013756563) (lf 126456051843126) (lf 12013756563) (lf 12013756563)) (node (lf 15369543813) (lf 1044909887320227848) (lf 15369543813) (lf 15369543813)) (lf 15504007331) (lf 3424627)) (node (node (lf 2214797321) (lf 7822239236948668891180) (lf 2214797321) (lf 2214797321)) (node (lf 5436448843) (lf 936830091722489876) (lf 5436448843) (lf 5436448843)) (lf 1925227) (lf 15436177510))) (node (node (node (lf 1138823) (lf 6641602569237720039448) (lf 1138823) (lf 1138823)) (node (lf 1026919682161262724) (lf 8265096208204882935862) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 119311441748167) (lf 8560289142783976652842) (lf 119311441748167) (lf 119311441748167)) (lf 8121032793)) (node (node (lf 6346382602072256233604) (lf 8412526031313100505116) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691307031) (lf 8634103164865969160278) (lf 3691307031) (lf 3691307031)) (lf 1794205) (lf 3391803)) (node (node (lf 86321931657349) (lf 128656551526476) (lf 86321931657349) (lf 86321931657349)) (node (lf 118211393151171) (lf 6051198665889813790732) (lf 118211393151171) (lf 118211393151171)) (lf 125909249589412) (lf 702645113813434392)) (node (node (lf 50031738740763) (lf 8486421102795223040044) (lf 50031738740763) (lf 50031738740763)) (node (lf 6375989323) (lf 8191327227616722354196) (lf 6375989323) (lf 6375989323)) (lf 876589) (lf 1035926879670681652))) (node (node (node (lf 1409392645) (lf 8264961083723387158552) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 9150666026733141884986) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9076770979996205891734) (lf 8560289160376162697290) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3252619)) (node (node (lf 1302673) (lf 9150638988642703196188) (lf 1302673) (lf 1302673)) (node (lf 12550824107) (lf 8634103170363527299168) (lf 12550824107) (lf 12550824107)) (lf 123710025162959) (lf 3211601)) (node (node (lf 47832447000599) (lf 131955757547606) (lf 47832447000599) (lf 47832447000599)) (node (lf 14027366537) (lf 7453178237092054122508) (lf 14027366537) (lf 14027366537)) (lf 135805324288167) (lf 1053925885017407512)) (node (node (lf 1279039888305635348) (lf 8855419034664868462636) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1712209) (lf 8191291199919214952470) (lf 1712209) (lf 1712209)) (lf 132507192090855) (lf 1026937272601968724))) (node (node (node (lf 73735) (lf 8412679151501408124952) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 8855491109851092566092) (lf 3154468903) (lf 3154468903)) (lf 136903762043093) (lf 3244303)) (node (node (lf 1187981) (lf 112162266251316) (lf 1187981) (lf 1187981)) (node (lf 14161600707) (lf 5534689829625983565832) (lf 14161600707) (lf 14161600707)) (lf 1585320401054597152) (lf 3440987)) (node (node (lf 7896026202252887867526) (lf 136354743648356) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 99739700883462732043010058) (lf 8781695091172493295628) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129454243941) (lf 11543830572)) (node (node (lf 1826975) (lf 8412553066105004310580) (lf 1826975) (lf 1826975)) (node (lf 8855446076609906966672) (lf 8191291202118238208026) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16175194321) (lf 1026940571136852058)))) (node (node (node (node (lf 155659) (lf 98966247473176) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 8634103146174271488052) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295802005) (lf 7453376409769309945894) (lf 14295802005) (lf 14295802005)) (lf 974903)) (node (node (lf 614411) (lf 128653330300956) (lf 614411) (lf 614411)) (node (lf 6863008549520194945170) (lf 9150639019429028773972) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1558297154224275482) (lf 3309861)) (node (node (lf 46732801122323) (lf 112162668904506) (lf 46732801122323) (lf 46732801122323)) (node (lf 1630279) (lf 8191102041038283653128) (lf 1630279) (lf 1630279)) (lf 1876069) (lf 3408249)) (node (node (lf 84122774184073) (lf 8412535047308448284716) (lf 84122774184073) (lf 84122774184073)) (node (lf 44535388872717) (lf 1071938082556870676) (lf 44535388872717) (lf 44535388872717)) (lf 131407411962059) (lf 16644104312))) (node (node (node (lf 1204363) (lf 8264916047727113371672) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 8486466144289054965814) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119311441649815) (lf 8560199086184591867974) (lf 119311441649815) (lf 119311441649815)) (lf 16712122600)) (node (node (lf 7527046286980775231620) (lf 8043735265026314502172) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282290327) (lf 8412724223781565628506) (lf 12282290327) (lf 12282290327)) (lf 1745101) (lf 3178821)) (node (node (lf 117108257235077) (lf 119860995244116) (lf 117108257235077) (lf 117108257235077)) (node (lf 14027382981) (lf 7305577262904345001996) (lf 14027382981) (lf 14027382981)) (lf 57731273482311) (lf 10201686040)) (node (node (lf 120409073885339) (lf 7896161321232462676012) (lf 120409073885339) (lf 120409073885339)) (node (lf 7449862223) (lf 8559982887014198624278) (lf 7449862223) (lf 7449862223)) (lf 827469) (lf 1116991672963498036))) (node (node (node (lf 9463472261) (lf 8412634115505134338072) (lf 9463472261) (lf 9463472261)) (node (lf 129205167038635) (lf 8855392030659290234956) (lf 129205167038635) (lf 129205167038635)) (node (lf 53332287348821) (lf 8560289163674697580624) (lf 53332287348821) (lf 53332287348821)) (lf 3178761)) (node (node (lf 1302663) (lf 102266124582956) (lf 1302663) (lf 1302663)) (node (lf 1532063) (lf 9150639026026098540640) (lf 1532063) (lf 1532063)) (lf 1008928926708973774) (lf 3375445)) (node (node (lf 84023517546404981246148614) (lf 126458467762266) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 15638143185) (lf 765688905285763084) (lf 15638143185) (lf 15638143185)) (lf 127008828350631) (lf 810733703893778460)) (node (node (lf 1302559) (lf 8634103141776224976940) (lf 1302559) (lf 1302559)) (node (lf 12396716473473078771728) (lf 8560289131788860375062) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 131957436268774) (lf 1080980468130512980))) (node (node (node (lf 1122439) (lf 8412724187497681911832) (lf 1122439) (lf 1122439)) (node (lf 1974445) (lf 8265105231896812109908) (lf 1974445) (lf 1974445)) (lf 123709622509721) (lf 3195157)) (node (node (lf 1712273) (lf 123157382692916) (lf 1712273) (lf 1712273)) (node (lf 8338874188302428700867) (lf 7969660047360073564168) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 123709958062288) (lf 3375457)) (node (node (lf 18143619768341) (lf 131957099724906) (lf 18143619768341) (lf 18143619768341)) (node (lf 113813212455107) (lf 6051225691885624573972) (lf 113813212455107) (lf 113813212455107)) (lf 1621357445551800420) (lf 12214919222)) (node (node (lf 87046200935750735069642768) (lf 8855355988668131672116) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6107619411) (lf 1044926379994693664) (lf 6107619411) (lf 6107619411)) (lf 679987) (lf 1053967666459263076)))) (node (node (node (node (lf 548883) (lf 117657945423896) (lf 548883) (lf 548883)) (node (lf 125906229436579) (lf 9150666023434607001652) (lf 125906229436579) (lf 125906229436579)) (node (lf 52232775720983) (lf 8191291208715307974694) (lf 52232775720983) (lf 52232775720983)) (lf 16712130775)) (node (node (lf 1663115) (lf 6715389547731715719196) (lf 1663115) (lf 1663115)) (node (lf 1387137825643986964) (lf 8634058128869695373398) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 122610245066955) (lf 3309863)) (node (node (lf 46732801187861) (lf 128655343566906) (lf 46732801187861) (lf 46732801187861)) (node (lf 12027736550504854511622) (lf 8191291192222633558024) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 13134550210374361710628) (lf 3187075)) (node (node (lf 84122707067016) (lf 8412553061706957799468) (lf 84122707067016) (lf 84122707067016)) (node (lf 13758931085) (lf 8781388850795878055956) (lf 13758931085) (lf 13758931085)) (lf 130857656139978) (lf 1035922481624170540))) (node (node (node (lf 1597587) (lf 8264952076524132401176) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 8634103147273783115830) (lf 127005875298467) (lf 127005875298467)) (node (lf 118211661586583) (lf 8191327255104513048646) (lf 118211661586583) (lf 118211661586583)) (lf 210014640652382)) (node (node (lf 385035) (lf 8043744272225569259548) (lf 385035) (lf 385035)) (node (lf 1107986125593821334) (lf 8486529214475047567450) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1826911) (lf 3227975)) (node (node (lf 117110136283269) (lf 128657088397396) (lf 117110136283269) (lf 117110136283269)) (node (lf 14564335815) (lf 8191020978444014092300) (lf 14564335815) (lf 14564335815)) (lf 61029808136231) (lf 819738704393715736)) (node (node (lf 8043618172539944263818) (lf 9150539918246993887276) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16040730831) (lf 999881586956828694) (lf 16040730831) (lf 16040730831)) (lf 62129856929895) (lf 1026932874555457612))) (node (node (node (lf 10000375941) (lf 7896161310237346398232) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578930204810) (lf 8634058123372137234508) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 53332287348761) (lf 8781650096957661364312) (lf 53332287348761) (lf 53332287348761)) (lf 3293449)) (node (node (lf 1187857) (lf 119858310889516) (lf 1187857) (lf 1187857)) (node (lf 4765294659) (lf 9150639028225121796196) (lf 4765294659) (lf 4765294659)) (lf 1008928926440472734) (lf 3539285)) (node (node (lf 118207768879251) (lf 125359358771296) (lf 118207768879251) (lf 118207768879251)) (node (lf 1044953874766020804) (lf 999876089398689804) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 135805189808295) (lf 918820095219302428)) (node (node (lf 2080595991) (lf 8855491092258906521644) (lf 2080595991) (lf 2080595991)) (node (lf 16174948559) (lf 747682203089240090) (lf 16174948559) (lf 16174948559)) (lf 131407344877774) (lf 1008923970718318603))) (node (node (node (lf 9739988966106397196292) (lf 8634112137980363456536) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1466419) (lf 9150548947436481200212) (lf 1466419) (lf 1466419)) (lf 15101272277) (lf 3293463)) (node (node (lf 1812127763) (lf 131953475846196) (lf 1812127763) (lf 1812127763)) (node (lf 14295802051) (lf 6124994647185017716744) (lf 14295802051) (lf 14295802051)) (lf 6913024067) (lf 3514795)) (node (node (lf 48930482233367) (lf 7527082324569524437036) (lf 48930482233367) (lf 48930482233367)) (node (lf 129206509461699) (lf 7453178241490100633620) (lf 129206509461699) (lf 129206509461699)) (lf 15638257893) (lf 14228217940)) (node (node (lf 2885984291) (lf 8855392017465150701620) (lf 2885984291) (lf 2885984291)) (node (lf 14698602707) (lf 999907975236206624) (lf 14698602707) (lf 14698602707)) (lf 2023603) (lf 1117018061242564708)))) (node (node (node (node (lf 1138821) (lf 126454038577176) (lf 1138821) (lf 1138821)) (node (lf 125906229436549) (lf 8633995060882726027318) (lf 125906229436549) (lf 125906229436549)) (node (lf 103367511432038939215151174) (lf 8560289140584953397286) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577650871)) (node (node (lf 81000834017446539126980612) (lf 8412490002516081475612) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99517749035156) (lf 8486511197877514797142) (lf 99517749035156) (lf 99517749035156)) (lf 999919527894007962) (lf 3244331)) (node (node (lf 99516071190675) (lf 117661435084876) (lf 99516071190675) (lf 99516071190675)) (node (lf 15503777987) (lf 8781650052977196253192) (lf 15503777987) (lf 15503777987)) (lf 128108474179749) (lf 3383707)) (node (node (lf 118757524684936) (lf 7896125292435443646508) (lf 118757524684936) (lf 118757524684936)) (node (lf 5436465223) (lf 8191246162823429537812) (lf 5436465223) (lf 5436465223)) (lf 1071985919098699946) (lf 837768496066019380))) (node (node (node (lf 872488965) (lf 9150395792063801491480) (lf 872488965) (lf 872488965)) (node (lf 126456052375686) (lf 9150548933142830039098) (lf 126456052375686) (lf 126456052375686)) (node (lf 135804116066455) (lf 8781695123058330501190) (lf 135804116066455) (lf 135804116066455)) (lf 3162371)) (node (node (lf 647215) (lf 8634103132980131954716) (lf 647215) (lf 647215)) (node (lf 8120606745) (lf 8855491117547673960538) (lf 8120606745) (lf 8120606745)) (lf 6510338079) (lf 3162443)) (node (node (lf 7822230218758660702340) (lf 123159664394326) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 14564253833) (lf 6051225687487578062860) (lf 14564253833) (lf 14564253833)) (lf 128108608643239) (lf 1008889888475185176)) (node (node (lf 18143888236565) (lf 8855401020266358947884) (lf 18143888236565) (lf 18143888236565)) (node (lf 14966972615) (lf 8191246163922941165590) (lf 14966972615) (lf 14966972615)) (lf 7449960551) (lf 963886877818667092))) (node (node (node (lf 13221666949) (lf 8855392002071987912728) (lf 13221666949) (lf 13221666949)) (node (lf 11611234469) (lf 8634103159368411021388) (lf 11611234469) (lf 11611234469)) (lf 66526426865689) (lf 3260685)) (node (node (lf 2214731785) (lf 128654404042796) (lf 2214731785) (lf 2214731785)) (node (lf 13624713411) (lf 9150666053121420951658) (lf 13624713411) (lf 13624713411)) (lf 53332689952801) (lf 3490135)) (node (node (lf 118209782145171) (lf 136354475212896) (lf 118209782145171) (lf 118209782145171)) (node (lf 1044953874766020744) (lf 8560199054298754662412) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 9076843046387410583718) (lf 1008892087766876188)) (node (node (lf 1302683) (lf 8264961099116549947444) (lf 1302683) (lf 1302683)) (node (lf 16175079633) (lf 972862187813208090) (lf 16175079633) (lf 16175079633)) (lf 62129856913489) (lf 1053959969609433174))) (node (node (node (lf 1188963496839159814) (lf 94568469331996) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12282405043) (lf 8855446078252865290324) (lf 12282405043) (lf 12282405043)) (lf 16711950553) (lf 3277083)) (node (node (lf 14161191059) (lf 117659958689846) (lf 14161191059) (lf 14161191059)) (node (lf 15369609413) (lf 693629111553441800) (lf 15369609413) (lf 15369609413)) (lf 15369789635) (lf 3285391)) (node (node (lf 18143619751945) (lf 8412526040109193527340) (lf 18143619751945) (lf 18143619751945)) (node (lf 8634058123378647646346) (lf 747678904554356756) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16175145189) (lf 15033491552)) (node (node (lf 12013838499) (lf 8634040095779488186420) (lf 12013838499) (lf 12013838499)) (node (lf 14698569875) (lf 1044946171204288544) (lf 14698569875) (lf 14698569875)) (lf 135255098540210) (lf 1117021359777448042))))) (node (node (node (node (node (lf 155653) (lf 8855139800492854706200) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 8634085131775761973300) (lf 12013887651) (lf 12013887651)) (node (lf 12544182333624451366932) (lf 1071978764487606304) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 8121147447)) (node (node (lf 106507) (lf 123155772080156) (lf 106507) (lf 106507)) (node (lf 12282388627) (lf 8634112170965712289876) (lf 12282388627) (lf 12282388627)) (lf 1794139) (lf 3244321)) (node (node (lf 14161240211) (lf 128655075131446) (lf 14161240211) (lf 14161240211)) (node (lf 125907840311429) (lf 1071931485487104008) (lf 125907840311429) (lf 125907840311429)) (lf 15772442819) (lf 3506547)) (node (node (lf 48930482233353) (lf 7896026213243641315372) (lf 48930482233353) (lf 48930482233353)) (node (lf 44535388921869) (lf 972858889278324756) (lf 44535388921869) (lf 44535388921869)) (lf 7449960547) (lf 15704612970))) (node (node (node (lf 1204359) (lf 7527046284777389129752) (lf 1204359) (lf 1204359)) (node (lf 1026919682631049348) (lf 8486457137089800208438) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 119311441748119) (lf 8781650071668893925418) (lf 119311441748119) (lf 119311441748119)) (lf 1693419988264484952)) (node (node (lf 7526974222789667537028) (lf 8855247889082935050268) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388647) (lf 9150611998930776129622) (lf 12282388647) (lf 12282388647)) (lf 1843413) (lf 3506491)) (node (node (lf 99516339658901) (lf 131955086458956) (lf 99516339658901) (lf 99516339658901)) (node (lf 127008023044291) (lf 6124985642184786214924) (lf 127008023044291) (lf 127008023044291)) (lf 127558718357668) (lf 10200743943)) (node (node (lf 85232590957989897410068490) (lf 8633995055385167888428) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7449731147) (lf 8560262109091584475156) (lf 7449731147) (lf 7449731147)) (lf 925797) (lf 1053941278180196404))) (node (node (node (lf 2483134469) (lf 9150404799263056248856) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267570048622602) (lf 7896161338824648720460) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9076798002144061472918) (lf 8781695125257353756746) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3318163)) (node (node (lf 1695889) (lf 9150666010240467468316) (lf 1695889) (lf 1695889)) (node (lf 12550758555) (lf 9150612004428334268512) (lf 12550758555) (lf 12550758555)) (lf 123710025162911) (lf 3244369)) (node (node (lf 47830836371475) (lf 136353804124246) (lf 47830836371475) (lf 47830836371475)) (node (lf 15638143173) (lf 7969687071156861091852) (lf 15638143173) (lf 15638143173)) (lf 128108608413863) (lf 1080947482513244184)) (node (node (lf 1279039888305586188) (lf 8412724198492798189612) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 62128917192781) (lf 8560226081394077073430) (lf 62128917192781) (lf 62128917192781)) (lf 132507192090831) (lf 1035944471588290644))) (node (node (node (lf 188423) (lf 8855401009271242670104) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 9150639015030982262860) (lf 7449468971) (lf 7449468971)) (lf 119311441764505) (lf 3260687)) (node (node (lf 14026940557) (lf 116560312827956) (lf 14026940557) (lf 14026940557)) (node (lf 15235342531) (lf 5682263782215928414216) (lf 15235342531) (lf 15235342531)) (lf 15101321425) (lf 3490139)) (node (node (lf 7896026205551489900678) (lf 128658296356966) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 99740291179273090748661770) (lf 675621310113693716) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 66527500755045) (lf 11543863340)) (node (node (lf 53328528777241) (lf 8265060178308352278580) (lf 53328528777241) (lf 53328528777241)) (node (lf 1728595) (lf 8191327230915257237530) (lf 1728595) (lf 1728595)) (lf 16175145169) (lf 1053965467436007520)))) (node (node (node (node (lf 286731) (lf 100065759117336) (lf 286731) (lf 286731)) (node (lf 10773348923200854310916) (lf 9150611980239078457396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 972894631594852500) (lf 8191246172719034187814) (lf 972894631594852500) (lf 972894631594852500)) (lf 7986798679)) (node (node (lf 1155211) (lf 131951865233436) (lf 1155211) (lf 1155211)) (node (lf 1482805) (lf 9150666041026793046100) (lf 1482805) (lf 1482805)) (lf 1558297154224209946) (lf 3162407)) (node (node (lf 29139004497941) (lf 119859250413626) (lf 29139004497941) (lf 29139004497941)) (node (lf 12027664488512300269574) (lf 8781397851398063046664) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7047258211) (lf 3424633)) (node (node (lf 119307280507029) (lf 8633895976193365557292) (lf 119307280507029) (lf 119307280507029)) (node (lf 5436448781) (lf 6125057704176870785044) (lf 5436448781) (lf 5436448781)) (lf 131407411962027) (lf 16644137080))) (node (node (node (lf 1335435) (lf 8633850929201975492632) (lf 1335435) (lf 1335435)) (node (lf 10847144912192639614982) (lf 9150548930943806783542) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 135804250415255) (lf 8781560015069509140550) (lf 135804250415255) (lf 135804250415255)) (lf 16712122584)) (node (node (lf 253969) (lf 8412670146501176623132) (lf 253969) (lf 253969)) (node (lf 16577388711) (lf 8486511200076538052698) (lf 16577388711) (lf 16577388711)) (lf 1745053) (lf 3195205)) (node (node (lf 117110136316053) (lf 123159530176596) (lf 117110136316053) (lf 117110136316053)) (node (lf 14564253893) (lf 7453151215494289850380) (lf 14564253893) (lf 14564253893)) (lf 61029942616135) (lf 810731504870522904)) (node (node (lf 120409073868947) (lf 8265096202707324796972) (lf 120409073868947) (lf 120409073868947)) (node (lf 14027448523) (lf 747680004065984534) (lf 14027448523) (lf 14027448523)) (lf 827437) (lf 1035927978913873974))) (node (node (node (lf 10000343173) (lf 8486421091800106762264) (lf 10000343173) (lf 10000343173)) (node (lf 129205167022243) (lf 8634040108973627719756) (lf 129205167022243) (lf 129205167022243)) (node (lf 66526426882133) (lf 8781650092559614853200) (lf 66526426882133) (lf 66526426882133)) (lf 3211529)) (node (node (lf 1695879) (lf 112161729380396) (lf 1695879) (lf 1695879)) (node (lf 1499295) (lf 8855473108646722584676) (lf 1499295) (lf 1499295)) (lf 8265145767599913156766) (lf 3391829)) (node (node (lf 84023517546408279848181766) (lf 128657491050586) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 14564335753) (lf 891789696731185164) (lf 14564335753) (lf 14564335753)) (lf 135805726941383) (lf 810733704162213916)) (node (node (lf 2214846491) (lf 8855464070661142249516) (lf 2214846491) (lf 2214846491)) (node (lf 14027448525) (lf 8781650060673777647638) (lf 14027448525) (lf 14027448525)) (lf 1080995317913796814) (lf 1117009265149542484))) (node (node (node (lf 1237127) (lf 8855446045267516456984) (lf 1237127) (lf 1237127)) (node (lf 16174653585) (lf 8412679184486756958292) (lf 16174653585) (lf 16174653585)) (lf 16711885015) (lf 3162391)) (node (node (lf 1204243) (lf 125356405981236) (lf 1204243) (lf 1204243)) (node (lf 1613893) (lf 8191020976244990836744) (lf 1613893) (lf 1613893)) (lf 1859683) (lf 3408225)) (node (node (lf 1677910037) (lf 136355146301546) (lf 1677910037) (lf 1677910037)) (node (lf 120410282221763) (lf 6125012668180596998164) (lf 120410282221763) (lf 120410282221763)) (lf 1621361844068098150) (lf 13691314252)) (node (node (lf 10625756950164884619280) (lf 8043735278220454035508) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14430150867) (lf 972885277557686304) (lf 14430150867) (lf 14430150867)) (lf 1666396739890462770) (lf 1080989264223535204)))) (node (node (node (node (lf 548899) (lf 119856968712216) (lf 548899) (lf 548899)) (node (lf 99517413499013) (lf 7822338321638029361206) (lf 99517413499013) (lf 99517413499013)) (node (lf 48934106488855) (lf 8560226090190170095654) (lf 48934106488855) (lf 48934106488855)) (lf 16712130743)) (node (node (lf 42334217805837) (lf 7822194192156302082076) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517816152213) (lf 8855419057754612645974) (lf 99517816152213) (lf 99517816152213)) (lf 122610245066907) (lf 3326247)) (node (node (lf 46732801122309) (lf 131953878499386) (lf 46732801122309) (lf 46732801122309)) (node (lf 98531217821735768159698950) (lf 8191327221019652587528) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 128108474425541) (lf 3219847)) (node (node (lf 972861642219094152) (lf 8855274919476792344620) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 936861435992506508) (lf 7453367392674450538516) (lf 936861435992506508) (lf 936861435992506508)) (lf 130857656139946) (lf 1053936880133685292))) (node (node (node (lf 1597603) (lf 8412526029114077249560) (lf 1597603) (lf 1597603)) (node (lf 100066766635142) (lf 8855491097756464660534) (lf 100066766635142) (lf 100066766635142)) (node (lf 135804653068487) (lf 8560262136579375169606) (lf 135804653068487) (lf 135804653068487)) (lf 25636552814)) (node (node (lf 385031) (lf 8486484144393913319452) (lf 385031) (lf 385031)) (node (lf 3691421721) (lf 8634103167064992415834) (lf 3691421721) (lf 3691421721)) (lf 53332690034775) (lf 3260743)) (node (node (lf 6641530511650192507012) (lf 131955623329876) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15638077639) (lf 8559955859918876213260) (lf 15638077639) (lf 15638077639)) (lf 108203214782563847118798918) (lf 954846692946640920)) (node (node (lf 8043618171440365453450) (lf 8265105209906579554348) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13893198023) (lf 1044917583901622294) (lf 13893198023) (lf 13893198023)) (lf 7584211051) (lf 1053954472319729740))) (node (node (node (lf 11074117765) (lf 8043735262827291246616) (lf 11074117765) (lf 11074117765)) (node (lf 8633913990596238000266) (lf 8855419052257054507084) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 66526426882073) (lf 8781695132953935151192) (lf 66526426882073) (lf 66526426882073)) (lf 3326217)) (node (node (lf 1140957193) (lf 123156845821996) (lf 1140957193) (lf 1140957193)) (node (lf 5033730115) (lf 9150666049822886068324) (lf 5033730115) (lf 5033730115)) (lf 1004422578034032798) (lf 3359063)) (node (node (lf 100615985504407) (lf 126458870415456) (lf 100615985504407) (lf 100615985504407)) (node (lf 972891882010476680) (lf 1044912086343483404) (lf 972891882010476680) (lf 972891882010476680)) (lf 9076870068535266394310) (lf 954848891969896476)) (node (node (lf 6375596059) (lf 9150638997438796218412) (lf 6375596059) (lf 6375596059)) (node (lf 15101206733) (lf 765696601867157530) (lf 15101206733) (lf 15101206733)) (lf 1974385) (lf 1008923973604081750))) (node (node (node (lf 9739988966106397196292) (lf 8855491081263790243864) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3691421747) (lf 8265123246295321624660) (lf 3691421747) (lf 3691421747)) (lf 16711885013) (lf 3326231)) (node (node (lf 10134659219) (lf 136351522422836) (lf 10134659219) (lf 10134659219)) (node (lf 15369543875) (lf 7969669054559328321544) (lf 15369543875) (lf 15369543875)) (lf 6913024035) (lf 3391845)) (node (node (lf 1677910025) (lf 7822230229749414133804) (lf 1677910025) (lf 1677910025)) (node (lf 8043708269824413548682) (lf 7969687075554907602964) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16175145191) (lf 14362402902)) (node (node (lf 2886000675) (lf 9150539922645040398388) (lf 2886000675) (lf 2886000675)) (node (lf 14430134467) (lf 1044943972181000224) (lf 14430134467) (lf 14430134467)) (lf 1859795) (lf 1080990363735162982)))) (node (node (node (node (lf 1204357) (lf 128653061865496) (lf 1204357) (lf 1204357)) (node (lf 810742502000967812) (lf 8855355989767643299894) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 103367511432038939215151126) (lf 8781650069469870669862) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1117028512710705334)) (node (node (lf 81000834017453136398098442) (lf 8633850931400998748188) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12148048020) (lf 8855446079352376918102) (lf 12148048020) (lf 12148048020)) (lf 1843419) (lf 3391797)) (node (node (lf 117108257235091) (lf 119860458373196) (lf 117108257235091) (lf 117108257235091)) (node (lf 14430101703) (lf 5534689831825006821388) (lf 14430101703) (lf 14430101703)) (lf 127558718603460) (lf 3408255)) (node (node (lf 118757524668552) (lf 8043699245025388494892) (lf 118757524668552) (lf 118757524668552)) (node (lf 6376005711) (lf 7674755343157132083220) (lf 6376005711) (lf 6376005711)) (lf 925803) (lf 954862086109429812))) (node (node (node (lf 1409359877) (lf 7822239225953552613400) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 9150593969139103825978) (lf 1400875) (lf 1400875)) (node (lf 9076798002144061571270) (lf 8560226109981379395658) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3187075)) (node (node (lf 81605370723245044590002182) (lf 8855464061865049227292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1531963) (lf 9150639022727563657306) (lf 1531963) (lf 1531963)) (lf 6376087639) (lf 3195211)) (node (node (lf 7822230220957683957892) (lf 125358687682646) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15637995657) (lf 6125012663782550487052) (lf 15637995657) (lf 15637995657)) (lf 131407277777095) (lf 1026904287253135384)) (node (node (lf 18143888236557) (lf 9150548925446248644652) (lf 18143888236557) (lf 18143888236557)) (node (lf 16040714439) (lf 8560181045397803286550) (lf 16040714439) (lf 16040714439)) (lf 7449927759) (lf 981901276328181844))) (node (node (node (lf 13221798021) (lf 9150539907251877609496) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 8855464088253328293964) (lf 95119232770189) (lf 95119232770189)) (lf 66526963769369) (lf 3326221)) (node (node (lf 5435957257) (lf 131952938975276) (lf 5435957257) (lf 5435957257)) (node (lf 14161584323) (lf 5460866824533992112136) (lf 14161584323) (lf 14161584323)) (lf 53332287299617) (lf 3342681)) (node (node (lf 118209782210711) (lf 126459138850916) (lf 118209782210711) (lf 118209782210711)) (node (lf 1044953874766004360) (lf 8191327223218675843084) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 9076870068535266164902) (lf 1026906486276390940)) (node (node (lf 14966579355) (lf 8633895980591412068404) (lf 14966579355) (lf 14966579355)) (node (lf 15101206673) (lf 999883785980084250) (lf 15101206673) (lf 15101206673)) (lf 7584161873) (lf 1117010364392734806))) (node (node (node (lf 10268778629) (lf 98966515908636) (lf 10268778629) (lf 10268778629)) (node (lf 12550840499) (lf 9150593983432754987092) (lf 12550840499) (lf 12550840499)) (lf 15101272217) (lf 3326235)) (node (node (lf 10403111059) (lf 119858981978166) (lf 10403111059) (lf 10403111059)) (node (lf 13758931077) (lf 747672307484590088) (lf 13758931077) (lf 13758931077)) (lf 15369789603) (lf 3309935)) (node (node (lf 2214797333) (lf 8633886968994110799916) (lf 2214797333) (lf 2214797333)) (node (lf 8634058124478159274122) (lf 765693303332274196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16712016101) (lf 15301927012)) (node (node (lf 15235063971) (lf 8265123228703135580212) (lf 15235063971) (lf 15235063971)) (node (lf 8043744303020015894674) (lf 999913472794427424) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023543) (lf 1117024658312331376))))) (node (node (node (node (node (lf 286725) (lf 9150287705672744402968) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 8855446060660679245876) (lf 15235113123) (lf 15235113123)) (node (lf 1531272257522401300) (lf 1071984262045827104) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 974951)) (node (node (lf 221195) (lf 125354795368476) (lf 221195) (lf 221195)) (node (lf 12550824099) (lf 8855473099850629562452) (lf 12550824099) (lf 12550824099)) (lf 52232909840411) (lf 3277089)) (node (node (lf 7748434236364146507923) (lf 131953610063926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125908377182341) (lf 7231862342004387381256) (lf 125908377182341) (lf 125908377182341)) (lf 15772442787) (lf 3252619)) (node (node (lf 5972959257) (lf 8043600165833586163756) (lf 5972959257) (lf 5972959257)) (node (lf 42336231399437) (lf 999880487445200916) (lf 42336231399437) (lf 42336231399437)) (lf 7181262891) (lf 16107233392))) (node (node (node (lf 1335431) (lf 7822194189957278826520) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 8855392018564662329398) (lf 56628540203047) (lf 56628540203047)) (node (lf 122610110881943) (lf 8191327254005001420868) (lf 122610110881943) (lf 122610110881943)) (lf 136905775456473)) (node (node (lf 7527046280383705464964) (lf 9150395794262824747036) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388631) (lf 8855491115348650704982) (lf 12282388631) (lf 12282388631)) (lf 1843405) (lf 3350935)) (node (node (lf 117108525703317) (lf 136353133035596) (lf 117108525703317) (lf 117108525703317)) (node (lf 127008023109831) (lf 6272559594774731063308) (lf 127008023109831) (lf 127008023109831)) (lf 1892455) (lf 10201653272)) (node (node (lf 87421711769747) (lf 8855355984270085161004) (lf 87421711769747) (lf 87421711769747)) (node (lf 6375989319) (lf 8781623037976501747732) (lf 6375989319) (lf 6375989319)) (lf 925773) (lf 1080962875944468532))) (node (node (node (lf 4630618117) (lf 7822338305145354944536) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 8412670172889455689804) (lf 102815948431523) (lf 102815948431523)) (node (lf 9076798001593970114710) (lf 8191327260602071187536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3350935)) (node (node (lf 1302667) (lf 98967589650476) (lf 1302667) (lf 1302667)) (node (lf 102816283967642) (lf 8855473106447699329120) (lf 102816283967642) (lf 102816283967642)) (lf 122610245099727) (lf 3260753)) (node (node (lf 84022336846697872777953286) (lf 123159932829786) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14564237449) (lf 738667307118886924) (lf 14564237449) (lf 14564237449)) (lf 131407143526599) (lf 1116976279532273688)) (node (node (lf 10537361557) (lf 8634085127377715462188) (lf 10537361557) (lf 10537361557)) (node (lf 12396644407632502292496) (lf 8191327228716233981974) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 132507192058063) (lf 1035944471856726100))) (node (node (node (lf 319495) (lf 9150548914451132366872) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 9150666036628746534988) (lf 7449468967) (lf 7449468967)) (lf 15101272279) (lf 3293455)) (node (node (lf 1187977) (lf 117659824472116) (lf 1187977) (lf 1187977)) (node (lf 14161633475) (lf 666607513789169672) (lf 14161633475) (lf 14161633475)) (lf 123710025179345) (lf 3277151)) (node (node (lf 7896026205551422750854) (lf 131956831289446) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 99740291233317385855918090) (lf 6051207677487115059220) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 66528037642343) (lf 12080701492)) (node (node (lf 53328528777233) (lf 8412634130898297126964) (lf 53328528777233) (lf 53328528777233)) (node (lf 5839167571) (lf 8560262112390119358490) (lf 5839167571) (lf 5839167571)) (lf 132507124957392) (lf 1117015862219309152)))) (node (node (node (node (lf 548875) (lf 112160387203096) (lf 548875) (lf 548875)) (node (lf 99517413499043) (lf 8855473082258443518004) (lf 99517413499043) (lf 99517413499043)) (node (lf 1761367) (lf 8560199068592405823526) (lf 1761367) (lf 1761367)) (lf 7986667575)) (node (node (lf 1269899) (lf 136349911810076) (lf 1269899) (lf 1269899)) (node (lf 3557187605) (lf 8412697199984778100822) (lf 3557187605) (lf 3557187605)) (lf 1558295504352788506) (lf 3227943)) (node (node (lf 46731190542357) (lf 125356808634426) (lf 46731190542357) (lf 46731190542357)) (node (lf 12027736546106338197510) (lf 8191246156226359771144) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7047258181) (lf 3449251)) (node (node (lf 119307280507017) (lf 8855256905078282829868) (lf 119307280507017) (lf 119307280507017)) (node (lf 14027432139) (lf 7231862348601457147924) (lf 14027432139) (lf 14027432139)) (lf 131407411765419) (lf 810742500255236140))) (node (node (node (lf 1597579) (lf 9150359763266782461976) (lf 1597579) (lf 1597579)) (node (lf 10847144912193109417990) (lf 8412724203990356328502) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 122609976631495) (lf 8191291226307494019142) (lf 122609976631495) (lf 122609976631495)) (lf 136905708339416)) (node (node (lf 385041) (lf 8855392004271011168284) (lf 385041) (lf 385041)) (node (lf 16577388695) (lf 8855446081551400173658) (lf 16577388695) (lf 16577388695)) (lf 1679517) (lf 3162439)) (node (node (lf 99516339626117) (lf 125358553464916) (lf 99516339626117) (lf 99516339626117)) (node (lf 15637995717) (lf 7674512144379207122956) (lf 15637995717) (lf 15637995717)) (lf 61029942616103) (lf 810731505138958360)) (node (node (lf 6862900449933387776138) (lf 8412670155297269645356) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14027448519) (lf 891795194289324054) (lf 14027448519) (lf 14027448519)) (lf 630829) (lf 1116992772206690358))) (node (node (node (lf 11074084997) (lf 8633995044390051610648) (lf 11074084997) (lf 11074084997)) (node (lf 837764100167843978) (lf 8855401037858544992332) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 48934106603545) (lf 8781695128555888640080) (lf 48934106603545) (lf 48934106603545)) (lf 3227913)) (node (node (lf 1695903) (lf 116559775957036) (lf 1695903) (lf 1695903)) (node (lf 12550856863) (lf 9150621013826612281444) (lf 12550856863) (lf 12550856863)) (lf 1008928926708973726) (lf 3424597)) (node (node (lf 84023517546408279781031942) (lf 131956025983066) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15638077577) (lf 909804095509102604) (lf 15638077577) (lf 15638077577)) (lf 135805726941351) (lf 819740903416971292)) (node (node (lf 2214846487) (lf 9150611975841031946284) (lf 2214846487) (lf 2214846487)) (node (lf 132505178595533) (lf 8781695096670051434518) (lf 132505178595533) (lf 132505178595533)) (lf 131957436268750) (lf 981902375571374166))) (node (node (node (lf 1368199) (lf 9150593950447406153752) (lf 1368199) (lf 1368199)) (node (lf 1974417) (lf 8634040113371674230868) (lf 1974417) (lf 1974417)) (lf 14564384921) (lf 3227927)) (node (node (lf 1543675923) (lf 126455917625396) (lf 1543675923) (lf 1543675923)) (node (lf 11953940561512599404548) (lf 8781316786604770230280) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 6913040483) (lf 3440993)) (node (node (lf 18143619768329) (lf 136355548954736) (lf 18143619768329) (lf 18143619768329)) (node (lf 129206375243971) (lf 6272586620770541846548) (lf 129206375243971) (lf 129206375243971)) (lf 132506789404901) (lf 13691347020)) (node (node (lf 1335331) (lf 8412670159695316156468) (lf 1335331) (lf 1335331)) (node (lf 14295916739) (lf 999906875724562464) (lf 14295916739) (lf 14295916739)) (lf 2023651) (lf 1117018059967332359)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123155503644696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 7896125297933001785398) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834326425623) (lf 8191327237512327004198) (lf 47834326425623) (lf 47834326425623)) (lf 16577781975)) (node (node (lf 80999653353768227677749252) (lf 7895981168451274506268) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148162724) (lf 9150566962934502342742) (lf 12148162724) (lf 12148162724)) (lf 122610245001371) (lf 3162411)) (node (node (lf 83417800140907063963435012) (lf 136351925076026) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 13893165251) (lf 8560262102494514708488) (lf 13893165251) (lf 13893165251)) (lf 128108474425509) (lf 3416479)) (node (node (lf 118757524684948) (lf 9150422824656682041388) (lf 118757524684948) (lf 118757524684948)) (node (lf 1695823) (lf 7674728321559367811092) (lf 1695823) (lf 1695823)) (lf 130857655943338) (lf 819754097288069172))) (node (node (node (lf 7158066364012550996100) (lf 8633886957998994522136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 126455045701766) (lf 9150503897146556252218) (lf 126455045701766) (lf 126455045701766)) (node (lf 122609976533143) (lf 8560289158177139441734) (lf 122609976533143) (lf 122609976533143)) (lf 25636552798)) (node (node (lf 385055) (lf 8634058096983858167836) (lf 385055) (lf 385055)) (node (lf 8120623157) (lf 8855464095949909688410) (lf 8120623157) (lf 8120623157)) (lf 6510338139) (lf 3293511)) (node (node (lf 7822122132367603810436) (lf 136353669906516) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 14027382921) (lf 8781316788803793485836) (lf 14027382921) (lf 14027382921)) (lf 131407277777123) (lf 963853892201398296)) (node (node (lf 8043618172539877081226) (lf 8412679162496524402732) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14966972619) (lf 1071939182068498454) (lf 14966972619) (lf 14966972619)) (lf 7584211047) (lf 1080976070084001868))) (node (node (node (lf 13221601413) (lf 8265096191712208519192) (lf 13221601413) (lf 13221601413)) (node (lf 1053944578863022218) (lf 8634085144969901506636) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 66526963769429) (lf 8781695136252470034526) (lf 66526963769429) (lf 66526963769429)) (lf 3195149)) (node (node (lf 2214731789) (lf 125355869110316) (lf 2214731789) (lf 2214731789)) (node (lf 5033746499) (lf 9150639029324633423974) (lf 5033746499) (lf 5033746499)) (lf 1843297) (lf 3408215)) (node (node (lf 118208171548823) (lf 128657893703776) (lf 118208171548823) (lf 118208171548823)) (node (lf 1044949476048404616) (lf 8560036924712169029644) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 9076870068535266394278) (lf 954848892238331932)) (node (node (lf 6375596055) (lf 9150666019036560490540) (lf 6375596055) (lf 6375596055)) (node (lf 16174948557) (lf 891797393312579610) (lf 16174948557) (lf 16174948557)) (lf 7584211049) (lf 1035945571099918422))) (node (node (node (lf 1188959098322862084) (lf 9150638986443679940632) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3959857203) (lf 8634058127770183745620) (lf 3959857203) (lf 3959857203)) (lf 14564368537) (lf 3195163)) (node (node (lf 10403094675) (lf 112162400469046) (lf 10403094675) (lf 10403094675)) (node (lf 125907840311491) (lf 8191029983444245594120) (lf 125907840311491) (lf 125907840311491)) (lf 15504023779) (lf 3424615)) (node (node (lf 48929945346057) (lf 8043591158634331406380) (lf 48929945346057) (lf 48929945346057)) (node (lf 8634004080183119200394) (lf 8781343814799604269076) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16712016103) (lf 14362435670)) (node (node (lf 11208532131) (lf 8043744285419708792884) (lf 11208532131) (lf 11208532131)) (node (lf 14430134419) (lf 972888576092618784) (lf 14430134419) (lf 14430134419)) (lf 1859763) (lf 1080992562758418538)))) (node (node (node (node (lf 1335429) (lf 131951596797976) (lf 1335429) (lf 1335429)) (node (lf 1026919682631049378) (lf 9150503894947532996662) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 103367511405016791359471638) (lf 8781695105466144456742) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2039929)) (node (node (lf 95118293049477) (lf 9150359765465805717532) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 9150593984532266614870) (lf 1499191) (lf 1499191)) (lf 1794261) (lf 3424565)) (node (node (lf 99516339626131) (lf 123158993305676) (lf 99516339626131) (lf 99516339626131)) (node (lf 15503843527) (lf 5682263784414951669772) (lf 15503843527) (lf 15503843527)) (lf 127558718603428) (lf 3441023)) (node (node (lf 1269787) (lf 8265060173910305767468) (lf 1269787) (lf 1269787)) (node (lf 7449747535) (lf 8560199058696801173524) (lf 7449747535) (lf 7449747535)) (lf 876645) (lf 963869285364187188))) (node (node (node (lf 2483101701) (lf 7896026202248525037592) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 8855464078357723643962) (lf 58827831877675) (lf 58827831877675)) (node (lf 8191327264458147414166) (lf 8191327257303536304202) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195139)) (node (node (lf 1187979) (lf 9150611967044938924060) (lf 1187979) (lf 1187979)) (node (lf 172627285393450) (lf 9150666044325327929434) (lf 172627285393450) (lf 172627285393450)) (lf 105784551419033653416149022) (lf 3342667)) (node (node (lf 7822230220957885309060) (lf 126458199326806) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 14564335813) (lf 6272586616372495335436) (lf 14564335813) (lf 14564335813)) (lf 131407277777063) (lf 1035911486239457304)) (node (node (lf 15944730714125) (lf 8412697176895033917484) (lf 15944730714125) (lf 15944730714125)) (node (lf 16040845519) (lf 8191264178321450680342) (lf 16040845519) (lf 16040845519)) (lf 7449927727) (lf 1008922873824018516))) (node (node (node (lf 7231862348606289805445) (lf 8043744270026546003992) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611185293) (lf 9150611993433217990732) (lf 11611185293) (lf 11611185293)) (lf 12691900407449987481624) (lf 3162383)) (node (node (lf 5436088337) (lf 136350985551916) (lf 5436088337) (lf 5436088337)) (node (lf 15235326147) (lf 5682227753418909384712) (lf 15235326147) (lf 15235326147)) (lf 1585320401457315920) (lf 3359067)) (node (node (lf 6715326495144419672198) (lf 128658162139236) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1663051) (lf 8560262104693537964044) (lf 1663051) (lf 1663051)) (lf 9076870067985174806694) (lf 1080949681804935196)) (node (node (lf 1302679) (lf 8855256909476329340980) (lf 1302679) (lf 1302679)) (node (lf 16174948497) (lf 1044919782924877850) (lf 16174948497) (lf 16174948497)) (lf 132507192074449) (lf 1117010364661170262))) (node (node (node (lf 10268844169) (lf 100066027552796) (lf 10268844169) (lf 10268844169)) (node (lf 12148170915) (lf 8486529211176512684116) (lf 12148170915) (lf 12148170915)) (lf 136904298930329) (lf 3440925)) (node (node (lf 12013723795) (lf 123157516910646) (lf 12013723795) (lf 12013723795)) (node (lf 15369674949) (lf 972852292208558088) (lf 15369674949) (lf 15369674949)) (lf 15772475619) (lf 3359091)) (node (node (lf 1677893641) (lf 9150395803058917769260) (lf 1677893641) (lf 1677893641)) (node (lf 1679437) (lf 891794094777696276) (lf 1679437) (lf 1679437)) (lf 16712081641) (lf 15301959780)) (node (node (lf 11476983971) (lf 8412697181293080428596) (lf 11476983971) (lf 11476983971)) (node (lf 1744981) (lf 1044949469739221024) (lf 1744981) (lf 1744981)) (lf 991351) (lf 6346382606463792283672))))))
set_option maxRecDepth 524288 in
private def p26642 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b6e37986da8da31bcc36846418e361902353c6a70db91b2635386c88dd31ba437e46f98dd21be2345c6e90d151b9e37d86e68d0f1bec343463f8e2a18fa356c7150d5917b638285ec8c831bfc2f640178c82005a31fc63f002d18ee31d801680e7036c031807299cb019c6724cf381e601946794cd18c263342643c059190d0dd604983748157023405540a7811a029a11ac06f04690dde049837686f7024c1bd423980de08e211bc06f046d08ee037823a84af024412b424f8122093a128c09104a10956048825482bf01b40af416580da05920b3c06d02cd029604680a48147023405140a9811a02a20b1c06d02c5058603681608363023c0d841af811e06ba0dac08f036901ce697807280f7137403d4d678a0a00da5c0c46d0c2618a25a7cb4f037a06ec5964b4f969e06fc5c04d17809601ac68b432980e20ca2349c2a30d251afe35386be9913013c6444081809a02026b2c0330611358e0a881069ac307dc11046658642110a05ec6650179357e07583af01a13576075866f87620342040c18b0101198e03180bd00c6198c383866f028e0a7c11a4d5b8d5e192a6acc063011619146844d578cee1ac2342c68503d9350616b8d408d1b1a3405e4ce584c633926aac0eb1a011af638a86bc9a030244068437981260de232fc063017a197c389864b00ee001c112426d84da0342359c0bd1a02052203ac0bd0cbe198c38987070c961acc03a80090619354e15582d086fb024c1be4d5192ce16ec4b54d1580de034203dc07b1a2a07b26a7c4d7078d353626b83ca87b30f640684d4b8076026a34dc64f0d3534261cc80631a11352605e865f0e261b041e44d4780c6002403a46698cd202f26a2c4d703d9350e031816f029135062c483688cd7136c335464380c6190a69fc6450625340e0b78d029a7b197c05e4d3b80c601ea38bc0bd0cbe1c4c3258076844b089411547018e2e1c042f64d3980c600fc0394d3780c601d2682c063008201d2676c4db07951a4e0318d050dd21a4c1148011000e33b2682c0630ca619cc682468d8d1a08ba69ac5e504e1198600b80bd0cc218fa699c06d03c2109c0b046b98d4e1ae2635c1f9043919ae05e83cb18d6197a08bc03d00c6036c0dd80750cd6045a698c2f5086134be68a81e89a5b07dc10e46598c9e1962695c3eb096a122a351c7170d45340e03180db039e07a40a386859a061a12694c6c90d4e197267dc08d01c6097c67d4d278642111a324c6490da1349638e86e18e2e1b82386c70f0e19199e33380bc9a471b6c37987208d9b1c5c3664d218c1212e431b4d1f83b60b4268ec27905811c6638d8719199119ae33587150c99346e1d980d09a330efc26846978e261a5a68bc0e101011a3e383868e9a2b1a14327c7070c9d342e03280bd1a02053a67fc0cf05a1195e38a865699f7015405146998e2a1a62346ccff0d1d191e0338d0a8c8b1ae405e86470cd118f634686930c7a191432586b719f5344e33180bc8c8702f432f86630c7a190c32586b319f733ec03b4d1185a602f418786631a1f1c1c3594d0d8d261ba435b4d0b83ea08aa684c2d7061d341e16b8419062934160398005028d33f667e80bc9a071c1c3374d018cde33fe383866299fb1994640814699f70024187466d8e2619b267cc065007e036c0b78cf780e6338e05e8ce30c9519ee37d867a99eb082c4af4ce999d21a32679c1d3028d33c6389868c99df01ac04046778e2a19da357c7130d5d1a4605e86770cc31c543304683817a338c34141b3811e06ca338c6710df61a42676c14700e633ae3368ce98e26192a129c09104a5339e3228692844b1a4c05e86450ccd087e10f801f044906de04781b699cb07d411441b781fa06da671c7130cbd338606182d099bf01bc0fb823499bb01bc0fb823699b717fc31a8cd998c6189266bc021006a087266ac0e704e1334e04781b699a3118c3164ccf8402080c2fd46498c921c42666c1e509c1332e0ac82b2838706840e14cc98bfe18da34ec7170d39331e0928cc584f60a62661c46d198318543164cbf98f600da65ec4e107ce1bbc65dc6cf080532e63058636996f049465ac27d053132ce2bf85e699631b3438b86ec995f0f0c2f34cad84fa32ae09682989953184c236862c8e071c0c2f6467f8cfe1b3e38786ce994f184431546a58dca1bcc3524ca58d961b7e38d86de99471b7c38d8708994317b4371870f0e05327e20d8c9d8d961b5638d86d48d3f1c3c34f4c9b84de034264cc60f08a6325e0a1841c992b137c649c70d0e1e1bba648c1fb03f20b1a647c2c7191b02440fc8250991710dc2178106991301ac0738080990f0a5407c8134888b0b842224c8581260ed4170837c99071ad4640c6fb0ce131fe13e829698fb0324066803698f707ec0fe85fa98f3179c63bc3bf01a131d607d83fc98db17bc2fa844096d32e8c5b48415173500060048001061a31b41e44c738c2218ba638c0f5026d31be23d863098db1abc635c7130d81133e08d820f006d111604983b506e910fe22285f1087d132e26780cf099531a61d884d098cf0fd41fb85f9052e10c610d8213006d10862188421032d1bd638b86f498cb0f441ee80d098c71c24630c71b0e31317e2fa85f1046a156a1f8c3f114f6113454e43f188a2115c53843ef87de0fc401b4c5d8b4625aa62dc21711e5316625a83eb0911) (q (ReplayFast.packedGroup 6 0x194435a8d4706191a4e0ba86929d1f18f41154e8d83e23a2e133822a9d130f1c383c7070d893a1e27f859a9d0b172427f855493df03142e94391872222b616d8374892b12546694859999e08d241ac4870349200e0e980f3029d1d56080843302cd1cd639a8755100604444564755821a044c42c4735906a228c08789ee8e471c8c39a81130e591d2e742874b02221d52742c10f021a1e72741c06f046e00b40684e818c02189273fc3ed1cfb186c2fd4d4386b2350c1ae4e6d89ee39b273dc61b087939e61408121053539de25b84889acb0bd41818036815700746b2405780ae02aa6c0c0930122360273ac5670f0539ce0468091042e098223cc4790c59366e6cd80769ce31b2c36a841c9cdf043c7274e6d8ae61472735c57f0c5539a625e84b90fc1399e0a18bb303062bda732c02d0469398e23d862c9cc3318431a4e5f8bda1b4420047b38b5e1eca72ec5b10c69396e2ff86249cb3024c0488d6f0f09395e2fb82968f23024c04885ab0b421e446b787949cab185c3324e5396f206f45914b7d8efe15943c14b4b847e2cfe0488b3f169606f40df8b7c96972cfc0468091164e06ec5a547b3812602442d185ad0f6539461f484029c9f0f9c22784029b33183c0a1844f021e107464e84028d431a843694bd5811a00ac00d808f1b3207225b7c5790c512cfe0468091011e2cfc5ea81c116dd36de1d08db69c9b031c16847b5812602442ce85a70b4a1ece3da8d6f0f65392e3c785a30f4939262b487889c8b3914723c5a50b3e1fda722c7eb0b3a1fb2721c4030d961b7c32cc4b70915021601d8d370cb20212324c64908053906046808f03911bce379871e9c7f02fc13844718c2611c43164e3d837e2d4271dc1ff046d38e602b80a6840b081410385fa9c6f1bb42704e3581d60f8a719c3a505ae14cc18a4e318a660c4a717c0f30d6538b61bb84a106f92fe610a8129053905de0bb814c97ef2fe461f84db17ed2fe626c84dd17f138ae0ed82c5035d38a630386349c4f096c712c1f9049d388e0198e1107de04da710c319006d387e1c28381165136a66d4830c9c3b2cc40bb8b1c9a4b34942454db3873636cc1894e1b80b204ea70cc5510471385e2ca8c849c2b03bc0798b1e8d6701943594e1380ba00da708c5011c1f18642fd4e0d818a173a705c3a90a5a0c3a704c1d901fa059a703c2c5049d381607180a698c7318c31b4e0391e623d42b488ec9c0331843194dff890218c265ec44b197937f61f3844b080537de1f38df69bf713846fcc6e50e4137de2258d2108061b3c38f4df58902065a6f9c125053137c630a85790c5504fe07b81ae827304fc00e81389bdf0bec28e4ded85da10026f5c5f50a3937a607280a69bcf17dc2914de58c2618b26f1c4b709c1378613e82c69bbf15ec28e4ddd84fa0a6a6edc61b088d376617f8dd787da10326eac4f90b25374e30d815908de11026e8c6ed09bd373e17f851c9b9b13f401b448d896e12326e5c3e9197732ec3714dc989fa13ec01b4dc7849616526e2c4f90a3d0f861d883e101a1123e1f4848e9b870b1468f4dc180ce1adc6878ce71a2600341154dbf81160e9435d4dbd803a08726ddc057014936e632b86b09b6f0b5c6dac30f1b67356c03b4db180ca106408b8c83029d36be0e080969b5b13fc2c94dab80820c3c6d4cd5b1a6d369e0ec80fd035d369602e8221043e00d409883089b4711f42754da1820609f40d74d9f82be059c213819c81370364023838b013515b6311856c9acf00fc03b454d8a0e359a2a3c5470a9a17ea6cec5090bf50b8e17282e30bf5366e674822a9b3312b409d4d97869a065a6cac27b052d364e1dd83289b2301b40ef80d09b1f34dc32c80989b1b07840af4d8b89f214726c4c5e104e1361e1a881969b0b0b2c06841e983d2025a025c04b01ce33ec12f84af014d31de0f18c769b0717442e78d8189fe16626bfc4dd078d35f6169830c9af717140684d7981ea059a6bbcce900f135d600a830e9ae70efc2e84d71855e0a9c2fd4d6f89f216626b6c2a319e619c41174d6b854633ca6b4c38b01312e7e5cf83491729357e63d82209ab310640a74d4b85a60c3a6a1c3af065135060ef80f502bd34f61de80d09a5f33943388cf29a1b1b6c2f6465b839a07a632d868703d1341e0bf8d368d371a6c03b42dd85be0b742fd4cf99a6e33ac6794ced809a33ba38dc6e509bd1c561148ce70ca601da389c22f0e1f343418747078c9e01da331c06f0cc501ee031807a844b019c112468d80ce1a32382c3a11ab118f6034863c8e07073c67c400187360002267c129099d1bfe06e83c68dfb0e7467643a38116350208bc3a31a0d03c607881168df701c46af46f7839e350a042c0851a9501de031807680f3018c03c422980ce08a204dc0850135090e0448242834b021c0d2431180d20c42187c069061d025e042809686cb022c1b2430d80d20c3218ac06906290c4e0348312845b019c116423180ce08c2115c067045508be033822e829f01940a7414980ca05220a5c06502950536032814c828f01940a3436381160d8a1b3c08b06cd02660428098813b021404e436981160da2122c0890489020603680808de71c3c38146f18e1e1bda36cc70f0db1005e38380168d771c4c69e463b8e2618ea354c7130d751a8635486a08d031aa434046e58de61bc236ec6f30dc9) (ReplayFast.packedGroup 6 0x185c2af4f15856e241a649c4e119261892789c4bd19b13c4625c8a8e8fb712e43ed4f0f8c2611c46428cc1087a10fc1fa83f706fa033c0af4f0d8dc23742785c7211de52ace2dd8ab29e1300841114f0787ea00da782c1591d7932ce1dc8cb29de33bc44f84f0387ee00da740c5671d013c062fa85ef08793bfe17d8e6c9dfb1c342b08e5a9df716dc2b38cda9943076407e81b089e313c46504ef98bd6100a652cc59194a37f277bce7707d2115c65d4eeb8ae213dc7754ef58ae22bea779c6070b6e18ca778c59d13e53bbe25a8e90950b2a145444eed8c2611b421e4eeb8c221552542c5b715092306460811315112b1e2da85bb158d2a1e2da85bb150d29a625b84b914d1283e2da8a0e9cef0fa473b4ca387d239dc22b8ca31cb53ba601b82891dcf0fdc2fd4a9b897a2a6a772c0f50565376e1fb815b1bb51a7e34f86e29af335e40cd4ee385762072770c4b909c116162c286328da31b443888e5a9dbf36440cb4edd8b6a336a76dc3051db308642914ed787ae15ec17d83569dab23140898a8c9da713dc2b9851e9c5316dc7144ed185f6148a517c2b7145d3b3e2988cd89d9b0adc765c2bb10193b260cb834703253b1e0ff825690a711444294a0f8b76283a762c32906a53a2606e8e889b3f07846cf407b81ba01ea718c0dd1d4519161d386449a8f03746a34db381ba36ca6d8c1d71b611c1606e8704906b075441a4daf875238c26b4c0d91ad136661f38d989a6b03ac69a46fd808636ba1d1c0df0df905ee1d083a2822f01a408b40f182f603c2750c05d1d410d8e1cc83629b1f07746c74b4583ba2d126a9c1df1aa512560ee8494981b14ec60647918b5e1e42761c5331d1d3b061e284de9d7f04447274ebd88de10fa75dc031003a088a03ac0750006003c6d44eb98d5a08b2758c5f70ab5341e169804105463ac432586af19e20c3c05d822e81df0a8c0ba80ef007a341c0a380b7015a08bc6748d369a0f00f43398c8119ce194411780af1a0d3ade2fc82b29a5b013c6964eb585a60c426bcc1651af20672759c3b90b1e1732747c6ad1d1d3ac60ba80789d5f0efc756c1e309a138f602c813c97b72f6c71e85a70b4a296a71ecbdb15a216ac5314bdb8b3a16842cf8a5c963326c42d48a8895d72c6471e8bda95c72d9457a816d15d506065b2817903022b8a755c0eb09d53aa630c84f70aa93a9e163825b191d3a960898df6892b041424a4ea389ba0f2a750c25b0a363a760fc82209d17140c01b4cd98bfe3364319436385aa0e041b14e67858e0b42717c1050932334a6dac18301b634da6c7c3b7092e134264ec87b110e082c43e4c57812601b415882a9199e17ec1748036986f15642aa82b10c2e059a606c5ef0bea2f5e66782368cc3021c07981d30cc11efe227845308aa29f2322c08700d210440ea86451af91ee65eb87bf08a21ee25ebc457089a1f425e5c3e306a92eee2998e8a969b0fa42004b45892e06c20f4c0d703d12d061fe85fa963307040dd8b449627075c587c41902912c2e12e80a295f713dc28e47d782de036c3eb4af383ea0892323c2630c8d2b960b981cf03d91f5e0de87d695c31ad46878c811a26002c0a44adf89ee147a2aec5f50bde110a2acc55d0bde15623ebc03b1b1d1f163e28bd7037e2d323e2c1c103762d023d6c5ff0c651e060e98e2e8e8b1d145738add037a2b923a2c74515c206fc57d4745838206ec56f46ad802a001c6da464d808234dc17786ad0c990a8661b84810e4e30dc23682a08e7701b40358c0c85430a84733873b019a032c269802502d2006409d806d16ca2c4a39dc475186d0a8661b84750e761d142be8c3708da15dc3ba87710ef60f9c3ba876b0efa1e043078c9909de0a846864745986e11b43a240999b7202623a2c16900de01b403587451d3a2bca3a2c06f00da05d40c18bac8e7730dc39d83c300e201ac749846d08ea0d5c1768c37089201b431585fd0c22315c5878b0b0e8a1eb4298817517951eb63d687c50fae0f9c0a18c9c8e8b01b40358af716320a8c3a24b0f80e201b40358b0f02ea2eea74fc3e7080130de39d83c300e201ac61b835a9ccf185474b4dab85a636aa60ec0cd019601c403684d3183a134262bc0cd0196184c2694c4b80e201b40358b1515ee1054587473b8e7618c461bc57f0afa1e1c2d2877c983b0fcc2214af182f22bc2606cb65181a05f460dc17115c530360368b6500d62ee6578816d15cd2d960c1817f02ea2d920a7c2310ce2053a589c06d00d62bdc0b88b008e8b14c43d6473b981a1cec06580cd08da134c585874500e23a4c6538bb91626178c61b4bb981960334269806d00d62ee2606c73b0196033423684d30e8a01b40358c0d1d26329c5dcc7ad1cce1f5a585c06f00da01ac585817517713036066807100de149c2e88c37183630342968c1c986f312c61b852f1871312e298853318ad2c4e038806f189630bc2988c128e8b01b4035834b178605d4589473b819a032c39d8e9f0a4e15fc236834b090217443a284d30b6e313274fc73b090215dc39f473b8902112439d8e930e6232e438dc71b0e413a4e30a862a8e973a4c64c47238e961c8a64ec41d193a100274ec7270eea050c3b54e9b842e379e6f382969d331dac39382b50ecd3a5e037806d04f60aca74ac4f70ab53a4e36a86ea9d230f9c7488c9d19313a460888dfc9a8f))) (q (q (ReplayFast.packedGroup 6 0x12bc7a88e931e8228bc5c084cb079e16bc4d28a571dee3c3c4dc8f4b096e112c748819f140e20b41c1848117ed28be2d084f09437182425c8a2e89e312b4146863b1ea23d042578e9309e2292450d8a53134a3d2c0e38b811dde38246fa44f1895e13c44d249a389723bca278c4af1e96067c6538e9314ae3bdc78785a30cb20fa4305827509e2268a25aca45142a211c1f584b519313bbe5268eef109d1f6e3ed82a09ebb0c0c2904f518afa18ea7a5c5791e8e383a7a0c4af138d3cd62bc8b809e670edc1bb4f1989ee3c6231dc4af0c763c324f3c57b1c1e279c14382891ac918ee257863b13a93c46190835a8d570adc47e463b895e3c42177c63b0d560bba798c4f70a413c461648f109e371b8432c4a5b85da296c0cf86589e330c847934f11856e3c3e78785af0b422632787ca1b0b46260277bcef70b5e16844d84ef79492168c4cc4a5b9dee296a786c9731e65383e77b8c8f0a3d298e27b8e0e94af298c2d085a3133919661f48658938f271c2d085a3133d271e52b85af138d380627e84fb1c013c2e15b88f89dfb0adc47f4ef78bee13f4551418183022b8a624cc491806136c6284ef5856e1cc2776c4b91d2139de036806b033131ce047802d1545277625a8c7309be0d8437786d913b9281e69584b51e1927764fd883713ba281c1f58c98940f280425a89fa93ef12e425b89f68f330ae43cc4a05940a16745034e019bd600dc0d48aa29bd70a1c1448036994b0ad43a34c73896a3c3462c49a5934a16842d1859d134d2aee6398abb0b46270a639c59d0b522702564cac90b4616744eb49d593aa16842d189a893ab27542d78a64963315c43174ad18972114438d87ac94c727042d78a5293cf14747a8852493a712f43d649d185fe22ea4e5c4b908a23362460cc7b043922762bb8ca68dbb120463943cf879e0b6c17d84a306f50f3e1e789a509420f3c53189d3190a0d7c4e58b19113a23042d489c113aa12dc73b8ef50dba3c2c4e848c191822b6c55d8ca5154e15f46f58eec913b2c6456885a9113a044c4f34ad191823bdc55d4ac995b616a44ea4a63879e12bc4d24a5b991e148a505c4b91999274e1e784ab1349181e30385b7097238024d2c9d30b4e16a44d249d394c616bc4e949cb959216a44e348c3918616a42d289ca91872b442d689d2879f09ac1e78a0b11860dec7988a5a996712dc7884c958c32140c2fd4ac3897a12dc54f43cf89560f3a551c251058d282e46183cf0956226c13584ab1e69282615b8902938b0adc480497d897a2a62461c49f079d22ee27b856f0a3922e630b85fa916f1c7c66443cf879e24cc1e7826b0b46233a44dc37b04d63cc2371cc951cb5161625481b1058d0f3e1e78f190b0a09ac50445859e3216141e786e304d6226c44e85ad1175226e257897c879f3c641e789c50b0a0f3c1358a0a879f16143718f1906be09ac44d8f3106fa0dec1e783b9095e179c45c88b711861584651489b86be296c44d8aa313aa16b45694aa3954612bc45c4aa38bfe39dc25b845719461b7437085610e421bb4517c6331e96137a44dc9c10b5a2ad22c2c5850dc63c64135889b14133cc41be837b079e0ee47a2489b92fa12bc2cf85a31135280e38e863492fb0de41d68cb28b0b3c642c2897d138b09ac79884a706f525f62c2826b094e3cd22c2cf190b0a09ac4be45859e3209ac4e285850b3e3d722c2c35f0b3e25242c282c9145d16161f485ff1cee12dc77b86dd051e1c842c285ec938b0d7c4e28a03141239dc25b86dd05921c8465c89e0938b0d7c47488eb1cee12dc36e872119911b8e78c826b0dc625f6798837d1dfa0dea371c26b0dc63c644be8113138a296c2538aa30b5a0d7c4e089c7194a3c3c4dc4aa395862ad41af8ca515463c3e2368f0e938b25f4089835f138a282e2538a5a938b271450585ad13a9282e2d689e6938b2714569497d941616b44be49e793823bdc4e349c5956a3bdc56149b7812a0712371c6e31e323d0413584a7138a3c6c2d1811306be167c4db8f5c938b129c78d835f0b46044c2cf89e6936f26fc4e28ca5136e15fc5c04f5d8b46273a4f3c9bf1dee2712371cf190dc6279c13585a312f625fc798857906fa0e3c7adc3b90bcd1b8e78c89e704d61b8a78dcf3106fa3bf61c78f1a8dc70d7c2d1897b1e620df4253838f07723d6c4bc85e70dc6115c77e49e786f609ac79889e69eb725dc73b89789eb310645994f5787b6368a7aac6f90d6d3d4e25c863292f7167c2d1897a9b9b149428f83051b993d462fb8c8e9e9f18641594b6f8c262dba7a6c3f31cf53be677c82929e33128478c4f4987ae3d227a5c3c30b62179a7a4c5750bcd3d1e2f9862a9e3309ac78c826b14b63d061358f191e813d162bc85e69e8715bc79685591d52337a7a0c26b1e693cfe226845715313c66798837707720eb478c4f31806a008479849738b4616844b94e5d8ac239742f34f3d87b6179a79dc5a3135d3ce679a8a5a9e6f136c5614a5b94b616b42d589a494b7272c2d78a5a9e6b167c2d185a113413cce4be85af13d13cc617482db043a148a797c57b0a3d1426174850896ef2ddc5c581bd166d3cb627b856f0a3d3cae6b2851c9e530eb41bb4f278c2e1552792c2e1076a0dda4f3c5a10b3e279a791c35300a20d6a790c3e907ce2a3a78fc2c71e3b076c0d84f1b87723c662bd85e69e2f) (ReplayFast.packedGroup 6 0x10047de84de9f8f17f431b4ca58ef612e425b87ce8f5f12e439b47a98e5a1e5e3bd879705421e2a3cec2ff1bbd1e5e25c87748e5b01b403586130c361cb43ce87a90f5e0ad43cb87468f3b1cb430d876700da01ac15b82bb0e621e5e232819a8e5b184c3bd806d00d6009400c8797194a1ea43ce84571dea1cb409d8ae29deb01b4035819a994b1e5c6528fc70c3601b4035819b1de93f1e15d8ca58f2e186c30987af1f8e39dc6524fc780da01ac0128019033604ea3cbc61b0c261e5c3d487af056a11bc3a347978c363f1c3cb82b908de1cb27e3c61b056e0aec23787309d2f186c74b4fc58bee17bc159464184ee19027e1c4190ded3f063668e9e9f7f12046604fbd85da0f0c1ab4fbb85fe39b27dcc551046d388e662822288d3184c23446fd81ae1bf26d4c6151531351e01a8e2299fb019467e4ae180ca2b82387c5330e1e2eea37bc16f1a8e320437b8013000a36a23c0c0870f013ede0278cbe9f6b137c6fc86369f670c84237835a9f6309a4068446988d218a233fc2810531070e1f4810f080619fc0e14faf8ba6179a7d6cfad15b6169c5324fad8b3a16845334fab84ae09827d4c811057623927d3c15b0ab93e960ad82b29f472a5c7b44f2782a20aca193c3270b8e3c9a7d0c5f10be6041a17cc4fb05f214727cfc54f0bf53e7630c855a9f37055c0cd4f9989fa084428f4ab180b604ea534cac314d22ac27cbc4fd1e5d3e561fa82ea9f27054c08348b78c3622da7b5c21b1ed53e4610e8f8f83ee281a708c27b1c213e3602c821c9f17170c2ca4ee78c2e3b9a7c4c08f01220b1a7c2c0931f093d8654b8e7d87e639f26b4c4f90a3e3d8402e851c8ff3011c6b4425583f209520fdc5f703f61fe27c3c1db19a536f60188dbc9f0b0b6c01b4f8386f613ec16d85229f0316241214f7f85ce0dd27bec1f71ef70acc7bcc1df02c118ee7b98f690c75348e0618d229eef08dc5034f7588321e027b9c27b1cf93dae2188f5f1ed53dc630c8a970bf50b6616c8f5e9edf0acc7b6c1010bf53dae08f82989ed3186c7734e579cae147a7b3c24f0b313d9628f85f709f613f414d8f63823e00da7b0c4f90b3231ac28f4f5f84fe0a0401b4c638bfe318c72d4a9785062a5a216c42d084a17ea7a8c15103292a5e142803694d312e454b49b994d226e27a5ce79053609fc01b41a7834e07227a0c61b07ee0a142fd4a7591fa12dc47f49b994d612f453a4861937221a425e88609e3712e425b893880eb01a403a4eef81f203ec2fd4d318bfe34c2748c4af09460dd2745c4a3095e092c27c85990b2a0ee4134809306ea00a46c24e6188aa216a72ec2b51041390e36483c89b1b110c6c6843c9c1f17cc3164e01920a0ae440e4c97897a325a54ac3e907ce2a526fdc8f9056e23926fac3e7127137462ff870b0e3a39743124d498c32155a64bc3eb192d34f63048a930c6534c6304860b1459349630484bd07d634943194d23818a135254cc47f0c5921ae4358455153132e62288cb89997240415b88ec997311744314c9988a229b264ac45711c931ce30b85fb17ef14047454bbf992a00da55ec817057223fa549cd23083929de2f5848a94df037c6a44a5b8572202a52bc2b7119126ae2288457135528d647c82b91021286e25b8cb894230c841a94a078c36332a500c3f50a0222e24fdc3f51c2127c62b28954936316b42cf89b093d3116c226886093cf1b6420e49e5817a1b9c25f41a9835212bc79c49dd9bf618da461c8c30b3a168c2cf89cc93b712dc25c8a94937312dc25c885e92e70c5c17543d9879a0f6244dc0711a7921de644835690eb0b8c19448378882110c1dd84d090670bb46ef47f98a3a017410e47db87ce39c23a5c0c509a506a625181a88c770fd4218448d8e96137a1c1c45b102d06a625781a8838f0fd418c82ea835306a430f863b04fa26942bd81c71c1d05ae0b584e0835312344ab84af091a06a431d87f912e612340d4863b04fa2af425b84ad1516299456d83c51be621dc22c89b91ba106a625683830afa06a45008a7704fa2e0414c8a93096b04246fb41a98afa12b41c184b517021f6c0d489f10f4a27ec4f3844b033e3c6c3e844b58afa12b41c184b513d227c450883c5059237fc5c0883713f611644ee44b584fa15f425684b5106629241e28b81052e18c45378c8f0892067c503483384fa15f41f48297053218c464781090892067c72144b5896e32dc13e857d151221d41f4845913720b2436b8b81146a3264553448d891a251c2468951070612d447447d18dda1c7450d44b5895a24ac13e857d17020a640848df712711236257848d12b60e0c2be87d113ca0d841648dff1702276c41989f9140a132c25e8143113612d47a547d1895a24b42be8a5703522e0415084bd0fa1295e1f4827d0afa18ac14c86310bfa18440848449158e100c73086ca891b12bc2464a538906350a246c48d13a925ce2bd81a8891b0e0c256857d1bfe2e042468972896b38245df448d859209f431582970c6217f46478449033e12dc31b871d0e3e1b844dc86d9091a0d8425a41a984fa31cc2788e0113ce377c0d4851e945f0edc1bc41a9835234c245bc3f50bf51b3e1d68378838f071c14c43cf896e0fa413e8457116e1b3c1e749b987d21b343708a5b08010f3e1e7840289e304bc10d829a879f042414c4383894613c4256828d0c76)) (q (ReplayFast.packedGroup 6 0x63cc8b6b012200047a3875b0e9a2cfc135878f0e5e1e6c11f87a5200630443d085650f451d6e0008f470eb333145b84757803600b45b8874184423652000c00104d61e4239ece730f211ce61eb8e8680032dac049808d07ae0e5425582fb00021cf45b580910aca1d04608859f0f910006049808d07ae0e5425384ab05f6006c015813706fe17545b5861f011e1d5c39c87590fc21ef43f181e5021e2bac3e3856517062c841968347090603643e28ae7081e00046db4757812602341ca801b005612ac09b85610bce0bb4253837f16d6187c047875715d62cfc3e3832d09061f1420783a105ae094c35886bd0b0e0d923abc5b116d61d6c3ab8b4d0d9631845494aeb95d62dd25a1c78520061dfa3e3c093011a023c5a78b7317b207045a147418e82116c3e347c98f92116c3a14b73812602340478b4f16e539166c08e448e7b1cf422d87c296fb0bfc06480bf005e12ac1f18e6d1d891cbe3978b6a8f332df45b54733803600b4111472f85921e6439782b70e651e6615d879896fb0aec39547b396fa2daa3c8c7b30f2223323fac5650ad21fd2807cb6b0f121d9473a8eff0f6540361358e731c931dfc7248b6a9e8f127c015801b094604da743c093011a0bec1ca4e538126024474347fb8be617dc2aa47f38b4a16743f990030ff52f4624086150c5d2dae7a3878c968f394c5b541bf968e2f440df8b789e8f031c2b08e930122023c7a38e66962314c45884b49837e2d225b8cde11c991f163e28b709d6317cc758451196461444594500b893a134a804c093012216620f5c1bd03d53786048808f1bc1355e08b8d571069401e1f9849aa00b04740a9846503310a2627c803304960a246e38d6f058e0ee40d68374a00702440498d6e9db30c1c76c500184963ffe1308ffd81c60292126cc7f196a01641264ffb9c7630342ca4ff989b607440f64ff790de0f144284ff582fe0a444054ecd90163b344104ff3863a110a7f8c1f104593fbe6ad807881330364129838501313fb61df8554914f22c408888a690db115c22d886c81cb3e2472640e181ca03841ad4feb89fe1652126c24b049a08827f4c2e709260df27f3ceef006d3f8e2fd855f199e3f8a7f2c247058d3f8e15282349f47085c56f4f8b9f4600da7bfc3f31efd3b0e0e981cd03aa2eca759c3ed1bd3186c0ac8442952712dc3d646378c122a4c31b4c9f80aa37a2622ce9f07ce327a616c3bf0b9d304627f8f8a981f17847594b3d838206ec59e4c0b83ee0aac11a4b7f87523b0a5bdcb7b181e30ac2998c4496f72dec605852d18212dee298852f18592dc65b88b2a96db2db45924b7596622dd40de8b8496e32dfc0de8b7096db2db40de8b7a9fc32ca45928b2b075207c4169870e8ac73f742b14fdf838206fc5ef456392c625bc2b189689fbb3f744b0856712b93f762b2856912cd230602788c09ccb39940684af582e2060c0c38af49fb700c409a4fd9840a093a039c1cf02de01ca7ebc1e102c9306e0be8b6518351a9e0e786a68ff3073c0b886a78d0a051a32ec04f0a3a088a22fc4dd0ff2117c353865c98d307846344fd583fe08d27e9c3b505c20ca27e8c21f1ac23f3e13d805905313f2e6e0830f044b003c00a82249f8f303466e85229e670b6c7994fbd81ea058a7c7c1df02c93e160ac819a9d9f0e641e44d6d9ebe00dc08d82989ab30f9c22686d18da2100a664c27b194b3e3c7bb4c4b825a11dc206413182623312379c6f30c6d30fe2f9829698670fdc2214a09941223ba5b4c05d1f091a96376871d09be176c319448b8d4a122a5a2c7cf12d61f762d389228f9f16742d089248e2f018c38b47b9843a32d412747af873610546be466f81d201ac0f1866e84a70e8416b830c840f094c12782070b251ea607e8b448f3f074c0a4479783ae35623a3c58f0b9d1cde27c8594882f194469b40ef8f2e03bc3b382bb1f9e1c9a077c7750f2e03bc3b3877b057604246fb877108ee1c9a150cfc70ef503be06680cb09a600a43bd806d00d6105c0cc80ef0e6e1e7c3a387af05411e7e2298ae28e6f18b43ee40ef80da01ac0cc80ef0e6e117457140ef80da01ac0cc807100de114457187af189630cc60b8bc716d23b3c077472d81aa00ec67c4417804a006420b8ef50275105e24f8ca50542105c3cf87dd00da01ac15d819b0e6d105e24f8ca50542033406584d30f16312c304877b019601c4037806d004a00642288c33182e2f1c767841719921cb40dc8135036205a45f28cf30ce6339c6b6822d015e001c67c472d8c121dec228806f182e01b45e380711866105c6648c4b0e5a05bc0e78d03000a01ca396c77b08a23002391c3a903e21c3a014c0290ece1ea4030c2bb0e4d00a63dc87230e5a3f2c3d480290ef6318c2b087711f7a01841f487ce80c30f9c7de402982d2033406584d3018201c4037806d00d601840148025003211dc2558c17178e2c5461984ad06ea02940d88c3f16ba2f9404582d7074200ec06a81d31a6e192c357866d0d760c3c1138cf28f731dec3d4872d08a21dd2391c72d0f52187c7e580cd0196134c24f84a30f721c8c0128019027a3f3e036806b03251c8e0128019027a1c8c2418ba29a5706846954fcd88ee06527e5c72d0eea12e43bd4fc99bfa04240c94ecf8a663b3a664ccc905462a4a7e3c4b905413ef6038806b1f8e1c7439086cd0dca) (ReplayFast.packedGroup 6 0x30c01f8527011215ac5958db30fc2103c32886870e0602dc1328b370a92153c5b58b1d02de10645998d4509a52dae155816716cb03fc7b6470380c61c0c35d8b1d039a2c7c1558e088ad72c840758b2f007e1f8429382090c96194c32a8cf10df21b243d38b250aa2151459b8b350bb615ac7188511169f0cb459847a783e6098c115471581ce2b7401f80eb165e034c06180bb07320e6c1ce839f165a2cac5998b37086e3f4c3d38551053e1c545924ae581ce2b7459080eb165e034c5a78b2515ca2d9411b4ae581a6039c56e8b21169e2c945b58b2b15ca08da5b5cb2101ce2b740b781cf0112018c0758b2f01a6031406186f7083234e42078b330c96195435d86c904ca2cdc6b985d51a9a134a572c0d301ce2b740758b2f16422d3c5928201040600d40b780c50652108c5988d3909ba19443438ae496cb0e641cd839d165a2cac599842f1fa52d3e0e782630d252d2e0b4816f02be2c723d0c40f08321e825a1c03102062d0c2fd8f690c2e08e25a1c0310a9208da335c39d0cd52cfe5908add1662061469d4aff83c62bce80584d48ce31a4c59240158b06095a009c013002a0524338822a80231ad435b8c8119ce0524008822a95e3024c0008b2d166a0d3c597833d0fd22caa575c5270a6217442f08b3495cf01ac07380d08f5312a43d446a981d62cbc59080d3018a030c5948e1f1a0a192c32a86a90d920d8c1e3848509ae136c2668b32912b0c3c6ad8d3a9047208c0ce882315ba02c405d815902d20a7c44a8b2f07360e641cf8b2b165a2cdc1968fd31652149c2a88d0515ce2c9244ac39702b205541998b2b074e22545994ae799d208ba549c2631aaa2c9a44ac4e709a5208e4118b2f066e1ef4595482380da0e645968093073a0e7c5998b3700fe31da3ffc2dd1c251fa606f82d7073201ac07383491c3e1fa459987ff1046073c0e68b1d163e063c0478b3118ee35fc59b86c51a1e094c187840f0a6638241558b2490471ffc0b483491c3e1f8c06f839909ba35fc363c6c70d0e07b23ffc7e916660d2470f8b2901ce037c1cc835119de2cc400e8d7f0d8a343c12987af081e2c740f081608fd30d2470f80df0732136c1e386c51a1e1fa412947f5861e14c459a47ed83fe07dc13047a182ce2c72344c39f166d10a601681f71646039c00f833d166a0cc42888d15165201246778169066e0cec0f7842904b20834344868703962cbc5988b2101be1e82214c33d066e335421485e68fd731dc7ac47bd874e1ef459947e988221f8e1a88b308fc3037403b47d58a5a14447058f550ad51f2e25c893e8f930a7c16682c9164238bc0e781711c2a051a3e3c08915e51f0e00a8bba8f83099c5bf47bd87420e6c5968b2f012619ba3d9c33716551d5e29787b30ead0fc61f8896e8f77074459044bb89760f2a3d9c003001a366a32fc08b0732197a3d3c1670eaa03fc2a347a5839a2c823d1cfd5164d1e8626e81ec8f3700042ed86fb165d10a616684288f330a5c662879580b204da21ac45b08ba29e2214c5510475108e21484230bf510be2178435199d1d463a88aff02ea2ec23a8c18915e11c1e21d85fa8883186c220438b87161c1c44a811111211c1e086810f12e90e2e41387ff0226208a1c3ce1f172d0e061c08b9d070e2cba1c0c38b07022cb206cc0dd0e0e1d6204bc0d9070a0e643a880968f27106449e478f839e10540a6475f87363a8a06ac05d0611021606a808486cb1b0c35e83648eb7016c09e475987023b3a3abc2670cbd1d4669483c88e9f38ec66e826087570eac38147498d662b84009830c89130fa465d84888e732d9460d8bb88e5f168c5a140018e5e00042858b430e7216843b7474186561472397c00116d61dfc2b2872f0122167c2d6879518221e4a397c26b00030004724402385f61492000c7410e5e00042b087490ea239b480180c9018e008c05f832d0e9e39942e78ea88ea3024473680c901261d443ab8d831d511d5e7368751090a00bc015833106420ff43ab819b0552298a3abc619012213dc06480931b06155a3a8c0c7005600b411a874f06620c840b3819a8e9f032404980911b0615623a4cb6b1cea1e223a0c001019202fc048802d011e15842558741094a11dc17f83e316fa1d2473685f7058e3ddc7264741800204b43ac472f8e5e09ac3a787908e5f1d3c39787411ce6400c4d24741803600b45b8900d0e811d3e25087788e5f00ac00d872f0e9e04f425187788e9f127c3bc474d8e9a113422b87d48e9b1eec22887c08e93148432e835c8e5f1de4046808f03921cbc3a490030e9e1d343ad87a48e9f142c5b5875f011a023c0e4826b056e1d3c16487570ea11d7e59f87c70b0e39623aec21d1e591d26046808f03921d24397875b01221ecc60887848eb71f1c2c38b3e8e7b0f9c22684028e5f127c046808f03922dac064875b0e5e1cf43af85690f421d743c787ea8ebf023404781c901921e9c3fb875f0f1f2cfc3e381130f1d1dce0898b768eb7400c3c2849f011a023c0e487490f8e2cfc80180c90b121da43b981130eb500063cc80010ed11e3e2c4875b8b9e2dda3abc08d011e07243a4876516962d0a000c7571ce6000480747578002392239ecb6b0f9615a43e1472f9b022dac39787ed0ace1fa2397c7f516d5000639780010e7a09643ab473d84d61d92000c0010e5e12bc39e472f97aa)))) (q (q (q (ReplayFast.packedGroup 6 0x2b740138b31001a2c94067826704c62cdc593834706262ca468786c5078e0f2c1c085d50e8d089e0ed8b1f010e078c59981e1165e2c841cd80df0dee2b740068b250186032c29385310a662cd459b87e9165a05c47ba82270f91009e59081e1165e072c06f84dd02e61a140b9802683c30784116c1df163907861a6831115ba07843ab8b35001a2c940a082a3032e322459181f10f2608b21a6c311069a2b720f0c6950d721d5c59a831115ba0034592834d066e0d0c5988b2b165214c475a8411082a078459947938a621eca3abc311069e2b720f0c1e116391c5e19a8b2a8e0f096c69a4311862210a606d8b2086230c4459584290e2e009a188cb73062110a60ef8c3686230c4459884291a0a1c1a214c00d164a192c33681df03b62c746b58b1e8623078c5998d3b0c9619b40ef81db163a2c7c2098e150f3d08161338756829b081412b40278396077c0ed81e3163a38545878b32801b077c58e814d166e0c44013800c86232c7459084290f5e0c42214c429165633ac3ea44298f26033c21481dc8fab0c4459a879303ba053459b80c3003e07dc6778197069a1f5459743118f260a7c1888b1c82ef151411b400d963a072c56e8b731642036c0068b311a7e05dc38bcc810ca234ea0a6c71719d60532697c17515b933ae58e87eb82e22c8238bcb1d0186007c10181f70e2e1e4c677829f02d2065c188846f068e34bc59a85210a2224f238bcb2115ba2c740b7800d19d62cc2167c39d0e2d003656e80db02de003459b814d03ee2c8c01f8d370c9619b40e581db0fd638540a4400d95ba05bc06d81cb001a009c6a28003000a00fc67e8b2304ca0b3c5934d4596e6036c0138cf903b62c7a69fcb31082618fa697c33b1a522caa3c9c0cf018608ec11a8cdf003e10a46778b2b03be2c74764819708de0d4459a8f3103c614443c98b328fc719d435c83128f5f05cc3f1431196420d441a4833d069e2cc45948b2b165e1e3c64187ae829b08dc29f8fb91656149c0618d2f029a0c4456e81e316660e9c59080db1b5634ec5948651067e1a1c5ce8b2e86232cd46778347009e3cc42888818829b08d40aa8b1d1a5208d40aa8b1d053e08dc29381cb029a19d464086b90ca234fc56e807900120c4269fc23502aa0772697c2371f722cac11a829f0a4e072c5988d2f02aa2c7420a814d0cea320435c865106223ad4189800916520e6c03c8b2f06862b72697cfb91662077c0f18b1d087e2ccc209881299d72b740e581f7164600fc0ef81db03c62c8458e8e151666036c2098d3719d6052265dc6750d720eaa61bc17516392dce0c18b20801b0ea41cf800d16550eae20c8312804f16c414f80c3046a3f5411d81f7164e2c8c04482650756009c56e475584b609c2167ccdf059e389a383c32d165112ee133839707760ebc1da8b33165e2cb406e84bb0cbd1086018800103be080c10081f7055636445918cbb02be0e5c01f840f02d2108459587550e0d10862968fef06250eae0f18b2107562cca013c02d003e33bc0138b2b06760c7c76f4027803e2c8467781ff164e2cdc1328089046607dc28180310a4e0c2c1d48027062634bc58e81df186e32ec2a1834f199e2cbc21080df166607445b94d2f82d22c840a081cf15c2037c6cb8b2e804f00c42078cbb163a009c694c4190c7f078c59941458b2a3fa2013cb23163a10545988419166607bc016802701a20ec41db8b2f165a051456e83510faa2cd20a2c2d700d200fc68487050d62051431f47eb83fe2c9c0fb8b23005a009c69485510ad61fac5954d2983fe2c9c0fb8b23081e00d4016802719d22cac20c8b3315ca31da674c3bd065133562b58ae49977077c0b34c1b8002306c59380bb015e15840758d150df60ecc1d68b2b166e2cb429682d705622b747ea889585562c740ba8894856307fc7ea82b103b9306e1328b3701d60ecc68a462f8a623ae20eecb1d16422dac0738b3500020a7c03782370a4e18643178cef02d2065c764834d06762ca45978b2b05a60e6c18786b5190233cc0a68147163e10640768b33006e07742808fed15cd2f6606f878f0ebe1b2433a462f966a013c0288f3100a2013c2888b1d164205c403e881885630d0c0758b3500020aa4158862f046e2f64027851105363cc44768e9312c6188c15d8b31031e20625ecc237056203ac037833719de05540a88ae7006e0ecc28085548c5f2cd400f820303ee33bc2888521031e2cc4317862312c52ee61cd803f0fc21954364864b0d5e03745dc8b370bb614b41e58db31a122cb41db84b916652ee61df8b33007e1f84328868716422e7606e81831ff12e5e03782a90bf60b7408083ef07f92e0e170809300e216c42ed8b350a8a303471d823b1fa63d8470b4b7d867a2cd2024c04905a6037c1cd80690d8a1b2468787af1afa0c3c58e840f0822149c5998e3b03c22c9c04481f304ca005c33480ed16d6059a3eac5db01ce1f540288ec919dd1f5659482d30fa91f261dc809301a2076c58f8d2f181e2c9a3decc0d055a0a942fd834916520b4c3de8b210fd22cb418786b519021f225bac2d7061d053e19d8b2a801b0ccc597400b801600340a74b73881e149c1908b2b00d234fa5b5c1cf0e070aac58e456b818a030c05f856b15ce2b722b5c0d3007e01dc32580eb165e15ac1cd839f1656154459b456b964203ac59780d3018a) (ReplayFast.packedGroup 6 0x2cb4243883505ae00521b3c02500560034069822701a20ecc59742319aea08c2136c2ab0309005e2a585530bf500561b482bd002900260188017046a0d9c59b826d1656002400b80bb01da003414f82850872149c2a485c9016a3da408083fb163a13545998cbb0f2d10e600b842f806208da1b3c009002e00c42d88439002e00c411a800904ca2c9c2c885b104da2cac00b80bb016e02bc0768031053e0aac1568b1d046e149c2aa836715ba0d3c3de8b2e86cf05d46d581471652320475086511a722c8a136c009002e09b45968367085e2cda1b3c033006238642a8858b050a0d9a217c017006208d4015800d0df62cbc1368b2d076a00241328b270b22052400b80bb016e02bc076801d053e0a1415582ad0bf62c7439c83fb028e111433a8b8306fe390a136c009002e00c41af826d050a0aac21784399b5a08da217c0330aa233a41fb8b43020d0d9e7b48ce886c73ee459b426d802e061601882348013005c0188235002e002459b8265164e0b247634009802e03b40188009077a0efc1dc8b2b16662cb40c28239053e09b458e84190f2e320c129426d8062005c0c282ab0471061600483bd16560ee459682d7077e2ccc00b80bb01da00cc00e80250056149c18786b10cee061415e8deb106a02d40828b1e830b002429383b9165a0efc59983bd1656005c076800d05a2354c14f80b39b622c72004c017017602bc019801d004a00ac018800d01a202cc12b8b2715ce2b7459082370a4e15242a8856b16562c8c66f829f1ee20aac44a8183020a2c740048cf9163d02ce0158025002e00cc00e80311bd602cc11b80b58a923e7a059c033057a005c076800d02020fec08283f7163a0df458f8b2d0ba6149c2a88b2b1aae13545994017804a00ac018800d164a099c1318b37164e005c059825104da173a059cb2504c62c9c05982c5006600ac012801d1bd6005c1338b370062163405a8b3315fe0fdc7748439020d02d65928263164e099c59b858f165a160c05982c5163e0af4006802b002e2b9c56e80251642108459780bb01da121c41a86790cfa193c35f836906ce002416b8e1f16560cb40c28b3081672c94006802b002e00940688263164e00c4134824e802f00945928421165e098c5938267166e02bc0768031001a0efc599801705a2095c14f82851642163426d8f6f055e1fe458e401784ce2cdc1dc8b2d077a2cac16b83bf166600942108b2f04c62c9c05d80b5016603b4019801d00560af46f582c5163e121c41a86790cfa343c35f836906c6160c5948ea7164607c400b803f15ba0d243fa442184ce2cdc00683b31525080e031807109b211241ce8227001a344c35d864f0d82341437f868302d238741bf809305c20ed4222848513ca103c194820302ca14e400e83fb1ee1080e03184d9044e003468989e50c9e104c6828b1d02d20582100c2cf085e2ccc100820308462cc426c8b3703fe2c9c1328089073e089c197833d16522b7403183651c2e0fcc667843b163a38740eb8ce31a090d961cf83c3165a0e04341858905aa0d92167c03506523f4c67480c5072e0eec5968b371666022c25d8b2503fe080c593859b0b120b3c19c833d065e2cc456e8b291c3e136416a83650dfd0b3e0ff8b2704ca07dc59182031666089c59a851115ba00fc16781d708422c72288cb3516660f0c198833b164213ac29085111e6d12ee04583bb16660e5c113806704ce14dc59a85db16420744335422b8a5e099c11586950d9212ea29bc339067a0cbc5988add1652387c26c80411d1112fe2c08563166912561cf83a9074a2cbc5958b2d01261bea213c2271a6d012659584270a4e14b42998b35164a0d4466e8b31164601242db83a2884f136c0e884b316560b4c1cd82270786003418786b51a1e1b9c36283a30bb62cd41a88b3109d6104425f85b9090a125432280890fa62c7c593843f058a06da0a2c093001a0edc5738093076e109c59b8b2116562ca41e1800d15ba0d5c29b85270a662c9466e8d15181a2c8c02f8e3b047608dc593803115ca051462b8b1c8a6f0e6c11381831b55109e1db8b2b16520f0c0068ae706ae0d5459085e1001a0edc5738add0736089c6b985271b5605a40b78b1d00da109c6998fd7003a00cc08085371ee11a0e11383c3165a0e041cc83c68cdb0ef40068ae700022df20c2c0db030a34da31fc69519e21ae4325830f001201e2034c3a900d209940448310892b089c034834916422ca40e88d108623089c59081d10d062e72122c27104b216c4606830b076e072c5968d090d621a6435e83110a8618fc59382650b1205ec3828245057a068c58f84951fc518fe1db8b2d1a121ae432a822704b6359c59143119c7608dc121cb2703de07861328f808397089c006852703962b740f08b2519ba38ec741823704e22c8c59383bf076e07bc12c803f166e2cb413285890d36090a0f0c5270a6635cc59b41cb801a2c8457887e9165a0edc573414f95c20c320a4cae7001b0784597800d073a18fa006c1e1165e089c0e58b2103be076c0f18b1d1c2a2ccc26d8171001a2cc420981490cea1b241d185a7078d00361888add001a053a1a6c173166108b669d864b0cda35aa113c0df1641009e0fc825b04a100361168d2903c22cbc59080df0736076c58f800d02e21e02006c22703c22cbc59081e31666136c1cd80df0dee)) (q (ReplayFast.packedGroup 6 0x67c58f8003072e0e9c1d0839b16662cb4597849706ea0f546c7400380162ccc0018b37035a019c0328015163a00240768b21039e0892001c0071656000c592853300162ccc0338065002a2c7400480ff03a501960058b3300ce005458e80ff002a2c740018b250546005458e840f001203b40328b37035a09b2032c003164a001c5958015163a019400485330206344c687868f0461040e0058b33033e2c7c012802b001a022c59683b7092e348c06840038006001c5958015163a03b4018810315ba10bc29383130d6a320411a829f02ea052a001c015163a000c0818d2e8007000c56e8103833e2c7c082801500660074012802b006208d411b8f710a760772001c015163a103c081800b1666019c00480ed0062000c07f86628007002c599819f163e00cc006808b00062cb469b83b7092e0dd432a84cd06fe1b246a7410380162ccc033819f163e001c5958015163a00240768025005600c40068b2f07622c8406881cf01d22b740b78103081e105459884e7099a125c596808b0cc5040e0038b2b001201d2033c02500560034069822701a20ec4597400b8062002c5928067053e08d2033c00b164a005458e81d7000e2cac20c819f163e0414081800901da00c43cb86750d72019c68580890116003c5938b2d062a0b142938ec70472164415685fa80cf00c40f38527046d002e033800716560af459b8533002a2c740eb8419001203b40f3800b1a150af60d682bd164106b60cf8b1f006600c4044808b164e06b459642bd86ce005458e81d7000e2cac20c800901da08960b886b2835b0ee42c78257035a0df20e9cdc1044a0c520cfc2bd166e067c5928015163a074c004802b001a0d9c1868ae70d262b72186c2bd166e005458e81d3010e001c595806500120e5c1dc83bf0cd22cb459986b905ae106418642bd800e2cac0cf8b250a66005458e82bd0546079a15ec015163a067c59282a305790d366848b2c857b001c59583a9002a2c740e98009010e019433486b90cce339c0cf8b250a6608c20f3c0071656005458e80ed004a00ac00680d3044e034459783b1075a2ccc6d88b2c833f10bc0cf800716560054012802b006200340f38235053e0a1408383fb07ee0af41cb83a701a2348c59942bd802a2c740e98087001203b4136c7eb19f9079e29380071656005458e80ed004a00ac018800d01a6089c0688b2f07620eb411a8b33165a0a7c6d841a5875e2cba0c2c103020a005a033c01505462c72003c007002a2c740338007053e061205ec66d166d019e1518b24800f005458e8065001203b4003839707760ed41d783bd16662cb45978b3703ae022c11386691a161b242098b31065a0ce45948b350bb61d62003c007164a00c40068067092a0d8a003c1a515ba02f464086510ce6339c00380b100cd069619b8b2f00ce19b43444007801201dc0038228817b005458e80bd01ff073c59040bd802a2c7407681471a5e0cec1a68b2080cf005458e800901da0094015800d01a22b9c0698add164205bc0e7814719fa32040018416802b2c840f38b37001a125407e8b1f039a021c004802b004a003400a80d101a609b459280670cd21b241d28b2b06d22cb40f38b3701fe02f4293852f0b6e3f4c59a8c8b066a2ccc1d18b2e817b09b4592806701fa2c7c043800900560094006801501a2034c33386e9017a19ec1d28b2b06d22cb40f38b37020203fc07680330d1a1f1c14f8b2705a20af40d2848506fa160c2c885c10bf61e6c21d8b350a820ca21d2c1e7166e00ac012800d002a0344069826d164a03f458f80090a660ea421c436983ce2cdc1d2802b004a003400a80d101a609b4592806701fa2c7c04380ff001203b42438b2b06d2056c64582d116660af40ea869110690da62438b2b03ce2cdc1d2802b004a003400a80d101a609b459280fd163e002407680330652149c1b48af31665121e0f38b3704da2c94299848683cf00540f385d1001a00ac0128c9a83cf003407e80ff020214440f38b2d0a4e151c2438b2a83cf162c2c781e70bf5144600a810101fe00cc2e985270a8e2cac2438e2d1659121e0158025001a005406880d304da2c9407e8b1f00120e8421cc7a51f950da6033808703aa1a3405e829f0cf60b4415e883483cf0abc733401584da2c940f38015164e0e5c03380fd163e021c004836916560eec1da83bd16662cb459b81d5090e36fc2c486690c961afc21c436984da2c940f38015164e0e5c03380fd163e021c0048511166e0efc1dc8b33165a075424382d70cd21afc2c383688a2307d41cb80fd163e00245dd85330d2a1f1c35c81d50a222ccc16b83b71659079e13680fd0202089c1b38b2f07620eb424d81e7097710a456e41e7963e089c59783ad165a0ec45998487075e2cdc0e481e7069e15620f3cb21164a089c59783af165614cc45a81e707a22ab200ac0fd163e1e941cb826d164a019c07e8b1f010e002405e86671a2619a433d8ce71a1e1afc00a8b3709760ed459585330f8614461cb830e897703f458f808700120e5c1368b2500ce02f433d86690d7e005459b8d131a1e03b40188b2d0a22095c15e8835097514465968b37072e021c00480670cd21afc689864f1a1e160c21c848709772ccc1dd8b2b0a662dd221cc39706d20b5c16a8b2b16520cc41968b3e802b0e5c0768031077a0efc1dc8b2b1666) (ReplayFast.packedGroup 6 0x344047802f01262c7c1948b2d086e0e6416a8661163902c61978b2906722cc40248add0f76080a02fc00b166a0cbc03880490006003412d8d0100be0c5c18e82cf18f901de0058011164a01e459782270a4e2cd40248add00060034299839b03962cdc59980b1097e02f45938c0f04b62cb4591803f00ee192c3578253081e10642088b1d166212040b040bd9666012456e8063017902c6597839b04b2012456e80630a1602c4591825b164e02f60448263062102c60f8803f0fc20834345865280f32cd40048b370a661c5a008c52700162cd466e8e3b00222cbc2f2826104e10046293800b166a38ec593800d00222cdc74180bd1656012456e8c0d00d22ccc0e583b70b322cb42c48cdd164608ec6ca826b11e2236c2bd8cf480231d3c6c4400b80922b7400680010022149c03c8b2500de02c466e8b23017a2cac2968b370016075205ec04915ba05dc0d2407980220004006852f0a622cdc44d8b2a802300440248add00f201b458e817503261cfa03cc01100e201bc03685611d623d3c008806f00922b74592806d163a05d415181930e61004605e8b37000200340088149164900460a280bd166e00042b0804915ba000c0068d15072e0c7c59587fb029e2cbc1d683b118362cb459982d71c161ae432a819f19be2c8c01f81dd00f200440b4815e833f012456e808b033e190c1558010829f012456e80010006089c0ee8b2319be07dc30c87ff165206b402086b90caa1f820a2c00100922b74006814f164a02c466e8b23028a077459586fb02ee2cba0eec04915ba00fc6db8b2d075a07565dc8b2e829f02f459b8001001a052606882670002012456e800d072e05147478b2b0df60eec1da8b2f16662cb42ed865f045607540fa8b1f164e0b1471381f11645051602484ba817b00040248add001a002c59780d1044e0e5c1de83b916562cb468486b70d72339c32a81451b6e00fc5918cdd017a2c920a2c00d0002002c597804915ba0ee459683bd1656342435c86550d6e339c1df8b33072e089c05e8b250a9e01dc059c04915ba000c0028041007e2ca45918cdf03ee1ffc14f82a9016502f60248add000600343178d3b053e2d2c5904049817a149c0738048817b039c05e8b2b03ce2cd40a28b250a62012605e8b2b00922cdc0f38b3500022c84035800d0016077459780d1165a089c1cd83bf05ae2ccc18781d109b61ad468786870d8a07b41e381691c3e01460288cee828b079c59a8001164201ac006823b046e2dac00f80e701a233bc0b487ed028a175413841459642012459b83b3165e0efc59984db044e0e5c36383ca817b02f4024c0e703ce2cd402485270a5a2cac19b8b2f0a5e2c9471d8b2700022c84006833106762ca459884dd06ca0ed468a4049829e01245978343028a05247f08b2282930124597814f16560ea41a18b2905a60c3c35b8ce7028a2c94074806b001a05243238b268293340412d83d304e105160a48e3b19ba05120a4c14f03ce2cd42d8800100d6000c2ac8149009e07dc01b85010aaa186466f41498b62079c0a7855900922cbc158814583ce2cd40248b2f06862c8c0a78b2b07522ca4169830f0d621a640748001001a2c9c0f98d15075a0f4c596827104b20782024c1491662053c59581e7166a176c1138b21068e2ca40d680491a1e2ccc3628145040105260a78b2b03ce2cd42ed822707520004590875f0d8a343c187831305ae10445968b33076e0522100c7591659053e2d8814f03ce2cd41d78b2f0bb60ebc0f3831f0bce259a0a7c1e7166a00040a4400f8736073c0b98415029e003c3a4414f82e6053a0f3cb2115e208040f38b3684030d3c5978b21001a19b40ee8b2b0fd22cb20f3c34916520d3c5978b21067a2cac02487e91666051459641dd87722b9a0e9cb21001a07440e68b33163e0edc3d484970999053e0e78415029d06b61cd8d4a833f075c381417782062ccc1ce822719ba2c8c01f819f077a0ed459b8b2d02ee2cd42ed807701b2195459486c9079613645a74177840205da0cfc067001a3a0a081c00d0776019c74140b1801a3454033c067047502b66cf8b3280cf33745918e3b164e2b94381406589f2148a00bc53f1d05002659a80170a7a2cac29f8b25069e2b74293834b06822cc4594804105a600340c48d0700f22c74325806d0d5e002c004830e802f0ecc59a85df0ba1004e14f82ab045e2c92008c001044e2cbc00686fb165602c40578b1d186e004420c8b331aba01bc5928531054618fc1174011986e2c740008227165e003437d8b2b016202b40578017166635740378b250a62004c008830e802f30dc58e8001044e2cbc00686fb165602c40328017075601bc2988b2480cb1ad435c8c810caa2c4c0028078802f00340698227165e000468d8b370df6034459583ad1c160b5c5964015846a0aac58e8175002a2cac11b8527001a0b4c00b8b37092a10a46d540178a4e01bc006853f166a005c000800b165d005e113839b1129005611a82ab163a0a9411b8619053e149c0378003001a3ee40bb82e3002e2cdc59a81dd092a00043cd8add0df600dc0ba8b2f0072089c2138cf90ca6195458f86f90d9215b41e48b3106fe0cb45948381076a12641ba400b81d6346a003cadd016202e405d8007001200346ae4009812600045968b3507421c5a003c06f0ce1000e01980071656))) (q (q (ReplayFast.packedGroup 6 0x69600f8031026d068e097811f17ed067e250837d072905ee2bd8dc482ef096c0278e27196a31aa0b7c44506aa0eb41ba416781f63c1a0a7c24b05123a2c78f414984f638445df41459b92085c291411781ee06c2052c0530149040e237866481ff16bc2d589be81d7166413083b90721036e01a824e81b300c400e8220817b092c13040b985d20dea05bcab3156902ce29085f7053502c627b85731eb902b67e78d94814f01640278198811700dc08d8e22811309ec503408786423a5203dc033004204d203cc079021e04444524079915e04344f9407780ea22ac08689ec80eb043c08888a080d31efc034845b08ba29aa034c7bf153e1efc22c8a7280cf2a4425c8aac80c7276c557405f80be21bc42e844b10cd017e02f89e910ad017e22b8852809301245d98175160101260c1817115ed010657a8750807f0bfc20685f51bbd00e62f78dce802f08fc13c82be802b092c2cc4013842a04cc14d401194d218ca006c0e300aa029c2578cfa8017076c0e4400999be07dc66e82711fa222ec02e8cc50439001e1ca84a1190900162e585d107721662001c003053e001c592800b163a002466f8b2319aa1e8a001c007164a00140058b1d0012030405f804915ba000c033800d164e33541328b23166e337c0fb854f054a0042006c007164a002c58e804915ba2c840b7800901a6000c00681ff00262c7c67c8039007e2c8c12d87b8800f0014001800d04c62c9c0038b1f00270b1471584a319a5001e0058b1d0012012456e8b2102de034c1164005800a02e40058b1d0012034c0248add01d62cbc338800716560e741cf8b33166e1544081400780162c74024839b074e2cbc0038b328023004400a8b28800b002c58e804915ba05d40058b1d01fe004c592801700162c7400480d300922b740318cf7000a00fc67e8b23053e337a00bc003001a02240458087164e2cb458f82c50922334a009c00b163a0024069804915ba2c840e78692802307dc3ff400b80922b745908183002e2c940088cf100260a7c6728b270016186c0048b2101d62cbc0248add04d201041278fd903de10941148b31016e01ea020c2c90025005e1558013801600240098b2500ce185c00b4013801a000c0af800b0092004c00886af00122c840758b2f0016103c069804915ba000c1cd8daf04a60c4c59b8b2d0a4e14c459a8c0f164e098c03a81d10159005e00886af0012002c207806719be149c5918859046a10cc0f78b2b0e2a0c4a009c19d08562caa008c64b00122c84069804915ba060c69d400b80162cac001800d02ce05844118169053e0024069804915ba0aac5928d3b0c9633c475c8009018a14cc5758b368017000c00681610016012456e8167104605a4004832d0d522cb419c8b351fa6149c0e98b2901a634143258cf1053e0aac1538b2519ca3fc41028b2716462cdc713858f058a3a9a005c003001a0584024819c8013012456e800b166a00240098b2f00222c942a2817680230024038800d002e2c8c0208b2700be0044596809301a1004600b8b2300822c9c008805f001201c40058b35001a0d7c06887830a7214f42cd8b370b121e1202fc2630112004c597800900922b74031839707760c44599404180262cbc004807100162cd40248add001a34043aa8ea1076a17545948b2d0082036200bc013165e00240388011001a005c3258cf10f4e3a345938b37077a340200bc04915ba00fc3f040138012002c19a8b348013002c59a8b2b002e002459b8013164a0d0459482d300bd004e005801700122cdc0098049001a01bc7418e651a2a34047298093164e2cb42c482ab03261ce43a1405f87521c3c39181f516461c1c593401780262cac008800d165e017c5968017164e34040248add1a121ae432a82270e7634ea00bcb2b0022012456e8b2f00be2cb468486b719ce005c3238b24802f08f4595801100922b74597805f165a342435886bd0026002c59a800d00de303473280171a2a166c1648b37011e09942c4817b163e1c140d187b080bf2cbc02f8013001a024c68a8b251656004403c8b3700d21d1c59340698736012456e822704c63a3a02fc013001a024c68a8b25165e2cac0058b350bc201e459b401396560044005804915ba017c5928b2100262cbc03c8b37077e01a459980770d6901e613380788027012456e8b2101b60e5c06680c900c6000c00680091aba0eb42108b3716662cb40e8808b1a26343c3478e33022e1e840098b1c80f3012456e822716fd01a60248add00120ee41a68b2e80bf01e43a7800b166a14fc59b854300f209ac12c8011072e012456e805f165e089c1228b3300d22c9c7ea82ab163a3f0c590405f819a03240068d5d075a2ccc59680b300bd01e60058011072e2cd40248add1b1209c459b85d50bca2cbc113863d0d5a2eec5928079164600fc3f0864b0caa1abc3648d0907962cb41db8b3309b62c8203cccdd19be15bc7e840778d0e2e7202fc05f0c961a5c3578077022e1c0a03bc2351faa090a02fc04915ba36d4590401180222c940058b35001a017c2f085e5166e2cbc1338533165601c419c832f16622ca403b8d0101a22c9c049836509ba2c8203bc3bb076a2ccc596808b0161017e1388011164a149c0058b3500922b74031800d00f22cbc1138077165601c41978b290082017c593808904c607d40588b330776) (ReplayFast.packedGroup 6 0x7dc0358cdd19be15cc2ba853f04e2088c3aa825f1fd606141ca8bda80df07dc11b804f05563584135804f0556322403781f70012035c08d82a500fe01ac66f8619059a39141734047808e07a2173c03705ce034418d8e84861f2b145528df715050b9e5fb803706360d4c2aa82ad8766173a155c0091cd90a9603781911911020e30d84430aba17e4034406f83ee01bc11b4069916e3e2a02fc06900bd01be0fb804f00de15cc041429595aa1674569406f801207dc03780d683af126c25841cf869a10320c2c093017608920bbc3ef1895052e2fd83fb029505ce08183f51e05052e1fc8036828f115c49a40d7809e088c27b865c81770b9c70840998636061401b400980123222021c0430382026204bc141039e3b0c0eb8bdc801307dc11b806b009e07dc66f83490012000404b82f5152e35946058347099a065a057c0bb028d027622684571275025e035804f06920cc4004800119be025c2a4861903ee088c7118295086d025e30c81f71d5215541118501044900261a1809d0012302c5e24083844601be66282348013020c0fb804f00d6337466f8e23015e0bd417d806f009e052c66f808303ee388c073800904b23374057854904be025c2ea8172812f01ac5c48b5517f6035c0218fdf012d052e66f8083009e07dc6448e2305f60bd4073800904b23374057852704be05dc1988347013a052c1cd82ed01be05cc2ea85c718220ddc152833b07960e8c5e48c5109ae05640aa84d2854b1b143618d0f0cae2dd45cf86fd16b505ce66f804f03ee322471182f502ee01ac764815116d231f46c1414b98162ef2037c09307720dd41be806e81af0bd40478d65020a3dc205dc4150fc502be0418498813b0d1c0418141032e3222041c08319be0a1402781f7046e1334644408380d607dc5b480d719be0a7c0a5834706620d0c02782a519de05a415584bb011e33742938083186230f41d08172810702bc0468083011e013c677816901ae337c14f814b068e0cc406f830f055a096404e40af99ba149c046808f009e33bc0b480d719be0a7c0a5834706620d0c05780bb02e630c42318259061d05ce18986b5190205cc6798be686270c4c5ba84151881118e057809d96b230ac5f08385037a196c04e430f99ba023c0278cef02d2035c66f829f02960d1c198830f1a5a09c477f81250baa118c5ec84dd17c203cc3534463811a023c5af8c4117ce0e140de8752855b073c1cd800f19fa03cc5f342ab855a337a152c04f03ee01ac05f84bf0975035e66f814b068e0cc41a1804f03ee01ac1558bc5177a118c1cd8237055a0a94644804b0a4e05a459c84cd16d21ffc5e0808f16ea2eac35a868701ad133607d811b14c6088a25fc61919b9052e66f834718060cc45fa8c8903162ed420a816906862ffc1cd804f03ee01ac11b829f0a4e186418986b51902200c0a58bdf01da023c25dc7ff1aca0a541114499893207dc0278e2289333aa427b83310a39125e6038bf50a662faa20dc57d08350e4e1c98dba802b00541dc8dc6892b1c7477944918a0e09242ca448b889a3982037c06f006e08dc11a83fb14c50c462b98ea881370c446dc809a891312f44fc44878a0a141c1a64463979213745e2404d80d601347f3444180f220140898838887710ec2208845089a20fa220c44f08b628b221dc83d1442115451441b7836e072221cc1c909463e1a0dbc4a3036d10de2fd829901f61ffa217c8ff1212115c47c44298be617dc2ab4427877222b21d3c2851ac5070e0f2845903850e661cc870a81f311bc0ac8197074e00c41fb80f902063dda210c5c31e91106e17d8d8a882f115c728441395121684525441189da1c021eec4f90bf50f261dc8374878f0c8418643ab8b3a16844f543a98066008409e43a782b2065c7c2804d02790e967cc8f2a866b0cd43a0439f83420fa42458d1c873b044c244407780ee2154089883087331b34728410d8732229c087810d13e90e6642e8807022620ea1c8ca490b3a292a1bec5f7050a3caa1b4c9210b4a24921b3c90f0b3e244a149c6a105250d962f985f902990d8e1f584bd08350d3608e812b006d035e0e680d68207185c08143278aea0c9a007c0df001d05ce0b9878e8677037c3af43378c123d4a13cc47704f10c561ee8da286230e6c6be430f809e3582186c4651d6507662308dd8836f07640db42ef805e351a174c06b1f6d0b661428f6e85ab182464b4267893a16120f5c059197d035e06b81ea801b097c006422784ce089a167c5f11d6d0b062e3831f1e850afe1f285f51066100215ec4b91f690ac630984630c510aa627784f505dd0a2611b8cdd09fa147a141c32b0ab109e60958301081909b627b8c2d0aa909962be8b8084a70c8430b83ed087909160ed81b2848734f438e816d0d9a1cf211ec3bf1f5d08c62bb86dc845f15c4749422d8226101a115c22b15b216ec56d422b8b6a16dc56b4227875214cc38942259ada04a466241d183a2318a106c4f9040b0bec6ef42038ba2164a05ac0c5016a1742100cdbd1c7907fe22180f51b1907d613b829283e72f5c15941f19c1e0a5a0f6c27b0c75079e0ac8cd7014e2a5c7c841e1919e115c46f844b11a211642258471195220a20eeccc91b2907562fb828505063caa0e9c4411cf6056c71041cb8e3a1a8c3708a77058106b603882d8808b00ec0228047160d)) (q (ReplayFast.packedGroup 6 0x29fa330c2ab1745196e47782bb103519562558f388c973cec49943a38caa192c1d182cd0c8e1714135865b0cbf257c2d188d68cb715942d688d88caf25f455546558746158400086518c76179a103c2070b2d192e1d1864b0ca1194e0628cee8ca315841d1826f0bce171c00085848c9f167c46d464b800218ea155c86105760aaa323c0010861191606180c509a1190600086408c87030c3a54641859a10c231fc26f19dd18f622e8451102518ee16683de883f187c036c06d1031101638e871f0d9a1b64202841f125101be037835687bf0f4c1ef80d08c5f3f0438e409d813a18ba319cc9914f118be49484511259177e4dc87ac8bbb31d4571886085df008417745db86ae2ac439c45d787b63aac2e1c35b1e4633ba2e0c27b02c203d414c44e589ca179a2dcc1330b71162e4bd88f08adb171c6c843a38c3e158c2c585690ada163c2c585690b8615b41d1861f08ce0c842e0881f00020ffc2eb45c3895215b62c585690b86162c2b489590ac20e8c30f8555103e117419083ff0ada22340f282bb1c0609ec3cc85ff1bb612cc4ee456d8b1615a42b083a30c3e155440f83210576380c2b68cc48aab0c8430d815908de040c782855d07e63abc2aa458f894a24d21d1c58b074615a4253858e80c3077c03041b581ee06d22c4c1e50b110e8e2c585691286162c2b489590746170e49a84ab0b1f16ac49243a388a2180c2c585690c3e0e8c70184b519890e8e1f383a3059224521d1c2770745162e30f85630b16163c2e08467064212942c788190b8606e430f80010baf0aec701827b015a33143cc81a50b93056c00c45c38b1612a444344c189823d322e0c0010ac20c8478284c5098603441fc807f1f650d8e25e860318c21b543d6852d06c5163e2c789608b73048401b458f927a163c44385c112920b242dc890e8b8312742c545b98342175c69243159a460c522c8c2851e4d163e254858b8b16254a2b6c27b0002158409781a30ada08cc7ce458b8b162582294c2770c020f9c2c78141032604246fe86cb18c2190429487ac8b1f34f420e85291a19162e2c580010b1e09ec6638fdd1032117466281310212068c2ff892f0b3624f473e8949096e164420b459b8972393c2c8c6cd0d49163e30f858f1c060aec40c458f800215847ee86190b0e24f40ac832108de3e142ae843f00fe118c2aa458b8b1615c62b889608b1b18642ab8f9d063e173a2c5c61f000215844a989611fba13fc2c3893d06423e74119858b04f602b4034458b80da20641e380f885b30b647bd4589897227722c3c5dd0bae2b422c2c2cd01a10a4e1f381130526100a2c1c27b198a105414b45718b3a257a2b6c167117115ae1fa853c8aa703dc09b41cb943612dc0d081ca8aa319646f181bb1ca1153e2e480d0876b172474283b51b5915362a18c8e8a930fb429e4545962e05d45e445438362045c06c8ddc8107038c05440198032020a0a5c0190295026600c809880d300640344185803206120e7c019039d05ce00c8172890f006424341eb803207aa1a6c01906990e9600c83a486fb00641be41e78032079a112c0190449075600c81d4828b00640a2408b8032022a0b3c01902cd150600c8bf68a7b006463941a38032068a0e9c01903a5052600c81488a7300647b8453780323722293c0191f61144600c8d7a8a1f00646b6450d80323d9227ac0191ec113ce00c8f6a83db00640f644e78032361226dc0191ebd136600c8f4a899f006454b43d980320f6225fc0191bd512ee00c8dcc891300646b242ef80320bba1f0c01907c1118e00c8c768863006464d4419803231e220ac019099d0ff600c843087f7006463340d1803203421fcc01918c900de00c803687df00641f743cb8032317a1d1c50d0a1e397a150c5fb01df00642a640cd858a06ca065c4190135030600c812f1ec501c61198d4880db258c15d88ec80d703d40b0406196ca058200cc061003232a43ba406180320a8400c847b003218b42f98ef519823a6414c84a5079500a657c8183176900960ba817116050066014878b0e4e12ec038877b00c200a439380cd019601b4035846300323a5c26987750972012200cc02500320fec09d407180e21dc4239802908c61c9a038c029004a018400c83ff0745018601480610f1500a63c580290ac210543bd83fd0eea114430186250e161b34038810907f204b407740718f1600a420a877b07fa1dd4228848900da01ac7e64029818200a425f807104e2133610b8e5680e301c4035826b1dae1d8c2d7876c897f1df42d2878704d616b43b144bb85721daa24cc4b91d8112262b0877b00da01ac3b887750c06189438586cd1f9100a620a802880c31c9c03082b9198a1daa030c0610ecd118e036806b008110de23d8cc0882b11f477a4029805201c403680ef08de307475e43fd80da01ac237819a87f7118423980ee87f31dd439e87708797009400c83a3895204da154c4f305510e862268e9e873717dc2f985f910b2156a0bbc477025a33146568e771c9a32ac2fc839b04f235b41798176873709fc65543778afa11d4314433b8af2329a01fc477007d0c4e27e81f70a3d0b9e4d589b5089a26b20dfcb47037e07040dd8b3a855727dc24489fc854b127425283fc83d3025400140f3839206a466940d7845a044c14940af81e602ba004c06f069e322403f8009009e) (ReplayFast.packedGroup 6 0x187c0a084830ac20d6c30c84f701e20c0c00082f5099e08cc0a5809d0a7200dc0808eef01320a7c01e4141800e0e8c05a80e1013a03c427b86190ac2050434a851e82830e8c27b85610c32063c2ab80f1000e02d4181800105ea133c74a854707ca16c4196830b05da038415981410c42067408484050c69063e1198619074613dc078830305ea000401b8eef020b054476440f18746158457d40e189ee1864000856106423a54119806f091217ac1368dda80df01bc290403d89960604330886117ca2f1c58a8c47007a037467c40d789ee18641898071077a3a5205ac3a309ee1864003829f0c3e00042b080f101ae3e6428f851d04320d0c77f83a51f760cd41be82f5067e0f8c7548e95029603840618e0d016a34642f580fb020204147a8805f0bba2b8c0c740d78746001c30f80d681e30ebc1d98ea881af3bfc27b86190002158456f851d1f760cd434a830305ea0cfc7548e95099e0ecc11985cf07c608a40a5821d0bd6190c05a8b97051a0894777805f0bba04145f28c01174603c458a400784d6001a03bc25b1add00ee2338f10800f01dc1d18561000e3cf41ed8001094a09bc0568cc51b2a04241098229023603d4215803b0d0e075c28e820508920b3428882ed0d7501de2b083a3000e0f6c79e826f0d1e10ac34480cf077a1a343328cef00ee0d5c17a80d680ef15841d180071e7a0f6c137868f08561a241df83bd019e19942eb868d19de11242548001094a36f429b851d05da127433b81611f52176c6e886cd080e3a7c5a680771001035e1d180070ac21a3c79e83db04de10ac34483bd0d1a147c35986b50d4205fc22483a3000e0f6c2b08f3d0d1e10ac34484a50d6612742e2852505da1ad425480d71ba11a362b083db003a0c0c79186b306ae11f464446898ac23ebc6e28d6919ae12741ba40d78d9a1ae47868ef70522035c200463b83be1a1a2f5c4f91e81063e5ae8b15178e1cb45f240078ac20e8c0c7800105f21a34003426396ba2f940de8c00845300042b08228831f187c1d18699000e00042b0826f015a3654109803b031e120c0eb8229891207be29b851c83af00042b0803303dd063e6ca80ad0002158411286a105ea147201dcd95042602b413785610002075430d81dd031e33bc1fe84890c760c641ab400783ae12b435e85eb0d32187c1d180070ac200040ea803b0d7e120c2b08d8b05ea000413781ef8c7605fa01dc2c904d6187c35e86a709061abc2f58dbd04aa386c01d417f8d6e170a01dc5eb1b7a075c1d1826f0d7a1a6430f8007053e00042b0869b0606322471c84890d1207bc25184cb055619846108c1716ba2c541318229007605fc6bb46a787461a6435e85eb0cee1a9a360c5c511591afe30d80010ac213e46c58f41074a17ec1818d6918d63dfc1dc85948d7b075c1d1826f0bd61a6430f80070ac200040ea867104d61a6c164863b059a36f471c82ed05fe179c21884390b8a042404e86bb9ba21ae636684071ded17ae34c861f074617ac2b085251b8a0bfc28f830304de1a8424186a707a6179c1de85c28bd715842f586b28d6b15842f5c51f02b61a1a0ebc1d707460bfc34c869a83af075c34c861f074615842f580c507a61ae433b84830b860c5c35b46778ac20f4c062831d0b86186c1358dbd19ae19dc21286b48d730f4c0628561074600040ea861f0a4a147c359830305ea17d42f78cef0d62120c1ad86b799d2179a358c15b03e517ae135869903ae187c35884830bd609bc000856119ae0ca431d85c28bd70e8c2b08dc50d3217aa35ac0010ac231ec174848906ad1ace00085610a4a3e5c24446b187461a6430d80010cee057421846af870624b422e88108707115c1c146778ac200040ea86768d5b0bfc23b868a8d531494352c51f06061a82320c46f1fe5075e34c83a30d360bfc311861f0746001c34c85610d360c0c3508f2f059209ac6de82cd035e000413786a50be219041e985e708320ee40eb46a78ac217ae000863b1f5d035e2f583e907ce035c45946a58d3215841d1869b06061a84797826b043a00040ea826f0c3e001c33b863b1b22179c2e28c7b1ba21b3415f8ef68d4300042b0868702a214da34dc26b04de1584000851d0a4a17d42f78687118218ec6c885e7077a0d5a34cc42b07451a5e08c8f508d2b0cc40048e948d27054415980091dde0662348c4571ded10ae1608640831f331407a8676800f063c10285ef0bea158417d8d8b07ae008c77f800103aa07cc255842b06ba0d4c68b80068857120c10284fb0bde17d40ad842b05d23b5a347c2050bde17d417d8d8b07ae008c77f826b0bce3ebc46083bd1dad063e10284fb0bde17d42b082fb07ae008c000818f06ba00242c882e8831f08142b080231dfe0004343846f040a13f427d83d71dfe0bec0a8818f006e3b5c02a83079fa60e5209ac0f5026a0164183468d9b2a331409083fc8d17158417c80010a3a17d427e81ce8d0f17dc343430780021584292851f060e14da33dc5f70cf51a26189826b043907ee292851d03f61a1e2f786768d0b0ff427d81ec8d07067c33ecf5b072919ee0fd851e8cf3056c33b42258426089233bc289056519d627e834c8ce71584338cf770626281a336d005006d19ae00483588a5312e4294466988ae24c2333c03500420882332c3db0ac2191c6d183bf09c9198e5508ac11bfa))))) (q (q (q (ReplayFast.packedGroup 6 0x167c4c643678b4616b45194325852e0a6406c8794802f19541d58f391e92171c13780570002034425380070766077c66f83af05963ce41eb8001094e3ce42508dd106ce1a8c192801708090ece003861f0002158414b829d0bf217cc2fb827f07362164190831b0852136c02685e300b604a4241835c875f1584224809d0c2e0c842ae855a86cf09b41b343ab8756168c1d740959362192a02bc3b313a23bfc45d8f2d00ae0804003809514ae231a043c617010d02560038095056e104e2d788e2812b21fc47088f9012a23da1d9c58b07660adc1d744058c9e235a1d9c5a3056e0eaa1d7c00711910eae00389048747180c3028a2a87230e4415b8a5a872716e414c43919d9623821b1c5ff0c69025604a811300050cae48285a311910a0e14185e6864b255c489888b03962532144c8f10b46231a136c2cb0861075e0038297053a04a40eb4243857220620ebc0010ac20e6c19284da831f0bdc28e41359dde04da070c3ab11e102ce1c885a7082501862fb81f2807b21b453d845d10b5001e01e84a5016604d4070800700c200f41d180d7031e0ecc6ca82170426075c112c4f90592093c002873683af075c24e82250ace252c49f83e9097a090c4e942259286253c4b38a95097a0d8c69e86cb02da394209ac0b30c36018413d83a30ac204d4109821b0cf208a209acd9500c1038603083a31b2a086c1098001045200cc11240b3800e0e8c01e80610ac22b7c10d82130452038409a80d709ee147430c869504f600040a580b281c317ac070413580c20e8c2b084f71b2a086c1098619007a147423e82290d2a046c7a840e18ac20c840708ea907a2173a030c00700c2050409a828883af0e4c2da8d50826b04d4030803d0746158423e81d704da13ec28c832b1a8601f4350432b874613f47bb426d8746158428e82f504da00f419583ae876724c42b38934875f3b240a882a51ae10cae1d1800700c2158428e82fb03ae00f4254820104b600142ca852884db04d41d180610ce5075e03083a30ac21aa20adc935089a250a09ac3a3000215840ea40d781ae24a422a881081af113422d881280c3188c30c8135074639b402e800105ea133c27b800701ae01840a584890ac21a541d18e6d01670e8c17a82ed0002133c1d184f70c3214e40ad8eef02021ce4408881510262d3425e87190d9501860008e6d05ea01742678eff09ee18642b0831301660acc35f806081af04d401e847d00020e8c73682f500ba133c27b8619000e158406b86930749035e0008e6d05ea01742678eff09ee18642b0821d062601c406b80b31d2a35a4195854706ea124c6d1415b89ee18640008561064201a41198e94826b0e8c2b08ade816708cc2c6403d8746056c17f803d0166086c000821307de312c6448134807b04d40eb815b007a0e8c310804f05fe0eca0adc26d198a0e8c003803d04da075c09a800902b604242ed856712aa24c46fb893e84db001c01e814104da0a2615d818e84db04d40eb804f000e00f41d180010ac209b417682f5099e19c416485ff028210142ab891512b224d44b3894304ee0f9c25c8e5f0a563112136c03d026a075c02783b30745075e6ca8007007a09b41d183030ac20a24215414191de159c4794135800e00f41d180010ac20504224840505fe00e41ae8359075e149409a827b0a4221d209ac56105fe04d46a1803503ad04d62b082ff03b212b46e7868b026a1a1a202c1470ace19a44aa4147828e25620a0c405198a10141d1814105fe02cc109821b024208a2290c1d902421a12059c0010ac2148405984fb09fa16e2202c5dd074600f40a084050c430e8c01e80070c42063c15d855711e5188630d83ed03b212b4643813503e5101617f80010ac211dc20281e719ae350a2eec3a30ac205042cdc2ff0a49030e061827086fb17bc2fb85f503e603d47bc418f9036159c40f41418bba001c01e837d074605040c7815b0b360424662459b8bfe176c2b3881b12aa24c42cd893e8bb7176c49a415b84f6000430d82b302b61a122eec14107460df400085dd05ea08922eec03d06fa05041d1821b0765176e4ac8df712850ece2b083b28283001c01e8141085707ec2b3865a82830e8c0a08007007a15846c582fb06fa000417a8303099e1afc164855712b223cc49a842b12cd155e2b389550b0e24fa0a0c007007a0e4c1d1814105f61f3a0fdc8f30576207a0a0c1fb06fa001c01e861f074615840788f99043214740eb822902821a1a0fdc007007a0e8c0fd82fb0a531f3c1c9442b922a14a44a14393872625aa0fdc03d06fa0e8c0fd84058ac208641d9c6a10a3907ee00389a5007a0df41d180010ac214740fd863b0d42056402a830787b20c1c1ab437d9b2a0df21c9c56712c90df6164837d000e00f41d1856104da0c0c0118dc50c3e26947cc851f04521a1c07a815b09063eac13483930946132c33084cb05562c547fa8c0886fb15841d1803d0d4a09b2144c6a10a3d09b62b085250745075e01980210451063e1d18561007a0a220a0c15b14a503c605a85670b3a259205acc5d11b900f61d18fbb0079026615d88e2807b186400383a30ac203c41818141007a33bc1988695018a3aa46e285ce807b0e8c00380b501c2050400080f106060bd426784f70c320b6430c83a309ee03c4181800105ea08cc01b8eef198a0e8c00380b501c2) (q (ReplayFast.packedGroup 6 0x1a4e12786608d1f31a41aa435b81a20fe418f835a8d1b116c30e468b8456314a344c36f0b311a1618c8358826b0fbc09a466b86360b74335855a8cff19fc2d485a70b4a268233fc67f139a16bc52e467f8b5616b44d346798cc2230a33bc5a90b5a2b52339c77f0b3e1e1219ac335041e08541d74671898613aa2a5c5af101d15166c08544887b09ec09a864b0a9506b6223818d0879016e02d81ac8cd313ac26284188ccb0314138456b9036207c77d88208a8b13fc296cee70ad600da1c3c8ad04050e061c083871729136e26d881c86fb13dc1be4189857223da0bcc545031205e457c438f804a19941c744db8b3a207a1c9c4db07250e3e1c78b090a5a2c32332c025030605d4298cbaf0a622eb2330c0050b29195e2cb85d1000a141463e45978b2a165c04980ee8cab30fc315452f8be60c921c7c52f162100a61c78f28804b0094014464f8066008409b450382e20a8c57e405b80b6017414e406393b6018a280c5f70a02140c1c94063953a12f4031464b852e0a6402c8c708a97152c159464781860b4231dc537099e39fa31ac8bd03422ada319c47705fe148c2fa840c8c47115c271428781220234130413f9b4204fa11ac5730469049e0938f89050e0d32310c2171ce63a6c14b82f50606136a143c287048e045e16382cb022d166e24485228a9b168c2d088248a1b15ec0114013842e0bfc00944f189b60a5a220c5730a9901e6220807910b50eae2f983aa897717cc1d5831909b50516739851f0bee13c428640139cf2051429185f700250d960c784ba83b715ec2cd40878ae6021a038c50300e103360ed80cc807315f401c418f89f6063a161c2c306c903ae07585948117022c111458b84f61e622b3c57b03a90516739814489e713cc19a44159f7a19fc0b143cb85ba090e02d830883ff0c8430b83ed03fe375a0ebcaa30596045c14c414186b20d4c0748cee80170f2c2b38007079615a4005890081e332e443540578b6a0cda005c05701e2002c30f841480af075c0a08057079615a4078824283af050407883cb0ad2002c00382b903ae20622b3c5670b3a162c4b2461d908e11545224415856e380a0a0c00b1fba03c607881408797050420a800b0c3e0f2c07885628bd7078c16845dd920e0ae440f455984be3812294c2ff081a373c27d85b8882b002c0038415120d03c600585610ab214a407882170045156677f8fa31349105615c800b103d094e23082528797001c005814100ae075e23e80010ac2075c0cd83cb02ae0fe401d41d78002158403e81d705320a5c004855900fe0c6c20a82708ab3156461682ad1b450f2e6bc80b183be066a02bc0070282015c05881d705320a5c08d82130451075e00085610bd502c610d80b080af050400380010ac217742b489530c3a185c19081d700ae0e6c107821505320f2c08d853c8c3b15a42c3893c8bbb002c2ee89608bd70e6c18d84da8bbb002c2cf896a8b173bfc2e3448b891629c422d88648283162c0a085dc8bc7325447545dd8b3a23c22c6ce9f1101050600581410bba3bfc2c645dd8b8e162a214c42908ae117441e45db855a3c622ebc1130e79173e2e782b711e5173e78a89de8b8f16743ee458b8016162c47941418282001c78a8567074516362c68569000e27122c6c00b0c3e380c2c5c00700163c52200ca950801155e52785a1154d15367cc8235846a021a2a3c19d01ea066a295c4611bad14866598656801709ac00544938f8a14c41d9cb6d167a2d245e943a38766001c481419f87ae008c17d820519f613ec0cf42839e7e18ca0b2c6010745002e005816500021584141840509e214341098229006613ca214c84308b6288a033c067096e2a6a202c5f704fe0a041dcc4891bbd0d9e40c82b9120108f648785651221002e79c8165000e12a40d4800b080905960b2856100160d9c1ed83b91e7a3ebc1de823d0d1a0efc4f784a5000e187c00085d719de119c1ab861d05ea136c14c8e57026e146477741658ac2002c1b383db07723cf47d783bd047a1a34252800702720f6c79e8faf077a08f41df80cf13de175c677846702ca1ce440582b7101908f61ed8da3047a3cf21dcc367094e3ce21d9c2b711dd0d9e2b083b306ce0bfc292879d09fa17dc2fa856105f200041c98007043a09e41c843b38caa0d9e1b38f390016124a1b3c429001615841eb8faf0bce033c1dc83b30942001c2158367056e162a215cc7f04fa1532214c00b085210ac249c2830002158472b821b042608a40198281053203dc07d84b10926179c7d783bf0772126a249c3d31e52126c0f184308507001c141832a885710a479c413f827e0a62214c00b000e10162b083d719fe3eba1d9c02305f633ec1ca401785320c0417984da8017005c25680170952002a1d5c5f90502363219ac297053a04bc26d41a783c6077c21f400b8c46001c1d9801703523384160864711760eac71c81a705da002c6e881090d71069e1d58001000e005c0d48ce107660b04323856111763cb417a8e39066a084c1fe80c1034d0cd627b83351e5a22ec181821d0626178c2ac43b387563ce21d7c4db01820a621d5c4af002d0a0e15b828880af00042b0839b052e0a6406c80591ac215042ad4017802e3bfc45d82f50606015c79682ed13a2001c2b08cdf050616c42ff800109b6188c14c81090d72280a1b3c3671316) (ReplayFast.packedGroup 6 0x25046ac8932870f16ac49140f381e63eaa1a0c24b1b8e0b2c2a78660861b0fb430d8159061a09e40f98319099d0b8e46b856911b90b5e2648ebc838b348c755418d8bde164429b417b82b20bfc0308522829b180c30087d882571ed43db40f380a61d7a070c3ed08ca073a059c38d0389029627c85990d821cda01ec44d1ffd00a6769803d095a00a201ec0a5005205ec059826b095203842e3803c81c300a4059817b01c209ac25484a31f060b3413480a50b362f5406885cb05921d5c72d870918c2318c25986bd063a376c1e087750a460d0428f40b3814a00a40bd80e10b360b245ea89a50af609bc3a78f97045a38e424480f5036d02960708029095202940bd875702560b24079814d05da02742ff86250e161b34059414d8a4a148c7e385ef09fa16447d5808d0ee902ce0598e9f0aae169c2ce8a4c8257029424540f388de186c0ac8f8500c21002052c02901c212a40bd829f0eae15ec797826b04de1d3c7cb84a3046e08b47c185f70bde13ec71c8303059a16440ac80f3091231f4171818d0e9a174c61a8c551832310416b822680533b4c095802905fe0384164817b070e09a429185251f8e17d42fb85ef09fa05347d58fff014a00740ec8f7a870f05ec01481db134904ae01480e1059a0ef41d0847703b60bfc3198523025604742fb85ef09fa13ec030853718fa0b8c0c580bf179500a60bd8b45005205ec2cd826b070d00a6070859b01f20ef40bd82c9059a2d142bd8f2f0e9e3e5c11b822d0bea17bc27d83030b22369c2588c7d09a600a222dc0f9013901862fa80608803148c1a4851e877b12940bd840108920ef422d80e102f6100422483bd0b3603e40adc5c702b51876138849d0629163677188f088b702cc22d881f0b3a169c4274401894a10022a6c523068a147a200c40104d605ec5a244018b361d5c200847d08ce122c3a7849d05da01d2245c17b134910060bd83bd13490e8624f83a0870f10041c3444d9f32095a200cf0d0b463b8a1d0c3ed08ca186c0ac8836870f3c3415d854c87070b2412b422d8d0e147a0bdc06505fe0e8427c806520063714070859b0c3e08b4224844d02f60d2476984010706017c34b83870cc212241248664870711247c283831f5111361d084b101c20e841168065080313e4801830305ea13d404e422d8efa019427c8dc50af608b425183032006038417a84cf01d601a417687570bfe189438587630d9a1004383422d8efa0194181900301c20bd42678dc50af60bb427c859b0eae3ffc12480690bfe189438586cd0ef61c1c116858c8743019417f83a1095213e403290031b8a03842cd817b0f0a127407584891e821d6c24585a70c3a1a3422688488f0b13e40bd80651da6127433283868743019417f84a900ca0bb427c90031b8a03842cd87570efa127407584891e821d6c03acfa91cb61c2c3668b4d080e01d41d0477d82f61bfa070c59b0efa09ac07085cf0ee3169c47b40e18efa166c15b877104d603823bec77d1e1e1df42cd82b71e191e0630f842e8efb05ec39387718b3605ec15b877a8e4f1dc439347638e161b342d387628ef723cc2d388e28eeb13f429b809f1f550ef679683db0af609bc2f385d307b60ef41df8f570b851d6e1a48345033a151c3ad47718b52169c4c0476d88ee073a3b5c2b711f51d9e77e88ea8ec724645a6891c8ebf095c7ff459b8c4236542cd454d8a9a20b22cdcb710b360bec6f3459b8b361d463a887598b5616b446647578ac23714005475388a6282a3a8c8d70b5e24822cdc2970bee0a0413f859a81d7092407542dd89f20b723a7c57b0a491d2e22a8821128a114c4ad4749903e0f14407474794be2ae41b08ad28e83046c09480368a8709f42a18aa28e7f234439e88ce8e7709f416385438596150a38acc7b1b390b6e51e8a39089628ea06acfd301d20b6c06a45599be6049414e828108720da602a855884871c541b489608387070c45f40d58486035414d41c3958a2ae454181c310e11cc653085ab15991cb638a896086d3169c1b44727931e16bc50e47239196168c4894719922a169c48543e987d237d238bc3d907291c562d583688e272aa4565844b15151c3e10983b88dff1bfc46e85af124918f617f806488ab18f449d8455102d1c1e48c85a712690ee629b83b8875b250c4a78c5912b103a61a98359075a03a21d0c85f07422152382c5611b16002a37dc6fb1352169c4eb470394b2295462c8a4e8dff16a42d388cc8a9304cc2a442dd85ba148a00bc46107da005c20646fd954a2a0c6fe8ac48df716bc2d48a66817b400402980bc87c70d7418e83e285bb0b745a046f98a22165206dc0ef01b600da37bc6030c022a82374c3bf04051b9e37385a50b5a2652373c9930b5228fa36ec5ab0b5a267a36cc0ff14a11b2617985b887770eec27546778cee275c2d289ce8d8f3f4c67483bd006a0b947b38fae8d8b16b42d289c88d87119c72a42e385c631f443a46bf86d60f0235ec0631c52019a35dca8715091ace2f885ef05d503a607483e28d4b1a943598ad481b7036c34446b9855a0d5a35ac0c50ba11aa635485ab0b5a2662170c2e1062e080a359c5a50b56299a354c9af0b5e291a014c49b00523d6c71646a7904e20ac6fb88288d4b169c2d28a5e8d4717d480483ee8d43402428885968d371d343e687e708961f7a34cce270cad))) (q (q (ReplayFast.packedGroup 6 0x283c478402f805e0324049802b0122029c6ca8cc500b209ac6c185971c8d00be01784a7030a02ac01780a7025236546448cc500b209ec28580ef0c320f2c254843d06ae0b341fc40ef84d6142c5ed8d9519ba09ac13d84a90c963f1406ac25b0cc102ae252802f814e36546628059025a02ac015802f026e12bc2d5876e805f001c09480a71b2a331402c812d015602fc67780c9012600bc015809104d6083c13d850b1b06165c06a861b02ba0fb438a40d5818e01ac2cf80250e8502ae05584af014e04b406a80ef04a60bba077c12d01aa029c09480ab01de331408480070b3e0e32077c26b095e187c6ca8cc500b2001c2c5864f094203ec29c82ef00be120c2658c510b4a018a06ac4ab0157029c094826b025a36541078cc500b2142c1bb85ff0156047c1d78bdb0c3e36541078cc500b209ec00380ef116e0b8402f84830c4a1c2c37a80d50c3219aa06ac27b116e3654104850b046e035421082d905da1aca055c0a70c3e04b41bb812904d6142c5ed8cc50b1603ec055864f04f6192c6ca80590a720bbc0f984830bde03546a1865304050dde053812904d604b46ca820f198a016413d850b072604841f780190d922f6c00380ef0542127c17085fd05d60d7c07484490c4a1c2c37085a50b561c0a096c129014e36541c3826b198a046c0968059030a024404980c91b06165c1bb43878aaa33220c2c0a704d6331408d812d1b2a083c02c838704b60ddc0778657030a16621bbc109000e154212ec2f106ee0dbc12e8716870f046c02c827b1992059c29e40a7814e09ac1e742fd894e1702053c0a704d6129c24c40a7814e0bf425785c0814f029c094855505fa12b404e82c9095e0e1a17ec0a70252155417e826b09221262053c2fd0252142c235815908de029c07c8f85032e0b341438ae70a2712bc23781590c360c743208f050bf20ec41e58352814f1ccc053446b84d611ac257849888d70bf404e826b000e17fc312870b0d9a16941f9c88d11e6250c2eb893485fb09ac28582e98956090a152c591006d052625484a505dd04a615281490252187c285823d0952129430c8cc504f60fca05dc0bb1b590a961358129079d08f6135858082530524094815908d608f46ca80890012066a11ec1490252187c28584a904d603e41e385808253052430f850b054a09ac2c08e4504d6160430c82cd08fa129c662811b025a04a46ca827b0b06150429383f90636368c1e583bf047a00242af42a58292187c285826b0b020b3430c84a7095211f42e08ebb03761ccc252852707f21d6c15282e904790bbe30d827b052e192c66e82b28033118424f83ed04f60a5c02c83930d92074c18c8645003233bc34740a782b206ec05384cf19490526135861f0a161604177851304f6365410a820f0a8a19cc285861f0b020bf417785131b2a083c10a8cc502ce0574129811f0291094e6ca820f042a33140b3827b0642001c2c5864b1bb6395425986dc82bb0c8430c846107da094c090849f088619140ae8c6919de13441aa82f318f90bbe1778d950a270bf41e7c5a503f50ef625585c085df0bf4285861f0b0218641e7827b198a0bbc289811f1ef614ec2fd83e5095e0424003861f00be396c38886e50e161b3420183bc8a2709ec30c83f38c96162c7a780fb0a7617ea177c3cf0c3e0bf42858581041e3314098850b1c8a09ec17785b8879f001c1f98499095e0f3a1f9c2fd000e115424f82ab18c50bf6285861f0b02144c190846f02b23c146f483f307ee0fd416781a7046615942e0828702e60f6403e82fd06a915960538c7d09a115462cf85a5154e35645444513893212ac2578491800e0f3e04e84a1079d0e1e663850b000e048c1118cdb0b3e16c424883868247027c091807d036e064a24cc50b0485033e06785d28843142c28984ef0b4a1cc220bc6e90b250b8e18f82e3028e155c2d58188877b24b449a8929093224621d1c36f05e214140e3431f8c020b8e257814685c30c6c170423d8b020c7c1aa41bb806a3c220a3c147001615a400083bd0c3e142c0dd89070ac608f427f888d094e105c4ac423d8a1616b417141bb828e002c1de81bb094e159428584a108421a3411e890313e2252c0e588888377051c2b485cf028e15941de800b08420e8a0a3c3bd09561c1c0dd85510b4a051a2a8c1bb0d821c1c1e7ce5b0e161c4436686e10dca169449a894f12b2154444641bb8e0e1b040dd875704d60f3c3c047579bf6115c3b341bb8d821c1c72d870b0e221b943ab826b03760f3e2d688d311aa233c43d81cb079e232a3abc26b0eae0adc2d688c68eaf1c44372870b03771b8436685ad03751d360d086588e0f129c1de46dd8892318a360c4a10779139e5ab853316b1105e2508015082e253a00ac01504d2139a20bc1cb122906ee44989891306261c22b84170cb206ec6f143bd8a160ef43ac41898312203a34ac5af10111a3665a824d04fa045a344c11307330e6472d453989fe14e2343c8e3056e23da319c2cd0741180630082b70b5623da300c5ab11c5176e0d382d08b83170401482428b8309ac01487508ab309dc14942d782ae0b5a2abccb70ab10eae13d83aa8917077c2454145842e05121bbc5050d1100e601c83768a9f15cc2ed44d386921a52245c5c11f1d0af630482bc889b1b742d584b713390e2e1c585ad0e690ef61358242871b) (ReplayFast.packedGroup 6 0xfc4a9800d060e271a01fc1e101c606dc01f809d000e000c0c2846b0b62336a0c2c129127900fe01f8184836f06dc4ac81c18b5223520dbc1e1038202740be80070dfe17fc312870b0e121b346308eff036e16a425783f2838312ac37f417d8006258400185a911ad038e0f0800701c6000c20f829308aa396c38587110d9a1b9424c81fb0af6159c137800d07e200a47d4848319ae36f470d8ba5057e298c0bf83c3193e0aa4371862316be128c25c817d0382200224cc5a90259116e76e858c878f186c1e341e18932078430d84e502b211bc0f3845b0582018479744e589320784071800312c60c740f4c8df0b5e249a054c8510272043405481e9100d0c762bd83d705f6143425788771b160c740cf43c7878e05ea24cc0e30899124617d8eff0c360564237806103ce148a0f0c1e101c6116c006830713a90b0613782c10b0911ae2bd8650860f09bc2bd82cd07be0572006c57b07ae3bfc17d850d040a179c6c585f50bde003406788c1060d00fe2bd879d007e0be433a445b81c610f6001896285df120c02f8139021a37f41778b8487e327440ed879d1b7a17bc0d741e181c6256c07186770df60bec25084ab095e07844bf85a91425078633b8ac900ca082437d81e107e22afc164845b148507862d481e1059212bc21e444d92de16a446f438d925a24ec2eb8884852723ac15d88168523001c72d870b0dc2000c14889e311461d3425089fe8523243c443844d0942252213bc4f90cc1094e366825304ee168c14842778d9a094c39185a304ee24cc4a0829311150a46148838c88cb04b42d1858c82f705ec23281e685cf043409c82e6889b044c226445b951a231476a844d9b961d3221ec9b3137a227c2ac89968157000c055841e85530aac371428f8afa2f4208ac4b90879042e0858115051e3a7c1548700887b137c6fc8ef2885b147428f805d00d1038e30a8e6b1d2615f40718e930afa3304001847508da23b44438953127a3a9449740b5816a16a42ce88da842b365410a8cc5041e059c13d864b0d8504d613d85fb015a04d46624421894a192a204c1210a9103be30c80ee879f09ac7e843bd877a09ac166827b0c360f7c1598d9503ba322466280ad044207f42578da504f63dcc216843306a90ef613d861b056636540ee80ad0c960fb41358d5e80e308846b080711e9e09bc2b643b38b32127c204840b02dd0776056810303b904be66281a30c3204c46ca827b090604bc3358334875f20844ad888f0ea625121d3cf5709ca09bc231438b894a03e21c3c5a312d9057628885e6805f12744a8400380060574017826b06ef16b446f416d87ce182425c816c844f1284493415d800600bc2d2896e80071854731800281b309ec06c8cc502ba083c6ca41bf844e3312001cfbf000606fc6628d95041e089e13d86151d2632a42bb815c82db05b40be81711ce237f20b6c3e709c232f4377816d13cd06fe03981bf044e23aa1bacdfd19621d4a113c6151cd606fc66084491952227447988e711ca202c47783e7097216dc1ba816d1a7906fe30a8e6b037e16944ac41bf8c2a39ac0df822702220dd66608ca91d260dd46fb85ab12350dd66548351095e04e42508f1b09960a161708b86844f169440f41bf8b4a24d20dbc8d111ba268c46c40d984f604bc0d2829b01b206be66e8f7a825f09ec6ca8cc5025e047c6b08f7a834b06940aec2371dca3dea001ccc10902000a071c4af0cfd000e30a850b000609ec6ca80d91fa232a47bd40d391d207d4486407388ea3302001ce930afe000c257850b0cfd01ae03581b6800722740014045884a35c2001ccc11d2611d409c834506a232a416480c301a606bc0b0873904e2038c00185a500f1000e285821f00061a9c022815d15d22de40df807316cd034e33285d11982142c749847502720ce41a2835119520b2430a829f00620a1411b827105b23f1406980e31b4e0e2c10f8375193a2e445c78b8d17260b4c11343758f8a0ecc3a287c116ed0c9e26582e685fb0a147d242ef90ba29f40f288b085cf29a45d142e1830605f457642078ba2081c1ba80350a0a1a4a122c37305e625ca105c5cb0d1507ce170836f05d50046630801082e718bc19b408b848a0e9a017c02f011616b43b2415d8416202a045c02f011605742858d9501b205cc2c584af0ea105ce28584ab0ea10576017808b0b5a04b646382bb1011022e01780070a1604b46628d9502ee04247e880890116129c0f9408b805e142c0968d951fa20b3404480ad1d3a0b24333808b03fa331408d810902ee331c00382ef0b3e16b41738e5b02ba1c2c370817304de1a844d8839913810bbe096802f0a1636547e88089198a04240bb8007094207ce2d585ad0a161aa46ac899a825b00bc285812d043e0bf2096c12d03e6116c2d6802f000e396c38586e105920bbc193897712ea22444bc874d12e10c9e46788d30d1221ea177c02f0a16087c25085c084a71cfc467811310f507ce285802f030b087c1de41738b5a169428586c50dce26ec69589c282bb22640948896825b12a401780070a1604b413782cd01a212b4251815d089202741ef831d0c3605643208f050aba0b3c2578d1908320c9c7fd8f3882bb16b463184af089904b62d685a511b9040e0ac810302e608cc16741299cb61c2407dcc611a4103be7a780f51ef502ae2528632814f)) (q (ReplayFast.packedGroup 6 0x3e00680dd001e011c031c2111da5011e00880dd001e08bc27b8619001a15cc7698e6d03aa0e94269821905da052c03a8eef02a2064a010c007099e052c1038c62801f01ec008800f0752037417a84fb0a3a02bc01a804700420abc153814b0961011e00680dd001e0bd427d85230a3a00441d4807b015e055412e85cb07b209a425084cb01a20c5c35f400f802201ec06e800d008e08dc031808b0ac2003c1c1825b00c9022e28e85250bde0864152400f81ba003403d800f0022011c13b8063046e022c2e08219006e05447e2851d014e0424057cd870325029e04e85ff0c4a1c24630870b0d9a1a742e0820906c61aec77c80a681170a3c7d64063801a037403d800f0022011c11b848902a23f14031875b04b6147a042c9270b4e25ba031c28f008e08dc2c885fd02a23f1417686611d9204240338fad000e018a033c09d1f59018e7d686250e161b3420386bb19b5011e7cc875b0489003e008807b01ba0a3c00682fb048a0b34164823707b2020c01b81511f8a147429184a101aa0e0c2e58151059e0b2404582cd0366132c2b085910bfa05a412c8085067a064412f80af008e027416d822b14d21c4c5e68c39184a3134120800e808f132c050804700c63bec03340af8996037c04e80af008e2ec45f68bf101962d42042c59102a20b2416681b30bfa0dfc0b482590a8e112412f808501e618943848c610d7a318a079c5cb099608ac5348bcd17d22c6c3eb8b60810b132c06f86250e12318407980850d7a2d4a079c4cb0d7a2c0206fc5cb099608ac5348c04815f0284312870b0e221b3437284e3071a2812050ca690415020e00f8219060a028404d407b80220374029829100f6020c00381fb0cb616dc4e585a71235020e148894505de1b3437683ae80eb017c24184cb05ce001c03a407b81ba014c008805f0106001c0fd865b0b6e336425082aa80a715f47494011801a03740088fbb07da076417f82c9048a014c186807b012d014e122821900a6026e0328faa812f186c26786b1006d004624f80dd1f76004203bc2cd0a4d00460be800d09960b24008816907fe037412c829f00ee12ac17f80df048a05bc0e7840d04f213ec0da80f319ba0b346b885271ffa066c1cb831701360be41a780968137171c03140978b96011c04b809b123e169c4ac409b88a2026c26e8c1317c631346178bc30a660734057409b97e62fbc5a9809b17f9025e2e5822b180a31345b08be9185206f422f4047978e30045ae8263184e025c023424589fa0844291416f8bea3b641f740df85fe13e40328ed904220fbc3b682cd048a149a03bc4770023127c06e8fbb02fa003406e801100ee12ac7d680070b1a07ec22a8edc80ef13e476c82ff0956019410886a3081a01ec644816f00ed00460be8285040e132c14880dd08920bfc15f801109561474292837d191227747da82e10e91004617f8449040e132c14880030ac20d4419c80110b96318c4a2822b057a30a461c8b1b01be0b4c1c481830c990afe17f800d055313e406a8064852721e47fb82bc85230a4c4ad4011840e0a142708c930dd608ac00842858bfe18244a24207855629a20bec03901bb0374135800c81bb0374001817d093e330c142417d800603744a9817d0006081c142c0f900d9081e00182c908e2330439a892f0892252472886cb0dbe19641038635147d081e25b8e510d961b3463086ed09be176431c417d81ba000c668863300d9037600180dd12c205f449e41e192c224f44e585b712b905f600189530972001c4e584510bb21b8a06ec43d00063a4c6608449068a0d441a5847509020ce409c8735125e254c06e84a10485037626585211e422e645d08aed1736100c1c480dd05a61b3432686ed05c213820bdcde319623942096c61b05f9042e141844b1505038e366860d141a1fc43f78a830dfa112c1f3810a81530f1408a408380be04e4241810d09420c9a01fcac5154a22fc4388ad5159e1d4c6fc89a2801b003401f81b7001a020c01f84a70b82087c103861c801b020c006812d060e104a006c0030106107c054831d001902a60718083807e12a401f817d010602a41c582c10c3902a6041817d007e02a42338eff064215cc260817b07b6153c1e88d69115a362a0bdc087046615cc1908a111e46172424440a9810618640be80a91e5a22ec6de85671efa1222054c1e10899020e0be80830152186c0bd80f88153020c0be803f0152081e2bd83a6830f249c2d0896c81573f1429140a9807e187404140a38146007402a8364810700fc0be80a90106119c2bd83db04de19a2041c03f0152129409c81e1021a0b242538467093a030c33285d1010606cc103822b01562e2c5bb8187100d02a60f0803f02fa0a440868139089a0b24006826f015215ec1ed8f3d0d8e170c231849d050a0d1c6448524850b251414284bd12a10a46252803e83c310dc01f41b789520e2a0bec03f000610dc4b140a9815220ba055c22b0b962e9a01fc1e1007e0aa4055845702fa0b240db8751095e0a420bec03f055202ac0be81e108ae186c0038003083e159c72d870b0d9a0afc1ee8464860f0aec2a540ab815607840018fa9036e24ba154c1e10006254c0db829282fb00fc0f0817d01c606de237849103ce00a2071c12d0b5207ea055c1e1095602ac0ec8029078e12b403d80591b7a18ea01fc1b70006) (ReplayFast.packedGroup 6 0x44031806901690186030806c80d3084c031822480c301a4023800d00ce004410d821300c2018c137870f02360b34164824f06fa1be40c3406d80d20184006801100c61bea035c92712de25a44a280a912b501a6023800d00ce004410d821300c601a408d870f0592036c05a40698426018c1be820505921a4c05a40679b2a0032031c2171b290186008800d008e185401c827b051e0692023ccc5001900f64b18007127a258c6ac892e802300346ca80ad198a004408d803d094e0b34164849d07f2389c18a8da308c6165c5ed826b1e710116567874716f500f6006801102ee3efc6628109000600f41358563008a1bdc14186250e161c243668c610cc61b34023804b8e7a24f2023ca7914da268c5404045958a2b3c37e8aa515aa181c365403d80063efc662811b02ee04246ca80ad04423a740fe82cd0cf209bc18780070dee0a0c312870b0d9a1a8404a8f390e7a39442508a8e802300346628109015a365413d8003002210dc66e8c8909160b3416482b3059e04fc1fc85fd007a0c9432784a7047a0c241358d4306ae158c2248fd31b26126c4b1892f0c4a3c84324403f99b60e6405b403d894a00460068cc50212000c008893d12a637dc4974011801a00441358003001a3654008820f037e158c24f803f01e2148463140119b2a3314056827b04420c943338e9d03fa12ac64483b31e71003e2f78060801b003c0088da9001a06dc252826b00ee00f423e84a707a213ac25983b7077e37547d680071f5a056c631403d801e00341358021894e090a008c00d001e004416684670a4e0fe43384011801e12a40068003001e10dc036801100423b4c644803d04d20b341ad403d801a000c007843700da3bfc30c826b089201dc1da8fad000e116c0fd4021801a00441358003001e10dc03684a5093a0084292851d1b16086464484fb1a86129c274844901723ff401e81fb1df6196a01ec13900950086006800f000610dc03680111f3208dc0ea84a502721274164830305f612240108519059a06cc16c82af1f4100866e2803c8023003c001843700da003416485730042091411b80450a46011c2fb85ef00210116006800f000610dc0368021008a322416683f906aa0eec03b404b924e04341c04047848a026c2538ffc804315ec17d8020808b10dc001806d0ae615ec1648345048a08dc022801d04320b340b080aa808b000c0368245089215842538ffd0136145c12d8661012e336c7d640218a3617040424011803a3dea007c011001a011c0078f9903aa008427b842c80433e6403485250a3a086403a400f801e128c006800f008e004403185730042145c10c82450c3601ac166812d006e0fd418c81c700ce011402581d280d7003402380630ae6091411b402185920082031c0470a360034031857b0ae61454181801105ea13d403480eb05f600a47d64069846e04b4244406787ea3e54223804b876e1342010c2450a46026c04f807480230034023800f0042004427b8e6d0ae6019c1d24011801e0084023800d00963e6411b80110912019e08c81048097003c010800d008e01a403e8349048a0b2411b818d0802019c0a8818b009610e2033c00d008e01a4010807d069209140078237031a1004104807f059a0344164833d095e0d442b0806304d612b405782cf0212046401b82eb076e0dcc1b88067014217fc312870b0d3a1b3406987191ca207d477840698ac2018c006800f004209ac02384ad0592048c25184af00d21a5c0ce819b0a6e042415782a700d6084434c8fad0bfe02743128d710e161c241f286cd18c2100c35d85de80d700a416e8fac80d3003400780210592011c25184cb059a12bc29381230ac2018c1358449068a0d2c19c8fc7031a153412d8277000a0f041af8fad0bfe189438586e10b8e0eb2010c063001a011c00781b9053e0a44034861909ee3b4c73685731f760e94108821905ea134c0ea848300be03b40a585fb0042081c2658101128a2f1c58a86091a062772034c2c900c6011c0078069095a120c02f82cd00f2345c0358c89045901e62518207099630046288b15000e060c4104069801a0b2402380691a2e0d241228c89013501a62b0800d04d6018c148800f00d2120c02f84a3095e081c2658c0118c62c544a28183052501a6256800e80c7014c023c00f008e003400184ad195201b40ac82c908de09ac7c28197024601fc0818581059a144c0684047808e003c0068003095a22741358953127a042c257896100c6001c3524063800624f403183c50579018e0c28a5e808f003c0068003095a011c135856312a60784031837f0d49018e2b181e1154a2b3c56a84b901c61252023c6151cd612bc12140118a3a13ec045400f801a09ac00680dd0022018c06e801109ee003c0068ed31cda086417a80688023011c007800d01ba0994008801f006a13f4108824509ea00a40758fac8023003c00880f901ba003c0238237025a12241328083191202642e5800f01ba099404b80470022136c09c807900f5025e04b822a8133003c06e800d008e08dc096848904ca0b2404182190d3101e603c810d0b4e026204bc1fb0b6e196a041c02900ca3eb203dcaef03062e2a023c00f01ba003416482fb1dfe09140234069899e01a203ac5f509f6025a023c083046e0b3409680370a6e0bdc0238f950646149a023c36b0a4d)))) (q (q (q (ReplayFast.packedGroup 6 0x21c00240a79912029c0278009005a022410b865d0bee281c0724089805a08746f080891c99029e015804f03dd00ae05380ad0a320bfc17d8009010e00ac64440438926223a018c497016630ec5d4804316c500ae1a3833107ee00cc015803102a637a475e8c330be602bc07b81190e82080405c80b68177002c05985cf0d0e16dc1c28b628173105c1db88ad0992149a05bcea70bd502ce60a8c4f0a6630c2057c1531d9102b60538033005600c4027826f04d601442878dbc814f32240a9803108de00240968d8b010e013c5c080a11b7a197413584ed0aba31b418584b3014e17fc00585cb0b9e02ac3d68c1f179e1c7c15186f10a6a240a055c5b70b6a2592053c04f014236f413580a392da16744b740a1806600ac018850e813f0b1412b409b827204dc02c8c7e8133000418f8cca812f00044844095926a223440f895900da253a047c57b041a02946c5408b849609da036c1e500d902162bd83d705f6067c051867c80e71854654889d00e60362041c00106cd01f64a9893d097201f44438085011620640418ccc811702144a98961127a12e4690871f0e421c343728ec11242022c4ae8e8112c6128424089490996330411d83eb182e240415186368117348438f870d0c1208c44b185870c4902164a9893d08960ba4497407d92a624f403e808381f61baa03ec96112a624f425c84af12423b0422584ad125d01ee25c871b066d007e00f8fda80f32ed45db800b045501de24284ca80e3003c797406f8c222c6200ac4f9002901b622c817a80d7242472e88f480d30864108803680cf019c4c185af1429019e20386d30d9a1a04376806703122af42d786230166224a033c8a9132226dc50f4011802210a451484591461018e50b8a1902e62852030c0611bbe15ec27d84f91e520d5a030cf2509f2377a02fc00105c5014e02f857b001e014c3468e2680bf07e47128f3d04a202442e2826c80a707e42a18254809700040a3400f895e07e412784a90096014c00740558d6e0d5a029c4a9009615ec04881f91b160bd402e8e0706d20724060821c809706a412a4045822606840fa869f091d00f617d806509f2081477f82031ade03141e684af072a0154585401b889612e41f383371a7a1c7439086cd0dca05ac727401993c2000415a8908802310a4422400f849a087a006ccb51922088a001c2cb03622a8a000c003001a0044000800f003600b4135875c801f0044000800d20063bfc01f4001807a004400680c9018e02fc00d802d1d06000430d8159036e003c16780451ba63ab4251801904d60874797401988e2400c063802b003600b409e804708de20dc221819909420cf4198865d005100060068011003600b400c826b1be2087400084a700950006008800d003600b4135821d03b637c480182c9000212bc025c0290f19000634d80010f1a0534312870b04a6392a00cc00d0022400c00c84a7007d006600680110032012c00090030d3600fc2508e870786014c3bb8e6919b21b8c56387e480a71fcc3fe404ba00612ac01f40478056006c09e80c90ba6023404787ab0f9a08ac3b98760808b031c1d0403d807a000e008800d1ce6000c3978764807b003400c803c807f1ed409585a10fed00f63b4872b05761e3200cc0530023000c3bf800d80320044006803d09ee07b46ca403d802200340ee803d001a0064008827b198a1024190889d015a36544fd861b041e0cd4296803702ce085432582cd0592349c7d384b3089200fc2638526807f000c01f800718c500fe0e18a40807b003400c801104f633142048321113a02b46ca861b0006357c7e883250bea3c5c254855b0b62158440c8963086a336a00cc00d003200446ca80ad042601d40f64019803200440068d95079e0ef200cc0110c36003413d80031b2a02b46628ca903ba04242c085630292337409682b30032162c01e8f7318f60a840f582df0a120b942e584af007e3c041a9866f06b100fe22484a3008a00fc497403d8866109425783cb0281006630d83ed18f60062008c011001a09ec6ca80ad198a011c08d803d0aea09ac3878070807b00340568011198a011c08d85411b2a186401e82130ae612241fe8d8b06363a5418882ad00dd00f6001800d002222746628109008e05dc01e4047801a33146ca801104f603bc02382c1079d011e008800d04f6331407782331b2a0024023811f01820c6c025857309120c446c586b88097004430c800d04f633140778233008e068c44e813100be03040848003095204bc2b0853f0bf602ec1f282950da224ba023c011001a09ec66280ef04661864023837d0269011e0068cc50212004444e8003007a003413d8011198a03bc11986190a0204d2008c061008e001c0068011198e365413d8cc5023e06bc30a85fd0212016409880030e1e24bc02f804a80c300340088cc71b2a09ec662811f035e17bc030806304260b24257806c80c300340088d95198a04240238cc704f6047c0d785fd000e04c430a805f000624bc025c6250e161b3402540478022003466381311b2a09ec662811f035e185402f810900b2000c023870f09520c3a02fc4a900bd011e0068011095e331c6ca827b198a047c0d78615095201aa008c061000e011c00680670022086c034826f0af61c3c019811b059a0f7c2f3817f0b62112466d406d8d262692034c00d00ce) (ReplayFast.packedGroup 6 0x20fc2bd81db13a20bfc30280430c4a0f0c38886e500c501b602b84490251018e24f886109bd015e23b847308ea018a029c47308ea11dc0318477089217fc2d380530c4a1c24630806d0106021402b89a3109e3bfc439408588c211dc2558848810701b417f84490bfe014c312870918c2169c23084771b1615cc40989a309562132036c05f0b4e11dc255884a80a711dc2b48073103100ee2be8c6e800b1274002857b1eae00ba002c0830076001469184628077014c002803b09860f6c2bd8fae807713141f0856f098a1064073803a800b0214029857b1e7a0f6c002803b00d9021606480c709a9020e2bd8f3c80f313ec2914075803201d2036c0c90ba5014e27c820509f2014c2bd8f3d1bbe1274213405389f216646ea85e11b8a096c6b4849d00a5019e6f98125196a00045b884050c8d0066033896f04d600641bb896280cf00642d28962803305a4020862100ce00642bd844c80cf256c0b4806700821884226406782d20104000862116e215ec2028e570532086c387810911be047c0908089126e01b44a885af044d018602d802f00c2018c15c895a80c7000455e886e80c3016c03082b5005e205a030c061005e23aa030c02f102e016c017862b0c6232a42f985ef089211d449d8299125a042472786cb0daa0b544a3806112a616944ac826b09460c92030c4cd1bde23542d7891e80bb000455e405b805e000447f80090c56184c00088fb00b60024318844908ea00040b688f8809b000448340098012000404b802985c6020a008c4ff0002185c190839b0ab6337c14b400980ba00042668b710012063c17d84f31b16004413780848023017400084cd16e20024031802f031e008c10d82130726004427982fb1b16016c04481e5014e3bfc014808d09720244564402985f6362c77f85cb000a009403c870502ea08ac582400980ba00042668b710012101400087268013017414c80630126002410980a7000213345b883fb0136086c0148087000a016c017802500c2019c33285d1009a093c39b800b1211013602e8093000a002410980a700b6009414c821b009a047c114404d80ba018c04980050052002404382990426029c02d802f099a086c0008b7107f6026c03080670cca1744052804d09f2108c1c7890280cf0a6400084cd16e20fec04d80090426086c13783b908620b4408f83d302ba0132030c109000200445b880c30772047c07b81e3011212c40f2900700ce0bb403040a78002029c6a08298814f00045b885f70502122428e40a580022dc41fd809b0012086c00284bb05320424052811f01ea016c000802f002213340bc8af5014e0bb403340a780021c1448440a58012084c00284890d0a0ff204dc00904261184294409380c6000402d802f1a62023425c809308a612b404481e513b9024e046800100220004049816d1469024e000816d1451023600088fa80c7017400084cd00b600bc653862b0c6200e45c085f30bde112414c8def011a377c176833f1e8a16c403180930b5e2612049c01b0b5e260a046c1090002026c6fb88fa80bb010402d80010c5618c401c8b810bde02341358f2f1bbe01741a38dbd0276058c39c408d8c6211245c08039194e024c02d8001013605b404689d8813728545138a2501522882046c001011a23ea049c2fb0a3a17bc3158040812305940058c92811b116425c86091d7e01ac36681711c6d01ae3ed8ebe80b70004406404d98fe32d464780f7013500be017801918de2082017c019095200040a3802f0106129c2668695031100be30f807500330064234802f008300041c8806a805f00640008467005e0a6414e8281191206040ef815e805f006423384a9005e32246438421008100be234846700020a5c63f80090be617dc13f83ab1c9a0c6402d804d06ba0f6c1ea85c10d4900660178c6f000202341c88018811b31bc0178001121212a400081471202129c26688f70b5e2322017c4a518de0ae42548945011224dc6cc84bd005d022604482b9111d0226000887e80eb0004766407385fe1c1202ac0010b9d01462bc862b0bde0812023c0010721010e6448ddf10ee0b9402a403181563542015cfbf00e500a600481f70052000411a402999ba00260118029170200ac46f826b001100ae0118029170237141c340099702008c0148dc51f59001600280090056024404682611c7d00ae0028525068e0bfc181833106860bb40048005004600a46e28b81081e147c56f802b0bee14dc780855d12d203d407e8f3302a60a6c68b80510392031408680430b9a00c45cf402b8a3e2b7c189807504710026002874f1e5e0cc418183470aba002429b81530c7d0026002802300522e043c640058012013c0028047011200140158009010e013c5c08537074a0ee4387851d040a1e740fc834306620d1c1378cef03ce0e9c04986a105ae0292049c0cf083207a400587670d223122044c0050056013c04485370a3a0d0c2f34089800a00240278047817e33bc1358088800b0024043804f17023224237807f014e0d0c19882fb05fe001406490030112174410b80471bd205641674047812602347268f890bf217cc22180811c82011c0568782800b029c28c82f505f600ac2448069000a07e42ca89a4815b2dec00080ba8063072402180b30062139c1c28a670b662992002c0a7005612240fc85190012)) (q (ReplayFast.packedGroup 6 0x26201bc06509561184006852b093e00d401b811d07da129413c84ad000201fc0ab8ca103160d642f28e3501920ec416881ad0d66021203fc4ab00ca1184252843f076209ac71a406587da12ac230800d0a56127c01a803700020d5403f8081087e110c2f986b3024e17aa01bc6cf088a28bc1bc83551d7a031404040358956127c01a826b00c900d601a803680cb00341f682791896022c00080e100ca11041544065801a0fb462581bb00c9022e0169003012901960068cd10a5604741f68c4b094a09e425684610956000403280bd050e3ffc243824901c20a2c5008319038e160407440378a0e024a006c177001a0bcc17f83ed04f212b423084ab093e102c01b802d012900de04b8fff0492033401b8153032a3e840454097844607f4049c2490125021601b84bf1fc900361798461012e069c006840b07da09e425684ab00020a1c7ff8dc305860b441238f93006d00362308097034e0bfc1f68279095a0004205849f010a3af4650800d05a1021624f84a508c2069c1f68279095a000426880c919fe005c1118ebb0109025e23083310162025c19882ff07da09e417980010136027463d861304d6028c1718570813b0fb413c866c813700b41688de10445025e19784ab0b82025c158878c812f000425584ad012e0b4417983ed04f212fc04d834d006e054c083809f1ffd026e25583ed04f212b41238ffe812f0cc42308f9a812b088c14340938b2a0f242cc408b86620d1c61940859e3a324203dc2f103e50086318857f0042013203ac08b1c4e09da010c02109ae17543188de50afa01ce2d2807c804318c42be85d5004216944a9406f8b4e2482029c053000201bc228876680df0004029876b11cd014e02981770139014e30f874b094a035a013ce27049a009a014c0010051013e0118819009e16b4404404f804620641358066808f011c0118819095e16ac4074047804620640278053008e008c2bf862b04d614ba029c02300ce2062027c04b1041011e02780471041013e0038023103218c42bf8066808f008c0258818807709ac02640319042008c02f8818804700c401d80228063008c002804d0b52202431080408047011c2be8023008e18ac2f78dee804700c42ea88170e92008c224804700ea204c08a805300f6206c40e85b11b160cb47754031808e013440b802300a23cd4409402380e620440238817004601345b78579102618a41f3844b0bde1f4428e86cd1bd9008e023802300de175440b874900e6204403a88130896045440d4023902e01cc40880751026112c2ea804700de15f420d82fb0046063c01885cb0972350c629804f0c8633ba03ac265008d01ce01c80479042011c0398621101216bc255880e80e7208403988210d5e01d477f8813063a15aa03ac821102e103c3a587290e4a01d41bf8eff05f6206c38286030c4a1c44372870918c23b844e589a3097207442df85bd14de137a03ac82100e7203c02386210d29019e2d2804c80a3013400dc579089200e4028801b0caa085c31585ef0a3a0bb419f85e70b6205cc48c85af119d006e44e84811be2019c24084490c1a00e46f885790fa2006c0398811056a23e2039c6cd07ce3afc74f880d05da09d42088dde803712e42bc88e11016239400d83e70b6232bc2464067920623bc15a881a809b010c0428001120e010c479804d00ce0ad440f8479093e17cc2558072809b019c026849f129d013648a8067009a12b4446404d809a256400081cb120d019e0218067010901ce12187cf0dfe053c4b54067809a24d402188f312b2000448382750c16019c6ff8471046215f44a1896712c20f9c25c84ef0de5019e0008907009a24d402188f312b2207c0888eed128609944b085ab124a128425780948087010c4b7804d12b232a44a1806702ee120449a862d0be612d414c4067808625bc6548943113a259c3068001120e01344ac881f00e6114c49a84ad0b122232021c00100ce0a34021406780ce250c026895908a2187c25c878900ea051c40f89610b36084c10d850f05ea1c1463140678c3e0a3402689590f1201d440f817703ba24d417189610b36316c10983fb0436143c27d831905ea0bac382835f19461bfc1b6894e80870b8c4b0859b18b6019c021409180023802030d0090df100260048060811f0154509408d84f612ea044c21b0e1d021e0ba8502810711840ff404d89521e24446804d103e020c2388da9153211fc4a189070bde129449a84a7093a24944a781c5097a0e7c1388915068216844b540838106021602a896e8107129c492808312de16bc46e862100be2582041c04d103e11f424e894f02ee24d444684711b522a640f889430c3a241c2f984bd04b60a641cf811712290136026807582d2010c4b7404d809a0ad4479858f00e732a44a183e7089e050c307808300ea253c16a8e510db60424039829904e617b2041c3e70d961b5420e84b912b231bc253857d0e5901d665489431cde128c446407380e617a403a894302860b5425e86d700d61b344798e4f113a042414c89670be613bc315857d12c101d66548073857225ba038c0011e1501b627c80710946023a031c01300e9015e6ff806080a716d403d4007800e11d423b8820800f11dc0298007008700042ee400788ee010c0038073095a051c40c40438002017c02b847308c211dc224806d10c6) (ReplayFast.packedGroup 6 0x14746c58037191a12b4001801900aa00e403b8c43008e308a003c0090ac2007c011851d0bea001c206402385fe002200fc009095a008c00f8f8d03b5008e3568008802f016c00ac00907fe0144135805c802300240bb80168013002402f801100750026008804d04d6005400485ad0055005600a84af009500560268011807e1694004859d0032018c0178025002200a425784f9002a3b4401e820906be00c40198045004500be2d3802e8023085c27c8edb002213c2032c04d00c716a4015400d99a212ac006805f805e01762d7802a808f0d84023405b80ce002202ac48506f5004e24d801280a706ac0094015a0060052028c023095600ba004c00912c5011e004808a80830024352403f80121fca01cc009158500ce004888e8063002448b402f8012249a015c00911bd00a600488f48047002449b401d801209ac7d64019801225b200bc0090031004617b8078801700cc0448666800736f427e849f0005002630f8001002e0024005801d008600a4018801100ba008c01784a5057215cc47d843b093a240c00985b71e25004600b801d0086002c00480110c3a0702014c01d00160024008805f005218744a9401d8016005c02f801d005201fc4a9401d8016005c040800500b9002e00b800b003a0134040857b00550076005801d0063005c2cd8213043600045b885610e0a0bd4287802b80b6008a00ec4d7003a002400885a90252234200ec00900a5002e02f8017002200044808009127a12e42288c630062002a004c0170002004402f801d0012240401580318ea212bc250888700261a340e5890e8057002402f80110cbd002600480170002166c1098235003a00440158081016900ae00580010046024415c845d120616ec66d40098002005c008861f005605a415c88c9001215ec018402b89f2000400b859b042600445b883fb0436011c040850f00f61bfa00ec01700220074015805d11aa0204018c5a9008500ae253800500221bfa00ec011002e000402f802912a6129c254807f093a191c2e080270e75004600b800100be1884014877f003a0214018846f0632004401c8953094e00ac2e081a704b609f41334011802e1884018826b0ac2002c0088fdc8073005c310805f005205dc4978457006209ac021877f010a3b744af83a300dd00c600b862100be00c4135807c8063005c3108029094e01fc1214017807200c415b861f002e023c00085a70d0d00e601882b7094e12ac30f8017011e02642f18eff1df6010200bc017037200e40258098807300c415b800104d6231c2d786868063026400b80010c3e2384018826b009a169c2ce88f7120a00f425384ab09420d7c217803f002629d41ce4031802e06e400088c90b5216bc02a804b11ed005e000803110fe00c40008099002e0154135806d065500c615b8031007202642d3805504d601b41444039800212bc3434037893e004a015c46f0bb500962508013804a32a4012802d0026009401a8047127200940108475089201a4028892b07d2050c31b4013804a00d40158013101500ae0128035000200ac012802108ea00d401b80390026218201cc60b004a00842248039125a21a40a1806a80730194776804e804b254400082e3004a252447e8063057223a40118621196e0204323402b80262102012c02512a200ac03188e8804b008423a847b006a11b401240378026217a012c883004a013a015c039006e01c40158021006a11d419285f304fa39ac323407180e209ac2d28042806f00dc4a8407180722522028cf1b128d00e6310803712a2014401c841b157500e601c857d18de12c2028c03700362542025c57b0a1a0f5c10282fb031e13e467d8682806f00dc038804b0002051c47e877911a6252415c859b0436084c2d18023129a028406d403780e21bfc2e0807100a2084c10d87910c3e00da02dc2b900b501c63108001028e2522025c04b129201c413e808680e30b2434688fd0b36084c3108de111a60ae465a80230e8201c42d7891c810f166c310821303ad009649c8947004a24aa028c6d901fe16b44ce4025821e0dd2003c013000d006e2bc8dff1be200842bc85d517020cec11d80930106195420a8b71011200cc04684f3009e009402b805b0036014404381e50a6224fa049c013009d023667483331e89006e00d8880811729944d4823f146d02165fc84f1041e143a041c655006a322203fc07f000209ac7ab849d03c617ac346842a810315ec000801d16e2022472b407f895e155a038c36f0079007600e80a080d3000447e406580262152031c0010d5501060008a08807f01c44724031856e21f200cc019006100de2bd83b90142002415c804e806b1204010401380260ad415c80190042112401a8475195223940b688e6806b004c15a82b9003223ac016c47b0041004e0098021002605a402d8627000215f4735804d0b4a240200bc4af0ee1004e0b48040801b32a4009800d0081004e0008b71005a083c00982f30b72005a016c01306020bcc0008b7109b200045b8801305e616e4006802d007d004e01b800d0002020c252846109563224010826b04d200d42c08013008100fe2308133011a0a5a01bc4ab0b82000400680830a561294230802104d609a4031858119da00d61f18358801b00dc18c83ed09561184006852b006a0474625802104d6028c01f85c100d2))) (q (q (ReplayFast.packedGroup 3 0x32a4004800500a601dc0064005996a047c13e8c7f00120b1c6488005004e31fa005c003004211d401a8009003639ac2bf826f04d617cc2f78655064a003c00582cb00c206a2005c0030afe19545b8826b001639ac2f9802108ea00d400d832519fe3a4465480090bd6020c2f8804f082a347c009800d800e0122002c0031bc212242be8004801300b40014007897a12dc49d40059b1605140d44003802a002425580031f760102001c0050012005c001826b0b9601d431e40058006005c00480050c7a096c39b400580060024255801c8007005c032857b00ca005c0048011000e0bfc00484ab0cf60be4002800d0a4a) (ReplayFast.packedGroup 2 0x8ec01a8415001600142f5804f001e020c024400f8006002c44e823b195200d420a80050bd6013c010835100910036001889d19521f2a002c00304fa008423a8035196a31fc02c80050aa60b1c3278c89009e227465480090eaa009c06286430d6a15f4194804900ae0e3c3e54005800600d463f8c89009e)) (q (ReplayFast.packedGroup 1 0x15f40048072800b000c6548009001e001c005889d047600d420a800519fe17442f5804f0c56015c04185f1001a347c0098fd3071d003e0018ca9113a) (ReplayFast.packedGroup 0 0x18001006a024a000c0010006002c0218ca9000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26642 : (runProg 6 (evenMask 217) (s26642,get4 s26642 0) p26642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h54 h63 h64 h80 h84 h94 h96 h100 h110 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u46 := (R u110 Z2348 110)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u95 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96) u128 128)
  have u87 := (R u95 (R u88 (R u71 Z1163 71) 88) 95)
  have u31 := (R u95 Z1553 95)
  have good : Claims4 f s26642 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4742,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),Z5393,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7483 u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z188 u84 84),(R (R Z4912 u20 20) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u121 Z1271 121),Z5776,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u100 Z2288 100),Z3458⟩,⟨⟨(R u65 Z428 65),(R (R Z5096 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u100 Z1753 100),(R Z6790 u80 80),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u121 Z2547 121),Z3835⟩,⟨⟨(R u28 Z562 28),Z5211,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1925,(R Z7076 u80 80),Z1925,Z1925⟩,(R Z2714 u84 84),(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4766 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),Z5464,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2216,Z7682,Z2216,Z2216⟩,(R u28 Z3080 28)⟩,⟨⟨Z292,Z4944,Z292,Z292⟩,⟨(R u28 Z1343 28),Z5802,(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R u126 (R u110 Z2382 110) 126),Z3570⟩,⟨⟨Z476,(R (R Z5142 u20 20) u84 84),Z476,Z476⟩,⟨(R u100 Z1799 100),(R Z6886 u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2610 u122 122),Z3885⟩,⟨⟨Z609,Z5262,Z609,Z609⟩,⟨(R u7 Z1990 7),Z7164,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u54 Z2780 54) 62),Z4292⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4805,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,Z5575,Z1038,Z1038⟩,⟨Z2238,Z7838,Z2238,Z2238⟩,Z3321⟩,⟨⟨(R u71 Z319 71),Z5051,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5838,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,Z2428,Z3689⟩,⟨⟨Z493,(R (R Z5161 u20 20) u84 84),Z493,Z493⟩,⟨(R u100 Z1856 100),Z6925,(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2647,Z4032⟩,⟨⟨Z663,Z5288,Z663,Z663⟩,⟨Z2024,Z7281,Z2024,Z2024⟩,Z2848,Z4564⟩⟩,⟨⟨⟨Z88,Z4869,Z88,Z88⟩,⟨(R (R Z1127 u94 94) u118 118),Z5744,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u100 Z2270 100),Z3384⟩,⟨⟨(R u71 Z361 71),(R (R Z5073 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1698 65),(R Z6716 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2477 u46 46) u64 64),Z3735⟩,⟨⟨Z541,(R (R Z5180 u20 20) u84 84),Z541,Z541⟩,⟨Z1879,Z7035,Z1879,Z1879⟩,Z2666,Z4116⟩,⟨⟨(R u71 Z749 71),Z5325,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2076,Z7381,Z2076,Z2076⟩,(R u88 Z2911 88),Z4624⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4751 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,Z5401,Z864,Z864⟩,⟨(R u110 Z2175 110),Z7561,(R u110 Z2175 110),(R u110 Z2175 110)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4916 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1280 121),Z5783,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2316 u46 46) u61 61),Z3493⟩,⟨⟨Z440,(R (R Z5100 u20 20) u84 84),Z440,Z440⟩,⟨Z1763,Z6811,Z1763,Z1763⟩,Z2556,Z3858⟩,⟨⟨(R u28 Z566 28),Z5215,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u54 Z1936 54),(R Z7080 u80 80),(R u54 Z1936 54),(R u54 Z1936 54)⟩,Z2735,(R (R Z4180 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4775,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u20 20),Z5471,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2223,Z7816,Z2223,Z2223⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨Z297,Z4964,Z297,Z297⟩,⟨Z1381,Z5812,Z1381,Z1381⟩,(R u126 (R u110 Z2390 110) 126),Z3620⟩,⟨⟨Z480,(R (R Z5148 u20 20) u84 84),Z480,Z480⟩,⟨Z1817,Z6893,Z1817,Z1817⟩,Z2614,(R (R Z3979 u20 20) u84 84)⟩,⟨⟨Z631,Z5266,Z631,Z631⟩,⟨(R u7 Z1996 7),Z7172,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u54 Z2787 54) 62),Z4306⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4850,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1056,Z5713,Z1056,Z1056⟩,⟨Z2242,Z7844,Z2242,Z2242⟩,Z3337⟩,⟨⟨(R u71 Z326 71),(R (R Z5058 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u96 (R u95 Z1580 95) 96),Z5847,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,Z2440,Z3696⟩,⟨⟨Z515,(R (R Z5166 u20 20) u84 84),Z515,Z515⟩,⟨(R u100 Z1860 100),(R Z6933 u80 80),(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2652,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5295,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z2053 u36 36),Z7288,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2863,Z4576⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4876,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u96 (R u88 Z1222 88) 96),Z5753,(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,Z2274,Z3390⟩,⟨⟨(R u71 Z367 71),(R (R Z5080 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1704 65),Z6734,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u110 Z2491 110),Z3756⟩,⟨⟨Z546,(R (R Z5185 u20 20) u84 84),Z546,Z546⟩,⟨Z1897,Z7050,Z1897,Z1897⟩,Z2677,(R (R Z4128 u20 20) u84 84)⟩,⟨⟨(R Z779 u32 32),Z5369,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u57 Z2089 57),Z7396,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2939 57),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4758 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z5412,Z897,Z897⟩,⟨Z2194,Z7622,Z2194,Z2194⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4921,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z1302 28),Z5791,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u110 Z2330 110),Z3503⟩,⟨⟨Z456,(R (R Z5110 u20 20) u84 84),Z456,Z456⟩,⟨(R Z1789 u36 36),Z6868,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2576,Z3863⟩,⟨⟨Z587,Z5220,Z587,Z587⟩,⟨Z1957,Z7088,Z1957,Z1957⟩,Z2764,Z4232⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4791,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,Z5492,Z943,Z943⟩,⟨Z2228,Z7825,Z2228,Z2228⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 Z306 7),Z5019,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1387,Z5821,Z1387,Z1387⟩,(R u110 Z2396 110),Z3644⟩,⟨⟨Z485,(R (R Z5152 u20 20) u84 84),Z485,Z485⟩,⟨(R u100 Z1848 100),Z6897,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2623,Z3990⟩,⟨⟨Z647,Z5273,Z647,Z647⟩,⟨(R u71 Z2012 71),(R Z7198 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2825,Z4408⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4857,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1072 u87 87),Z5726,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2248,Z7849,Z2248,Z2248⟩,Z3355⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5064 u20 20) u84 84),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R u95 (R Z1605 u87 87) 95) u127 127),Z5857,(R (R u95 (R Z1605 u87 87) 95) u127 127),(R (R u95 (R Z1605 u87 87) 95) u127 127)⟩,(R Z2451 u127 127),Z3713⟩,⟨⟨Z522,(R (R Z5170 u20 20) u84 84),Z522,Z522⟩,⟨(R u100 Z1864 100),(R Z6942 u80 80),(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2658,Z4068⟩,⟨⟨(R u7 Z714 7),Z5303,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z2061 100),(R Z7293 u80 80),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R (R Z2876 u87 87) u127 127),Z4594⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4892,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u88 (R (R Z1231 u84 84) u87 87) 88),Z5758,(R u88 (R (R Z1231 u84 84) u87 87) 88),(R u88 (R (R Z1231 u84 84) u87 87) 88)⟩,Z2278,Z3427⟩,⟨⟨(R u1 Z392 1),(R (R Z5084 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u100 Z1739 100),(R Z6749 u80 80),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u57 Z2518 57),Z3762⟩,⟨⟨(R u28 Z552 28),Z5194,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1908,Z7061,Z1908,Z1908⟩,Z2694,(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),Z5378,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2119 121),(R Z7470 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2956 121),Z4687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4762 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,Z5457,Z909,Z909⟩,⟨Z2207,Z7628,Z2207,Z2207⟩,(R u121 Z3059 121)⟩,⟨⟨Z269,Z4930,Z269,Z269⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5796,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2339,Z3519⟩,⟨⟨Z467,(R (R Z5138 u20 20) u84 84),Z467,Z467⟩,⟨(R u100 Z1793 100),Z6881,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2596,Z3880⟩,⟨⟨(R Z596 u92 92),Z5258,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u7 Z1981 7),Z7149,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2770 u118 118) u125 125),Z4256⟩⟩,⟨⟨⟨Z35,Z4796,Z35,Z35⟩,⟨(R Z967 u84 84),Z5549,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2234,Z7831,Z2234,Z2234⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z315 7),Z5038,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z1404 28),Z5826,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u63 Z2407 63),Z3651⟩,⟨⟨Z489,(R (R Z5157 u20 20) u84 84),Z489,Z489⟩,⟨(R u100 Z1852 100),Z6915,(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2642,Z4020⟩,⟨⟨Z652,Z5281,Z652,Z652⟩,⟨(R u71 Z2019 71),Z7224,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u63 Z2834 63),Z4554⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4862,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,Z5735,Z1076,Z1076⟩,Z2255,Z3375⟩,⟨⟨(R u7 Z338 7),(R (R Z5068 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1689 65),Z5866,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2459,Z3719⟩,⟨⟨Z529,(R (R Z5175 u20 20) u84 84),Z529,Z529⟩,⟨(R u100 Z1868 100),Z7020,(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z2662,Z4092⟩,⟨⟨(R u71 Z742 71),Z5318,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z2069 100),(R Z7301 u80 80),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u54 Z2881 54),Z4604⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4901,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u57 Z1248 57),Z5768,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2284,Z3445⟩,⟨⟨(R u65 Z421 65),(R (R Z5092 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1746,Z6762,Z1746,Z1746⟩,(R u121 Z2538 121),Z3799⟩,⟨⟨(R u28 Z556 28),Z5201,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1921,(R Z7068 u80 80),Z1921,Z1921⟩,Z2703,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨(R u65 Z843 65),Z5383,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2126 121),(R Z7476 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2963 121),Z4714⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4745,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),Z5395,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7484 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z3021 57)⟩,⟨⟨Z194,(R (R Z4913 u20 20) u84 84),Z194,Z194⟩,⟨(R u121 Z1276 121),Z5777,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2291,Z3469⟩,⟨⟨(R u65 Z430 65),(R (R Z5097 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u100 Z1754 100),(R Z6791 u80 80),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u121 Z2548 121),Z3837⟩,⟨⟨(R u28 Z563 28),Z5212,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u54 Z1927 54),(R Z7077 u80 80),(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z2719,(R (R Z4172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4768,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z914 u84 84),Z5466,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2217,Z7685,Z2217,Z2217⟩,(R u28 Z3091 28)⟩,⟨⟨Z294,Z4946,Z294,Z294⟩,⟨(R u28 Z1349 28),Z5803,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u126 (R u110 Z2384 110) 126),Z3591⟩,⟨⟨Z477,(R (R Z5144 u20 20) u84 84),Z477,Z477⟩,⟨Z1802,Z6887,Z1802,Z1802⟩,(R (R Z2611 u118 118) u122 122),Z3974⟩,⟨⟨Z615,Z5263,Z615,Z615⟩,⟨(R u7 Z1992 7),Z7167,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u54 Z2781 54) 62),Z4296⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4806,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,Z5584,Z1046,Z1046⟩,⟨Z2239,Z7840,Z2239,Z2239⟩,Z3322⟩,⟨⟨(R u71 Z320 71),Z5052,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u95 Z1484 95),Z5839,(R u95 Z1484 95),(R u95 Z1484 95)⟩,Z2432,Z3690⟩,⟨⟨Z503,(R (R Z5162 u20 20) u84 84),Z503,Z503⟩,⟨(R u100 Z1857 100),Z6926,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2648,Z4036⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5289,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z2030,Z7284,Z2030,Z2030⟩,Z2852,Z4568⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4870,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),Z5747,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2271,Z3385⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R Z5077 u20 20) u84 84),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u65 Z1700 65),Z6731,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2480 u46 46) u64 64),Z3737⟩,⟨⟨Z543,(R (R Z5181 u20 20) u84 84),Z543,Z543⟩,⟨Z1893,Z7036,Z1893,Z1893⟩,Z2667,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z5334,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z2080,Z7389,Z2080,Z2080⟩,(R u88 Z2914 88),Z4628⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4752 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,Z5404,Z882,Z882⟩,⟨(R u110 Z2180 110),Z7612,(R u110 Z2180 110),(R u110 Z2180 110)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4917 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1282,Z5784,Z1282,Z1282⟩,(R (R Z2318 u46 46) u61 61),Z3495⟩,⟨⟨Z450,(R (R Z5104 u20 20) u84 84),Z450,Z450⟩,⟨Z1765,Z6815,Z1765,Z1765⟩,Z2560,Z3859⟩,⟨⟨Z574,Z5216,Z574,Z574⟩,⟨Z1937,(R Z7081 u80 80),Z1937,Z1937⟩,Z2757,(R (R Z4182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4777,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),Z5476,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2224,Z7821,Z2224,Z2224⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨Z298,Z5013,Z298,Z298⟩,⟨(R u95 Z1384 95),Z5817,(R u95 Z1384 95),(R u95 Z1384 95)⟩,(R u126 (R u110 Z2391 110) 126),Z3632⟩,⟨⟨Z481,(R (R Z5149 u20 20) u84 84),Z481,Z481⟩,⟨(R u100 Z1845 100),Z6894,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2616,(R (R Z3980 u20 20) u84 84)⟩,⟨⟨Z635,Z5268,Z635,Z635⟩,⟨(R u7 Z1997 7),Z7186,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u54 Z2789 54) 62),Z4308⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4853,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1058,Z5714,Z1058,Z1058⟩,⟨Z2243,Z7846,Z2243,Z2243⟩,Z3351⟩,⟨⟨(R u71 Z327 71),(R (R Z5059 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u96 (R u95 Z1582 95) 96),Z5848,(R u96 (R u95 Z1582 95) 96),(R u96 (R u95 Z1582 95) 96)⟩,(R Z2448 u127 127),Z3707⟩,⟨⟨Z517,(R (R Z5167 u20 20) u84 84),Z517,Z517⟩,⟨(R u100 Z1861 100),(R Z6934 u80 80),(R u100 Z1861 100),(R u100 Z1861 100)⟩,Z2655,Z4058⟩,⟨⟨Z705,Z5299,Z705,Z705⟩,⟨(R Z2055 u36 36),Z7290,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R (R Z2873 u87 87) u127 127),Z4580⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4883,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u96 (R u88 Z1223 88) 96),Z5754,(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,Z2275,Z3413⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R (R Z5081 u20 20) u84 84),(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨Z1706,Z6744,Z1706,Z1706⟩,(R (R Z2505 u80 80) u128 128),Z3758⟩,⟨⟨Z547,(R (R Z5187 u20 20) u84 84),Z547,Z547⟩,⟨Z1898,Z7054,Z1898,Z1898⟩,(R (R Z2689 u20 20) u36 36),(R (R Z4130 u20 20) u84 84)⟩,⟨⟨Z780,Z5370,Z780,Z780⟩,⟨(R u57 Z2095 57),(R Z7421 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2947 57),Z4680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4759 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z899,Z5415,Z899,Z899⟩,⟨Z2196,Z7624,Z2196,Z2196⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4922,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5792,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2332,Z3505⟩,⟨⟨Z459,(R (R Z5111 u20 20) u84 84),Z459,Z459⟩,⟨(R Z1790 u36 36),Z6875,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R Z2584 u58 58),Z3866⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z5229,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u110 Z1968 110),Z7094,(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R (R Z2766 u118 118) u125 125),Z4236⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4792,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,Z5495,Z958,Z958⟩,⟨Z2230,Z7827,Z2230,Z2230⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z309 7),Z5021,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1391 u92 92),Z5823,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2401,Z3645⟩,⟨⟨Z486,(R (R Z5153 u20 20) u84 84),Z486,Z486⟩,⟨(R u100 Z1849 100),Z6898,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2632,Z3992⟩,⟨⟨Z649,Z5275,Z649,Z649⟩,⟨(R u71 Z2013 71),(R Z7199 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2826,Z4532⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1073 u87 87),Z5728,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2249,Z7850,Z2249,Z2249⟩,Z3357⟩,⟨⟨Z334,(R (R Z5065 u20 20) u84 84),Z334,Z334⟩,⟨(R u1 Z1663 1),Z5858,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2452 u127 127),Z3715⟩,⟨⟨Z523,(R (R Z5172 u20 20) u84 84),Z523,Z523⟩,⟨(R u100 Z1865 100),(R Z6943 u80 80),(R u100 Z1865 100),(R u100 Z1865 100)⟩,Z2659,Z4080⟩,⟨⟨(R u7 Z716 7),Z5307,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z2062 100),(R Z7294 u80 80),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R (R Z2877 u87 87) u127 127),Z4595⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4894,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1235,Z5759,Z1235,Z1235⟩,(R u100 Z2279 100),Z3428⟩,⟨⟨(R u1 Z398 1),(R (R Z5085 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u100 Z1740 100),Z6751,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u57 Z2521 57),Z3763⟩,⟨⟨Z553,Z5197,Z553,Z553⟩,⟨Z1909,Z7062,Z1909,Z1909⟩,(R u100 Z2695 100),(R (R Z4152 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),Z5379,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 Z2121 121),(R Z7471 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2957 121),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4763 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z910,Z5460,Z910,Z910⟩,⟨Z2210,Z7630,Z2210,Z2210⟩,(R u121 Z3060 121)⟩,⟨⟨Z270,Z4931,Z270,Z270⟩,⟨(R (R Z1339 u94 94) u122 122),Z5797,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R Z2347 u125 125),Z3521⟩,⟨⟨Z469,(R (R Z5139 u20 20) u84 84),Z469,Z469⟩,⟨(R u100 Z1794 100),Z6882,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2602,Z3881⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z5259,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u7 Z1984 7),Z7155,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2771 u125 125),Z4260⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4797,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z968 u84 84) u87 87),Z5557,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2235,Z7832,Z2235,Z2235⟩,Z3317⟩,⟨⟨(R u7 Z316 7),Z5043,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z1410 28),Z5832,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u63 Z2411 63),Z3661⟩,⟨⟨Z490,(R (R Z5158 u20 20) u84 84),Z490,Z490⟩,⟨(R u100 Z1853 100),Z6918,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2643,Z4022⟩,⟨⟨Z653,Z5282,Z653,Z653⟩,⟨(R u71 Z2021 71),Z7275,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u63 Z2836 63),Z4556⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4865,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1103 88),Z5739,(R u88 Z1103 88),(R u88 Z1103 88)⟩,Z2258,Z3376⟩,⟨⟨(R u7 Z339 7),(R (R Z5069 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1692 65),Z5869,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2463,Z3722⟩,⟨⟨Z535,(R (R Z5176 u20 20) u84 84),Z535,Z535⟩,⟨(R u100 Z1869 100),Z7025,(R u100 Z1869 100),(R u100 Z1869 100)⟩,Z2663,Z4096⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z5320,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u100 Z2073 100),(R Z7303 u80 80),(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z2884,Z4606⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4904 u20 20) u84 84),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u121 Z1265 121),Z5771,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u100 Z2285 100),Z3446⟩,⟨⟨(R u65 Z422 65),(R (R Z5093 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u100 Z1750 100),(R Z6764 u80 80),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u121 Z2541 121),Z3823⟩,⟨⟨Z557,Z5202,Z557,Z557⟩,⟨Z1922,(R Z7069 u80 80),Z1922,Z1922⟩,(R u100 Z2704 100),(R (R Z4162 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),Z5386,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2128 121),(R Z7477 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4748,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z5399,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2160 u58 58),(R Z7487 u80 80),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4914 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1277 121),Z5779,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2295,Z3471⟩,⟨⟨(R u65 Z431 65),(R (R Z5098 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1757,(R Z6792 u80 80),Z1757,Z1757⟩,(R u121 Z2550 121),Z3840⟩,⟨⟨Z564,Z5213,Z564,Z564⟩,⟨Z1928,(R Z7078 u80 80),Z1928,Z1928⟩,(R u54 Z2720 54),(R (R Z4176 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4773,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z916 u84 84),Z5468,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z2219,Z7686,Z2219,Z2219⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z295,Z4949,Z295,Z295⟩,⟨(R u95 Z1378 95),Z5805,(R u95 Z1378 95),(R u95 Z1378 95)⟩,(R u126 (R u110 Z2386 110) 126),Z3595⟩,⟨⟨Z478,(R (R Z5145 u20 20) u84 84),Z478,Z478⟩,⟨Z1805,Z6888,Z1805,Z1805⟩,(R (R Z2612 u118 118) u122 122),(R (R Z3977 u20 20) u84 84)⟩,⟨⟨Z625,Z5264,Z625,Z625⟩,⟨(R u7 Z1993 7),Z7168,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u54 Z2783 54) 62),Z4300⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4811,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1047,Z5708,Z1047,Z1047⟩,⟨Z2240,Z7842,Z2240,Z2240⟩,Z3326⟩,⟨⟨(R u71 Z322 71),Z5054,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u95 Z1487 95),Z5841,(R u95 Z1487 95),(R u95 Z1487 95)⟩,Z2434,Z3691⟩,⟨⟨Z506,(R (R Z5163 u20 20) u84 84),Z506,Z506⟩,⟨(R u100 Z1858 100),Z6928,(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z2649,Z4038⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5292,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z2044,Z7285,Z2044,Z2044⟩,Z2854,Z4570⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4873,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),Z5748,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2272,Z3386⟩,⟨⟨(R u71 Z364 71),(R (R Z5078 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1701 65),Z6732,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u110 Z2482 110),Z3739⟩,⟨⟨Z544,(R (R Z5183 u20 20) u84 84),Z544,Z544⟩,⟨Z1894,(R Z7038 u80 80),Z1894,Z1894⟩,Z2668,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z771,Z5366,Z771,Z771⟩,⟨Z2083,Z7392,Z2083,Z2083⟩,(R u88 Z2923 88),Z4660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4753 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z887 u20 20),Z5406,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2186 u122 122),Z7615,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4918 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1288,Z5786,Z1288,Z1288⟩,(R (R Z2319 u46 46) u61 61),Z3498⟩,⟨⟨Z452,(R (R Z5107 u20 20) u84 84),Z452,Z452⟩,⟨(R Z1787 u36 36),Z6817,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u54 Z2561 54),Z3860⟩,⟨⟨Z576,Z5218,Z576,Z576⟩,⟨(R u54 Z1940 54),Z7082,(R u54 Z1940 54),(R u54 Z1940 54)⟩,Z2758,(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4780,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z941 u20 20),Z5479,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2225,Z7822,Z2225,Z2225⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 Z304 7),Z5015,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u95 Z1385 95),Z5818,(R u95 Z1385 95),(R u95 Z1385 95)⟩,(R u126 (R u110 Z2393 110) 126),Z3633⟩,⟨⟨Z482,(R (R Z5150 u20 20) u84 84),Z482,Z482⟩,⟨(R u100 Z1846 100),Z6895,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2619,Z3986⟩,⟨⟨Z644,Z5270,Z644,Z644⟩,⟨(R u71 Z2007 71),(R Z7189 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u54 Z2790 54) 62),Z4350⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1067,Z5721,Z1067,Z1067⟩,⟨Z2245,Z7847,Z2245,Z2245⟩,Z3352⟩,⟨⟨(R u71 Z329 71),(R (R Z5062 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u96 (R u95 Z1585 95) 96),Z5854,(R u96 (R u95 Z1585 95) 96),(R u96 (R u95 Z1585 95) 96)⟩,Z2449,Z3708⟩,⟨⟨Z518,(R (R Z5168 u20 20) u84 84),Z518,Z518⟩,⟨(R u100 Z1862 100),(R Z6939 u80 80),(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2656,Z4060⟩,⟨⟨(R u7 Z707 7),Z5300,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z2057 100),Z7291,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R Z2874 u87 87),Z4584⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4886,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u88 Z1224 88),Z5755,(R u88 Z1224 88),(R u88 Z1224 88)⟩,(R u100 Z2276 100),Z3422⟩,⟨⟨Z387,(R (R Z5082 u20 20) u84 84),Z387,Z387⟩,⟨Z1712,Z6745,Z1712,Z1712⟩,Z2507,Z3759⟩,⟨⟨(R u28 Z549 28),(R (R Z5188 u20 20) u84 84),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1902,Z7055,Z1902,Z1902⟩,(R (R Z2691 u20 20) u36 36),(R (R Z4146 u20 20) u84 84)⟩,⟨⟨(R Z783 u32 32),Z5374,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u121 Z2112 121),(R Z7464 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4760 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z907,Z5454,Z907,Z907⟩,⟨Z2198,Z7625,Z2198,Z2198⟩,(R u121 Z3048 121)⟩,⟨⟨Z267,Z4927,Z267,Z267⟩,⟨Z1322,Z5793,Z1322,Z1322⟩,Z2334,Z3506⟩,⟨⟨Z460,(R (R Z5112 u20 20) u84 84),Z460,Z460⟩,⟨Z1791,Z6878,Z1791,Z1791⟩,Z2589,Z3868⟩,⟨⟨(R Z594 u80 80),Z5232,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R Z1973 u118 118),Z7146,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R Z2767 u118 118) u125 125),Z4240⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4793,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z5503,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2232,Z7828,Z2232,Z2232⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z312 7),Z5031,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u28 Z1397 28),Z5824,(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2402,Z3647⟩,⟨⟨Z487,(R (R Z5154 u20 20) u84 84),Z487,Z487⟩,⟨(R u100 Z1850 100),Z6899,(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2634,Z4010⟩,⟨⟨Z650,Z5278,Z650,Z650⟩,⟨(R u71 Z2016 71),(R Z7200 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 Z2827 63),Z4540⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1074,Z5729,Z1074,Z1074⟩,⟨Z2252,Z7851,Z2252,Z2252⟩,Z3359⟩,⟨⟨(R u7 Z335 7),(R (R Z5066 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u1 Z1666 1),Z5860,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2453 u127 127),Z3716⟩,⟨⟨Z525,(R (R Z5173 u20 20) u84 84),Z525,Z525⟩,⟨(R u100 Z1866 100),(R Z6944 u80 80),(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2660,Z4082⟩,⟨⟨(R u7 Z720 7),Z5308,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z2067 100),(R Z7295 u80 80),(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2878,Z4596⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4898,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u57 Z1239 57),Z5761,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u100 Z2282 100),Z3430⟩,⟨⟨(R u65 Z415 65),(R (R Z5086 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u100 Z1741 100),Z6760,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u57 Z2522 57),Z3776⟩,⟨⟨(R u28 Z554 28),Z5198,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1919,Z7064,Z1919,Z1919⟩,(R u100 Z2698 100),(R (R Z4154 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),Z5380,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2123 121),(R Z7472 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2961 121),Z4700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4764 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z911 u84 84),Z5461,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z2212,Z7631,Z2212,Z2212⟩,(R Z3069 u127 127)⟩,⟨⟨Z271,Z4933,Z271,Z271⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5799,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R u126 (R u110 Z2377 110) 126),Z3564⟩,⟨⟨Z470,(R (R Z5140 u20 20) u84 84),Z470,Z470⟩,⟨(R u100 Z1796 100),Z6884,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R (R Z2607 u118 118) u122 122),Z3882⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z5260,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u7 Z1986 7),Z7158,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u54 Z2774 54) 62),Z4274⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4803,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,Z5570,Z1023,Z1023⟩,⟨Z2236,Z7835,Z2236,Z2236⟩,Z3318⟩,⟨⟨(R u7 Z317 7),Z5044,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1447,Z5833,Z1447,Z1447⟩,(R u63 Z2413 63),Z3663⟩,⟨⟨Z491,(R (R Z5159 u20 20) u84 84),Z491,Z491⟩,⟨(R u100 Z1854 100),Z6919,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2645,Z4028⟩,⟨⟨Z654,Z5283,Z654,Z654⟩,⟨(R u71 Z2022 71),Z7276,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u63 Z2842 63),Z4560⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,Z5740,Z1108,Z1108⟩,Z2261,Z3380⟩,⟨⟨(R u7 Z341 7),(R (R Z5070 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1694 65),Z6713,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2472,Z3732⟩,⟨⟨Z538,(R (R Z5178 u20 20) u84 84),Z538,Z538⟩,⟨(R u100 Z1870 100),Z7031,(R u100 Z1870 100),(R u100 Z1870 100)⟩,Z2664,Z4100⟩,⟨⟨(R u71 Z746 71),Z5323,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z2074 100),(R Z7304 u80 80),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u54 Z2890 54),Z4614⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4905 u20 20) u84 84),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u121 Z1268 121),Z5772,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u100 Z2286 100),Z3449⟩,⟨⟨(R u65 Z424 65),(R (R Z5094 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u100 Z1751 100),(R Z6780 u80 80),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u121 Z2542 121),Z3824⟩,⟨⟨(R u28 Z558 28),Z5204,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1923,(R Z7070 u80 80),Z1923,Z1923⟩,(R u100 Z2706 100),(R (R Z4166 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),Z5390,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2131,(R Z7480 u80 80),Z2131,Z2131⟩,Z3018,Z4724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4749,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z5400,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7488 u80 80),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4915 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1279 121),Z5780,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2310,Z3472⟩,⟨⟨Z436,(R (R Z5099 u20 20) u84 84),Z436,Z436⟩,⟨Z1758,Z6798,Z1758,Z1758⟩,(R u121 Z2551 121),Z3854⟩,⟨⟨(R u28 Z565 28),Z5214,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1931,(R Z7079 u80 80),Z1931,Z1931⟩,(R u54 Z2729 54),(R (R Z4178 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4774,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,Z5470,Z935,Z935⟩,⟨Z2222,Z7812,Z2222,Z2222⟩,Z3105⟩,⟨⟨Z296,Z4950,Z296,Z296⟩,⟨(R u95 Z1379 95),Z5811,(R u95 Z1379 95),(R u95 Z1379 95)⟩,(R u126 (R u110 Z2388 110) 126),Z3613⟩,⟨⟨Z479,(R (R Z5146 u20 20) u84 84),Z479,Z479⟩,⟨Z1808,Z6889,Z1808,Z1808⟩,Z2613,(R (R Z3978 u20 20) u84 84)⟩,⟨⟨Z626,Z5265,Z626,Z626⟩,⟨(R u7 Z1995 7),Z7169,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u54 Z2786 54) 62),Z4304⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4849,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,Z5711,Z1054,Z1054⟩,⟨Z2241,Z7843,Z2241,Z2241⟩,Z3328⟩,⟨⟨(R u71 Z324 71),(R (R Z5057 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5844,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2438,Z3692⟩,⟨⟨Z514,(R (R Z5165 u20 20) u84 84),Z514,Z514⟩,⟨(R u100 Z1859 100),(R Z6932 u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2651,Z4042⟩,⟨⟨(R u110 Z685 110),Z5294,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R Z2052 u36 36),Z7287,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2857,Z4572⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4874,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),Z5750,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u100 Z2273 100),Z3388⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R Z5079 u20 20) u84 84),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u65 Z1703 65),(R Z6733 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2485,Z3754⟩,⟨⟨Z545,(R (R Z5184 u20 20) u84 84),Z545,Z545⟩,⟨Z1895,Z7039,Z1895,Z1895⟩,Z2671,(R (R Z4126 u20 20) u84 84)⟩,⟨⟨Z773,Z5367,Z773,Z773⟩,⟨(R u57 Z2086 57),Z7393,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z2925 u118 118) u128 128),Z4668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4757 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z895,Z5409,Z895,Z895⟩,⟨Z2189,Z7621,Z2189,Z2189⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4919 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z1291 28),Z5790,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R (R Z2320 u46 46) u61 61),Z3501⟩,⟨⟨Z453,(R (R Z5109 u20 20) u84 84),Z453,Z453⟩,⟨(R Z1788 u36 36),Z6866,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u54 Z2572 54),Z3861⟩,⟨⟨Z581,Z5219,Z581,Z581⟩,⟨(R u110 Z1952 110),Z7087,(R u110 Z1952 110),(R u110 Z1952 110)⟩,Z2761,Z4192⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4782,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z942 u20 20),Z5488,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2226,Z7824,Z2226,Z2226⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨(R u7 Z305 7),Z5018,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u95 Z1386 95),Z5820,(R u95 Z1386 95),(R u95 Z1386 95)⟩,(R u126 (R u110 Z2394 110) 126),Z3642⟩,⟨⟨Z483,(R (R Z5151 u20 20) u84 84),Z483,Z483⟩,⟨(R u100 Z1847 100),Z6896,(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2620,Z3988⟩,⟨⟨Z646,Z5271,Z646,Z646⟩,⟨(R u71 Z2010 71),(R Z7195 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 (R u54 Z2792 54) 62),Z4362⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4855,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1070 u87 87),Z5722,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2246,Z7848,Z2246,Z2246⟩,Z3353⟩,⟨⟨(R u71 Z331 71),(R (R Z5063 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u95 Z1591 95),Z5855,(R u95 Z1591 95),(R u95 Z1591 95)⟩,(R Z2450 u127 127),Z3710⟩,⟨⟨Z519,(R (R Z5169 u20 20) u84 84),Z519,Z519⟩,⟨(R u100 Z1863 100),(R Z6940 u80 80),(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2657,Z4064⟩,⟨⟨(R u7 Z710 7),Z5301,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z2059,Z7292,Z2059,Z2059⟩,(R (R Z2875 u87 87) u127 127),Z4590⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4887,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5757,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,(R u100 Z2277 100),Z3425⟩,⟨⟨(R u1 Z389 1),(R (R Z5083 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1735 u36 36),Z6747,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u57 Z2509 57),Z3760⟩,⟨⟨Z551,(R (R Z5190 u20 20) u84 84),Z551,Z551⟩,⟨Z1903,Z7056,Z1903,Z1903⟩,Z2693,(R (R Z4148 u20 20) u84 84)⟩,⟨⟨Z811,Z5376,Z811,Z811⟩,⟨(R u121 Z2117 121),(R Z7465 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2955 121),Z4685⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4761 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,Z5455,Z908,Z908⟩,⟨Z2204,Z7627,Z2204,Z2204⟩,(R u121 Z3058 121)⟩,⟨⟨Z268,Z4928,Z268,Z268⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5794,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,Z2336,Z3517⟩,⟨⟨Z461,(R (R Z5113 u20 20) u84 84),Z461,Z461⟩,⟨(R u100 Z1792 100),Z6879,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2590,Z3875⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z5233,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1977,Z7147,Z1977,Z1977⟩,(R (R Z2769 u118 118) u125 125),Z4254⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4795,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z5540,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2233,Z7830,Z2233,Z2233⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z314 7),Z5032,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z1398 28),Z5825,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u63 Z2404 63),Z3649⟩,⟨⟨Z488,(R (R Z5155 u20 20) u84 84),Z488,Z488⟩,⟨(R u100 Z1851 100),Z6900,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2640,Z4014⟩,⟨⟨Z651,Z5279,Z651,Z651⟩,⟨(R u71 Z2018 71),(R Z7201 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 Z2830 63),Z4544⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1075 u87 87),Z5734,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2254,Z7852,Z2254,Z2254⟩,Z3373⟩,⟨⟨(R u7 Z336 7),(R (R Z5067 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u1 Z1672 1),Z5864,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2454,Z3718⟩,⟨⟨Z526,(R (R Z5174 u20 20) u84 84),Z526,Z526⟩,⟨(R u100 Z1867 100),Z6969,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2661,Z4084⟩,⟨⟨(R u7 Z723 7),Z5310,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z2068 100),(R Z7300 u80 80),(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u54 Z2879 54),Z4602⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4899,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u57 Z1242 57),Z5764,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u100 Z2283 100),Z3443⟩,⟨⟨(R u65 Z418 65),(R (R Z5091 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1744,Z6761,Z1744,Z1744⟩,(R u121 Z2535 121),Z3787⟩,⟨⟨Z555,Z5200,Z555,Z555⟩,⟨Z1920,Z7067,Z1920,Z1920⟩,(R u100 Z2700 100),(R (R Z4156 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),Z5382,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2125 121),(R Z7475 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2962 121),Z4712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4765 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z912 u84 84),Z5462,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z2213,Z7632,Z2213,Z2213⟩,Z3071⟩,⟨⟨Z290,Z4935,Z290,Z290⟩,⟨Z1341,Z5800,Z1341,Z1341⟩,(R u126 (R u110 Z2380 110) 126),Z3566⟩,⟨⟨Z472,(R (R Z5141 u20 20) u84 84),Z472,Z472⟩,⟨(R u100 Z1797 100),Z6885,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R (R Z2608 u118 118) u122 122),Z3883⟩,⟨⟨Z599,Z5261,Z599,Z599⟩,⟨(R u7 Z1987 7),Z7161,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u54 Z2777 54) 62),Z4278⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4804,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,Z5574,Z1032,Z1032⟩,⟨Z2237,Z7837,Z2237,Z2237⟩,Z3319⟩,⟨⟨(R u71 Z318 71),Z5045,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5835,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,Z2423,Z3670⟩,⟨⟨Z492,(R (R Z5160 u20 20) u84 84),Z492,Z492⟩,⟨(R u100 Z1855 100),Z6920,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2646,Z4030⟩,⟨⟨Z657,Z5286,Z657,Z657⟩,⟨(R u71 Z2023 71),Z7280,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u63 Z2843 63),Z4562⟩⟩,⟨⟨⟨Z87,Z4868,Z87,Z87⟩,⟨(R u88 Z1114 88),Z5741,(R u88 Z1114 88),(R u88 Z1114 88)⟩,(R Z2268 u36 36),Z3382⟩,⟨⟨(R u7 Z343 7),(R (R Z5071 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1695 65),Z6715,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2475 u46 46) u64 64),Z3733⟩,⟨⟨Z540,(R (R Z5179 u20 20) u84 84),Z540,Z540⟩,⟨Z1871,Z7032,Z1871,Z1871⟩,Z2665,Z4112⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z5324,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u100 Z2075 100),(R Z7305 u80 80),(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z2910,Z4616⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4906 u20 20) u84 84),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u121 Z1270 121),Z5774,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2287,Z3454⟩,⟨⟨(R u65 Z427 65),(R (R Z5095 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u100 Z1752 100),(R Z6789 u80 80),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u121 Z2544 121),Z3833⟩,⟨⟨(R u28 Z560 28),Z5206,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1924,(R Z7075 u80 80),Z1924,Z1924⟩,(R u100 Z2709 100),(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),Z5391,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2136,(R Z7481 u80 80),Z2136,Z2136⟩,(R u63 (R u57 Z3019 57) 63),Z4734⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26642 ok26642)
