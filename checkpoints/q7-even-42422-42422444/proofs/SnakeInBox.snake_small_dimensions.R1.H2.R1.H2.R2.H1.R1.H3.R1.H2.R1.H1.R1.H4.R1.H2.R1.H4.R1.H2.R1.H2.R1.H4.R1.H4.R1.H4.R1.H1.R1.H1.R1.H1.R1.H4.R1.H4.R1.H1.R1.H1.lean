import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s42439 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 1044946176573243466) (lf 57349)) (node (lf 29140078370853) (lf 1035913683047612444) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874311) (lf 126456051843126) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454243941) (lf 8559955859918876213260) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 774704907479523466) (lf 125353654517800) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8633913991695749628042) (lf 1053928082228723740) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731143) (lf 109959619412040) (lf 7449731143) (lf 7449731143)) (node (lf 131407344681134) (lf 7969786154746709934100) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 46732801122309) (lf 954873081225707592) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387137825643986964) (lf 983080) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 65426780905495) (lf 1032304) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293449) (lf 7305649331493499338784) (lf 3293449) (lf 3293449))) (node (node (lf 15944730714125) (lf 774702701744554008) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819308705) (lf 100063074762804) (lf 12819308705) (lf 12819308705)) (node (lf 122610177982622) (lf 792723697592205320) (lf 122610177982622) (lf 122610177982622)) (node (lf 3277119) (lf 8560081975002093977638) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1204363) (lf 3424633) (lf 8560226107782356140102) (lf 1204363)) (node (lf 56628003282983) (lf 837755296490618908) (lf 56628003282983) (lf 56628003282983)) (node (lf 128107668906183) (lf 8633995063081749282874) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642313) (lf 7674593209172499939340) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1433745) (lf 94566456066059) (lf 1433745) (lf 1433745)) (node (lf 96768634470540) (lf 119852807651368) (lf 96768634470540) (lf 96768634470540)) (node (lf 62127843418185) (lf 13691240524) (lf 62127843418185) (lf 62127843418185)) (node (lf 1666396739890462770) (lf 8560262109091584475156) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 47830836371475) (lf 14362435670) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925158) (lf 819749693805723692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 747674506507681800) (lf 1777753) (lf 1777753)) (node (lf 3227925) (lf 1044936279357980704) (lf 3227925) (lf 3227925))) (node (node (lf 2214846491) (lf 10200973336) (lf 2214846491) (lf 2214846491)) (node (lf 1663171) (lf 109959216431156) (lf 1663171) (lf 1663171)) (node (lf 15504007363) (lf 1071947978161569800) (lf 15504007363) (lf 15504007363)) (node (lf 3375437) (lf 7969930279830390702118) (lf 3375437) (lf 3375437)))) (node (node (node (lf 319495) (lf 100064618266635) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 102265050841116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 8634103149472806371386) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545429098538) (lf 7969930265536739541004) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5435957261) (lf 1138740) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 12482723880) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 116556689178708) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 101166881308694) (lf 7986798679) (lf 7986798679))) (node (node (lf 48930482233353) (lf 15704342539) (lf 48930482233353) (lf 48930482233353)) (node (lf 102816351084699) (lf 7527109346167288709164) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311307448473) (lf 936830091722391560) (lf 119311307448473) (lf 119311307448473)) (node (lf 3244321) (lf 8781397866791225835556) (lf 3244321) (lf 3244321))) (node (node (lf 999903581619609754) (lf 116558433779736) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 15369674953) (lf 117656200593460) (lf 15369674953) (lf 15369674953)) (node (lf 57731273482311) (lf 127555697704968) (lf 57731273482311) (lf 57731273482311)) (node (lf 3424599) (lf 7674737340853250474026) (lf 3424599) (lf 3424599)))) (node (node (node (lf 352267) (lf 10470088732) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 954848891365916700) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 182524098199564) (lf 126457259802696) (lf 182524098199564) (lf 182524098199564)) (node (lf 69826572574823) (lf 7453205263087864905748) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812111379) (lf 100064887242806) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914660876304) (lf 1053954470104891432) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 186922882998354) (lf 14630764634) (lf 186922882998354) (lf 186922882998354)) (node (lf 3187075) (lf 1044953867785797654) (lf 3187075) (lf 3187075))) (node (node (lf 120407194837147) (lf 126453166309478) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216705583) (lf 963864886713696300) (lf 69823216705583) (lf 69823216705583)) (node (lf 120410684874907) (lf 747682203089190920) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260715) (lf 7969885242734605287460) (lf 3260715) (lf 3260715))) (node (node (lf 2617548835) (lf 1035911484695953432) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 126451891093556) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805324288167) (lf 1071975465952673800) (lf 135805324288167) (lf 135805324288167)) (node (lf 3514795) (lf 8191327243009885143088) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548869) (lf 3441009) (lf 1044953873154637912) (lf 548869)) (node (lf 88253503491431971867082756) (lf 85770363011100) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259986953) (lf 12214845494) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642343) (lf 7305604284502109274124) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 253969) (lf 9329049640) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 94561490010152) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 954875278705459276) (lf 14966989007) (lf 14966989007)) (node (lf 62129856913457) (lf 972878684514615316) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108257235091) (lf 13422911560) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307581975) (lf 125352379449384) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 125352379547748) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244301) (lf 828753601639006240) (lf 3244301) (lf 3244301))) (node (node (lf 2214830093) (lf 954846689523728408) (lf 2214830093) (lf 2214830093)) (node (lf 1564833) (lf 12482723892) (lf 1564833) (lf 1564833)) (node (lf 1859683) (lf 1044925280483049480) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 936849888703545382) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 3539321) (lf 8560226109981379395658) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 10469408796) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107668971721) (lf 117660227125306) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108608659657) (lf 8560054939110678544396) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695883) (lf 102263909990452) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 128649974415400) (lf 3288719403) (lf 3288719403)) (node (lf 101553901283135817486237712) (lf 8486484175180238897236) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859795) (lf 101165807435798) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546408279848181766) (lf 117657073336406) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1107989974220161190) (lf 963864884029063212) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426882121) (lf 936825693675814920) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227927) (lf 8560181050895361425440) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 83570400329752) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 13690830900) (lf 14161600707) (lf 14161600707)) (node (lf 8634112179769926238370) (lf 855780690384781320) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490125) (lf 8560262118987189125158) (lf 3490125) (lf 3490125)))) (node (node (node (lf 22541666164741) (lf 83572212269080) (lf 22541666164741) (lf 22541666164741)) (node (lf 26940786663433) (lf 837755300651417628) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314800843) (lf 1053944574903140410) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411962059) (lf 8560262104693537964044) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288604689) (lf 7516618763) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 102262098051112) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 125358687682646) (lf 5839151123) (lf 5839151123)) (node (lf 16577781943) (lf 108863999754262) (lf 16577781943) (lf 16577781943))) (node (node (lf 119309428072601) (lf 983051) (lf 119309428072601) (lf 119309428072601)) (node (lf 102816283967642) (lf 8633913990591875072044) (lf 102816283967642) (lf 102816283967642)) (node (lf 119311374549144) (lf 1071938082556772360) (lf 119311374549144) (lf 119311374549144)) (node (lf 3227941) (lf 7305703376888051138596) (lf 3227941) (lf 3227941))) (node (node (lf 1297054836638056464) (lf 954846691940007960) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 125358554284226) (lf 15301640244) (lf 125358554284226) (lf 125358554284226)) (node (lf 56631493189671) (lf 1044939574134423560) (lf 56631493189671) (lf 56631493189671)) (node (lf 3277145) (lf 972878686393663536) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1400971) (lf 85771236016156) (lf 1400971) (lf 1400971)) (node (lf 129204361732267) (lf 119857237147676) (lf 129204361732267) (lf 129204361732267)) (node (lf 13758980237) (lf 13422805064) (lf 13758980237) (lf 13758980237)) (node (lf 61030076833839) (lf 7674584206371291693076) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10403094675) (lf 963872584167505978) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 116555749425192) (lf 1466419) (lf 1466419)) (node (lf 14564368595) (lf 128658162139236) (lf 14564368595) (lf 14564368595)) (node (lf 3260675) (lf 7969714100451206758426) (lf 3260675) (lf 3260675))) (node (node (lf 120407194820755) (lf 128651317035019) (lf 120407194820755) (lf 120407194820755)) (node (lf 11732412989545260630046) (lf 128654404042796) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 120410617757850) (lf 738678302235164680) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211569) (lf 8560226089090658467876) (lf 3211569) (lf 3211569))) (node (node (lf 11208532131) (lf 83570937692184) (lf 11208532131) (lf 11208532131)) (node (lf 118211393167559) (lf 8456699956) (lf 118211393167559) (lf 118211393167559)) (node (lf 127008828350631) (lf 5903624713299868942348) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457381) (lf 8781695110963702595632) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286739) (lf 3359091) (lf 7453376422963449479230) (lf 286739)) (node (lf 125355869642914) (lf 7822194192156302082076) (lf 125355869642914) (lf 125355869642914)) (node (lf 57730333745161) (lf 100064014762038) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500754985) (lf 7453205258689818394636) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 385031) (lf 837764098019508268) (lf 385031) (lf 385031)) (node (lf 3288702989) (lf 11543085096) (lf 3288702989) (lf 3288702989)) (node (lf 16040714443) (lf 8634058123372137234508) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792662138928) (lf 7453376399873705295892) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 954848893111279762) (lf 112157702848523) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11437512780695877238806) (lf 126451891093544) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976631495) (lf 126452293894246) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162383) (lf 7305676353091263610912) (lf 3162383) (lf 3162383))) (node (node (lf 86322065875085) (lf 1053925882802274328) (lf 86322065875085) (lf 86322065875085)) (node (lf 1450145) (lf 102262098051124) (lf 1450145) (lf 1450145)) (node (lf 6913024067) (lf 101166210138120) (lf 6913024067) (lf 6913024067)) (node (lf 3293511) (lf 1071957877524906022) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 8560262142076933308496) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 85769423585308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 981886981401952314) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108541542600) (lf 8560081960708442816524) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1433759) (lf 112159514787892) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 954863182198259752) (lf 3154468903) (lf 3154468903)) (node (lf 114912724066449) (lf 128657088397396) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023543) (lf 1044923081459761174) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 15301640199) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341803) (lf 94565516607532) (lf 4228341803) (lf 4228341803)) (node (lf 66526426865689) (lf 720657306387382280) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162395) (lf 8191327234213792120864) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 819738703118647320) (lf 6375596055) (lf 6375596055)) (node (lf 13758963907) (lf 1035944469373550644) (lf 13758963907) (lf 13758963907)) (node (lf 1603338648727339044) (lf 1044931877552914440) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3260753) (lf 7305703380186586021930) (lf 3260753) (lf 3260753)))) (node (node (node (lf 79790579942186610048679940) (lf 10201686040) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128485) (lf 8633977032190565351452) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634058124478226456714) (lf 116561655005256) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 130857656139978) (lf 936830091722407956) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 11879456909) (lf 918834384642424839) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 13422362664) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 14362280022) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161192) (lf 127555697704982) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 118759605084308) (lf 1035953267949748324) (lf 118759605084308) (lf 118759605084308)) (node (lf 483357) (lf 109962706092076) (lf 483357) (lf 483357)) (node (lf 52232909840411) (lf 96760244649992) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227943) (lf 8560081973902582349860) (lf 3227943) (lf 3227943))) (node (node (lf 10805829789) (lf 125354526933016) (lf 10805829789) (lf 10805829789)) (node (lf 47833655337027) (lf 983092) (lf 47833655337027) (lf 47833655337027)) (node (lf 108203214782563847118798886) (lf 1044943972181000200) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473755) (lf 8560145030894435418160) (lf 3473755) (lf 3473755)))) (node (node (node (lf 80999653353768227677749252) (lf 9328558120) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816082649251) (lf 10469900316) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465227) (lf 1026930674659786824) (lf 5436465227) (lf 5436465227)) (node (lf 110621361578709332567638062) (lf 828753600833699860) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161240211) (lf 12483387450) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 14630469672) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 128658296356966) (lf 1761367) (lf 1761367)) (node (lf 3482023) (lf 891813891624452122) (lf 3482023) (lf 3482023))) (node (node (lf 8043492070650799079562) (lf 7379400274593406222360) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325103) (lf 1026915280557473836) (lf 12819325103) (lf 12819325103)) (node (lf 69825364418639) (lf 891800691847462920) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391797) (lf 8781695104366632828964) (lf 3391797) (lf 3391797))) (node (node (lf 11476983971) (lf 85765396955164) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 900819988549009462) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805189808295) (lf 6493920523659648335884) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457383) (lf 1044939579503476798) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1138823) (lf 3506547) (lf 8560226103384309628990) (lf 1138823)) (node (lf 1368103) (lf 8633850931400998748188) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 8633977048683239768122) (lf 14564270279) (lf 14564270279)) (node (lf 62129454227497) (lf 7969732107153134878732) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81605370723245044590002182) (lf 1053936877918584843) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 94566053412904) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 126457528238156) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974899) (lf 7674755343157132083220) (lf 974899) (lf 974899))) (node (node (lf 30238247673875) (lf 14228217940) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802102669479) (lf 128651317035048) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568621101266) (lf 666609712007053320) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3293455) (lf 8560081971703559094304) (lf 3293455) (lf 3293455))) (node (node (lf 87971467575436) (lf 7822194189957278826520) (lf 87971467575436) (lf 87971467575436)) (node (lf 5570617411) (lf 981894675969933364) (lf 5570617411) (lf 5570617411)) (node (lf 15772459235) (lf 936839987327189000) (lf 15772459235) (lf 15772459235)) (node (lf 3162443) (lf 7674737338654227218470) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483200005) (lf 3473791) (lf 8781695132953935151192) (lf 2483200005)) (node (lf 819750800901554310) (lf 8633895967397272535068) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385855918090) (lf 12483166266) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076801099) (lf 1044936278015803404) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1187857) (lf 119856096297012) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 900822184887795752) (lf 7449468967) (lf 7449468967)) (node (lf 114912791199888) (lf 1035944470044786772) (lf 114912791199888) (lf 114912791199888)) (node (lf 8121147447) (lf 101166210138134) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945346057) (lf 15436144742) (lf 48929945346057) (lf 48929945346057)) (node (lf 11584834533905444192282) (lf 100067101294636) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12691900403601361141784) (lf 101165002031112) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3293467) (lf 7305658340891777351716) (lf 3293467) (lf 3293467))) (node (node (lf 14966595743) (lf 109961363914776) (lf 14966595743) (lf 14966595743)) (node (lf 15369609411) (lf 116556688949300) (lf 15369609411) (lf 15369609411)) (node (lf 15369789605) (lf 111063023042568) (lf 15369789605) (lf 15369789605)) (node (lf 3424597) (lf 891813892698193962) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760605869320014209030) (lf 774704907143184412) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10920940888539839889416) (lf 8486457122796149047324) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 44535388921869) (lf 119860189937736) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071985919098699946) (lf 7453178241490100633620) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14027202705) (lf 1035927979182309430) (lf 14027202705) (lf 14027202705)) (node (lf 62125695639569) (lf 109959216431144) (lf 62125695639569) (lf 62125695639569)) (node (lf 14698569923) (lf 126458467762266) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640414) (lf 972891874627551254) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 85231410240267290920763402) (lf 125352782102539) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1423169371576303644) (lf 954857686519414828) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 1558295504352788506) (lf 118753161560072) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457321) (lf 936849888569327652) (lf 3457321) (lf 3457321))) (node (node (lf 10805813393) (lf 10201530392) (lf 10805813393) (lf 10805813393)) (node (lf 56630687899719) (lf 125352379449396) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726957799) (lf 999913472794427400) (lf 135805726957799) (lf 135805726957799)) (node (lf 3244383) (lf 8560181059691454447664) (lf 3244383) (lf 3244383)))) (node (node (node (lf 95118293082253) (lf 117656804573224) (lf 95118293082253) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 1026906485001322524) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 1035937873914544200) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994799) (lf 7969759133148945661972) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 29139004497941) (lf 102263910432826) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824083) (lf 15301640232) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470487) (lf 15704391786) (lf 52232641470487) (lf 52232641470487)) (node (lf 3178761) (lf 7453376403172240179226) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 8633778871607937433624) (lf 1286173) (lf 1286173)) (node (lf 105015911309487) (lf 900819985864507444) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245099727) (lf 999887084514967560) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522871) (lf 7010555472807673069606) (lf 3522871) (lf 3522871))) (node (node (lf 15235113123) (lf 954848888546983964) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489772093574) (lf 117659958689846) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076843046387410583718) (lf 7453151215494289850380) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457387) (lf 1044943977549987910) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 90117) (lf 3342703) (lf 972891881070067792) (lf 90117)) (node (lf 55528357437477) (lf 1053928081825529884) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453641) (lf 128655075131446) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755045) (lf 8781316788803793485836) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918820095555379338) (lf 126453166161960) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1417261) (lf 1053928083168247836) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 109959619477576) (lf 7449862223) (lf 7449862223)) (node (lf 131407076245678) (lf 8560081965106489327636) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 83417800140907063963435012) (lf 963880280480464968) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 1032232) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 1032312) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326217) (lf 7674584212968361459744) (lf 3326217) (lf 3326217))) (node (node (lf 1946378253) (lf 83566373699608) (lf 1946378253) (lf 1946378253)) (node (lf 1564857) (lf 100064014286900) (lf 1564857) (lf 1564857)) (node (lf 122610177917086) (lf 101166075904008) (lf 122610177917086) (lf 122610177917086)) (node (lf 3309887) (lf 855785095410728998) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335435) (lf 3449251) (lf 8191327255104513048646) (lf 1335435)) (node (lf 56628540153895) (lf 900805692213329948) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564335817) (lf 918836586618650682) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642281) (lf 828755799320117260) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1695889) (lf 100059182432267) (lf 1695889) (lf 1695889)) (node (lf 95119165653132) (lf 426024) (lf 95119165653132) (lf 95119165653132)) (node (lf 62127843418129) (lf 117661971955796) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023651) (lf 8781623037976501747732) (lf 2023651) (lf 2023651))) (node (node (lf 84022336846697872777953286) (lf 1053959969877868630) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107989974287311026) (lf 837764092583641132) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 48934106603593) (lf 792710503452475400) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293461) (lf 7305766425083811184672) (lf 3293461) (lf 3293461))) (node (node (lf 2214846487) (lf 1026904284635496472) (lf 2214846487) (lf 2214846487)) (node (lf 1728707) (lf 109959619084340) (lf 1728707) (lf 1728707)) (node (lf 15504007331) (lf 101166478606344) (lf 15504007331) (lf 15504007331)) (node (lf 3391821) (lf 8191291208715307974694) (lf 3391821) (lf 3391821)))) (node (node (node (lf 581639) (lf 112159246352395) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 8412553052910864777244) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206375243971) (lf 1026922977138868282) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630363545428901930) (lf 8191291194421656813580) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 2214731785) (lf 125351036878859) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 1026922976333217832) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 119861129461846) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 891809487940616214) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715631349909) (lf 1106032) (lf 101715631349909) (lf 101715631349909)) (node (lf 104466155454634) (lf 7822257251347178405932) (lf 104466155454634) (lf 104466155454634)) (node (lf 119311374647496) (lf 972858889278226440) (lf 119311374647496) (lf 119311374647496)) (node (lf 3277089) (lf 7969759141945038684196) (lf 3277089) (lf 3277089))) (node (node (lf 1318945) (lf 8486457120597125791768) (lf 1318945) (lf 1318945)) (node (lf 15369674957) (lf 14630469684) (lf 15369674957) (lf 15369674957)) (node (lf 61029942616135) (lf 891817184522125320) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490135) (lf 8560262121186212380714) (lf 3490135) (lf 3490135)))) (node (node (node (lf 614411) (lf 1026906486276390940) (lf 614411) (lf 614411)) (node (lf 90068884532267570048622602) (lf 117658213859356) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 182524299550732) (lf 128656283091016) (lf 182524299550732) (lf 182524299550732)) (node (lf 62129856897071) (lf 7969714097152671875092) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1812127763) (lf 100064014286859) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 112158239719464) (lf 11879702701) (lf 11879702701)) (node (lf 1531272257522515988) (lf 1053962167089184858) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195139) (lf 1071975465952673814) (lf 3195139) (lf 3195139))) (node (node (lf 102814874558611) (lf 128650377510923) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823216705567) (lf 119858310889516) (lf 69823216705567) (lf 69823216705567)) (node (lf 122060489244874) (lf 101165404733448) (lf 122060489244874) (lf 122060489244874)) (node (lf 3309867) (lf 7674755351953225105444) (lf 3309867) (lf 3309867))) (node (node (lf 2885984291) (lf 1035911485635477528) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 126452293746740) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608413863) (lf 1071984262045827080) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375461) (lf 8560262124484747264048) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 155659) (lf 3457393) (lf 1071975470918910040) (lf 155659)) (node (lf 88255274378863047984037892) (lf 774704901304713244) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333810761) (lf 1035927978309894198) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454243913) (lf 7453178237092054122508) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 385041) (lf 9329115176) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 837764092583575592) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 954875279644983372) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 1044936278552674324) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108525670547) (lf 109960491827272) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 125352782102568) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881991) (lf 125352782200932) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260685) (lf 7305658338692754096160) (lf 3260685) (lf 3260685))) (node (node (lf 1946329101) (lf 981868287690604568) (lf 1946329101) (lf 1946329101)) (node (lf 12416589985) (lf 1026922976333217844) (lf 12416589985) (lf 12416589985)) (node (lf 6913040483) (lf 1071946878649925640) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 972878685722574886) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 3187075) (lf 8560262138778398425162) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 1026906483658752028) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044953874766045382) (lf 963872582355566650) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 128108541542600) (lf 828759097855049740) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1302663) (lf 109955995041803) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 7516618792) (lf 3288719399) (lf 3288719399)) (node (lf 12396716465226540220432) (lf 981901274516242516) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1859763) (lf 891800691847462934) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546408279781031942) (lf 14630838362) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416639129) (lf 11543150636) (lf 12416639129) (lf 12416639129)) (node (lf 66526426882073) (lf 999876089398525960) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277079) (lf 7674755349754201849888) (lf 3277079) (lf 3277079))) (node (node (lf 4228112411) (lf 83570937200664) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 112157702848564) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 891809487940616200) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 8781623047872106397734) (lf 3178833) (lf 3178833)))) (node (node (node (lf 40133852209157) (lf 900803497418096664) (lf 40133852209157) (lf 40133852209157)) (node (lf 57727649128487) (lf 837755301054070812) (lf 57727649128487) (lf 57727649128487)) (node (lf 129207314768067) (lf 1053944575440011322) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962027) (lf 720657306387398676) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5436088337) (lf 9329049652) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 102262634922024) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 126458199326806) (lf 14430150867) (lf 14430150867)) (node (lf 16577650871) (lf 114361557975062) (lf 16577650871) (lf 16577650871))) (node (node (lf 101165808427156) (lf 1138808) (lf 101165808427156) (lf 101165808427156)) (node (lf 855786745484361882) (lf 837764096207568940) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 119311240331416) (lf 87963077885960) (lf 119311240331416) (lf 119311240331416)) (node (lf 3309861) (lf 7674638258362913259556) (lf 3309861) (lf 3309861))) (node (node (lf 1297054836638023696) (lf 954846692342661144) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 125358554316994) (lf 15435874356) (lf 125358554316994) (lf 125358554316994)) (node (lf 61029808136231) (lf 936857579513495560) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359067) (lf 999900284157935664) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1663115) (lf 85771236081692) (lf 1663115) (lf 1663115)) (node (lf 102815948431523) (lf 125354795368476) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027432077) (lf 8486529204579442917448) (lf 14027432077) (lf 14027432077)) (node (lf 69826438291535) (lf 7969732111551181389844) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013707411) (lf 12482723847) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 116556286296104) (lf 3691421747) (lf 3691421747)) (node (lf 14295916693) (lf 15301738596) (lf 14295916693) (lf 14295916693)) (node (lf 3318163) (lf 828753601236353050) (lf 3318163) (lf 3318163))) (node (node (lf 120409073901723) (lf 9329164400) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732696719070564040734) (lf 11543642156) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1826911) (lf 747685501624123400) (lf 1826911) (lf 1826911)) (node (lf 3244337) (lf 8560262117887677497380) (lf 3244337) (lf 3244337))) (node (node (lf 11476967587) (lf 83571340345368) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 7379535399074901999670) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805726941383) (lf 6051198665889813790732) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359079) (lf 891817192172601406) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548883) (lf 3391859) (lf 7674737351848366751806) (lf 548883)) (node (lf 15302172834) (lf 7895981168451274506268) (lf 15302172834) (lf 15302172834)) (node (lf 12101532535098593321030) (lf 100064014827574) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 57731273269289) (lf 7674566187574735667212) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 385055) (lf 11543830572) (lf 385055) (lf 385055)) (node (lf 11068262641749675245580) (lf 1026915279751708712) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972615) (lf 981896876469731404) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792259289136) (lf 7674737328758622568468) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 116558434312338) (lf 14227767303) (lf 116558434312338) (lf 116558434312338)) (node (lf 105015777091763) (lf 126452293746728) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804653068487) (lf 128650914431082) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211535) (lf 828759099197227040) (lf 3211535) (lf 3211535))) (node (node (lf 88521223348365) (lf 83570400231448) (lf 88521223348365) (lf 88521223348365)) (node (lf 104465954111648) (lf 102262634922036) (lf 104465954111648) (lf 104465954111648)) (node (lf 6913024035) (lf 855775192826560520) (lf 6913024035) (lf 6913024035)) (node (lf 3342663) (lf 7305766428382346068006) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 8781623070961850581072) (lf 2483101701)) (node (lf 100617059360931) (lf 85769960456220) (lf 100617059360931) (lf 100617059360931)) (node (lf 58829174300739) (lf 125356808634426) (lf 58829174300739) (lf 58829174300739)) (node (lf 15638249672) (lf 891813890684928012) (lf 15638249672) (lf 15638249672))) (node (node (lf 1695903) (lf 116553870114827) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 963870381587218472) (lf 4228243499) (lf 4228243499)) (node (lf 114912791199944) (lf 14227996756) (lf 114912791199944) (lf 114912791199944)) (node (lf 8523817079) (lf 936838887815544854) (lf 8523817079) (lf 8523817079))) (node (node (lf 48929945346069) (lf 15301927012) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228341787) (lf 94566053478444) (lf 4228341787) (lf 4228341787)) (node (lf 66526426767385) (lf 738671705165299720) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195163) (lf 8560262115688654241824) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 8043618169236979400728) (lf 6375858207) (lf 6375858207)) (node (lf 14295834819) (lf 1053958868151468084) (lf 14295834819) (lf 14295834819)) (node (lf 195719848542244) (lf 1071953475719790600) (lf 195719848542244) (lf 195719848542244)) (node (lf 3342673) (lf 7969786166841337839658) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760533807327459983364) (lf 83571944390680) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112224777) (lf 900805694897848348) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634058123378647646346) (lf 8634031099575349706824) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 130857656139946) (lf 972858889278242836) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 14026940557) (lf 981884780365135879) (lf 14026940557) (lf 14026940557)) (node (lf 26941189365801) (lf 1026930672914726952) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698602707) (lf 14362329174) (lf 14698602707) (lf 14698602707)) (node (lf 206716307161176) (lf 936857579513495574) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 118759605141657) (lf 1053967664244621323) (lf 118759605141657) (lf 118759605141657)) (node (lf 434221) (lf 8633977040986658373676) (lf 434221) (lf 434221)) (node (lf 1558297154224275530) (lf 12348211208) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260711) (lf 8781442902787499622436) (lf 3260711) (lf 3260711))) (node (node (lf 10805829785) (lf 126454038577176) (lf 10805829785) (lf 10805829785)) (node (lf 56629748359235) (lf 1032244) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407277777123) (lf 936859778536783880) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490139) (lf 7453376415266868084784) (lf 3490139) (lf 3490139)))) (node (node (node (lf 81000833945388945089052676) (lf 100059182333963) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204361715875) (lf 10469965852) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465223) (lf 8634112164368642523208) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332299202606) (lf 7305658332095684329492) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 945853788618653843) (lf 1026922976333217803) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12282388643) (lf 1053962166686400552) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 15435956326) (lf 52232775721031) (lf 52232775721031)) (node (lf 3514795) (lf 972878684917268506) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539944263818) (lf 85772107743256) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325087) (lf 1053936878321745964) (lf 12819325087) (lf 12819325087)) (node (lf 12913148743045081579550) (lf 909815090625380360) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3473717) (lf 828755801064947750) (lf 3473717) (lf 3473717))) (node (node (lf 12013854883) (lf 819740897712603164) (lf 12013854883) (lf 12013854883)) (node (lf 7896134315035445444742) (lf 900819989488533558) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266394310) (lf 828743704692031500) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359083) (lf 936857586492899398) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 8560262132181328658494) (lf 1204359)) (node (lf 30239321546787) (lf 774704905331245084) (lf 30239321546787) (lf 30239321546787)) (node (lf 15638012103) (lf 900822187572265018) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738633) (lf 8560027917512914272268) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187979) (lf 94565516541963) (lf 1187979) (lf 1187979)) (node (lf 97318390243469) (lf 94566456066088) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 128656551526476) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 7969930269934786052116) (lf 811091) (lf 811091))) (node (node (lf 30238650343447) (lf 116557561659476) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841255) (lf 8053981224) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108004270019068102) (lf 76967290437640) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3326223) (lf 891813892027105312) (lf 3326223) (lf 3326223))) (node (node (lf 86321998758028) (lf 94568200896536) (lf 86321998758028) (lf 86321998758028)) (node (lf 6644359235) (lf 13422362676) (lf 6644359235) (lf 6644359235)) (node (lf 15369789635) (lf 972868784883023880) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 7969885243834116915238) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 819740901605031964) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 12483231802) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801067) (lf 7305766414088694906892) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1140957193) (lf 425991) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 918836583665713192) (lf 7449600047) (lf 7449600047)) (node (lf 114912791167120) (lf 1035944470984310868) (lf 114912791167120) (lf 114912791167120)) (node (lf 8523800679) (lf 891803990382395414) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143619751945) (lf 15435874315) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911276715) (lf 819749697698054188) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311441764553) (lf 855765297221763080) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326235) (lf 7674593222366639472676) (lf 3326235) (lf 3326235))) (node (node (lf 12819095707) (lf 900803495874592792) (lf 12819095707) (lf 12819095707)) (node (lf 15369674947) (lf 14362001460) (lf 15369674947) (lf 15369674947)) (node (lf 15638241445) (lf 114361557975048) (lf 15638241445) (lf 15638241445)) (node (lf 3490133) (lf 936849888971980842) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1138699) (lf 85771235524636) (lf 1138699) (lf 1138699)) (node (lf 10920940892388331913224) (lf 8634031075386093895708) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 182524299550794) (lf 8634058121173113978952) (lf 182524299550794) (lf 182524299550794)) (node (lf 1957999) (lf 7969687075554907602964) (lf 1957999) (lf 1957999))) (node (node (lf 936845490254913676) (lf 1053942375476805643) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11215841098488869093392) (lf 109959619084328) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569875) (lf 128657491050586) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640382) (lf 999913472794427414) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 85232590831888008332066826) (lf 125353654730852) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 954857687056285740) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 122052099096584) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162411) (lf 972878685588357156) (lf 3162411) (lf 3162411))) (node (node (lf 10805780625) (lf 10201579544) (lf 10805780625) (lf 10805780625)) (node (lf 56630687883331) (lf 125352782102580) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777095) (lf 1044949469739221000) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277151) (lf 7674755358550294872112) (lf 3277151) (lf 3277151)))) (node (node (node (lf 112710479126669) (lf 327687) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633859947400709554314) (lf 1026906485403975708) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989323) (lf 1053952271484534856) (lf 6375989323) (lf 6375989323)) (node (lf 131407344877774) (lf 828759098391920660) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 46731190542357) (lf 102263910498362) (lf 46731190542357) (lf 46731190542357)) (node (lf 837769598262853778) (lf 15435874344) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 47834326425623) (lf 15704457322) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211529) (lf 7674737332057157451802) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 702645112269930520) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911309471) (lf 12214255668) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245099679) (lf 1044923081459761160) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391803) (lf 7305703377987562766374) (lf 3391803) (lf 3391803))) (node (node (lf 8338730055520019054755) (lf 963856087935942684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 963870383332311094) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 7674512144379207122956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162479) (lf 1071965575314260038) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 1044949475108126800) (lf 155653)) (node (lf 55528894308389) (lf 85769423487004) (lf 55528894308389) (lf 55528894308389)) (node (lf 57730333745223) (lf 12214730806) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273498697) (lf 891789696731103244) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 918828891648401546) (lf 128649974317067) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941055131685) (lf 85769960947740) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 116561923440716) (lf 14027448523) (lf 14027448523)) (node (lf 1076488969238724782) (lf 891813891221798932) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 83418980732527781374738436) (lf 13422362631) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638307680279) (lf 1035953265466703912) (lf 34638307680279) (lf 34638307680279)) (node (lf 103367511432038939215151126) (lf 1035953266137808996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178765) (lf 8560027928508030550048) (lf 3178765) (lf 3178765))) (node (node (lf 18143888187405) (lf 819738698689347608) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819243169) (lf 900822184887795764) (lf 12819243169) (lf 12819243169)) (node (lf 122609909481630) (lf 891802890870751240) (lf 122609909481630) (lf 122609909481630)) (node (lf 3350935) (lf 891813892429758502) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3473785) (lf 8560262136579375169606) (lf 1597579)) (node (lf 56628540137507) (lf 954848888547082268) (lf 56628540137507) (lf 56628540137507)) (node (lf 15638077641) (lf 116560715481146) (lf 15638077641) (lf 15638077641)) (node (lf 62129453998121) (lf 7305676342096147333132) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1302667) (lf 100064886702132) (lf 1302667) (lf 1302667)) (node (lf 96768634421388) (lf 125351036878888) (lf 96768634421388) (lf 96768634421388)) (node (lf 62127843385361) (lf 963886876543598676) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023635) (lf 101165404733462) (lf 2023635) (lf 2023635))) (node (node (lf 84023517438318590189256710) (lf 117657073287254) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1107986675685277862) (lf 900814488306352172) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 66526426882133) (lf 101164465094664) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162391) (lf 7674737335355692335136) (lf 3162391) (lf 3162391))) (node (node (lf 4228128799) (lf 1035911484024455192) (lf 4228128799) (lf 4228128799)) (node (lf 1859779) (lf 954875276826345524) (lf 1859779) (lf 1859779)) (node (lf 15772442819) (lf 891806189405683720) (lf 15772442819) (lf 15772442819)) (node (lf 3440973) (lf 8560226090190170095654) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1368199) (lf 117656804573195) (lf 1368199) (lf 1368199)) (node (lf 22542605918217) (lf 8633913981795782049820) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314784459) (lf 1026922977675739194) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630361895557480490) (lf 8560226075896518934540) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3288473609) (lf 126453166161972) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 1035930175722176552) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 981902374027870294) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 936845484885409814) (lf 7986667575) (lf 7986667575))) (node (node (lf 119307817394325) (lf 917515) (lf 119307817394325) (lf 119307817394325)) (node (lf 104466155454618) (lf 102266124582956) (lf 104466155454618) (lf 104466155454618)) (node (lf 119311374647448) (lf 999880487445102600) (lf 119311374647448) (lf 119311374647448)) (node (lf 3326241) (lf 8560054952304818077732) (lf 3326241) (lf 3326241))) (node (node (lf 10625473221738958618640) (lf 8634031073187070640152) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 116561924391106) (lf 119854284357684) (lf 116561924391106) (lf 116561924391106)) (node (lf 61029942616103) (lf 936853181466918920) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178841) (lf 891813893100847152) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1155211) (lf 1053928081825431563) (lf 1155211) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 8634040082585348653084) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027432139) (lf 13422690376) (lf 14027432139) (lf 14027432139)) (node (lf 69826572574767) (lf 8560009907512451268628) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3422740499) (lf 954865384912748602) (lf 3422740499) (lf 3422740499)) (node (lf 11879686289) (lf 112158642372648) (lf 11879686289) (lf 11879686289)) (node (lf 186922681647124) (lf 119855224127578) (lf 186922681647124) (lf 186922681647124)) (node (lf 3227907) (lf 7305631313796454940698) (lf 3227907) (lf 3227907))) (node (node (lf 120407060603027) (lf 128652189499498) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216672815) (lf 125355869110316) (lf 69823216672815) (lf 69823216672815)) (node (lf 122060489244826) (lf 891797393312530440) (lf 122060489244826) (lf 122060489244826)) (node (lf 3391789) (lf 8560199067492894195748) (lf 3391789) (lf 3391789))) (node (node (lf 2886000675) (lf 1053925883742339096) (lf 2886000675) (lf 2886000675)) (node (lf 118210990497987) (lf 128650914381876) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407143526599) (lf 666609712141336588) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391845) (lf 8781623053369664536624) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286731) (lf 3482023) (lf 1044957171689521246) (lf 286731)) (node (lf 125905692565667) (lf 6862963500321660567580) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852041) (lf 1053942376416755766) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129454243881) (lf 7969687071156861091852) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 647185) (lf 8456044555) (lf 647185) (lf 647185)) (node (lf 3020251149) (lf 900814488306286632) (lf 3020251149) (lf 3020251149)) (node (lf 13893198023) (lf 117661435084876) (lf 13893198023) (lf 13893198023)) (node (lf 62129454063665) (lf 1071957876316946452) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117108525703317) (lf 109960223506504) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437512784544503578662) (lf 1053968763756265512) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804653084887) (lf 1053968764695822438) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293453) (lf 7674593220167616217120) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397525) (lf 10200875032) (lf 88521223397525) (lf 88521223397525)) (node (lf 1515697) (lf 1035930175722176564) (lf 1515697) (lf 1515697)) (node (lf 7181475939) (lf 765703198936973320) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 999900283486847014) (lf 3227975) (lf 3227975)))) (node (node (node (lf 873787397950750854) (lf 3219847) (lf 8560289160376162697290) (lf 873787397950750854)) (node (lf 88859811120682653817520134) (lf 1035913683047710748) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 119859250413626) (lf 1663051) (lf 1663051)) (node (lf 15638249700) (lf 7305703363693911605260) (lf 15638249700) (lf 15638249700))) (node (node (lf 1433735) (lf 112155286732807) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 8053489704) (lf 4228259887) (lf 4228259887)) (node (lf 12396716465226540187664) (lf 125358553464916) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1728691) (lf 936836688792256534) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 14630871130) (lf 1253401) (lf 1253401)) (node (lf 12416630936) (lf 1035922479140732972) (lf 12416630936) (lf 12416630936)) (node (lf 66526426865737) (lf 81365337014280) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293463) (lf 7969930276531855818784) (lf 3293463) (lf 3293463))) (node (node (lf 6375596059) (lf 83571339853848) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 112158642372660) (lf 14161633475) (lf 14161633475)) (node (lf 195720049893474) (lf 936845484885409800) (lf 195720049893474) (lf 195720049893474)) (node (lf 3211601) (lf 8560289140584953397286) (lf 3211601) (lf 3211601)))) (node (node (node (lf 40134926016521) (lf 10201653272) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241161) (lf 109961632350236) (lf 57727112241161) (lf 57727112241161)) (node (lf 8043708269824413548682) (lf 102263038017594) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411765419) (lf 101165002047508) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436219409) (lf 9329115188) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 102263037575208) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 128657222615126) (lf 14698586323) (lf 14698586323)) (node (lf 135805122822326) (lf 118759604551702) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 118757994471572) (lf 1106046) (lf 118757994471572) (lf 118757994471572)) (node (lf 483381) (lf 837764096744439852) (lf 483381) (lf 483381)) (node (lf 1794139) (lf 90162369576968) (lf 1794139) (lf 1794139)) (node (lf 3162407) (lf 7969786163542802956324) (lf 3162407) (lf 3162407))) (node (node (lf 1297054836503805968) (lf 117657945423896) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 125358554317000) (lf 15704342580) (lf 125358554317000) (lf 125358554317000)) (node (lf 65427854647335) (lf 972886377069330440) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391835) (lf 1044936280431722544) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1155085) (lf 85770362912779) (lf 1155085) (lf 1155085)) (node (lf 129204227498147) (lf 126454307012636) (lf 129204227498147) (lf 129204227498147)) (node (lf 114362968260748) (lf 1026930673720262728) (lf 114362968260748) (lf 114362968260748)) (node (lf 110621361578709332567834702) (lf 8560027921910960783380) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14161191059) (lf 12483354682) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 981902372551442472) (lf 3959873587) (lf 3959873587)) (node (lf 14564368533) (lf 15301804132) (lf 14564368533) (lf 14564368533)) (node (lf 3326211) (lf 7305658335394219212826) (lf 3326211) (lf 3326211))) (node (node (lf 120409073868947) (lf 6346382606463792283672) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251522628260181950494) (lf 11543707692) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364451415) (lf 792721498568917000) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309873) (lf 8781623046772594769956) (lf 3309873) (lf 3309873))) (node (node (lf 12013838499) (lf 83571340410904) (lf 12013838499) (lf 12013838499)) (node (lf 127008023060679) (lf 102266795671606) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805726941351) (lf 6124985642184786214924) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408231) (lf 936853188446388286) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548899) (lf 3424627) (lf 7969885257028256448574) (lf 548899)) (node (lf 125355869642914) (lf 94568469331996) (lf 125355869642914) (lf 125355869642914)) (node (lf 12101532535098123534344) (lf 109963645616186) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66528037642341) (lf 7969714092754625363980) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 647199) (lf 11543085067) (lf 647199) (lf 647199)) (node (lf 97318390292645) (lf 1053936877918584872) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 981896877409255500) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 7969885233938512265236) (lf 974947) (lf 974947))) (node (node (lf 116558702747794) (lf 14228185172) (lf 116558702747794) (lf 116558702747794)) (node (lf 101717107957927) (lf 128650377510952) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 128651317149802) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244303) (lf 7305703374689027883040) (lf 3244303) (lf 3244303))) (node (node (lf 720662262378037388) (lf 83571339755544) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1597507) (lf 102263037575220) (lf 1597507) (lf 1597507)) (node (lf 7181459523) (lf 891803990382395400) (lf 7181459523) (lf 7181459523)) (node (lf 3457353) (lf 8560145025396877279270) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 8781695128555888640080) (lf 1409392645)) (node (lf 127005875298467) (lf 85770363109404) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 126456320278586) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638233288) (lf 936849886958714892) (lf 15638233288) (lf 15638233288))) (node (node (lf 1695919) (lf 117657073008692) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 12214255656) (lf 7449468971) (lf 7449468971)) (node (lf 941365585509941392) (lf 14228062292) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147495) (lf 1044925280483049494) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619768329) (lf 15301640203) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576115755) (lf 94566456131628) (lf 34638576115755) (lf 34638576115755)) (node (lf 12691760790363645214744) (lf 747678904554258440) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3244315) (lf 6494001601647080685604) (lf 3244315) (lf 3244315))) (node (node (lf 10805829787) (lf 102264782405656) (lf 10805829787) (lf 10805829787)) (node (lf 15369576643) (lf 116555749425204) (lf 15369576643) (lf 15369576643)) (node (lf 195720049893412) (lf 104465953177608) (lf 195720049893412) (lf 195720049893412)) (node (lf 3375445) (lf 8560081977201117233194) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760605864921497911300) (lf 83571339624459) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 112160655638556) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634058124478159274122) (lf 954873079682203720) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130857655943338) (lf 1044916484389912596) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 11879587985) (lf 12214919222) (lf 11879587985) (lf 11879587985)) (node (lf 62125695688745) (lf 1053952271081603112) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134467) (lf 1035945570495938646) (lf 14430134467) (lf 14430134467)) (node (lf 206716307046488) (lf 972886377069330454) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1269787) (lf 125351842578443) (lf 1269787) (lf 1269787)) (node (lf 434205) (lf 112161729380396) (lf 434205) (lf 434205)) (node (lf 1558297154224275482) (lf 108856348950536) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309863) (lf 855785095276511268) (lf 3309863) (lf 3309863))) (node (node (lf 88521223381137) (lf 128653061865496) (lf 88521223381137) (lf 88521223381137)) (node (lf 47834058006599) (lf 1035953265466703924) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608643271) (lf 1044946171204288520) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162463) (lf 7674737344151785357360) (lf 3162463) (lf 3162463)))) (node (node (node (lf 81000834017446539126980612) (lf 102263909990440) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167055019) (lf 10470015004) (lf 129205167055019) (lf 129205167055019)) (node (lf 6376005711) (lf 1035937872975020104) (lf 6376005711) (lf 6376005711)) (node (lf 110621361574202983892762670) (lf 7674593213570546450452) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1220629) (lf 1053944576715079738) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 119854284357672) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 15436021862) (lf 52232775720983) (lf 52232775720983)) (node (lf 3547567) (lf 999900282681540634) (lf 3547567) (lf 3547567))) (node (node (lf 8043618171440365453450) (lf 8412417942723020161048) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819292335) (lf 94566456688684) (lf 12819292335) (lf 12819292335)) (node (lf 12913288357382577569822) (lf 936836688792256520) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3359031) (lf 8560054953404329705510) (lf 3359031) (lf 3359031))) (node (node (lf 15235080355) (lf 837755296490520604) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 112162400469046) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394278) (lf 7010429357724455305228) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391851) (lf 972886383511928902) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 7969930297422576746566) (lf 1335431)) (node (lf 56627600613411) (lf 774704905868115996) (lf 56627600613411) (lf 56627600613411)) (node (lf 119311039013063) (lf 900822188109135930) (lf 119311039013063) (lf 119311039013063)) (node (lf 66527500738601) (lf 828753600296828940) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1187975) (lf 94567329038380) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 102258474123304) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843434573) (lf 13691125836) (lf 62127843434573) (lf 62127843434573)) (node (lf 811059) (lf 8560226080294565445652) (lf 811059) (lf 811059))) (node (node (lf 47830836387863) (lf 116556688949259) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505322663) (lf 8456634408) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568621101254) (lf 693631310173929480) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3178773) (lf 936849888300892192) (lf 3178773) (lf 3178773))) (node (node (lf 87971467526284) (lf 8412490000317058220056) (lf 87971467526284) (lf 87971467526284)) (node (lf 11880144581317376917571) (lf 1035937872303685684) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 15369789603) (lf 999890383049900040) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 8560181054193896308774) (lf 3244363) (lf 3244363)))) (node (node (node (lf 73735) (lf 83571943604235) (lf 73735) (lf 73735)) (node (lf 1035927981061849222) (lf 819740902544556060) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416455883) (lf 12483280954) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076604459) (lf 7674737324360576057356) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731789) (lf 1105972) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 954865381221548072) (lf 11879702699) (lf 11879702699)) (node (lf 114912656949392) (lf 1053958868554301524) (lf 114912656949392) (lf 114912656949392)) (node (lf 8523800663) (lf 936839987327189014) (lf 8523800663) (lf 8523800663))) (node (node (lf 48930482233365) (lf 15704342535) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015911276699) (lf 819749698637578284) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441764505) (lf 891794094777597960) (lf 119311441764505) (lf 119311441764505)) (node (lf 3178785) (lf 7969741127546529169444) (lf 3178785) (lf 3178785))) (node (node (lf 14966579355) (lf 900803496814116888) (lf 14966579355) (lf 14966579355)) (node (lf 14295867593) (lf 1035945568885194804) (lf 14295867593) (lf 14295867593)) (node (lf 127558718603428) (lf 118759604551688) (lf 127558718603428) (lf 127558718603428)) (node (lf 3359063) (lf 1044936280029069354) (lf 3359063) (lf 3359063)))) (node (node (node (lf 106507) (lf 837755296490422283) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 954848890426392604) (lf 1400875) (lf 1400875)) (node (lf 1495239061920104460) (lf 981894677446475848) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856929895) (lf 828750302298767380) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1204243) (lf 1053942377691824182) (lf 1204243) (lf 1204243)) (node (lf 91882494582086001678942224) (lf 13690830888) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8043744303020015894674) (lf 14630649946) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1720444884563509310) (lf 1044949469739221014) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 85232590957989897410068490) (lf 1053968765970890854) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576148527) (lf 117659287601196) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245066907) (lf 127550328324104) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195179) (lf 1044936279626416164) (lf 3195179) (lf 3195179))) (node (node (lf 725166411895472272) (lf 8486529178191163850776) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 98530627489893313900199942) (lf 1053968763756265524) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 999917870841004040) (lf 131407277777063) (lf 131407277777063)) (node (lf 3318163) (lf 7969930285327948841008) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112711552868493) (lf 1105960) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913991695816810634) (lf 8634112140179386712092) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731147) (lf 1053952272424058952) (lf 7449731147) (lf 7449731147)) (node (lf 131407344877742) (lf 7305703368091958116372) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801155093) (lf 102263037575179) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187605) (lf 15704342568) (lf 3557187605) (lf 3557187605)) (node (lf 52232641372183) (lf 15704506474) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 8191327230915257237530) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 702645112806801432) (lf 18143888236557) (lf 18143888236557)) (node (lf 860289795624386718) (lf 1035927976698888244) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122610177982670) (lf 1071944679626637320) (lf 122610177982670) (lf 122610177982670)) (node (lf 3178813) (lf 7674638259462424887334) (lf 3178813) (lf 3178813))) (node (node (lf 1351717) (lf 10469310492) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 119858981978166) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 7969660049559096819724) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244399) (lf 936859785516154954) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 286725) (lf 3408241) (lf 999917876880851032) (lf 286725)) (node (lf 55528894341157) (lf 85769960357916) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964745) (lf 12214796342) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273498665) (lf 936825693675896844) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918828892453707914) (lf 128652189450280) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3288703019) (lf 85770363600924) (lf 3288703019) (lf 3288703019)) (node (lf 14027448519) (lf 8486457149184428113996) (lf 14027448519) (lf 14027448519)) (node (lf 62129856913489) (lf 936849887495585812) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 86321931657363) (lf 13422878792) (lf 86321931657363) (lf 86321931657363)) (node (lf 30239992635415) (lf 125351842578472) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110882003) (lf 1035953266674679908) (lf 122610110882003) (lf 122610110882003)) (node (lf 3195149) (lf 6494001599448057430048) (lf 3195149) (lf 3195149))) (node (node (lf 2214830101) (lf 837753097467265048) (lf 2214830101) (lf 2214830101)) (node (lf 1564849) (lf 954865381221548084) (lf 1564849) (lf 1564849)) (node (lf 1004422578034032798) (lf 972867685371379720) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3457347) (lf 909828290939273254) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1335443) (lf 3506553) (lf 8191291228506517274698) (lf 1335443)) (node (lf 56628540203047) (lf 963856087936040988) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638143177) (lf 954865383100809274) (lf 15638143177) (lf 15638143177)) (node (lf 66527500509225) (lf 7969759128750899150860) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1433739) (lf 102258474123275) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 126450682724392) (lf 1433647) (lf 1433647)) (node (lf 12396576851988690042896) (lf 119860995244116) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023603) (lf 891797393312530454) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546404981246148614) (lf 117656200593419) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1107989974287311014) (lf 954857684640104492) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 48934106603545) (lf 891789696731021320) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211543) (lf 7969885240535582031904) (lf 3211543) (lf 3211543))) (node (node (lf 6375612447) (lf 1053925882802372632) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 981896874993221684) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 101166881308680) (lf 15772442787) (lf 15772442787)) (node (lf 3457357) (lf 8191327237512327004198) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1630343) (lf 1105931) (lf 1630343) (lf 1630343)) (node (lf 57727112241189) (lf 837755300114546716) (lf 57727112241189) (lf 57727112241189)) (node (lf 129206509461699) (lf 1035930176393625658) (lf 129206509461699) (lf 129206509461699)) (node (lf 13355938164155175485482) (lf 8191327223218675843084) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5435957257) (lf 128652189450292) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 1053944574500093992) (lf 12819226795) (lf 12819226795)) (node (lf 5839151171) (lf 981902374967394390) (lf 5839151171) (lf 5839151171)) (node (lf 16577781975) (lf 1044931877552914454) (lf 16577781975) (lf 16577781975))) (node (node (lf 119309428007061) (lf 1106040) (lf 119309428007061) (lf 119309428007061)) (node (lf 104466155389082) (lf 8486340038001930223660) (lf 104466155389082) (lf 104466155389082)) (node (lf 977398781112287384) (lf 1044916484389896200) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3195173) (lf 828759099465662500) (lf 3195173) (lf 3195173))) (node (node (lf 10625473221738958618640) (lf 954846691403137048) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125358017413314) (lf 119855223881780) (lf 125358017413314) (lf 125358017413314)) (node (lf 57731273252903) (lf 972881979022753800) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227993) (lf 936849889374634032) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1269899) (lf 85769423388683) (lf 1269899) (lf 1269899)) (node (lf 102816082665643) (lf 963856090620674076) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082829) (lf 13422755912) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324327) (lf 7305649324896429572116) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5570224147) (lf 963872580610506763) (lf 5570224147) (lf 5570224147)) (node (lf 97318457409680) (lf 14227767336) (lf 97318457409680) (lf 97318457409680)) (node (lf 186922882998292) (lf 126459138850916) (lf 186922882998292) (lf 186922882998292)) (node (lf 3252619) (lf 7453205266386399789082) (lf 3252619) (lf 3252619))) (node (node (lf 120409073885339) (lf 128652189565034) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823216672799) (lf 126455380754476) (lf 69823216672799) (lf 69823216672799)) (node (lf 122060489179290) (lf 936833390257324040) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178801) (lf 7969930278730879074340) (lf 3178801) (lf 3178801))) (node (node (lf 3422904355) (lf 1053925884144992280) (lf 3422904355) (lf 3422904355)) (node (lf 127007083520195) (lf 8053981236) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526567) (lf 5682263784414951669772) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424613) (lf 8560289146082511536176) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548875) (lf 3506545) (lf 1071984267011932264) (lf 548875)) (node (lf 11544076450) (lf 7379472334386467536924) (lf 11544076450) (lf 11544076450)) (node (lf 57729796874249) (lf 1053942376819408950) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755017) (lf 7305631306099873546252) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 385035) (lf 94567328546860) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 981879282806915112) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 119860458373196) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792662138960) (lf 7305766418486741418004) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 85772108734610) (lf 13691314252) (lf 85772108734610) (lf 85772108734610)) (node (lf 11437512784544503578646) (lf 126451354222632) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804250415303) (lf 126451891175526) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326221) (lf 8560036935707285307424) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397517) (lf 1026904284635398168) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515681) (lf 1053944574500094004) (lf 1515681) (lf 1515681)) (node (lf 7181492323) (lf 792724797103849480) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 1044936279760633894) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 3416479) (lf 8191327260602071187536) (lf 872488965)) (node (lf 88859811120685952419553286) (lf 1053928081825628188) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829174317131) (lf 981886980865081402) (lf 58829174317131) (lf 58829174317131)) (node (lf 128108541542600) (lf 7969786150348663422988) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1695879) (lf 112155286732811) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 8456142888) (lf 7449485359) (lf 7449485359)) (node (lf 114912858317001) (lf 126458065109076) (lf 114912858317001) (lf 114912858317001)) (node (lf 135255098540210) (lf 972865486348091414) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 18143619768341) (lf 119855223881739) (lf 18143619768341) (lf 18143619768341)) (node (lf 1531963) (lf 1053936877918650412) (lf 1531963) (lf 1531963)) (node (lf 48933972287513) (lf 693635708220506120) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326231) (lf 8560226086891635212320) (lf 3326231) (lf 3326231))) (node (node (lf 4228112407) (lf 100065759117336) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 14227767348) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339044) (lf 972874282441244680) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244369) (lf 8781695105466144456742) (lf 3244369) (lf 3244369)))) (node (node (node (lf 40134926082057) (lf 10200743947) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786647049) (lf 8486403079600620503068) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634004080183119200394) (lf 112163608428616) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 129207851638955) (lf 891794094777614356) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10805715085) (lf 8456142859) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 954873077803057192) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 14362214486) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264484952) (lf 122058139484182) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 972878685320454292) (lf 1032203) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 483373) (lf 837764097147093036) (lf 483373) (lf 483373)) (node (lf 52232909905995) (lf 91262015422472) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211559) (lf 8191147092427720228900) (lf 3211559) (lf 3211559))) (node (node (lf 88521357631641) (lf 119856968712216) (lf 88521357631641) (lf 88521357631641)) (node (lf 1630279) (lf 917556) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 999907975236206600) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440987) (lf 7305766433879904206896) (lf 3440987) (lf 3440987)))) (node (node (node (lf 42334217805837) (lf 3489988619) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167038635) (lf 128653330300956) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 1026930674257133640) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 6494001592850987663380) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013756563) (lf 12482723851) (lf 12013756563) (lf 12013756563)) (node (lf 3691405347) (lf 14362001448) (lf 3691405347) (lf 3691405347)) (node (lf 118761551708308) (lf 15301853284) (lf 118761551708308) (lf 118761551708308)) (node (lf 3350935) (lf 7305703371390492999706) (lf 3350935) (lf 3350935))) (node (node (lf 6862900449933387776138) (lf 702645108243398680) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325111) (lf 11543756844) (lf 12819325111) (lf 12819325111)) (node (lf 69825364451359) (lf 101165807435784) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326257) (lf 8560289139485441769508) (lf 3326257) (lf 3326257))) (node (node (lf 15235063971) (lf 774704900767809564) (lf 15235063971) (lf 15235063971)) (node (lf 127008023044291) (lf 109963377180726) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 6272559594774731063308) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424615) (lf 972881985465417790) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473779) (lf 8560181067388035842110) (lf 77978150488493595035746308)) (node (lf 15302230181) (lf 8486276978811053899804) (lf 15302230181) (lf 15302230181)) (node (lf 14027399367) (lf 8412616119798322495546) (lf 14027399367) (lf 14027399367)) (node (lf 62129454227529) (lf 7674584201973245181964) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 647215) (lf 1026915282369413164) (lf 647215) (lf 647215)) (node (lf 97318390292621) (lf 94565516541992) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 125358016593996) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 8560181044298291658772) (lf 974931) (lf 974931))) (node (node (lf 116558702772373) (lf 14227767307) (lf 116558702772373) (lf 116558702772373)) (node (lf 105015777091751) (lf 128650914381864) (lf 105015777091751) (lf 105015777091751)) (node (lf 999917878962176198) (lf 8456700016) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3260687) (lf 7674638256163890004000) (lf 3260687) (lf 3260687))) (node (node (lf 87971467575444) (lf 774702702281457688) (lf 87971467575444) (lf 87971467575444)) (node (lf 5033746499) (lf 954873077803057204) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 909818389160312840) (lf 15504023779) (lf 15504023779)) (node (lf 3490121) (lf 7453376409769309945894) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 8560289168072744091736) (lf 2483134469)) (node (lf 127005875364007) (lf 100066027552796) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 128655343566906) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 972878683977744396) (lf 1925227) (lf 1925227))) (node (node (lf 7600842271574581133446) (lf 119852807651339) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 100063074762792) (lf 4228243495) (lf 4228243495)) (node (lf 941365585509941392) (lf 14228111444) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147479) (lf 792724797103849494) (lf 8121147479) (lf 8121147479))) (node (node (lf 48930482233367) (lf 15435874311) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638576050203) (lf 6863008545114027376684) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900403601495359512) (lf 792714901499052040) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3277083) (lf 828753601907441700) (lf 3277083) (lf 3277083))) (node (node (lf 12819112095) (lf 837753101628162072) (lf 12819112095) (lf 12819112095)) (node (lf 14295867587) (lf 116556286296116) (lf 14295867587) (lf 14295867587)) (node (lf 15638241507) (lf 108863999754248) (lf 15638241507) (lf 15638241507)) (node (lf 3391829) (lf 855785095679164458) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760605869319544422404) (lf 85771235426332) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10920940892388331929636) (lf 116558702215196) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1679437) (lf 117661166649416) (lf 1679437) (lf 1679437)) (node (lf 129207784521898) (lf 7305604288900155785236) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14027071633) (lf 1026920779927552054) (lf 14027071633) (lf 14027071633)) (node (lf 62125695672361) (lf 109958679560232) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134419) (lf 125358956118106) (lf 14430134419) (lf 14430134419)) (node (lf 69826438225983) (lf 936859778536783894) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738740763) (lf 125353654616164) (lf 50031738740763) (lf 50031738740763)) (node (lf 368669) (lf 116559775957036) (lf 368669) (lf 368669)) (node (lf 1558297154224209946) (lf 114354578178056) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326247) (lf 891813892295540772) (lf 3326247) (lf 3326247))) (node (node (lf 10805813401) (lf 10201464856) (lf 10805813401) (lf 10805813401)) (node (lf 56630151028807) (lf 125351842578484) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608643239) (lf 972891874627551240) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211615) (lf 7969885249331675054128) (lf 3211615) (lf 3211615)))) (node (node (node (lf 81000834017453136398098442) (lf 109960491499560) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 129205167022243) (lf 1026906484464451612) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449747535) (lf 1035937873511891016) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994831) (lf 8560036929110215540756) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 46732801122323) (lf 102262098051083) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824099) (lf 119854821228584) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 15436071014) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 1044936278955327514) (lf 3383707) (lf 3383707))) (node (node (lf 8043618172539877081226) (lf 8486204919017992585240) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819292319) (lf 837769590141796404) (lf 12819292319) (lf 12819292319)) (node (lf 12913288357382309134366) (lf 972865486348091400) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3424567) (lf 828759099599880230) (lf 3424567) (lf 3424567))) (node (node (lf 12013887651) (lf 900805692213231644) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 116560447045686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8781695141208057757862) (lf 7305577262904345001996) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3441003) (lf 999907981276201030) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 8191291226307494019142) (lf 1597575)) (node (lf 30239724216359) (lf 774704906270769180) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035271) (lf 112162668904506) (lf 128107132035271) (lf 128107132035271)) (node (lf 57731139051561) (lf 7305658327697637818380) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1302673) (lf 94567329103916) (lf 1302673) (lf 1302673)) (node (lf 96768634470564) (lf 116553870114856) (lf 96768634470564) (lf 96768634470564)) (node (lf 62127843434569) (lf 13691191372) (lf 62127843434569) (lf 62127843434569)) (node (lf 679987) (lf 8191327227616722354196) (lf 679987) (lf 679987))) (node (node (lf 47832447000599) (lf 14362402902) (lf 47832447000599) (lf 47832447000599)) (node (lf 855785096552530086) (lf 8456699944) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1108007568553951430) (lf 720652908340805640) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195157) (lf 972878685319921696) (lf 3195157) (lf 3195157))) (node (node (lf 1302559) (lf 774702707247513624) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 109958679560244) (lf 1630403) (lf 1630403)) (node (lf 15772475619) (lf 1044926379994693640) (lf 15772475619) (lf 15772475619)) (node (lf 3342667) (lf 7674755353052736733222) (lf 3342667) (lf 3342667)))) (node (node (node (lf 188423) (lf 9060024331) (lf 188423) (lf 188423)) (node (lf 1035927981531652230) (lf 7379535384781250838556) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129206509478091) (lf 8486529196882861523002) (lf 129206509478091) (lf 129206509478091)) (node (lf 1630363545429098570) (lf 7969885229540465754124) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 3288473613) (lf 425995) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 981886979388424232) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1053958869493825620) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 1044926379994693654) (lf 8523800631) (lf 8523800631))) (node (node (lf 48929945329673) (lf 15704580202) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015911211163) (lf 7379535393577343860780) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441666201) (lf 909808493555515400) (lf 119311441666201) (lf 119311441666201)) (node (lf 3211553) (lf 8560036937906308562980) (lf 3211553) (lf 3211553))) (node (node (lf 14966841503) (lf 112160387203096) (lf 14966841503) (lf 14966841503)) (node (lf 15369609417) (lf 117655261069364) (lf 15369609417) (lf 15369609417)) (node (lf 1892455) (lf 122058139484168) (lf 1892455) (lf 1892455)) (node (lf 3408215) (lf 7453376411968333201450) (lf 3408215) (lf 3408215)))) (node (node (node (lf 221195) (lf 900805696709787676) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 954848890963263516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495239061920104460) (lf 125357748158536) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826572574827) (lf 7305631310497920057364) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1543675923) (lf 100064887177270) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795094032) (lf 1035940071326973992) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1744981) (lf 14630715482) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 999917870841004054) (lf 3162371) (lf 3162371))) (node (node (lf 102815008792731) (lf 126453166243942) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823216705591) (lf 963864885774172204) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245001371) (lf 720660604922314760) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244331) (lf 7674737337554715590692) (lf 3244331) (lf 3244331))) (node (node (lf 1335331) (lf 1026904285441196056) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 126451354222644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288199) (lf 1044953867785797640) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342687) (lf 8560226095687728234544) (lf 3342687) (lf 3342687)))) (node (node (node (lf 112711552966797) (lf 327691) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913990596238000266) (lf 1035913683719208988) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989319) (lf 109959216758856) (lf 6375989319) (lf 6375989319)) (node (lf 1076488969238724782) (lf 7674638249566820237332) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 46732801187861) (lf 102263910547514) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557072917) (lf 917544) (lf 3557072917) (lf 3557072917)) (node (lf 65427317907479) (lf 983152) (lf 65427317907479) (lf 65427317907479)) (node (lf 3260681) (lf 8560262112390119358490) (lf 3260681) (lf 3260681))) (node (node (lf 2214830107) (lf 702645113209454616) (lf 2214830107) (lf 2214830107)) (node (lf 12819308721) (lf 1053942375476805684) (lf 12819308721) (lf 12819308721)) (node (lf 1004422578034032798) (lf 747687700647411720) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244351) (lf 7969786164642314584102) (lf 3244351) (lf 3244351))) (node (node (lf 55528088969251) (lf 1026906483658653724) (lf 55528088969251) (lf 55528088969251)) (node (lf 48933703852103) (lf 125356540198966) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908841) (lf 8191020978444014092300) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 999910180299456586) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p42439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x469602282bf016d468e8a181caa33f06ac02f919ea3430c243aa519f81c64676184913ea327464c22a519b805e01d28ccc6fd0ebd461e0628479230d428e12482df214643c28cac471007a0e5c8ca5197807a465620183dea323464404c5193803e02da8c8c7150dfa015238dc71b0131463e01e81350249463631e843aa3170c0c11c51898dfa1eba8c3c25508121b9e01e86e694b704d452d51858e2202628c1d0f50455204e41788130d41460601e8245006601428bfc6fd0ed545f609a80c304920aac3aa5103833e45f23aac03d22521f743aa82290022001c8815129807a1c043969128a23b4474117517d8dae0daa3c0c7ff0f01441604c9105039545ee07181a900c20cdc184815922ca45e68908734a213005c04c91090dc51d8e3ee8762a2ef084c8bac1eb054145ce21383c48f271e143c94a3f869a28fa88cd119013145c614c916f83d6083a389c7130131442e19b80992216056283bc099095a41dc388516da2860712889c1e9222545ae1a68c42a2d300f405d807100a6459e37e8708a2cb038c091425f866e097a405c0451015458e26184e0a2c3018412f515fa2ae095c8aec7591049456e1a68b488ef720bc3bd4a5b807a030c0d181c5024629168908740938b1ecc3c2870e8e1b1d8c3ee870c934f0d34522408180ca034414d80808dd71bac3d9497992f2269c5d980fb145d25e64bc80f901fa296a4bcc9c501fe25e28acc2bf04711d664068758a1bb130c29890dc8de71bcc3dd480b857e202a8abc6b30da1455641a87cd905e1f328a9c41f096d208641188208e331c6404c47b7905e1eda850cac7069a2aa23adc75b21420b6a8a8c1bb06f9453e3019064906320cc41890d6a29b122c05b514b892e160a506c34d141919ae02087170ea602643358230a29320ac3ad5147869a2cd28a2c1e50b9608c23a8c81b0ea1450e3a086fd90361bf289ec041049244f28a0c135038944fe01f8099223e04aa3b4c0b306f91d763ae876905b944f601880508e0f20b4383513ba1da0b7287dc6a121f61f8a896c0610082079489682610e9e44e6416875ca23b44743a85137808244b288cc71110561c123a6c06501011bbe3c986eb81321bbc38d46e18e9a1d5437086eb0df21e4488c51358e2a0262373c0990e221c5437086e70df21e3488cd11900a944ce40d878ca2631d543ee8790a25f123c2c3512d83ca08aa895c39709fa0f8a894c051000a048a893c07105b61c1c3b4c82d0ed144960358485016d448e88f8098a237446c04c512190361ca288fc729223b206c38a511b8e2e4264091476d8dd61db288cc00907bd1c964158724a22f00fc01980c3026a445602890eb813243ac37c51138596011418b82388e6f1ffc39b50ffa1fe1d32888c1a90245443e1658324a21b20ac3a64733905a1cca3c4c82b0f11442e3999109905a1c4a883c73d038d4416875873c82e7019c0b9472b8e561ffc3a9510382460144880c72521ff20ac37c50fd8e7e1c7e416871ea1f720cc40850f380d243ca845c06b211543e63758754a1ef20d43fac82f0fe943d63aa80990dd61c62879c2c704f943c60f28228a1df0b6c876c0990ece43ae4158710a1d3027c050837ca1cf0114165880b83d208e2378c6f11015439635986db20a7414c36750e38056083a0bbc06702ed415e3599056a1c3148436947798d960cac17983228deb1bd43bc50df83e607d435750dd89c6436e3dd86d30de71bcc41350d9a19a1bde37b8830a1af1acc36e50d5903e1dc641787708def1bdc40e86d2a1a71acc36950d1a11e00b2867c1eb0421433635f86dc8eeb20cc3ba50cb899614f4864c10d09dd431e26184e2a18b047c18750c385d6088c1864815902a1a823dcc8230f7143063da87cb90661f2a3dec8330f7942fe1a2834705ee09ea85ec027005216a285dc1d900f6066285cc2c704f12016162827a897b1b64347883110662012259c4b3014612f285bc523216b130427050b380520f12858c1ed03d60d22857c345069201a40f582c704f541ce1d39072a15b01ac24683a708a942ae2ea86ae880b10146eb84011b9910162058ddb080a372a854c10f214f009c10950a585ba428e3a690a190561d9a84fc0a301660772205c40b07fe374284ec04707ea1b1c1f9400180120014000847307fe13dc1ee812521371e3c84cc7ff0e55425e1fa90958baa177c35750938372160a848c0a9015e00b2847c1ed03de1aba28bc6c70a2e011c24683f4a11b011c24683f2a117123c22a50898286043a843c1490a95421624b80b6a10703b426e50818d461aa428c507f837215fa83ec029022941ee0a2854a8fab20ac3ea5079891212ea83bc82b0f5541d61618682a0e701ac246844c8a3b14743528516a0e3122425d809f0b0541be0dc81dca0db146428b86c70b0141ae03583a120d516062438047082e0e7c1fa457d8b0202cc2be506b88ca1214226506983e209e2833c4310c85419636885af20c7207c3f2c82f0fc9418635686a503760c8a82fc4310ab141762f79042a0b703b40788196a0b31acc2fc85fd0bfe196c82bc6d120ab1b6c829c81d20a320cc418504f8d6e14ac369504d81e205c2825c6a90d4a17e42f982cd047141266598525199d411e35c86d2a08b133c268802ca08707c41628240a08313142a9503f97f214a45f7503d8446095a81dc4a1193d) (q (ReplayFast.packedGroup 6 0x46aa92bc16f02e603c42b1475d850a078c3ae5255805e05f4039513d8b4e44f2929c5e50bd61aba1d5c5a90d5d0ea61d583a90d5d442e03082b3221543fe87f822aa4a30c248b2872b0451493e18480df21e21cac091524da3360f12925c48707e949262618552a16342c4109420986aa0822923c1e12302491687f8228a26344c4116410386a6040a921c41b07e949060be81c4a47f11d43fc523da2ce01ca91dc70324731ecc256523785860b9a91ac2b5226948ce19b82b30e624524918801104c948c619b81ab02b148be1788348a45b0dcc05b522b858206fc8c55085837e4212914c6830d02489e2cf8656a44b071c03987070e7d488e24b92068efb0aac2e286890cdd0e761ce877ca10b0b3c84252218b32195a898d13107c1487e8b68058a43b124c1f9519f8dfa1c84890919f00a5486e23683c4a433121c1f946e9824a42643745217890e12d290ac0cf0975484e2b48586a4230e7c1e2520f80560f1a905c7f90e361be43c9920aa41b398437c9149050e0982905c05500120f72852c2ab0b8a1a24852822aa41313f409551078ff2441a903c2cf0d054816858820ea40705e408a520189e215fa8ffc39f07f547f61418084a32f1d448cb51fb89e216fc1fd51f9865e05628fbc6fd00a947d624a91f3873e0fd28c3c0c5081a461a8f8c2cf23df125405b475d85521d7413051ed873e106c1e451eb8f56129a8f4c5bb0791479e3929110a3cb1c2c8f1c7430389472e069846b010946e61cf83c8a35701c438682608eb7018414281e30eb5467e08285230249466e1d283a30d5d465e0d684752269463e0d687f8a31b01448809110a30f1a2c23b84a8a24f0aac12180bf006e0a3c893518581ae12d28c1c42107f145f609a9110864f0d34081431f863e1a9c1935169845e44c41ef47618ec21e041b44715808a1c523adc2a90eb5449e02e91268e53017439451458082460a88ec041223919ae15c866aa12f011c84b512d80c6461a377c4790ddd428e15590a28dc3010c37051178346445a28bc5170a31097e030825ea25711d42564833855a0b7a417c063231920b603191aa90570adc8cf48238086451240dc47b2255206602e9168880b17fc20248178346472a40ac047237120460d1918e901b068c8be480388e6465a400c05d23351ffe158912c881710342054055807a0152028c03d00a1015e01e805680a700f40294059807a01620acc05f02b108a6020822880eb017403a426180c209820adc05f02b5057602f815c87bf010c1ef407180ba01c221bc063086d0f7602183dc87c7010c1f143e180860f82116c041045908c6020823084570104115422f808208ba095c03f0255049601f8124824f00fc0934129807e04a2091c03f024510d603184348873018c21c407380ba01ca03bc05d00ed099603082648877018c21d426380c2098a3fdc82310291fbe41187ee8f83208c3e0477790461dda3f3c8230fcd1e8e41787a28ecb20bc3b246e590361b923e3c81b0f8d1d2640d87488e43206c39047f99056461236fc82b0dbd1f8641587fa8f3320ac3cc47d38fc21f4a3e1c7e10f851eee3f087ba8f531f843d447978fc21e5a1cec80d07391fce40687f88fe320343f847a7901a1e9a3cac80d0f291fa640687e88ddb20cc37647eb90661fca3efc8330fd51e163c288028fbb1e143ef47b38f0a1eca3edc7dd10011d2e3ee874a8f931ffc3ed47878ffe1f223a1c7ff0e851b8e41686e28e8f20b43a346a190321a823bec8170d411bb640886a0873b1e1c1ce43598efa0d6200bc6ed002d1ba637480168dcb1b9400b46e38dc6005a36fc6df002d476e061803d23b5478619b81ab05660da2878c04121e14446071803f2221475e0d091d6a35f121c8d75159808a4562402c069100942e603490b8a3bf035c83c444d80d61132043c065010d02160328084a0bb011482e4239808a08e2227c06b089d114e035845284830114120423d808a08f211dc045047508fe022823e850301a4140427980d209e213dc06904f509f6034827ca0d301a4834427f80d209fa1fac04707e9020e0328082a09b019c826417180ce05c20b7c06702dd05d6033817487ef011c1fb43f9808e0fe21f9c04707e542361d3908ca0870114821475b8eb609828eec141038d476e8b68050a3b30a0c10751d780be03840bd8158a27b16940164e61818a44f2708ce1102fa05ec6fc4e119c22060473051d5855a032416d4a45948a07128b2c1ab00820c248b243fb808e0fea8e9c5830b0a47462698568a39f44a43c1c7dd0f051e7e3c2879e8e6320ac39851cd80ba02fc147803700e1472e06f812f0245472601483caa38f019c0de918aa38b03a401651c3840a41928e0c02b079546fe0f48212a37b0fb428d51bb85921a1238bc4930bf9026638b8098a2f701048bd51b981b2121c05b518b81b2446624480b68e53446403a4715807a026401e871510361ca48c58122a36f1a2c25451b580c244fa8d9c7890df11bbe01e80630dde46528d8c7330f15428e01e90a2a35f011420f85e307f146b652281caa3570e5c8c6511da23a0262878c2b121e146a63c5879b905a1e6a8d3c069057a02da228c06b08a11c4601e80990e2220ac37c8055000e460a88fc099223e04923c6c0990e221c54415881b0df21e34029800907b911560358454962b2c3c58a86671639) (ReplayFast.packedGroup 6 0x4aa9d8c43d24c14e369c6866ea75f1abc2488649075e113a9d6c7f30fa14eae022823b004602da9d4c81f273f1f942d652cd8d6a1b3a913c4cb21ab1b2c357503d8d3a0c023b9c58d0b591a6630a86990fd216bc34a869d0da2435418046998ee6209418086990da125960db930a92c31acc367495d810a06624a8c59904d2194a470c6cb0a29237e21f846c91bb197c2c692cd0c7d236632e858f0c7d235e03f82a0919b0ed401648c580d601a4913488b85a21a42441c8cd014e008c11c88f111224e4c054806b00ca01a4441862d244219fc15082a305a207f444588df1112257c4b28223114b3dcc7c3863d1f21222e0538023047222944b088e11116259c111865d1f21229646c86d1104a1d641a688a5118a40f44384883919a029c01182392726220c46f88892732257a441c8cd11224e4c035806500d24e7c46b88832442195c44082a1054619542c482d103fa196c34893a70b5d220e44180a9014e221c33f865d201d235e46c88cd11224e4c05480a700d601a446b8fbd20021b4440f87e511ba19fc4ae863d201d2376035806500d2488432b8951054616240fe85ae91af23340538023047222449c980a92732237446b867e91bb029c01182392732237480748d791ba01ac03280692442235c15082a305a207f434892d9274f1f9c40448dd80d601a432d865d0caa23729cfc8cd014e008c11c939312c22384445939984463e3a87fc6230c12220a466c8f1273223c44668623069a21c2454d0ff00a922469cf88a911214e96250868ea74701ac0338566a743008c11c539f869e4e7a350c6a10f7613829cdc0650042019c089819aa7274e4c478939b273f0d34447539d80ca01a4011821305454e6e1c69396a7330d34465539780ca01a4150539580ca019c0cd5393869e22a61a988a8a7231b1c8de538f8ce64e363ed8718a7170d7c82b48d98d721ad446c53898b1a16ba9c3c6230da14e16218863ea70710c42a950c580d6019c9c146c58d8a4312466c8cd11f54e0e2668568a703019403482a2a6ff00bc02845d38ba61aba435c35110d549e623c9278a6fb008c109537b8c3a185444448298d7220a29bcc6f5061d20a618786d30deb1bd44145377897611b28e8c06b00ce47429bac02f00a6459c40048cd869a23329b9c06500ce06629b8c6f309c54dbe032806703ae06529b6c0a701360b9a70ac1811c294dae16281f104754da68808122a6cf0afc9af53658d2a1a6c281536383ee07e4357536180c20aa438c535f83d208ea9aec479072e0f8c8d4843aa6b70e8c26583cb0c520f129acc0d909711b7e02081e10dbd490e1cf9242a6af11f41cb85cb07c54d56071911ea6a74b5c22a535180c611ec3fc534f84aa3e3a9a6c2b7036644d29a5c13902514d26068829701094d1e0dd9345867e05ba9a1c6bb0db54d0606a81b7016d4cfe06a933d837202da99dc2bd052a4ce60f58278a66f186c30a8c74a66b1824307860318d94cce3308c7e906320c440e53318c2a4cbe2da932da0c61b422d9c58d0b654cae94a8640a6531a44993c6f11049498e93183dca64b37f409c8de4a64745542aa5321808e147298fc0d7019e37ea93ac473080649d41f0531d8c7a1d7298dc02f26331164039470d85121c3298bc0e102624bfa386c0710e1a458298ac5ef04814c4e0d480e302b14c468c484a8a61f459c038530d818e11c488f530b80d20b1c05b5309a0d637e2983c65321594c1606f80e31bcd4c0e0778176a6031b8c37d511f807e447a97fc1a902b245e40925199a332458297ec28925f707948b052f98b76084a97bc5a125eb1b2435752f38146028434052f185ca01f415052ef8552078c1428260a5db12042e183dea5d71a2c16f52cf891a4b3a891c1a3224604a2974c33f21714b9e320835b04ba0d0a972c7d310761f443f9865f0c7e1a5436c52e381a20212970c36f05e20d0a86cc35f21b12f6603f819c954b4b845528aad0c322f62552c6230c2a2a92970cbe7155618745eb52df85820df296ed0510db12d3e5ca8353169d4b6e5c4835316894b662c585aea5af134c2b252d581d205ba969c65f0db54b463f98642a59f0e9c1fa52cd8b5a4b2e3f387f6a5634ac423052c988d24b1e1d083c4a58b133427752c38f6e1f942d6869b09c14b0626087b709c14afe365851ea57b0e8c1e252bb899613ba95cc6cb06454ade13783488c87197c32152b58b321942959c4450ac54ac63f587a0a55f059c2b252ad874200b2955c59d00594aa63db84e6a54f207c36952a58b3a166c01652a3899a158a950c06300c2190a94fc26f0ca54a760a38196a53716642de529984de0d0a3d3c7a70fa14a5e0f5827aa523018c0309290a52b20843fb529390421b4a948c58d0c894a3e176835f06714a362618558a5170b1c19f9150a51301043c8913321f24a1e89a800d04554a16031847d0ff14a0e03280cf016d4a0685d80b700ca066293fc39f08320fca1b6c33706d949f6383878aa4f7095493cc397081249de1ef9275a366015288cc1b901ae4462939c03f09fa206c84d812aa4e300d401f80bd24da205c937c7250e0949b60c28070a4d70ab41b452698b3e1942933c2ad24cb1c643c18368a4c746cc02952618af2134c2b1525f8aba413292ed1e500e1496e0d783090245483615881e52419496607481b5031a05ba8d5c2b103ca))) (q (ReplayFast.packedGroup 6 0x34dc2ff942b09da1e5c6a9854320f6152c1e484f10d8e35bc09685b70976250c2fe8dbb094a196c2398d5ba86643944a64d379206251c1fe942b1f363702481c3fd015e027420184091206511c25d90049207100c1fe80af013a0114a1584ed23d212ec43e8f89048a3d622e6cf7d07fa02bc0558d371ab6100c20484070b9a24e4a248585120517361fe80450b9a4f9c7d04d5b9a6e251c8498d5b1272183c9548dde9ab702bc0559449123e16146ad50939a6e3df405780ab008a17fc9548ddd1b36173449c94490b0917364a385cd0b961b3c40e92dd129934de4a389150a5a424c1fe804727ce101469b86d4a127251c48a852d1efa0ff4057809d08061024a2280af013a01148f484bb1f4234be6978f66a03f0ff431a4f9b8c42250a7bec9470732011c00e901f1f36126c84984ed07863d84499861b255240947be8dcc9c7f02ac04e8047028607740bc8193224e38fa849c49b128e011c00e89150a5a4d548498f60a6ab0ff40238045285636dc7c2840f1ff247a49f5887c9f370e64a208f9aa553251c1cc8533109a0434430835511793e6e1fe8047008a00747f98f991b9650ac7cd501f87fa02bc04e801f096a0f142768f61255214a448f940d0d961b1c80f52a987fa02bc04e84b5003e0f142768f61008e0074849cdcd1f3713247bed2f91a5e34ea7b0c047008a3e6c7be8f989a773d842068f5e89931324206840f2049132680e841120410e661fe8047008a007c1cc8e731a7a5104749840f1d2e13241e385bb255113261cc80471a7a34ec1cc80471a7a5104749840f081a251c42380c7008a39cc01d812d26aa424c1e1891f099224ca9aac0471a7a103c74b80451ce60ff48f492a99a5e399a69bd2a9103d132635b86cf103e20743f287bd26ca140c2d884c7099200cc0f0930123010e661fe80af013a0e6420184090bf60e641fe93e71a6d3516124887c9a6f100c69b4d3b909a013c43e4d379a6e4fa47344d37808a39d4697c24510f90e661fe80af013a0e64a10945087333514a298399108e04b427880451a6a34b469c83fd015a02ac01d801f28b24f9c6a0847307fe424c6a190870792141c2868d310b6e1abc0d180cb2866448c9aa8d3b060634bc19e837c87330e644268533128d0e662788d430a0e143469c83fd128e51046a0942108e61004a2e8d37285a211c1cc89389a6f032c0668d31071634daa2ecd2d035e068c69d83811a610e6669c9459008a34d4696803b28b60e646a482e90ba551660228d35056e0aac1cdcd3b06fe34da1ccd13522660f8c009839b073244fc1859458a8b7172c15c913522660f8c009839b073244fc185830728b31b3ca2bc6ed103951566a183ff1a81514e7728d44a8a312ec6a053fd8f1e44cc84c913500160492429c5970b791e5e0228d9b285636422e4c6a90d46146a08cd3fd1b3d039e3cb882681cb0aac01d87130e324f8437190f90b9a172407280e704521bb408c881d0d9e214aa27c55f0b0551363cd874ea8970adc8d054498d8e5032a23c3fd2855511625d90308bf712ec74e45f78bf61a8c2fb5443880e3fe2a14c3fd285151061fe93e6a3d3007c8f453e98b764fa2a1fc56302e13b9605780ab0b0938267048ee50302383a704c18502f63822a1ec6d50de642daa1dc7250245505e0238eab0262397a849c0af0a7a505c0a692c5212550e635986d8a86f16242d65435888a1942a19c309056e448aa18c4f10b0950be1f1942d8b7e18caa15c147285313b42a5542789d2150aa12c397086936e60d493549a3b347468f81811abd34760c2817b1a39210e02e8063108634942348db8a847447c422853d107950860238d47080234f293bc015000e49daa0fc0471aba10046aa541d808e35ec2008d70a837162c2d6411982360464884527da4fa01caa0cc0fd09cd505e0238ddd0806408aa0ad1810df2089c3fc5413808e01146ca8f39049e3dea7bec047008a0ffc2068d949e7701146cc8f3b049e3df2a08c243048a36baa07d17f05b9502605780ab008e1614a048582a81b011ca05c4cb0a35407e46a8939044621f26adc0471bba356c27b8dce9207011c28e80af013a12ec8178edb203e101c27b8902a813134c28d54079b7a04dc6a954059cba501469c812f1aa550166b78e5d9cba04d409d8e4c9cbb39740988ea8a80708c4395812aa803006c08953ff82623b2a9fec2431b614fee0b38196a7f335ac1258d6c9e0f093412a8f06a7ef0d3445e4e839d0634dc1268e6ea7eb011c7648db7026a3c6a9f9c249048a3d1a9f8cecb1b7604d478e53ef808e01149f6c5970bf14fae0238db7048a3d5a9f4c01d04254f9e057809d09754f9637f878f08060f740048052a7c7193432785f2a4d7069493553e185564512370c6e104554f7e35486ad03f54f7607780eb032d4f6e1788344a7b30ae411551f7894e47dc3d753d7a1220fd29eac49507e93c662f1935e9e1f3c641248f0ea7a719dc2cf85f2a7a3028c0508684a79f11a49e6c3a108994f2e070818102b54f2615780bf226915762ae8176a78f437c11c470d866e0a249e38159000a004438653c78e721cdc3b1870b04be001c03853c58aa20572386c2a90e194f0e0d480e302554f0601f81b10e314efe067818f0e994ef61d786aea777027404d92aca7730ac411853b7878e0f2c276842aa76b064496a53b3835e) (q (ReplayFast.packedGroup 6 0x39c072849f1a930e346a4449f893e027476a449f9b4a02ac00d81a302de0cbc09d80c3008e372c6c2849f1285372e03080631f7e3f4c19f8249234240426d2c04700360aac15b82b11f9e4d1c7d84d85813a1d3414181a301be04ec0618031008e00ec3fc871322361be489c80511cc2349c10d8d3d22c23ec26b2c17b02f204ec0618047013a011401d8e091dda3bc47538083034611a477c838d00c611c47778e61055643aa6a4c0e701ca04ec6a0c0f50296213269fd1671cc1349e9aa8047282609147a440e7808e35540728db701ce0e3c6b881a301be04bc09291210e820ff49f38dcb0196071c0bc81851a4e032c0238d550346037c09781250e5a1db484c80451b2a027401d874d050635046d28d3f052e127c6d58847055602626a0c0cb008e35540d180df025e049489087410e4e44e40228d950156006c15881e522c20cbc0e3816f02f6359269fc09d0e9a0a0c02280471b2a34f414b8d851b56090c15580c905b9240e0c289029a7b027414c874c9a6701840f286e2920702f403944ff8d960ca220ac1852449039e0238d5510f2105427f89471f36039a20ac04709e202bc05585851b9d039e36780e7082921e62948946908b02bc05686828f2f4c9c34745fb861220322e6c6c70a3d15de147807487af209436a439b8ae61f743974399815e027425a40e5908a0ff4057809d003e173407283c509da0e641cd8403081212d474e439b87fa007c1e284ed015e0274a1084b51a810e6642283fd003e03941e284ed078e17341cc80af013a16ec1cd853d096a0f5ca008d2c87af01142018e511cea39a427e8878873721141fe854907fa007c072884512060f1427483990ad6011c28f86cb06590396481884500361e5c0724225808a36640658d6a81cb0e6c2e683fd0732039427e93e71ca103961cd83990b9a11fc48183fd108a14840228577081217ec9f38e511cea06c41eb8dfb08d23a641cb838d1cfe018c1558249018a102401d942d226a04b4025913301ca0f8c0088225227d0f5e1fe93e708ae0f5c1c68e7e87af02ec01780451cea00ec00e824905560f5c3948e6905061bae2dd82108bf702bc04e85fa8aef02bc04e945087370e642e6847f1206211420184011a5a351c27e8d3d0aee16ec69983c328b234b40d8845707fa00ec1cd84a50196421c69844a58dd612aa1cdc4a5073515de02e80631a3211a469f439b808a34d40f094591a5a06c401d91350e361d443ee85771a924514118824306120e6a6a4c0af015a16fc33086831a9134f62e684030802407c6a345cd920621141cc80472882173474980471a7a103c74b8e7d1c9e06c423a80c7008a39cc1fe803b1cae3a5489a87510c6a16ec733824503c2445c1148e5f06120e047474e57808e34f42078e971cfa11d472780451ce60ff400f8e571cbe3a441e385bb108e399c12291169d23011c7278d3d026a39f40d880c7008a39cc2b5803b1e4e37dc2348e910ac64d4426686f923d246047334f27808e393c69e81351cfa06c423a80c7007601748824f1d8e86072a72bc54d008e34f473e8e4f036211d406383fd0076052472b871b0fba15cc27885489caf0274023805d00c6017c6fb8e911cae063c76ac469010539f602280471ce60aac15b8e7d06fe3a3a74ac0af008e01740318df7279e3a422e6c9030b9a2112742c6f30da938fe02386a90d46147a6adc0e70825240ea208845008e240c2768d391d0a100c7434903908a0e641fe8045007638fc23f8d5b1d0e36ec7658f89081206c427e900523d2240c7ac93f11e3a00cc12280c300a21be43c48725025220440058013282a0f8a6adc3991c7e0ff44228403080234e44818d6f0196240c6b78d5309fa06c400f83c508ae210c23f8d53008a3644290803b0a96251c096945b1ab538fe42280471d0a3fcc71f8903828a240a71fc0471b6e4fd47ab8f1a9b9b1adc3694d3b8de6138243cc24510f121161cc942928823a544228d3b281a34ec2b5932109e6247a69dc0470ad64c846e68d5509ea247a422d2a90ad64c8402388451ec234ec2068ed31faa13d4a154d3b808e13247b0801d203a3f5c76a847504920aac97c8d3b1c7e3c9c4239116908b15ac9908045003a11fc9ed8409080e100c7d08ed91fba4be40d884fd018a0924a228f67108a04b402581e127c20f4c072544588fe00ec0d884fd108a50b6062824905561fe488f86f9000a0142a15c24910f13a56023942b285a3a542068e92a85b101c2018e9aa857011ca2a8d3ca8530ff4057809d071a12ec954c047255250a42038403200550a67fa840d1fe54fae02393db080a4fac1ff8ddaa7b7101c9ed540d8ad64c846ac940189fa247a9f5c047080a377a9edc403081240c29b2c1e5228944de1589136a48f0914923535585a20924a0952dd9062455a954c0471b6e36f41ff8dba87af0aac0f0828f0e5201d41eb870924071d44115517b82fa45ea849c1370346072a6c6c04505560aa46c64f7d82ce4f6a7abc3fd0186011c022801b0806103c7648ff91f0a068c8f48f5723021bfc3a19203038d34de78e84031e35240e27694008b9b13b42e6479789da051c08945cd828e50021ccc399128e3df42e685210f2e24e41ec860f0d6a247c367881f0f6e50a4290853d09ce24523cbc5cd0a423df44a3884707320ff4057809d008e011401d801f1206) (ReplayFast.packedGroup 6 0x1b7e01a854d01be35d40d18185020a1c7439287310b2a056c6ec855f1acd105624f838d108e11a422b83fd107a0e6410d849f0292039c07280f50156006c20a8d751ada347c239941d019a1b7c0d881a91af2357c2af819d02e11b7e01a80451ad60aac01d8729051e4fa46b4441588d2115c1fe883d0732086c24f8149025a039406f80e70156011401d801b034610546948d211a4611cc06582ab08660f4c27e81c71a5605e468e84c78abe05c220ac1a3025a039401a80bd08290e6623283988867068c064911e87ab45843b1936087a71d0439e91210ff20f5409243d1817a497210fc38d093d086ea2080e70812100c0728031107a127c0a4812d008a1c8c061821b043e3e941e88051071a4fa479d43d18806011401880df07fa02bc05586f90df61c943cc871f0b2a20442638fa309e20f441ea845708d215fc7cf854d0869087e06184030076087c1e98433230234ba219c03b043e0ff4201803101be1be437d87250e3e204426383d108d20e347ed8f4b00c61b7a1e9c03b043e100c20493e9071a3f7a10fc1a30186037c730824905561be437e8725221a20441ec83d5250d086e201840907a6086c9f48e4484371024201804504364fa47d2421b830a0174061803100760074693805104361c9c38391d900e1086e0d180c30062037c40b8811043e086c1e883d522110f4e06f83d30186100c05780ab008a388470b91810df21c942ca88112862390a1e9c0c307fa100c01880df030a0f4c6a0843300a135061c68f3a87a7030c201803101be00ec1e98d271cc234be1c68f4a9a4f06140d180c322d90f4e02e83d28e470ff420184090062037c022803b1e1a3cbc3918e1300ba02ec9f48f0307a707841e9918107a24c02391c72327d23c0a391c0451e1a00c401d824503c21c8c234838d1e563c5c0318397260239821e9c1e1048a017405d91810df21c9488686df024a0f4c049822a90f313743574841830a05ec706483d87fa02bc04e84bb01ca20f40738403080e03d41fe93eb1a4e2104023851d015e02ac43c4841808a21047d04d2781ce20f42018407008a3e849f580e501ea0ff405780ab123e13f4817857f258a21068f48d2e907b039c07280f5107a13dc420891e90f34b142c14841a57624542968946907b21e441e80e501ea0534426483d893e039ca2080e501be21e46eb8473008a366c01d838b070236bc6e382ab019a0c240d7911b107a0cac420487981ca04bc6bb8843871e127e072849f01ce0ff44218d5308064f9c9ff4843808a127c07281311b2203d4a028389063e36d418488d4893f127c1fe80e51aa6037ca2092a91b76039c2398d27036213f44218da7072221e2421cd53008a364400f82ab019a447ca1188431a6f115c1e24d27893e039ca208dbb080201144a38d2711aa0c7c1ad874a9a4f251c6a980451b220c243a5d2dd1299127e69380c3018a02ec073840307fa1d2c7e38e2b093e3c4a3a5c3fd015e027425d80471a4e030c1c88d368e47027400f83c7010a131c2d582830e461d2c1054d2781ce102420180451a4e51047c4900523024fa47ac4d3d88ca12d2693c6f90e4a039c20180e5008a21e4a208ecb1f12037c92d83891fd921e66a080e48b2b06c40e6c4fd0249039e2ca8047039a3b240228f8501ce21e41ad8309063e235243cc0471f8a0e147f540e781ce011c2ca80451a8a3e122cac38f0399131e04e801f01060f140bc84c6893f02bc90a4307851e01c20e6c047039a3c6c183838d1e290c1e0728047039a3aac06f80451e1603d407394170156006c73082ab0df24524392925b1e460c1c0bc849f1c1e38249a3816f1e220cbc97e449f81ca039c0e68047060e05e407a9417008a3c2c73087010eda0aac12480c5013a1d3414182da860f011c75580df01ea505c0228f0b1cc21be4392925b1e461bec3a3871f0e0e031401883fd020a137c1838f25008e007c1e2845708d601cc7074307808a011c7858249018a0ff404e801f003a103c79491e9078a0f2478084570b560784039820b1c1e0a0c142874d1e224ba40cb41cd81ca039c0238045018604eca2083071a92127c0d18ebb1d86398437f87430399127e07380e502760ff402380450b2a3e647698fd501be398437c8725102221e424f901c8b2b039c072813b018600c41fe8047008a103c0e387410dfa1c840288d271a7a398475d85951f3934f60238fd91d8616568f480df098f137c082449f81be04ec01884338df21bec392871f1022041427884df0a850c1ea2080e701ca04ec06180ab013a011c022801b02f206140bd83071f323b4c71e8efb03461d340b78283065e10cc04082971ebe3f048c081e105624662219c01b015605bc19780471da601147cc8fd51b4a398412491a10df2404c8a4934725f63f02183c0e5030a05e4073813b0186011c04e80451aca0c1c7648ebb1c0a1d34141838d1d8636947308249073b1c043b682da860f006c0bc80ab01ca039c2078d6502de061402383fd013a01141838f851c3e3e74041874d071a11a47bd8f9700c611c41ce8d3d067e349c79c8f93055a445a1cec38d053e0c2e2dd8634860f068c07280df02f2006c0738d65030a04ec0618031008e00ec24f8e33071a38b46d28e61049220348d086f90df60c2c1838e3b0e4a4d1c4088e2500c2483469987f9098e10cc2ca839c893f)))) (q (q (ReplayFast.packedGroup 6 0x2f92786d0db09cd3c2e10286989e0f0b941524ef99df2191a5c7c8310da5191e2c786670c8d269e4d38b8e98e731cc63d4f038cbe4392780c58d10253bee41091569df31fec3fb4ef18cc24d0a777c1b5016d3bb61aa8a569dd300fc8914ee58d66419276dc81f0d9d3b5e3db87f509c21a6c3224ed5a52a190a480c01712013b262148ec89da707c416282809d9310742fb4ec597220d445184ec381d2045275ec1eb04253ace7598ebb86aa0d345204eb397123ab61a88a28934f0d544d34eab85921a025c5c6b30d722e0a515cb8b06a228aa753c961208e2e0a5c7cb8f06a228ba74cca2306a22e1274ac0c723ed1c36156870c9d271afc86c4e9188f249ea747c1ab2215082e301820a9cff031c9f24e7d9e0e3c3a73ac05d279139ce30893989cd303349754e6780824d32730c0c323b9397e06392749cbb06c4939436d85660db272bc1af249d394615b92509c9f092c85246ef818e1bba722c0c5214515de01b85769a6701046994e43835a4f1271ec603266d38ee16093409c6706e42c24e2d81c64bfa715c0d905cd389601a926c84bf0acc12f4e21819644aa419c0c9106520be23e882e905b11e44164823856a208a40dc0431035206601788189adb07cc6b64723837a1c8a70fc1bd098d240e01a89029c2f180496c4e15859a4c5240bc03f102d200605d88008abb06f42ae46df8bae1b7a709c1bd24bd383e16290689b97372c0424e0d8742113a704c27b016a113a703c5cb0dc138160b385669bb3059c6ebc5651b9f1ab41a44dcb8142028c13d802b089d371e24b82c9016d36b6249850b24fd3696353834290cb0d544324d9d8c121b426ccc1671a3d365e0f4823891370d4c44d4d8d85e20c826c2c7a9101d35f63fa88070d2135e629f851c9ae70afc11f478d8f1a000c00792629adb0c5411e4d6b83d208f26b4c6ab0bf1359e09a944a9acb1a4c99386d49ac303143704d5f8d5a0c926abc6f900a5353e88080529a9b0a148ea4d4989220b24326867e8dc349dc3704d45892e35060df85829a7f07949dc4d2fa002403c31e8fbc9a570d541ab8b329083210470a8ee88d8339746de46258d821adc35e8d108c2f185c3124d298c2e182c3108d0698f331cc63c865d18f931ce330865f18e5132636485970be51016264840498df0d2414a90ae881713246ed840b1bbd13269ed84c895a71894637862315a5189631286211611349e30086170c2a31da635cc6f266a31aa3a4c02f0e911576078855c9a47078415b82289a430a542dd90ce9a3f13342b24d1d837a4b5268dc0c108ee1ca2487c6af233621862d1802c908f1acc82986d890870e7c90c483d86920df2402c5db27a91d2e0f888048e9302ec98780508e47123ca27467d8b4a110c328467b8cf602d433e471d84de0a7a37bc6610db620dc3bb87ef061a1a742e846df8d461aa486f849f857e08ea1ccd17902b90c1e293852b1969082e35a858b27521b42073d4570da103962e593d8802f005c24f80e701ca082c1c78d4a84170ff4057809d0976100c1c78eac81cb005c24f80e701ca0ff402283990062100c09d820b08ae0c1c9f38ebd1c0e0e344818d3f1d890c1e10583fd015e027425d84570276030c20180af0156011401d8ebd08d20e3476b8ec500c611e41cb82ab1cc21be43cc87f9086a069c2a685831db5082e1fe813b018610242018031015e0274022801f096a3af476e83c70b5616ec1c68eb31d8a09140f091810df61c1c3a38307041647f4703439981ca005c1cc8d1b030a070c07a819d10c10e6600b849f01ca51046ab838d1aa21b7c1cc818710c11b7ea0f80451a9e0ff400f83c70b763534121887c8733005c24f838d1aa201fc449894305ae21f2183c185060d087e3848749041500e60c78082802f005c072821f01ca005c01c8843109a0ff409893e71ae9089637b86d88073005c0728039043f04bc426403981ce100c1fe8017107a039424f821f071e507468f838d0a9635b4066803907860e640734039808a35ac155809d003e0f1c04285ab0b760a0c6b4803903c2090c10587490ed60b6a10fc83d01ce127c00b821f044a0f0c1c783998806407ca0e422581ce127c201838f07fa007c1e3806d283a16ec1c68d69054a35b41478892843f0ff42a5421b803e486a00bc0e701ca127c41e821b043e0e64239849b0292011400b82251b2e018c36f838d1b1d1b7e02281491ad6068c09680df00361b7c092911f22420ab46c687411b26071c0bc817b268e358236fc045015e02ac27884fd0b0a36721e9d3290d9d005e07380e5093e20f410d821f0732052409680df07a613c429e80170346032c8d68124802f0ff400f83c508ae11cc06f80af015a00ec6b9941d00c60e5c8f48d690072078400b87930f3e4d5c1f184371afa16fc31b868487a70f4c41e849f0292086c07380af0156247c27e85851af10f4e073891f09fa039c072849f107a086c10f83990802211c09680df00760f4c4a382b70e950f4e06581a307a6072a1ccd441073110562a6857e873305246ba8399071a36b21cccdd308f2018c0228d99025a037c155843309e213f47728dd8843f086c41e849f029204b407280df01ce03d41fe80af013a011400f8399082a0f1422684df0e3a36646ba81a3043e36b436f82ab019234a404181970abe376423f84fd28451c7648784a11285) (q (ReplayFast.packedGroup 6 0xee4a3180e70a461a9c35186c10b79212e7cc94548d834e541df83b9033a11ac36094012842011c202884aa80307ac1a1835b0d8250044eb89d90c462632073cd85272a5194a10801b27de1374073484da72a24ac2be83bf077236142db85bb109a0e3c1c18197033a51840af807b259211aca3386a70d9a17642ef83430932517ca2a54678b6e361448ad4670c6521369ca892b1b0a0efc2a183b928c6148c426838928c22452a33d4652842006c26e9354a8cb009c26e9342a8c301143a5905ba82e0d0a426cd85077e148c2dd85b7272a15f42a183b9032e416c0ce815f02c601ec964846b0d82039c9aa86a70bb2177c2f0849928be2134a10545f803a07ec13880b6a6ab4d0c9aa9091008a011c05686810bf9039e6c286cd2686039ca104523a8c2517c2914915877e36142a1892b122a518e0eb814e92570efc1dc82f125c224ac3a593f50d9251543198f98a8ab5154a105461994632d42948c50a8bf14942968c56a8b30fcc2fb492b80ce008c987452398ce148c66849159d9a3e2c6de8e891fde0c2409889ae81cf251c4a18915125624fc46a893909860bac30480e698171acc35c86b51815500636089db13ae276478189d4a0b7416c26e4d85a80236141e083c317a2515c8659459134251762998b9aa8b7163c32e864097c318843058be0a8b32f44a208ba9179a2f4c5e78b9b0cbe25843cbc4a10f2d38fe2c18e3ea8af2f0c5dd8ba9179a2f4c5e793b988624ee2a2ac0ad04f5514e4d0852b177551465e18ba920be2f32a27c1b7032d512615e944781a20b9aa22c6230c222f7aa18d43117a251065cd8621179d50c65e18bbb179a2f4c5e8901f179d50ae32f8846a8530d141a38069282d508e0338069068d5086a0b802d02c64c3aa0fd41f0a5614cc62b541f937214a44e6541d814615faa0bc2f705f200b2986c0632619505605a80a305cd504e15e827aa81b1adc35c8bf8a1fb041487e81c69b0b3614a00c4cd02ce15a46cc848f078638329ffc65f28714d0e17b859d0d5d4b9e2c7866725ce4d0a92ec10d24b9361692f8d8524e54fd61b793f185e20ca26c2c7fb1b0a4fae1a98b6c9b0b0f0c1e0835316d62d545a8865f08621284310845b1b0a1a3a9f4c56d28714f9e9949156a7cb0be435753db8cc2182434753d98bf217d49e4c49507e54f1605881bf217d2cbe59793bd86a62d5a597cd99165d4ee6262856d25ca154a9d4c42909754e6632f863f0d2a1b6a6e5cdd91f42372a9aac02d05ee243a8f4d2e106de47a23e0c5030f821f3a9a6c1552385303e35986b9181d2cbe1e18a2f8742114a50cca19165e28ba9a0c207040a2a4299bc6c90b461aba99ac56d19a14c8659a835714694c563a58342a61f0d241a282c704f5438641090e0a5ff15b466452fd8d560d0a97dc529199134ae6958a32943b0d5450e52d984062aba966d0630d9d4ab636386aea557080457c52a98a8213ba86bc7f70fde174279ccf3921ad43de3338e0921ee4d0a5adc35316b54a9e178834aa50f4cb43b952779c1243dc93b527b86a62d7250cc35306aa286292ec1d703391fee1a98b688c8f130c2c786670d76382432387f7106a1fec92e86daa49f1fac92752518b1a08142d746478b1e130c3e687f510264a349288646a4ef199c35d86d8a4eb0bac40992a6a4e70d4c5b1526d840641925bac35316e9497e1a98b6ea4bb0d6c1748342a4a30974928499f967a2d8408f899e935b03ec4d6525182aa0ba41a4524f9c122f2a912c4fd1bfd289659383571449486e12e92e0a42b081454d47df8fbe20728a7c58b0d6a453a906c2eb0d861bb28fed2ab0b7945b630e8ae69f4345b421e81671bb215943568345058e11a413d81991f4200744b251f78ac21aba7d0c07b03323e840cd51e98e9636325f4cbe90cce2f8250ec353143947761d693bca3b314946644e098b1e199c31f4dcb9c12372c0b381990336075c08951c586a628428e1c2f106de0d12597c357165d382601380291c114666168829ea2db136c0b68564a2571b1c2f9512385e24bda885c3a7091a113a884c6ad068943762928a62a1b3130c07350c18a4a3332857c349214b0d0c0dd817090bb0d541a6885c9d331b1c2fe4a3f9d320d5451f50a380d6411427783a1021600b2843cf1321c941a603592aca0a7317c29989d0a03f197c2b68846a03b01ac27783a1238940463fb87e70ee53fae074810e921b005c4864fdb804e00a414080b508a93f5e0eb8bd89f2f02c40598f969fab00a40894fd3804e05da7e7c35b06193f1e17583009f8b12c405b4f9b803e3e6a7e0c4d500593efe07e90dc9f6305549464fa3839e02da7d0c1d502253e7e0af81989f3702bc22a40e78b1e1ad40734ef98b1e1aec77c4f9983f207ac2de4f97850200ac22a4f938c123c8c77dcefb106d3d9e2968c629ec318249664f5f8a5a31927acc6a90d4614527abc6210d9d1a7e34f84e29e97035c25d4f498c2a1a4279dc4910d013ce61ad815506893c9e0aa835b0ff60ba41a24807900e1a3a791c6bb0cc21b6278dce170d22090c2e84e8d9d1a1a2c7434f178cbe199c63a4f158cbe199c679497f81fe03f44bf4f138cbe199c5ef4f11805a0be4205c4d70d5d1016202840a9e1f130c94690c109c139ce2b68cca97cb135c95f4bdd8c3a470a5bfccf1180633ec7398afc95532aa45ee8b7f1ce6) (ReplayFast.packedGroup 6 0xd4c5dd5273a4e62f0a96cc35317a5464e35e84c50ada4c8c36e4f1580d6464a3e7cf150f9e340290ad21506a64b6290ad21516694e660aa8554a6ab163432049838406260a9a6c58f0d8619747e2c2230ba112be2578fc4a6574a349d6863ea3df011c8f752f58862116a968c7cb0fc54a761d483faa527146428d84930b054a06250845aa49f044c0cb512b859a4f1a870c0a30b09415682a86d2a17f02cc25a5059892e15fa80fc4d50d5d3ec616b8d649f37197c9f34dcb885a4a326d2c42d1f6136163a58d3b862e0d0a5f4c14925391f4e2508c628f9f197467b464783d217e2073cbe917a2191c0b38d8501ce2fa45d787d30f9e24542928bbb09a615e42b483b5089d1f3e32381670f9e20dc4108be92386411c5bd47cf9b0a191c5f48bcf179a1f4c3e78bd297d32fa49f546bf8cbe1afc36c4be99b0a191c3e9856b06a62dbc5b48b6b0d664ffc41b88211b492aa6247844e8fa7059c6e585668f9f15ac9ff46478f9e2f0c3e7864717a11f462cb8be88c8f039c55487cf1b0a2ebc2618bcd175210c45e99457179e197c3e88f9b0fa6191c1ad90f71a762f2c6a28be88c8f2f344608347217e0d143a582c905d21a9c2fa8647179534ee3598bcd21ee1b6c5e5883721c234ea3e9c6b30bfe18a4927881d0da11f465e6815528a21f443e992e50fe620ec2b58e092732190c5e5835b04ba1b1c1f683431e1f1ab428f4be78d8e2f9a3e7c7cf27d53be68958ea7859a08e271fc3ed08551f3e3e7927296b707aca0947cf81ce2aa43e78b5a9b9f0cac95c4da5a70e2a425f4c3ed22551f3e26187fb06a62d545b784310d663efc4cd8be916720bac3238b670b2e18a46d287cf0fa64a4c41d852516ba0fb4895865b287215ac6bc4da58862417c2a981550ad615b45ae853f1a75191e261864704ba3be269dcf9b0c520fb436385f90a2a1d2c6e74be9a3864b840aa825d251a1f449688b6a97cf0fb42fc4b5986a62d62554cbe91b0a2aa448a8b7b17a22ebc5e186b917cd2fa66c293bd06a62db45b78b5116c61acc2968be7a1b6458a554cd85155224540738be717522f0c5e68431269a3c3a5f3cd85175d2f860cb819b019e0212554c0e715522d6a5d9c4c320bd2dfe32f868e96eb00ac1e24aa9a5c21d2c8e1815506de0bc46c28b7506a62d545b18aa916d12dd627f852296b736149de4aa988623c3a495c59725e92406a1889d8909714b43dac5311371086e99586d081cf0efc42580e71b0a086c2698569088236941c492c90331086e25e884b238642ec7cd80e71b0a48142de83b90c663694363835b06e20dcc1c48197033203d449584bf0d5a0d24987874b003a517ca0083f10436196c4808aa909ca1ed48288bd116ea301c597c6bf0db52aa65ad8bb69203212c7cd84bd240a0ee42de863301ce1b1c49584bf1b4a0d6c2ff901f10963e6c90283b90b7a18cc48080e692574f949aa49019b4a0e241b9837106b61b1c25e8f9b1b0a2404940941707e20d243a59059196d212e0b38d3b00ce039c71f83b910964b841df85bd1b0a4f14873835b06e20e0c1c38b7f0cf624ac5548b2f17ce2e845568b3317d22f8416b8fe8965f2454a208ea7176524ae9f580e702ce38fc69d80670772212c97085bd278a439c1b88b7f07060d6c1df8b2f12552dfe36385f90bea42b4a304b2f96fe2cbca32cafb0c46189c6324afb95f6182457f4b2f8cf6403c80f8f1509863382495cd85165e24ac36385f90bea51861f892289d4f3a9c40f87b728ab458c5e14d3b80ce039c71f83b9077e17fc0b18d850c661b1c9aa84bf1a7624545d784e10f76209c36a8bd09a7734ec9f554318a5e319a69dc0e71c7e019c1dc86c702c64d541df8d851a764ef47af852d1ece31a45688b510cbe508269dc4bf1a764ef2a10c2d727cd500636385830a22125c2fe53c5a2de083c9bbc2f706851bde35f86f697672ed45d98bb71e062ee280fcd3b1ebe14b480f8f669a7734ec36a501f98d2197c82b4fa185d61ae41864b2f8e462cba71fc16302be059c033859d0b36424471f94209f371aac2ce930e925724ac76bccb7195e199c6584da5868a0d1c76b82f728a924ae65b8caf18a2183c82b491597a22e6c2968bae887b2fdc2968bee81cf039c0b38d85122a24ac2c280a9015e10f424984970ad20ee41df86a50d521ab426d802d06921d2c7cc85fd0c6524ae05293c4922b3e84702484d891e161225ec06500d6026c0549376843701ec964846b093202da073cd85077e150c25e80e704360e0c426421b877e0ee46c28ed710960d0c1a382f705f2505c0c89091013a3e6c25d821a909b0ee46d2884d00361b02426c3b91b4a213403380a5014e02a4940484d87722134a1040e79b0a0efc29180e7286112f66c283bf0a4650c42ff8d85077e148c2a183b901ce369449583831dae245435386b106860d1412e8155032212f248ac5b712293b5e0338019285136960eb8389031a044c00d9428897b039c07a857d1b0a3694236849b1dae33fc6818cdf19f6197c99a84bc9daf1b4c40f87b709ce328c6598cb1194e407c65b4da5885a2cbc3fd8ed7103e1b3c7878cde92572134495930f02c61b02495c2f90d81213601386c182a6044a073c92b07724e54426884b0d820e246d280e68d830ee49ca884d109624ac360838306861aac17b820f0b791b066c283bf0a86))) (q (ReplayFast.packedGroup 6 0x1a3c9c581b30ae207fc1eac0cd07a955963598017120e011402385f70c5224cc31185890b3e419449f865f27ce093c1218da0aac7011c29085c9123e1adc94355618bde532273fc4731cfd39a61578e6886db06ac1b6555f825e557a2bbc0bf0aed389605e8e2486171094185519f8266467a881c2bb220550ce0209432a23700fc88d5267834a499a9fec03f27f9557e0d18eaeaabb1d4c37f8051000e08aa931c1351cfe100c84c8811002600149314db980be36e2aadc2e505c602daaacd0b30221555e3f285b4aaab1adc29586ceaaa7035c8a6555185864cfa7b3cf671961553e7448dbd02623b32418c83112c1553615282a305c60a02aa5c29506fe0d1a783c0791e0d126624c8e990af9552605880b30d01551e3298e0f0bf9449e7e48f5b1c6e449c7c55545aa1e0b9aaa1c06700d615a2aa0c51b29e61462811d037204610246ee553fa9965342a9ec6a50d4e03caa9dc6a7252554e6a0b802d020e058ca9bc4d701e554d683485688e1b02fc38649098b7a166c1e2485190a214cc48455338d561a8c19155318e661beaa97c5ed0d5d54b626184e4aa57158c2b49261037a02daa94c6c90bf110f621e8c06aa4f13342688176aa4b167410685bc9f333e641405523836a05daa90c19d2a3f06640748112aa3b0bd40bb551ba66a337aa74d1d129d154667c182451b69545e01681632851407e0b180f299ab1b2c80f46258c4a3352a2acf6b1bbe09147d44fd3a8aa2eba205c6c708153ece033806906913d0e7e982789c5f05dc0cc4e27837e0d1270cce191f6638bc1458f4c9c333864142828f1c4d386670c82891e855456a6590d4aa2712242c255118bee52548464efb82ca3bea86ac4d321a95166a4a945891c352c4470550f857a0b0c329550d857a09e285fc09f217d542e0f6820eaa1306ec0bb5507804e083a8a3cc150a5a3092729c353297d35661a791469a8735647318d43026a394a757c0df024935666bb8d5902763aba6bbc12f026235daa82c2c70501540e1a6834f1655540631e8260a9ff0eb422654fd9b7a3f241248f8aa83b027ca0e54fba96a4ae4a7cc2cb047553de4268568a9eb0b3c34254f389260fd2a78cf331bbe3f8c770880d1f5153be27e8db8a9db148428e8522a9d7112c95a500b9fde401c36b900aa9d300b4a73c4db02ca538ca72caa90ad1538e2b18565089e059484854e1816e537e2bd94dd82c215929bcc6b326f2434aa6dc6c929961abaa6cc03100a5535e06f81a3223d52a60708e8ea7e752a46c193f31e6d53565d794d3869a30926dbc401081e36da283c5070a1a423aa68c6cb0815533e2cc865722de16f2a66d16316c5532e17994caa97f0d345a254a9a97e52a2a65c2f500593f4624484b49d6f3dec27e8eb69f2b3f446e482491f2935466d584fd1aa15326166823a8f6b1ed462850558d664152a63cfc320360cdc77f42258d660892a16c041285953167c58f5b048a36f2480c9011969530e650843119c1530661e834d17a552fe12782431b21073e0b081cf032d52f66e08fcd04923e3aa5dc6cb09ae0bd43574c1da08a00b408584ee974330741a68ba0a97315ac42354af9a0652bc65b54b7839e0702a5ac6cb064952ce03f846ca9634afc2a154af8a5a31a2a56cca30ada329aa55c9cf0ada2732a54cf7727e6369aa53c2fb23351e36021878ca94b03ac07686ae9f4713bc0a4819c83ab07547d1490d921a3ddc1268da6a81301e40cc445f8942117a77dc4db0ac9335635a8cd49baf0d34565490d849609546c848479df650e200fc59904de194c32b849100d6526c00f86a7121a059c6eb9409068e42144a38521108d2436a52826f0b32195c32984912936007c353806b00fe235c22182a3282e41d42dd93ee908f526c32d81671bae0d1c2b5908524464fbc31485ff108e2432916c37124595026a4d81671bae0d1ca049084a94b09bca51c5990cae194ca50c4912799527e0af8346803f01ac1a4834302be059c1b880b7003e1134a4ec38711ad526e03c82e50541526615e82e6a92f187454b54958d8e17d2608c6b30d723042a49c635201152460b385688e930a3c3a4548f8d161292968d2d120bd52361cf83f6a917163431f46058c0a343aa44c61b0c3a185456b4cc589861304662548786a62a82a42c4c115d9520e36485f4a8f7197c9948960a647044c9ca48078fca201a36cc6bd0ada131499186d8994b130c2628ca48ff71fec66490cb077a414a3fdc5290ff5515e4e8852b19911fee1de8c5e81cf1fec07393e4a4bf0edc01648618b4221823fdd47b0ff61634a2b947b24be1acc5ee948186a62a4292fd25f28f551fe2928cd2a8f751ec5e6547d82ce0d12a3dcb2b17a22f4c359926d154551e65ab8531133551de26194758ada3ce2a39c52b13b551c630a8efb27fd51be363890ea8db1acc3698f39903e20743e690511e721552936c58d24d92e3e3598b8e87af0f5c2d7546b8a764aea54dcaaf06a62a6a936c61d24d951a626a85a12559519e4e284a687af1fa41eb5011a0224d52831d0630da90f5615483d4a8c3033434582af2275515e5b6835317a151465ab943186a62eba93ac6b924e9418e8319388a80314c429289cca7d714c42938cd0a5a34b442d953e596ca0d4c5e44b6996d24f161a98bcca3270d6c8c953bd81321f242b9531585e24c546c653ad96ba) (q (ReplayFast.packedGroup 6 0x584615180d10105583e9b586df0ca558362489206ac1710fc328560981be06c4092507f8abe41fa116c1e1048a08b29a0caa31792080c59552aba6824aac5b256078f121f12b02c167238515561998554a36746cc954560388ce034cb00c485096d57fe13792e0a1f743ec2d655fd8df20142afdc46b010548362c5920cabf306bc75755f781aa0a92afac53113a5297e52f80fd146557ce29889d6abe3559c67755ef81a610aaa55d4ab13b543b606690ecabdb1b2419455eba92a3a641f686349f8b167c32946c38d863f12af4cf8f1da20c247f8421b8b1e1974304821aa33309748cc40af85a202baaf3d58f0bf95796285908cabc70eb42ad8454abc30d344d04d1d8ad234742b14edba5863b6aaeec6af0bfa437caee55df84d60d22aeec2cb063608e2aedc353134157664d09551869a26d2a9fd53f0059381624b955091ab111470246f586be1ae430888d50dea455a7c0c497091e49a2713c1bd1c4d362626994fe91ab088c46a41199f0204646c44f819f0209241228f509f033cfc1278f809aab00f401f80431aa9575e06282550d1a5652aeac03d018a0aa404c55d3ab56093c1ce55d189961b2c28d50fd81be068c87e4fe78c5a2c147f35383898a4e0aae7c65f0c8147de8fb8348ab9b1ae49c35553892e571a8b4c0e901da15927a3c0690592554a731c2b7045d396e2e382b722d1381e2408e069a0f02ec02a4b1185920a02587cb0f1eba3f341218f8e961f2c3c12882471eed2c3e7a3824b1e6d2c266fe8e5b02fa398a582cb051a0e2c2458d860116212a665848aad040e2a62449c8930d252c16ae68b0f160e18245824b0f8c06185458755cd8c2218743118d049a0f5734684860d1a0d573630386191a1d187e30f8d08843f00dc147821f0aed4e869d080b6ab5700ccad555cb84aa0162ae4c03300a5571e1678680a80f501c0a081351d995716124955cab8708fc11d831921bd570601283c6ab7f00bc03855bd81c60492139c67904e6194aaddd36304f156e6247855f279956de0dd833f24ad56d62a695b29d2f3a742018e96ab67123c9e655b1834604d445e55af85120aa416d55ad855a4412ad5c24f00a156a627b8534ab4f105c42155a5872e11e41ef55a3805e014aad0c4851c19567e1a68b4aab3b06f40b750ed855e43b4734559b9be237ac3ad8deea94f00ac01494a6a8c311dc1479460ab33068cacb91ad0245565e0978df2ab2b0aa416f559382fa00dc03955918196071aac7c1f1058a08e2ac6c48d074e0feaac5d28907be562600780152289561e1ff84a6ab0b109c31955838ad21594ac0c3a1155155fe2418674aafb11142b4557b859a08faabcc5650ad2123c1d0922d2851503e062940f00a91bce85a86f31b9955de40e8dcca383470410a5575846a083aab9c5a107de17e2ab8c6a90aca15a41d78aa8aadf123c226556d8d5a1a9c28c556b8cc218249c555698cbe50e435f8c06a74f1a3c9d385acaacf30cc1af8bfeaacb12848025563836611d4932553183a645861bb83929ab7356c36747f38896158a3b0c65f015d173e26b851a87ab0cac0eb8392866b197c359858f22ae415c4238571103e20940d987f50fe21bc432085cf00860cc41ea41e7866a079c3b091608fd3033423a90ee815f16343f487f3015e16ba01dc525007550862e585c51ff135861558d60a7ef1f943db85b505fe139213ac27504ce039a8c8c03d23214fbe2f19242a6e300c4070817b0186056ca988052a64f35b41fd929d00560c6411e5301836213d475752c180d20b1405b52a988f20e5c1ee41f984fa09e40fc8650a413069c7305109835204927f7c1b12411205e481926f102d3d3e3268eaa9e3716643294eb79f160c247f74d51818a01524a6c6ff00a5251e2cf929e92874abc49fc167221124e605d802f231924ce2168650920f193422748ed821a4aa246ac2ed061922f606181c52286014a449d3270da121f6098812f1af521169808054802f005c43e4839a6e21b3a3f7c4fd24c50f5e1789298815f4d540fe825d053d00ee86992c1103d005e05780ad00761a0445e87ef002e241c41c83d70c52250c00e8213128e188c01d865b129a15c49f38893069a0b4438e88ec9073250c4a386230fde00ec32d80af015a1a9c36488d50d0225349c590570ae223b41ad929911250f5e4a189470c4622f43f78047008a17e49f785890b3e24cc49f82052ac60f5a3f7c845007700ec4a341ff8b1620d441b88390fca1fbc3788f1a8077250c0ff8939129a1ad49c3881d20a2209437887f1103e1fd43118f230cc23bc40d9835b0ae24fdc449803b11da0f5449f891fa53e09bc97e43d58cc21ad446c858f0c824f6c9f3847b0ba207941ea45718c4650820ffc9430c46005c48380af015a02ac04e8047008a00ec00e85f70c5224cc4a691570d66207482887752aca3a642fe891f0b0a1b2446a81ff127e15c49f38d510dae0d7c476929f05ce084444982031e9d35464a68943002e241c02280470bee18a449986230d66455c40e90510eea559474c891f0bfa1b2401d88d503fe24fc2b880ad013a1b749fb88ed253e0b9c6a88eb7048a4cc22b8c8d5129a02b4055804705ae224c329826f06fa23b4176835f061a1b74187824909fa370a0ffc62322ae207482888250de2207c3fa87e50d66163432f92d327fe49b49c493e70c82) (ReplayFast.packedGroup 6 0x424cb32823aa12702e468c80d51bd2598c6f680a12cd237dc849823aacd303546f48d19026a068c030803d01b237ec05c840324c613f4ae48dff0df21bf43fc9645056a37d4b33d2231c05424e05c8d1901aa37a4b318ded03e607d4015813501460fd41fd8d8107fa37f4ae486ff0e86424ab32c47108e611d46fc8df71bfe35fcac65663826a068c122944b2cc338446f9565f826a3792b2ec2a9050a574ab2dc78926ea41748218df70b7e17741f084091c0141de23a9076a42706fc3269212acaf0cfc0df82c706f9157619f855d037e0b1cb2b837cacb358bc6f85657a6d61b2418d85e90d5d59566f991131bd5594e6d68dfcaca318dc140564f890a34f2b26c0110455592e197964982f205bab23c1a5055a1fe2b22c061056644d2754c08d012a11cc238847508ee37dc6fc8dff1c0601acac68e051d5237c2b21c48b0b09590602295ab1bd658fe0f4963da33600b2b1dc4970d0158e627e8de4ac6f37c412780cd055e1a2c9b582dd2c6b0a146f75633a63e3464a3c824f00665682b18c253006649e2b17c37f1be548968429224ac5b0c2472555a1818e0152aa5cdf1071637caa5ec0cd0d1a12b2a3cc4031a314fe6142824305b94e8606687e10f56120420184aca727365c6f5529d8d5a1a942df85c3253a37da9bdd58f26eb0c5c6f9536580c24d92991c2491a314c4e68c8e07819a0ae412484031c0d4b5623295a0a473090c14287fea15b157c85651e381121a2412582ab23c6001c68c80550e021db416f51e38d12171412582ab04561d443b582de9c9f1a242e2824b05564684030805f001a37bc6f38e4f04560cfc16382830eae09f43c286370cdd46861558041228a1c6489d81df03ca1f6c1418def0cde4ba485c863706764c3a8c4c48d008e1a242e2824b05564c2c6f791370eae1e14337863708ca442a8a0cdff1dcf06c46f248a9800600344544ea98b7e011c2f785db1bda3804155824b00323b9c88c8dfb1a32103c8c48df91d5245028c4c06308e21c428bcc1b9092616128a0c5db1c0234642f78ded04960aacaf28e7d21ff37d479ac3811be53b9e2ed8e010bde37b412582ab0b7e0b3c1648df51bde01840f291451d52477c6fd84711bf2579473e8d189d5306e424983ed0b093a0e0d78de49cfb379499291a09cef068c6f24e6fa44637d40d587231bcd39a69b58dee9cb31a2c2564e57849e37aa3b7c76f1cd2095468c476f88021a2c066847324721dba447c2cf111e53d2725c3811be938461bf8df49c170e2c6f44d8fa78645e498945d38bb2174a6c1c41b1009240603c819c909713bc86492d48f6b24043da884b0a6627026c0c50f0a121aba6bfc5110a26437a69acf1f1ade04e47544b09827204fc0a08e4a958b030c8a04a59a8f22db24e5c89d139528d6a6592b894231b2c28c4999933228d450880fd141528d607c80fb164d26664cc896d01fe265a4d6c33704c925fe09a812892ef1254ab085ef00560fea4b5c0bb26e9257e553834d1589256e0d491e292af031c20684ad2312014a4a5d36b26ce0a8a485c483222d232e00983dc848f091c7ae8f8f048a3702123c8cb049a091c6c148cb9e6e094c6c848c7869206ec1a148b992ee296407e8a2c916b2434a5e48b19cfa4fe46bd489d92fe26b451a4897848e09346c5488f8d56192c41e488983fa1c72440c1311cad21de2c191b1016d217e741885f1a8e092473b486981de05ba42fce6f049634d208cc11910d23cd442f811910d23cd46c048698232094412982471b1d217e1258d7e90b70f2442cc02b0429212626592ac8033252c44080192c2a224407388588033216c42485ff10be21a4b0a80a9014e029400c809b083221dc9d08681099121a6032806905420a8c434887090ef02a4053806b00d248a42fb48718722054a434c0672a964e4a42fc94b21fe2224308895e90b7252c42d890b0c4621da42dc94b0c4e1884444485990b60d5442c485b90be216a431c9190a4a2482424c94b109221c242fc357111d215e45c885b1162231c218885690832104584485780d601940338e1110ae3b9c0c28e0a90af01ac03280671c223962424c84912960194010806710d2188c42f8113032a215a42cc35310b1217e4a588690c42218c44b83550782217a431c94b10d21854424835526e6218a44bc84926e521a6424835526e621a2424c897109222741a688f8913b252c31188b4912f252c438c8cb0c4621c2424d62d2646252c052809b03ba01ac03488911f66508c07386ad0d4e1aac1ad96150cb2225c44e865b0d66415436d8521106e4a4c4108353109122d61a688749093212482788b4913b252c4b5861512b5225e4a5889d0c2a225a440d37b1102188c4ab537ba6f6252a991c0a50136077401090c5264558b6a118385272d39be12682551cdd215e1aa8856ac571a9c35585f2ac5348a432a4f35849a09541298f34ac4f0efc25e4d698d4e35a2917c06900ce48bab12c06b00d2195a8d8c06b00ce46c42b3562389da0f228d8c06b0152029403391d29037206c8d88e428ae3197c2b855e78b2e579ab10c1090a7a0542b0fc61b0d6e4b32acec02909b215a4ace8562a59b4b343b948dd88da10b446e561d83ae04345ec561bac3209ac82d5619805a05b4a1456178b3200a413782f9253e48841a4849102da1132b0ac06900d64882b09c26f0e3a))))) (q (q (q (ReplayFast.packedGroup 6 0xe2c6f8868b275237ea6b6c1b71bea0aec0dc8dff0dae120c6b686730d124c1a6b6c0b3016216fc2e1823b1ada570c6fb81f51b024a72090c303016208e4ac781e91bde37ac03082b5222e048468c51178606563c6f782b500c202c411c81e91bd608fc68c80ab222e380424085e31bed475668c80b123aa0c0c6cb8df31bd6093c1c68df0a3ab02ac7008d19018637d405980b10f1a37ac1278df11be647c470182bb23aa37dc2f1823b26d64c9c6f784f11afe01846ff84831dd147c604f85dd246e4dac15151d5833e0aec24091d509fa37fc0de8de7260a017c88d51d5a7fa3ba403089ad801e37bc1f185bf26d51e360558e01038307a497c40ab9a32030c6fa80b1015602940e08e0323aa26b41298deb1be607a46cb936723e20c6418a83030b7e179c6fb86af08121e346ff81bd1bce45f439790990f261bfcb1e805309b6002440183df1bf611e498449ada3aa07047018d19018637d40cf80b3016200f4b318303101637ac019957b0472563c02885bf0bda17bc0ef8def0df21bf486f8df7056659148a4927908fe37e46ff95e3037a18dc4d68de6acc73464061819f016659e46f58033231a01446f386f9037a1c946ff897f09e213f427a96631bed59e60e08e031a32030c6fa91f11bee10243c680591bfe1be40de8725244b45f46f351d58382380c68c80c31bea067c05980b11be209548e7830322521e0c3b6926b23aa0cbc1418e0f0d061a046f785ef0c6e0cdc6fb959b1bce1e340de8dfea39f346412a8df5055a030c6cb8deb0066574c14182851bde07c482e904304f637dc2df864d24f237e20e0cd19018637d40cf80b12cf207046f381bd1bfe1b5c8e78df10d120954912883306061dac6cb86fd2b5637aa8e7cd19018607046f381bd1bfe59e46fa80b1015602948e782531bd637cc0f48d970f1a4d9c18c83151bee17a435780f12c79473e6ff8483239e0c0c4058deb2cfb445cb3dd58f00c237ba8e7cdf51bfe1b5c061819f239d48960618255239f473c1b551f1816217bc9af478d8186067c04f80b1081213f423f878d055a0acc6f88def052a0b9a0e0d679033e346402f81c11bee170c24084090dce59ec12981e91bd507060e181550382017cb3c80b30cb634648f8802b03ea07a40f88d7f1bd60fec12985f1222e437c23e92251bf147c6b3c80b11a3259ec23b847d1bf637e4b3e91f0acff1a2416f567d874e02cc05880ab0032365c2c0841720d2532c2f494d107e559ee071805f033e02c438a56798166027c05880ab1a32022c15a82bb055e37bc6fa8df103e225940dd8de91bca379c09a918923e337ac0198253231a478e1818238a313202c1bd933a8efb011c00c80b726160a9c16582c11bde37b46f8806103ca47c411580c527c21d5c8f18785081e1df46fd863d231237e2b3bc46f090e37ec20780c70959242e0639190824306dc0df8de9121637fa00ec1f11bde01840f48deb1bca59dc16584fd1bfe06fc27881df0b7e424c7018481003a59e46fc81211bf64c7c06c8de91be2093c88b5679846a07c40f982cb037e50742af883ca44b194caf1401d9bd6379427e8dff03be008c00e80b70912123c6fd8df91a3204861cb804300664654377878b02421b8a849c1f11bde07a46f58023003a424c2f78e5f244a37da849c1f11bde07a46f584f10056008c00e96751bee13f46ff8497210a06fc8498e332c86036ab3bc1f11bde07a46f584f10056008c00e82b51c0659cc8428dff09fa37dc2f79675892a0feab39c2b51c060aa46f88e5f212558c6b1885bf2af558c604596731be2202cb188deaace70aa4b37537ba6f637bab38c2a9056a37c470180d909164692b37d58f1bdd4c1e1c58df0a3e300642e385c51bee47c470146758b7e4c1c6fd82c51bde0afc6f882cd1c0600fc15380b501424d84b2287db226659bc33986750d1218f47008df90bc637dc1f083fd1a7959be05a80b10dae59a2983c2c51bde018415f8df1059a380c01f82a7016a02c406684770d161c6c38987850e6619bc339863d0dae37e46ff85870a9a157c6f39305066e0572252ce030d1611dc06685bf054e13c41f68de5007e06bcb368ded058a17a46f793610fb619bc339863d0dae37e46ff84a5260d59b60d7803f0612500c89a913f0ea20044118540380160034a01538d85964c4c6f644a587de48e470184f10b7e018415380a10abe37946f3803f035259ac6f884a51fa22aa46fd86370d1603349c644a58b7e157c6f3966b1be2018415380a108ae129483c8dfaacd70a9c15f82c11bda37d40f283092cc912960d4803f0d160334252566584621cac9e152399c06028423b8481090637ec6fb8dff07da41e2056cde5036237fc0d48de70b7e13c40f28dfd2cd637d41608df1059e380c36380b5015a029c28d83ef2cca42b46fc863d247237ac847802d01de425c70091e308223462b35c2a7035e0c24118875321324d2c68c566584ba19e47e24e5f9a3217bc6fb85dd1c0216fc05c80a300661024129805524f21be43808df92292397c3b68df105520a1497782dd0c6e1a341d08dfb08ca113a72fc0d91bf6397c23984771bee17bc7014e5f81b237ec051809f006616fcb328df71cbe13c46f284fd2cd316146ff566581aa37a403085ef1c060ad488b8de4acc749fc6fe50939a3203546f480d91bf602e405096631bda) (q (ReplayFast.packedGroup 6 0x7366f280571bf611cc0268ded033e07346f480cb0cd613f46ff81bf037a37d46f39305056e0c2402f911b026a3462335c0571bf607346f480cb08e60dae9318d18839b015c6fd8473009a37b40da81b9036e34646f38dff1bea031c27e882a80af015c68c412188fe19ac6fb405780ae38041b58df5036e06ec6f48de5260a10940908df7039a426440884f11085073602b8e0106d637d40df8dff230606ec0db8de9018610940908df70cd6379c02f804d1bda01040cf86ff230237ac0e680988cd7120c23d8e030cd637e20e6c04d1bda02c415882ab039904861b58df50376379c02f81b71bd2030c0df8dff1bca4c148c1804d1bda067c058847f09fa1654a1694ef213237c415886ff1bde46040908dea86d70dac6f2466b874e20121b5c0571c0202cc04f836b27524c921b5c04d1bda0c240cf80b3013e0dac8b281291bce06f46ff84f509fa37f485f8df686d701346f68309056e067c05980b10e5a42643c190f91a4609141248deb1be237cc715838b052a37a46f7836b018601840f28d3f0cd616fc83a8e029a4701346f68309033e02c4a258d2321e203146f581cd9bde37c4090c2951c55015e0268ded049a07340618de9036a06dc6f28de71bea0c2472d81211ca21cb484c800721f21bfc02b85bf1cc5396e0268ded220607340618de91bca06e46ff81b71bea396c6fb80b3013e4c9485fc41d0975396e184824d0b8e102427e8e5b002a44c20e6d103009a37b4126819f217e37dc2e384092b160adc6fa9183039a46268808058a30706dcb2f8de8a17f42fc884c0b3013e12ea733c04d1bda09346b38dff0822399a85fd0bf1bf2018c0268ded049a359c6ff910307fa10746fe93251ccf016437c86fd0e4a399c6fa81bb1bca379c27a9305221142fe20b90bea2234c940268ded0082067c88a805f1bce06ec8885117a6c60a02881c04d1bda09340468d671bfe11ec6fc910307fa42fa881c08d1ace37fc23f8df722061be423d8df900b24c9420e90bf88ca42fa6b3c04d1bda067c0df81b91bca359c6fa51119cfa37d2881d10d0e4a025c0268ded220616fc115822f002237941848df5036e06fc6f48dff102211ec27884f51bf2423420e8dfca2071c94046804d1bda067c8888df5220637fc0dc8de51acf359c6f45111836e06ec0df8de91bca4c146ff881108f613c4ac68df8a207023404b804d1bda067c23d8df9259e107473e4d4d881e3532849c0c51a3107360cf81bb037e379498281cd1bfd1e36157967e84bf0314ad5405780a2015c06384091bf616046fb4121836a37948888de6815706dc0dd8de9244a3792026c04d1bca097c7018d1901560db4090878c930f4dd46fa434b8bc608ea055c25f1c063794026819f016234641b6878d018602ac6fe91832696426437f805900a2104420380331c0237dc78c8dea84bf3794058834b047249e4ab083031bee346409a8de91be606d40dc81b71bce4c146ff8df504be3fba1a5c34b1a3237940e18135015605348f8434b83d207c46f781f3009a37a40da81b71bce0d2c6fa8df3066e0e2c4c34d4d88ea46424c3cdef1bd637c414e82851515097e393872f22721e4c4c381df03d207c46f58def04be0a149834987847655842df85dd1bee380423f84091ad91e366f481b71bea06e46ff81b51bce02c43c6823924f20c0c70191110e5a1e0c881478d9bd206dc6fa81b51bce01340f981f11bde0d2c19b81d3130d02ae68c804d018604d43c68e0324f207a40f88deb1bde00cc02886f90e021c943b690931bea02ac6a69116a127067c0dd9093260a04923c6cd19026a030c026819f253a048491b8003000a00cc88d8deb055e0ad43c68df1231237ba91bc135009a0484061819f246e01440059368a46f0db401e804d033e030c090918d222a379c15d81bb1be9460e68c84f1009a02c46fe932509ea13dc6ff8df7037a06e491b89771bce37a47008e0301863c64090918d006637aa026cde501624c9c1818d19009a0db409a804f1c0637a48c181b5037207a49af93051bfe55842df8df71fde13f423f872f0f260f82993c0b1047207a40268d1906da460c70151d58902380a026c0b1009a4d7c6f5937b1bc901366f293271c02177470185e31bee120468c93fd009a37fc0df81b923a94ff6058823903d237ac9bdcd191be6093c6f8838b06fe47568ea8de8809b37dc27e8e030b7e067c18181290e5e1e4c6b683e3009a003c009911b05760ad49bd8df4a64f3464058825304aa37ac6f98df11b2e0c5c6f280ab1c1549e6058823b0bba3804ab08df704720c0c2df819f1a32102491b8dff08fe379427e8d6d213604a291bc1bf037237940558de8a3e334640f4898d230737ac129824f222f38048f88df086db4c94b2f836d1bd11e16213854886db4c9c93c8e01007a06d40dc81b71bca379c6ff8df506da37cc6f69117246e0aec36b805f033e02cc38d882b0f0a13c427e86731bee16fc8c15327a53a4c9293cd2791bda0db46f2529d8902120c23b847d1bee37fc6fd8df9083a579293cc5c5049a379415c81351bd206e40db8dff1bea0c2411787530f02440a1b6c1351bd237cc992803f06da48de06293069adb13f41f0436d836e37d415d81b91bfe1b5c24181b51bce017c0cf80b101321c6c3c087851ada380488b86730b7e08fc9b5830306da37ba88bc0b3013e) (ReplayFast.packedGroup 6 0x4d2c6f8936708324c929b3d0932b9642b69f78e00a137009c23b84751c0637fc70a909b05ea42b4af180f2a697009c0269097057e4d2a888cd191cbe426437f872d21f20ff4047925b222237c40469096a2230ff404791fb049a44428fdd1fb00a9496e124866b23f7001c1144e5f9bca47ec0d88dff1a32397c093cde501ba13c42859325024d47ee6f280dd0256048c2788d1924fe4c9284bcde5007e023c06e8029212e0b0c15f82c1057a380c6f68df51bde06bc03091fb226a08846fd9367083a107c70085c51a7e43e43968d19264a496a9b3c3f307ea13c42df93b30e571cac69f50979bca023c06e80290036008402680b7102a02e406a8dfb1a3237a409a81a30246446c84c805f00061bfc6f3805301de03c41fe840f212e38029a5ce511c0617bc11d5327857e4c1e01391e2a3f744843a8812b23f634fa93cd13f246f0c0c11e47398e721e0c18491e09c17030c7055225882237f290cd2431c01484e68c82492cb1024623780dd004e125424b84911bee37fc6fc85511c860e5c04851f3849a34628f8c01b0042013405c8221016e122c6fd51659f02397e02685848be317a42f886ae812310ec1979650811f0a9c013808f012208e240dcdfb263e03646f48df11a3204d420495ca8123397c701881b1bee0244047809701ba0084026830305ea47c42df85dd0bce19dc15c8e0129a2136c6f285871bfe3fbc72e872f1bf21e4c3268d6d1bde10048b28dfaa3e3023c1539183804e08ea72fc08f054e009c11c82bb1cbe37d284dc029004e38542f7864905ea426a40dc08f1036261c17a8091011e00a415d82b31c0637bc2f7864b21375344b3a4e5fa6ea023a40dc08f054e009c11c4091811e0a9c013809104711cee7218df88123023c0488e030576261a342c73b0255024604782a701ba009c048848b092a125c2488dfb1bee37fc6fc868504820c0ca3c8de509fa3fbc39dd09b25511a1604884951bee12446fc8397092e37fc2458dfb011e025c06e8029003600842df85dd1c0210041ef878b0e661a1419794171c860ae40788de68d0b02442df84911bf2125c6ff84951bee0a9c06e8027009a0a046f782b31bea0df41818e5d1bc9024604782a700360084013804d016e02441408def056637d411d8e5f2ca9024601082a70036023c0148027282e024411d82b98bce54ba048c029065e023c15380dd009a136c07884d71bca11546f38df90d0a16fc2f78df71036161c6ff408f854e37b415c8e03011e1a046f682b11bde0adc6fa8091067e00a4010801b282e023c15c8e03009a1cec6ff95372303484c26d85868e7737b41588def0572380c3268df90c6e0adc6fa8091067e379c19782ab1be200840478d19003638ec6f480970126037401485511c861cd439d86fd0f3e1f7421d857300120e5c2788df724fe4f246fe83fd039902466f682ab1be2013401082a7011e0adc6fa801b016e0ac46f7802705ca42e2047cded055637c415b8df501160a9c06e804d011e0df41c283031bd20dfcacc8de4811f0ae470184911bf212546fb8397092e37fc00d82b11bde0aac6f882b71bea025c048808f01ba00a4010832f282e0cfc6f385511c861cd439d879f087618dc6378deb03c21b940198d18a2cb59c41588deca29b0dfc6f85131870237a2888c41b1c0135366a681f303ea36046fe81f127de380c6f7848d07d237e432c863d1a3210346314d4d80560fecac6967507ee124c6fc8e0300c644446f6841b03e237bc15a81e91bd637fc1108e011a32094c0198ee71a9944460ef841b1c021a1c8888d18a0ef069c83b51118b8a0ae4126822b0eae1eccb3b5103883e4862734c0d90975399e18496609cb70ae427e85cb2cc9394623b848108fa37ec6fb8df900d620526b3c1350346037400293052c92476a005c1af0dfa00fc11096451bde1be43c4800b00261fe415b8ded1a324dac2df85ef100637da4bbc1af007e088409a8d510dbe1be437e87890e4a25fc09184f10016004c6a78e0312ee37dc23988032c8a16fc73446df8442466c02983fd0806103c2068df71c0237f436f85e31b020fda6a8c1af007e08840018009000a00cc0918deb0e5e44849b387930b7e200c6fb85ef1c06353e23b82bb226919ae1248d5086db0b0c8a641cd818605040294121856a5402055cdf5070637ca02bd0f91a7d013668c80ab07fa015c6fd8221039a37dc0268ded016610342078dfd1c02490c93f8dad0b7e176c2788dff1c063794090836d057259b46dc8df50376379a055c0571bf608840e68df7009a37b4055847708ea11c47018dff1bf20e9c68c8d67044f09340bfcd831c0102ae68c82271bd2015c6fd8221009a37b4055805f0006002c6f381bb1bca37d409a8d4f24b502ae1138de900ae37ec11080ab009a37b40cf866b1c02093438882b71bea06ec8c18de51bce016437f817f12b519ae0e68df7016619ac7018d238bb6490a335c0571bf608840e68df7009a37b4020819f01660db415c91350dfa014c002839f08360fcc278911f1bc9089e02b8dfb044202ac0268ded033e06d40db8d191bce37d402f82b70e220924aa54221818e3462055cd190b7e07346fb80b3015619ac8f940ab809a37b415b8227044237d48c19189015519ae2df81cd1bee01346f680b30cd637f499292431c0209347338003222119ae0e684191bed))) (q (ReplayFast.packedGroup 6 0xe5c21d854d28391ce60938df71bca006c010804d08de11cc05b931f1a3217ec6f44415a126039470185871bda37940d481271bee037402682cf059237d46f78309066e1ce4388815d08fe15348a58dfe81cb161c6f68de50352049c6fb808f0b96120407284151be2424c70a8d190612397c6fa441581ca02d40938df70b0e37b42e58de50352037402682bd058237bc6fa81e52cd60cdc1848e5b09e2208c6ff874f0e6610540ae40e5824e37dc2c38ded0b96379407290931c16399c6f840e5824e37dc24085871bda172c6f281a900be00fc04787190e3643e43c98e151c8637c499180e51a32005400383e3023e4452721cde50b0e37b47338e149c230c247084e15824e37dc2408de50352023c02f803f0e361e4c38c90f90b0e37b42e580dd2236013e88e8231002a0f7c0278d189c17049c6fb8de501ba006c010804d0172088405b8dfb091212146ff8e5d1bf1161e01385871c16424c24f8df09c1705542c38e0b004e385416282cb1bde37d491b87109c2b161c8c14e0b824e37dc00d8021004e0134237848108fe380c6ff82cd048202dc17a80f309b6253626b941c8b0f009c2c382cb0bcf4dd411c458782aa54f40138587212637c48ac82f50646382c68c45879bca16fc6fa85871c02177470185d70bce049c6fb84810352023c02f80dd227e13c427e8dff0e2237bc40d832f22ca3b4a40dcde500be06a4047803f24c91c466f2805f0352023c01f87190f0647822f3c1271bee380c2408de50352017c01f808f01ba00a4013804d06064c9c6f890930472563c389871b016a37bc3998793066e05742a6865308aa37e41cb8e4307c648046ff458782aa049c6fb8de50036008402685ff0e220b348f8858708de11cc05b8dfb263e206c06c8de90df237c468c872522fa04d418191ce8b0f049c0aa85ff0e220b348f885e71bca06a402f8df7007e023c06e802900360084013804d013242649838fef278637fc27884970b0e136ca6d82388e2354f4b1585f30d5203ca113c0ef01e217c2093c1271bca38546f683091bea37cc11381a32261089e6f281271c2a37b46f983091bea45346f281271be60c246fa8d19129a089c2df808f01ba00a484982491c9e12541c08de9026a557484c812509e20fcc1fe88a90e21393e0479093129a089c2df8d190492379409383091bea397c7018e4f1c02425c11385df0baa380c09383030052006c0108027009a1a2c6fd91031e220df284bd09323420b7c00692030ed5397e16082c71be237bc849824926c9385668c894d044e049c1818de5007e009c2f785e322b2563c11c8e031c0237c46f782cb0d12424c12a8df5035e4d843b69594929b346409383031bca009c84b894d264a04d494e8df31bd2380c70a8e5ea12f11bc1138127060637940108027009a425c05091111c0209541268df1234a37b2888c5e31bda0c24124909bacb237d284bc04d047237b412682491c0237c42ed8e511c0525364a6808d012a11bc11385bf1bca023c06e802900b20ff41f984f1024a4264aae8ded0bde178c7018e01253a48924a6c09508de089c0938de501ba006c37c8725221a049427890971bf611c423b8ea91bf2380c84d85db1bda3804184824d129a37d46f9837f01b5425e014846f01ba02546f286f90e4a049427883f3009a10746fe84f52cd1253611385bf024e379400d804d061244dc40acdf5261637ba116cde5003600840268814844f00a411683f5044e105c6fd4815a45603646fa91a5061237b2113c029045a0fd41fd81270606379400d8021129a37fc2858d19264a089c0d181af035237a46fa8de71c7637c4b2b8def0836346411083fd1c02572c380876d2bad089e014822d07f625346ff850b1a324c9411083f507fa13c46f2808f01ba049440a930d213211dc6fc86ff1c06426c02c82271bd925361108de5036211d468c8815805208b41fa83fd07f613c46f2808f01ba2054092911f2132000c4a64815824e0c0c6f281351be637a440a8e5fac5a37b240ac027047908b609383031bca023c06e8027016a11bc249848d090e09046ff8df91bf637b40d8806304420c246fa8df3045a447c1c08d19026a37a2116cde5092637fc01484f109ea0fdc20c8dfc824f379404780dd0052049c2378493091a121c6ff8df91bf606c40318221227e13c427a8dfd045a10641fb422d824e124c6ff8de508de06c42438dfb0442023c2468df900c600fc38d87b30e3243e424a8e030b7e346440a8e010bc637b469f822f045a37bc1248deb1a4237c240ac40f0d0e12b2093cd19102a37c40148e5f07e6135c27883f51bca0374093850b1bfe06c40959099212e04d46f9838f1bd1425e84985bf1bca023cae28ded0be217bc0778e031bce120c6dc4127902a37c484980291cbe0fd42df83f309ae42740478dfd0a324c9409390990dfe57146f685e31c021044ae54815a22237ec0148e5f07ea0fcc00d8021009a425c06c881506da48e2888c0291cbe0fd42df83f3011e08848888dff0a1637f468c937b024e4c942068df10e5a42649a590f90dfe37b4029800704614dee0148e5f07e644446ff850b1bfa023c093872d21324c9487c840d0dfe4d9c92d8deca22308840148e5f07ea16fc1f984d709e2379404780dd036211d489f805f2806379c6f680ef0be1397e1fe8e5f21321bfc68c91111bda) (q (ReplayFast.packedGroup 6 0x13c10e93232299087608e8ded0122379c6f2803f011e009c9b291451bde078419f92e91bd64cec14190ef1be1013e2df85cb2ccd01260938df71bca13c408e8ded007e023c06e8309045e193c701843b226a1c4c88d86fd0ea2013c1ec83db009247ec68c4049823a37b46f2803f01ba087437180491a31013e6f2808f01ba446c01f91350ea244cc08e8ded024e013c6fb464f845e04746f6831d1bfe02446f381271bee379401f808f0036172c1f09135223a44cc3a89323046237c400a91c707be51e46fd43e1863a37fc0488de70036008402680631bf2123c2af941d016d08be18e8dff0122379c02680b5045e018c3278df8845f0f846f8811d1bda379401f808f226a1d441178e03059237bc99190f0845f049c6fb808f0b964c8c11743e1823a37b40938df71bca00fc04782c3057a380c6f785cb00c243d469f411d863a37fc6f2803f011e013408e80b5058a0b2c15f82cd1bde37d46f88e0300c206bc849871b0f3e17349008d190e2a16fc6f2803f023a0afc6f89093011e0b146f78061059637d40d79135226602446f380f101de049c6fb867507c21b1c204888e8e2b0c746ff811d058a37bc1668e0300c2023c15f8df12126379401f82cb1bea06bc38d879f0b9a02d406e8027009a480493c45cd8122379c0938df70a9a157c4168df8823b04742e681271bee379406e80271a32100c8c185bf07c21e3c84c823906064ecc4c3411d8b9a0c746ff80911bce049c6fb8de5011e009c2788715023a346409a8de9103637e439c86ee8e2b34646f284f1063a37fc20a808f01ba009c3958715035e37d401385e6911f1abc2eb8e009047125c719481b891e41fa395c31d1bfe02446f3804d00c637e4247864f8abe15fa2e6c31d1bfe10540488de71bca023c06e801b0042009c0268dfb223212246f481a31a3204d42e684f10afe157c6fc80630e29173618e8dff0122379c6f2808f01ba447c0318df90abe41aa20ac01b0042013405c8221016e12246fd431d804e10546f685cd0596478c20a8ded0b9a0b2c6f281b1024e37dc27e80911bce03c4077808f01ba009c7f7872f0f261cac89f806100c6003c6f78df907c60cfc2df8ed30482193c18e86ae8e57009c40d45cd882a37b40138df50b9a1cac8498df1057e206e70587398b7e08ea395cdf50e56049c6fb80dd1bca17347f7872f0f26448420a8ded036213f40488de701de00fc0478027227e59140078def07c60b142df843b0482380c95c86d7124d1cae0938df701ba37942e68fef0e5e1e4c89084151bda06c427e803f011e1cac89f964513591cae0488de701e2424c6f882bf2b8616fc70545cd882a37b49938df121260c0c6f281b1024e37dc27e856b0122379c0788027047a08e42e68674882b10546f881271bee1ce470185cb1036049c6fb8de501ba0af41608def1bea0c243958fee9037379440d8e671c15206e0938df70e72380c2e584151be2379427e808f2cda598239cc4151be237940d881271bee13f404780dd058647c421d913f0e720c246f4873b870a37d221dc0911bce00a4013806100c637bc21d8df88e7310546f882c323e237940d881271bee13f404780dd223e44fc7089596882b105468c47118c9a2c422c3c5cb2646039220ad0931bca06c40938df709fa02446f3808f0052009c12480e50b96380c20a806100c637bc6fc82c908771244326828102da115220acde5011e06c46f981271bee13f406e911f227e04d41848e4b1bd10396944958907c502460938df71bca00fc047805f0352161c6f6873b1be210ec84985bf012237fc27e847f0e361e4c1f1801526464512048c0911bea008439d8df1082a006c02690930e7202dc0728e030b0e37b40aa81271bee3794014881b08f211cc6fc931f1a3237a440683031e9e1c4240dc0911bea008439d8df1082a006c02690930e7202dc6f281a900be055401f808f01ba00a4389873310360c0c1be832f282e0574079854d1299206e02f85871bda37940d4873b1be2424c21d85bf011e4c8c88e40918e7637c42c38ded1bca0c24048473b81ca380c2c38ded1bca06a402f81271bee023c06e801b0042013416191f10e7202dc06a80d91a3237a46fd813508e637cc708911a8e7303947018de50352017c0938df7007e023c2378491092e122c38d8df91bfe37ec3c9873a887703947018de50352017c0938df7007e023c6f890930e721c6c3c9843b0922125c2458df91bfe37ec39dc39709fa51e41ee443b9be237942c38ded08760c246fa8303082a0554014801b004201343888de5009a0554a9e80e51c0637c420a843b0606161c6f683091bea206c6ff8021003602dc84981a9011e017c01f87390e261ccc06e804d27a20df4326832f0e75206e010801b016e00a401393d1111e0df4a0b8f1123020d2239ccde50b0e37b421d83091bea0c0c6f8841501ca380c0aa81271bee00a400d8021009a11bc23c80b71bf24f44326871186fa505c41e443b9be210542c38ded024e37dc6f2801b0042013421d846f08e602dc98f8d19101a37a221dcdf1212603947018de50352017c0938df7011e0374026913f09e213f46ff84970b09024620a909301ca380c2c38ded1bca06a402f81271bee00fc047801b0042009c02687390e2620ac388881b0e661e6c27884fd1bde0cbc6ff8091050202dc31b864d1bf2) (ReplayFast.packedGroup 6 0x18c1088dfb008a023c8498d190696023470182af1dce1b9c8c885bf00664d7c6f5434b811e34640268019016e122c70185c3055e3b9c8964211808a023c1688d19009a0844700801904aa103c05b834b07c237dc3b78e030876125c24882411bfe37e41818ee71bca13f434292a9000a1e4c38186e286973464700840f011e1a3412a834b1bee0fac56b434b8b7e3464047868d04aa424c3b78e03092219dc6fc91950f221db4aeb82e11bde0a0c3a54211811e3464026834b1bee11cc39c85bf0bba17842eb8e03055e1a2c39d8211049e37ac6f993a12226365c339866f1bea0c546f286370dae1abc0d78dff0dde37e4247855b1e2908468498d190dc6002401988031bd61e442dd81e90eda084414182dc8e771a2c2398d190806424c91d4739869637dc04782d11a3201349af8deb0066093c37187010eda58dc11d843b27550d2e2f1834b0bc6013424a93aa8e57109469e4715ab1e202c151422f845e37a2371c4032b4119d616191ee8c9f437c11d45e788121b822e6c76705bd15fe1579134882b0c246f242219bee37b41558043044211bc9898e030922125c6fc8dff00c60e5ca3c84148877380c2488df9092e37fca3c839700c6010c110846f03e237bc15484159dce44d4899963907b90f866f8868d212612542468e031bf208ec0f481f11bd637bc128931c869735341a543db809a124c1ed82bf06da4eaa1edcdad1bfa10342498df1073e0fec2788d7f1bca4c949b386f90e4a08f411d8303059604a40d78df48733597c73b83031be2424c00d804d26ea37d41ed83991be60c6418a8de52c82359c9b443db9bea37bc0338de7254e0cdc43a4399acbe39dc1819093065e49ac3c191291bc90db66b980d51bd203646fd822f9be60c0c18b8319062a37944bb8df4845b59746f7421d8492424c37e932500b107866f281af1cf902361168d19011a37c4700848b045e0e646f68249055637a484983db0b7e08746fe84290c6a16ec6f581e10456443437c965f2b55087670085db1bee16fc1168d19011a37c4245822f073237b412482ab1bd2424c0a0821d00b255746b087010e8602543b6836c87b708b424580a10d050e6605085dd0d0508b61168e0086db0b6c1ab81c486d7122c25d431d81ae122c9d4422f81ae08b62458425097508762038d231bed04ae1cf8d82824f0afc2f3411d82ee379a072c40925d902ae0d3935081231194259405781b20db2024cde91a32015c024808f9be202361c68df280af013c02680570586462a027c01b0046009403580191bf2380423c8df70bb6107c9eb40498092013402280471bda37dc40685fb08f20c0c6fa8df90e460df49828de7065e013a02bcde91a3237c402b8ded011e37d404683031bd23464024809508de01342c28583012213c4365854d09a64c146f3897f21be1c9c39687330f0605748f0832f1bde0a0432590d5062a37ca046cd19009204d40468097239e365c7008deb0bba574c8219634812311bc02680910b09023e6f48d1900ae37b4237804d0092161404780918e4637e423c8df70bde35fc11d408f809a01249828de7009e0cbc9ba837c80af17ec055404f812a11bc2c28d4509e215341cc881080930b341678ded0bf637d200dc1271bee02446f3801b08fe11e46ff87231bf1006e0488de71bca023c06e801b0042013418e8dff0092013c02b8e030876125c05b80e51bf64c7c8e38de91be2346409a843281cb04740728de8823b04ac02780571c0610ec18e8dff082a012408e8ded024e37dc6f2803f011e006c0108e0528f234646f8920b043a1e443c990f90e06496c08d8058843b049c6fb811d1bda51e4010801b00ae380c18e8dff1c0a37c40958d191ac216fc6f2808f007e012402784150876482c9548e6f1bf104ae02b8e03023a37b418e8dff003600840728de91c0a34641248df081cb013c18e8dff082a01240938df706d6379202bc31d1bfe013c20a80490122379c0938df71bca006c02b8df1238e37ec072836b1bd10396027831d1bfe015c6f880491bca04746f68415011e049c6fb85cb2cda1cea02bc1271bee04746f685cb063a37fc027841500923794047801b00424c8c07281a31bd2446468c8e071bf5013e024811d1bda049c6fb8de5011e013c02b821d1c06172cb368df505820b1c6f88def26464e3489b8dfb0eae1e4c9ab930880af02d4024811d1bda0c746ff81271bee379406e80890442424c6fd8df1045a0b0c15e812b1c0637bc39685cb00ad0876024811d1bda379404780dd059e0b246fa8def035e0c248da404f809204746f6831d1bfe02446f38de5011e03742af8df900c6013c10e8e03059e37d40d7919c843b013c0488de7063a37fc2af8df90a9a012408e8ded024e37dc6f2808f0b9659b49ae8df50c7a0b1c6f7404f816a012418e8dff1bca03740448221212637ec6f8822d05860af40958e031bde1c9c3cd85cc809304746f6831d1bfe049c6fb804d09e201241109093082a37ec6f880b5045a0b0c15e857f1c0637bc2e58d3f289a1732024c1271bee3794278811d1bda0c746ff801b004201240d181af1bd237d44118d191c06013c88c8dfb1c0e0e146f8404f816a38ca024c11d1bda049c6fb80491bea013c16082c7059e37c46f78e0300c207942e5932327c1013e27883e1023a37b46f980491bea049c6fb831d1bfe)))) (q (q (ReplayFast.packedGroup 6 0x7046f68249009a37940d481b11bce37fc03390851c061df490c42219d0608761108def00d204746fd804f042237dc023808f038237b41558d190492424c01e804d073e087489a80631bf2123498580b71bea0b2470182650b7e129445483fd211909961088df700c637e424681c11bda490c49d85c51c0108761108def00d204746fd82111bee011c047804d043a09941fa930b016e0fcc6fa82c90949099668c803d011e424c0e08ded055608446fb848d1bf209242498dff26a21d9c08e8dfb092a4bac7014221823a37ec02782111bee023c0e08ded055634641249093007a01849b291350b7e0e7c10e93d521da380a10ecd19011e07046f682111bee0ff420c821c823b013c1088df7008e023c0e08ded055634641249093009a121c08e808d003202dc1648def04ca08849b24265823a08446fb8047090e01340468019016e0b3c7418df4823b08446fb811d044316fc2c04157834637a208ec2211bf2380c1088df7090e0134023834b05be0f849858def0c7a07046f681e5009e023c1558d190492006c89b874f22721e6c132832f096e115c21c854d02ae047216fc2211bf2018c1088df7090e013c023808f038237b41558d190492424c02682df26ca105440a42df811e07046f682ab212608846fc80631a3200f4027871b0f3e380c9428767042237dc2438249069616fc1fa839505bd1056027808f038237b41558d190492424c20a911c87c337d40d981a51bfe477c6f4434b9c0608446fb808f038237b468c824921260ff420f841d043a38043b5878c8443380c1088df7011e07046f682ab1a32092484982211bea0d2c967841d03c10d2e0e0808f1c0608846fa8ded0556346412490930b7e0d2c76481e0869707041088df7011e380c1108df5009e37b41559093211a13c4b368de4844308446fb8487009e346404781c11bda0924026877d0e563802027c2111bee08846fd804f0b0108861a58dff011e07046f682ab21263464124822103c237d41088df7008e11dc2388e031bf201ac842404f809a08446fb8047009e380c23e8df9224a48e420b908c809f0d2c6ff808f038237b415590931a32092411081e11bea08446fb8047009e42121a5c08f038237b415590931a32092411081e11bea08446fb8047009a11d4241847b1bf6380c6fc82cf2249088623782111bee08846ff8475217e37ea110c2111b5a37da108c211012a088208dc11b1bc908460e08ded042237ec1a58d19011e0924155822121261b841fe8e771bd237940d891df1bfd0d2e2e585c7011a380a110c2111bf6023c0e08ded0556346412490931bca37cc11085bf0696380c04684090bce44b423f8df91bfe01241f08e4b04920c247318753221a426437c93b3000a19aa1f0c4f109ee206c6fe8149033641ba1a5c08f038237b46f282111bf60aac849804d0902161c27884fd2a2637fa110cde5011e07046f682ab1a320924849803d0442380c2e584810b0e24ec8a2911d0ff2001c08f95fc844308446fd808f038237b41558d190492424c046848b0b8e10248968df91a9237bc89b910d0df2016499284231a7908461e7808f038237b41558d190492424c0268e070442100c2398e030dc216fc1088def00d20b2405b8de5069620fc1cec03d0ff244d48c8920b0df21d440038059023e08a21a5c1af073a37d2108c1c11bda34640478249055611cc84984030dc216fc7038e03042237d41a58de5073b06c49118dfe869707046f681e500c211cc68c8403011e0aac1249093007a1fe489a920b0df21d4402c8229023e3792108c1c11bda079403084731a32023c1558249212600f474191350ea2105411441c1811e424c68c8211054e0b341628e031bde07046fd83e11bee100c3b7839d069638021f0c211016a4fbc1f08211059a380c04781c11bf61a2c68c8e0104aa103c56b43e18422023c1628def054e029c8498d1907fa0e746f581e9008a006c01683b504250e9668c808f04aa0f8470041c18422023c68c81c1074a095421d43a5859a380c1d286890877109470043a5854e0b3470182c51bde0b2c6fa843b016a424c1d285cd00c2424c68c803d009a45243cc87e10ff219c40d981ab06c637fc6f3858304ca1c8c2a68015105e37e21d2c2cd1c06120420b8df6873b00cc1278285073a01520e0c211058a37bc1668e03011e424c68c81c11c02095434483a51bd61d7421dc6370c7a4b546fc43a583823804022801b03d241a40f4808f1a32095410882c51bde0b3470180a7008a006c6fc863d005a0e7c1d28df70cb2102456a41c184220b1416681c11bf24b541d084651e360f1a0e0c211058a37bc1668e030c7a023c84982d107c20704acd43e19a32093c1a5c1c11bd50846022808f2126346401e804d042237ec8928df900c60f846fb834b08f20e5c12a824f1c0202346f58df31c064d7c8898d97062a0c6415785bf0bae37d46f286af035e44d489983df07c60ff420384f1284e37f21f0c2111bf601140268487016e009400c8e010bc6107c925434b842237ec022804d085a0d2c6ff8489258202dc6f78019011a380c31e8019011a1954443434b842237ec0478d1906960ff4204808d1c063b9c157839708f2018c8498d19007a44d489983e12c720f8a1f0c2af2126018c68c803d0e361e7c942876705bf0abc16f865d0966115c21b434b88f2) (q (ReplayFast.packedGroup 6 0x1be4b2d84f109fa208c6ff401d808e03546f8800d1bee001c1568df5055637b4b199654801b001c1568df5055237bc1578e03055637b49ba905c800f011c05c809d1a32001c0258df7003a003498f8ea908ea013c6ff8ded0a16078487f401d809a37c468c8249003a37b2006c007009a011c06d80491bf237a40258df71bca34640068ded00aa1be4392910d082e423496784f10b7e593440840499bca11f423d804880ab37a40068ded1bca346409a804d008e036c6f88007009637dc05c8051082e00142c088430b7e13c4ae2909910210036006804701424e4c6f28d19026a01346f88047017256ac11687010eda01346f8800d000e012c6fb80470172410c82e85e31c061e34700401d809a37c40038d19003a395a026c007009637dc04a8de5008e02e405180a11a32013406c80d51ca237ec6f48e03009e04d46f68df306fe37d4a2591f31c02176c83a400d800e012c6fb80951bca011c05c8d19060600346f6805508ee11c47018df9074e023c06a8de9026a1d548f9817e811f001c181800d1bda015423a8dff0936012c6fb80951bca011c05c809d1a3237c406d82491d521d54285932480ab37940238d191bf64c7c06c8de9101a37c2006c303009637dc04a8de5008e02e468c800d1bd6013c6fd931f01b237a46f88135049e56ac0e0912907321be4982876d03e21c9409484f1235e380402a95611c050156023804f1bf603646f8931f1bd2012c6fb8689090620cc6ff855d1be9013e0258df71a3211d423b8dff1c0617bc1ed400d808e02840258df71e32380400e81e91a3208ec0068df10bde380c23b8689253a4c7c992814d1325012e6f2804708e6120423f8dfb263e012670180491bfd00760f480470142346411d800d1be209547008f190bba47546fb400d808e028402680d91ca237ec70184730bde37da003c00d000e37b402593751bca011c05c80a11a3208e411f90e71bd6093c1298df11c02036406a85e31bf637a46fb801d24c5012e0068de51a32012c6f2808f02ae011c0478de50352379c00680071bda01540278df10172346400d80ad1bde5974b2a40ad83b24d1a047c00d000e37b402a8de5008e02e468c803d222a0014019911b1bd60c0c10e4055808e006c030805f1bde379c0f8934725d20e244804007801a34646f28007009737cc09a9130800f012c0068de5008e02e468c80551be2001c37f87011e6a1d0c3b68de905b6068c1ab8ac4800f012c02380b91a3201440478003000d023e0238de5034637a498f81b11bfe02e468c805928f21034b298df6800f01546f8804b1bca011c05c80a31a3200f43fc9135222a50b437c8751000e13c402c822b07fa0f642df83f91bed0156b17800c809f379402380d51bd2068c06c8dfb0172028c68c803d0ff2445437c800500b2013c88f84031bfa13c493f8df68097484c006cde5008e02e40518d19007a37d40d7804b1be2036406a8dfb1bd204d40068ded0612512c12692471c02023c6f5400d9bca3464023804b1be203546f4800d1bea202c6f5967d1a32202c6f58033008e0db46f280d51bd204d406c8dfb035e02e401e825322b2563c70081f31bde1784b2286fd0dbd012e0068d190096093c124811b1bd607a46f6404b808e02e468c803d1bca37d40d780ad226a1d4489087f90e7a1be405180551bda0c24a25911d24b6084408e85bf0096004437193b31bee13c48ff4055801a346402a80331bd608760f48047014208e202ac00d1bca37d40d78d19007a011c05c80ad0ff21be405091152cbe37a498f8d9700aa37aa056c047013a006c03080631bde37e40568deb03d641a2108c3090451046e02380a11a32092411c8dec815b00346f28df51a32093c0568ded061221ca056d67b001b37d40068ded015a006c0308def03e2018c6fc93bb008d015668c824f008e02e405180552c66046a0e0c123220256aa056c3031bca06bc02380b91a3200f43fc91350e7a4484056811d9bca06bc02380b91a3200f400d804d1bf64c7c06c8de91be245f49338de72c962b12056cde5035e346401e804701721fe437c80a3013a026c00d849b015a37c406d8df3062a0c64b1f8deb0066093cb199191023737dc20790ac815b011c68c80d5045d00361818de51bea06bc02380b90146346401e800d2896491c12682491bd638046f880d91bf6023e04787f9226a446c37c8751000a00440298231080616fc9218df6811f01846908dee801b0c0c6f28df5035e011c05c80a31a324c9409a8de9263e03546f88249011e49fc6fb8403073a000c00692450cd5023e68c80471bca04d46f482191bea02e400d804d09e21b2c41583291bce0bc40ec816e809f10340a08058808f08446fb821d008e124c8a04047843a04746fd82111bee011c0e08ded011e34640268de5035e06a40d88df51bce37fc9858067210a37bc701868b009e046c722404f842237dc68c808f038237b4124821d1bca06bc6fa804d0352379c0338047036237fc8428e03023a37ec345930b1bde013c1559093015a1be4380910d0eda44dc16e93f90b7e0a0c6f590e307f502b602782111bee346404781c11bda0924849805907fa0e7c1f9404f838237b402682111bee011c1108df5261637bc02783ed043a37940d481b11bce37fc03385110a1602b405b404f844237d410e804f042237dc0238d19011e) (ReplayFast.packedGroup 6 0x207432d8775069a0c3410c822d11da2682116c6a30c6a5442115c1e106be0bb435886a5045a434c4149055171e207c27c865b0ad61dec4098d1f02aa0d34115422d8a4214a486483c11371070636386a70d4a0704056822d29a9099694d9582845b027401d822c84570ce412e863b1e362f320e0c22d0382027436386c90d4e08ac6568cd723b215b48698b8f04ca559a115c22b045a055c04e80170d8e1a8c35382dd2a4a16f401d8919295a329c5d784c505be148c29588cd1382041c0eb94d30633058c1a4829903290b7e8698e931e72309216ec22d02ae027435382dd21a6514426082df16c615b47498f3916890b7e04e815705ba514411683530982434c40f87cd178615b42a982251d2610b432d8b89256a039a16ec22d0a4a5142115c09d02ae08b40e0831905ba1b1c35386a504560b7c05683990c520db21cccc33069e2d921b6c6a50d4e1b1c04e8157045a070418c82dd05be02b411585ff22ae540c40f87b7182a42dc61242dd8d8e15342be82dc86331b1c29185250c5232b216ec5ff22ae20743de85e10d8e1ac416e830f884e150a16fd273045702742ff9157103a1ef435386a50ba6178411681c102ae1b1c358822b015a251c2be82650c52148c2a182dd19b63374781865f05bd0b76262856d171e14141848fa684cb32b4a3b8cd6845702742ff9157103a1dd4828822d0382055c358826505da0d7c115937925ba13f416e834d17910b762ef86c70c52150c80a83831fe9099604e85ff22ae207c3db822d038230946198629216e3052116c6c715de1b1c1328c29038233244908157002e1b2435382dd045a0d6c1a2834302c6563c16f830f0632039c1a5d52511990c6613b88cc861f315c29185430c4e0c167d483091dc10b7e36386a70d4a174c31485230a863eac1848ee285bb1b1c1328c290382332404e8ccf0cbe333400f93ac845b1b1c35286a704ca30a40568cc3038233246518157013a05e435890550db6148c9f58835106e0efc3e68777191a2eec1758353061e2d74716801f176633320e0c6c70d62070440f86d10c3a2bbc35886d30a4a2b9a115c30f09ea43320e0c157013a1b1c0e0822b007608b4132c6c7045f0d345dd422d8d8e02740ab81c104561f343db87e5045a08bc5ae8c291986130c2728265199a16cc17f8bba84cb1a8c353826f011a36941a4423181ea1392117c7b7045a027435385250982434c1178b6328ea2d12117c4c10a4a1edc0ab809d0d4e08bc11082310ada336c2c69275178508c629290d3103a1ef426086b10d4e2e3c28283051026163479c8cda845f458c616422d8d8e1a9c3528129015a30a2115cb57045652b41178c250d4e08b41ad834304de32c4a388cb2845f0d7c116d16d25b908ae35386a5015a5352114c34d175d07861af82ed023e14ac9bc41c18f6e1b1c1a9817f977604a45d741578d920704364809d02ae455c40f87b70d8e2fe40bf812917ed05fe36486c717f21a940f088ed135e14ac0bf8bff013a055c35886a7250e300c5bd834d17da08864a3826f0cb60d0c1ad905484233f1414f865b111507863648c050d8e1b2481f817f17fe02740ab9157104a08440f08c02842351ec168876083c31b245f786c7207e02740ab9157104a1bc45fc82210cb60894347856d09422ff408d8bf482ff02740ab9157104a1bc4364817f17de30140f0821107862fd4250868f0cbe300c32d82218d921a8c94f821d97da0d345bd421182fe1b245f786c7013a055c8ab881f0f6e2fe485b8bf683e7041c5ec41e18d92070659c835316f505fe04e815722ae207c3db86c90d8e2fe409483c117ed055e3648c050c462ad2094c4c10a4a138208dc6c70d4a55f495981610235049e1a78b88813b2f4c35286a70d8e02741a68c3d015b4abc056949082373e042c240ad9c4e213204ecce10d8e334c26286b1013a20743648c0917a60bac37686a50236207c3db87e5015a20243d29163196e34040948cef0c2a049c2da412987820f0c6348ca10c421284347845b0cb610b431c92b519f9049e1028b02823b186c2da411b8a4a14a42958cb718d223b44ed40ad904202763638cd30d923024352809d208e148429290c9196d027682789da811f06fc2c2408d84de195a02ac02d0b4e09dc028c4450cad013e35586a30641013623a81b30ff1012e064857e809301247da828b1ea1012614782891e89011e065923e803b31ac71e8d2718fd006e33d86830922195a006c0c30fdd002e21f9268800f002c181804b1bda37940038047001a202c6f596732cdd00360058303009637b468c801d000e011c6f880db055e0aa40068e031bde37dc04690432c6217fc2f68df927c64b52005c04b1bda379468c801d1bd204d400380470172006c0058df101b60abc15482ad001a380c6f78df51bee02340f884092b96013437c91e71bcd002e0258ded000e3794023800b1bea01246f796731bd607a40934049801637d40258ded0092379468c801d1bd204d402380b9003607c40268de7231a00cc6f58295041d002e02380d91bf6012c6f680491bca346400e8de9026a001c04b809301720aec6a88e0300a21be4005943a809b4d1c48092e8809737cc00382b71bea0aac8a64049800e0e946f682ab056e426a00ec007008e03546f882ad1bea0aa46f782af1c060aac6f680971bca34640068df7003a))) (q (ReplayFast.packedGroup 6 0x29760d495bc939f0a6ca2341d383a60e4a4e1c2892b7d2706a2c83f4935b0e8423483c6930f0cfc04f80a12a123d0c074890092ff0b24326929692ef1a946af494d83661b5c9c7492782162182165c2cb047d22e631688a9877e18ca44bd10b0ac5223e2788544910f133447648758b2e4fb42f982cd2c7521ce11b963a8d8b08d40fd41ff8cc207fc79142ed85da1b12426d3290da120fe1f98635080914561f686c70996145241cc52d22c520de2c586c290631e348218342905f1ab417882f302de54d2416c82d1a1e199c689482d8cbe1984686482b9a22345c32e8d1490471b1c28d4821834e06944184817aa561124a7048078cbe201c3b948158cae1944406c2c90d05202605180a105721a0a3f7c59725591f86306934c8f7b09dc0fd47a586460c94165864e8f3f3c243c8ceb9026a36423c6c2cb04811df61b782f125711dde1a68b4c8edf013c2fa476ba2ee085a3b0ce6d1e0a386c75a8f651ed2116440b475d869a2b223abc34d158510a621484b28983130435b88388eab11cc93147538346071a3a8c13d2b211d3e09d93708e770bd417988cc8e7342f4087472b8bba55ea373c0c1005e49f48ca43a987520fca370c027005647f41e446df91721b7c07d80ff13491b7e4e180f917611a5e32f93548ce711fc27983dd2c0e14d2338c485089919ae9049143039918f60768fc08c7709bcb0b801f215d183e8dd94f506850f961f286cb0996532cb1094b521be00b2302c0e902e106d607481b502e117b606780828bcf14fc8de45e38cae0a8c24893ce8baf546c681401d803a34a42e6861b0c1e34122e6cd291a1216ac69486048b9700ac13c827f059219f22d7c5a700a1161e30a90568aff09bc151455d8fca1dc481e85ae848b15747d78f71048a378a2aec8971b42094c7a04505a5c20dbc9b5832884b3188c9c3915d04b113e62d083ef0be5138e18a823529a258f225bcff11f7a0cdc77b44a58d2e138a22ec3ed27d9116e3a595ec887700a40874307860e03ec07e8a30860f297407c8bb485bf0c1c16f853119450f6e242846708a10f66afa8cae850b01ac247933c809301247188e1b050a38a216fc30719a105d616f817507f205d4035831f008a0e74a9983a10876536c1ed43a59d963a1c0988dba82eb0f640748175063d0b7e1d280e9063e116c0bac17505e20c8c36482de88b70e941ecc18d07260644074831f057e54cc22d82e7013e0f6222dc045129608d483443a5aa660c7c1d283d908770c7c0229533016606d421d845b02ea4b840f8906888b74f3c0ce443b80520bd4a68844d0a920ef42a243e187c2276220ac1bd225d0e961d2839d0d964ae428c82f105ea0fee0de8176874b41ac1d283fb20e610ea1fdd06b08d20e941fd841506461b24ac6843b885610144dc441585e20bd41c8819d02e90feea99831f072606d41ecc3db0d920c8c178951c874b0c7ca9983a506461b241ec81b507b50fe6aa783f91c9a04fc6a943f9827204cc69c43e1a80227021edd36b25c205dc01380290476532405a865308a90f66a99831f07260afc9b5823b25c2009c01581770166006cb078454874b01ac18f80450742532a1cec6a50d5a0c8a1b6d4c90ca50ce6704858f21ad0b7e9b592e102ea05cc01380b1047508be02e82a9051244ea115c43125ca155a110c6010b164e9a0f0c0452c7d070606c907882af501c69a411f8a7a4aea04ec6a50d4e1b1c04e81c1023e07840ab8221050602b493942218456148429590c92bb5055e0f086a50d4e1b1c08f80ad038202740ab8b630442148429590c913350886353822a82af078435286a70d8e047c05681c1013a055c869822d013a1a9435386c70382047c05681e102ae434c40e9051103e1fd41108cdb19ba1a9435386c7015a3ecc00b86b125a6197c1ad834304ba09ac9aa8cd70776545a116c4c528e9055e7d980170a4214ac0ab90c90766273c60e826b06920d0c0aa9192845715b4262946c83c31b1c5dd86c70d4a1a9c08f80ad1986070404e86b10456207c40e87f503c20d6c1a1927b04ba09bc6668ccf0cbe4d548338cc907863232115c6d30da2055c1e08cc90c2a333a0f0c11f013a414435886db0cb61b1c1a98b5d128e33349698cce823f1b1c08f822f1851055e29090c9283d047e0e081570d8e078411589b5023e14ac827881f0fca08b4619833905be16d219cc1e10d8e07041158157136a047c295822d18662b041028b8885bf1874560422d87860f0460f8549182a30e425984a11db108ae0f081c1013a1a9447690c9021a305429090d3104a1bc4115822d0ad63bec2b194dd05be30dcb0f8c33078630e460f865f0c424e9216fc11b0892307c216809d0d4a0704864852121a62094378881f0f4623b460a88f1002e1a8c61c84b320d2188425082730d26117405b81d505a201b406d422d813a07040f0810d0d4a4324290822b21a62074828881f0f4623b460a86a3044a196c0eb819d00da08b461b811b183e0b7c95a8c39085a117a16fc3c705bb112c328422da7fe30e2115d0d3103e1f3461684c50ada075c9cc819683c307040ab809d0d4a0d7c0f0822b2bc243242908b8f0ada0d345e1422b82ae02741af81c10d8e1a94115822d171d08ae0e086c70d4a08ac116c52121920d34a29422b838215ac3528563013a055c11581e106be0bb435890d320aa) (q (ReplayFast.packedGroup 6 0x16b2819c59f2a8d2cfe59f834f069a2c9259fcb3f06a62e1280ac07f054502be37880af0d2101561db80549feb09bc97e808c927f24fca484fe59fca0cfcabe4fef892e474a7f2c44500a219542cf92229f834acc46a86a91f813f7636385489f83111402895b70acd3ed631985bc8fe7005c72e87f30059015600b83c72afa05b402a4fab8d5e3e9e00b913c9f471be4a6c4df582c637d26ecc0171bb24abc1358e5c9ed3548c0ce4f65867e05ca7b0c23529051e5e7ab86210f2d3d661238f51871a04627a7d0991cfd3d161c183289e870cb41c94f418446183437b4f398a4e42d279ac47307b93c563048f149e5b15340ad4f198c5a046278ac6b50cba2132766c07f0549022604480528de714943794eb79d6e3b32782c4ed02253c061278d9a8c03162c30085ac9ddf0764a044ee78d5a3974771c2770691286e50d835516613b2e35783412b753b2635586a70d5a17e4895962a9d8b18d42fc4ebf8ca2195c16495ba8f870b1c3e14ea9a6863c42749d4a509d64342748c59d03d216f2743cb5d0a4a2d5a741c459100100368068ff908fe3fe479090051da200346e04e7da5564d0273bca6914c615b453a4c7f8d0e1a347f24c6d80ce3bba5a1cdff17852c1e24384ba95b311dc8764ad3869a2d0a30bc61729122b4c636861f8c4e2c1a30bc61718fe187c58d46178c2e2b4c30c8ad89cdf12346c4908c9cdb33fc7af8cb29ccf11dc241847d204d399642983c89cc7156c24794fe8b931b2c28d85c90d5a0f824e2c47108b2129c4e280749c83390474d92711e590f8666a953e85bf0b7c1f04e1f82f2387a72fc6af1cbb136c26c802c844f0f9c113802c9cb70f041094e598a4a2bba342c1a90d09395e01a81812631394623880989c9f11dc72c4e4d81da24ac109468589ee1a12725c599198e2052252c7b70949086e35a821a9c8b0234248929e91130b444444a3386a20d345194e43828e38f6276811683cb079415882609c63028c04f850d0b0938b62d3826d0ca538a609c91890249386e13782a0912f1aa444b8f589c2b1f3c67c49078922241a708c16d1c17136c0794dc780d2371a704c05f231d381e27a8a5c9c0711c406580ab23d538060dd833d10d137fe5e9856d177537f697f8cee9bf73d8494a945a99cb33948404df98a5a2d426fbc03f00823afa506c35506a6283259ac203040a2cd26fac107032937ce00e862b201126a680794211f1d25ee183897b01fe26a2509c35514251a2681986891fb9196605484490ace15a484286a90cb137c6058809f05cd20b603082a9226920ae416882a9bdf34a48d492a89bdb09bc78d4deb8d4e1aac2fa4de98e9a11b26f3c26d0b4e07ea454c8a9253537960de8172823f047c68a839f1ad9369629d81169b43532c01685a7244d360e35a86110da135de31488529acf294c31189f68e5303043944d5b8b1e1b0a696c4910899298609b8d2c939708ec9b582bf0539227644e89cb14c203e45dc4ce5a9e61722663c67924d128d605394cb1469330e2dd91ec976f42cc08a4a358d96443c51a4a5f81764dfa4e4c47d227d1ca622c84710e5126ae2ea924292fb25f452f80fb01f22eda4bec9c912fa03fc4d54c8d9cca21f47584a4785ea233241dc29d26d6046215bc2b705663dca120d04304820b3478d47c38d4e1ab488b47c19d8a0d341aa8a468f7f1aac35386ad26c63b4c58885f48d7b0d7c86645038a7a150484693c90d561944281463996a20d4c5cd4503998614f42a0852105d20f3c35e87c1191a1adc262863918d2331c2b683c30a06317c78087be8c73330c2a0853d0d7a323426286b70a421f0417483cf0c721f0c677858d0c3643ea3e1c3cf078632846728d008c73131435b856d0a061efc3e187cd102620eca1c86392081323629087c1079e334c62b86b31ace33241e18c8d199e339631084a11ab51f0666683cf0d6e13146318cfd0ada140c3e188271eae33e235eccfb211a0fcc24992a30a420ba41e78cd1098a175c68186bd0f82140c64f87bf07863c0467647c1898a1f02663cc6718ae31a46318c4f0d6613142b687c18f824e0a661c53d0a820fcc846849325463164661853d0a820fcc846849325460fdc9e4852119c2337c93492a319b63374310942a998714f42a083f3211a124c95183f727920f3c6618c5919ca331c3138af0998f33946638c5919ba35dc6ad4cc78d6e1acc6634d5b8a42356a6bfc6211ab53396a8d8ce49aef12846474d6d821200b2661d2a30a7a150429083c324d2330c62c4d678c364b32661ccd70bae330cb0f8cda9587068456145e78d8e179a282c2f50a091d3e0d0874e9ac306fcb214d5f88fe35b2220c4412b39354605f95ae9a9b0184aea4d45817a564a69ec0c52b9534e601394e68e1b06ac3864d3584924d3a694c47928492e3e20e8b8e9a4f03641b54d23852e512227cc6c709f1348614c90ce84e7168c1394d198176568a683c02f1a0d345629e95d09a271b1cab94d1189223d3a099c1332601011602292c09a1f0caca984d0d832617b20dac18d0369342606995fa9a0b0bdca2f4caf81be467a653c4d32a55328e17a832498d704347d14bfd818a3a425fac1331aed1896359862497df0bcc99b4b8f890e46121cdc39b1d5d210e846884308d92d3620b9216958b132c865943e8073033c01c44158abe1052561c0bd2481) (ReplayFast.packedGroup 6 0x3b7c6ee817b14b5138e1f8854315ae17fc36484e307720e7c83e93ed249a0c540eb815289c70fc42a18ad70bfe165c0f095250d920064016832b23790fc656b8597003246940f08ad70bfe165ca92801907e2344c1dc8ada87e3078456b85ff0b2e16f4a928019101214842e483ef07e200b485684e31c8e24e4726480983c22b5c2ff85972a4a1b2400c88090b920fbc1f8802d215a138c72391bd12730c5cae39494901317fc56b859703c216f400c95252976468401686ad05e20e7c27c92bf0cb615ac112918d0c46189c64041e19012541c36480192a1607847a2832490132b5c2cb85ff0b790ea62cb918086d72b5c2cb86c9060600642ff91ef06d654941d483bf06960f0420b8a47076a108c9ac84b909924fb472f95ef013e035c97988092296391c07680f1029a0b7c8418d431fc224e412a8ddc875317fc2cb952523de1b2400c84b3097611ac1e183b901ae42b40168e5f20e247c42a587b507c24404a5283a901e2420c0cb8d431082408c4b851f18d920caca52814a86d70dac56b51ef890e122c264436b86d61b242ff8853082e55d49f6436b8bfe12cc429859708ca083ca678f6125e60daa723c599297524e67238ddd1dbe24e477e436da6d60db28f6c019119947ae11d804ea3cf0afc14f51e3847653244a851e1865647561bb831ea39f15f41fc94ab200d471e083814c9c9b39340a851bda94a054286ed0dd14ad46ee3659540a36b13a435751af9f92092c7c54a0186aa28028d5c08305414576355915ca3531aac8d4515d8d4645728d4d50b0b794576192915d064533962cd8ce4a34f0d545cd515d9d2253e283ec5970d9200642ff915d0d9217fc1e292bd0a860e7c9f6892b20fa0c540a851a58776132c88051a18b2e1b2400c85ff297636040f093ec89c71b2495c84e3065145761dd93d9046a4602689c3c5257a152c689915d09f142f685e94baa33f15045f992c4a33b0ecc60e51938996147a6fecdfd19ad463e29d83e9085525760e8816112b9347626994de83f307e432a4a9d899a3472545ca9d069a0d4c5454a9d953a0d3c544518d959a462e1a68aaea313027c0518582a1c3027c870445b85e20dbc22d518586ae2a2a22dc45b25c1460e26686aea30341148805083a106350ca55437986f20dec05b5177873e4f228b6c57d0b0a06f42b4516584260a7a2f4c6a90bd2147a8aec5ef10454536a398cd2a28b0d34619513d837e02da89bc2f106de0c8a56bcad718f7187430a8afe98eb333c29589d697e70ecc6b6476f8d920b04161876e97af08d4a944b9f82ca382a53bca7706aa2f5a56dd0ad07c12b5e675862315f127fe53b862313fd180630b860095ab13548894a5181ce283a300c6010c71222607481108c03180489b8adb18be44f44128601111202bc527ca5106aa2f32444cc5f0c022b6c89e8b7911122b54527826f25e2251c46286770cf248a4857844320b52b565bc826f18be180456d913d104a1bc456a8947118a196c7a49057108e0b441ad856b1c360d0c1a3808305ee0be404f87f302e12b565bc8adb18be44f43008a4f11132094378881f0fca198470b88891e91180656d8c5f0d662de43008ad5250e31ea56ac6b317e631d45cf858b17ba2b5a300cb7915b6317c89e88250c022fcc35980af179a2b548a0c2052661180662f913d18c2207c3f28600a1fb0cb48044bf3918a2fca820c68f055a0334ab14c71a15e416a5f9c26f128e526c5f94c17928e2fce33b8679215e527c05b4adb98e22e8c5f986b915b64cc4640412f825e43f256dc20515b52e8662c856d18ad145e28e851707de4b3a5c2c07f03312de65d08b79069a2e6a5bccb79182e2e1435c8c1b20824cc2057c65f015d44f636891570d722fca89dc6770cf202da82ac67727a612349344beba0aa49a25bccb79069a2faa89bca5306aa2e7a898c4c5241944be82284eea25b45a4087512b81e600b2894c181103144960af90f49ed33da40cd511da1461aba88cce39005e02ec8d54ee7a94e0f1a546c28f15192c960dd944e94470d545264a0f941e0d541ab8b24941f288c1a98a0e802f005c7734e93802e3a4a6e3c0171b8d31b600b8c6c8b93005c2e44e5f802e397a113c017044d397600b8e5c87c3005c1f04ea9802e3aa208fc017023d368600b8da0a1a3005c8684d6d802e35b232cc0170cb128d600b8a348697005c1a54a47802e291a493c017124d20be00b882e902f005c40b43e5802e0f9239dc0170e750a1600b82848dc3005c37044e3802e138a31ec0170c79218600b8860a227005ca375111802e4492887c0172c79015e00b8056a21b005c92f5103802e586a880c01729b543fe00b9618a1f7005c9524877802e21da788c0171e213d1e00b8f46a0b7005c82d50f5802e556a877c0172af1381600b8e04a1db005ca7450df802e545a86bc0172a71075600b81d4994f005c6535069802e41a2866c0172a2942be00b922c983b005c60e50ad802e532a257c017095d428e00b9416a137005ca14501d802e407284bc0172145243e00b890e919b005c4664965802e2592849c017234d421600b933ea103005c9854e3b802e38ea83fc0172505417600b9118a097005c84240b7802e02da016c0170059411600b9044973b005c82547ed8fea1fb2527cb9d06aa293a82ad08d0bf9413e92b8566a083081455c503d8d36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x347e26694e51a3d086682286ad1ace09ac10c8fcf06853766135898a9b9b165c4244bf38c522fca6dbcbfb02ce493a4e3d069296525ee07a8f0c860f25ec18389c69acf411413593de9647508c5914ce58b2e33923b7c2bf0edd17a635185e89a731a9c7874d13a7463762682c0c11cad33160668e4e83ff1aec0ff49c38176270a370c0230dc10ace06582b28393032c0e4475581861d523e8c6290fa11176314845c81db13ac0764cafa18a467a63fc5a31ec106ee0dd8f6497f700a469c47c386761f0a2f1c5e30ca52e1e01e9114964f550c8774845807a2112417c2f5105d08be05f822e8673199c19c4af580463412576c031195d205e269881683ff18640ff431985f20c62373c4590dcd2b5e0649646808f069c023484baa4e212a569d42321fd0ace23995868393069c0e441e78566079a19ac611066924e649c8b6c9567508c881498ba846416a49ccdf916ad02be8ab80af10491eee32d87968c3f1abc8cd84eb0789138e8e884d322250fc61f78af486d7138c56b87bb0bfe549430f81e100320efc1e08bf310a60d2c1b583b51a7224e44c5816305f2437c1a48c6f21ce0a64558832d0a8a46bc1f84ab183ae37d24c5c5ff03c2187c3dd8ad717e60f0400c834b06d624e41df83b51a72262c5fd8ab314a72ed41a68c269317188c413caa3069a2b021f8c3f115622b4c82347bb86d6039c545862314a50fc64c587bb104e0fc24facfe1230a27d2569c81f0f6e262c5734ab3a1b63312344cc7f0d112a9e5538b27069e2e1a553c35315a528b60738aed154d2886073839894170d7c969495d813e25724ffc45d1d4e1f424fdc06d08c5258e4b1929112a927ce14d92e28a2b14ec28a43f19b9a411c559436b8c3e0dac1e083f093df28b45108a0a87e32a941b5861f0782344a1b5c36b07e2188c551436b86d60d541f886150c46187c0f085ff13e627fc4f78bf3127127ce2ff81e10c3e0fc4311835506a627cc35c86d3103e1edc6898a1513f22fcc85a89fa9a270d541f8861514d50fc61f88d130782187a689cd59176a0fc430f81e10bfe286c1b58bf31a2535661aa8a709a271bcc5df4a77976214945de4a5b96560d5c5144a21869e2882523c355238928062928bba86d7296c1b586090c4628021b5ca470c220daa1f8ca770c3a0fc2662ccc509c12fee35b86b917f52fce1f695250b2e3be422e45418a822fcc2774cbba8fe32da62ac16b18aa159c3568e2698ab05ac2b44c1b8a32106428f4bf1a3b232b25efce7319b1278e65d853113c527be1aa835313dd2dde17c8e1095132a244f7835313e12a261aa835715112d3e6ac8b4e966f2cdc1a7834d16412cde59b835316ed2e4636383ed0a76502a591d0a328f92bd626a851a95d306fc28e494d89062532564c53114ad191e3238b9c945b0d5c1a88b2288bb1b1c22e4a1782c6437c1c481968c3f187ca3249bb942e28b230fc9bb15d22b2430f8af503c200642ff86010b2e54942de83bb21be307401690a3071213b418c4af58c3e51041a68c1495d3187ca2083551acd2b3e06782a095932b2430f80e7167d2a7654e92c49593187c5074a53954e0d4cacf461f8c42189c4dd80190bfe187c2cb8a532a4a16f41dd9441005a0d541a68a051592042c86f90a307120c62529ca5301ce188450d4a538c42189c5294aa796620d3c5c84a53952e0d3c564461f8c42186c30f4a319b6e36ec2048ff290d3132c2b18569230615ec43449bb8c2e165ca208aa7159e185c2cb85ff28822a9c0f089bb0c462b424ddc5970b7a07f45f886b917be26ec1aa8a5303ae3d7c35c90470d3e0d3440f80f518361edc9fd8a30954f189c3108aa715d217fc2de81fd03c22adc1aa8a050d722f7c4c981d706aa281435c8f0d0da60d3407a881f15924fec3db916315e92b3e62a8623159d31760b38be09463458c62e4a1b9436344c1ab8a30a0e3469c52650239cba05a42b44fe186a20d3c4f74fd5903e1edca0c4f3987763072798c5b9236917269b585c89dfb01f423644ddaa0e438c10784dd211d3b7e2dc8ada9cb300b487d8cd494b7511452d4e4d87b2182457d4ddd89ae46ea689c35314352f9686a859d21d92e7e0838b9e97bf03f4298869e965b0bc49734a2d965a0d3c1ab8b8d01ce28b250bc353069a0d545a380e7142d2beeaf98cb295db0d4c1a68a1b01ce2d2a4c5d16313163ce4576469f8da6207c3db87710d3e0c02076c0ed02252a9e310852d15d1296e5538609155507860f084e389c62bea523ca7f06aa2f7a3aec75d155525c605080828b93479c11d44e38c46184467943f195560dae1aa8a04844f028405a84b883c32b5c0f083c103c2089c56b86c900320ed48568325864a0e0caf6422795ae078400c8597076a0dac1f8893909c6151488085ff085642b43648303046a00b472f822701ba52942e44939a092188c43ace5915cd138e1958ad70d92138c0f0801910130ed4856832489c708d419586c915ae165c0f083b5003200b4a52910102960e241ce43f18d9200642ff83ed27da08d44668e4710ea2f920f0cad7003217fc0f0952507e20ea61dd83a887e30fc456b85ff06d61b242a184e310123f541cf919b27da101418a83f9137120261f885430a4617fc56b81e109c6165ca9286c90606006401690ad22020374a528e5f01e217268e7838f0afa420c7988efd1d3e) (q (ReplayFast.packedGroup 6 0x29c23f0ca7f0cce2a1a379c7e10de60d545bd47e1946e1bce379835514aa4b8c37992830d721b441aa88250fe23f241a98a6f0fc229b46bb8a1525061b4440f87a325d22932379ca291f921ae45d292e314461bcc5e68a5b25ca2fcc5dd4a23a5061b445118915103e1edc3d184e703162ea45d8d2ad08c52e965118fc9179a4a0c35c86d1103e1e8c54f8ba5144a49c45d88d7725d22e5a976c42702a53f269758fc914b64baeb098eb2974f2e948b18ba6a5d312844494a238782288a972cbcf24e22f2a6acc3551405288e9728a2306aa28da511d2e525d24aac97292830d721b4440f87a31ab2224c2508a22a5d30d5452a52e596f64aac94186b90da2207c3d18ba925062f3c4fdd2ad1127224c16889fb05494b8e55192c186aa27f2956c4a117353f261a9835514293ec65e78b2b175212847d84bb99eb636f41278fc8948f2ed48638bc492db25b42988a25948e28924b7ce11177125b64b7835506a625b24b7c99706ae25ba955d2ab142a0d4c51452ab86ae0d5459552a798d2128465052a5a0060fe44df504f888a50d40468815092e02cc827529d84de178a94ac26d1c5a488433b844ca4cf2eec2948b9a9e231664b0a90a317ca397a6f4c6c71e212f9617b8be499831114a1a88152432122c6f44cbf8bb641cc95a49eb80f244ec16e49e78f9e336a4b8d54d12e20a024f1c9e30a6232fa4f1c9e313ce086c4f54cbf93c632fc10d8cc084e309c46384c4da5361ef49334be5a5363fec3de459ba1aa166c5f24c47988e31343338c48a20749c459e50338a62279a2a3d29b0a8e440c6c385dd206534ee9b58d3aa5134dac00d4adfa5ce2b7a942c5311db54a0e2ff929b06d53d56a8c8f54873706c41cd4b1d8c3a185458e527d9e364ad413c80b527993dfe1268f7ea33709b42f143aba3360eaa618d0fb1cbd308e61184311861413601180250b512a1630c8a849b93361c4fa49d5a09a1462184c3091b9126be4ea89d313ae49c44d74beb8b3e2faa93dc43f016d0a4e16b82928757423c1d5527999ea183467f5275986a49c461b52738a6226d2564cac912e51fb621887ec91b3563c7e247ed91b21fb43f05271ab9a1f7c3f0526b89865212933c8cd0c6543068608cb0a4cb08f47fd8e9093374a6c1e086328a57266c2958b5ca4c721d45805261ab0a361a92fc2d7109922067de8e8b1da23e3c6e088811fe1496e666852b13a9382e0b48e0aa4af128452a524b8b4a0f1a923d20f233616a23c2c7852589491631e8518a47f458c64449bf937e26e2371c0330dc521e68cd887885bb3cf40348fa705ba00b2463d0c5118d460e24b88149d2f30942928c289a8f3a5c6a348c79f4e460a13dc0b104f6231a91dd3b1088a205291cc3b9005939363698e4d0da1436e27690da991b4b3c8fa865093d344ec32849e593ca27a432f89ec90fb323443e8d46a1b7436c1e4464b8b4e192a91bc59f198e4ce432b464b9f4e192c0348f3ca45b4e8c72e8564a4532f849148f68a457402479081371da148a6042809f02ed48960b384d9089615a22e5c5a50b96110a90cc0a101461a0a325c67b1f4e192c05391fca4271f3c67e50179b9240642019016a417584414f4f4d8cae3d34328503ba076319a0fcc3f527aa4b3c05a81f8a40744ec2fb520184f2006a8ffc1411e413bd60d88ef4a3fb169479e90910d05110e221865693b714c44ed4f75a9ee1592143c2871ee947ee22492608bd317a456a51f3872206628f8cbdf19ed47be60586d0a3cf3e9c00d51d9888648828e8c4bd1f4d473e3158a30a38b19ec639900ea36b12cc51851af87de3b228d3c6c710c217f2717c46b221238ba8d2c4ed2ab142ae2ea8d809e531b1c855851a9cab3cbc2018f28991b323409d81351ca946869088404a33f36042fc4ad588162b54016518da59e4f5495a5185a79a205288bc59f1091445601483c895bb2bfc2508adc90fb21f46ae4305a0360c14a7843099aba0c246cf51058cbe2b92817c57d137e52ac81749bf93ae12844df4ffbab1e1cac78d4e35a20a364263cca3116f131ce63c8c728b8f3e2c09c8eb88b8b242c8c880bb1c69170e2e185c50b8e3fea2e1cf850b863e42889d069244144167c284031f11006e00d8652a20742342ed92b4a1ff0354aa24f4d859209e279ec6530caa01ac7d34f019e66377c09a8ee09b0f3c04a088d8704923d32780cf7f1e023cf242dc5bb10b543be05e910485173cdc70e828b1ee5436e014811096bf42d45af4c81814202c40ee4b5b852a2d6a5d0cba118d1001e018802f000d31e663c8c80a107030c0e55039a8863702323c6a90d4a191a78bd0f5053928c65188f168d131a2481c8fe30d1640c278bcdc1200a100c7fc4af795c610c457b4c819e2e3202667cccf1a0215b466e4769816a1da283ec1bf011e02d41be505b81ae12e233fc2c30cfd31ce6398c7ca08f43ec8569226a07b1f7c3684ff3899a347c1d085689fc34bdc43091009fb71ad43598cf69f9f3b3480a82bd222d3d9676688d7296607ac03483a120d2437c77d8fda83f75494106826b0bc207ea7b0c5431f153d7e3f287b70b5a1a6c2724f0fa07a4fda77cc5251db527fe31489fe8ccf163c33386c29ce700bc1e84e57818e014a727c6332a4928065008bae9bf304347d98df91ad9384632f93a49bf30bdc1358349118e18126b3c35f1e05) (ReplayFast.packedGroup 6 0x1e1487d85bd039e1eec314875d107b257c560956b23151eee3798bfb27021e1487d85bd16ea0bec618809d0c651e167838167107a3fcc1e283a3164d1c363798339003e073c41343398de60ce407381cf15151a6e7298a868ccf24541ac45e1903e1edc573916315e10ce60e78a8b06724a0c35c86f30da21664b0a81cf17ca128c24c8a7f06a62a8a251c3bb183a00b4276816317c11266a408359903e1edc7e94339a5061ae437986d1103a41440e78a8b0b3258540b3922521462c8c00b80ad06220d6c1c18389255e2c9c35790d70ad638c436e815713290c462cc8be4843342d461541cf8d721bcc941835905d60c440e784a3067228bc368881d0eea0f0410c84990d721b4440e90510bc2328460f8a0b19351786368881f0f460d349748c1489334a0c19c86b90da220743ba88250fe2199a10cd3811e0e0f041dd84b32146086434d85b70c661abc84a85d303f6178424c90af21bd1a6e9c085bd2a4a43ec0858a168ccf4e0417586b9250633e46808667069a33cc61c8597013a08641dd911c8947073c379831106b213342518521258a43247f9818d065a059c0ab955089470c4486286f3039e2fec87d84cd06b24a0c19c85bd07820eec7f98633005a059c5d686b9013a4d8c14f82d10946328460f8d671935128e6b2884d254e128432f8c6286730d4c07394be839f0c441ac86b90de64a6cb0a8ffb0b320f041dd863306720d4c0e78cbf094613942908c1d17ca394a272c599013a2d445aa87bb0bf9073e379831125360f0431983bb2c2a13340e7852121923074a0f8f2903ee1b1c78d812b0a35073e379831125360f043198ffb2c2a13947838b9714aa073c276810d1b0e0cb45cc44e586b20c441e086f3253618cc1dd809d1e22394a251d29b078218cc2cc83bb2c2a4a54822802d14aa4f7404e86ae86731bcc1ac835316d6007c5d641cf8f0a06740cb81cf02ca27ac89d8e2c8623128c188889312de1ae419c9387103e1e8c9418bab0d724e1c40f87f51dae21341688cb1053e49c412e8c8720ce32a2251c4a30a5a224c37983110d720ce49c3881f0fea1f343d18179250613946bb8f67295e316462784310cbe415c9f3846117661c3432144e586221bcc44986b906724e1c2518531103e1edc290869b135e130c0eb84e501ea053219cc3111126128c1ac82eb0d724a0c64e8e6d1aee279c65e8cab197210c411183391a01279e67c8cdd21b233ca34dccdb24e23362251c4a311260c444b7835925061ae434d88532a4a19ec11e89e71dae21347b882431f5d279e35c86cf103e1edc273916305fe3cfc1118cd88d374a0c367881f0f461a6c4f38bab9aee32149748c5093cf18cc33d8ed7084e21346f0824f1ed91a6e94186cf103e1fd43db84e122c61a6c4f38c91192a51ec8cc95ce93cf4a0c367881f0f6e458c27387a305fe279c6bb92e918b1279e319867b084e279c7b644a39126128a37bd23f1925128e94186b90d9e207c3db8cb322c63372188c89312de1bcc1ac8bab0b32466c00f961517620d3435c9387103a1dd482888250de21664b0a82eb2506307c8a38e971aee23342788c2d11de309461e9185186a03747df846f04463c8c37b93db062215bc1b284a3223d2ec62908afb1cda075c8e388cc97574a0c35c86cf11261bcc4b7801f06b22e961a6881f0f6e30b48b18c24912725bc37983590d724a0c36888250fe22e945d5889317620d348a38d7724e92ec69418e6d1a0235dc62386f519e5224e4b786f3174a2eac1ac8893069a307a449c35925061bcc4b786b90da22e945d58bad069a207c3db87a31126309425090b5185249d45f98c14975b0d3461c4bab9e0e4e040b3883d16ea39745934ba592de1bcc1ac8ba5003e4e045cb8ba7869a3a5a5cbcd1d172d2e96379896f003e4a6c7fd86b906b229545d2819701ea0d347868c24974b4e040b08b97061e361c1c68b99870e3ada5cbcf0723f6205c87a8269053d29561c8838f27e525be1ac8e530de6039c4b78e5306b125be379859925363fecb0a835925062f945cb896f14a92e5e1a98a7f9d0e24e452c83b521ad295635c86cf06a6207c3db94cd16ad27ee3199185084e50546c3496fa44a059c84d8383070e4fca456c35322b50d665d486b906b22e5c5e783c125061b4440f87a313f50d6635c8a55172e4a0c368881f104a20743d187b70de241441ac8ba9179a29fc5ba954d00da2ec45e7435985061bcc5e68179065e0d644568a7f122922b65e6928312de22b44578bab175a51ec32f93ff1e060b6416a804d0d1d25be3798f07179a4a0c4b78a7f9aee4b9241ecbfb2362059c1da88cd1a262acc851826b037e0dc441e496f92de138453f84bf02ce2c9a5cbca550de6039c5e68a2d169e15c4595496f972e25bc5da4a7f974e29fc8b18431172e4a045da4a7f97322f147088bc694ab585494d86f314aa2ebc1e083bb0c6629fc2909267183a132c36393630a36201478d4a7fa5061ae452a8baf0da2207c3d183c1179e2ea45cd92e91f622e6a52ac6f32506137c52a8915179e35dc5e58a7f17a52a1e0938b2a94ff1ae4ab586611712497c00f8b2a94ab1bcc94186b90d9e207c3db84e701ea458c85a8a7f1e0e007cb0a8bd317862eec52a8b8894ff2cac5e1834f18ba2e2252ac8172716196c4a84a238a5a1382379c6f314460d545e74a238de6))) (q (ReplayFast.packedGroup 6 0x42b41c6838707224bb416f86cb25120c821acc52106b10c3e043859925360c3c2a382a50106028c8c491850c5232fca764547861e005c04385992c2a4a6c2a38d77076a42b42f182332c2a166485685e3230a02d400d8e0f062252d22f1c36f25c209dc9b583e1063e0cac16f45478f6a42cc10e8d0f02e2470a24cc32b02a50c3e00b80870a424a6c187862906b31ed45db832b02a10c3e2cc96150c660ed4866843d046743741a88e96810f12640438599061e35dc11984a32c2a005c1da90ad23360f8400f92830c4a1b3c5d2835889471664a879615003609b414b88cd02ca47ca24cc0870466007c187929b1aee109c14f936b1b0e209a119c087061e4a6c6bb84272c26482c9b588271b0e0e34a62408784664a6c1879415002e021c19c8d77084e0e3483a8a8b2c1e5312119c017061e021c19c8d770466166494d9185016a006c9b589fb15150ce6b0a836f25c209dc0564233810e0c3c1da929b1aee109c2cc9615002e2574866843d067208cc5454339919a39740b28f74810f0c3c00b83b5253635dc213859906721264a8790ff282a0b9c976809f022e46140438599087a4804013816f108250144b9449986720c3c94d84270a8e0c3c00b83b5253635dc2138599087a1264013836d1b91126600b830f076a10f4b0a929b1aee109c25188cc887b0dbc970827715a50ce61c6843d061e35dc94d859925060ce4013836d0daa27ec24c443d861e005c195843d0671128e2cc84a3002d10f62cc81171aee4a6c013836d16ee10f219cd29b061e35dc21385992c2a005c4668339094727d4119cd871c1e08cc00d443da4c227d219cd615076a42b46bb85991a763132187c5992c2a4a6c00b8b75216610f419c86330946178438685e3052e0e4465f90b316ea58543ad830f0a96052c31e906929624ad47c08d410de51d6e859815302260672386cb970722150c0a98113249e06740b089ea8bc33c1cb0a82a525924ad489d81d122c1128e00b929b067218cc364843d09462edc2f0854b0ccf0e440a545e18966054495245dd896650144df8e411db1128e5db801709664a0c15280830bda4b2404f8393078a493495a835b07460e7c417865b229650140a590e511c252c481789bc867310f48598b750b324a6c00b86330d920ce4a87941505ce128c10e93cd06de36342ee92b48947128ca8693bb0cad0ce600b929b0c661b2421e8339226e08722a3d2831772126436a4339802e4a6c19c8633087a42cc5ba8599094617842a581d70a8d178619c80172536166421e8633094625740bc90b316ea5854272811317c2151c0ec818f22763c6c707912689cb4a6c2cc84a309ca0f5219cc43d16ea166494d8017176e021c19c86c90966199c25185e1070e543478d86f38bba0c7a333d0b30b32087417891c30d5e41840b845e18b324a6c2f0830f0a964354687882e8bc34a6c2cc84a30c6e05442f08c8104f23c6c70c85dd133253f47408e9b1cd639e4066875a8bc358548b0839301b642e489d8f1a8a8f0e4c272d0b92225128e36482f106de470c6c686af0bba1584328443da166585494d801725060cac2a58113087a18cc36484a31e0e0e341c782a50daa065c964924d256a0c5489d8d8702c21782251c017253610f431986c90656152c941838d054a1b54041809f249a20bc18a8d870bc110f685980170656044c5ba859906721b2421e8be1071e067404280a1078a444c1d18eca887b0e3494d8339002e0cac2a58599250610f410e89f50d9216646c38547062a435221ec6c905e21abc25f86d5103e1edc2708a24867318cc94d4311865625b210ec5990c662dd493e86770cf24f3413c8656832b499c86589a0802f1bcc0ca801706221f4c10e4311832a0ce43798017032a0874b0a801f0622128a00bc195043a065400b84e525063014333843d181235dc3598c010cc22134168829f1806097410d4667832a005c37984e50f0a301419792830daa207c412881d0fea1bc48288c0318123e6c9ff8f030cbe0b4415681b325421a3c14f8369019a11d412e87810c860264468843111a5139600b819506731bcc0e7c0e7166d005e0ca86f3002e007c10e4017832a005c59b40ad876a437a00bc19518124a0c8ab881d20a2065400b86f3015a1664b0a929b17ca073c6bb83b521be0d6c7788c00839f3fec05686b322ae10f43198667197e0d4c27240ad97020d4c59d40178de6065400b9615166e2e5c6048bf700762fe200bc5992c2a4a6c0b3922521460f1400b8b23062202b456a8427070e0e0c1c4878d21ae055c9f98984832b073c38681950671118e5e68463069a308219cc75d25061ae436888250de2224c6bb883c832b1bcc19c81950fa74e041dd896f04d60a7c3ddc387131506564ca86f3039e0ce438687bb0329118e3e98462832b1ae494186d1103a414441286f1103e1fd43d1819500da01944bd8add15a20ed46bb90a3135e2b8456f8ae4935f118457e843115e125ee3478463220a2b820cad2830da2209437882a3054a01a413582d10d26213456e8ad1119a0ed46bb81631562437c76b898d070a14c44bd8194932b073c57f46f79cda1bdc2308cf9086233724b7cc1d005a13b450b47bb86721bcc38681cf0d724a0c36888250de21e143dd83c10eba224e449834d1545224e5638acd1576384455c47bb86721bcc3868bfb2702) (q (ReplayFast.packedGroup 6 0x42843fa895f28b61d721d1c30f002e08cc10e808707aa127c9c083a309ca412465d8e9710ea0d345e6833514ed139600b830f04660f5410e93810746127c31292830d9e207c41287b70de24a0c04382d1002e08cc0eb832b0946139c07a814a89473b5c3488a5287474b84192c26b01590c3e11980870c7908ce10e8d77043a0f041198387010e0c3c19283a312d90c3e00b8233043a021c1b792830daa207c3fa86c5053e0974a828ed30b3a0c3c6c387c1134e516c4af4325802e0cac119836f043a021c36282a5053e17b4976875a846708741e0821d1aee08ca188ced70cc219748194233864a08cc1ec8ac9010e005c57d831106b20d441aa89a715820cd45ca4311810e005c188838d07473f6c726881f0fea2bec1ec829f04ba516c3864233802e0c9425183a30466127e195831f0ef2127a251c017043a0cac19283930946076c86e84e506ae3a1a192c21d1aee005c192838d06b23aca192d283002e021c333829f26d60c7c9418017010e178c333829f26d6087419285450d960c3c35583288e1b2f341aa8a6e8ccf1b5440f87f50d8a4b8450d8a1904ba516c4dd43258cce0a7c9b583248ccf005c36282f11a76361c54445e3843a35dc00b83a31d65139604182a489470cac18f87791b9e08ec17a80a711990e8e1958359a5c24dac18f43259b0e4b8a187c4270b79087610e8521061e005c1d184e4861f0c9410e8521010e005c95582e501060d6418785e3129618cc1b785bd0946013c195941e8947132c1dd91ba88c70eec8234325864a209c10e8521002e0e8e1d18851283e4aec1dd810b208d0e8e195810d28c50ce62518c68864b087400b84e5043a0d6400b421d864a087404380170746199c3e983bb08c6178c0328297215a1c340138c1d0a923734319838d06711c3687d802d0b7a178431945e385c60a8c18786331f31118e195810d0e190e8e192821d05a2021c00b92830cce2dd42f1954d25920f141d184630f1a152c259838d25491e36195870d83ae052a231c06d032215a423194c08def0d3461e446392c2207c3d187b70dee51ec23145e3864a005c043821d05a24a0c17891c32c0a05542f1892b097e1b5440f87b70f9a13843868d6519623144250947b19151c3665e8c8920be32aa333c325010e0874168928301ce28b45a7947b0bbb22b45e64325843a021c00b83250e1a0b9404185dd061f0a8c03485970d920eec41e90ad1da60c3a2eec70d043a0b940418283002e0c0c5db86670a960e441c685dc8ccf0cac333470d864a021c3c680168de7529408a4325843a021c00b832505ca0b8c31980830b7a549415186a3050201a421ec50521f50c960438017064a10f4759432589660c9400b8eb3141e18cc379870c887b0dbc970874b063d0c9600b8087043a178c362832b05e20dbc97091c32572504c3a58027005647840b894150b0a113c951421d810e005c10e8597104e10f414f9397105e1f4c1dd8ed3215a1b24192482f8d922dd41e283a3073e448c7698b110bf910f60438827002e087441780e71122165c1d4843d0bc120be10e8087104e005c2cb80e7105e21040eb854b17722a2a420c6c922c20e4c420808525e60f141d1839f2bb921068598b750d9206740cc861f078a019c0bb90691cba0c6c1cf85632aa617f2417c087104e005c10e90b30b2e0cac089882f071e0672417c6c9010a4bcc1e2924d073e0c542fe4827802e08742cb8087104e0a7c1529397010620bc1dd90ad107a3b4c36480a325e617f442483f2907b09ac8c0482f96ea0f144b883a32245209e00b8087043a1e3622d86c5941a27ba2f0c2f30d89147e56a802d0d5a0fbc28f443da1e61d2c13f81f72bd9087604380170bc6087421e85e1053d1d6e76985bd2a4a541402745e180d20eec85687d31da618cc2de95250d465414194443d810e18f410ec087002e178414f821d08791786043875b002e17847594785899614f436592928eb7005c319832b0966283c3798eb30e1b0bc41b78d3b06511bce3658549291a101221dc4cb257610ec8dd463d81ce1a6a2f1c6331211151e1b79504843b151c10e45e186de4c542a3c6a31f6910f6319952512e10ce68ae85bc843b4b84135836f05e217241944087802e58542cc808707820eec8569227043a1484a0f8339065621c219cc017010e0f042cc83bb2c2a42b4913821d283e1484687843d06721b248c0861f004e4a5411a87bd24524aaa251c52919a510f691384cd087a212c7ba421d810e0eecb0a8017215a166419c86c9230208d410e830f870e0e34190421d8672005c0438599077658548569181043a1b1413b910109d208d494a830e8673266c043430f9b0e2a2a10ec0870776585400b90ad099a24ac4cd40878b32585400b9283010e1484187821d2a1e13946bb83b5067242b4251854705be075c8e391850036233413694148a8f14841f084992336151a251c4e52c2a0ed485683390b32128c86a8e97069e3a1a272c52109321ed210ec30f010e14842cc9615002e4a0c10e8d77076a42b427285e1233623341f082df03ae471a2f0c3390a4212642a3c3d90d6a2bec52c8a8b169e198492f44e5802e021c187821d2c2a0ed485685210b32435416f849983ae126210ed29b0f6a2dd4859863306560f542f0836f09ca0872187c0870b32585494d8017061e543c1ac8d77076a) (ReplayFast.packedGroup 6 0x1114a4849998daa207c41287b70de23d24523835316d526564d08531175d09d6329865104ea49ea4c3c5832296582a46ac445286a23540b38c551fdd049e1a98126904f1114a1a80512276371c7a388150ace4efc46f4161888a50d40b0913b1029058622281610acd1a5609481fd104e1a5499748279dca209a4c2c8ad1ed20a6432b8653092253fa4bdc02b042525d6a4d90ae92e349cc612496183fa2e5a3aec75d21bd25764ae8b8290eb085c0944055a18a0ef402a475d84ee262a02ac4cd00a9084663d82108883167c3ab84450882331c934805104da00b43ae913b095e3bf2108c961042221d24b6c355147925861088bd292bf2d9c59c8b5d22622d8a4aec3531679084610886678d664a1a108c211179a0d545378211a556199c1aa9157103e1f947598211129b07f42da494b8cb6251a333d157103e1f94514866713f91d5e222808d1fea1aa43ab493f84de4a6472292f1215d20de66c883715e124ce26694352566196ca5c461d8b561872413d0650fa71ae4604461d8c3a0d54552861d06aa1f4c5e9461d9266209c30e8a08904f04a40fe8933104e28f2499c7d30c2a187450247d3825207f43e949098b3e4402295c52b06a6514a470c9a306aa25d2469ca6b06aa2f22438c87126410d5e5948357144d20f641e8a2a906f181c41b47bd8b4e1ef2468c0291bb917862d185e0888716942214893876e44aa1f2c3e51a291fce15d894c8fd7032c83b47c1945a286a3aec0a520451d6e9d187f28eaf3f947e0471d816a392a32cc0a30cb106ee4c381ba8def019c8514645a25a4b1228ac25d20cd04a63ad851506d604a430a861d0c8a15fc3ae46458a2a04a430a875b06d6584c3e04129802e1d6c28a836b025219142bf87570c4645aa322c01702521d6c28a836b2c2620f20b5d0af02d60d1a28ac8930e3a145409488d10dee2c0c1028cfd0b1a4e2483287e30d721fac604960525c20974a61864491a3145400b8cee9127145443a81288e3b04a41a685150eb61c742bf8c3c8e3b1454094871d2c261d6a43ac35514e91c761aa834d1495145609485150e3a455c40f834d10831f943338ac08e3b145409480172289145642081290eb6005c2bf871d0a2a1acc9439157103e1f943338afc8a2b325c8ab881d20a220943788ce919d64ffc7088af90ad6317c19a8d9919ce14546fe471d8eb621042bf81290e3a455c40f87e510ea224a38ec017192e005c2bf8ce919d61c748cc8f9a8e3b455c40e9051103e1fd43598ce919d64b4c32f864306b6419c216893f19ad15fe38e857f1e0e019422390af1c8a1aac7d38163256d224e658925115cd2106094889310824b8a456c08d1c8a1132449c01706aa29aa43ac7e51e1d20f61a683551485108658e883c825304a45e941759c4e1612094c017154a21d48ab881f0fca224c5d4875b10ea22b48ab88250de2005c094938108420b44171838d070e111c46881750cb61a445e74175870e0e441c682e31c5a05d414b86531f8a47aa0bad25d033206740748fa705ba05d432848d191a6196c5518b8916f638b41af82391ea9111e1378ff5068e247c248912488434e047839157104a1bc438e829f04d209b482288d1179e108432d8d11274a211c5cd8aa30ad623842b18515168510868228aa311c216fc2cf91810d9249a421086af088e0c5418d80b703a20e4a470d36b1e312346ac78bcf11a6196c3308421979602742cf85fd2bd617d4934908d0842425a094c8ad22ae207c3598017042204a44688baf0656075c76d8f5f0a4203d40a74129a2ae207c3f2941b0f6e234c32d8e2d11c2456409448e1853e563c09448d3a0ae2e241af8b7a82532ebc5e581290b3e57ac5dd48d1975e4a144d048ada2ae207c97587e511271dcc5e642118e3a0b441379157104a1bc43598bcf109a08443308bca90eb005c5e4487186a60d5450f47d38fa6455a420d1570ef2207a417c66127491d6e00b882f0eb520f66858623161520be4178353154920be4178615292d20be549862316e1209e35c932e8fa7555c40f478d840a2cc23bcc2052aad1d6e3ad92d916dd1d6e00b93e5002e455c40f87e509cd199e10285b48c4b1b441a98b8a8bc70abca4744e79cfa16d2272c38d048d128e53d835517b5127e1a98b6487ab14b4a1e43a98b2e0eec1d1929507510e8e86284cd22010c9648a835312710c4636584d725250c3e06089c484674e94940865b126508761aa8a6c810f3b5c2968c72802f08746bb821d078208cc1c38087061e005c119836f06ea0d6c1d1821d25060a7c12e936b1f32109c19283d915f60c4482b89e2864b4a0c6c38ac1069a2f348438aae8467021c19282d107464a0c2728087064a0f5416883a325061b5440f88250f6e1bc41c682330a8a128c27390b525063d6c17f8625177d08ce10e8017064a4a0c043823307460f54168849f0daa2094378881f0f6e178c31284a3069a50648b189b2893f46c424f4625979a3c547cd8be28bc730e42cdc34d179d0f561928017071a0d62192c21d04660c3c14f9397064a021c9b5825d0746005c941859b0c4a151416f86cf1b0e0f522cdc6cb076a42b419444e59fb60f6457d83111099127e1da90ad0b350e8e1d18387002e0e8c1b78375061e0cac10e8087053e09743e18ed31f3252d42138625093e4fcc43a449fa5061b3ca7e83d5903e)))) (q (q (ReplayFast.packedGroup 6 0x10fc2c4848b0ca101ee3f2877304221a5401b805500fe2f34607807b03360e4446b8ecd03fa07ac1a69331005a058c624407b81ea042c03d802c81671a54108803700aa01dc40f87e500fe4dcc5ec819901ea042c1de83b709d61dcc016807b1f4e09b471688d7202a195c2488d2720ea0e3474981ed0e46174c84e800c80f72f342ae8205069a07f480a826b158d015610880550d2a16ac03d80e70712508c4d783892846036a03dc21100aa07640eb81d1006e1a542d58891077a0edc300807b064a0e3c05984cb2576046c0b0859f1fba445c4138ebf260611a40cd41618c5607e4518411ba3be11acb278f4b25663da405a848b004e09e432a40b38a92507ca49407b8d2a084402a8077103e1f943b98037076e0ef444881d903ae0744085818d09d613b401685dd1f4e55f41c4838f130e2d3c03d92930a3a1b1c0fc407b9f4e0584a0f913b201501561088695006e4dcc2d5807b077a132c19e80b300aa0edc851875d222e0dc41b9811b191a006c4c3928b0a3a588c0cb411b8d463e9c38a901e81671a5401b8211067a01dc40f87e500f60ef42d5860109964dcc2d685890b1602cc36391171d7e4f7422284691ed20bb40cc84ed037a1462059c5cb077a432c0fc862b247602cc43e89d28167042c2768e2f080901ee1088695006e4dcc03d80b301ce0edc3ae40b3806e084434a85ab064a172c08d819d0166167c1de89ad24d2195c9e48e0f03761a9476241bb8b3e027475f40b384221a5408d8197033a00dc1928077103e1f942d586cd077a26b4a1b8ebf102a02cca93411b8d2a0c942e5803704224dcc2d5810b1f4e06ec1de84eb09da2de4223844502363afa223cfa71c5e0bb4059883e85db05dc0cc90bb135a27a20ddc695064a172c01b821126e6042c0168fa709d605863668077103a3afc9b184451e7a2d3c32d884716860d4c4af407b806e08449b986950b560d6c03d82ed02c2039c02a83730b3e27ac85d81bb0ca6196c82b895d229a2f4c175882906a6267a0b0c2ed00f60d6c01b821126e61a543b490e920fa14ac493844702c22d3c96e8e53168514ae0cb8b252a4e0ef42a484ee888f503403d852b088d0bb601b821126e61b3417680e706e21c540cb928b02c6479a38ac10b1f4e006c13b833b208a3eaa176c35b00f6503429586cf04160bb203dd40d006e08449b98695021a0ef492e8197164a01ec38a87bb01ce058c8e889ea8f77084434a8037021a2c940cb925d06fa212c2908469198e111a38ac2110d2a00dc086819725160ef438a80e702c60dc48e8801a8e2b084434a8037021a065c9458b2524ba50341be884b059e14842348655088f4b342ee42ed903a1dd422389a516fa2ef41768b8c888f0d4c1a68b4680af015c77a8ea480af06a40d68ece806f084434a805703ae00dc1c8939b0b56235c76690a712f607ac0164077a2ae1f4c36840578d2a00dc108807f03321c5402b86a30d52084434a803717b201fc0cc80e900ce16ac3de839305a20b8c2238625202a3f3c135815f00ee1eec257c4af138d18964bd90d0888f16ac1088695006e01fc3de83930332019c223862480af084434a803700fe066402b8715a516527202bc2110d2a00dc5ec807f033203a403385ab00ae057c03b84e70f7a0e4c16882e30f7612bc1d88dd9138d139e2238e1a80ef01fc5ec819901d2139c089405784221a5401b807f17b2066407480670506115c0bc85ab0c4a044c09684e7137a1ef41c982e30e2a015caf5862d1e4238e47f881a5017a479403b4057aa92015c79d94b28f7739b4a578f9b1ecd139e0968bd900fe0a0c0bc84e70c6a0ff421387bb0f7b0e3446b8ebd1d9918961088695006e16ac3de8521104618940a9482392e20d344ca47bd80fe2f64141817907de04b4273863507fa189421387bb9b7a206471b4625871a235c766826d0425139e09684e71e423fc471c81a507a200bc6e044e7825a051c799901b1c92377c0d28e7287df2f6403f951e806f00dc19ec21101ce0c962ee8325103e455c3128b6e864b16ac3f28e7d271100de10886950b561a6c01b81d72736036c2d285a704eb0e2486f40db83ae0cb40ec81d1042e43fc13a89eb2af618b458783892bd22ad201bc69b0b56085c10880370b3e26cc1c1862d13c500deb1282110d2a1a6c46a89e7067a00dc19283ef13d601ec2588df508da036c4fa83b10c9a1eea1f7c5ab18164cb4273433d816202cc1b9815f138a0d145f4909b296e1ab433e857d0d060fbc411403784221a544f3869b11aa16ac10b8179130e20dc4f5807b217606746fa80f513ea196c4cc82d1006e0e4c1ad81bb067a415c2218a9b005a2cd43de872b1eb900de168812d028e036c25886351dc23ccc7b590371c9206c401b828f07a127d633e89f50ca520de2d582170c5a278c10886950d36279c41b80a100f6486400d8df50cfa27d613b802c906f16ac31686d5103a084434a89e70d36235413a865b2af620dc4fa941520e927d62d58217023216ac10b8a9b108e2b9c55a89f50a7e39f47b549f597be2d0c935920c906f16ac31682170c023d4441287f1103e1edc5738ab5107220da4f3c69b0d2a08442d5832d138a279c31689eb00f642ec0ce89ef82c6044a4f5d13b04e9279e10b89e39cfa3d724e2cdf106e60e4a4decba7140126ce3558fb3135f169c2d290de9343) (q (ReplayFast.packedGroup 6 0x2e4389870711ba237e3cf8b8691bb108c6c880d31c3a035c78480d91eee026c69a93f30b76120c01491a70c5d120e1e3962308ae240c738409181b23ddc1578d9101a63874017805d01ae3c2405c80a30136105c1cf95a7213a13c40488dad0a123e3475c879f0906069c5c3843327e603748684091ab4e105c051839f213a03647bb82af1b22034c70e802f00ba035c7848f8b0282237475c88df08fa02447c348df834613c41cf80b901362e1c21993f301ba232c01648dd9b22035c7848f8b028213c406c8f77055e00f40698e1d00ba02e404f8f8d0906069c88393bd02f205f42a689d51dd5201e7488ea68bf300a4015867d1f8a194416e8a0d2b1e41cc74c44e38e7a03140e5446d80fe237424d880688ab134c9c8443f81b6039a1f7c20d18610b262fa85f9092a3aaa07cc9f9153e03e44c44275860e25f436f821b12f107ce0f985bb03e60b240dd807f202a3b341e1839117b22e1407483ef077e0ee4016838d04d607dc319827502ee38bc7cb846c84eb138c2a1815283e70b240dd807f2a4a0ee40f982750786553486f838907dd0b26035809b015210fa13ac3b9109609d45ec80e9170909d613a839111ad09d60f981d103b20ee4425952503760a5413a80b5058e0b14164838f116a10fc22a83c31cba05947ba882908ca0efc3da854b1d6e1a2455b443fa9660efc25d427584ea3e620ddc07f2c2a24041e181f3037654841c881d903a2235c13480b7087e237c4c292b4920358544808bd9170a03a42dd901504da48e2480c3910b763b320ddc3bf2c2a166403f83b9078607cca90839103b2074446b8a7703760114a2c41f383ae07ca37bd50f235501e603c95f71201110e94c826f08861bdc1a3491f84de247c7fa84911527486483a91aa80374a6413786ab00352a265fd834a950f09bc3dd4a858c5a2c148074a7f8186441a53dc3bf1c1929de462913a859b19ec166904300350f362dd83cc94db157cab74a61891244f252cc4e9079127d60309234880327d452c8409080235d252ccf25081e35c252ac0c3243d294e334843694971a1c2544a498e7e1ccc3a0912101c629740ad84f1148f15342be4a3d89fe039a50ec17d1c7123560ed8c6c82c305842b144ff91aa28f427f88a925c209dcaff820e89ff4b8413b84ff2bfe083c09448d589fe4b8413b82f1147a2354aff836f0c5a085c0948a1d0652078435286a30d621b2c28c86d10afa207c7b787e523e237f470b8cce943b57fc73e44ffa5c209dc1788a3d11aa3eccaff836f148e13fc1c68a1d2c0a15f42eb8a49041e4a6c056863294932c1431682171fce3eb47b78243153113fe1b792e104ee0bc451e88d509fd291e1b7831e94870dbc1acc32b06b128f68e182f10b3e1b2435780f125c209dc7d9910e94670dac82b4a1d943a34aa516c3b9002d28ae01291af15a9287e78d92b520e6579a0cac195122924fe2cc826f23b2428c49f4a178b32007c137929d00a2584a301d33318ed161e0fe812886c7180c7c986610d1e161c1b193e6941f188c92f4a0d9f8a563c5f54a0b86d63e6a504c20d002d281e20189fa940b083401649fb800e014a4face551af527ae6da8f83049a3fc203bc0771a0527a64a8916e93cf0214041820d00f5278e6eb8aac8497278c4f38dd1049636524f3c25504923e724f1cfd91b5609347bd49db93da0d7c4db49d38d5e423c0779068938b030c02c49b39f2a26cc12a824d1ef126ce6d4824b1b2526be021806308f244d24d2c0c9051e0b6a312ced322c909f69be86248273039c13e4137826e04e46bd49a1a09e33022abc42d0aad267e26583bb1d5126661df81289197144c288908e817f02fc416447f8e4a1e2427e847f1196165209ecd43161226645fa813d1a9526665848a611a61265e20784011b8509ee1258dae82e309ec0b8930e930f3a3473d498589161a0a4c1c3c3002d1c5e24b871693033e1423f8f8c92cf078482b495f80d234bc4b345e184d6178241fc3b5107e23320f9c3b903e6212a4aec0a1235523569b594f9068522461dc85b715b520de1c2883690975494016483f905228d411d41f1841a07c241bcacf235514ae1de8caf099a423c29548298d96328a413c445299d208e17a95368fa716641b6929a8f7b039c43845b189a616c23ddc599003516c62cc85b08f1b1664a1a436d83d20db23bbc56b1df62d0a3b5c3b9215918c631882468eb7112c0b0807a8e2b2a145034695a0c2549a1acc3590d9244da176c3bd05d9081e5e682050d29080e101878d152d080e101820715551aa635682f305ea13bc8ce810e8d2b2f341038a94897b12f44c08205132d19568ee84528bbb14ec8ce436386c20d8c3f4452f8a5e50622e5ca3317260d54524434f8b962ccc1a78b928b970d4c3bb45b1888a3afa2d6d03b19fd14ae9b1920a8a334acc2228160897b081c4c14195a8ba0652223d13b0ca510967898bcc867b1354016432584d64dda176c10d110e23b41d986a909a241144c2919a83e3178417981f11bcd0846822854083f31dac76641bba276002a0ccc163069105868c186508237108c212900881b7268435488d4816705240a38bd880f73bec3ad407793b632da01bcc7b006d01560b18107032d00de1088695006e015403f8077103e1f9405981d103b20ef41db84bd00f60e4446b8ecd04d207f405b85b111be) (ReplayFast.packedGroup 6 0x3e140218f8d01a602447c480d1019e3ddc784800f1f0e018c0558f91055e1a2c3f540ab9f1a3e1c0678f09034e03447bb8d9101223e240558f730552131c37740ab9f0e03446c880911f120284055839505324a5c86784298b76533a1cacd9127e61b8c79b40ab81223e2437c8789098e4652007c0cf1e12069c0688f77008602447c4847501a602e400786f90e061bf43c487b3105a17942538cc51ee60e5422b89071f21003e0678f09034e03447bb804301223e2423a80d3017210a425394bd198a115c7c78f9101563dcc154882d001e44cc2f240ab920e35242ec91dc801f033c78480d11eee364402180d30172028c00780090e26073489c8f8b084e02aa2f2c0d301223e240688f77198a3e446c88803098f16fc90c4429819e3c246c880911f12034c05c87af226617940688f771b2202447c480a3055e0aa47c88f730c9a11a4227802b072a1c4440185bf0c1d0df67c6871b06fa3e1c1d384291c3a03447bb82af05523e447b98469120d10a67c680911f1211d442c87090e1e1bf43d984c71eee03542148d9090b33e3438d8d9106fa3e1c0488f8908ea23747bb80d510b123761d380d3055e0aa42638f911ee61ebc48386fd08ae341c169880090b30df47c3809301223e2423a80d30172028c78484290df21bfc38187d50e861ecc25384ad08ae41cc2a685730aea13c4332958d24fe3e449298f8b0ac24824402c17d1dd510a6069876686fb02447c4847501a610a43d786fd06fa3ddc06880d51c3a36443b3c79f1a310df606982af1f220df470e812b1b221d1e69a8d0686fb034c0678d9106fa3e3c3cf8d3c8853034c0488f890172129c22c8e1d01a23ddc15784288e3702447c48f8d08ea12c470e80d1019e3ddc2638d911e1202447c480d3017217963cf803d0f5e1eac37e80470006014a263c0d301223e2466294bd1f223e3c2ed9218896302447c48f8d08ea034c05c80a300ba3ae401f81b10ff21c6c3d587dd094e115c22c8f8720e615342b984f109ea120693f8f8a885352f47c8812b1f1d0df60958f9086173644017803d1eee01740488f8908ea034c05c80a108b20c3c2538e9505060a243d593f31ee6382402693391dd60cfc7c140d381223e240698f8b045f10346c840d99ce2035e2638f8681a702447c480d31f1e103c6c840d381a604ac06980911f1202e40518f9108ee035c7c69243073e49fc4d585bf2156177c27885091d7200fc0d88d9101b23ddc06880d51c3a3c243cf805d061639c427694a5045e04547c18179057629fa185c185148a557a117c09f0142026c85190ad06f9036604f80a101360b4406c8e1d019e428c856837d072503660488f891f221a2c15782d11f1a06c401f84770172028c02e93c10fe61f6c7c1866f0c6e1f0c7b988a5045e4d4c4e993f281af36b4069c0911c6902ae1d08907089e0f1c7b986370b764bbc79b409181b2034c7bb8e1d1b222164048825f14be3cdc1858d34812302447c88d9101ae3c240698e1d01b23ddc05c809b0df21bec37e870701560ff448082091f16237c7388429096213b42c0839f2b4e04ac2f585e51cca142424044b187fa364401e802f00ba3e144c0840909da2b5c05f8f8f1f063dcc2588f370aee473422b817902fa42cc9a38eea89630f342dd8457219e0a0c03a44299b2208247c5802f09623e142048f8f0852115c2bb80751e6e0a0c14485bb219e3dca258c2091b5a3e2a104c411080e3e3c0958f848157035c784890101223e440698e1d01ae3c2406c8f77017202ac10484b0898f05e40be8eeb01d2131a258c6fb0e0e1bf46c8803d25aa41ac3268f73105a270c4c0817d0abe3baa20fc97f1ee508260488f9101b20e9c1048805083b22d45684209874e1c043b680911f22034c70e80d91eee107c25888b5120e35447b940ab9f0e02ac7c284171f0e02ac1048f84815702ac7c586f90f1202447c88d91007a034c70e805d01ae3c2406c8f7708f24aa4ad28ad709e616fc7c192231f1908260488f911b2203647bb8ad1025634d2055c0d71e12240446e82091f0e02ac3b3420981b23ddc0698e1d01ae3c246c880911f22216448088df1ce2237420e8eb90df61d1c38386f90e4a00bc051809b074e42349678805213a13c42849253116a0494075801121a23cdc8e6828f041102ae06b8f09120202e406c8f7701a638746c8885911be39c437f87430df200f404f80ab055a0aa47c18f73038a05e40be8eeb01d24d1246fc6fb0e0e0a4471248dd9f0a1bfc3a186f90e4a21640488f911b2200f406b8f0901a6387406c8f770172237423c89811f0e237c2788eb914ba25f63918eea91bf10549208eea91bb1be43c486fd00ba2b5c05f8f831ee623742788d611f1a11fc75c48dd87ba4aa41ca8f8708ca241a42cc0d70f3d1d9e7c6850b21c1120e775817d03420712240d4a521a1024606c8f77055e364401e80d31c3a00bc02e80d71e1202e40488f850902120c7c58407039a1be448087f8890702447c2848101b23ddc1578d91007a034c70e802f00ba035c78480b9084623744be87130e0e1d9c46f802f1a6a16ec2418859050601d471284571ce213b41e6476780ba364401e87f90ece3ddc9f989a51e6d25f606b8f09034e43847c648dd81ae3c2446e890183463ae246ec0911f0a120406c8f77055e196c6c8803d01a63874017805d01ae))) (q (ReplayFast.packedGroup 6 0x1847008f83056e000c7c681b305a20a246c880911f12000c7c68475001e1aac35386ad01a600f4017890b0e524fcc4e98f86802b026c78480d5008e38740018f8d012e024c258830b1f0a00547c34097817202447c480d300063e3423a80471c3a026c7848d9101aa3ddc0558573012e3ae2055c02f0fb21f5c3e486fd0e0e1ec4683807105ae12b204dc0911f12000c7c684750172070c0d38eb9012e15cc3ee87450f3e071a04bc0031f1a028c27884fd09ea12047c2404781223e240018f8d019e3c240688f7701a602e40518eb90f3e1d4c3a0873d0e8a1bf423f87b3008e3e1466292430bb63e42001c00321c1025600786ab0d4e1ab40508283051202fa001c4f101223e240018097012a11dc23984711f223e147c3812b1b5a3e2c75c8d910b8e3e3c00786ab0d4e1ab406980911f1202e4051809f0142026c6c880ab1e1241fc8428e1d1eee22d4017868d1c52503c071828305123bac05fcecb1ee502ae6c880470df21bfc39287431022297473080dd1c3e3baa023cd9101a634644e28e1d01a222d2001c4f1001e02447c48003017e3e2c2858f851d72060c6c880ab1cfe3c2484c8046830704b40078d91026239c40758f04817f000c290800f0d4e1ab404d851b073e428c85690e8808f297477581d91c01000e05180a101363e0c0018e1d008e3c248428f77055a02fc0d78eb8817f36440178f7700ba003c06980b9232234d49f981ed25f1011e7c18d91034a000c70e80d301223e2405c802f0156011c7c5400381a602447c480b901a2033c6c88f771e1206940558f8b008e000c06b40ab8a16107c7c240478282468c0e6400f81a602447c480b9001e011c7c58d91015638740678f09028202fc2418183086607347c186ff034a3c72241c47708e611c47c88f851f0e14442898469275d10ce05f80ab1c3a011c7c58d91019e3c240a080911f1203447bb800f01a602e40c181cd12ae1c0c345868d0f663e447c784a72446115c9ad85d2830702fc27880ab1c3a033c7848d9101223e2400281831f2210cc1be8f84886702fc27880ab1c3a033c78480d11b22011c7c580d3017204ac75c88b5034638a20c1c005000602fc27880471f1636440558e1d019e3c240a080d11eee0abc2198eb881af050401e81a515ae138a055c1830136028c00780a101ae3c248428f771b22011c7c580d301223e242418d1912d61c0c141828f05121ecc79b8f73230e433c94b8f910b761934055829188e23e1a0c1c09b0146003c05080d71e1242147bb8d9101a602447c4845708b23e1c1d08a6d1dd6120c14881831031120e6c880470b8d0c3e19b82d387123e0a06bcd91005e011c7c5800f01a602447c481cd02821bec37f87030e0e1d0c3d98ac31dd6035c22b8459061d035e06980911f1202e404f890300e6129c738847101ad098627b8eb881b31814775404785a638740488f8904c23e14239800f01a6028c04f80a10136364406c8f09210a3ddc02380ab072a120c7c38e330b0613c42a68dee872b3ddc79b839522ce15da241c3a1084e16ec1e4962314b20f1c71987230a0e224a023c09b0146003c05082611f0a0b4c06c8f09210a3ddc6c88e1d01a602447c4845708b23e1c1d084830dfa1d1c02383948907115c00782d31c3a02447c484591f0e0e845368eeb2b02398c04d80a3014209847c280d91e1242147bb8473008638cc28686af1d7219240d48e751f21036670e8d91005e02447c481c30276107c3cf87090e821e7406c43cd9dd60c3eadc8f8681b302447c480b9283a153406c84591f0e157c24140d98172027c48180731a520362169c2611f0a034c0488f89017203440678d911eee1e7c169839500a634f40188f8f1ce2109c27683cd00fa216a169c0911f12003c1308f851b22033c784841f01a23ddc05186f90e021db4169830f116a20cc0478f82883f13c41bec7551d710c3e069842718c90b4e3c4800f04c2033c0688f771b2202447c48f850d161a347c88f8f084e0b4c7c192230b7e174c8ca84e925923e1a169c35b07250986007850b017d062623b8a4a817f438400740ab81a602447c480b91f1e1d1c3469310808f16ec21383c6801f02447c48f8d08ea034c1be8f85001e38740c48f0901aa36447bb802f002a3e1c22c830b061e0b4c74a40159b2200bc06a8f77008e02447c4847501a602e400a84a71d2a1eb49f9870710020a0c144841e802b03547bb805d01223e2423a80d30172028c22b828d1ee60e84154844f0c6e00543b193c11d71005614482a90086098400a84c7015602fa263d133098e0f720c4c1891b21131e27e8eb8851b115c1d089068313011c0488f8908ea034c05c802f02761c243d784a708ae11647c383a1120e3dcc146818900e104ee0e180d30bc9011e02180911f1211d406980b91f22131c7bb80d51e12011c7c3839708b2129c70187af0f5a04ec3cd8a52808f3e442638f771b220354784804301a602447c480470aea38843d785e58dfa1d9a2bac4c71eee035478481a701223e2423a80d30172028c331866502761ebc3ec84a70aea115c2a693cc8277034c8998d5f1d71011e6c8802f1e123e4402e80911f1211d406980b90fd6011c34386f90f563e3c68c81cd094e04ec7c584571ce213b41d09172898f017402180911f1211d406980b9055e33143d587f9015706c475c400f86fa) (q (ReplayFast.packedGroup 6 0xe7c1e281f3002a021c2db85990b2e091c073827f259e47d44528990810f46e41cf94a50b7a177c09583f7191a3e442878f8b010e20aa02bc09123720e7c1e280d11dd600b487d811300ae07cc06986e102563e447c581df0b56035479b8f8b00060b9c05880b5057a0b0457a8f731f060cdc49c8915228e080456540d59b223cdc22b80151eee4fcc12f821f0e0638743d9846b230e3e22069cf8b073e000c6618f8f1b22104420e82e7016a0b0c4e04057812246e41cf83c503e605e40688eeb002a36b40a280571b223ae478480c312b6034c0f68d810a85034e37f870b018600f402f8457002a000c79b86e11a8a097c0958e1d1eee3e4423592c905ce399c153809881a302441cf83c5002a019c074802d017e3c240688f8b1b5a3e346c881a7022a05e40c88e1d108600bc284850f26c6434414583d081a3024405f852101d21b0205fc0e9031a0452048c01501223e242768f8b017e08bc4dc810d20e1033e27884f507e6124c7c640bf81a602fc1fe84ed1f16137c00a8003077a13ac20d8d911f0a034470e808311da033a068c261002a346406886fe81a7024427680bf08363e1427883fd1f163e2426f80151b2239fc068c7870a6902fe05f80d109963e3c1e085e71609034605f810d1f1e0ff42768f8b01223e2426f8015000603447c28473077a0f040418e1d1d72030427b95a919922bbc3e386190f5e12b2068c3c1017e04347c783fd09da02447c4801500060ef427583b3010638746c880c11a321c0c3d980d12b1a59d47c38f9108b20622068c3fd1b22005468c86ff0f0e00642a08f8b09be2fbc29c861d11a502fe7c784ed1f1600541e080bf13a2276430a8c74819f09844e640bf89da02441e08e3f160a3e3a051c003015502460488003014602ae24284b88147028c1fe809100062d347c284ed1f16137c7c380ab1f1a122425c40ab872e005433940a3812212ca04dc4070125025e52e8eea812b101c27b8093a3663462048c4ed1f16115c23583bd08ca3e1c70e8015000636445838f85080e0e5c23c8d190df21e243cc83dd1a5213c4279854d0afa3e3200acd910b8e00547c484230f223c24001812d002a3e24048910903b9024600a8f89012238746c8802f0176000c0bc8093097612cc05a846f090e121424584571f0a3e1c7c88073072e1c2438291330f32039421b8f8f0c6e229409c81f30c69024e00a84231f11024600a8f8908d600547c484b3002a3e243c88f090122064c7388d91027e108c7c54091802a34247c440759b22031c02f838907223e0c7bb8e8f055a3dcc48588b527e616ec69040159b2200543c88f09012604b40c98e3d0b8d011e1c28f82802b00546c885c71d72011c0bc8e1d1b2200bc7bb80c10f223c240988e71031a3bac0d480751f1e22d420795a10df61c1c8e689c300e23cdc7b9828322dd01d62768e1d00ea364401e8f7700ba04ac6618f911e6e4fcca304075884e364470e849b1f0a38d403a96230c5e0e842df86e71f0d01d67bb8e1d0b763cdc9f982a51519011e0968d911eee387403a868b0d1a3e447c7812b1f0a011c2138eb9026239c48d290db08ae16ec1ca40759b2201d47c78091084e171a048cd910b8e01d47c7812d1b2202449f985bb21b6024e0498e7081231e447848003025a41bc7c6847500ea3e3c6c8803d1eee387402e849b012238d40958f9103ba067c56c4091805e0304ad089f70e021c0c3b687b3012212a203acd9100ea103c632409180de0b8203ac3fd1eee387402e849b0f223c2409680031b222434017804720de10644c081dd033e06dc2e282ad1f05011e2e38d90802b1e441c88f08801f11dc23a8f911c0a3e32001c0470f3e005470e8d9101a23ddc0018f8d008e3c240d380911f12034c05c80751ee6003c14c93f32346271203ac1a708ea3c746a6400f802a38746c8803d01a23ddc0018f8d008e3c240d380911f1211d400786ab0d4e1ab405c80a103ee09e4765833b1dd63e0c02f95ac802b000c7c680471e1202447c4847501a602e403a84a70f621d0c0e480951ce2011c7848015013e05e40be80d8812b02447c480031f1a011c784847501a602e401a818500ea519c0394075802a02447c480a308ae11649e68f86808f000c7c6800f0146027c050907f01aa38747bb80471ce2025c39a807505060a2404a8f731dd606b40fb8279030203848fc4075812e1c2404f80a1014641fc70e8d91005e00540488f8901723a0c03a8f8708ae4f3204bc0471ce2027c05080a320fe38746c880d30dfa3464049c1311d71011e06a801500063e3400781b51dd606b402381ed01264be445a4093801e011c0f6809f0142028c83f8e1d00ba364401780d51eee02447c480031f1a11d40698d070b8a1bec15682af05521c1c7c18f911ee61f0c19d82790c9a0a0c7418f86808f027c05080a320fe387402e8d91005e03547bb80911f12000c7c6847501a602e49f98f371a0e171414786fb055e0aa43838f911ee63a0c03a828d1f0d0056001800f0d5a15342b2801502f202447c480031f1a11d4007809f01de38040b78f83068206cc7b980471c3a03440678d911eee3c246a687430f3e420a023c00f002a05e47008f8301de027c0b783411ee6000c7c681b301223e2423a80b9008e3ddc06a8f091b2200f409d9644808f003c00a817901de027c0b783411ee6) (ReplayFast.packedGroup 6 0x16547848eeb1f063e341428a6d20960b0422b8f91236e3dda09cc49b1c6901ce03981391b2101ce7c6807307fa4234001813b20e615340a2964f1f11051627880011ce2005423a813f87363ae209dc3fd211a13c4246845708ca11a47c48e1d018211d475c80d980ba000473880150006037c0d8911f1d5e0a9c3938c6d0e0e240c78440739b2204e41fe908d09e200047388031002a3bac09d845708ca11a47c48e1d01823ae40c080d900e504ee84692d720e504e61fe80032bca3e2c2068f8908ca3f42040c0011ce2060407086f90df61cc4383815b000239c40c08003035a06ac7c68f83091e259471d808082071bec38f810282230004738817b02223e2a092c9031c3904460008e7103421d447c481a1000239c40708eb91b22030c576873502b6035e2a6906a81a703240e240bf9d72037c2ca409b8aa24f2a04bc019000612b4a5e86871eee19d47c84093800239c400a81b9037a3ae47848eeb02f61d4a048c4691f0e11c400a83fd083636447c780c7010e1ebc3d586fd0ff2016415380d11219021e22b84690522129a040cf7313863dda02bcd19017648f2004ca0117a10006000805707fa005421184171f1636447c28eb909ee00247c38093255238743c78d092132064404b40099b223e147c58eb909ee026c0514005892e02da000cf8900ae002475c800108e611c47c28f87083601ac7c7800f1eee22d43468afe800300147c68009010e3e2c00084f109ee45e47c24001801202440408f85000206a405f8eea810300147c681b91f12015c00a8003073e106c2498f8f1b22006406380b7054e36e477580e924b209c40164001810e3e2c7c4805707fa0054000803f0df2395c6c8403f8f121c941ee8013024900267c48f09000a3e340438f8b00ae0ff46c8803f001238740a981108013032c00a800300ca1d34041845708d23e1c0318471094e1ebc3d686fd0f360734ae480091e6e10dc0408299114a3ddc82580d71f0500fe6c88f891e1200147c6805707fa00540bc803f1c3a064477581a12b22292475c403f819600540178d190df61bfc383874300e64c6c56184570799001675c803f02f23e2423a80871f16015c1fe8015036213d46c880d30e4a04ec0928f09000a19aa01fcf8908ea021c7c58057007e3c2475c813b1b22034e27a83fd002a034c09c8f8508363e3a09dc4f50362005439287d51c0e15cc775854d036904e606384750df21eac3e28059095a188c29b40d3818e06c4000847f1aad00fe7c48475010e3e2c2b5805707fa024400a80cb034e3ae401f84f50272213c4e688890a3a3bac20d80d31c0d04e60e181528223024400a8889100a25ca06cd26f14b9021e02b808708323e12043c087028a3c2475c81a31b2200f47c480cb00ae14fc1fe801508e61d5427e8f8d084e3e3c00c80d91dd6017c072913500963ddc0888e1d005e05f445e404b8006012c1568f9120963e0a088c0871b2200f40a28f091d72068c7c480cb00ae14fc3aa84fd1f1a109c06c8eeb00be11cc1fe80e5226a0a9c0718f8f09f614041e785210122005406889c50df21e24392917d02223cdc01981391f0e11a41d095b30ab609949db4139872e569442285c105de1a84376957715d504461fe81a3010205e452a40e59f1e0f3c6c8801522661bf468c805300b2387400488b5048e200c2e182c3139d03667c78d91007a015c1fe8015082a06f47c380d90dfa346402c8e1d116a091c0c8808081b3006423980030f5e26bc15380b7092e3e440c489f5055e115c22c8f731eee4d2470e40879f12021c7848eb900ae10647c28d910122223c3aa40d39b2200548909099226a1bfc1538d1900b2387445a80d1939e091a043cf8900ae0ff40488015000610646c88f85010e41bc0888f8d01ba3ae427e8f4f0b29021e7c48d91018e3e1400a81790326063470e8eeb005e346437c86fb0e621c1c039931b08ae3e1c78280dd1d7206a423f815b2b6a3e3202bc0870122015c2918f8a810f015c048854280af015c7c284f101a236440698087028a3c2475c875509663e22043c091010e044a06ac9bf1f11034e06884f100ae3e140488d9101a63e2406a907b1e1103566c8801508d638742328f87012610247c78479072e50bc6c880bb005e115c3c5870700e605e40be8ec31dd5034e27880571f0a034c1be8f0881a7005402b8f8509e239fc84c80d881a313c402b8f851f163644068845701a6426404d8f8901aa3c2406cc091002a02fc7758a5d1d710356239840705661ebc89986fd07ba00240e6409b802a11ac2328e1d01363e1a068c0571f0a101c048801500060f141d08f8701364aa470e878f1a1a020c0c887431e1205e4775920903423e34ac88fd11f11021e02b8f850122005407490b31d723bac04384f114ba42640688f8b1b22034e37f8015080e39fc68c8f8908d63872068ceb901d23bac00a808709e229743938707012242cc22b80571f0a41ec7848d9101861d547c4846b24aa3872043c0911d72015c7c28f6109ee315c2038d9080af02448dc839f078a115c0688eeb00ae045401380dd01d63ae404385970816148c7b0408783520e7c00a92cf07ee0fd4a7991f5231a3e1c27880b508de3e3452e85510e4e1ccc3cd815d08720cbc14088a480af02441cf83c52372589c04891b9073e0f140f980572a0e041c01380912372))))) (q (q (q (ReplayFast.packedGroup 6 0x3e340098f8700c6000473880031b2200c406181cd010a1bfc15b87430126371a042c03d0109021e0008e71010e38740c280bd00223e0c15d81a500963e2c0098f8700c6364401e913515da3ae2043c04b1f16021c6c88003081a101c7c48f8508d62d32043c0111f060aec0d2804b1f16004c7c38063000239c46c8803d0062030c042d0eb039901c60bc8087010500466c88f8d037e000c042848921023dcc0258f8b00263e1c03180011ce200540618011080e08247c28f912b4e0ad427894d71d71004606180011ce200c47c681bf0006021424490811ee6012c7c581cd0df61c1c0088e1d030a01c44e182831eee0b0471540118df61c7c37c9149000239c401881bf000612248408f7300263e1c00a8065239634248258a61050605e47c888a5054e04841318011064d02160258f8b1f1a004c7c380011ce200540018f8900ae032c70e806520963e446c88031081a07344ab86f90e061a2c8a487b31eee021c042934913e60a0c7b98f3703c60482025cf8d1b5a012c71a8f8d01560206001907880973e3405580011ce200540018d910062030c02986fb0e0e012c24484b508ae11ac092404b802a00047388f8d1b2200c406180530e061ecc37c87310e4a1bf40098f871b5a3e1423c804300c63e2402b8e1d1d72037c0d181230ff2012c0de81bf1dd63e0c1ae91d6809701940098f8708f20e5c3c483df0086018c00187f9054e012c05b8f77092e3e444fa86631ee602042544057800239c40c2805681570ff40098f871b5a3e141cb84790086000473880150006108c2138f891b223e3c065803100a6006407286f90f120f7c2e1904b1f060694b228f731b8e06f47758eb902f656c2051c493217d003e0588f891b22031c01e800301463e0c0d780ab001e424cb228f7281573e3c7c480151eee22d4346899281473e3c7c48015059e38ec7c888b50d0e264a040c457269101ce00081031ce1004e03980011ce200540408e1d002605147c280a31f12015c060818503023c247758d911c6a27ec37c8eb908fe206c7c64081874201cc0008e71002a000c234808302f2364401880ab07fa108c7c480c700a61bec38f80d50796137c04040d580e602ac213800308d20214a92906901ae01cc055842707fa108c7c480d5028a3e146c880c701ca1ff42398f8f000611a4041848f09223e3477d8f910b8617dc517868717be18dc33640d780e602ac213800308d20214a929069002a00047388d9100620ff42118f89018e014c37c808307424f3c2278efb02ca0382055c00308d202acb008f888157000c234808307420f1426f80011ce23644018817900e603540a28f85002a100c06380530df61c7c040c103020901ce0408f8d00e63874216800301ae02ac7c4408180e63874234808081c318dc0bc8eeb0002000c0cb828504d23dcc91982d28103123c04080731c3a000400180d5010638cc0cb408180e638740408f8d091e157c9e74081885a02047c480d79b22031c099408180e63874684800300e638740408f8d085a063c7848d91018604ca040c4670abe06f453683db005216940bb808522964a7a039c1831f1a25f40398f09000239c40c2805701c20684088873f20d61ccc79640739f1601ac0008e71002a36440398f85080e34640ad8eeb0302020406b805682b710b40ae8f8d0abe41ac0c54073885a05747c68d9112fa0e9c0008e71030201cc0ad418b800239c40c58056830710b40aecd91017604ce7c38f8b01463e240998d90827336447c58f89026710340008e71002a00c402986f90e4a04cc75c4057800239c402b810381be3ae202bcf89000239c401a801502063e2c0ae83a10306364402b8d191032115c37d82830e3e041426f8193027247041e285bb0855064e0008e71006a00547c481031f1605740c18d911a321bec38f810509be2064141805708ae442c09c91c10b72064c7bb828922de3dca0c9c0032a8904e6141806d000604e4a4c828a83131ecc253418387fe01cc7c2415d82063e2c7c480011ce200d400a8f8708b23644206805682073e2406080011ce200d400a8d9102063e1c22c931b00ae1c241fe8e350e4244846d681051f1a137c09d8542820736447c480c1000239c401a806d002a004c0a28f851c6a281c081881882b701ac0008e71006a005468c805708ae41cc536854d01023baa0a2c419211904fe1cf85430a9213a428186ae82770004738801509e2582475c41399b223cdc00a8f7727e61d2206ac06b000611a4041813901aa106496795e520e6442c03d8273102d04e600092bb000611a40558f891f1604e47c68475027641cc28e413b9f1a13c40008e71002a153409f4139800611a404283a10796020c0358001002a29b4ad98aa91dd6065c40b801f04d23dcc18781d712e226da055c46901550356234801502724b2429e960301a904e67c28469000602141d084f107fa108c213853b1b223e241e580c72a4a039483487af01ba04ea009c3a109e2005409c83fd0832108c2138f851b223e240638d1908e6039437c87af0f12004a09cc4f1000239c400a813900e657947c68eb903623abc84c86ff1a32364209cc1391f12028e23280a28273364406081391f0a11cc0008e71006a0e84278801500a61be438187890f66004e1ee801302773ae400a8e7f213211cc03580011ce2000c3aa8a5d2bf2) (q (ReplayFast.packedGroup 6 0xfb44ff8303008e019c035801920023fe477b95a50f1e42649e18ed0809306acb224047807e165c00981e913fe52ec466403f802635ac9af80a703d220fa009c3bf002e2c046bb8012807b44049e3401380264a6c1df80171055004e009811900723a44a644013877e005c94d8013282a19fc122874b1ae64b841a74039807200f46f1824f1ee100f612a82511b1500e67f48db304a63d4a009c3bf002e00e494d95250b7a23342c4859719ea1724009806d007a0a7c9058bfb09ca2c5c58d8ae315ee1974958863e807b0a5c08c8b00802754942de85970b92005c2c4929b054a0a8c168825d09ca004c58d8b1719ea19746be8640807301a403282a300320194034936d0092227a018ccf50dbe0f647444013a4f22c02008cb131e2a2c62007c6610cbe2c32001cd9b04f6377a000c00300023e32001c0390006105c7c48d91018e003c09c400180223c2401c8003082e3e240098f87002a36441fe80011ce200c406380530e061ecc20d8f8f08e206e404b400f8006106401c400380720e7c00184f107e64f24a4680730072124c7c68d9109e2569c7c480c71f2211bc2df80011ce200c401e80131f0e018c00a8eb9036200fc0078f770d160abc3f98b8722363e0c45a93f306061da494585bb216100fe0d88d91018e3e4401e80131f0e018c0008e71002a3dcc45289f5056a1bf49e0871329b21f6c3cd957f0cde15b42508438801f00e42498f8d1d7206c46c880c71f2200f40088f0900263e1c031800f0dfa353c023400f8072124c7c68eb90362364406385bf000239c4018803d00223c240098f8700c60054a6c83851f060aec3f984a1282a348c1418d1b1c39000e0008e711b2200f401c80111e12004c7c38063002a003c0958f9100063e24063803f00e201d401f80031f12004c7c38039001e04ac7c8847d073e364400a8f8b081a313c4dc8057219634da03ac03f1b22000c7c480c700263e1c01c800f02563e4423e80011ce200c400a845700ea3e2c206805303121c0a03acd911f12031c0098f87000239c401e803900223c24031801500e336b47c68eb90276037c0d89121261a353c1578f83070a3dda01fc0031f1200e40078d91291a315c2ef85d5081a04fc7c5400380062c1c01c400f9b2200e40088f0900263e1c0008e7100063e3c0078f89090e569c75c80711c3a02ec01f84111f16028c5c78f8d08ae11ec0d8813b01b21c9c7758733013500fe0008e711b22005468c86f90e4a57e401f8f8280e311ac90b400f9d7200546c88f8f081e00047388031018e014c37c87250dfa126c00c803900223c240018eaf14ba06c47758f8d092636b46368151001d015e0088f0900263e1c0008e71002a00c406380530e061ecc253845708b217b470e404b867e541201fc01107123c2201cceb91f0a004c7c380011ce200546c88031009600e401f92a88073012c0008e711b2200c401c8eb901be004c7c38f85072e11e402180111e12018c00a83fd1c6a101c2048f8b1f1e0c747c880811f1a06c42ca86e90e4e1cbc0ef879b0f2610dc1f18637114a19a488f80c501763ddc70e82972825012e6c880391d723e140088f0909e213f47c6804b07fa477c71a404b80223c240dc80011ce200c40098f871f0a0e5c23c801500963e2406380530df21c0c3c487990f6656946948437095219742a690591f21012e0088f090372544a01fc78f0f26426438180891d5d00e675c80391f12115c7c2803f1c3a36440098f87002a012c04a8f8a807f3ae401c8f8908ae004c7c38f8508f2004478480011ce20054684818f1dd606a41c88f771b2200c4062803f1f16012e21184b2807f101c27b8053007e1be201cc45700263e1c0088f0908b238742f6803902f23bac0d4849b000239c406f80131f0e3e1423c804300223c246c88e35006201d2008c0011ce200540018011034e012c7c48057019638740428457010605e40e38741224201c405f8f8480e3012c7c480cb00ae3874001808508ae020c0bc8071000239c41cf8d3709be3ae409780311b210216042803d1b210216008804b1f12032c0098f8708f6069c03180011ce200540428187220d021675c804b00223e2406581a7002a02147bb808b1f2246b40008e7101be01c40088015010d022e15d83871f0502160008e7101be01c4008804b1f12032c0098f8708f6069c03180150bc63e4404284ab0f5e4484043d55f0b2a13c48bb8f84810b000473880df0022012c7c480cb034e00543468f8f039604ac3a08f8522421652038c0711f0a0ff402580571c3a00447c481a700263e1c03180011ce2000c20c8f8b1b2200f40428091010d01c61fe804b00ae38740088f890196069c0098f87002a000c1cb808b1f1613cc79a878f22661d0c038408b87fa012c02b8e1d00223e2406581a7002a000c21380e50e8201c63d78071038d021e0bc8082809700440d380011ce200540258eb9010e557c89087410126022c0e2409380223ae404380011ce2037c0098f8708f6069c0318015223e030c6c8408789e213f4ad38f84810b00c40e691431cc1012e0008e7102f206146848e1c8023004c7c380011ce2012c7c5801108f211c423e8f851f123e440428d910062073437c8725082e0e7c75c80cf2abd02160428f8a8023012c7c580871f220044042c2091b2100460438f9100223e0c0d2804b1f16) (ReplayFast.packedGroup 6 0x2a8c5958bc917a61acc9368bcd02662f2201dc03b0c7a296a01dca5b17a61acc01d8ba9077e0f0c5e78b9b032a3d5c40f869b0f6e10fc7e9403b97a61acc22b813f1e36196c01d8b9b032a1e5c5e7403b88ae04ec09f8f1b2942005c2dd859917a60f04038950b00764354097413fa2de005a09dc429002d00ee0fe8b2b16f62a8c107916f03d200ec5dd8be71796088c308828722bd049e0938bce825f00ec5dd412797a61acc5cd8aa30c4e1b4440e9051104a1bc45bd85a1005200ac1dc8ba91c224e945e6865b1bda0b742fc812117861b1c6ff86bc823b048475681e117a6455c40e9051104a1bc42cb8bcf118207cc5d4811d179a4ffc7088b9b0c520d2ca5d8776823b07cc00b820d03c22f4c8ab881d20a2230408e807b1cba15ac48494390cb653aa08ec1e117a6455c40e9051103e1f3409088c117860474a1c92dd0cb60ccc2ab92b4823b005c10686c90b2e15ac5a18e470a3d044609086d1103a414441286f1179e0a0c46088bb117e2f2c5e98f231de219842b581b306c221349ed87e9066a2f34048820d06a228a40f9807b17522d0c9568e471199021e0978bca810b02145958a3d024d02160f09157103a414440f87b70d6623049438bcd0b3e04fc5e18085010e2eec9f4865b0cfa38b48c0408789960edc484408580e2458c2908499132901ce5e881e1117622fc5e78bd30d66455c042881f179a1f943e680d902660474090828306a201cc5148bcb010e04fc0888bc2823b2f445dd86b7010a2f345e881e117761adc368881d20a22f3c77c807101b204cc0908bd302762f0c5a184c50aaa1b72043cbd103c223040438b9b0b0e0472088c7b717a207840388839258654b45cd8009132a03d419581d7022104fe5e881e122ae207c5e7813b00e24b0c290800908aa245209dc28301b204840f088bb117e2f4c0398bcb0b3e24cc09d407383c2455c41286f10b16453c1b180df0cc2090c039413b899a16ac5f78139842604a2099cbd101b21a6a097c20b17a1021631b80848257022c50b41258b3201440f586eb104d00461dc884a801f2c540078010802b30e407280151711048661d8c3901ca2e2408180151865040e01b80e598763acc0728c3917120134560810328d60f0407a8f0b1865040e0728ac1009a040c4da81e1171230a4aaa881f02421de4619412187820132081c32b11da043407fc1d70d2a065a072cc391712013403880e50242040c07e80ff136a29040eb8c3d022200ec61441118a7e053a081c12103c2040c088852102a225c2088c11100e22e2447883550daa290440f869b0f6e1294863869f12c230b2090c07103c204845c440e580e207845c480e502430cac4da89711faa1b52072c1e1187203d408880e5020504460388c291d2e1302081c1e1060623ac4778c37187a282c8ab865f104a211c82b86f12081039607a8c391712013408189991866039434c41038d9603d461c8b89009a23c40fe8699186600fc2cc8e470c520db4089811523aa14fca5a897725260bcc3ad90ac809b04440388103182a30ec8a38c390c421b5440f87b702422fb45c4835514821a6c0f980170a5e26d4195804c82432e241818c3b1872040c00ac0151581044696d8eb3020607cc60f8c3b182a2b043138111024230d435a86cf104a1bc461e882f1871048661d8c151582189c08886d51d6620943788c3b0206048460a8ac10c4e23c434d81f31872307c61e8e11075230da090cc3b1582040c5c480151871044661d8c150a6614a44da8c2921963aca082d3630545040e61d8c33182a186c5c48c3d22ae210440f4015802a30d45f695cd103e1edc1a98b45020630542cb88250de21e8c3118ebb03e6307c61e82331c2230da081c3c117e601c46148e97216901360268c1e81c316ec802404d982a12cc2dd9564802b30ec01b8c331872005461d861117da088c2df86b911d623bcae6835324ea024440f8825103a2d140fe87710eb21bc43ba82591f8e095c7d08ebb018a0b540f98c1f187a038441793db009a3e8a00acbed044616fc0968c3b065a49d4932801481cb081456040e1987a30d461d8f931871037e330860927cd036627f803681af137442940d5899a4af2067c2231819032e77b8a1d1e4102fe1af89b0817b308c62540ab8b8626a2029c4bd00a5028e16f8e888137099c2574097a5160a82003c00717f9025680b8997202610246e240939d6a093c76340919152005a045c599011a0834b0b844b005902261338371068d021e36590cb099614eca3586a902161dcc7d58bcc810b2f341b59286810303a40c8810e80eb1b54869842080e71ad481e85d0801f003c58a407180e232b465a806d006d01c665a8ae700e2188c6594071a8622d5c65a8071002e0834642806d17ee2ebc65b86b912321b441a68825103a30941aa86f120a2295c00f8cb11966197c9d292d318a20d6c0564071a8622d5c5d781f31dd901b665a943116ae01b4aff94d480db32c40f083031226245c6598cb722ae282c32f8825108e259c37881b3055a1a3c23a80cd01321e04114836880af0ec43ae4053933a268c100898e808f1c5453c403f807e011c3658808808f00fc000830309e2019c034805b00ca01ac00c8e391b823ef48008ef701760ac40238ed1201e06a407189c8808f02a4053803f08ba1a0a01fc01309e20ff40f4803f0b7e))) (q (ReplayFast.packedGroup 6 0x1d4010823b1051011617a80270d9602841ba8329008a08dc15f80ff13961b1203ac8230af206f417a80270d9621dc010823b1e890086411816d0d8a0084013807d08825532023c6cb09ae306c02984270232106429f8521026e208c0de82f502e60dbc89b92e10a0a13fc19482c52c76160c2f9909f0b12011c1c68074808f21f40f08aa506aa011a03ac98d007227940f08075103e4e7c4704119804e08241094053828204dc41186cb09ae306c0de8021004e173c9c881c7082e106c2828de50abe014c1ba88770232082401391c91dfa085208cc375004e08ec414832b06fe0e0408c813d1319014e09b88230d96135c60d93910a0a37942af85cf0836105c17a80270606373c194823b26d6028464082bf027a26340ee90a7038603fc41d80530ec107760148021004e3b7c0094141826e208c36584d7183606f429d92c5062104de09b802703ba050472d8116828304dc0a084d72722077408b83bd02521b2c28285ca828304dc0ee8da4826f077471e813703ba045c0a0802911a20bd46e683c68283009c1e18212826f077401481e30792588c36585cf087607ec26b82f50be20ca41c086cb05ea173c26b843b0be20ca484a81fb06fe04644c686171e0204dc0a041fb89ae0bd42f8882883c7135c17a80290d96078c51a88290fde193a0f1c1dd05ea1b2c08b8e430786339430f41dd805200840138d6d03ba44540f18e4303f5078e26b82f5004e078a0eec1dd040208262dc94ba8403009c10981dd8a7e0cac0ee41fb89ae0bd488a892b11a1078e3f794fa83bb0bd44148029004e00846b686cb0b9e491424993ef29f60fb473241d98ed616e41f041cd90d623ea0e5c32501cd07261da90ad07da18a42cb818915a9071e1f485cf067a146a0e2d0531be500160dc80048387070c303860d13bd070e4ee861913c106d62788e768363384c7f584ee835f42bc1a24157848a35cc01c41419aba050475840ff853e1d32071c1571319002607180ff17e200240d781b5002e0d4c743820d0a46218c0d881c3020e23320e1c0e3001203fc5f881af036a005c1a98e87069a3a5c0d881d70a46218c18c83b5140906d60f983531d0d06be071800906aa437207fc0e3218216340048cbb0d662f7493140e3836203fc01b80e319d206bc0da810d0ff6075c4438c97032e335c0aa8cef1bfa08ac67541b581fe00dc46980e3838601cc0d880ff01c60bac29486b70a420dac4c181fd06aa0d343688121103e1dc418080f5036a0f0452641b581ce43249b781b4838703fc01b81b10a4201cc664892106a60d545ae8a63036a43220ddc35706a6284a071c0e3207d06d626884cf140a260a07fc1b10a420cac0da8a431d6603fc86441b583620434759836f06b206c616f81b128ae0f04a0f41b1a4b60dac333914c835f4bec62f4181899a26b42b4417d8152218438b409381263572071cc07006e0f045ff40bb8b32194c3dd92190ded00d62788ee100ca39240348fc300ce3bfc010900906064f0c07187270e6600d475080bb062e406c918817902fa422479940bb80ce3bfc9e1872d21f21c9c38391390352038c035902b00ca39240348fc300b6008c7d482b121e2515410782831bbe079405d8801085e44fa01ac30300ce3bfc9e1872d21f21c9c38380e300d640ac0328e4900d23f0c8048181006a34146c79031298e0c5c7d48d331a7e0e5c2df8581204906b60f086d081f70d7c59740f981f203ec07e89f0835709ac970412bac2a04aa069c1a501a5068e35c8a0e83431cac40341958c6e282a060c0c12635064e2439152829f0bdc0a7418b89fe47a20c4c5a317ad0616195877c801719dc00541838b3e47f20bfc05d21dd05ee2cc924a82ef1494260415d87fa468203dc07b29c5056e2cf864a829f168c0fd414589fe116a09fc32b201104ee00f8c5e81170bc4045863a824f07848ab411d80e604461a68120810b163c9c24073979e01cc0428bca80e72f4403988250d6a3672039cbd100e62dec0428bcb0222048455186f517a504465e8808517961824039803717922dec35c87f1024e2f340978ded003e196c55182231b061b0c40e869d0eea0c341ad8443123d02160938bcd17a201cc01b8bc90b322dec09788c11546188cae6881d20a202144a38087942e023449f808b294102165e98121006e2f240978b7b27161af432d856b1c5a3acc0dd809d00f6287a039cbd1024e2f3409795ff0242021c5e58bd3023a2f240398351010a28a2043c1e1025e16fc35a808702222f22093cbd1024e2f2431b812f06d602bc5e94127824e0c0c31b88bb117e2a8c5e8836b02760cbc970825d17a6197c7cd9057108e455c16c82d50366207c41283690fea1bc43c086431ca21a3a09dc12702762f4408e812e82772f445e58aa30c1a049c09786b50436486c0884127954618dc5e8836b02762f245bd92712b9a2f2c41286f1027e18a45cd814517a22dec35c812f02762f240f98eb324e22f2c2cb813f0c52573440e905111822f4c093865f27fe1b6c851835b15660d0c5a1826b1bd104fe5bd8bd12b9a2094378813b179218dc1b5813f07820f0c5cd8145975238445e9413f82762f245e88b7b24e22f2c2cb812f2a4a573440f87b7118205fc5f986c7122a3f4c09f8e5f077207cc8518eb2827f28ac1e2413b806e2f42099c37907ad04be5e8803b8076) (q (ReplayFast.packedGroup 6 0x1d400f805280eb058c033800f078e00b4502826b03960e1c14f4053801e0f1a011d08f0b4e466a010c635065a4012007cb910042011c0078037004651ac08780eb01d201d495b85ca8047014c265853b09de042c1d983bd00ea013c0118c1c80eb011c007803707820084415867b065a2a12029c4cb0a7613bc1e08021077a011c8628d1d0bba014c04082e305ca43d4653911100e9014e68e91fb1c5a43d403e400f8766008429d83bd008e132c007805309de042c011815b0bba09b47168657092241d403ed207018634347a14053801e0f04010853b00a64b14322810f036203ac95b883c80a7003c1d9853b077a132c029826f115a262c35183732525014e1e0800f07660ef403e8053025101f653c83511889003ea35867b0782008429d83fd008e0a0c03e817901060b44171823f065a18b45829009201e3704415800f01a238e41c891ff1031020e1e0808319d902061d98021077a3fcc87680810185020e03e83b30a760ef4265808301264e5c60e4093a11e04a2041c3c1008e008403e86a701064e5c2ee809304ba0a7c0f4832d0c5a22d457c409381260d345e78bd504362f32061d1750549024e61f8c4304363102041c10b076600847d985dd006a09ac041407d87820ef4010807d19d9020e04082a080fb42a409440758c5a463a027c02b0b4e013a011c02300d2029c86281830071008601083b3077a51ac084815b00ea32bc0168069007101d601083b321960ef41368e2d0cae00e4224852b0d8e2a4a029c21303de013e13680388043432c1de804f0252172c29d83bd009e04a401083b30782132c02394231316428c12e826b272220c467a8ced0cf620ac582862d20223ebc0678b16809f00841d983c1009e3af44c5404fa196011c1e080530b9500d601690a32bbd0086865853b077a011c0108ae900ea013c3b48034809f01d4a3583c1273a0ecc86583bd009e35b203ac4cb0bce01d41e0862c80eb0f0429d802126fa0e0c1de842b0a3a054c113905c80a700dc41e40218766432c29d83bd221600840db81bf029a4a8cab68df91d65008601083c1077a442c865937d00a6009c0f688cb03d62b141a48eb280a7132c2a04021a702011c1de90cb07d2008401a8211077a432c027c26b241500d687492df0106420414e4021877a04a41f483ed29ea106c88583b30a76011c0db81bf254655b40a68df91056055c4f14013818603246d84005802600d401080050d96132c1d54047802600d401086cb0996423c9be90a7221d004e00280130996013c2f386cb004200d4023832b07c9013e0278013006a483cae0811e809f004c29e84cb077a01d42774047a09a1aba009c01328d6001402380350042489c82680130a760ef436584cb0e7217749b192e1009e3474ab88897276a15e478b404f89961b2c0028047006a0084913904d00261ce42ee936325c207d485e853b077a1954194851b14220ddca8483e923a5011e5c8801380a6013c03a803500420014265807d002604a415c86170b5a12cc74e8ddb1dba40d409889e48027013c03e823500a6008400283b7270200b40498047062e01fc00985e88127008400292b9070e151c14f407d809e008436584cb270201f4414890e80fb1b2c7a2404b8d96208c0258328809f00d401080050d96132c03e83b7244e16a49b181f5053e0e341c3804e80fb00d401080050d96491c913407989da101203ad38100421b2c26584ed0a3628441cf94f30996489c7f08927026d014e01a8634808f0e3415240358042489c02380350b3a132c3f786cb0b923d12023c0210b72489a01ac6cb0042132c3f787a48043008417a82f3000a41a401a8065005a118c1db839f076613c44bd8129096618d402385ad0c2e0c541898ddb205240648108f2f1dba3e94061806308f204d4a194047896618d45188047008900d617982f500a600b400282f1006a25ecaa64053806a001417882f305ea01d401095c100a64dcc087946a80a743140528784806b014c01082f505e60bc40028463078255340528019218a16ec01a93730f0a21440e64075a21a0f0c9be954c80a70bcc17880052a9a014c1e183b726fa42b2029c2f305ea41a417886ab0d960084276819d10d21484002954d03fa014c231801910ae4e5c1a682d111fe23ec47a947b11f1014e17885cb05e2078441e9063134d011e6b4962b10e634e2022c01d0c564712010c021215a0e449cb402187120e44179838f05e200141dd8625063d001601082f305ea41a401086ab05e60bd400286cb0996195c034802d09da0e7c28d40398ca634b432b400580420bd417986ab099600e49c0802d20d20e7c328865704d2011403c8ca7008e065c0028d38808f0bd417883fb257d011601082f305ea00e49c0802d05e20edc09485ca80730084355962500420bcc17a84630425008688b84cb244e16642d386cb00420ca48df85c880430e0c3d24013826e208c0de80130b060bd495c86cb06520e3409b882302da3b4c17a86cb0d8a4b1401083c31e62482a010c02722c9004e09b8823037a004c17a86cb060613c42bc8497092612240b98311065e0dbc89b81850a0a152c84f8dcd214e185c43e838d1372263401c80950802351c15d81a506d21dfc89095f90125004e02984270232004c36584d71836050408c81372392011c411816d0af206f4013804510ee) (ReplayFast.packedGroup 6 0xc0c06e80f1294a3b4477b8e8b035204c409140bf8c52165ca948dc1046e06241df83fd0d92585482a83b50e7600f44668e5f01e2529422680391da23bdc74594cf22e204c414191291c7102f631485972a5200fc11b8ff903120efc1fe86c906061484004842b2c2a0ed439d803d119a397c06e80f10ce23b4477b8685200102ae314803f014e196c36485ef01560024b0a83c10e760c841ad89671975029e2cb8629077e1b242648c7f014e02ae20c9008814f0024b0a92b50e76397c83940a3a58a2a740759068812f37c40e94093a2aa154a043d487151d020e1a68c2e8103020412482551f5102067bf8fe280fb0e9c1d785fc80eb1b1c9f640638a8a028a030c67b240e0b3c543876880b322d40008fcd05563f346e080c505b645fc02c405f84de305a02ec12b0c75016e4a2894900b6017c4a486b3119e252435986b911c60d344a486b512761acc35b805b03c21b54030806300ea0bc40c2805d10aa25642988dcd123901d64a486b311f9018e4a486b309fe23f2030c94911ce13fc004405fa70e21fa02ec88d12d2081403e405b903e1fd402d805d129225544b180d900bd017640f87a31192226c031805d06aa219c0f984611221017e2cd88f680b702044a48037126a020c40f8093103a41443d1805b00be196c0308bcd1146233c07d88a7127e285cb0b88af140a01d41da88aa80c3017c0308083103e024c1a680870242007c4a0408790ca217402d808680d309bc49f80ba80bf020c40f80930ef6025c02f40619292207c04988250fe216242cc859711b60dac49d80690d86221202fc05f00c22f3445188cf1bda4a3c4534097869a25046f6812081271fd403180610c86253a041c81f01061fd403080630c8622841a988ce8107020c9e28898810722541a98949006e207c46188a310de16643e687651292017c03181a30106196c0fe8651002e260c22288b3251a22da040c81f0fea02049488097010201cc1a681031291020640f8093010201cc088809789fe2502040c7cd1292016c02f806300c2086c040893b119e0d341a988fd11420bc4970836f04d624ac822891d06aa4a344368f7d125d024e461834d11e613fc4a9808112b1020e02e8061052502064a4806300c23b54093407da7124b2c948407580c6017422f40698cc219744b44053ab1a02aa027c4491a2241d415040459c8a09bc4ba403b85060d4c01d40259cf63b040988da6804701a403580a7015258a2010c04f0425007601186c7003a00840cd807f001e432c26584ef032e4e540bc804700ea00941dd85970966267c4248389008a16b41d28fed13b626c2022c59709e2005c14c85bb1d92142c96b803906d6370474584b71dee4c5c7684025803a00840cb81d1001e008c363819b00fe0f1c0c0839f2326452c31a84f88047432c023832d003a00840cd807f001e432c0cb8047004612cc3199525072208f445a8ad1131a2b741d240238042003c00e819b00fe0f1c1cf80230966473c02240238042003c00e819b00fe05ec6468197008e0e3c25980230afe18cc4cd8c788047003c010801d033601fc2598197071e0e440bd8c8d008e0a6432b8653135a0b342dd80828043432c0238021065a01f2010c04709da0084029810b02b600943638023294e3a4c5cb407d80fa014c023800f09da0084085815b191a020402384ed0042014c0128f39041a266a040cb790b9a37cc315903880fb014c023800f219613b4010810b006e01f40e2800f008e1b1c88b80231dce0bec0fb85ae80fb011c2768021004a0f0c5048f388047011c26586c7222e008c17d4053804213b4007804700a60edca5383bb073e1b1c5bc862b09661012029c04709da0084012801d1dde132c08590cb001e00b4029851b21a24d8c7e78ee71fe6442ca928017053e064c2d6832d070e3ff47dd8fed066202f2029c6c7003a042c02384ed00420094016800f00fa07445c2805280fb0074085804709da0084012802d00fa347c9d8807f21ea030a03ec6c70996042c02384ed00420094016800f010241b428b807c81030074085804709da0084012802d1dde003c845907900fb52cc029ce4f241d009626580a5218a220c36392928043132c276810b003a003c0238eef164e008484d803506e654ec7d94021899600941db83bb073e146c35386c7035e18ac28e848900a5007601081910216019c02384cb003a1b1c430884900fa0bec0f6810480fb019c36390a309da0fc200ec07500420634865800f09da01f4040862b003a48ac4dc8093259e0e7c2c094b3078d024e28e81c10809020601084ed00ce003c7278f3880fb008403a818d0322011c04b839280eb432c023832c80a7101403a40218996014c1cf83bb076e00a400784ef2196011c0108fdd232606f477381670b0602d49e3817c804301f40078053076e12cc86583bb0056011c315801d00ea02040c782a505c600841c582390c622b72040c4b310fa26fc010407d80a60eec4bd407598be31943008c830c0616b41108cf480a7003c26584ef2196011c033805300ea01f41e384b30102083450285bb0b7203bc19688491b0208f4041ca3108390206152829f031e4a2c7a1407da196003c02383c7065a12cc1c88387033a501414d8121137e005c7f680bf13d901d65ec839100fe07cc0fc405380ce058c029807f17b244341c880c280a7)))) (q (q (ReplayFast.packedGroup 6 0x423c85191bd05f500360d088d880030efc2fb8677000210ac9ac88b520b6054c07140018bee001c94d86471d921fbc33b810b1a22108c33c83c10a8a04b402d85650002003446a814a801b5854074834b022a059c54540019aaa22d400083870722273c4f5800d056e09346df8dbb1ade349423a81b302fd016e0038ec92536191c3f783c10a8a04b42fb8d11084619e433b83fd0b7e18dc2af8585011e38cc0cf809703a60a0c4e7805b13d600040658d531ac6368c6b7917b1a49032e1268e390196206202dc0010ffe3edc7dd8da31f72388c15b8473005e016a085d16d0ac503e606884b3242228c2043c60b01a101061b487830081020e043810f19be03e408580d90105042e0438cdf021e00dc0f08ce10d664a1c67140f9978a021e08c808719be043c67080f902362bcc06c810a823700dc023881f0fca07849c4846d0b0d04660398cdf021e33843599140821f335c0878b6319ae043c1a9812e821f01cc1a680f903e6323c66f8ce1021e0dac8ab881d20a220943788cdd01f207cc00b820d0d6624b466d801525a638441ad80ad01a1043e07c801f0239042e550834d157d04268ab881d20a2209437886b325a606545bf86bf06ce0d9403341058cf2194a081c1d11f3d03fe0f5950702e103eeb0a8e471b4103e606b8a68819f169c013827705ee033c02890a481e31acc368881f0f6e01cc0388fbf098627441aa8a6b03ae08c45ec40eb97e233b206ec2692a1e0a82034c023003e01a2069c02300d10136026807281a318e4039907101a2319c1a6812101b204ea068c0d101ba293c63380d101ba28fc069803725c20974023881f0fea1a5c63240d198ce034c01b8047103e1f941b58ba318fa03449c440dd98ce034c01b8047103e1f941b5877318ce1acc0698037008e2f341a6835318322d4cb0282f118b608b462b801d030a314c7df89b881a7318c069907081af0d5403940d3823a31a463380d318be31940f98017041a07f4568817906d6455c7cd865f066a207c41282d105b228cc42387710f9a1fd4378939706b615ac5bf90df1a2611d45d0801d18a201cc4828c4f18c23164a34906717660ba4a54830081a7294459f40d1840a2b42048d16f0121033e17b8ee2819314b4038405380a64ad2063c11715fe263407c89868153484403a40a5814a02a42c240c586aa2d0a060cce119fa33dc0428ca0817f011c8f740bd92da2e0a053c3bb12dd022e10e8072810302fc2cb82f1245e0f840454041819a11d402040038102000a04cc1a5055a034c3a1804880df02642cb86c905e21abc03780a7245e02ae05f9044814f051404c406f8d920264045806f0315022e3648597013248bc17880bf1cbe029c0458073017a02aa05fc20d0bc102f62a181f3017a0d5453140bd8afa07cc37980bd017e401c74f832b113902f60f980bd017f0d540da40bd8d6e0bc43578047103a414436e835b068a03c443c40ab8d920264178808b2499029e00484ff013301cc045804d869a0132045c08b000e01cc364811100df0bc427f836f00dd022e0398047103e0d343db83c10116002404c922f11d242d447240998c52165c1da8073069a44041a580f123860482045c99900e60d341df96150116048203bc7bd169d01be6c293f0808f078436a9157008e32ec0d681e122ae1adc02389290daa00245e0835316c201bc8a6835505da299a037c04703c2455c19c86d4808f01dc02381e122ae01ba03bc0770656078436a8521035a1ad43589157295e33dc1f693911af2173c26984d5073a25dc6a08235212101de0f086d522ae01da037c03b16dd016e02d85c480cf016c3f4406580b63ba2024c05b0131010e02d91348083016c38c403d80b61b92003c629008206246bb820f0d9200f40f08d770032072431480410992165c1da90ad125606248f68323294a0efc72f94a100ce010c07885bf00920dec1a48c6f20b20a642eb8fcb1b7e3fdc0038ffe80930ed401e8019215a1b242cb86290082062472f81e103921324a94823723da0c8ca5283bf2942019c0218f99078215140a581d7106d010e1e0862920aa48842a2814b03b62592020c6c91aee0ed401e801903c2165c20c8067140a062c1a7403d80de18a4020803f1ff200f402483bf07fa16fc6e0804309160f0408d8e0d200256943c98703014e0194492891b1c72149c68c40a78c5201047fc83fd0b7e00f4021848b00de0efc70690012b4a1e3c84c83b50b2e37040c486c9119a031488040438b2e18a4020952900de3fe40c4803d008610aa037c0410c5202fc94d404180b600f431485970d9216fc18183e707da17bc0008ca3008201bcb0a929b0782105c502910122de40146e080d7299e3ef4063855b0ac20ac469f900d232e3bda037c4190c5200f42f783c107da0fac804806f116a498a037c76f0d0100f602486290b2e1b242fa84c918fe08dc03783e70b2e18a42fa83bf2c2a4ad401e8e5d20e501be1df910b0832165c314895f119a019ea5283f902a22762024c0490fa2029a024c0ab0b2e266431481892a523fe405e9009017e010e3148dc1084640140219001092229ea021c0c708e618a401f804307fa16fcad283970f161e3c899879b0e0e426403782f10e761efc18d80671f7a3fc40248ef680df0f0431485970d9224ac06288cd10f201942a68e39086a3a0c03780c0818b) (q (ReplayFast.packedGroup 6 0xbc06883bb0b7612cc000836b007e0174290852900121014039910b00c601a42068dd500ca2d6c1bf834d13160482032c4711b3e04b46d880cd05564aec1c18143061235740328d7a80d316ec1b58ddb00d23e92031c80b00c501a61b585bb25760e341c181431fbe406476e85fb1e5d017601f8025005e013c2dd800106d612cc06886d5104a1e5402e841320620f3c0a4838d0706100476e8fdf012a018c6ed85fb1f49018e748958f04722574107405d81a201cc1aa925714e100fe012802f009e16ec000836b096603445188dc1200a442c20690090a7a36b4951802720190006017804f000200947594001ac2a16ec1dd85b9214601748b7920500723c6c1a180750a9a0e0c000803e804f031473b4025805e013c028806300f2009c03d85bb09660344012802900d100962dd800d004901ee4f9925c80d358541dd8c1d208a00b42cc950700d2401445a8adc80d3052463593dd173e0a6401c4027805e013c03c83bb00a2018c2cc802703d607b401c88c7219601a203cc02f00c6014402780d100f212cc2dd820f03d607b419694cf1e3628c49678e6f24a501e601780632c2a013c106801d0a923ce2031c04f005e0dac031801d001201e419685490b76402203cc02f009e018c00e820d03ae04349b983bb225e28149ee8f3100d30274366406380e61f04068836b00a2073c35c834d0da20d4c41286f101ce01dc5a08e11169101461e1802e809f01440178017009e07cc31e405b80b62a9a028c051010600bc4c1928301a201c402dc52d1d0a20e2028c02f0b32260c94d8017009e07cc94180d101b611140288f4d03ee016c25f84d3281a1b4440f8aa70f6e288a02dd4350ba61462027c02f01a2016c75992830b32260c00b83b92c2a24fc0678a2510e214b41ea91570376207c6f487b7009d016e0178017078600bc06880710a5a4a0c516805b0daa207c3db9163010646c485a84e1097e035c017859714c61b1c7548eb280b700bc9418633181616f42c4805b179a1b44412881d0fe21dd41aa8a8114722a0c5018a7d0d86430c36b8f9280b7302c01792830da21f7c01786330dc208f42de86ab0b12302c94180d10da2207c3fa805b0192018403182d1053e3d6412e8dfb2b9e2c4a031c7cf1099018657f8bcf06aa1f8451d405ba506302c368881d20a2207c3fa80770d8a286497389ba80a7020c8b18070809f26848b18082805f00bc0398037093d00be017803711a500be01b8cef005e04a44bd83c6806320e4041402f81a205e4141807f006204b40eb961d0192185c31a802f071a0e0c05988d72b1e0c12017cdc11c723c84017882107a100c601b90530c2e18d487e854b003a1522014c6270c422bfa012ce910481001e04180010b320094329929b00c20ed40f5802915a64cec003865108920f04b0a839320b6013c2af81b91c6643341208053267202dc777803080a74a6c2cc89e90ca5013e2cc86510892194c94d83b503d62b4c99d839320b6585472e922d00f61f4c0278951041d013e2cc865325364cec1e08c6d0063076c04b4029ac2a018494d8599004a194c0f588cd1cba194422483c1076a001c163805b26720e248f18029245a01ec8b4928b0296391c2a28053006100a60df804f0051016e94d8599004a194c034916e809f391c2c2403fac1a0582012c0250b32481cb06807900ea0582012d21900c20f041da80070b324a6c1b68025083259d424a84d3102a41d440688b5131600fc2b289e7009e541c02d811324b2054a02dc3f902a2263201fc3b52cea00fc20c8599253658544658513119a529402d83f913190096030800700c6009403cc449092e159a012c599076a426c94d836d243241d440684b9072600940eb80bb0d8900961e0929b2c2a166421588b50a8a2bfc4c692d70a0e143446694a5004a0e94346888080c701d4030800700c501d694d96150d4a1ab426d856107de533a031d29b0b320db490c83b52c2a0584224864d2b721a0c83a8c710972279c05880dd07264964a83816f03ae22d44408aff131a009434683a480c3001c2598599191a031a014d61500c206fc8748951016d001e2cc929b2c2a11143c6805103d639748c192b280031664b0a80830002001ca928e5d00520ee400584450f1a014400892b31212023c006807522d900a600380cb2c2a1664a928e5d2536035401490b300c601e42b18565089242744e94079a43a36b456a801d0145018e00396152a4a397406a80291212003485985f71d9201d433b84b300c603442c280791c15018eb0a80072a4a397406a90b30052242400693ed0ac615948b4901d02d2480c7ee81db00c50356068802d073e46d2065c7570255001e2cc882701aa001c1dd83a3001a533c8d4951124a612cc063ca3101a1018e0a58fdc800f166494d80d5258e1c7495a92210ac615a491b86771d960d0436381748003001c1da83c101064a6cb0a800d08ba00041f58419082e018c0f58e5d005a023c6f580c7245a05d499d88b515fe498c34440c782da03a40b2933b02a2025e45a80c6811f193492980ef0ad1018e0418007001a000420c83eb08ba0ed41e083fd1e3619e42f592210106166494d9615011e0b7c04b86af13a6423c85182fb245a52947198dbd1de6018c3a78f1e812f48842cc86ad01da47dc1fc95d8811f1664b0a81510de607540a9405b8d5e) (ReplayFast.packedGroup 6 0x188c50780070832151409680130d220b4402c4013a81a1b4c41286f10c461a3c0968149028e37dc445824b1162217c00983d3030e11cc04c83831365001e0fe80050c6e00ec003832d025a3ea47e181e50ebe1bf400182d113e60b9c12d8e490172568a00ad40d0da6207c3db8bcf16b20d4c5af40078a9a001c0024009a092283c74340058082001400a804b0239001608e8041001200144c18015238648bc073816300d9001600a80090082001408e92e1238605b44c190c503d60eec0164005800a0054023881f0fea002402083c300c900160418015001204740128005012d009600a800900820bc497080ff13050056004804107820002004c04106d600fc01e8043005207f4039834d06aa04840388009182229c460286d1103e1dc43db8fc701ea03f402789d6801301c4039834d02420d5401d8041007e00f40218015005207f41b5802703e60094004940d0daa1a7c40f80f50f6e018a012c03d0076010401f8043002a01cc1a6835500e2009c0f98121005208340fe836b13fe034406486d5103e1edc01280f500c5009e090836b146e29d4ae6865f103e209451988470f6e1bc41ad8b7f004e034492b803107722aca013cbf3076a2acc013404f83ae4fec04a8082805335dc027401580c22f341a68029002901860048bf31ecd00a65e6835506d6303c368881f0f6e1e8c2df806101a2013c0fe80710d3e03d403a802900d101d654081f300c7018c2704069993607cc5374061979a0d541b58c0f0da2207c3db8071077e18a45f98079216a020c53289231511010e5b480770086039c01d87c101ae01a2021c043169d01264ff81e908b9010e3e08041002a0dac32f803b0ae200fc1a6938b164100f601e804100e60d3400a403d80ea010403081f3002e07f41b580bf103e1dc4038803f007601245e6803d1f8e300a01ec03f00e2010403a806103e6005c0fe803b009233e401f8071008201d41b580bf00c207cc00b81fd007601245e68cf118160bf440f80f500c6204c2c9859101ee040441286f11936300c67e893d1e824f6c06f803d06ce0d94066849d008501261b580bf104a1fc4024808080c712fc261808323624fec0eb8062810333cc70a8d5b1809012605f881d20a22094378881f0f9a1dc403987cf0d221a3c16c82d500920cd49388c08809305e41978c0b126e33dc64c8c0127fe4b4c24e8fc70ad606cc07b8d130092020c39b8159176501861b580bf104a1fc401f803b0e1a0184045833524e202f203ac03f0076039c60589bb1432286c0478335220500fe020809d009600fc038404b80ea051201fc09d25c20bc47d9809b00824dac051804b007e1a8c21e404b84ba09d408b8047103e07f40f5808100963962040c36b02ee045c33d80090a8a00947518bc10102289a051d2e126d60dbc195831e807f00fc094409d9d66026e020811d008e207c3fa80e72c0a0bc497091c31f6607cc03a808304d6058c72c8065012f0bc4023881d20a2207c3fa822d19962cb46664095907201e4068408f8cba283a040c355084901e65f9800922c501d6028808080db0eec5024069942a15c453740418082019e01b88d280830dac01d803700ce1acc8ab8825103a1bc48288069060601b41979605010601d44988ceb27fe06545bf92d30ade0b540204075806e33a2036c06900e60d340724069806e288401b8ce906d6019c8ab881d20a201a404186b3006e33acab492d30ad60d6c4a195f080d30dac0339157103a414441286f1103e1fd4359803719d655a40ca8b7f0cbe4b4c2b582d109360d6caf88f650396325c28a916480cf00dc677404d82ce481201fc8b90b7900ee971887b0076011c40e9051104a1bc40f08b030d6600fc57e804d05062bfc9ff92d3032a2dfc0d982ad00cd013601d8073147a044201fc079007701cc01b834d15f204841aa835315222bfc4fe801f10f62ad4581836b02122bf201bc03703c2011c40f87e5129a04a401d804d007e034401b8047103e1edc0f085ab019201d40349605010620e4036407586de0bc46e785430c6a04fa01dc03b009a00dc917807500e6011c40f87e503c21dcc3bc955703fa356480a826b00f70edc4b7407581b20136026803f807e036403a403f807e01cc01b8047103e1f940f087730ef2356203aceb3007f01d401d8fd700760ef40398037008e207c1a6807503c203d4083855d03fa081476693811ebe0e1c55e82f1007d01d61de8073006e011c40f81e1007601d408e807b01ea15740fe8ecd13de0e445c2407b877a4e6c03f8bd903360e440af816300fe235c061809a80eb0ef4034c073006e078401d8069060e22741a680af12f20364090406980e600dc023881f03c2157410292c0807700dc023881d20a2207c3fa87e503c20c0c01d807500f616349c492150d66197ca38869725a6522c2b581b303ce10b437684bf0a9e01a203dc03703c2011c40f87e50b6a00dc103807989fe047203ac03b006e011c40f87e503c2080c9c48b7309fe166c5a540698ac6020a032d2130181018e0b392af292201740448eef050a36da02ec16704de0d1ca4d8659215d014691782f1015624aa01fc07f02060d0c27381cb013500a62508839216e4a049ae8d7e804b129434f400181a200a40288001004a01cc1aa8a71009e0cb4259802f01a20d5492b80e0800300bc1e18025009e))) (q (q (ReplayFast.packedGroup 6 0x44a005c26f00fe235c1c3803c800f001c001c04300060224777800b014a0044247804b008200fc01a40118006010c0448eef001602940d786ad05f20bdc834804a8017011c0248876800f007c00281f3000e15ac523800b0052005c218800924ee00b45f9922f0071002e0f9801f000a002c21880168017001c523801d003e07cc2b58005002e01c492487a725e9001e00f800503e6001c00e800b003200441e084b30052016c00b8431204e015c0298021016a00ac11c807c8043124402b4011800e07cc00f802d004e19ec1e0801080334b84028802e8017001c00e86a71f66002c36681ab014d002e3538fb3029e029a003c1f3003e001400586a70d623ecc00c8033000e2fcc0a78025002e02b4004843106b6008404986dc800f00140168027000d00ce0d5803a803300a4002805f0d8e00b4013867b0021002e0f9801916ea07cc00c800b005a00cc17892bd125500ce0f98019005212cc005802d003e00140bc804d025a075c02a906900b2214c00b8431009e3d8c8138f2b1ba6069c019824f23b5016692692110b763b2200cc00b005a07cc00f80051aee0ed4314820d00a6005c2188019205a00ec5f9805a80770dbc91780ac803335dc8f6801902c6470a005c5bf00164b84017d36b27e9004625980290b7e18cc02c90348017007c2df8027000a07cc003c017005e002c00887ed000d00be01d8070803318a42cb801923da02b401790e70591017e00b802508624bd43d087cb00b6154a027c5ff25ea1ea440786930019013619687b50a96400a001c043009a000c027806b075a00d2026c04300990176000820500e50166043805915fd016e010800880b3184c06840578a9a1142029c54d08a5013e2b28082809b159c041404b8ad2020a024c5790105011e2bd80828087059c041404189b2020a01fc4db010500f6a1184e68077163c35d80850862130c3fb932b1e4e43da01cc1c917e500de0468ff50b3e0d6c778802c8063130c968402f85f2066200ac355002900060008cec805b000467a4029800216b2013c001105500960008ca48043000499a401b8002334200bc001193d00560008a7280270004580401180022c7a007c00116d900360008cfe8017000468b40098002340a003c001182500160008cfa80073bec0414001823a001c00083bf0012001400380011332000c00f9615294609dca8388cc8013001400380011332000c00f804c80030004005800926da505483a821700060014094867d070e1d72004c00100060024006862d0016001c002803b042e21d40118b0f0706015a006d58f047a0b2c9bb400b800a09bc0018179000200ec582862d0046017405f88250eb215fc00588d70041002e0fe826f050618dc16882e30536095c12d801b06fe44647de400989fe0012003c005000e13fc017400780060004002801f000e02443dd8f1b059e262a001c06700e60014955800101a60442000c001006e4f940008037000600bc00288c5023a251c137865b0012002c1de875725e203ac6fe805f044a128a005c005023a251c33c80030252365c000803b118a167c4bd88ad04de251c722800b22ca07b44c580110706176445a400b85ca05ac87a4009800a04742cf808d1c8a00043638009001a362417c827d02510026002811d04de2314004807f11ae0e1c2734009800a04743ab80830b3e000401b8003005e003c067800917ce17fc07884a28013167cac781050471000e00182f1000200dc1cc80050012002c0018001002600dc46982f505e6084c4e38e691d99004e2cf96250d5a0ec4484400980060bcc0008138800700040018008801b1abc722808d002253fa001c0050006167c36486af097e011c000800d023a0046046826f23ed003640e9051103e1f3401b80831bfa154c21692690cb650e46774003800a000c006800b0b3e5894008809f02660472008c00500060034008826f0239004600280110b3e589400592f1016d00462cf9625014202c41348446801b0004004c03727c9000e001800110e9000e002859f21aa3354456811c80030014b0a800100de07240688047103e1f3472384f10d920784181859f0b7e000c94d8463019200241dc801103b21dac48490cd299e45bc0ef8235233e12fc041842d1dc23f0c7d4855905625992004c6c901f2493418a80a88007000c2dd801680070014000806f000607c4b0a889080070014b0a800100de072406880030d92078427f85b100b6020a003d0e31459000e1db80fa8003000c0688001000a00340038009096602a42a1815c8013001401d800301a2189c00080c90daa207c3db8029001204940294009800a585449f81f31d65001e2dd8028800700141e08029009218a41df9615000e0d2cb0b89bd000a5854314800706960efcb0b83c100520124a06800d0da6207c3db80090006196c78d85f7052a0fac20b927f0d11000e002802907820124b0a8629000e0d2c1df9617281a1b4c40f87b7000600265e7834d0432309a001c00500520124a0686d3104a1bc4b0a8629000e0d2c1df9617041a003401d86230d1e1a4416882d9116a000c196812d05a2001401d84190292051c5ce85f71ad2092c45880f31bee217c33c847322a2061c04c89b2800f00141e08029009250342cf8629076a0efc1fe800d007645bc1078f1b007209cc32d80090da620943ac86f1002a) (ReplayFast.packedGroup 2 0xbfc0394013801609bc95b8023068e1aac022400b8026003400480070002186400c800b08da001200cc0070012055402e8073001a000400b8019003a016c00d822b03fe1b64002894b0059006600b861900e21de42da8031106a1f8c00287cb1b9600da008c07f170a066c8f981d70712030c1a282f900f6)) (q (ReplayFast.packedGroup 1 0xe34d8353001e0006001800d0016000403f91f3272e0042000c009000e000400980050cbe005c21893b92916006c3fb801d0fce1ee403885b32a5a) (ReplayFast.packedGroup 0 0xe6005400180010221)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42439 : (runProg 6 (evenMask 217) (s42439,get4 s42439 0) p42439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h64 h66 h68 h75 h84 h90 h96 h98 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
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
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s42439 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,(R Z7757 u28 28),(R u1 Z3 1)⟩,⟨Z875,(R Z4916 u84 84),Z875,Z875⟩,⟨Z1824,(R (R Z5489 u48 48) u112 112),Z1824,Z1824⟩,⟨Z2667,Z6899,Z2667,Z2667⟩⟩,⟨⟨(R Z294 u66 66),(R Z4168 u84 84),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1075,(R Z5051 u120 120),Z1075,Z1075⟩,⟨(R u7 Z1996 7),(R (R Z5706 u120 120) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2875 u120 120) u127 127),Z7124,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z460,Z4474,Z460,Z460⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R (R Z5176 u48 48) u84 84) u112 112) u124 124),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2209,(R (R (R (R Z5851 u48 48) u112 112) u120 120) u127 127),Z2209,Z2209⟩,⟨Z3357,Z7404,Z3357,Z3357⟩⟩,⟨⟨Z657,(R Z4751 u84 84),Z657,Z657⟩,⟨(R u96 Z1638 96),(R (R Z5324 u90 90) u120 120),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6795 u68 68),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3610,Z7586,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,Z7825,(R u65 Z28 65)⟩,⟨Z924,(R Z4938 u90 90),Z924,Z924⟩,⟨Z1852,Z5538,Z1852,Z1852⟩,⟨Z2683,Z6966,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z321 71),(R Z4251 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5080 u84 84) u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2042,(R (R (R Z5737 u48 48) u112 112) u127 127),Z2042,Z2042⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7168,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z506,(R (R Z4596 u48 48) u112 112),Z506,Z506⟩,⟨Z1389,(R Z5193 u90 90),Z1389,Z1389⟩,⟨Z2242,(R Z6718 u68 68),Z2242,Z2242⟩,⟨Z3415,(R Z7451 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4792 u48 48) u90 90) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5361 u90 90) u124 124),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u121 Z2547 121),(R Z6817 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3671,Z7623,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3915,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R (R Z4972 u48 48) u112 112),Z969,Z969⟩,⟨Z1902,Z5573,Z1902,Z1902⟩,⟨(R (R Z2741 u54 54) u61 61),Z7027,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4288 u48 48) u90 90) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5108 u48 48) u84 84) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),(R (R Z5787 u120 120) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),(R (R Z7238 u28 28) u75 75),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z564,(R (R Z4659 u48 48) u112 112),Z564,Z564⟩,⟨Z1490,Z5224,Z1490,Z1490⟩,⟨Z2283,(R Z6743 u68 68),Z2283,Z2283⟩,⟨Z3471,Z7500,Z3471,Z3471⟩⟩,⟨⟨(R Z754 u75 75),(R (R Z4861 u48 48) u112 112),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u98 Z1752 98),(R (R Z5389 u90 90) u127 127),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2616,(R (R Z6846 u28 28) u68 68),Z2616,Z2616⟩,⟨Z3719,Z7668,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4094 u48 48) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R Z5020 u127 127),Z1046,Z1046⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R Z5688 u48 48) u112 112),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨Z2830,Z7076,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z392 1),(R Z4364 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1208 u32 32),(R Z5144 u84 84),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R (R Z2157 u34 34) u46 46) u58 58),(R (R (R Z5822 u48 48) u112 112) u127 127),(R (R (R Z2157 u34 34) u46 46) u58 58),(R (R (R Z2157 u34 34) u46 46) u58 58)⟩,⟨Z3318,(R Z7288 u75 75),Z3318,Z3318⟩⟩,⟨⟨Z629,(R Z4704 u124 124),Z629,Z629⟩,⟨Z1568,(R Z5284 u127 127),Z1568,Z1568⟩,⟨Z2339,(R Z6766 u68 68),Z2339,Z2339⟩,⟨Z3522,Z7548,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z814 1),(R Z4895 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R (R Z5410 u90 90) u124 124),Z1790,Z1790⟩,⟨Z2648,(R Z6880 u68 68),Z2648,Z2648⟩,⟨Z3763,Z7727,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3828,(R Z7764 u28 28),(R u1 Z7 1)⟩,⟨Z885,(R (R Z4920 u84 84) u127 127),Z885,Z885⟩,⟨Z1828,(R (R (R Z5493 u48 48) u112 112) u127 127),Z1828,Z1828⟩,⟨Z2671,Z6925,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4180 u84 84) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,(R (R Z5057 u84 84) u90 90),Z1079,Z1079⟩,⟨(R u71 Z2012 71),(R Z5714 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2885,(R Z7133 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z470,(R (R Z4488 u48 48) u112 112),Z470,Z470⟩,⟨Z1358,(R (R Z5181 u84 84) u124 124),Z1358,Z1358⟩,⟨Z2217,(R (R Z5860 u120 120) u124 124),Z2217,Z2217⟩,⟨Z3375,(R Z7413 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u30 Z666 30),(R Z4758 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R (R Z5333 u48 48) u90 90) u112 112),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2507,(R Z6804 u68 68),Z2507,Z2507⟩,⟨Z3642,(R Z7592 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,Z7835,(R u65 Z32 65)⟩,⟨Z938,(R (R (R Z4945 u48 48) u90 90) u112 112),Z938,Z938⟩,⟨Z1861,(R (R Z5552 u48 48) u112 112),Z1861,Z1861⟩,⟨Z2695,Z6980,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z326 71),(R Z4260 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R (R Z5084 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2053,Z5763,Z2053,Z2053⟩,⟨(R u121 Z2961 121),(R (R Z7192 u28 28) u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z518,(R Z4620 u127 127),Z518,Z518⟩,⟨(R Z1393 u75 75),(R Z5199 u90 90),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2250,(R Z6726 u68 68),Z2250,Z2250⟩,⟨Z3425,Z7472,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4796 u90 90) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R (R (R Z5366 u48 48) u90 90) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2556,(R Z6830 u68 68),Z2556,Z2556⟩,⟨Z3677,Z7628,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z155,(R Z3988 u90 90),Z155,Z155⟩,⟨Z976,(R Z4977 u124 124),Z976,Z976⟩,⟨Z1911,(R Z5581 u120 120),Z1911,Z1911⟩,⟨Z2757,Z7032,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4303 u90 90) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R (R Z5112 u84 84) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),(R (R Z5796 u48 48) u112 112),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3059 121),(R (R Z7250 u28 28) u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z591,(R (R (R Z4667 u48 48) u112 112) u124 124),Z591,Z591⟩,⟨(R (R Z1498 u94 94) u125 125),Z5231,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6747 u68 68),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3491,Z7515,Z3491,Z3491⟩⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R Z4866 u124 124),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R u98 (R Z1762 u66 66) 98),(R (R (R Z5397 u48 48) u90 90) u112 112),(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨Z2629,(R Z6854 u68 68),Z2629,Z2629⟩,⟨Z3729,(R Z7693 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4112 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1053,(R (R Z5029 u48 48) u112 112),Z1053,Z1053⟩,⟨(R u98 Z1957 98),(R (R (R Z5692 u48 48) u112 112) u127 127),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2838,Z7090,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z418 65),Z4388,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R (R Z5154 u84 84) u120 120),Z1235,Z1235⟩,⟨(R u98 Z2164 98),(R (R Z5839 u48 48) u112 112),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3323,Z7303,Z3323,Z3323⟩⟩,⟨⟨Z638,(R Z4719 u127 127),Z638,Z638⟩,⟨(R Z1574 u32 32),(R (R Z5294 u48 48) u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6779 u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3546,Z7559,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4901 u120 120) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1796,(R (R (R Z5417 u90 90) u124 124) u127 127),Z1796,Z1796⟩,⟨Z2655,Z6886,Z2655,Z2655⟩,⟨Z3780,Z7732,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,Z7776,(R u1 Z15 1)⟩,⟨(R (R Z913 u66 66) u84 84),Z4927,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1838,(R (R Z5507 u120 120) u127 127),Z1838,Z1838⟩,⟨Z2675,Z6940,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z312 7),Z4200,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u30 Z1090 30),(R (R (R Z5066 u48 48) u84 84) u112 112),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2019 71),Z5728,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7152,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z488 u66 66),(R Z4543 u120 120),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R Z1365 u28 28),(R (R Z5185 u84 84) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2226,(R (R Z5868 u124 124) u127 127),Z2226,Z2226⟩,⟨Z3382,Z7427,Z3382,Z3382⟩⟩,⟨⟨Z683,(R Z4764 u84 84),Z683,Z683⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5337 u90 90) u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u57 Z2521 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3649,(R Z7596 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,Z7844,(R u1 Z37 1)⟩,⟨Z943,(R (R Z4949 u90 90) u120 120),Z943,Z943⟩,⟨Z1879,(R Z5564 u124 124),Z1879,Z1879⟩,⟨(R (R Z2716 u84 84) u124 124),Z6990,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4272 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z5092 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2069,(R (R Z5770 u48 48) u112 112),Z2069,Z2069⟩,⟨Z3018,(R Z7200 u75 75),Z3018,Z3018⟩⟩,⟨⟨Z548,(R (R Z4649 u48 48) u112 112),Z548,Z548⟩,⟨(R u30 Z1449 30),(R (R Z5205 u90 90) u120 120),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2258,(R Z6733 u68 68),Z2258,Z2258⟩,⟨Z3441,Z7483,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),(R Z4811 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1739 98),(R Z5377 u90 90),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R (R Z2584 u34 34) u58 58),(R Z6837 u68 68),(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,⟨Z3692,Z7636,Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4024 u48 48) u112 112),Z162,Z162⟩,⟨Z983,Z4998,Z983,Z983⟩,⟨Z1921,(R (R Z5665 u48 48) u112 112),Z1921,Z1921⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7048 u75 75),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4325,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R (R (R Z5131 u48 48) u84 84) u112 112),Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R (R (R Z5800 u48 48) u112 112) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7255 u28 28) u75 75),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z596 u68 68) u75 75),Z4676,(R (R Z596 u68 68) u75 75),(R (R Z596 u68 68) u75 75)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5251 u48 48) u112 112),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2310,(R (R Z6753 u68 68) u75 75),Z2310,Z2310⟩,⟨Z3501,Z7520,Z3501,Z3501⟩⟩,⟨⟨(R u96 Z787 96),(R (R Z4883 u48 48) u112 112),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1767,(R (R (R (R Z5401 u48 48) u90 90) u112 112) u124 124),Z1767,Z1767⟩,⟨Z2635,(R Z6867 u68 68),Z2635,Z2635⟩,⟨Z3738,Z7703,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4128 u84 84) u90 90),Z268,Z268⟩,⟨Z1060,(R (R (R Z5039 u48 48) u112 112) u120 120),Z1060,Z1060⟩,⟨(R u7 Z1981 7),(R Z5697 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2849,(R Z7097 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4396 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),(R (R (R Z5165 u48 48) u84 84) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,(R (R Z5843 u48 48) u112 112),Z2189,Z2189⟩,⟨Z3335,(R Z7355 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z647,Z4739,Z647,Z647⟩,⟨(R u96 Z1581 96),(R Z5300 u120 120),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2418,(R Z6786 u68 68),Z2418,Z2418⟩,⟨Z3564,Z7566,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4905 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1808,(R Z5451 u120 120),Z1808,Z1808⟩,⟨Z2659,Z6890,Z2659,Z2659⟩,⟨Z3789,(R Z7739 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3840,Z7789,(R u65 Z24 65)⟩,⟨Z917,Z4933,Z917,Z917⟩,⟨(R u98 Z1846 98),Z5528,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2679,Z6955,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z317 7),Z4239,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1108,(R (R Z5071 u84 84) u124 124),Z1108,Z1108⟩,⟨Z2024,(R (R Z5733 u48 48) u112 112),Z2024,Z2024⟩,⟨(R u57 Z2941 57),Z7158,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z496,(R (R Z4564 u48 48) u112 112),Z496,Z496⟩,⟨Z1376,(R (R Z5189 u84 84) u127 127),Z1376,Z1376⟩,⟨(R Z2238 u75 75),(R Z6713 u68 68),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3388,Z7442,Z3388,Z3388⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4774,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u1 Z1674 1),(R Z5355 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2538 121),(R Z6813 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3661,Z7613,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,Z7851,(R u1 Z43 1)⟩,⟨(R Z964 u84 84),Z4962,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1895,(R (R (R Z5569 u48 48) u112 112) u120 120),Z1895,Z1895⟩,⟨Z2731,(R Z6999 u28 28),Z2731,Z2731⟩⟩,⟨⟨Z334,(R Z4284 u90 90),Z334,Z334⟩,⟨(R u7 Z1148 7),(R Z5103 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5780 u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z3022 57),(R (R Z7217 u28 28) u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z555,(R (R Z4654 u48 48) u112 112),Z555,Z555⟩,⟨(R Z1473 u61 61),(R (R Z5215 u48 48) u112 112),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2268 u48 48),(R (R Z6738 u28 28) u68 68),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3447,Z7494,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4842 u48 48) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1744 98),(R (R Z5381 u90 90) u127 127),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u98 Z2596 98),(R (R Z6842 u28 28) u68 68),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3710,(R Z7645 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z166,Z4056,Z166,Z166⟩,⟨(R Z994 u28 28),Z5016,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1928,(R (R Z5680 u48 48) u112 112),Z1928,Z1928⟩,⟨(R Z2771 u125 125),Z7062,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4352,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1201,(R (R Z5136 u84 84) u124 124),Z1201,Z1201⟩,⟨(R u121 Z2126 121),(R (R Z5818 u48 48) u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7283 u75 75),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z620,(R Z4691 u127 127),Z620,Z620⟩,⟨(R (R u30 Z1521 30) u32 32),(R Z5274 u120 120),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6760 u68 68) u75 75),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3512,(R Z7526 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u96 Z798 96),(R (R (R Z4887 u48 48) u112 112) u124 124),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1773,(R (R Z5406 u90 90) u124 124),Z1773,Z1773⟩,⟨Z2644,(R Z6875 u68 68),Z2644,Z2644⟩,⟨Z3753,Z7716,Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z287,(R Z4154 u84 84),Z287,Z287⟩,⟨Z1070,(R Z5045 u124 124),Z1070,Z1070⟩,⟨(R u7 Z1990 7),(R Z5701 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2864,Z7114,Z2864,Z2864⟩⟩,⟨⟨Z452,(R Z4412 u120 120),Z452,Z452⟩,⟨(R u121 Z1280 121),(R (R (R Z5172 u48 48) u84 84) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2202,(R (R (R Z5847 u48 48) u112 112) u120 120),Z2202,Z2202⟩,⟨Z3351,Z7377,Z3351,Z3351⟩⟩,⟨⟨Z652,Z4747,Z652,Z652⟩,⟨Z1590,(R Z5315 u90 90),Z1590,Z1590⟩,⟨Z2438,(R Z6790 u68 68),Z2438,Z2438⟩,⟨Z3579,Z7579,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z856 65),(R Z4911 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1816,(R (R Z5474 u48 48) u112 112),Z1816,Z1816⟩,⟨Z2663,Z6895,Z2663,Z2663⟩,⟨Z3806,(R Z7752 u28 28),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,(R Z7759 u28 28),(R u1 Z4 1)⟩,⟨Z877,(R Z4917 u84 84),Z877,Z877⟩,⟨Z1825,(R (R Z5490 u48 48) u112 112),Z1825,Z1825⟩,⟨Z2668,Z6900,Z2668,Z2668⟩⟩,⟨⟨(R Z295 u66 66),(R Z4172 u84 84),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1076,(R Z5053 u127 127),Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R (R Z5707 u124 124) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7126,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z461,Z4478,Z461,Z461⟩,⟨Z1341,(R (R (R (R Z5177 u48 48) u84 84) u112 112) u127 127),Z1341,Z1341⟩,⟨Z2210,(R (R (R (R Z5852 u48 48) u112 112) u124 124) u127 127),Z2210,Z2210⟩,⟨Z3359,Z7406,Z3359,Z3359⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z4752 u84 84) u90 90),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5326 u90 90) u127 127),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R (R Z2451 u112 112) u127 127),(R (R Z6796 u28 28) u68 68),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3611,(R Z7588 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,Z7827,(R u65 Z29 65)⟩,⟨Z926,(R Z4940 u90 90),Z926,Z926⟩,⟨(R u98 Z1855 98),(R Z5540 u124 124),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2684,(R Z6972 u28 28),Z2684,Z2684⟩⟩,⟨⟨(R u71 Z322 71),(R Z4255 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R (R Z5081 u48 48) u84 84) u90 90) u112 112),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2046,(R (R Z5754 u48 48) u112 112),Z2046,Z2046⟩,⟨(R u121 Z2955 121),Z7169,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z514,Z4608,Z514,Z514⟩,⟨(R Z1390 u75 75),(R Z5194 u90 90),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2244,(R Z6720 u68 68),Z2244,Z2244⟩,⟨Z3418,Z7454,Z3418,Z3418⟩⟩,⟨⟨(R u7 Z710 7),(R Z4793 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5362 u90 90) u127 127),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u121 Z2548 121),(R (R Z6819 u28 28) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3672,Z7624,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3931,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,Z4973,Z971,Z971⟩,⟨Z1903,(R Z5574 u120 120),Z1903,Z1903⟩,⟨(R (R Z2743 u54 54) u61 61),Z7028,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4291 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R Z5109 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),(R (R Z5789 u48 48) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),(R Z7241 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z584,(R (R (R Z4662 u48 48) u112 112) u120 120),Z584,Z584⟩,⟨(R (R Z1495 u94 94) u125 125),Z5225,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z6744 u68 68),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3472,Z7508,Z3472,Z3472⟩⟩,⟨⟨Z758,Z4863,Z758,Z758⟩,⟨(R u98 Z1755 98),(R (R (R Z5390 u48 48) u90 90) u112 112),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2619,(R Z6849 u68 68),Z2619,Z2619⟩,⟨Z3722,Z7683,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4100,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1047,(R (R Z5022 u48 48) u112 112),Z1047,Z1047⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R Z5689 u48 48) u112 112),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨Z2832,Z7078,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z398 1),(R Z4367 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1210 96),(R (R Z5146 u84 84) u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5832 u120 120),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3319,(R Z7289 u75 75),Z3319,Z3319⟩⟩,⟨⟨Z631,(R Z4711 u120 120),Z631,Z631⟩,⟨Z1569,(R (R Z5285 u48 48) u112 112),Z1569,Z1569⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z6769 u28 28) u68 68),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3524,Z7552,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z817 1),(R Z4897 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,(R (R Z5411 u90 90) u127 127),Z1791,Z1791⟩,⟨Z2649,(R Z6883 u68 68),Z2649,Z2649⟩,⟨Z3775,Z7728,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R Z7765 u28 28),(R u1 Z12 1)⟩,⟨Z887,(R Z4921 u90 90),Z887,Z887⟩,⟨Z1835,(R Z5502 u127 127),Z1835,Z1835⟩,⟨Z2672,Z6926,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4184 u84 84) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,(R Z5059 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R Z5716 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2888,(R Z7135 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z473,(R Z4504 u120 120),Z473,Z473⟩,⟨Z1361,(R (R Z5182 u84 84) u127 127),Z1361,Z1361⟩,⟨Z2220,(R (R Z5861 u120 120) u127 127),Z2220,Z2220⟩,⟨Z3376,Z7416,Z3376,Z3376⟩⟩,⟨⟨(R u30 Z669 30),(R Z4760 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u96 Z1649 96),(R Z5334 u90 90),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 Z2509 57),(R Z6805 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,(R Z7593 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,Z7838,(R u65 Z33 65)⟩,⟨Z940,(R Z4946 u90 90),Z940,Z940⟩,⟨(R Z1869 u68 68),(R Z5556 u120 120),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6982 u28 28),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4267 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5085 u84 84) u90 90) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2054 u48 48),(R Z5765 u120 120),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2962 121),(R Z7195 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z519,(R (R Z4622 u48 48) u112 112),Z519,Z519⟩,⟨(R u96 Z1426 96),(R (R (R Z5201 u48 48) u90 90) u112 112),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2252,(R Z6728 u68 68),Z2252,Z2252⟩,⟨Z3427,Z7474,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4797 u90 90) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R (R Z5370 u90 90) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,(R Z6832 u68 68),Z2560,Z2560⟩,⟨Z3689,Z7629,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z156,Z4002,Z156,Z156⟩,⟨Z977,(R Z4978 u127 127),Z977,Z977⟩,⟨Z1914,(R Z5582 u124 124),Z1914,Z1914⟩,⟨Z2758,(R Z7038 u75 75),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4304 u90 90) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R (R Z5113 u84 84) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2112 121),(R (R Z5797 u48 48) u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3060 121),(R (R Z7252 u28 28) u75 75),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z593 u68 68) u75 75),(R (R (R Z4668 u48 48) u112 112) u124 124),(R (R Z593 u68 68) u75 75),(R (R Z593 u68 68) u75 75)⟩,⟨(R Z1499 u125 125),(R Z5232 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R Z6749 u68 68) u75 75),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3495,Z7517,Z3495,Z3495⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z4867 u127 127),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u98 (R Z1763 u66 66) 98),(R (R (R Z5398 u48 48) u90 90) u112 112),(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨Z2632,(R Z6864 u68 68),Z2632,Z2632⟩,⟨Z3733,(R Z7694 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4116 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,(R (R Z5036 u48 48) u112 112),Z1054,Z1054⟩,⟨(R u98 Z1963 98),Z5693,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2842,Z7091,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4393 u48 48) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R (R Z5155 u84 84) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u98 Z2171 98),(R (R (R Z5840 u48 48) u112 112) u120 120),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3326,(R Z7322 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z641,(R (R Z4728 u120 120) u127 127),Z641,Z641⟩,⟨(R Z1578 u32 32),(R (R (R Z5295 u48 48) u112 112) u120 120),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2401,(R Z6780 u68 68),Z2401,Z2401⟩,⟨Z3547,Z7562,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4902 u120 120) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,Z5419,Z1797,Z1797⟩,⟨Z2656,Z6887,Z2656,Z2656⟩,⟨Z3784,(R Z7734 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,Z7777,(R u1 Z16 1)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),Z4928,(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R Z1839 u34 34),(R (R Z5508 u124 124) u127 127),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2676,Z6941,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4226 u48 48) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1099 u54 54),(R Z5067 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2021 71),(R Z5729 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7153,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R (R Z4561 u48 48) u112 112),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨Z1368,(R (R Z5186 u84 84) u127 127),Z1368,Z1368⟩,⟨Z2232,(R (R Z5869 u120 120) u124 124),Z2232,Z2232⟩,⟨Z3384,(R Z7434 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z689,(R (R Z4765 u84 84) u120 120),Z689,Z689⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5338 u90 90) u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u57 Z2522 57),(R Z6809 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3651,Z7598,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,Z7845,(R u1 Z38 1)⟩,⟨Z954,(R (R Z4950 u90 90) u124 124),Z954,Z954⟩,⟨Z1883,(R (R Z5566 u48 48) u112 112),Z1883,Z1883⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z6994 u28 28),(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4275 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R Z5093 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R (R Z5771 u48 48) u112 112) u120 120),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z3019 57),(R Z7210 u75 75),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z550,(R (R Z4650 u48 48) u112 112),Z550,Z550⟩,⟨(R u30 Z1450 30),(R (R Z5206 u90 90) u124 124),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2262,(R Z6734 u68 68),Z2262,Z2262⟩,⟨Z3443,Z7484,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),Z4818,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 Z1740 98),(R Z5378 u90 90),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z6838 u68 68),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,⟨Z3696,Z7639,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z163,(R Z4042 u124 124),Z163,Z163⟩,⟨Z986,(R Z4999 u120 120),Z986,Z986⟩,⟨Z1922,Z5668,Z1922,Z1922⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7049 u75 75),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4337,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1183,(R Z5132 u84 84),Z1183,Z1183⟩,⟨(R u121 Z2121 121),(R (R (R Z5801 u48 48) u112 112) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7273 u75 75),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z597 u68 68) u75 75),Z4679,(R (R Z597 u68 68) u75 75),(R (R Z597 u68 68) u75 75)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5254,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z6754 u28 28) u68 68) u75 75),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3503,Z7521,Z3503,Z3503⟩⟩,⟨⟨(R u96 Z790 96),(R (R Z4884 u48 48) u112 112),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1768,(R (R (R (R Z5402 u48 48) u90 90) u112 112) u127 127),Z1768,Z1768⟩,⟨Z2640,(R Z6869 u68 68),Z2640,Z2640⟩,⟨Z3739,Z7712,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z269,(R Z4131 u84 84),Z269,Z269⟩,⟨Z1062,(R (R (R Z5040 u48 48) u112 112) u124 124),Z1062,Z1062⟩,⟨(R u7 Z1984 7),Z5698,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2850,Z7100,Z2850,Z2850⟩⟩,⟨⟨(R Z436 u75 75),Z4399,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u121 Z1276 121),(R Z5168 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,(R (R (R Z5844 u48 48) u112 112) u120 120),Z2194,Z2194⟩,⟨Z3337,(R Z7358 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z649,(R (R Z4744 u48 48) u112 112),Z649,Z649⟩,⟨(R u96 Z1582 96),(R Z5307 u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2423 u48 48),(R Z6787 u68 68),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3568,(R Z7568 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z851 65),(R Z4906 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1813,(R Z5453 u127 127),Z1813,Z1813⟩,⟨Z2660,(R Z6891 u28 28),Z2660,Z2660⟩,⟨Z3801,(R Z7749 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,Z7792,(R u65 Z25 65)⟩,⟨Z919,(R Z4934 u120 120),Z919,Z919⟩,⟨(R u98 Z1847 98),(R Z5529 u120 120),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2680,Z6957,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z318 71),(R Z4243 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1114,(R (R Z5072 u84 84) u127 127),Z1114,Z1114⟩,⟨Z2030,(R (R Z5734 u48 48) u112 112),Z2030,Z2030⟩,⟨(R u57 Z2945 57),Z7163,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z499,(R Z4584 u124 124),Z499,Z499⟩,⟨Z1378,(R (R (R Z5190 u84 84) u120 120) u124 124),Z1378,Z1378⟩,⟨(R Z2239 u75 75),(R (R Z6714 u68 68) u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3390,(R Z7446 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4777 u48 48) u112 112),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1675 1),(R (R (R Z5356 u48 48) u90 90) u112 112),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2541 121),(R Z6814 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,Z7614,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,⟨(R Z966 u84 84),(R Z4963 u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1897,(R (R (R Z5570 u48 48) u112 112) u124 124),Z1897,Z1897⟩,⟨Z2732,Z7002,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4285 u48 48) u90 90) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R Z5104 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5782 u127 127),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z3029 57),(R Z7220 u75 75),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z557,(R (R Z4655 u48 48) u112 112),Z557,Z557⟩,⟨Z1484,(R Z5219 u120 120),Z1484,Z1484⟩,⟨Z2270,(R Z6739 u68 68),Z2270,Z2270⟩,⟨Z3449,Z7496,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z745 71),(R Z4846 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1746 98),(R (R (R Z5383 u48 48) u90 90) u112 112),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R u98 Z2602 98),(R (R Z6843 u28 28) u68 68),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3713,(R Z7647 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z194,(R Z4060 u90 90),Z194,Z194⟩,⟨(R Z996 u28 28),Z5017,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),Z5683,(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨Z2825,Z7064,Z2825,Z2825⟩⟩,⟨⟨(R Z386 u68 68),Z4355,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1203 u32 32),(R (R Z5137 u84 84) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2128 121),(R (R Z5819 u48 48) u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7284 u75 75),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z621,(R Z4692 u127 127),Z621,Z621⟩,⟨Z1553,(R Z5275 u124 124),Z1553,Z1553⟩,⟨Z2332,(R (R Z6761 u68 68) u75 75),Z2332,Z2332⟩,⟨Z3517,(R Z7527 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u96 Z801 96),(R (R (R Z4888 u48 48) u112 112) u127 127),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1779,(R (R Z5407 u90 90) u127 127),Z1779,Z1779⟩,⟨Z2645,(R Z6876 u68 68),Z2645,Z2645⟩,⟨Z3754,Z7718,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z288,(R (R (R Z4161 u48 48) u84 84) u112 112),Z288,Z288⟩,⟨Z1072,(R Z5046 u127 127),Z1072,Z1072⟩,⟨(R u7 Z1992 7),(R Z5702 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7118 u28 28),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z453,(R Z4416 u124 124),Z453,Z453⟩,⟨(R Z1282 u90 90),(R (R (R Z5173 u48 48) u84 84) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2204,(R (R (R Z5848 u48 48) u112 112) u124 124),Z2204,Z2204⟩,⟨Z3352,Z7378,Z3352,Z3352⟩⟩,⟨⟨Z653,(R Z4748 u120 120),Z653,Z653⟩,⟨Z1591,(R (R (R Z5320 u48 48) u90 90) u112 112),Z1591,Z1591⟩,⟨Z2440,(R Z6791 u68 68),Z2440,Z2440⟩,⟨Z3591,Z7581,Z3591,Z3591⟩⟩,⟨⟨Z859,(R Z4912 u84 84),Z859,Z859⟩,⟨Z1817,(R Z5478 u120 120),Z1817,Z1817⟩,⟨Z2664,Z6896,Z2664,Z2664⟩,⟨Z3818,(R Z7753 u28 28),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R Z7761 u28 28),(R u1 Z5 1)⟩,⟨Z879,(R (R Z4918 u84 84) u120 120),Z879,Z879⟩,⟨Z1826,(R (R (R Z5491 u48 48) u112 112) u120 120),Z1826,Z1826⟩,⟨Z2669,(R Z6910 u75 75),Z2669,Z2669⟩⟩,⟨⟨(R Z296 u66 66),(R Z4175 u84 84),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1077,(R (R Z5054 u120 120) u124 124),Z1077,Z1077⟩,⟨(R u71 Z2007 71),(R (R Z5710 u48 48) u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2877 u127 127),(R Z7130 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z462,(R (R Z4485 u48 48) u112 112),Z462,Z462⟩,⟨Z1353,(R Z5178 u84 84),Z1353,Z1353⟩,⟨Z2212,(R Z5854 u120 120),Z2212,Z2212⟩,⟨Z3372,Z7409,Z3372,Z3372⟩⟩,⟨⟨Z663,(R Z4753 u84 84),Z663,Z663⟩,⟨(R u96 Z1640 96),(R Z5328 u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z6799 u68 68),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3613,(R Z7590 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,Z7828,(R u65 Z30 65)⟩,⟨Z932,(R Z4942 u90 90),Z932,Z932⟩,⟨(R u98 Z1856 98),(R (R Z5544 u48 48) u112 112),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2685,Z6975,Z2685,Z2685⟩⟩,⟨⟨(R u71 Z324 71),(R Z4256 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5082 u84 84) u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2049,(R Z5759 u124 124),Z2049,Z2049⟩,⟨(R u121 Z2956 121),(R (R Z7178 u28 28) u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z515,(R Z4616 u124 124),Z515,Z515⟩,⟨(R Z1391 u75 75),(R Z5196 u90 90),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2245,(R (R Z6721 u28 28) u68 68),Z2245,Z2245⟩,⟨Z3422,Z7469,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z713 7),(R Z4794 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5363 u90 90),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u121 Z2550 121),(R Z6822 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3674,Z7625,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3939,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,Z4975,Z973,Z973⟩,⟨Z1905,(R Z5575 u124 124),Z1905,Z1905⟩,⟨(R (R Z2744 u54 54) u61 61),Z7029,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4296 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R Z5110 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R Z5793 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),(R Z7243 u75 75),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z585,(R (R (R Z4663 u48 48) u112 112) u120 120),Z585,Z585⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5228 u48 48) u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6745 u68 68),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3475,Z7510,Z3475,Z3475⟩⟩,⟨⟨(R Z779 u32 32),Z4864,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u98 (R Z1760 u66 66) 98),(R (R Z5394 u90 90) u120 120),(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,⟨Z2620,(R Z6851 u68 68),Z2620,Z2620⟩,⟨Z3725,(R Z7690 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4107,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,Z5025,Z1049,Z1049⟩,⟨(R u98 Z1951 98),(R (R (R Z5690 u48 48) u112 112) u120 120),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2834,Z7080,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z401 1),Z4384,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u96 Z1222 96),(R (R Z5147 u84 84) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R Z5837 u124 124) u127 127),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨Z3321,Z7300,Z3321,Z3321⟩⟩,⟨⟨Z632,(R Z4712 u120 120),Z632,Z632⟩,⟨Z1571,(R (R Z5292 u48 48) u112 112),Z1571,Z1571⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6772 u68 68),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3528,Z7555,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z823 1),(R Z4899 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1793,(R (R Z5413 u90 90) u124 124),Z1793,Z1793⟩,⟨Z2651,(R Z6884 u75 75),Z2651,Z2651⟩,⟨Z3776,Z7729,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R Z7766 u28 28),(R u1 Z13 1)⟩,⟨Z897,Z4923,Z897,Z897⟩,⟨Z1836,(R Z5504 u124 124),Z1836,Z1836⟩,⟨Z2673,Z6928,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4187 u84 84) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u30 Z1084 30),(R Z5061 u84 84),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u71 Z2016 71),(R (R Z5718 u48 48) u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2897,(R Z7136 u28 28),Z2897,Z2897⟩⟩,⟨⟨Z479,(R Z4510 u127 127),Z479,Z479⟩,⟨(R Z1363 u28 28),(R Z5183 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2221,(R Z5864 u124 124),Z2221,Z2221⟩,⟨Z3378,Z7418,Z3378,Z3378⟩⟩,⟨⟨Z679,(R (R (R Z4761 u48 48) u84 84) u112 112),Z679,Z679⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5335 u90 90),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u57 Z2512 57),(R Z6806 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R Z7594 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3868,Z7840,(R (R u65 Z34 65) u66 66)⟩,⟨Z941,(R Z4947 u90 90),Z941,Z941⟩,⟨Z1871,(R (R Z5559 u48 48) u112 112),Z1871,Z1871⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z6985,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4269 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u48 48),(R (R Z5768 u48 48) u112 112),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2963 121),(R Z7197 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z546,(R (R Z4624 u48 48) u112 112),Z546,Z546⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R Z5203 u90 90),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨Z2256,(R (R Z6731 u68 68) u75 75),Z2256,Z2256⟩,⟨Z3428,Z7479,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4798 u90 90) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R (R Z5372 u90 90) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),(R Z6834 u68 68),(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,⟨Z3690,Z7630,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4022 u48 48) u112 112),Z160,Z160⟩,⟨Z980,(R (R Z4995 u48 48) u112 112),Z980,Z980⟩,⟨Z1919,(R (R Z5585 u120 120) u127 127),Z1919,Z1919⟩,⟨Z2761,(R (R Z7043 u28 28) u75 75),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4308 u90 90) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R (R Z5114 u84 84) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),(R (R Z5798 u48 48) u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3069 u124 124) u127 127),(R (R Z7253 u28 28) u75 75),(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z594 u68 68) u75 75),(R (R (R Z4670 u48 48) u112 112) u127 127),(R (R Z594 u68 68) u75 75),(R (R Z594 u68 68) u75 75)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5233 u124 124),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2295,(R (R Z6750 u68 68) u75 75),Z2295,Z2295⟩,⟨Z3498,Z7518,Z3498,Z3498⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z4869 u48 48) u112 112),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u98 (R Z1764 u66 66) 98),(R (R (R Z5399 u48 48) u90 90) u112 112),(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,⟨Z2633,(R Z6865 u68 68),Z2633,Z2633⟩,⟨Z3735,(R Z7695 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z247,(R Z4119 u127 127),Z247,Z247⟩,⟨Z1056,(R (R Z5037 u48 48) u112 112),Z1056,Z1056⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5695 u120 120),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2846,Z7093,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4394 u48 48) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R Z5157 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u98 Z2177 98),(R (R (R Z5841 u48 48) u112 112) u124 124),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3327,Z7325,Z3327,Z3327⟩⟩,⟨⟨Z644,Z4734,Z644,Z644⟩,⟨Z1579,(R (R (R Z5296 u48 48) u112 112) u124 124),Z1579,Z1579⟩,⟨Z2413,(R Z6782 u68 68),Z2413,Z2413⟩,⟨Z3550,Z7563,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4903 u124 124) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1799,(R (R Z5424 u48 48) u112 112),Z1799,Z1799⟩,⟨Z2657,Z6888,Z2657,Z2657⟩,⟨Z3786,(R Z7736 u28 28),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,Z7778,(R u1 Z17 1)⟩,⟨(R (R Z915 u66 66) u90 90),(R (R Z4930 u48 48) u112 112),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R Z1842 u34 34),(R (R Z5525 u48 48) u112 112),(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨Z2677,Z6942,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4227 u48 48) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1103,(R Z5069 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2022 71),(R Z5731 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),Z7154,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R (R Z4562 u48 48) u112 112),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨Z1369,(R (R Z5187 u84 84) u120 120),Z1369,Z1369⟩,⟨Z2236,(R (R Z5871 u124 124) u127 127),Z2236,Z2236⟩,⟨Z3385,Z7437,Z3385,Z3385⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4767 u84 84) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1659,(R (R Z5339 u90 90) u127 127),Z1659,Z1659⟩,⟨(R u57 Z2524 57),(R Z6811 u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3656,Z7603,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,Z7848,(R u1 Z40 1)⟩,⟨Z958,(R (R Z4951 u90 90) u127 127),Z958,Z958⟩,⟨Z1893,(R (R Z5567 u48 48) u112 112),Z1893,Z1893⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z6996 u28 28),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4280 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5095 u48 48) u84 84) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2078 u112 112),(R (R (R Z5772 u48 48) u112 112) u124 124),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3020 57),(R Z7213 u75 75),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z551,(R (R Z4651 u48 48) u112 112),Z551,Z551⟩,⟨Z1458,(R (R Z5207 u90 90) u127 127),Z1458,Z1458⟩,⟨(R Z2264 u48 48),(R Z6735 u68 68),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3445,Z7490,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4819 u48 48) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1741 98),(R (R Z5379 u90 90) u120 120),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R Z6839 u28 28) u68 68),(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,⟨Z3707,Z7641,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z164,(R Z4047 u127 127),Z164,Z164⟩,⟨Z989,(R (R Z5005 u48 48) u112 112),Z989,Z989⟩,⟨Z1923,(R Z5669 u120 120),Z1923,Z1923⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7051 u75 75),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4342 u48 48) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1189,(R Z5134 u84 84),Z1189,Z1189⟩,⟨(R u121 Z2123 121),(R Z5810 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7274 u75 75),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z599,(R Z4683 u120 120),Z599,Z599⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5261 u48 48) u112 112),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6757 u68 68) u75 75),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3505,(R Z7522 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z795,(R (R Z4885 u48 48) u112 112),Z795,Z795⟩,⟨Z1770,(R Z5403 u90 90),Z1770,Z1770⟩,⟨Z2642,(R Z6872 u68 68),Z2642,Z2642⟩,⟨Z3750,Z7713,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z270,(R Z4136 u84 84),Z270,Z270⟩,⟨Z1064,(R (R (R Z5041 u48 48) u112 112) u127 127),Z1064,Z1064⟩,⟨(R u7 Z1986 7),(R Z5699 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2851,Z7102,Z2851,Z2851⟩⟩,⟨⟨Z440,Z4408,Z440,Z440⟩,⟨(R u121 Z1277 121),(R (R Z5169 u84 84) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,(R (R (R Z5845 u48 48) u112 112) u124 124),Z2196,Z2196⟩,⟨Z3339,(R Z7359 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z650,Z4745,Z650,Z650⟩,⟨(R u96 Z1584 96),(R (R Z5312 u124 124) u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2425 u48 48),(R Z6788 u68 68),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3572,Z7576,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z853 65),(R Z4907 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,(R (R Z5457 u48 48) u112 112),Z1814,Z1814⟩,⟨Z2661,Z6892,Z2661,Z2661⟩,⟨Z3803,(R Z7750 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,Z7823,(R u65 Z26 65)⟩,⟨Z921,(R Z4935 u124 124),Z921,Z921⟩,⟨Z1849,(R Z5530 u124 124),Z1849,Z1849⟩,⟨Z2681,(R Z6961 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z319 71),(R Z4244 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1123 u94 94),(R (R Z5074 u84 84) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2033,(R (R (R Z5735 u48 48) u112 112) u120 120),Z2033,Z2033⟩,⟨(R u57 Z2946 57),Z7165,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z500,(R Z4587 u127 127),Z500,Z500⟩,⟨Z1385,(R (R (R Z5191 u84 84) u120 120) u127 127),Z1385,Z1385⟩,⟨(R Z2240 u75 75),(R Z6715 u68 68),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3412,(R Z7448 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4778,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1680 u34 34),(R Z5358 u90 90),(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨(R u121 Z2542 121),(R Z6815 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,Z7616,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3895,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),(R Z4965 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1899,(R (R (R Z5571 u48 48) u112 112) u127 127),Z1899,Z1899⟩,⟨Z2735,Z7017,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4286 u48 48) u90 90) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z5105 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5783 u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z3030 57),(R Z7222 u75 75),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z559,(R (R Z4657 u48 48) u112 112),Z559,Z559⟩,⟨Z1485,(R Z5221 u127 127),Z1485,Z1485⟩,⟨Z2272,(R Z6741 u68 68),Z2272,Z2272⟩,⟨Z3469,Z7497,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z746 71),(R Z4848 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1749 98),(R Z5385 u90 90),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z6844 u28 28) u68 68),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3716,(R Z7650 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4067,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z5018 u120 120),Z1023,Z1023⟩,⟨(R (R Z1947 u34 34) u54 54),(R Z5684 u120 120),(R (R Z1947 u34 34) u54 54),(R (R Z1947 u34 34) u54 54)⟩,⟨Z2826,(R Z7072 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z387,Z4356,Z387,Z387⟩,⟨Z1205,(R (R (R Z5141 u48 48) u84 84) u112 112),Z1205,Z1205⟩,⟨Z2131,(R (R (R Z5820 u48 48) u112 112) u120 120),Z2131,Z2131⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7285 u75 75),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z625,Z4696,Z625,Z625⟩,⟨Z1564,(R (R Z5278 u48 48) u112 112),Z1564,Z1564⟩,⟨Z2334,(R (R Z6762 u68 68) u75 75),Z2334,Z2334⟩,⟨Z3519,(R Z7529 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z806 u112 112),Z4889,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1787,(R Z5408 u90 90),Z1787,Z1787⟩,⟨Z2646,(R Z6878 u68 68),Z2646,Z2646⟩,⟨Z3756,Z7723,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z289,(R (R (R Z4162 u48 48) u84 84) u112 112),Z289,Z289⟩,⟨Z1073,Z5047,Z1073,Z1073⟩,⟨(R u7 Z1993 7),(R Z5704 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2873 u120 120) u127 127),Z7121,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z456,(R Z4419 u127 127),Z456,Z456⟩,⟨(R u30 Z1294 30),(R (R (R Z5174 u48 48) u84 84) u112 112),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2207,(R (R (R Z5849 u48 48) u112 112) u127 127),Z2207,Z2207⟩,⟨Z3353,Z7392,Z3353,Z3353⟩⟩,⟨⟨Z654,(R Z4749 u124 124),Z654,Z654⟩,⟨(R Z1605 u127 127),(R Z5322 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z6792 u68 68),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3598,Z7583,Z3598,Z3598⟩⟩,⟨⟨Z864,(R (R (R Z4914 u48 48) u84 84) u112 112),Z864,Z864⟩,⟨Z1818,(R (R Z5481 u48 48) u112 112),Z1818,Z1818⟩,⟨Z2665,Z6897,Z2665,Z2665⟩,⟨Z3821,(R Z7754 u28 28),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3827,(R Z7763 u28 28),(R u1 Z6 1)⟩,⟨Z882,(R (R Z4919 u84 84) u124 124),Z882,Z882⟩,⟨Z1827,(R (R (R Z5492 u48 48) u112 112) u124 124),Z1827,Z1827⟩,⟨Z2670,(R Z6912 u75 75),Z2670,Z2670⟩⟩,⟨⟨(R Z298 u66 66),(R Z4176 u84 84),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u30 Z1078 30),(R (R Z5055 u120 120) u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2010 71),Z5712,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2884,(R Z7132 u28 28),Z2884,Z2884⟩⟩,⟨⟨Z467,(R (R Z4486 u48 48) u112 112),Z467,Z467⟩,⟨Z1355,(R (R Z5180 u84 84) u120 120),Z1355,Z1355⟩,⟨Z2216,(R Z5855 u124 124),Z2216,Z2216⟩,⟨Z3373,Z7412,Z3373,Z3373⟩⟩,⟨⟨(R u30 Z664 30),(R Z4754 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5330 u90 90),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R Z2453 u127 127),(R Z6802 u68 68),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3627,(R Z7591 u28 28),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,Z7834,(R u65 Z31 65)⟩,⟨Z935,(R Z4943 u90 90),Z935,Z935⟩,⟨(R u98 Z1858 98),(R Z5548 u120 120),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2686,Z6978,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z325 71),(R Z4259 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,(R (R Z5083 u84 84) u90 90),Z1129,Z1129⟩,⟨(R Z2052 u48 48),(R (R Z5761 u48 48) u112 112),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2957 121),(R Z7181 u75 75),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z517,(R Z4619 u127 127),Z517,Z517⟩,⟨(R Z1392 u75 75),(R Z5198 u90 90),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2246,(R Z6724 u68 68),Z2246,Z2246⟩,⟨Z3424,Z7470,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z714 7),(R Z4795 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R Z5365 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),(R (R Z6829 u28 28) u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3675,Z7627,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3947 u48 48) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z974,(R Z4976 u120 120),Z974,Z974⟩,⟨Z1909,(R Z5578 u120 120),Z1909,Z1909⟩,⟨(R Z2745 u61 61),Z7031,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4300 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R Z5111 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2097 57),(R Z5795 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3058 121),(R Z7246 u75 75),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z588,(R (R (R Z4666 u48 48) u112 112) u124 124),Z588,Z588⟩,⟨(R (R Z1497 u94 94) u125 125),Z5230,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2292 u124 124),(R Z6746 u68 68),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3489,(R Z7512 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z780 u48 48),(R Z4865 u120 120),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u98 (R Z1761 u66 66) 98),(R (R Z5396 u90 90) u127 127),(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨Z2623,(R Z6852 u68 68),Z2623,Z2623⟩,⟨Z3727,(R Z7692 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4111 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,(R Z5028 u127 127),Z1051,Z1051⟩,⟨Z1954,(R (R (R Z5691 u48 48) u112 112) u124 124),Z1954,Z1954⟩,⟨Z2836,Z7088,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z402 1),Z4387,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5150 u48 48) u84 84) u112 112),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R Z5838 u48 48) u112 112),(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R (R Z2162 u34 34) u46 46) u58 58)⟩,⟨Z3322,Z7301,Z3322,Z3322⟩⟩,⟨⟨Z635,(R Z4716 u124 124),Z635,Z635⟩,⟨Z1572,(R (R Z5293 u48 48) u112 112),Z1572,Z1572⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6774 u68 68),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3545,Z7557,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z828 1),(R Z4900 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1794,(R (R (R Z5415 u90 90) u120 120) u124 124),Z1794,Z1794⟩,⟨Z2652,Z6885,Z2652,Z2652⟩,⟨Z3778,Z7730,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3831,(R Z7768 u28 28),(R u1 Z14 1)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),Z4925,(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨Z1837,(R Z5505 u127 127),Z1837,Z1837⟩,⟨Z2674,Z6939,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z309 7),(R Z4192 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,(R Z5065 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R (R Z5725 u48 48) u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7138,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R (R Z4526 u48 48) u112 112),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R Z1364 u28 28),(R (R Z5184 u84 84) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2223,(R (R Z5866 u120 120) u124 124),Z2223,Z2223⟩,⟨Z3380,Z7421,Z3380,Z3380⟩⟩,⟨⟨Z680,(R Z4762 u84 84),Z680,Z680⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5336 u90 90),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u57 Z2518 57),(R Z6807 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,(R Z7595 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,Z7843,(R u1 Z36 1)⟩,⟨Z942,(R Z4948 u90 90),Z942,Z942⟩,⟨Z1874,(R Z5563 u120 120),Z1874,Z1874⟩,⟨(R (R Z2715 u84 84) u120 120),Z6988,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4271 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2057,(R (R Z5769 u48 48) u112 112),Z2057,Z2057⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7198 u75 75),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z547,(R Z4647 u127 127),Z547,Z547⟩,⟨Z1447,(R Z5204 u90 90),Z1447,Z1447⟩,⟨Z2257,(R Z6732 u68 68),Z2257,Z2257⟩,⟨Z3430,Z7481,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4806 u48 48) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5375 u48 48) u90 90) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6835 u68 68),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3691,Z7632,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4023 u48 48) u112 112),Z161,Z161⟩,⟨Z982,Z4997,Z982,Z982⟩,⟨Z1920,(R (R Z5656 u48 48) u112 112),Z1920,Z1920⟩,⟨Z2764,(R Z7046 u75 75),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4311 u90 90) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R Z5128 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),(R (R (R Z5799 u48 48) u112 112) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7254 u28 28) u75 75),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z595 u75 75),(R (R (R Z4671 u48 48) u112 112) u127 127),(R Z595 u75 75),(R Z595 u75 75)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5234 u127 127),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2306,(R (R Z6751 u68 68) u75 75),Z2306,Z2306⟩,⟨Z3500,Z7519,Z3500,Z3500⟩⟩,⟨⟨Z785,(R (R Z4876 u48 48) u112 112),Z785,Z785⟩,⟨Z1765,(R (R (R (R Z5400 u48 48) u90 90) u112 112) u120 120),Z1765,Z1765⟩,⟨Z2634,(R Z6866 u68 68),Z2634,Z2634⟩,⟨Z3737,Z7698,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4127 u84 84) u90 90),Z267,Z267⟩,⟨Z1058,(R (R Z5038 u48 48) u112 112),Z1058,Z1058⟩,⟨Z1977,(R Z5696 u124 124),Z1977,Z1977⟩,⟨Z2848,Z7096,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4395 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),(R (R (R Z5158 u48 48) u84 84) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R (R Z5842 u48 48) u112 112) u127 127),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3328,Z7346,Z3328,Z3328⟩⟩,⟨⟨Z646,(R Z4735 u90 90),Z646,Z646⟩,⟨(R u96 Z1580 96),(R (R (R Z5297 u48 48) u112 112) u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2417,(R (R Z6783 u28 28) u68 68),Z2417,Z2417⟩,⟨Z3551,Z7564,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z847 65),(R Z4904 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1805,(R (R Z5447 u48 48) u112 112),Z1805,Z1805⟩,⟨Z2658,Z6889,Z2658,Z2658⟩,⟨Z3787,(R Z7737 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3839,Z7780,(R u1 Z18 1)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),Z4932,(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R u98 Z1845 98),Z5526,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2678,Z6954,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z316 7),Z4232,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1105,(R (R Z5070 u84 84) u120 120),Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R (R Z5732 u48 48) u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),Z7156,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R (R Z4563 u48 48) u112 112),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨Z1372,(R (R Z5188 u84 84) u124 124),Z1372,Z1372⟩,⟨(R Z2237 u75 75),(R (R (R Z5872 u120 120) u124 124) u127 127),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3386,Z7439,Z3386,Z3386⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4768 u90 90),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u1 Z1672 1),(R Z5353 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z6812 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3658,Z7612,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,Z7849,(R u1 Z41 1)⟩,⟨Z961,(R (R Z4959 u48 48) u112 112),Z961,Z961⟩,⟨Z1894,(R (R Z5568 u48 48) u112 112),Z1894,Z1894⟩,⟨Z2719,(R Z6997 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z333 71),(R Z4283 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),(R (R Z5099 u84 84) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2079 u120 120),(R (R (R Z5773 u48 48) u112 112) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3021 57),(R Z7216 u75 75),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z553,(R (R Z4653 u48 48) u112 112),Z553,Z553⟩,⟨Z1461,Z5208,Z1461,Z1461⟩,⟨(R Z2267 u48 48),(R Z6737 u68 68),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3446,(R Z7491 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z739 71),(R Z4824 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1743 98),(R (R Z5380 u90 90) u124 124),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u98 Z2589 98),(R (R Z6841 u28 28) u68 68),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3708,(R Z7643 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z165,(R Z4052 u84 84),Z165,Z165⟩,⟨(R Z992 u28 28),(R (R Z5014 u48 48) u112 112),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1924,(R (R Z5673 u48 48) u112 112),Z1924,Z1924⟩,⟨(R (R Z2770 u118 118) u125 125),Z7061,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4348,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1195,(R (R Z5135 u84 84) u120 120),Z1195,Z1195⟩,⟨(R u121 Z2125 121),(R (R Z5817 u48 48) u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3231,(R Z7278 u75 75),Z3231,Z3231⟩⟩,⟨⟨Z615,(R Z4684 u120 120),Z615,Z615⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5270 u48 48) u112 112),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6759 u68 68) u75 75),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3506,(R Z7524 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u96 Z796 96),(R (R (R Z4886 u48 48) u112 112) u120 120),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1771,(R (R Z5405 u90 90) u120 120),Z1771,Z1771⟩,⟨Z2643,(R Z6874 u68 68),Z2643,Z2643⟩,⟨Z3752,Z7714,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z271,(R Z4144 u84 84),Z271,Z271⟩,⟨Z1067,(R Z5044 u120 120),Z1067,Z1067⟩,⟨(R u7 Z1987 7),(R Z5700 u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2863,Z7105,Z2863,Z2863⟩⟩,⟨⟨Z450,(R Z4411 u120 120),Z450,Z450⟩,⟨(R u121 Z1279 121),(R (R Z5170 u84 84) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,(R (R (R Z5846 u48 48) u112 112) u127 127),Z2198,Z2198⟩,⟨Z3341,(R Z7360 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z651,Z4746,Z651,Z651⟩,⟨(R u96 Z1585 96),(R Z5313 u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2426 u48 48),(R Z6789 u68 68),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3575,(R Z7578 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z854 65),(R Z4909 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,(R (R Z5466 u48 48) u112 112),Z1815,Z1815⟩,⟨Z2662,Z6894,Z2662,Z2662⟩,⟨Z3805,(R Z7751 u28 28),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,Z7824,(R u65 Z27 65)⟩,⟨Z922,(R Z4936 u127 127),Z922,Z922⟩,⟨Z1850,(R (R Z5535 u48 48) u112 112),Z1850,Z1850⟩,⟨Z2682,Z6964,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z320 71),(R Z4248 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5078 u84 84) u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2036,(R (R (R Z5736 u48 48) u112 112) u124 124),Z2036,Z2036⟩,⟨(R u57 Z2947 57),Z7167,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z503,(R (R Z4594 u48 48) u112 112),Z503,Z503⟩,⟨(R Z1388 u75 75),(R (R (R Z5192 u84 84) u124 124) u127 127),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R Z2241 u75 75),(R Z6716 u68 68),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3413,(R Z7449 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z705,(R Z4783 u127 127),Z705,Z705⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5360 u90 90) u120 120),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u121 Z2544 121),(R Z6816 u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3670,Z7618,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3903 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),Z4967,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1900,Z5572,Z1900,Z1900⟩,⟨(R (R Z2740 u54 54) u61 61),Z7018,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4287 u48 48) u90 90) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R Z5107 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z5785 u127 127),Z2083,Z2083⟩,⟨(R u57 Z3031 57),(R Z7225 u75 75),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z561,(R (R Z4658 u48 48) u112 112),Z561,Z561⟩,⟨Z1487,Z5223,Z1487,Z1487⟩,⟨Z2277,(R Z6742 u68 68),Z2277,Z2277⟩,⟨Z3470,Z7499,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4852 u48 48) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1750 98),(R (R Z5387 u90 90) u120 120),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2613,(R (R Z6845 u28 28) u68 68),Z2613,Z2613⟩,⟨Z3718,Z7667,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4076,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R Z5019 u124 124),Z1044,Z1044⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5687 u48 48) u112 112),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2827,Z7075,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z389 1),(R Z4360 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1207 u32 32),(R Z5143 u84 84),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2136,(R (R (R Z5821 u48 48) u112 112) u124 124),Z2136,Z2136⟩,⟨Z3317,(R Z7287 u75 75),Z3317,Z3317⟩⟩,⟨⟨Z628,(R Z4700 u120 120),Z628,Z628⟩,⟨Z1566,(R Z5282 u120 120),Z1566,Z1566⟩,⟨Z2336,(R Z6764 u68 68),Z2336,Z2336⟩,⟨Z3521,Z7547,Z3521,Z3521⟩⟩,⟨⟨Z811,(R Z4891 u120 120),Z811,Z811⟩,⟨Z1788,(R (R Z5409 u90 90) u120 120),Z1788,Z1788⟩,⟨Z2647,(R Z6879 u68 68),Z2647,Z2647⟩,⟨Z3757,Z7725,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z293,(R (R (R Z4163 u48 48) u84 84) u112 112),Z293,Z293⟩,⟨Z1074,(R Z5048 u120 120),Z1074,Z1074⟩,⟨(R u7 Z1995 7),(R (R Z5705 u120 120) u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2874 u120 120),Z7123,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z459,(R Z4420 u127 127),Z459,Z459⟩,⟨(R u30 Z1305 30),(R (R (R (R Z5175 u48 48) u84 84) u112 112) u120 120),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2208,(R (R (R (R Z5850 u48 48) u112 112) u120 120) u124 124),Z2208,Z2208⟩,⟨Z3355,Z7393,Z3355,Z3355⟩⟩,⟨⟨(R u30 Z655 30),(R Z4750 u127 127),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u96 Z1637 96),(R Z5323 u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2449 u112 112),(R Z6793 u68 68),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3609,Z7584,Z3609,Z3609⟩⟩,⟨⟨Z868,(R Z4915 u84 84),Z868,Z868⟩,⟨Z1823,(R (R Z5488 u48 48) u112 112),Z1823,Z1823⟩,⟨Z2666,Z6898,Z2666,Z2666⟩,⟨Z3823,(R Z7756 u28 28),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42439 ok42439)
