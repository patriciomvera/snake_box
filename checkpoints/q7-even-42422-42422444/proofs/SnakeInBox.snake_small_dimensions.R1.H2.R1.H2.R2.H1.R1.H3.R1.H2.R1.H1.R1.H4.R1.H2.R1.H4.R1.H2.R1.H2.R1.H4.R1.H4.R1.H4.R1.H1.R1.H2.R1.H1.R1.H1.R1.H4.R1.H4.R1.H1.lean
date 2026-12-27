import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s30815 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008889888743620632) (lf 8560199085085080240196) (lf 90117)) (node (lf 1351843) (lf 7822230218754297856024) (lf 1351843) (lf 1351843)) (node (lf 12544308436063486623812) (lf 1117004865827602486) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 111830139851395718072385586) (lf 8560199052099731406856) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 106507) (lf 98965375074356) (lf 106507) (lf 106507)) (node (lf 3691307031) (lf 810733698457960476) (lf 3691307031) (lf 3691307031)) (node (lf 136903762043093) (lf 1035944469373550664) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293453) (lf 7674737324360576057356) (lf 3293453) (lf 3293453))) (node (node (lf 86321931657363) (lf 112155286781963) (lf 86321931657363) (lf 86321931657363)) (node (lf 963883583311200390) (lf 112155286749228) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 53332287299617) (lf 9150621011627589025888) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391803) (lf 891795194289324054) (lf 3391803) (lf 3391803))) (node (node (lf 50031738724379) (lf 981902375571374166) (lf 50031738724379) (lf 50031738724379)) (node (lf 114912724033677) (lf 963869282075738164) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908841) (lf 7231790284410349322248) (lf 1908841) (lf 1908841)) (node (lf 3539307) (lf 909835981346619424) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1138823) (lf 85770967253020) (lf 1138823) (lf 1138823)) (node (lf 11208532105) (lf 83570400346136) (lf 11208532105) (lf 11208532105)) (node (lf 1761367) (lf 119854284357686) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 7674512144379207122956) (lf 7986798647) (lf 7986798647))) (node (node (lf 112710479093893) (lf 981883680853491723) (lf 112710479093893) (lf 112710479093893)) (node (lf 94905178115550791936065562) (lf 85769423601692) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909840411) (lf 128650377510984) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 7453160227091591118868) (lf 3293463) (lf 3293463))) (node (node (lf 6641530511650192507012) (lf 136348502523962) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 57729796874309) (lf 117653516124204) (lf 57729796874309) (lf 57729796874309)) (node (lf 6913024035) (lf 765688910319009804) (lf 6913024035) (lf 6913024035)) (node (lf 3457353) (lf 7674728322658879438870) (lf 3457353) (lf 3457353))) (node (node (lf 15944730714125) (lf 1053962168901124186) (lf 15944730714125) (lf 15944730714125)) (node (lf 6375989323) (lf 8634031088580233429044) (lf 6375989323) (lf 6375989323)) (node (lf 109412288176133265261412394) (lf 7969669054559328321544) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3252619) (lf 7453250307880231714852) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 1116978477548142603) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 7896161310237346398232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 135804250415255) (lf 123151745351738) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712007896) (lf 6272586616372495335436) (lf 16712007896) (lf 16712007896))) (node (node (lf 1140957193) (lf 3892756491) (lf 1140957193) (lf 1140957193)) (node (lf 13624713411) (lf 8633995046589074866204) (lf 13624713411) (lf 13624713411)) (node (lf 14832853205) (lf 9150621000632472748108) (lf 14832853205) (lf 14832853205)) (node (lf 3227941) (lf 891794094777696276) (lf 3227941) (lf 3227941))) (node (node (lf 117657945956486) (lf 136348502523976) (lf 117657945956486) (lf 117657945956486)) (node (lf 58829979623499) (lf 1117010363385823276) (lf 58829979623499) (lf 58829979623499)) (node (lf 15637979301) (lf 999883787524096026) (lf 15637979301) (lf 15637979301)) (node (lf 3490133) (lf 891797393312579610) (lf 3490133) (lf 3490133))) (node (node (lf 2080595991) (lf 126451354222603) (lf 2080595991) (lf 2080595991)) (node (lf 62127843434569) (lf 8634112153373526245428) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584194605) (lf 972852292208558088) (lf 7584194605) (lf 7584194605)) (node (lf 3383707) (lf 7453250308979743342630) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 117656804573228) (lf 188423) (lf 188423)) (node (lf 3691421747) (lf 9150620972045170425880) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 1053962166686400570) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195139) (lf 7674584201973245181964) (lf 3195139) (lf 3195139))) (node (node (lf 10403111059) (lf 123154631229494) (lf 10403111059) (lf 10403111059)) (node (lf 117111747289221) (lf 9150638988642703196188) (lf 117111747289221) (lf 117111747289221)) (node (lf 12913148743045081579550) (lf 9150639019429028773972) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3506477) (lf 8560181044298291658772) (lf 3506477) (lf 3506477))) (node (node (lf 48930482233353) (lf 1117004867103031372) (lf 48930482233353) (lf 48930482233353)) (node (lf 1679437) (lf 963869282075590708) (lf 1679437) (lf 1679437)) (node (lf 131407277777123) (lf 1044953869060997208) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342687) (lf 8191264180520473935898) (lf 3342687) (lf 3342687))) (node (node (lf 2886000675) (lf 7895909108658213191704) (lf 2886000675) (lf 2886000675)) (node (lf 5839167571) (lf 112155286896694) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510992464) (lf 8560036922513145774088) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 83572212285464) (lf 8560226090190170095654) (lf 83572212285464) (lf 83572212285464))))) (node (node (node (node (lf 155659) (lf 83571944325144) (lf 8560262135479863541828) (lf 155659)) (node (lf 1351813) (lf 8486313005409049673752) (lf 1351813) (lf 1351813)) (node (lf 119311307530437) (lf 1053958868151468086) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859795) (lf 8560226073697495678984) (lf 1859795) (lf 1859795))) (node (node (lf 1155211) (lf 98965106786356) (lf 1155211) (lf 1155211)) (node (lf 8120623157) (lf 8043591149838238384156) (lf 8120623157) (lf 8120623157)) (node (lf 136903762043033) (lf 1008923970718318664) (lf 136903762043033) (lf 136903762043033)) (node (lf 3260687) (lf 8191264172823892541452) (lf 3260687) (lf 3260687))) (node (node (lf 117108525670547) (lf 116557561364538) (lf 117108525670547) (lf 117108525670547)) (node (lf 8486466157489704943750) (lf 126450682740780) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1585320401054597152) (lf 9150639029324633423974) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522875) (lf 999881586956828694) (lf 3522875) (lf 3522875))) (node (node (lf 85232590831888008332066826) (lf 1008923970718318603) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8707854109071898132676) (lf 1053941275965325364) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528037642313) (lf 7969660047360073564168) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375473) (lf 936859778536783904) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1204363) (lf 954848892238331932) (lf 1204363) (lf 1204363)) (node (lf 1351817) (lf 918817891968155672) (lf 1351817) (lf 1351817)) (node (lf 52232641470535) (lf 123152819290166) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130775) (lf 8781316788803793485836) (lf 16712130775) (lf 16712130775))) (node (node (lf 112160656171146) (lf 1035926879402246196) (lf 112160656171146) (lf 112160656171146)) (node (lf 4094124061) (lf 85769423634460) (lf 4094124061) (lf 4094124061)) (node (lf 12765696389844702937114) (lf 8265096220299510841420) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3277083) (lf 8559964871516177481748) (lf 3277083) (lf 3277083))) (node (node (lf 7822230220957683957892) (lf 116557292929096) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 57729259970569) (lf 7516782636) (lf 57729259970569) (lf 57729259970569)) (node (lf 1859747) (lf 972854493581082636) (lf 1859747) (lf 1859747)) (node (lf 3342667) (lf 7969885235038023893014) (lf 3342667) (lf 3342667))) (node (node (lf 10478020867438799962124) (lf 1117012562409111563) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 7449862223) (lf 8486466143189543338036) (lf 7449862223) (lf 7449862223)) (node (lf 131407411765419) (lf 693629111553441800) (lf 131407411765419) (lf 131407411765419)) (node (lf 3449251) (lf 7674728330355460833316) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 98965375057964) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 8634031073187070640152) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798002144061571270) (lf 136347495497786) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007725) (lf 7674539165976971395084) (lf 1007725) (lf 1007725))) (node (node (lf 5435957257) (lf 9328721974) (lf 5435957257) (lf 5435957257)) (node (lf 14161600707) (lf 8634031075386093895708) (lf 14161600707) (lf 14161600707)) (node (lf 15101305037) (lf 8265105231896812109908) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 7453223277486374420500) (lf 3211559) (lf 3211559))) (node (node (lf 1677910037) (lf 963882479772155980) (lf 1677910037) (lf 1677910037)) (node (lf 120410416455883) (lf 123152819290156) (lf 120410416455883) (lf 120410416455883)) (node (lf 127558517031076) (lf 936839989810561062) (lf 127558517031076) (lf 127558517031076)) (node (lf 3424599) (lf 6125057707475405668378) (lf 3424599) (lf 3424599))) (node (node (lf 18143888220177) (lf 128650377510923) (lf 18143888220177) (lf 18143888220177)) (node (lf 62128917192777) (lf 9150639001836842729524) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941709) (lf 7231862342004387381256) (lf 1941709) (lf 1941709)) (node (lf 119856096296967) (lf 7305793449980110340134) (lf 119856096296967) (lf 119856096296967)))) (node (node (node (lf 1237127) (lf 119856096297004) (lf 1237127) (lf 1237127)) (node (lf 3959840787) (lf 85765531205660) (lf 3959840787) (lf 3959840787)) (node (lf 66526426882073) (lf 1117019159478976570) (lf 66526426882073) (lf 66526426882073)) (node (lf 3318163) (lf 7453232280287582666764) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 128649974431751) (lf 14161240211) (lf 14161240211)) (node (lf 1630279) (lf 98960878764076) (lf 1630279) (lf 1630279)) (node (lf 123710025162959) (lf 1008923971792142422) (lf 123710025162959) (lf 123710025162959)) (node (lf 3473717) (lf 8191291198819703324692) (lf 3473717) (lf 3473717))) (node (node (lf 84122774184073) (lf 981901273039798283) (lf 84122774184073) (lf 84122774184073)) (node (lf 59928551710733) (lf 98963563135028) (lf 59928551710733) (lf 59928551710733)) (node (lf 131407143526599) (lf 5534653800828964536328) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473761) (lf 747687700647411744) (lf 3473761) (lf 3473761))) (node (node (lf 11476983971) (lf 702645112269930520) (lf 11476983971) (lf 11476983971)) (node (lf 6107586579) (lf 123151745351734) (lf 6107586579) (lf 6107586579)) (node (lf 974965) (lf 7453367386077380771848) (lf 974965) (lf 974965)) (node (lf 83571943997464) (lf 8560172049193664806954) (lf 83571943997464) (lf 83571943997464))))) (node (node (node (node (lf 548883) (lf 85764859985931) (lf 8560262136579375169606) (lf 548883)) (node (lf 10846928735012479320070) (lf 83566776467480) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121510599237781) (lf 1008923970718318646) (lf 121510599237781) (lf 121510599237781)) (node (lf 991349) (lf 5682263784414951669772) (lf 991349) (lf 991349))) (node (node (lf 1155085) (lf 918833285130780683) (lf 1155085) (lf 1155085)) (node (lf 1405189058061565976) (lf 810733702350274588) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 136904298930329) (lf 1008926169741606984) (lf 136904298930329) (lf 136904298930329)) (node (lf 3178773) (lf 8191291194421656813580) (lf 3178773) (lf 3178773))) (node (node (lf 117108525703317) (lf 119856096297018) (lf 117108525703317) (lf 117108525703317)) (node (lf 40136939708425) (lf 4832313388) (lf 40136939708425) (lf 40136939708425)) (node (lf 1013431976714764496) (lf 666607519896076296) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162439) (lf 7674584207470803320854) (lf 3162439) (lf 3162439))) (node (node (lf 85772310036618) (lf 117656804786262) (lf 85772310036618) (lf 85772310036618)) (node (lf 8707854107422429315212) (lf 8265060178308352278580) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712016103) (lf 675614713043927048) (lf 16712016103) (lf 16712016103)) (node (lf 3482023) (lf 1071967769371164704) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 981870490002604060) (lf 1597587) (lf 1597587)) (node (lf 127554490237064) (lf 1008889885857742872) (lf 127554490237064) (lf 127554490237064)) (node (lf 103367511432038939215151126) (lf 1117019159478976566) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 7231799293808627335180) (lf 2039929) (lf 2039929))) (node (node (lf 647185) (lf 1053941278180196404) (lf 647185) (lf 647185)) (node (lf 1597507) (lf 981870486714122268) (lf 1597507) (lf 1597507)) (node (lf 122610245066907) (lf 963882477960216652) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490077) (lf 7231817312605183361044) (lf 3490077) (lf 3490077))) (node (node (lf 47832447049751) (lf 119852807815179) (lf 47832447049751) (lf 47832447049751)) (node (lf 57730333745161) (lf 1053954470104891436) (lf 57730333745161) (lf 57730333745161)) (node (lf 15772442819) (lf 936830094608564244) (lf 15772442819) (lf 15772442819)) (node (lf 3457357) (lf 7969930271034297679894) (lf 3457357) (lf 3457357))) (node (node (lf 86321998758028) (lf 1035951068926492768) (lf 86321998758028) (lf 86321998758028)) (node (lf 16040730831) (lf 8265123228703135580212) (lf 16040730831) (lf 16040730831)) (node (lf 1071986469458493610) (lf 7453178234893030866952) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3219847) (lf 8560181053094384680996) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3892674571) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865973856059428) (lf 8634040080386325397528) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 9076798002144061472918) (lf 1053954470104891450) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1933532) (lf 765688905285763084) (lf 1933532) (lf 1933532))) (node (node (lf 1812111379) (lf 116553870131211) (lf 1812111379) (lf 1812111379)) (node (lf 8338874188302428700867) (lf 8265123215508996046876) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832738461) (lf 8634058127770183745620) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 7453250299084138692628) (lf 3326247) (lf 3326247))) (node (node (lf 1677910025) (lf 1035940073541779532) (lf 1677910025) (lf 1677910025)) (node (lf 129207314784459) (lf 1117019159478976556) (lf 129207314784459) (lf 129207314784459)) (node (lf 61029942616135) (lf 972885279906660420) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440987) (lf 8191102050933888303130) (lf 3440987) (lf 3440987))) (node (node (lf 87046200935750735069642768) (lf 1117021359777448042) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 101553901350691461298454544) (lf 116553870164022) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 110620845065368920025317422) (lf 7969732104954111623176) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 702645106632753163) (lf 7969885243834116915238) (lf 702645106632753163) (lf 702645106632753163)))) (node (node (node (lf 9739988966106397196292) (lf 128652189450284) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1482805) (lf 954848888547016732) (lf 1482805) (lf 1482805)) (node (lf 66526426865737) (lf 954875276826345544) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 7305676342096147333132) (lf 3178761) (lf 3178761))) (node (node (lf 46732801122323) (lf 9060614198) (lf 46732801122323) (lf 46732801122323)) (node (lf 98530627489893313900199942) (lf 981883680853491756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 14967070935) (lf 1117010363386036310) (lf 14967070935) (lf 14967070935)) (node (lf 3408183) (lf 6272586621870053474326) (lf 3408183) (lf 3408183))) (node (node (lf 84122707067016) (lf 1035944469373550603) (lf 84122707067016) (lf 84122707067016)) (node (lf 12249124496039062568972) (lf 981883680853540916) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 131407143297191) (lf 7453115184498247565320) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408231) (lf 909818389160312864) (lf 3408231) (lf 3408231))) (node (node (lf 15235113123) (lf 83567715909656) (lf 15235113123) (lf 15235113123)) (node (lf 14295916691) (lf 136347495497782) (lf 14295916691) (lf 14295916691)) (node (lf 974947) (lf 8560172030501967134728) (lf 974947) (lf 974947)) (node (lf 954846693215076376) (lf 8191264189316566958122) (lf 954846693215076376) (lf 954846693215076376))))) (node (node (node (node (lf 1138821) (lf 810733704162213916) (lf 8560262142076933308496) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 963853888912801816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990910679573217428) (lf 1117010363385823286) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8121147495) (lf 6272559594774731063308) (lf 8121147495) (lf 8121147495))) (node (node (lf 42333143932933) (lf 954862086377865268) (lf 42333143932933) (lf 42333143932933)) (node (lf 32439015923739) (lf 918820090991263772) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117012018962530456) (lf 123152819290184) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3162391) (lf 5682272796012252938260) (lf 3162391) (lf 3162391))) (node (node (lf 99516339626117) (lf 128649974464523) (lf 99516339626117) (lf 99516339626117)) (node (lf 57730333745223) (lf 128649974464556) (lf 57730333745223) (lf 57730333745223)) (node (lf 123709823844560) (lf 765686711295754248) (lf 123709823844560) (lf 123709823844560)) (node (lf 3293511) (lf 7453250300183650320406) (lf 3293511) (lf 3293511))) (node (node (lf 119857170497674) (lf 1008926169741606923) (lf 119857170497674) (lf 119857170497674)) (node (lf 5436465223) (lf 7896161325630509187124) (lf 5436465223) (lf 5436465223)) (node (lf 61030076604459) (lf 7231799291609604079624) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424627) (lf 7305658340891777351716) (lf 3424627) (lf 3424627)))) (node (node (node (lf 872488965) (lf 85770967580700) (lf 872488965) (lf 872488965)) (node (lf 32438613270563) (lf 1116976278525247512) (lf 32438613270563) (lf 32438613270563)) (node (lf 122610110881991) (lf 112155286896698) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496543863466164312) (lf 7969669056758351577100) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 81605370723245044590002182) (lf 1116991672695062580) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 5033746499) (lf 1116978477548503068) (lf 5033746499) (lf 5033746499)) (node (lf 999920078253801626) (lf 9150566957436944203852) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244321) (lf 7969687075554907602964) (lf 3244321) (lf 3244321))) (node (node (lf 84023517546408279781031942) (lf 128649974579211) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1663051) (lf 1008922871206674476) (lf 1663051) (lf 1663051)) (node (lf 15906660517) (lf 936831194120192022) (lf 15906660517) (lf 15906660517)) (node (lf 3375445) (lf 8781650060673777647638) (lf 3375445) (lf 3375445))) (node (node (lf 120956816359564) (lf 1117015861950873696) (lf 120956816359564) (lf 120956816359564)) (node (lf 14966972615) (lf 8486511179185817124916) (lf 14966972615) (lf 14966972615)) (node (lf 7584194667) (lf 882780298318970888) (lf 7584194667) (lf 7584194667)) (node (lf 3441021) (lf 7969930278730879074340) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074183301) (lf 112155286667275) (lf 11074183301) (lf 11074183301)) (node (lf 3154468903) (lf 9150566928849641881624) (lf 3154468903) (lf 3154468903)) (node (lf 48934106603593) (lf 1117009263874179130) (lf 48934106603593) (lf 48934106603593)) (node (lf 1958111) (lf 936825693675978764) (lf 1958111) (lf 1958111))) (node (node (lf 10134659219) (lf 119855827861558) (lf 10134659219) (lf 10134659219)) (node (lf 117111747289283) (lf 1008892085954936860) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690001999) (lf 9150593983432754987092) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260715) (lf 7453376399873705295892) (lf 3260715) (lf 3260715))) (node (node (lf 2214797333) (lf 1053954472319729740) (lf 2214797333) (lf 2214797333)) (node (lf 8634004080183119200394) (lf 98959939256372) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61029808136231) (lf 972891876573773904) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162463) (lf 7674728324857902694426) (lf 3162463) (lf 3162463))) (node (node (lf 10625756950164750401552) (lf 6641530511643681980440) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 123159329751244) (lf 126450682773558) (lf 123159329751244) (lf 123159329751244)) (node (lf 16040943823) (lf 7305658325498614562824) (lf 16040943823) (lf 16040943823)) (node (lf 83572212203544) (lf 7969903258232626429990) (lf 83572212203544) (lf 83572212203544)))) (node (node (node (lf 9740205143287027277830) (lf 136347495268363) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12148162724) (lf 1035913683047645212) (lf 12148162724) (lf 12148162724)) (node (lf 53332287234073) (lf 1117004865827602504) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293449) (lf 8560054939110678544396) (lf 3293449) (lf 3293449))) (node (node (lf 46732801187861) (lf 136348770959414) (lf 46732801187861) (lf 46732801187861)) (node (lf 118211393151171) (lf 98963563118636) (lf 118211393151171) (lf 118211393151171)) (node (lf 1843297) (lf 9150621008329054142554) (lf 1843297) (lf 1843297)) (node (lf 3227961) (lf 738672804677025814) (lf 3227961) (lf 3227961))) (node (node (lf 118757524668552) (lf 116557561593940) (lf 118757524668552) (lf 118757524668552)) (node (lf 121509793849541) (lf 98963563167796) (lf 121509793849541) (lf 121509793849541)) (node (lf 8781695141208057757862) (lf 8781280757807751200776) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391851) (lf 999892582073188384) (lf 3391851) (lf 3391851))) (node (node (lf 10773132750418740527108) (lf 810731499434704920) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14698569923) (lf 1008918473160097846) (lf 14698569923) (lf 14698569923)) (node (lf 1007667) (lf 7969885227341442498568) (lf 1007667) (lf 1007667)) (node (lf 981868287690473483) (lf 8560262121186212380714) (lf 981868287690473483) (lf 981868287690473483)))))) (node (node (node (node (node (lf 155653) (lf 1035911484024225803) (lf 7969930296323065118788) (lf 155653)) (node (lf 12148056227) (lf 7896017195049270280216) (lf 12148056227) (lf 12148056227)) (node (lf 12544308436063486623764) (lf 963886874261880886) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023651) (lf 8781559980984648679432) (lf 2023651) (lf 2023651))) (node (node (lf 221195) (lf 98965106671668) (lf 221195) (lf 221195)) (node (lf 7986405415) (lf 810733698726395932) (lf 7986405415) (lf 7986405415)) (node (lf 119311441764505) (lf 1053958868151468104) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162383) (lf 8560181039900245147660) (lf 3162383) (lf 3162383))) (node (node (lf 99516071190675) (lf 112159514787898) (lf 99516071190675) (lf 99516071190675)) (node (lf 1035941177349128326) (lf 117653515976748) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1585320401457315920) (lf 9150639026026098540640) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440955) (lf 909809593067241494) (lf 3440955) (lf 3440955))) (node (node (lf 32437673615379) (lf 981902372551442443) (lf 32437673615379) (lf 32437673615379)) (node (lf 121510062301325) (lf 981883680853655604) (lf 121510062301325) (lf 121510062301325)) (node (lf 66528037642343) (lf 7305577260705321746440) (lf 66528037642343) (lf 66528037642343)) (node (lf 3285391) (lf 936857579513495584) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204359) (lf 85771235688476) (lf 1204359) (lf 1204359)) (node (lf 15637733541) (lf 1116976278525100056) (lf 15637733541) (lf 15637733541)) (node (lf 52232775721031) (lf 1117012562409111606) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986667575) (lf 7969660049559096819724) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771370446980) (lf 981883684142137396) (lf 85771370446980) (lf 85771370446980)) (node (lf 11585104749883086422042) (lf 1116978477548355612) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 50033349713947) (lf 1117021358502264904) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490073) (lf 7674521155976508391444) (lf 3490073) (lf 3490073))) (node (node (lf 7822122132367603810436) (lf 136347495383051) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 44535120437257) (lf 123151745351724) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892579) (lf 909804098395127820) (lf 1892579) (lf 1892579)) (node (lf 3195211) (lf 7969876227838769135638) (lf 3195211) (lf 3195211))) (node (node (lf 18143888187405) (lf 119856096477274) (lf 18143888187405) (lf 18143888187405)) (node (lf 7449731147) (lf 954862084565925940) (lf 7449731147) (lf 7449731147)) (node (lf 109412288167125515646877738) (lf 8191029983444245594120) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375481) (lf 7969759141945038684196) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483134469) (lf 1116978478823964700) (lf 2483134469) (lf 2483134469)) (node (lf 11476942986) (lf 8043735262827291246616) (lf 11476942986) (lf 11476942986)) (node (lf 122609976631495) (lf 126450682888250) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007723) (lf 7231817308207136849932) (lf 1007723) (lf 1007723))) (node (node (lf 2214731789) (lf 9328607286) (lf 2214731789) (lf 2214731789)) (node (lf 14161584323) (lf 9150503880653881835548) (lf 14161584323) (lf 14161584323)) (node (lf 14832853197) (lf 1053954470507790412) (lf 14832853197) (lf 14832853197)) (node (lf 3260709) (lf 909808493555613716) (lf 3260709) (lf 3260709))) (node (node (lf 117657878806662) (lf 136348770959432) (lf 117657878806662) (lf 117657878806662)) (node (lf 58829979607107) (lf 1035947767908483116) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906414757) (lf 93466340442144) (lf 15906414757) (lf 15906414757)) (node (lf 3539285) (lf 909811792090497050) (lf 3539285) (lf 3539285))) (node (node (lf 6375596059) (lf 1117019160485757030) (lf 6375596059) (lf 6375596059)) (node (lf 53331750395977) (lf 1035926877858742324) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315497005) (lf 1044909887320227848) (lf 7315497005) (lf 7315497005)) (node (lf 98965375057927) (lf 7674611237864660615206) (lf 98965375057927) (lf 98965375057927)))) (node (node (node (lf 319495) (lf 117653515894795) (lf 319495) (lf 319495)) (node (lf 3959857203) (lf 9150638986443679940632) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348761) (lf 1117012562409111610) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227907) (lf 6272640659568023879692) (lf 3227907) (lf 3227907))) (node (node (lf 12013723795) (lf 126452897726518) (lf 12013723795) (lf 12013723795)) (node (lf 13758931077) (lf 1116978477548830748) (lf 13758931077) (lf 13758931077)) (node (lf 123710025195735) (lf 1117009263874408532) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522861) (lf 7674755343157132083220) (lf 3522861) (lf 3522861))) (node (node (lf 5972959257) (lf 963886877550231636) (lf 5972959257) (lf 5972959257)) (node (lf 44535388921925) (lf 1008905279020384308) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608643239) (lf 1044957167595880542) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375457) (lf 8560199061995336056858) (lf 3375457) (lf 3375457))) (node (node (lf 11476967587) (lf 8043483061248158040088) (lf 11476967587) (lf 11476967587)) (node (lf 6107603027) (lf 116553870278710) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792662171752) (lf 7305676339897124077576) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 83571943882776) (lf 8560262118987189125158) (lf 83571943882776) (lf 83571943882776))))) (node (node (node (node (lf 286731) (lf 1116976279532273688) (lf 7969930297422576746566) (lf 286731)) (node (lf 12148056197) (lf 8633886957998994522136) (lf 12148056197) (lf 12148056197)) (node (lf 119311307530389) (lf 116555749425206) (lf 119311307530389) (lf 119311307530389)) (node (lf 1859763) (lf 8781587002582412951560) (lf 1859763) (lf 1859763))) (node (node (lf 1269899) (lf 98960878764043) (lf 1269899) (lf 1269899)) (node (lf 8120623129) (lf 8264952078723155656732) (lf 8120623129) (lf 8120623129)) (node (lf 136904298930389) (lf 1053959967663112264) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293455) (lf 8560199054298754662412) (lf 3293455) (lf 3293455))) (node (node (lf 117110136283283) (lf 117653516009483) (lf 117110136283283) (lf 117110136283283)) (node (lf 44535120453701) (lf 128649974431788) (lf 44535120453701) (lf 44535120453701)) (node (lf 123710025212121) (lf 1117019159479058534) (lf 123710025212121) (lf 123710025212121)) (node (lf 3350935) (lf 1044917583901622294) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897477251082) (lf 1035945568885194763) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8117504253868195217548) (lf 98963563282484) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1621357445551800392) (lf 8191020976244990836744) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3408241) (lf 972888576092618784) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1335435) (lf 963856091224653852) (lf 1335435) (lf 1335435)) (node (lf 1908901) (lf 954846689523990552) (lf 1908901) (lf 1908901)) (node (lf 52232641470487) (lf 1117015860944044086) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023655) (lf 5682272791614206427148) (lf 2023655) (lf 2023655))) (node (node (lf 139275) (lf 1035926877187244043) (lf 139275) (lf 139275)) (node (lf 4094074925) (lf 1116978477548388380) (lf 4094074925) (lf 4094074925)) (node (lf 12765696388194831515674) (lf 954875278705459276) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3375389) (lf 693635708623208468) (lf 3375389) (lf 3375389))) (node (node (lf 7822230220957885309060) (lf 116557561364552) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 57730333810761) (lf 136347495497772) (lf 57730333810761) (lf 57730333810761)) (node (lf 15772475619) (lf 1044912087619141644) (lf 15772475619) (lf 15772475619)) (node (lf 3375437) (lf 8191246163922941165590) (lf 3375437) (lf 3375437))) (node (node (lf 10478020865789331144716) (lf 1117012563684425818) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14027448523) (lf 8634040095779488186420) (lf 14027448523) (lf 14027448523)) (node (lf 129207851638955) (lf 6051225685288554807304) (lf 129207851638955) (lf 129207851638955)) (node (lf 3473785) (lf 7453376408669798318116) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9463472261) (lf 9060139052) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964965) (lf 954846691403137048) (lf 59926403964965) (lf 59926403964965)) (node (lf 8191327264458147414166) (lf 963882476215304250) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 892989) (lf 7969687071156861091852) (lf 892989) (lf 892989))) (node (node (lf 5436088337) (lf 112159246352438) (lf 5436088337) (lf 5436088337)) (node (lf 15235342531) (lf 954848890426392604) (lf 15235342531) (lf 15235342531)) (node (lf 15101304989) (lf 8634040113371674230868) (lf 15101304989) (lf 15101304989)) (node (lf 3227943) (lf 7305658332095684329492) (lf 3227943) (lf 3227943))) (node (node (lf 18143619768329) (lf 981896874993221643) (lf 18143619768329) (lf 18143619768329)) (node (lf 129206509478091) (lf 1117015860944044076) (lf 129206509478091) (lf 129206509478091)) (node (lf 129757540286628) (lf 909820591069544490) (lf 129757540286628) (lf 129757540286628)) (node (lf 3490135) (lf 7453223280784909303834) (lf 3490135) (lf 3490135))) (node (node (lf 53328528777241) (lf 128652189499498) (lf 53328528777241) (lf 53328528777241)) (node (lf 62127843385361) (lf 1116991671688364084) (lf 62127843385361) (lf 62127843385361)) (node (lf 1957999) (lf 7305649318299359805448) (lf 1957999) (lf 1957999)) (node (lf 126452897726475) (lf 7453367402570055188518) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1368199) (lf 123151745122315) (lf 1368199) (lf 1368199)) (node (lf 12148170915) (lf 85765799641116) (lf 12148170915) (lf 12148170915)) (node (lf 53332287332425) (lf 128650377510970) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326211) (lf 7674593209172499939340) (lf 3326211) (lf 3326211))) (node (node (lf 7748434236364146507923) (lf 128651921014838) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 56630151028807) (lf 918833285130780716) (lf 56630151028807) (lf 56630151028807)) (node (lf 15101321431) (lf 9150593984532266614870) (lf 15101321431) (lf 15101321431)) (node (lf 3506485) (lf 693636808134836246) (lf 3506485) (lf 3506485))) (node (node (lf 119307280507029) (lf 981901276328181844) (lf 119307280507029) (lf 119307280507029)) (node (lf 44535388872717) (lf 1116991671687888948) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407143526567) (lf 5682227753418909384712) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490145) (lf 909817289648668704) (lf 3490145) (lf 3490145))) (node (node (lf 12013854883) (lf 9150287705672744402968) (lf 12013854883) (lf 12013854883)) (node (lf 14430150867) (lf 126450682888246) (lf 14430150867) (lf 14430150867)) (node (lf 958563) (lf 7674728314962298044424) (lf 958563) (lf 958563)) (node (lf 918817896196046872) (lf 7453376411968333201450) (lf 918817896196046872) (lf 918817896196046872))))) (node (node (node (node (lf 548899) (lf 85771235459100) (lf 7969930299621600002122) (lf 548899)) (node (lf 10847144907794593103878) (lf 83567715991576) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119311307415701) (lf 1035945568885194806) (lf 119311307415701) (lf 119311307415701)) (node (lf 958549) (lf 666609712812425228) (lf 958549) (lf 958549))) (node (node (lf 24740957921293) (lf 918833289358835764) (lf 24740957921293) (lf 24740957921293)) (node (lf 171531867439128) (lf 9150395794262824747036) (lf 171531867439128) (lf 171531867439128)) (node (lf 1117015867454570708) (lf 119854284357704) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195157) (lf 8560226075896518934540) (lf 3195157) (lf 3195157))) (node (node (lf 99516071190661) (lf 123154631229498) (lf 99516071190661) (lf 99516071190661)) (node (lf 48933703852103) (lf 112155286781996) (lf 48933703852103) (lf 48933703852103)) (node (lf 123709958095064) (lf 675614719150833672) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211591) (lf 8191093041535610290198) (lf 3211591) (lf 3211591))) (node (node (lf 981870491076804746) (lf 1117010364392734806) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8707854109071898083468) (lf 8633995059783214399540) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2040041) (lf 6051207670890045292552) (lf 2040041) (lf 2040041)) (node (lf 3506545) (lf 972891874627551264) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1597603) (lf 1008892087766876188) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1035911484024619032) (lf 1400875) (lf 1400875)) (node (lf 103367511405016791359471638) (lf 128650377510966) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147497) (lf 7305586270103599759372) (lf 8121147497) (lf 8121147497))) (node (node (lf 385055) (lf 98965107114036) (lf 385055) (lf 385055)) (node (lf 4765294659) (lf 1008892084880998428) (lf 4765294659) (lf 4765294659)) (node (lf 122610245001371) (lf 9150548943038434689100) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522845) (lf 7305604288900155785236) (lf 3522845) (lf 3522845))) (node (node (lf 84022336846697872777953286) (lf 119856096297032) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 99135754527527676485877828) (lf 112157702848556) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709731) (lf 972858891627593748) (lf 15906709731) (lf 15906709731)) (node (lf 3490125) (lf 8560226081394077073430) (lf 3490125) (lf 3490125))) (node (node (lf 120956816408724) (lf 1053965465221333003) (lf 120956816408724) (lf 120956816408724)) (node (lf 13893198023) (lf 8634058110177997701172) (lf 13893198023) (lf 13893198023)) (node (lf 1062978719843958954) (lf 7674539163777948139528) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3375485) (lf 7674755351953225105444) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000375941) (lf 9328607276) (lf 10000375941) (lf 10000375941)) (node (lf 11068532865973856059404) (lf 9150548914451132366872) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 9076798001593970114710) (lf 112157702848570) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577847519) (lf 882782497342226444) (lf 16577847519) (lf 16577847519))) (node (node (lf 1812127763) (lf 116557561364534) (lf 1812127763) (lf 1812127763)) (node (lf 1613893) (lf 8486484144393913319452) (lf 1613893) (lf 1613893)) (node (lf 8265136760400524181660) (lf 9150566961834990714964) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162411) (lf 7305793440084505690132) (lf 3162411) (lf 3162411))) (node (node (lf 48929945346057) (lf 1035940071326973963) (lf 48929945346057) (lf 48929945346057)) (node (lf 120410416439491) (lf 128650377510956) (lf 120410416439491) (lf 120410416439491)) (node (lf 61029942616103) (lf 936857582399258694) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473755) (lf 7453250302382673575962) (lf 3473755) (lf 3473755))) (node (node (lf 10625756950164884652056) (lf 136348502524016) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 123709085573325) (lf 117653516009526) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503521126143398363182) (lf 8560027915313891016712) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 702645114081869848) (lf 8191246172719034187814) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 79791760533807327459983364) (lf 7516553227) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3557072917) (lf 963856087935975452) (lf 3557072917) (lf 3557072917)) (node (lf 48933972287513) (lf 981896874993221704) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211529) (lf 7453250294686092181516) (lf 3211529) (lf 3211529))) (node (node (lf 29139004497941) (lf 7516635147) (lf 29139004497941) (lf 29139004497941)) (node (lf 98531217785703672605851654) (lf 1008905279020367916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14967070927) (lf 8634085152666482901082) (lf 14967070927) (lf 14967070927)) (node (lf 3424567) (lf 7305604289999667413014) (lf 3424567) (lf 3424567))) (node (node (lf 118757524684948) (lf 1053958868151468043) (lf 118757524684948) (lf 118757524684948)) (node (lf 12249124497688531337228) (lf 1008905279020417076) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 135805189808295) (lf 7674476113383164837896) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457383) (lf 999890383049900064) (lf 3457383) (lf 3457383))) (node (node (lf 8338730055520019054755) (lf 954846689523761176) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698602707) (lf 954875276826345526) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 8781532959386884407304) (lf 974931) (lf 974931)) (node (lf 963853892201398296) (lf 8560199070791429079082) (lf 963853892201398296) (lf 963853892201398296))))) (node (node (node (node (lf 1204357) (lf 85770967105564) (lf 8560289168072744091736) (lf 1204357)) (node (lf 15503515811) (lf 1008889885857595416) (lf 15503515811) (lf 15503515811)) (node (lf 972894631594852500) (lf 1008926169741606966) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147479) (lf 7231790286609372577804) (lf 8121147479) (lf 8121147479))) (node (node (lf 42334217805837) (lf 963869285364187188) (lf 42334217805837) (lf 42334217805837)) (node (lf 11585104750433446281258) (lf 954848888547098652) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1117015867454570648) (lf 1117015860944044104) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3211543) (lf 675621310113693716) (lf 3211543) (lf 3211543))) (node (node (lf 117108525670533) (lf 128652189450298) (lf 117108525670533) (lf 117108525670533)) (node (lf 48933166964745) (lf 7516667948) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859683) (lf 972852294557827080) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 8191120063133374562326) (lf 3342663) (lf 3342663))) (node (node (lf 1286173) (lf 1008926172627337306) (lf 1286173) (lf 1286173)) (node (lf 6376005711) (lf 8043735278220454035508) (lf 6376005711) (lf 6376005711)) (node (lf 58830516477995) (lf 7305586267904576503816) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473779) (lf 7453232293481722200100) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1409359877) (lf 85771236016156) (lf 1409359877) (lf 1409359877)) (node (lf 58826892337187) (lf 8265060162915189489688) (lf 58826892337187) (lf 58826892337187)) (node (lf 122610110881943) (lf 116553870278714) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712122600) (lf 8191029985643268849676) (lf 16712122600) (lf 16712122600))) (node (node (lf 1695883) (lf 1116991671687872523) (lf 1695883) (lf 1695883)) (node (lf 6644392003) (lf 7896125283639350624284) (lf 6644392003) (lf 6644392003)) (node (lf 990912328639266970) (lf 1008918474234003532) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277089) (lf 8191048004439824875540) (lf 3277089) (lf 3277089))) (node (node (lf 118207768879251) (lf 128652189450312) (lf 118207768879251) (lf 118207768879251)) (node (lf 50033081294923) (lf 116555749425196) (lf 50033081294923) (lf 50033081294923)) (node (lf 15235326117) (lf 765696606900404250) (lf 15235326117) (lf 15235326117)) (node (lf 3391829) (lf 747682203089240090) (lf 3391829) (lf 3391829))) (node (node (lf 2214846491) (lf 1117015860944044043) (lf 2214846491) (lf 2214846491)) (node (lf 16040714439) (lf 8634085131775761973300) (lf 16040714439) (lf 16040714439)) (node (lf 7315742797) (lf 891787497707929608) (lf 7315742797) (lf 7315742797)) (node (lf 3473789) (lf 8560226089090658467876) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221666949) (lf 112159514787884) (lf 13221666949) (lf 13221666949)) (node (lf 7449468971) (lf 1008889886931681304) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882133) (lf 1053959967663112250) (lf 66526426882133) (lf 66526426882133)) (node (lf 16510730462) (lf 6125057699778824273932) (lf 16510730462) (lf 16510730462))) (node (node (lf 10403094675) (lf 119852807667723) (lf 10403094675) (lf 10403094675)) (node (lf 13758931139) (lf 9150593952646429409308) (lf 13758931139) (lf 13758931139)) (node (lf 105784551419033653416149022) (lf 1035944470044786772) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 7674737328758622568468) (lf 3309867) (lf 3309867))) (node (node (lf 1677893641) (lf 112159246647372) (lf 1677893641) (lf 1677893641)) (node (lf 8634058124478226456714) (lf 98960878780468) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 65427854647335) (lf 972891876976427088) (lf 65427854647335) (lf 65427854647335)) (node (lf 3211615) (lf 7453376403172240179226) (lf 3211615) (lf 3211615))) (node (node (lf 1335331) (lf 702645108377616408) (lf 1335331) (lf 1335331)) (node (lf 15034097870) (lf 128649974464566) (lf 15034097870) (lf 15034097870)) (node (lf 16040911055) (lf 7453232278088559411208) (lf 16040911055) (lf 16040911055)) (node (lf 810731504870522904) (lf 8191264187117543702566) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 10268778629) (lf 136348770959404) (lf 10268778629) (lf 10268778629)) (node (lf 12148162708) (lf 1053928081825562652) (lf 12148162708) (lf 12148162708)) (node (lf 66526963769369) (lf 963886874261880904) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326217) (lf 7453367388276404027404) (lf 3326217) (lf 3326217))) (node (node (lf 46732801122309) (lf 9060286522) (lf 46732801122309) (lf 46732801122309)) (node (lf 127007486173379) (lf 1116991671687872556) (lf 127007486173379) (lf 127007486173379)) (node (lf 53332690018385) (lf 1053962167089184858) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277113) (lf 747680004065984534) (lf 3277113) (lf 3277113))) (node (node (lf 1269787) (lf 1117009264881107028) (lf 1269787) (lf 1269787)) (node (lf 130305886871749) (lf 1116991671687921716) (lf 130305886871749) (lf 130305886871749)) (node (lf 9076843046387410583718) (lf 5534689829625983565832) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3441003) (lf 891820483057057824) (lf 3441003) (lf 3441003))) (node (node (lf 1315079680977813508) (lf 810731499703140376) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 14698569875) (lf 1035940071326974006) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 8560181037701221892104) (lf 811091) (lf 811091)) (node (lf 981868290979348504) (lf 7674737355146901635140) (lf 981868290979348504) (lf 981868290979348504)))))) (node (node (node (node (node (lf 286725) (lf 1053925882802143243) (lf 8191291225207982391364) (lf 286725)) (node (lf 12148056197) (lf 8043591147639215128600) (lf 12148056197) (lf 12148056197)) (node (lf 12544308434414017740820) (lf 1008922871206674486) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023635) (lf 7969930263337716285448) (lf 2023635) (lf 2023635))) (node (node (lf 352267) (lf 98959939239947) (lf 352267) (lf 352267)) (node (lf 11437512780695877238806) (lf 810733699665920028) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930391) (lf 116555749425224) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211535) (lf 7674755338759085572108) (lf 3211535) (lf 3211535))) (node (node (lf 117108257235091) (lf 116557292929082) (lf 117108257235091) (lf 117108257235091)) (node (lf 1035945575395639430) (lf 119852807667756) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1585320401457315872) (lf 1117015860944175200) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3473723) (lf 936831191234117654) (lf 3473723) (lf 3473723))) (node (node (lf 50031738740763) (lf 981902375839809622) (lf 50031738740763) (lf 50031738740763)) (node (lf 130306155323533) (lf 1008905279020531764) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454243913) (lf 7453151213295266594824) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309935) (lf 972886377069330464) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335431) (lf 918820095219302428) (lf 1335431) (lf 1335431)) (node (lf 1368201) (lf 83567716024344) (lf 1368201) (lf 1368201)) (node (lf 52232775720983) (lf 1035951066443415606) (lf 52232775720983) (lf 52232775720983)) (node (lf 2040055) (lf 8191020978444014092300) (lf 2040055) (lf 2040055))) (node (node (lf 918820095354028164) (lf 1008905281637974068) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4094124085) (lf 85766739279900) (lf 4094124085) (lf 4094124085)) (node (lf 12765696389844703002698) (lf 136347495825480) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162395) (lf 7969669061156398088212) (lf 3162395) (lf 3162395))) (node (node (lf 7822230220957885309074) (lf 136348770959418) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 57730333745221) (lf 126450682888236) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925347) (lf 936825696159399948) (lf 1925347) (lf 1925347)) (node (lf 3244363) (lf 8560172038198548529174) (lf 3244363) (lf 3244363))) (node (node (lf 33537319477261) (lf 1117012562409111559) (lf 33537319477261) (lf 33537319477261)) (node (lf 6375989319) (lf 9150539922645040398388) (lf 6375989319) (lf 6375989319)) (node (lf 131407546245323) (lf 8559964864919107715080) (lf 131407546245323) (lf 131407546245323)) (node (lf 3408249) (lf 7305793448880598712356) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630618117) (lf 98965106622508) (lf 4630618117) (lf 4630618117)) (node (lf 15704875146) (lf 8265096191712208519192) (lf 15704875146) (lf 15704875146)) (node (lf 118211661586583) (lf 128649974579258) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007707) (lf 7305604284502109274124) (lf 1007707) (lf 1007707))) (node (node (lf 5435957261) (lf 9060286518) (lf 5435957261) (lf 5435957261)) (node (lf 15235326147) (lf 8043735265026314502172) (lf 15235326147) (lf 15235326147)) (node (lf 14832853149) (lf 9150639015030982262860) (lf 14832853149) (lf 14832853149)) (node (lf 3309861) (lf 936830091722489876) (lf 3309861) (lf 3309861))) (node (node (lf 1253401) (lf 954875280248963148) (lf 1253401) (lf 1253401)) (node (lf 99740291179273090748661770) (lf 119854284357676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129757943185604) (lf 111058526748704) (lf 129757943185604) (lf 129757943185604)) (node (lf 3359063) (lf 936833390257373210) (lf 3359063) (lf 3359063))) (node (node (lf 6375596055) (lf 1117019159478976523) (lf 6375596055) (lf 6375596055)) (node (lf 62127843418185) (lf 9150620987438333214772) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941739) (lf 6125057697579801018376) (lf 1941739) (lf 1941739)) (node (lf 98965106622475) (lf 7969759143044550311974) (lf 98965106622475) (lf 98965106622475)))) (node (node (node (lf 581639) (lf 117657073008684) (lf 581639) (lf 581639)) (node (lf 3959873587) (lf 1116976278525575192) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882121) (lf 1117015860944044090) (lf 66526426882121) (lf 66526426882121)) (node (lf 3252619) (lf 7231871351402665394188) (lf 3252619) (lf 3252619))) (node (node (lf 14161207443) (lf 126450682740747) (lf 14161207443) (lf 14161207443)) (node (lf 14295801989) (lf 98959670804524) (lf 14295801989) (lf 14295801989)) (node (lf 123710025195727) (lf 9150566962934502342742) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375413) (lf 8560199058696801173524) (lf 3375413) (lf 3375413))) (node (node (lf 5972893705) (lf 963886874261880843) (lf 5972893705) (lf 5972893705)) (node (lf 44535388921869) (lf 1035926877187260468) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407277777095) (lf 1071984262918291560) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408225) (lf 8781559990880253329434) (lf 3408225) (lf 3408225))) (node (node (lf 12013838499) (lf 8486204919017992585240) (lf 12013838499) (lf 12013838499)) (node (lf 6107619411) (lf 117653516124214) (lf 6107619411) (lf 6107619411)) (node (lf 1657386792662171728) (lf 7453250292487068925960) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 83566776221707) (lf 7453367404769078444074) (lf 83566776221707) (lf 83566776221707))))) (node (node (node (node (lf 548875) (lf 1116976278524854283) (lf 8560226107782356140102) (lf 548875)) (node (lf 1368103) (lf 810731503327019032) (lf 1368103) (lf 1368103)) (node (lf 121510330785989) (lf 1117009263874179126) (lf 121510330785989) (lf 121510330785989)) (node (lf 1728691) (lf 8560262102494514708488) (lf 1728691) (lf 1728691))) (node (node (lf 1400971) (lf 98965375221812) (lf 1400971) (lf 1400971)) (node (lf 8120606745) (lf 8486313007608072929308) (lf 8120606745) (lf 8120606745)) (node (lf 123709622493337) (lf 117655261069384) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326223) (lf 8781559983183671934988) (lf 3326223) (lf 3326223))) (node (node (lf 86321931657349) (lf 117657073008698) (lf 86321931657349) (lf 86321931657349)) (node (lf 48933166964805) (lf 7516635180) (lf 48933166964805) (lf 48933166964805)) (node (lf 123710025179345) (lf 1117021358502314090) (lf 123710025179345) (lf 123710025179345)) (node (lf 3547567) (lf 7305649325995941199894) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897410068490) (lf 1053959967663112203) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8707800064226900869260) (lf 1116991671688036404) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712016103) (lf 8559955857719852957704) (lf 16712016103) (lf 16712016103)) (node (lf 3441009) (lf 999910174259494944) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597579) (lf 963856091493089308) (lf 1597579) (lf 1597579)) (node (lf 15637717129) (lf 963853888912949272) (lf 15637717129) (lf 15637717129)) (node (lf 52232641372183) (lf 1053968763756265526) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023639) (lf 675616912067182604) (lf 2023639) (lf 2023639))) (node (node (lf 253969) (lf 1053941277911760948) (lf 253969) (lf 253969)) (node (lf 4094074909) (lf 954848888547246108) (lf 4094074909) (lf 4094074909)) (node (lf 122610379350171) (lf 9150539935839179931724) (lf 122610379350171) (lf 122610379350171)) (node (lf 3440925) (lf 6125012668180596998164) (lf 3440925) (lf 3440925))) (node (node (lf 1237015) (lf 117656804573256) (lf 1237015) (lf 1237015)) (node (lf 48933703852041) (lf 954875276826345516) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504007363) (lf 765693308365520916) (lf 15504007363) (lf 15504007363)) (node (lf 3391821) (lf 8560181045397803286550) (lf 3391821) (lf 3391821))) (node (node (lf 86322065875085) (lf 1035951068658057312) (lf 86322065875085) (lf 86322065875085)) (node (lf 14027448519) (lf 963869283820683316) (lf 14027448519) (lf 14027448519)) (node (lf 1071986469458690250) (lf 6125012661583527231496) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3506553) (lf 7674737337554715590692) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000343173) (lf 3624239115) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964941) (lf 9150539907251877609496) (lf 59926403964941) (lf 59926403964941)) (node (lf 9076798002144061571222) (lf 981896874993221690) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711434936395595836) (lf 738667307118886924) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 1204243) (lf 112159514787894) (lf 1204243) (lf 1204243)) (node (lf 14161633475) (lf 9150539909450900865052) (lf 14161633475) (lf 14161633475)) (node (lf 14832804045) (lf 963886876006727764) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 7453232284685629177876) (lf 3260711) (lf 3260711))) (node (node (lf 2214797335) (lf 981896878281670732) (lf 2214797335) (lf 2214797335)) (node (lf 120410282221763) (lf 1053968763756265516) (lf 120410282221763) (lf 120410282221763)) (node (lf 129757942939812) (lf 909820591472197674) (lf 129757942939812) (lf 129757942939812)) (node (lf 3359067) (lf 6272640667264605274138) (lf 3359067) (lf 3359067))) (node (node (lf 53328528777233) (lf 1117021359509012586) (lf 53328528777233) (lf 53328528777233)) (node (lf 101553310987325458780586000) (lf 4832313398) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856929895) (lf 7453223270889304653832) (lf 62129856929895) (lf 62129856929895)) (node (lf 136348770959367) (lf 7674728331454972461094) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1630343) (lf 123154631229484) (lf 1630343) (lf 1630343)) (node (lf 12148170899) (lf 85766739165212) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 1117021358502264890) (lf 66526963769429) (lf 66526963769429)) (node (lf 3482023) (lf 8191102043237306908684) (lf 3482023) (lf 3482023))) (node (node (lf 1220629) (lf 128649974431755) (lf 1220629) (lf 1220629)) (node (lf 56630687899719) (lf 954862082686615596) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101321423) (lf 9150621006130030886998) (lf 15101321423) (lf 15101321423)) (node (lf 3522869) (lf 6051225692985136201750) (lf 3522869) (lf 3522869))) (node (node (lf 119307280507017) (lf 1008922873824018516) (lf 119307280507017) (lf 119307280507017)) (node (lf 12249124497688531386436) (lf 98960878813236) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 127008828350631) (lf 6124949611188743929864) (lf 127008828350631) (lf 127008828350631)) (node (lf 3514795) (lf 765703198936973344) (lf 3514795) (lf 3514795))) (node (node (lf 15235080355) (lf 810731499300421656) (lf 15235080355) (lf 15235080355)) (node (lf 14698586323) (lf 128649974579254) (lf 14698586323) (lf 14698586323)) (node (lf 958547) (lf 7969876220142187741192) (lf 958547) (lf 958547)) (node (lf 954846692946640920) (lf 7674755355251759988778) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 77978150488493595035746308) (lf 810733703893778460) (lf 8560226109981379395658) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 918817891968008216) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121510330671253) (lf 1053959967663112246) (lf 121510330671253) (lf 121510330671253)) (node (lf 958517) (lf 6051198665889813790732) (lf 958517) (lf 958517))) (node (node (lf 42334217707533) (lf 954862086109429812) (lf 42334217707533) (lf 42334217707533)) (node (lf 171531867422744) (lf 85765799723036) (lf 171531867422744) (lf 171531867422744)) (node (lf 1008925627905638552) (lf 1117012562409111624) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3227925) (lf 8560262104693537964044) (lf 3227925) (lf 3227925))) (node (node (lf 117108257235077) (lf 126450682773515) (lf 117108257235077) (lf 117108257235077)) (node (lf 57729796874311) (lf 123151745237036) (lf 57729796874311) (lf 57729796874311)) (node (lf 123709958095056) (lf 693629117257695240) (lf 123709958095056) (lf 123709958095056)) (node (lf 3227975) (lf 7453232285785140805654) (lf 3227975) (lf 3227975))) (node (node (lf 119857237680266) (lf 1117010363385823243) (lf 119857237680266) (lf 119857237680266)) (node (lf 1695823) (lf 918833287546896436) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 6124994647185017716744) (lf 1925227) (lf 1925227)) (node (lf 3359091) (lf 1044949469739221024) (lf 3359091) (lf 3359091)))) (node (node (node (lf 7158066364012550996100) (lf 1035913683047514123) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841543503907) (lf 1053925882802536472) (lf 25841543503907) (lf 25841543503907)) (node (lf 119311441748167) (lf 1117021358502264886) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147481) (lf 7453160222693544607756) (lf 8121147481) (lf 8121147481))) (node (node (lf 647199) (lf 98963563118603) (lf 647199) (lf 647199)) (node (lf 5033730115) (lf 1035913683047874588) (lf 5033730115) (lf 5033730115)) (node (lf 999920078253867210) (lf 8634058123372137234508) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178785) (lf 7453178241490100633620) (lf 3178785) (lf 3178785))) (node (node (lf 84023517438318590189256710) (lf 123154631229512) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 99135754527523827993837576) (lf 1117004865827602476) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638225093) (lf 765694407877148694) (lf 15638225093) (lf 15638225093)) (node (lf 3244369) (lf 8781587010278994346006) (lf 3244369) (lf 3244369))) (node (node (lf 120956816408716) (lf 1053965467436007520) (lf 120956816408716) (lf 120956816408716)) (node (lf 14966972619) (lf 981883682330198068) (lf 14966972619) (lf 14966972619)) (node (lf 1071985919098699946) (lf 7969687068957837836296) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3391869) (lf 7969903257133114802212) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074117765) (lf 9060286508) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238057828838834188) (lf 8486484142194890063896) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1777753) (lf 1117004865827602490) (lf 1777753) (lf 1777753)) (node (lf 2023663) (lf 891789696731185164) (lf 2023663) (lf 2023663))) (node (node (lf 3422773267) (lf 117656804573238) (lf 3422773267) (lf 3422773267)) (node (lf 46734412128323) (lf 8634058096983858167836) (lf 46734412128323) (lf 46734412128323)) (node (lf 1826911) (lf 8634085149367948017748) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 7453367392674450538516) (lf 3195179) (lf 3195179))) (node (node (lf 5972893719) (lf 1053954472051294284) (lf 5972893719) (lf 5972893719)) (node (lf 129207314800843) (lf 1117021358502264876) (lf 129207314800843) (lf 129207314800843)) (node (lf 57731273252903) (lf 972886379418288198) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490139) (lf 7969759136447480545306) (lf 3490139) (lf 3490139))) (node (node (lf 10625756950164884652048) (lf 136348770959472) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 123159329751244) (lf 119852807700534) (lf 123159329751244) (lf 123159329751244)) (node (lf 13503516619794991923246) (lf 6272640657369000624136) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 83571943768088) (lf 8560181054193896308774) (lf 83571943768088) (lf 83571943768088)))) (node (node (node (lf 9740205138888510980100) (lf 9329049644) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93091568025196665124454420) (lf 981870486713892892) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426865689) (lf 1035940071326974024) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227913) (lf 7674611223571009454092) (lf 3227913) (lf 3227913))) (node (node (lf 46731190542357) (lf 9329049654) (lf 46731190542357) (lf 46731190542357)) (node (lf 98531217821735768226848774) (lf 1035926877187244076) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 14967038159) (lf 1008926170815397978) (lf 14967038159) (lf 14967038159)) (node (lf 3178809) (lf 7453178242589612261398) (lf 3178809) (lf 3178809))) (node (node (lf 972861642219094152) (lf 1053958870366240852) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 114912724082885) (lf 1035926877187293236) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266394310) (lf 7969624018563054534664) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309929) (lf 891806189405683744) (lf 3309929) (lf 3309929))) (node (node (lf 1351717) (lf 963853888912719896) (lf 1351717) (lf 1351717)) (node (lf 14430134467) (lf 963882476215304246) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 7453376393276635529224) (lf 974899) (lf 974899)) (node (lf 963853888912556043) (lf 8781559999676346351658) (lf 963853888912556043) (lf 963853888912556043))))) (node (node (node (node (lf 1335429) (lf 85771235541020) (lf 1335429) (lf 1335429)) (node (lf 126455045701766) (lf 1035911484024471576) (lf 126455045701766) (lf 126455045701766)) (node (lf 990909030104334484) (lf 1035947767908483126) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147447) (lf 7305577262904345001996) (lf 8121147447) (lf 8121147447))) (node (node (lf 80999653353768227677749252) (lf 963869282075574283) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11585104750433446281242) (lf 1008892084880850972) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1117015867454554264) (lf 1053968763756265544) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3227927) (lf 6272568606372032331796) (lf 3227927) (lf 3227927))) (node (node (lf 117110136348821) (lf 9060614202) (lf 117110136348821) (lf 117110136348821)) (node (lf 57729259986953) (lf 136347495383084) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181492323) (lf 666609718516678668) (lf 7181492323) (lf 7181492323)) (node (lf 3408201) (lf 7305793441184017317910) (lf 3408201) (lf 3408201))) (node (node (lf 18143888236565) (lf 1035947767908483083) (lf 18143888236565) (lf 18143888236565)) (node (lf 7449747535) (lf 8265096207105371308084) (lf 7449747535) (lf 7449747535)) (node (lf 109412288176133265261609034) (lf 7453160220494521352200) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506547) (lf 7674593222366639472676) (lf 3506547) (lf 3506547)))) (node (node (node (lf 2483101701) (lf 1116978477548142599) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 918817894384107544) (lf 58827831877675) (lf 58827831877675)) (node (lf 135804250415303) (lf 117653516124218) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712122584) (lf 6051225687487578062860) (lf 16712122584) (lf 16712122584))) (node (node (lf 1695879) (lf 1116991672963498036) (lf 1695879) (lf 1695879)) (node (lf 97322144410151951708749891) (lf 8043699236229295472668) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 999919527894007962) (lf 9150593979034708475980) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326241) (lf 765693303332274196) (lf 3326241) (lf 3326241))) (node (node (lf 83573018345606) (lf 9060614216) (lf 83573018345606) (lf 83573018345606)) (node (lf 58829174317131) (lf 1117009263874179116) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906709701) (lf 909811794976522266) (lf 15906709701) (lf 15906709701)) (node (lf 3424597) (lf 765696601867157530) (lf 3424597) (lf 3424597))) (node (node (lf 2214846487) (lf 1117015862219309152) (lf 2214846487) (lf 2214846487)) (node (lf 16040845519) (lf 1008905280094470196) (lf 16040845519) (lf 16040845519)) (node (lf 7315742765) (lf 909801896485847048) (lf 7315742765) (lf 7315742765)) (node (lf 3506557) (lf 8560262117887677497380) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221798021) (lf 116557292929068) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 9150593950447406153752) (lf 7449468967) (lf 7449468967)) (node (lf 48934106603545) (lf 1117010363385823290) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162371) (lf 6272631652368769122316) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 119856096297014) (lf 12013707411) (lf 12013707411)) (node (lf 14295802051) (lf 1035913683719208988) (lf 14295802051) (lf 14295802051)) (node (lf 12913153249393756454942) (lf 9150621005030519259220) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375405) (lf 7969885233938512265236) (lf 3375405) (lf 3375405))) (node (node (lf 5972893717) (lf 112159515082828) (lf 5972893717) (lf 5972893717)) (node (lf 8634058123378647646346) (lf 918833285130797108) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 108203214782563847118798918) (lf 999913474740699216) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277151) (lf 7674755346455666966554) (lf 3277151) (lf 3277151))) (node (node (lf 2617548835) (lf 702645109585575960) (lf 2617548835) (lf 2617548835)) (node (lf 15034097868) (lf 7516667958) (lf 15034097868) (lf 15034097868)) (node (lf 131407344877774) (lf 7674593206973476683784) (lf 131407344877774) (lf 131407344877774)) (node (lf 83571943850008) (lf 8781559997477323096102) (lf 83571943850008) (lf 83571943850008)))) (node (node (node (lf 83572078723204) (lf 98965106638900) (lf 83572078723204) (lf 83572078723204)) (node (lf 99517749035156) (lf 85769423519772) (lf 99517749035156) (lf 99517749035156)) (node (lf 66526426767385) (lf 981901273039798344) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195149) (lf 7674728317161321299980) (lf 3195149) (lf 3195149))) (node (node (lf 83417800140907063963435012) (lf 4832313355) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 127008023044291) (lf 3892756524) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332690018337) (lf 9150639022727563657306) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309881) (lf 765694402843901974) (lf 3309881) (lf 3309881))) (node (node (lf 32437673631771) (lf 1117009263874179083) (lf 32437673631771) (lf 32437673631771)) (node (lf 112713566560397) (lf 918833285130944564) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266164902) (lf 5682263782215928414216) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457387) (lf 909834881834975264) (lf 3457387) (lf 3457387))) (node (node (lf 1315079681447600132) (lf 810731500642664472) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8043744303020015894674) (lf 1053954470104891446) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 811059) (lf 8781541966586139164680) (lf 811059) (lf 811059)) (node (lf 1008889888475185176) (lf 7969885260326791331908) (lf 1008889888475185176) (lf 1008889888475185176)))))) (node (node (node (node (node (lf 548869) (lf 1053925885017407512) (lf 8560226106682844512324) (lf 548869)) (node (lf 1482917) (lf 8264952076524132401176) (lf 1482917) (lf 1482917)) (node (lf 12544308436063486509076) (lf 1035944469373550646) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023603) (lf 8191291192222633558024) (lf 2023603) (lf 2023603))) (node (node (lf 614411) (lf 98965375107124) (lf 614411) (lf 614411)) (node (lf 3691421721) (lf 7527082315773431414812) (lf 3691421721) (lf 3691421721)) (node (lf 123709622509721) (lf 1117009263874179144) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244303) (lf 7969903243938975268876) (lf 3244303) (lf 3244303))) (node (node (lf 99516339626131) (lf 116553870163979) (lf 99516339626131) (lf 99516339626131)) (node (lf 1035945575865442438) (lf 123151745204268) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1585320401457250336) (lf 1053968764158951526) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3506491) (lf 972859988789952534) (lf 3506491) (lf 3506491))) (node (node (lf 85231410240267290920763402) (lf 1008923973335646294) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 130305886822541) (lf 1035926877187407924) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500755017) (lf 7674512142180183867400) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342703) (lf 1044943972181000224) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597575) (lf 954848891969896476) (lf 1597575) (lf 1597575)) (node (lf 1908903) (lf 1116976278525132824) (lf 1908903) (lf 1908903)) (node (lf 48934106488855) (lf 1053965465221333046) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 8559955859918876213260) (lf 16712130791) (lf 16712130791))) (node (node (lf 112159649513604) (lf 1008905281906409524) (lf 112159649513604) (lf 112159649513604)) (node (lf 4094124077) (lf 1053928081825677340) (lf 4094124077) (lf 4094124077)) (node (lf 12765696389844703002650) (lf 7896161338824648720460) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195163) (lf 8191029990041315360788) (lf 3195163) (lf 3195163))) (node (node (lf 7822230218758660702340) (lf 112159514787912) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 48933166948361) (lf 128649974579244) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859779) (lf 936825696562053132) (lf 1859779) (lf 1859779)) (node (lf 3293515) (lf 7674737329858134196246) (lf 3293515) (lf 3293515))) (node (node (lf 10478020867438799962132) (lf 1117012563415990362) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 7449731143) (lf 8265105214304626065460) (lf 7449731143) (lf 7449731143)) (node (lf 131407411962059) (lf 8781325793804024987656) (lf 131407411962059) (lf 131407411962059)) (node (lf 3424633) (lf 7453367401470543560740) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483200005) (lf 98959536521227) (lf 2483200005) (lf 2483200005)) (node (lf 128654337392778) (lf 8486457120597125791768) (lf 128654337392778) (lf 128654337392778)) (node (lf 122609976533143) (lf 7516782650) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007675) (lf 7453178237092054122508) (lf 1007675) (lf 1007675))) (node (node (lf 2214731785) (lf 4832280587) (lf 2214731785) (lf 2214731785)) (node (lf 13624729795) (lf 8486457122796149047324) (lf 13624729795) (lf 13624729795)) (node (lf 15101305045) (lf 1117004865827897420) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 972858889278324756) (lf 3162407) (lf 3162407))) (node (node (lf 18143619768341) (lf 954875280517398604) (lf 18143619768341) (lf 18143619768341)) (node (lf 99740291233317385788735498) (lf 1117012562409111596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129757943185572) (lf 114357464334368) (lf 129757943185572) (lf 129757943185572)) (node (lf 3408215) (lf 972862187813208090) (lf 3408215) (lf 3408215))) (node (node (lf 18144022470681) (lf 1117019160754192486) (lf 18144022470681) (lf 18144022470681)) (node (lf 62128917192781) (lf 1053941276368257076) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726093) (lf 6272631650169745866760) (lf 15906726093) (lf 15906726093)) (node (lf 9328574471) (lf 8191120071929467584550) (lf 9328574471) (lf 9328574471)))) (node (node (node (lf 1122439) (lf 119852807585803) (lf 1122439) (lf 1122439)) (node (lf 3959840803) (lf 810733698323677212) (lf 3959840803) (lf 3959840803)) (node (lf 48934106505241) (lf 1053968763756265530) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293443) (lf 7305658327697637818380) (lf 3293443) (lf 3293443))) (node (node (lf 12013756563) (lf 126453166161974) (lf 12013756563) (lf 12013756563)) (node (lf 954875284410613892) (lf 98959939239980) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15101321435) (lf 8634085150467459645526) (lf 15101321435) (lf 15101321435)) (node (lf 3424565) (lf 7969930269934786052116) (lf 3424565) (lf 3424565))) (node (node (lf 84628054144109948558278664) (lf 963886877818667092) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 42336231399437) (lf 1053941275965177908) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407277777063) (lf 5460866824533992112136) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440993) (lf 7969930273233320935450) (lf 3440993) (lf 3440993))) (node (node (lf 15235063971) (lf 8633778871607937433624) (lf 15235063971) (lf 15235063971)) (node (lf 6107586627) (lf 119852807815222) (lf 6107586627) (lf 6107586627)) (node (lf 1657386792527921232) (lf 7305793433487435923464) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 83572212318232) (lf 7674728333653995716650) (lf 83572212318232) (lf 83572212318232))))) (node (node (node (node (lf 286739) (lf 1116976279800709144) (lf 8191327255104513048646) (lf 286739)) (node (lf 56628540203047) (lf 9150395792063801491480) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510599237829) (lf 981902372551442486) (lf 121510599237829) (lf 121510599237829)) (node (lf 135255098540210) (lf 5534689831825006821388) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1663115) (lf 918833289090400308) (lf 1663115) (lf 1663115)) (node (lf 171527438237720) (lf 8633886960198017777692) (lf 171527438237720) (lf 171527438237720)) (node (lf 136903762026649) (lf 1117010363385823304) (lf 136903762026649) (lf 136903762026649)) (node (lf 3490067) (lf 7969930265536739541004) (lf 3490067) (lf 3490067))) (node (node (lf 99516339658901) (lf 119852807700491) (lf 99516339658901) (lf 99516339658901)) (node (lf 57729259987013) (lf 136347495350316) (lf 57729259987013) (lf 57729259987013)) (node (lf 123709890961617) (lf 666607519493423112) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457347) (lf 7453223278585886048278) (lf 3457347) (lf 3457347))) (node (node (lf 120407060603027) (lf 1053959969877868630) (lf 120407060603027) (lf 120407060603027)) (node (lf 8707854109071898132620) (lf 7896125296833490157620) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1908967) (lf 5682272789415183171592) (lf 1908967) (lf 1908967)) (node (lf 3457393) (lf 1044946171204288544) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1335443) (lf 981870486713761803) (lf 1335443) (lf 1335443)) (node (lf 1908873) (lf 981868287690866712) (lf 1908873) (lf 1908873)) (node (lf 103367511432038939215151174) (lf 126451354222646) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 6051207673089068548108) (lf 16577781975) (lf 16577781975))) (node (node (lf 385041) (lf 1053941275965161483) (lf 385041) (lf 385041)) (node (lf 4094009373) (lf 963856087936204828) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066955) (lf 8265105227498765598796) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473693) (lf 6272586620770541846548) (lf 3473693) (lf 3473693))) (node (node (lf 47832447000599) (lf 117657073008712) (lf 47832447000599) (lf 47832447000599)) (node (lf 57729796874249) (lf 981896874993221676) (lf 57729796874249) (lf 57729796874249)) (node (lf 15504007331) (lf 891794098334777364) (lf 15504007331) (lf 15504007331)) (node (lf 3440973) (lf 7674755344256643710998) (lf 3440973) (lf 3440973))) (node (node (lf 121506572181645) (lf 1035951066443415563) (lf 121506572181645) (lf 121506572181645)) (node (lf 14966989007) (lf 9150548929844295155764) (lf 14966989007) (lf 14966989007)) (node (lf 1071986469458690218) (lf 6272586614173472079880) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3187075) (lf 7969885242734605287460) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 9328574508) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 8265105198911463276568) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076770979996205891734) (lf 1008918473160097850) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1941725) (lf 747674506507845644) (lf 1941725) (lf 1941725))) (node (node (lf 1543675923) (lf 116557292929078) (lf 1543675923) (lf 1543675923)) (node (lf 15235375299) (lf 9150548916650155622428) (lf 15235375299) (lf 15235375299)) (node (lf 14832803997) (lf 9150548947436481200212) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 7305676346494193844244) (lf 3309863) (lf 3309863))) (node (node (lf 48930482233367) (lf 1008918476045942860) (lf 48930482233367) (lf 48930482233367)) (node (lf 129206375243971) (lf 126451354222636) (lf 129206375243971) (lf 129206375243971)) (node (lf 1892455) (lf 972870985852846122) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 7453232287984164061210) (lf 3391835) (lf 3391835))) (node (node (lf 10625473221738958618640) (lf 1117021358502264843) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 101553901283135817486237712) (lf 112155286782006) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856929839) (lf 7674584199774221926408) (lf 62129856929839) (lf 62129856929839)) (node (lf 702645113813434392) (lf 7674737338654227218470) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 1122313) (lf 126450682658827) (lf 1122313) (lf 1122313)) (node (lf 98968060313746) (lf 918820090991181852) (lf 98968060313746) (lf 98968060313746)) (node (lf 53332287332377) (lf 136347495825466) (lf 53332287332377) (lf 53332287332377)) (node (lf 3514795) (lf 7231889365801174908940) (lf 3514795) (lf 3514795))) (node (node (lf 46731190509587) (lf 128652189450294) (lf 46731190509587) (lf 46731190509587)) (node (lf 56630151012419) (lf 963869282075574316) (lf 56630151012419) (lf 56630151012419)) (node (lf 122610245099727) (lf 9150639020528540401750) (lf 122610245099727) (lf 122610245099727)) (node (lf 3359031) (lf 6125012669280108625942) (lf 3359031) (lf 3359031))) (node (node (lf 119307280490633) (lf 1008922874092453972) (lf 119307280490633) (lf 119307280490633)) (node (lf 12249124497688531386380) (lf 918833285130829876) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 135805726941351) (lf 7231754255613330292744) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359079) (lf 891803990382395424) (lf 3359079) (lf 3359079))) (node (node (lf 12013887651) (lf 83566507950104) (lf 12013887651) (lf 12013887651)) (node (lf 14295916739) (lf 7516782646) (lf 14295916739) (lf 14295916739)) (node (lf 1007735) (lf 8191237149027105013768) (lf 1007735) (lf 1007735)) (node (lf 954846689523597323) (lf 7969903260431649685546) (lf 954846689523597323) (lf 954846689523597323))))) (node (node (node (node (lf 1106053) (lf 810733698323546123) (lf 8191327260602071187536) (lf 1106053)) (node (lf 10847144912193109417990) (lf 954846689523843096) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 990910679573217476) (lf 117655261069366) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023543) (lf 6124985642184786214924) (lf 2023543) (lf 2023543))) (node (node (lf 24740957888517) (lf 954862082686615563) (lf 24740957888517) (lf 24740957888517)) (node (lf 33539064422427) (lf 85766739247132) (lf 33539064422427) (lf 33539064422427)) (node (lf 9150593986187843240088) (lf 1053965465221333064) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3293461) (lf 8781623033578455236620) (lf 3293461) (lf 3293461))) (node (node (lf 117110136316053) (lf 126453166161978) (lf 117110136316053) (lf 117110136316053)) (node (lf 44535120453641) (lf 126450682773548) (lf 44535120453641) (lf 44535120453641)) (node (lf 123709958062288) (lf 74775045341192) (lf 123709958062288) (lf 123709958062288)) (node (lf 3260743) (lf 7674593214670058078230) (lf 3260743) (lf 3260743))) (node (node (lf 981870491076804746) (lf 1008926172358901850) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5436465227) (lf 9150503893848021368884) (lf 5436465227) (lf 5436465227)) (node (lf 59930564976683) (lf 6272568599774962565128) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391859) (lf 1044953867785797664) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1089541) (lf 1053928084040663068) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 83570400493592) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311441748119) (lf 136347495825462) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121032793) (lf 7674521151578461880332) (lf 8121032793) (lf 8121032793))) (node (node (lf 647215) (lf 98965375549492) (lf 647215) (lf 647215)) (node (lf 6644342851) (lf 85769423749148) (lf 6644342851) (lf 6644342851)) (node (lf 999920078253867162) (lf 981896876469731404) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211553) (lf 7674539170375017906196) (lf 3211553) (lf 3211553))) (node (node (lf 84023517546408279848181766) (lf 126450682888203) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 99135754527527676485877768) (lf 963886874261880876) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638225061) (lf 936831193717538838) (lf 15638225061) (lf 15638225061)) (node (lf 3342673) (lf 8560262110191096102934) (lf 3342673) (lf 3342673))) (node (node (lf 990878240020267148) (lf 123154631360608) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16040714443) (lf 9150566944242804670516) (lf 16040714443) (lf 16040714443)) (node (lf 1941613) (lf 747672307484590088) (lf 1941613) (lf 1941613)) (node (lf 3416479) (lf 8560199067492894195748) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 9328721964) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856010252) (lf 981868289167409176) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 53332287348821) (lf 1053958868151468090) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023647) (lf 909804095509102604) (lf 2023647) (lf 2023647))) (node (node (lf 82814444134824463330082835) (lf 117657073008694) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 46734412161093) (lf 9150566931048665137180) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690034775) (lf 1008922872280514644) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244331) (lf 7674728321559367811092) (lf 3244331) (lf 3244331))) (node (node (lf 18143619751945) (lf 1053954470104891403) (lf 18143619751945) (lf 18143619751945)) (node (lf 8043708269824413548682) (lf 136347495825452) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 56631493189671) (lf 1044943973456347206) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539291) (lf 7453367395972985421850) (lf 3539291) (lf 3539291))) (node (node (lf 10625756950164884619280) (lf 702645107706527768) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14027440332) (lf 123151745237046) (lf 14027440332) (lf 14027440332)) (node (lf 16040943847) (lf 7231871349203642138632) (lf 16040943847) (lf 16040943847)) (node (lf 83565836697611) (lf 7674755353052736733222) (lf 83565836697611) (lf 83565836697611)))) (node (node (node (lf 9740205143286557491204) (lf 136348502523948) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 99517816152213) (lf 1008892084880769052) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769417) (lf 112157702848584) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260681) (lf 7969759128750899150860) (lf 3260681) (lf 3260681))) (node (node (lf 46732801155093) (lf 136348502523958) (lf 46732801155093) (lf 46732801155093)) (node (lf 98531217821735768159698950) (lf 1053941275965161516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1008928926708973774) (lf 9150593986731289870426) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211577) (lf 8191048005539336503318) (lf 3211577) (lf 3211577))) (node (node (lf 118757524684936) (lf 116557293158484) (lf 118757524684936) (lf 118757524684936)) (node (lf 130306155323595) (lf 1053941275965210676) (lf 130306155323595) (lf 130306155323595)) (node (lf 9076870068535266394278) (lf 8559919828922833928200) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359083) (lf 909820588183601184) (lf 3359083) (lf 3359083))) (node (node (lf 29140078338053) (lf 1116976278525018136) (lf 29140078338053) (lf 29140078338053)) (node (lf 14430134419) (lf 981896874993221686) (lf 14430134419) (lf 14430134419)) (node (lf 1007699) (lf 7674737322161552801800) (lf 1007699) (lf 1007699)) (node (lf 981868290710913048) (lf 7969930282029413957674) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 1597573) (lf 85771235573788) (lf 1597573) (lf 1597573)) (node (lf 1368229) (lf 1053925882802389016) (lf 1368229) (lf 1368229)) (node (lf 990910679573102740) (lf 1053962166686400566) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7986798679) (lf 7453151215494289850380) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000833945388945089052676) (lf 981883683873701940) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11585104750433446215706) (lf 1053928081825644572) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1794139) (lf 1117019159478976584) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 7305586274501646270484) (lf 3277079) (lf 3277079))) (node (node (lf 117110136283269) (lf 9329049658) (lf 117110136283269) (lf 117110136283269)) (node (lf 48933703852101) (lf 116553870278700) (lf 48933703852101) (lf 48933703852101)) (node (lf 6913024067) (lf 666609718919331852) (lf 6913024067) (lf 6913024067)) (node (lf 3424585) (lf 7453367393773962166294) (lf 3424585) (lf 3424585))) (node (node (lf 18143888236557) (lf 1053962166686400523) (lf 18143888236557) (lf 18143888236557)) (node (lf 5302214727) (lf 8486457135990288580660) (lf 5302214727) (lf 5302214727)) (node (lf 109412288176133265261609002) (lf 7674521149379438624776) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539315) (lf 8191102056431446442020) (lf 3539315) (lf 3539315)))) (node (node (node (lf 4630585349) (lf 1116978478555529244) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 9150503878454858579992) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311441649815) (lf 119852807815226) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905708339416) (lf 6125012663782550487052) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 13825556614) (lf 9060171830) (lf 13825556614) (lf 13825556614)) (node (lf 13356277955) (lf 8265060165114212745244) (lf 13356277955) (lf 13356277955)) (node (lf 15101305051) (lf 1035940071998275660) (lf 15101305051) (lf 15101305051)) (node (lf 3195173) (lf 882786895388737556) (lf 3195173) (lf 3195173))) (node (node (lf 963853893275631750) (lf 9329049672) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 50032947060803) (lf 117655261069356) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906709669) (lf 909811795379175450) (lf 15906709669) (lf 15906709669)) (node (lf 3473749) (lf 882790193923620890) (lf 3473749) (lf 3473749))) (node (node (lf 6375612447) (lf 1053968763756265483) (lf 6375612447) (lf 6375612447)) (node (lf 1712209) (lf 9150593965840568942644) (lf 1712209) (lf 1712209)) (node (lf 7584194637) (lf 936823494652723208) (lf 7584194637) (lf 7584194637)) (node (lf 3539325) (lf 8781623046772594769956) (lf 3539325) (lf 3539325)))) (node (node (node (lf 73735) (lf 116557561364524) (lf 73735) (lf 73735)) (node (lf 1466419) (lf 1035911484695953432) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 1008926169741606970) (lf 53332287348809) (lf 53332287348809)) (node (lf 3187075) (lf 7453223273088327909388) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 123154362794038) (lf 14161191059) (lf 14161191059)) (node (lf 14295867589) (lf 9150620974244193681436) (lf 14295867589) (lf 14295867589)) (node (lf 12913153249393488019486) (lf 1053958868554301524) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3457325) (lf 8191246162823429537812) (lf 3457325) (lf 3457325))) (node (node (lf 2214797321) (lf 1117004866834595916) (lf 2214797321) (lf 2214797321)) (node (lf 8634058124478159274122) (lf 954862082686631988) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 108203214755541699262988326) (lf 1044949471014486096) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3318163) (lf 7969903251635556663322) (lf 3318163) (lf 3318163))) (node (node (lf 2885984291) (lf 7526974227183351070744) (lf 2885984291) (lf 2885984291)) (node (lf 1728595) (lf 136347495383094) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 8191102041038283653128) (lf 62129856913489) (lf 62129856913489)) (node (lf 83566507786251) (lf 7969930279830390702118) (lf 83566507786251) (lf 83566507786251)))) (node (node (node (lf 1138699) (lf 98959670804491) (lf 1138699) (lf 1138699)) (node (lf 12148048020) (lf 1116978477548273692) (lf 12148048020) (lf 12148048020)) (node (lf 123709622509781) (lf 1008922871206674504) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260685) (lf 7453376395475658784780) (lf 3260685) (lf 3260685))) (node (node (lf 83418980732527781374738436) (lf 9328721978) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 127008023109831) (lf 4832280620) (lf 127008023109831) (lf 127008023109831)) (node (lf 53332689952801) (lf 1117012562409291866) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 882787994900365334) (lf 3359035) (lf 3359035))) (node (node (lf 32437539397651) (lf 1117009265149542484) (lf 32437539397651) (lf 32437539397651)) (node (lf 130306155323589) (lf 954862082686779444) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076870067985174806694) (lf 666607513789169672) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506539) (lf 936856480001851424) (lf 3506539) (lf 3506539))) (node (node (lf 12148056227) (lf 7527082313574408159256) (lf 12148056227) (lf 12148056227)) (node (lf 1744981) (lf 112157702848566) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 7674755336560062316552) (lf 679987) (lf 679987)) (node (lf 1008889885857349643) (lf 8560181070686570725444) (lf 1008889885857349643) (lf 1008889885857349643)))))))
set_option maxRecDepth 524288 in
private def p30815 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1db43aa474b8eda1d2a3a0c76d0e811cce3b687328d631db435842bd8f220af23bec7910ef91dce3c887728e631e4439847218f221c82335c7c10cd51dde3e087768edf1f043b7470b8e161e1a3b0c70b0ec11cde38587368ebf1d7c3c247758ebe1dd237ec75f0df91b163af86c48ebb1e0c3ae46fb8f061bea35dc7830d7519863d886608d7f1ec435f464d8f7e19323cec7bd0c991e6e3da864c8f2b1eec32646018f3e1802387c79d0c011a3e3cd86008cd71e5430042bd8e1e0af206bc68f01ad005633580148ccf199c00a46638cc60052330c6610029197632e8014a1bf031c02f90dea157018c85550c381a6018486151078376441a86ec64521b9426e314909aa08701b48214357811e0d5a053c089014d0d66047835886bb023c1ae421d80d60872121c08d048540ce0469032848f0234123430380da0c0a09ec069027905060348140828701a40a140a581120292051c089014502a604480a8827f01a409f41938116064a0c8c08b0321065e0458196860b01b4182430780da0c1a180c06d060141661639058a21f0e14328510d809601f2885c4d1036544262e48650a1bf437c0385107810603440ce8186a1d7140419690eaa20b171c32846df8f221b7a881c5250b651b6636c819f033a387a36cce5703423b0a184c06d06111aa636c86a8a2030704367c2810d9d1ca638587288d4b1ebc35250ff84c60a9481a468980a201f205cc689017143f61d680bea1f70ebc05f50f980be42a287bc7110ce143d636d81d6a1c70ae487147158e2a02e2855c259215543ce38987238f621c8a878c08d017d0d6e047835aa1df06043e950cd8172433409a435f811e0d7a876c06b017d43ae03c90d503ad439e1cb805f0572439a874c05f21cf0c5c179468d8d1a02e2872c05f029604d2871c599068d434616085448ccb017c33250c78296431a341c683017142b685682128f2f1edc3cb8600a16f017c01e80708d9f017c868875f0d9e08440078005216d434602f86790d42434238ac715042d42fe00a80b9217e1982870c069087604fa38dc70b0e351a1634280b8a1bf43540e750dd87ca135c25347018f6e1c02863c05f018e06f40e781330db71a7435c46d98f061b62340c6db0ebe1a02564c089218d279e4f38a0b174203d454749e793ce03cc07b8ac893cf292407c89e6a1b719343d287b70f6919be33787408e9f1edc3a747a78f521e9a345c68b01711cee3db873a8f671ecc32650d9876202fa369c7af0da51b2e3d086caa1ab1ae433ac7a10ce9432e03080b9219a04e237fc7c10dfd19f63d8867ca06b180432690350f291ee63dc864ca18f015405146d58f621b5238ad0cb0d951b1e03190d48cd3022402580a28cbf1b1c367865f0cd219c438c90c68d0f1a1c05c466581721a0c343865f0cca19c438a90c7a18e01d286bc7a10e2943560f08212a1a70ae421682f6a1a301c40018132a19f023c1d580bea193432405c469d8f421a72866c69d21971e8434350c98d12417c09950c7800e0bca34cc7af0d3142a603880b9215219c2862c7830d5142d685a86c6a187070409950c18f5e1b1a353c7b10d4d1c463d78710a17f1ec434250bd8d6a074285dc1cf217302e485486b4832b022c0ca469f8d3e1e0c36650b7826601c434c90b58f5e19c2859c6b70d271ec43494245811a0912858c6690d9d1de63db8778a15f032c0e750ad8d9e02e4334868a8333022c0cc50ab83c208420ccc0e1033142a63d78682a14f164c31d478f8bc619b6336878ea14b0efc1c450a3840e09e2850c08b0331427e23b83c90b1241ba84ec4cd082d426e240863c83db07ac0f6860e8cdf19bc3d650998792140a84bc1cb0a09425630c85870c71424e0c081a6a12316dc328508f8c3e0bb421750898c9a141c84487b4a11b079c01a44898c52122431e508b823a1062377c7c10ddd42263db8764a10f0fac241905b899e044420c46e78c9a416c3735085822e09ea841c4c30ca11e663cc8600a1031ab439ec7a90e791d363a687c10d551a8e33786a28c4f189c31d507f8eaa1db4383507d8e7241ee3e0874ca0f318043a887a90f3141de21790758e721d163e08744a0e71ea43735071899a172416f8388a0df18e428187a70f521d9a836c5450c9e105a835c61308b20f842005069803600c41735067811e0ecc163835e9f0b419c7c283151f25419e19583191f0541968328e05062a37e2832d0631c120c646fb506386560c4c6fd50618e2e417e3c1869ea0bb02ec05e8034a0b71ea43dc41e783ca079c307505980da0ecc1805057877a02fa82ac6030c121132829c6270c7d41463168cea8eb31ebc3ac504f8c4a18f2228c3af07b5112e228860508954136103854ca08b023c1609044a0970eb4824c06d057e0c0a823c3ad07b501f6033807ca08b0dd41d58356a0870eb4180504187ea0fdc306903f84f2080e1058203006940f62688650a07719141a085bb2073129481bc64d0e9a40d63e087b2a06707a412150318c8a16ec1a085a084a30944817c64d0dbe1e443dd502d89921942815c645068212aa0c9c0e9032533366668cd708b633a2666c46108da3332814c3ef07e200d2813d0270b7a081c5e35027840e2be2812c64509ae0f9425250238b7e0db2810d02117ca11dc608502188c211945f446398c2218e280fc3c5079232f280ec2ed0665) (ReplayFast.packedGroup 6 0x66c0e747bba2023c0a36bc069017d1b5685b807100f200dc01f803b0daa2b24115819b014e134436b87bb21ca40023ddc08906620cbc3dd806901b23e6c09e816b1f151eee12c910122351b5e7728ed5065e44c236ac0891e1e3dac0348f9b0336028a15ec6a505790bae12c808500c61b5c36a86750d961a1403880790d8e0e5401f803905d6153c73d90491cfd0b562e385b2857b03440d0865d0312027c07f851f05de0f9c16a82bc8f6b171c81e45d18db617446d887b51dea1eec6e64e018bb2196a3ddc0b51e8606fc7b0806704b208a41178f4b1ec61eec82b90fb1eca3d742a991649b9b3d0c033825903c2021403182291e961eec05f8f9b072a066c34286690daa391c124823e8f770224723824922b21f640b48eb48f6b1ed40de8f428f6b1ed47a181cf05021eec35c47b5833619a472382810f6917462e88dbd0376096488c8d9d00d239a46b8819f0d023e6c6e6802d017608ac70081bb04b2073c35c86cb0d8e153c2aa83031be939a60dd80891cd23e6a2e8c2590ba202447e590bb0d0208a47b581bb00ce3dac7cd90eb02d205b40d88fb5045e3edc411863706560c9418c88431f663e9c7d59053209542ee04890ba9f9709647e58681221d42f634c90bca23f14942a2510f84523c3e88c8f0e9f97067c88e4e8ba2923a822e8cfcb0ba2395c0dd8067010a42ec7cd80bb21d605a40b681b11c3e3a1c0688229045e397c745882322b60c6473f50eb805204f285dd14d0db117460338089017e0e5412c90bb0376070c7c6905721f60ee47c88f891f02156436386d10e1617442ef822f1f1d42ee0338089009619a40cd8f9b014e13440d980d9223e04f27e5d12301123d3c0338e6922323c0c7cdc259010a018c05f839521753d3e0dd81c11e051ed67a7825903c209243da4f4f84523d2a734c19b0cd2028c6de8053033a361236dcf4f0db6376c7cd8e691ee206ec7e5803921bd3f760608fd9807201c27e5c19f1ee13e6e36d8ddb1e9e3dc47ec8fdd007a00fc01d8f9b1f963b3456490e3035e19427eec1bb21bd3f6e26686509fb3066c0ce8ecd1f83014c05146db9e9e3f047b886db1cd2459c061819f03763f5e02182490cff19fc04e46db9e9e3f047b8804b221a1b6c0658fd71e2a0e0e1c1910f014d3c5602590ea8db708a47cd80890376019c8b6916904b63f748b88ecd02d205bc78a8fd901a61b6c7ed517183be0344023827301fa1a4434b86a50d8a441c11b81f8a2d345b4044806722e23b340b48f1522d20e5405f517183be0344023827301fa45be34b86c503f545b60cd86689fb7415c7ed516b824604ac06e8278a2d306ec0418061217545660209158a2cf08a47cd51658bbe1b1c2e8870b0da1458e06c8142a2c3156436386d10e1617528afc66d0d1d457603490d8a2b7078412c8063008e03f434890c10cba1b1c158854f0605456612486c081fb011c13980fca2af00e40cf90dea2ab450c14d513b877244ea15ec2bd0d1d454e01b805300aa01c47688fa10ce6077413986bf03f5430e14090c30d3e085a8a8c16900f9453e2a08e8aa29b05a4893514ba1aa0742892d1252155452614090c28d030924340514784c60a6a8a2c36b013d0e0e0d783830149450e37f87b2a2830afc21c8300a27f17241c446db89fa10940e886db026944f63848600a277111c184513982b63b0c0a2913782a2449c78146a9830e1aa412051358cea01d2899c3bb209144c61c08ee2a25f132c328512d828a4432895d1191e5d44a6316865aa24f036409e51258d9a1bec1475123a23238d2890c3bb017d447e0b4911da2323c0a88dd10f1e5d446614090ab0d3e430a88bc74b0e1d445634c90c2a22706ec33fc67f0d76073a888c1bb033a00ec86f50fd8702029a340c04303be0274340823ea1d719a4874d10b014d4396871865085870b14161860ea1c701541c380a6a1a7029c856c3870ca1419631684eb0cb51b060ef8273047e07e436086d6a0c7057c86f50238f3a1dac28147c18a7e19423dfc7330f391ef61f182d70801013e027807c8f6b1ed411f47bb8d9642aa3dbc14b21851ed636b86cb04211ec602f90ea8f5f018c856471580c61c523d4c04d00f9197e032865e8f43021c871479f8742434a3cdc58120c91e6603690fc8f2306f48724787873243a23c2c32d20c501d602f807480e3017c038407780be01da039c05f00e501e602f80788b43190c2d045a38c86168a2cfc6430b3d1676321859c8953191425444a58c8a12920c3c083030d08460318210847f021411f4189810606220c6c08303190bce03282f2813b020404e4345810e0d12178c06505e10bde03282f685eb019417a418b8106062a10ac0630429086603182188427018c109421780c6085a09cc061027104d60308134826f018409b413380c204ca04fc081013d1e0e1e3902284eb185413a44078c26101a202c6130809100e3098402848302141204347810e0d1a14dc647053512ae32284aa894f191425342a38c8e0a8a150c64705410a7e323829e853b191c14e44018c2610023b6c7a90f311d263d487488e3f1ea438f46f38f521bca396c7b70f351c363db872c8cc71e8433146f98f421be2360c7a10d811a563d086948d071ebc341465d8f5e1972384c70d0e111bb638686ec8dc71c3437146b38e1a1aca06bc76d01ad1dae3b6876a8eab)) (q (ReplayFast.packedGroup 6 0x262e4e085bf010e020404289bf1316172c49bc5a10efe1ccc49b498b8546196a4b8c36f0bbe168249bc36f078a24da2d2c5a50ca1200e2f689af0db2020c04386d5095212ac4b884d507be0f944c5862d08fe1124288904b082d1b660418087097e131c4e245ed8106021c2f686d910061c1c3aa89c10b7e254c26184cd138b267436a8970900717b43258802922b1bfc35548ab91561eca472c7b304c622ae37f82a0906b436c31c48038106021414f89148bdb17b436cc6d90ca117b648a85ed054e21ba2f6c6470106021414f8083010e1c1c38487550c9a184c2f68971095613044ce47bb84c60a8236cc6d913811b9e0f182468db316dc36c86e70dae17244a946d7810e020436b46e78b6e021c04287310b8a21bc4df86430b4617ac37387948f6321bc373c2a712291b662db808701021dfc39985c90db11b6e3d3877a854718944e288e50c0e2454151808301020a2c1448803115609ec076810f10de20d415781aa8547099404180850d561bfc15146d992a61b5e1e3836e8dab0f8c25546d380c61c6486b90b10d0e002c10946c1810e0e8c34146a989a202fc04481b48d4b130c25d46a18ee61a3a34dc2b9063a1a5e1798693a1ee01d2348c061085a1e7c83081388d0314ac2d645d1899606e2277c03f06220bcc223d0f700e50e0e02580a4857b0ec42ee428389de0fcc25a41f981c206420c9c4b10325060e293803481fb0fcc25f84e3096902d62e29102808f06440ca80e9096900ee01d8047016a37940af8f76816b05147bb81590f523b42023c03b028a03f402380c7226e0e0a023c0fd008e00ec0a280b503060a0c6de4183807605143d440b584b207e4114814500fa012c0c180b501860af207ec0fd0076057c89c438382b6057c76140fd8076051407e8dbd03f20a0e0a691271b39092e267865083f336f40ac8d8481fb011c01d81450f5203f47a181591d6903f61148259225a1b6405a86811d9205647b540b59c3e056472b40478076011c6ed815f1ee102ae16582c90c1d011e01d81450f5200ec76681591ee100ee05a803b008e37940638f76808f00ec05a80ab015a02bc36d8f77008e032c7f680c31ce6012c1c140479eee3d4c6a58d4d00c63b4411480d1033a3e840ee804701fa09cc34886970d4a430432e86c5220e06241f381dd0422084c28f81f904ca0a9c141913d053500ee05a824b018e3d0c05a824b0182031c72b80b504960324063803b00a60e0c7c4403b816a092c36d80890192031c0f080ab015e018c7618f8901a200ec88e915d0f323e447c085590d8e1b2433082b31efa0bae02b90fc85630b0c173424d875a0c0a125c0b5049636c41268e4701863d0a126c04b1e2a3d0c06583831eb9092e05a86db04960934175804d22a20ac21c0c4cf03690bbe1f58416849b092c12680531b7a032c1c18dfe849b014c8a88053223a032c1c1912a8497093412582eb9ae2030c6de424b83c202ac05680af00c61b640c180d10d52191c14c829704520af40618d231cbe011c07e86c10d22092c35290c10cba062485586c707ce188428f9034857b395c8ac8f6a8563448c061911c849b02c405780891e2a36f40658dff223236748ae87991c0645846fa41d18eda1d4425241839d86030c70f40b5816a1b6c0c18f5303a239cc7bb823f8376455a0e8c2b1047e3b447a98089049a06bc7bb81d1216e01c47d0803f21ca3f920e8c1bb0106018c33886770cea1a6435d914903a23c6403486d7072a1a1c12e8ff522ba415c7f684ff1fe10ac67a9819b049a39cc0cf8f76849b454c051423f9ea644447bb4183816a1b6c6f28f53047e39cc1148fa1049a3c640c1804303ba09cc0d0916f01f909361148fa1008607741178ff30106018c069828122921a6c350866121620ac4108821504ba153c2aa8ff51fd609061dd8302847f37940258669014e073e26891088307453476840fd81a203f205ac6db0ba202d40c18e47007234fc69e825903c201c433890c10da642ac120823f054e099414e824d2285060e05a8183039e022412c90c121561b1c1408f431dea06fc36b8f61077a0ee47b285591eb5060e0448183039f19c485b807100f23d2c01b803f014e3d5c1c08f5d065e08ac7b1418384b2021403190c10d0642ac1ca82810dae3bd205ac1cf038606ec12c81e1010a018c05a8f4f1cae3e3401c80710ce2430436986c70482153c0c1865d0cb20ac47c8855922763e0205ac1cf0112070c0dd80b504b23d3c7c680690dae415c87d83b91f223e247c08559062e197c36341cf8daa096404280631b9a19c433b90c10d061aec36383950a9e1eec36b8029027a073c01f8039007639ec72b8e1f03ae05ac74387b109fa3a14744904b0cb239fc1d38e8c839f078412c82eb047e373433890c12156090432382970f76018c0428683072a1b5c0148143027a1b1c31086770df61aec33986930cfa0a640e79157049209346a282bd1d8605ac7c58f6b1a8a08ac7c78637052a1b9c13a41cf84b243043638063010a1a0c0f08e572222073c0eb8e1f02fe05ac32e8e8705de13f473f84471d111eee12c912322ae1eea6e6c07100f2373401f80391cf6448c8a7831d06620cbc73f8e871d0a0afc21f90429b9b42dc03880391cbd1b56044825900c6021436a86710d060e5436b86770d761a643dd8dcd22223a2a6e6c0530146) (ReplayFast.packedGroup 6 0x184432390e4a1e70aa430886470c9a1c2414e818111ba0a2413d88a2a1cb422c4344fcb8c22191c0f889a09f37023c045865c924f0e3c7cd864f011e02344e585b30c1609ec144892693973f2c4e585c110e13f2e2dc85bd10e93e6e7f7884e924f22dc2e088488cbb0fcc27884bc871f00a409e865d02d63d7c8728e91005204f432e816b127e3e6c0a18483090e115430886470176023c04482a903020f6c14e8709124e193430e85b711ea0e3c879493f84be0994131827b1101249e308808f01121c0c38487a70e7a193431c85b7071e249c4bc893f0f7a2572493c5890b7e249a7cdc029027a19740a1816b1f9643f232ec02902863f2c32e8f9b21fb23741448d4b11453e6e014814320023e6a87bc5bf0f3943ce2df88cca1d70a3c03886fd0cf1439640e82891a9620627cdc0290286197469e8f5f1d223e6c40e8ff303021bc27cdc0291f3604f2378c08901161bc475c4f9b82f23e6c1448819217708a413f4f9b84ca184432382a9030243923e1c08901160f8c23684030de33d1c0d18e4a8cbb00a40a18fcb0c223d7c7488647027a0514096808900fe0234015808b02d218b480086f11f360fac08b826f0c1e146c85d90eb04ca187414487c31032229c1548181053a3d1c6da8e4b1eaa1c0c0e6803900e21bcc3b68671050a0f9c1f481e10cb943ae3088647103a2204154818104c6439614e87092122193285dd0bb11c2436e23b88c8a1770a24453847711193e6e07686110c8e19442db8f9b1fe6099486d90bb1065436e308864708da42ec41450cd8e120a727cdc5b70c22191c866881d11a60aa47cd50cd8b6e18443238265219a20a41f184030e821e741538812a19b16dc308864721770aa4845c1812097450c14e46f18c22191c46e883104ca187414482a91146045c32885b720961cb437887a5050a18e410690618b02414e1038230a00313ac2894fef811e02342de90529fd70f6c1c74fcb811e022c1f984ba9ebf40047f58611005204f47e58143210e3a4405d8021011e0224046808b0d523fc40d881b501da043c2628fef11a6238446688dd07c611b420187411ebe414e05a88ee9fdf1844323808f011a099430e82891132224c45388a307c611b420187390e8219ac7af851b0b6622c27afc647011e023404585bb06823fbc7af82970f39412e4b5846d13354006044808b1feb193c0da4ff391a611b44704ff18112022c26581b49fd73a44014813d1f96050c8438647011e0224046808b036206d4087864f09a2132c72f8961137a23e44bf88bd04ca184c152887b13aa170c1e3872d03e21e2c4e885e50b9616c2748c029027a050c748881f1f963fac72f89249fd73a4440f8029027a3fac08788870512230a7f6c66f08053fae748881f1fcb022404581b09f970224045816b03613a464618029027a050c047808b0912249430e8e9108aa10dc21d8487090612f4484891107c6244c47f80bb0112022c48f83db0792162431c87a50f5a1cec3b584030a123ede0d1819d1c913a4601481430c5a230c0148143027a214c24489250c22023c157891f0b823a4448980fd20ca13ac48885cb0a2e19141df8fb38f2a19b42f24e918912249448f85c1055e187430880891d223ecc7db890301360f1c6938e8f0f2a18dc73f4fb7811e02242e4838e9f6713e47d5c0bb07b53e9e2368f9b87c621be43787b89d23247c748865b09aa427c47f4e9189f2247c2e082af0c2202242e586591f363e9c481809b078e3a4472c84fd1d1d3e9e3278611011e022426684c3071a242448882d308da0f8c3228fa19cd210027cdc91f01760efc1ec85e509861e2c48886450e593e4602b80a69f1f113422783b9209107c62de823d22a907be0f781f10c1d3e361cf82b905ee43cc1a34f8b80c6077432e4f8987460ae42ac82f69f03034c7a94f7d822609fa7bbd045096e103c287849c9ee30eec1834f6b875a0f5a0f1c1e304853d96265847f07d6422a7b1c36506c6386a7b0c66d0f55111e22382f082a7388c0a98e0e9ebb0eec32d469387320c5c34982f48ad310e4165865b0ad20c0a791c32d06463c8a0c3c1c101a6061a7adc76b0f393d5e2e385ae9ea701848664f4f874e15441794f4b81c2050a7a1c3b9060d3b0e1d98ec29e330f5c28a4e8d898e3a3278ad0fb0a313c3e1f0845708053bd6303827a9dcb131c3284ed1898e105a766c3f3096d04ae06d8190824b04ac00d81249d930fb420b4ec3858e0c0a746c51921f6144a745c6130f293a263ca8e7f8cda179a73dc2c105cd39ce305854a9cd31d043ce4e5f8c5218f272bc4c107da1062701c35101f9376e39d84009b9b0fb420e4dbd85be10726a6c3eb0835352e103827e9a8b1cf42004d3fa05e095269ec3eb0831348e16f854a938314942d649bf89860d4425a49af8d621e724cec7650a05262e294803492a7020c04386d507c624de3a8886f8e7a100a401c4c322111f2e1e387b18b7e0dba0c1c52903051b663bb87b28bdb0fb425a45a5897e1942151c7b1138216944df85b9054516962d28953138216fc151c2a310dd16962f689af09924412151c2a30ea61b7c040808504a50a8e4e085ed135e1b640438081010a200c4ce84e72212254c2df82a3096a181432d85cb0b4a24dc4df45a58f9601fc2ec80be854744244a985ed135e139c4c582a30b4a196a4e2c0f90355))) (q (q (ReplayFast.packedGroup 6 0x35c046808b11ce440c7f788d30c9a1ecc0e686b320f623740c090dd11ae436c88784831c963d5411e88eea21f022c3f081cb034e05247754e4b8112022c2418e4b01362334883c4cd2209440e47386f10c223abc881910112e9440e14582891fb222c4403908b822e352a7ecc61122013abe047808d0169239e378846d1fb21d041ff819b011e02240148019011a022c05a88e704e203e4094840307be0a244778eaf047a1a9470c809b1199239e047808d016a11b415386110c8e422c2c088e70c3a18e43d289cb0e59239e3088fef0b1e1cb446488e70f4a4252845c46d1fb21d0415386110c8e422c3268709220622046a5820701da09e4203860b05a61522881c08f011a02d40cd82a70c22022c88088b11f96081c327827921ca183425d8f3ca20309940f84fcb811e023405a88b11f96081c875c60b04f1422e047808d016a272a7ecc2a70c22191c047808d01161eb43ce85b71fde170c2de861d04ca257431c82890b023f2c304851b0d4a1c3c1f180b513413f2e047808d0b66440445846f18c22191c427861d04ca1bc442f8fd910260aa41448849211621b42368fcb10b643ac6a580ed08061ce43a0866b0f5a1e7428d86390b6e1604880c2070a8d3f2e30888710f3a1cb43a087a50c7216047e5904d81da352a7e5c403080e3f2c169864f209943ce047808b01da067413d85050c1a135425e50e584ca0a72845c84f1fb2204c15482650c22191c43a90e5097e132443490f32115439615486472122394487250fd897e3942875c08f01160f7c1f186a510d13f66044808b05160a243ec8849021e06c2378c84f01ae1bc414587d88de33f64044808b0de2204c08881b68de3073443481811fb243ac3ab86f108aa44040b946f1a1fa21b424686f122030a2408b8848a1fb073443490dd10ca0a241f584831092045c20c50eb839a21a40c082a920eb09948664fd9839a21a413286110c8e133c266881310b60aa40c0887120953f2e047808b07be0f8c25d886890e3023c04685bb016a21c27d9c6f3033a06847164fa7811e02342de80b512353e2e263847f1a793d7e32686b303553d1e0d18eea9d7b08f44db4e51811e022c27384b88d37023434d8e51033e068475e4e518d3602240468e19033a3942757c08d0116207446988dd11de22040c080f9047a3aba79ed101106d1fc63f8828b11a51fae3f5828b11992576047808d0b7a257244cc2a70c8e184445388931132228c2e18fa69d5b0d042ce4e91868212926d8c46f1a2b0f8c20147cd88060f8c46e41cd811e022c26081cc8de73a64707819f1d3518061f0845d08050fa6311812f08ba03d4218907508050f9e1a085a2856f1bb43a141cd87da12ea06bce911ebe073401481431f3618b4323813d0912210c47c89ab055209940c0829d0e0e1c243aa80d70bd217cc31084a7138e135432d85d713a227542dc864c81af3a447af81cd0052050c09e848910863e6c4d581810112023404580d71c8221ec047808d1b69035e74881cd0052050c09e848911f209947af884305523e6c4d58181053a1c1c35880d7034e03b415b80f912fe0fac2418419099a258404d887a856f01040768029028604f42448145011622f413f82950df621ec33b809300e208a46d440d79d2207340148143027a122447c82651ebe210c1548f9b1356060414e870320e605140d180c301ae1a6c1f488bd04fe022c14a82290df635f433b8fd881af030c7af81cd0052050c09e84891086068c74888f904ca04b41548f9b1356060414e87030de60a1438387550e7a41cc38487cd0c8e023c03f808d011605a41f38d151b5e36c412c81e107d222f408b897f07c6101430080d7094e0adc02281bf074242fa1f4c275049221ea1f3cf5f0186073442181a31d2223e4132812d055200a40a18f9b1356060414e87030de60a14839862d0c8e04f40a2807f003200ac01c80710ce219dc37d829504e2185413a826f02520fac307851b0eda0f9c1f48f8a9c9302240458f3b1d5a068c71f4db5847a02d44e84d3b8f2a19b42f0493f93aa26f405d8089011625841ec893e936f191c046808b054234ec8a149798efa1c123c7c78f0f2924fe1e3809b1c911a6e044808d0116390479e81a31d5d128e1cf869a871f1b642cf41cd871e3d7c74880290286073440e861d0c9e1844409883b103a0994323808f011a00ac04582a70b8207c432688370e1216cc295829d0a36087481a803b1f36128c418492783e21f0e05a883683e3191c15381f0839b0e3c7af8e91005204f40a1892702d205ac0768f9b05521844047808d127e073446e826510d202d47e541cd855218443238145030225e40e68117099a43cc3268709053a09941318880839b060404480290032022c09482710f8623847f98f471b6a392c0e6803921d51f0e0c082a90c22191c132829d0e061c2439e864d0b8221b43e1885e92f3060415488f5136e0994144829d116e1c0c08b873d0f8625e249fcf9b0552191c83284eb098e13242e58517077e3ecc47a89a304ca060449f4fb3a1e63eca49fc2a90c8e0a7438387090d621d5432681ab21e624fc4d150f3811e02342dc85bf12bb02d44ac493f92f225741b486d4924f00a40a18e91071e3e6c3278927127e43f415486110c8e023c046864d03e243cc384860b053a16cc880c181134143f649f8f9b0552) (ReplayFast.packedGroup 6 0x13dc37e83810a66189c0a281b10d523eac0b782e70cce04c43e480c32226455c6f78e07008a45123e4cf7922323dca333cf09047e368a313c421092914ce04480290056022c26781b70ca2102c08e826f0a66183a26cc4d10d090a46044808b01df13140da40978056087433386268127189421080bb01de13dc02480d7005a0064045863b0c7a199c148848f060201f43f587f1025e2004049883309ae20c2049c1c3011e022403f808d030205fc43487c9133613640e58efd1c5a3c0c78082370472024c04b82b9217d2006775815f1b1d1fc63fd84d710011fae04583810fc243bc3fd47e1825e3c240af8da2852318ec3338421017603bc27b804901ae022c148882912de25ac26b87c783020e0677b82811ea10a4602480ef05220a9c31d86670c7a115421080bb09ee0994047808907c21f1c3f08833133606041c086851f56193c14e838d0e060b4c6a247e18c260a9c2c08421017613dc32384d71266196c2e589a30b821f361e48d3a8f8f035c044808d0dfa1f1c1408fc7049208ac7cf47c7811a3c6c124822b1e251bf671d82811cd9199e015859104390a46132886d1026217c43482a903020f8c26b84a7219a1d5a077c0490c8e023c04581cd0c4a18f422a8291097212ec26a83df0c1a1a14077886d1026217c42d88750552184c43885cf878e408a077c63b0c7a1a1405d808f011202341ea80ef105225bc4a3892b01360f0c3338e7481df1a147f982a70c8e03bc2e746858176023c04485c91fd5173e30984550c460994323808f011a24d42c689b1211e1d1c3cb851d124d0e0649a8613054e191c7f9894f05ae3e82148c1cd011200b400c808d09860b9c148893510da20cc4b7894f05ae026c7578e6f047a26d2148c4c30c4a18f422a81cd0092191c148881310be216c154861307c221c43ce874108020b5c42b42918986193c312863d08aa073431182650c8e023c044808d054e3fcc14883810c1218342d980ef105225d404d823d1a424402077c6131cd203ba148c4c31fe60a9c32781cd0c8e023c04689470c260f843ce90350e82146c78785b305210e06045808f097a13542618ff3054e18f40e68647011202341c088290136173c6908667847a1fc22e7c4550f3a1dac28183c312550e062618ff30c7a1154014802b0c260f8481a879d0a361d043078f0f080209bc07684c31fe61e743b587950dbe023c045827b04fe18340fa84bd09aa140c1b582568523191c153861309863fcc3ce876b104a256407c823d112643cc4db40ef87c2115c787840101da09ec07780f9104a0b5c41140ef91260b5c44640498686191c06b808f011623e442782a71fde173c470838111ba073446986130f3a1d047cd88d700923c3c26a80ed097212f4262860d103a09ec07c88808093191c7f782a70c261e743a087c7011e022403f808b08ae0f8428284010806012407681b1103a072c07c80ef0346067434d8e47052208e415a86fd0ccd0e06044808b0d0a20741c087cc8a0b3d6c28247cd8d0a2074470884f1fde0a9c32380890116234c30987cd11ae1f840db80ed1cd23c3a3f0c8e111ae135c24f80bb09ee234c016801909a2233446483d505ce0f0c16b90048f9b234c47080bb005a006424487e1119201f43e684d1119a0f5417383c305ae3c840a88dea8f9b184c7f782a70c8e022404581b701da39a46d8468591c200a400c808b03360604342909b0912234c3f08123039603d4755468591c2127c4278fef054e191c05d808b09ee235c86e84d70eaa35043ce45cf868623e406b85cf0d0a1bc6245904e8d0b234c7f8881d030200a400c808b0c4a18f424887e1024601f407a8d7d02a23a62330c4851cbd0d0e06b86f10f9a1fac44c881d11c2228c1a185cfa1fa23721a1c8d31fde0a9c308864703020f8c3d9907b0eee1b5425383a103023fbc3e382a7011201fc046808b11ea3abc477823d0686390477889b70126025c0e285fd04d2099c2cf86610b9e1a12451c1cd11ba06047f782a70c22191c32687091d5e23bc11e829e91331bc43e687eb113207344e588a312763b944cd493b854e184432381811e7a023c04485c312ba133416f839091471bc43e680d70fd622644e581cd0c220a241458fd91336228c49d87fa9fb316dc15386471f97060479ed0750c99272e06b883305120a2c40c87d31277123408b817291331bc47ec87cd1132023c04689269133023c04687f10de21f343f58899054e18443238eaf127625642e1864d0e1243947288f3c9277187430889cb0e5a1e9449d8639051216042e48fca927711c449d489984ca1bc430881f10de21f343f58899099212fc13282a70c22191c75789591e7a170c82550db9c560a0471f4927816a26d244cc2650c223abc0f889b48fd73fc44708e4b11323fc43f588e091cf1c3c3a084008fd70a2c40047cd8de2022404588e70f9a0e0437888e7124d1f0e047808d0b7a1f0a3e6c7cd0fd6249a3f8c0b512e91fae27c8899054e184432380bb0042022404581b503621aa426280ed0fd6170c3ce87f10e8211b4145840307c61fea493c7cd04ca1844047808d124d226605d80210112022c0da81b10d521314076810f051222627f9c5c312b91f3627c82a70c22191c044808b1fde20747258ff311a61e743a081b50362131407687cc9c970224045838091cf1bc415386110c8e)) (q (ReplayFast.packedGroup 6 0x215a438c3c911e121b6312863a90d30f8420044ef856613ba432c06d00d20fac227485f82aa364242bc84f10ae056442dc14d1af5215e034884f00ce214e6c881491afd213e0af815b02a23a6a09cc2190d3e04e241dc5c506b120de036806b00d23cac1408fd29067052c0ab8ea290631314328482d9ce609e2414c625214d20960348067104a367c0a68dbe904b057c0a88f04904701b403585230af5207e30f9117211d1d8e1f0908f0a061d143b1481d8cee1c5c18b82f1000e01ca367c1510d9d197e32f8212900f13140dc480183ba1fee12e82128fe30f3439ad1350e691fae82e83028fcf0b041ab44b1896242823f0c4f121410636250818c8fb30b3c307444581ca11140a147d385ca01642a546fd8dfa419430c861d185e23d447885db017d1f260da85d10f8f036c85047c3876e169c16783588f7f11fc80046fd8c36187460b46f38e0e1d54253469ba0621df43a9466793de026c4ed46618c56196a313c6190c71164626585148a670fcc25a8ec308a50e06157838089b3193c218c1b50366014c05343e986a20e421eac5470a8a017473d43818b86026c1a1c7950e620dca04bc26d021609f2049c7bf0f0501262e6851d0b3900ee02b80a48043008446188530076249430e82890516221c02487e6811b1cb42fb8402809318447d3808f011a02d41038d4b123609e4076810f022e190c306860b103e2424157872d0f721e9439e80490b0218e423888fe8093023c04585490a8e0b4c327840509760f8c488403b8042230c04b803b0092189431d8853123e244c05d8089011a23fc1ed83c905023f0c735824904563e72024d04f004200ec48980971186035c05d802d0032024c486909b0912242402488ff09b2240c17383d50c4d024e22a80210076244c46186230126022404581b1036a03b426784c5121224441f08f0f09ae1ce43a2843081271084010803b1226230c06b80bb0032024c0e6848f122213dc3f3807d09ae1f82049c0210076244c40f88c30c46115404b80d712120f8447f809301da3c3c39c874508661894176863b0b22245a049c08901163ecc04940499212207c04480290032022c3f3812301ea1bca01dc8c301ae0224014801901163fc4330881f121a413c24584911212048c1c087e68043035c02480211fe200ec330834310ca413c409808900520064045848b0922048c42f87d9070303d409786f2868719847f880d7068620b47578837047a413c0148019011a122c24881230fa601f40978e9d02b6365a1a1c0971fe2035c1a18181209e00a400c848b0922048c0494343854e3fc41a1823d1d5e1984047808b1342263c0e684bf097212ec4ba84d507be18141f4863d0922201a1a1c02900320d0c26386250c7a1244091869a86871984132829b0e061cf43128e510c7a2614245849112d61fec077c0f50c0100ee0108ff100920d0c43d8843007613240778e51135503be43d89d50b820a9c7f8884304ca06047578ebd13a100ee047808d12c2026c6da8089011a022c720818121fa26aa010c3430042012401d80c1039a26ac43d8089011603bc42184cf036e044408e880f050e22f2077c181127d0306266910880770d0c010887b054e0124132864712fe184c01d80c113aa1704077910113a10a46310851d206903be047808d0b8e16cc28d852b206a18844e340c1811e022c1ef83e30d4a26aa01dc343004221ec02480d712c225fc4de80bb011200b400c808d12860b9c1ea83c305ae189c7f38e7d0492087c7d440218092035c05d8089005a006404b803b0522392c0108e5f1f36115426c83d505ce03bc4b789351336253c1f182d70802030439c907b094a0d9409882811f9903be06b8049012e0a44725802d0032136417380bb07aa03bc153885f10ae189c42d40ef8042035c024809700760a44725802d0032397c26c82e701760f5422a8f9b0c8e03bc299862710b625741c0894c8a67215c499853307030f8c1c0462787860b5c7e682811e4103be42f892b128e14cc1e185030eca1cb469b82811a91008601082911c96191c4328967054e14cc2b0808901160e041f180ef1309158622a904e8a6716dc81e8ff28703184c044808b0f3a1d040d880ed08050a4601d8021012e012406b8291039a426c1c0882c852300ec01086470522204c419882d054e397c22a88290c26204c3e1902310460f2441d42918076008404b804901ae02ec014801905220e042448123012606044cd896b0ff624cc0e580f513460f6c1e48ec4870302ec045898509ee1f1a148c09701ae022401680191f3621944b3892f0522252404d82d705ce0302148c4c30d09030671882811cc9024e045808921b639241408f471d3100ee312863b09aa023c04680b5007501161e285e0807702ec2c685dd0cb5008602484210126011401086250c7618f42998494804313540cd8421012e035c05d8021011e0224016802900320234015808b028a06c40da86a9021e0444262826f07fa189432d860f0c7618f42b0816f07b20c242ee82e70b2a00ec1d08291026210b40608e711cce446486d4131826238dc1b18e308523253c26b894c82630d941b38f20818301fc0468061026210b414880c1007201c486f86711eea3dbc12c868285230a046ec40458126066c21080970092035c05d8021011200b400c808d0116189431d863d0522) (ReplayFast.packedGroup 6 0x14a410085469fd711dc5be4fe78c5e183a7ecc45508312cde1f28b369faf0f8c7e3c3e119c93f0e2c0886c9dfb3bf431c4fb387c63e7a648c46d19213eae1448afe9f4f1154732466b84c21884335498b8c322d92171c54d0a8e0b8c4c54fa188ee2dfa7cfc6131f413e6e3098f9b0f39399673282749f371d043004f818c4a196a7bfc65b0b9616727bdc05501493de6303863a9eeb0f8420147d9859a1f627b9c5bd0b762baa7b7c09b06e13d7e155828914d13d6e04d8d3e9ea3026c3ce873306e13d1e1448a989e830eac1ac4f3b88b611c46454e699cd2101a795c2c707660d6278dc4cd06ea0eac20b83ef07da0d7a789c4650c713c0e316860e9dfb1e943a790248a230eac2884ef780921b6c7374ef186be0eac1c94eeb8c22185445c4ed3a0fe0a824cec74f13393af61438c229d571ddc3c449b3877e1782484c9b312113a7631484489d3718ac291857e9cfb0a2460f4e7b8c5615fa739c2cf21a139c61448c0a9cdf160c3134c9988da11c464c4e6d8b1218e2735c4711715399e2918e5e9ccb17fc2014e5f8b1e15d2728c7790f161782724c3c91711391e230847718f51e6e1fb860e8f0b1e6c3c24e4587c61b5483e84009c8341cc3a8465f8cbe05da3ddc2a50f751dee176855c8b471db43bd85a29c77427c5c44e378e82186c3d686389c6311646514e0788d6115c6454d4995c603e467149c98c22184c5d249b3854a0ab4553499f95220aa45bc498d88d611b4651497388be332a4abc46b08da115c647494d92f60a2446748e5854a191c47249398c260ab407c8f5e9267191c3218b76923f11b422b8bae923311ac2368b8c92132ddc1548a8e9203031c49947f181921fc23e4c4cb0f9115a621e8568816f0c4405b47b7818e1eda40ec0c910391a4e06486928d23071434848738c363522433c3bf123d2166154909281a303444a64851863a24220c6c1c303190fa626183e8900b121c80047a1873e1e823cfc0650f3d01262dc80488b430a942d047118b8a270212ac5c504a91b5e2ac80048b43020c04287ba84ab16844e486e30b42185438886d70c8616dc4398795010e020404286df0e621df412a83710b4607d4169851b0a3a15242c782a28ea70ee48a046d7855621ca2d0c6e310ce17142d08083010e135436b84a910a2267a36cc3c70a051b5e2d087110c9e16dc04380810ea61cc436b836f0db20efc402851890a3168438885b709ce2142402c5a10e2216dc42c880512e5219e37185a10e2216dc43388518db21b5c3988850915f185432382a50f29214645782a505562142457c6150b6e1e5432385c5123121ae2e585e490cf1b8c32785130b421c442db885910ce1714402c93908aa021c04083c505ae0dbc397873d080e41ac07b898d090e2012433c5c512e521662d0848b091a17144e7828d10091b662e289b28b43168415285b710b221422d0c5b70e22216430a8087010a1b642d080490b46172c15185fb0cc2135432185b70f2a40ec39888670dae139c43546d98b6e190c30a86d890b3190c30a82ab010202143e247118c2a16dc04380850b8a17244ab88590c860aac36c85a30bfa1c423e2d02f04a51c460f889008c0303dc30046e3916a1f142db807f010e02142e288af0e220a8c37185a10b46172c28d862b0cc2163c2ba8971877202fa371c6e31c0e211a371c7810dc616dc040808504a6211a388c9710b8a22bc2db80870b9a1c4402449718b8a22bc2db8081010a1724423889112e2094c703c2a7110925c62db80870102021436e86e10eee1ccc4b84ddb854616362c6886c8e231de43c585e284230a04108457b8c1615ea159c5250b8a151a05bc2b3007e0a046ed86710e22430417980b7042d37be14088c48cbf05048b18178800b001432f4ddb82a201da108c1dd042136f62788ecc9b6b01640944d7f8e76100a6a4c45b07c210ca6a2c4c7083105760ae8d7a923f0c5c4a7490d9472160c519479b921a1e6a3c2c90d1c121e14706490d923e2432258c0e90961350625f8d2187da12da4e5c52f006926de15f9042936b02cc057819f1fad26c62b2824083d307a412347b78382052c85e87b69347057c06380709343171c298834f0b59266e6c481511d49258e4cd896d08c2258a4cdc46d08b6261a3fdc5590ff5263e26881b8927701a449d8311062e3c824c2c4cd083925d61f1840090770f8c6ed437b817a009c1bd883a92df3d6c284496b893e13da4b3c4b3032d257628786508cff030c33f495b91360bb44544959838a10b409a494f929e0c8c194900c929f3fec1978ffe929b01040d080fe929315144a3c609083924fe6dc8dbf061636ea49dc06900ce36641858d9e92130c5448449358046005c094848d024124ce0a5914b00e124be2e483d68cdf19bc31c492b8c1a249e3038452923f0c6c18b831d2031246e0f087ae8d8f096436349179bfe0d9c6b94913804e005c2e482e692233dec18b8f7e921b2434196832f202124368058331201924261878dea9207148c2a348f58c12180c227457d8046005c81e81228af315f4301857891c306f479d48d791ae3d040d08e5491af068c0ce8e4491a719442e4895a91870fac2668dbc914718bc411489986a216b2438c1c11f01219631688648d2f21c446f40058026001434b489387c2423a443c31706463b4a43acd830616360242bc06900ce)))) (q (q (q (ReplayFast.packedGroup 6 0x9ea90ad22520ca115428c84c7242a413c61a51cb8c4a472a89fc73b0e9e489c28a84d509ce307c4ba84a505a60b5c19c913f17f9489e264840105ae2ff2912c6590a2a145c26384c917da1154248848718122ff461a8c1505ae186c83587410f5a488e31c8589186535162468d44a443191c154872ca3b7160c8ed521f869212d290ec3e301ea100c8408858a4371234289521989ce145290bc3b10cb54856604845b1829484e2d790330afd4846044808f0721483e302860701d5483629382dd0a890a0e2628282a41715342a3852705cd44e689c81b08adf15bc3074e4787c61012013c017004e0b9a141c283017d33266648e46812f0b9404b420b87ea0b42083c20b020d239611e88e4a16742cc07f520585ba0fbc20e51dd8bea0a723cdc62f0f3547660479204831f063c8ee5167a3b2459a904c23d0535266e4cd815b02923682903c0e1027948161608034962b0aac1528b14a4070b5c64d5147854a451a900d1f715f50b361668356a3fb183413d4cc9999211dc8fe49c98c2a27228ffc3b9060521c62168870a3c313141fd818f23c2461425d51e1898a478425b8359031e41727e3d1c91f8e334a8fecbe317d211b45f84107840647c408351fb8b86095a8fcc2bf23e144d613181f0949f44d452751f796f608f45e44107820e09ea875d0eb0a8d47d60838034a3e72c8c2368b1ea3e309ac1368034812f0b7404b51ef96562d2c2358b3ca3db0fcc8f051a1a34228ac23d8c7ea34311d42368a30812f047404b4fa189aa4782644cfa11912468466c4097812e09f41358034a2f716ec8bd51eb821e09fa8f4c61511c9391e7238c0ca3cf0f1480e51e584de183a8f1c0dd01be183a046c6130119478626284b4a3bf098c1308bd6a3bb0fec25b51db8b7e20d28eac3c9222231ca8e9c3f906b129465d68465171529265288a48a39b47548e9847308ba323a590ca0108fa2dfa520c47108fa29024fad1cd164211f44fa51cd88ca11a44f84f3b80524732665cf3b1906119466551d788b211cc5014a51a3ae294422c8a34a3b318bc2bb51d788e611746454a49999629242338c82a3ab333c5268467190d474e51c845914a53c767908d99062e3c728e8c13d089d3efe1448be09f6b3d2c0d9463d8c0e18f27d1cfa31f6a16647df51cf857e0c1273ece7d1765473600c8127036d1dee2e6877aa31f463c3d951cb892218f259bc3e3166d47261f183e5199d471e1e980bea38b133c20c5067a32a419a8e1c28b13f94476321911ca38318bc30789cb8a5a272a8dfcba708ca2e128dec2d9083946ee1458a0ca2ff13548bf51b981da3c3a8dbc4f50cb546d61448c148e1f188c130870ea3670b5c835917906e50286050898e94af0a1c52b476d84c2188c3b651b182f606ca868c4cf21a146be1e3896ea35b0f943b651ab8222123c20c51a985561cb267dc6450c8633ea8d3c06d2241469601983fc8ec30d041b640158ec200528d1c3c506d9468623c8c86a33f11cc5c2519d8516292a8cdc0e5027d46661fa8f02a14b0ce485251979ec2179a8cac3b506b5464e1699191840e152281bd03722ed463e83d84a6a31b18ec3208629092932d632286431969462e3b58792a3130f1c1e18c84a30f0b5c7cf4789868201223b7c76f0f11023628187650e7602328c2c3b506b1460e1448c02a3030b5c835517f8b96196a6d8c0f71b6145f62918548a2f70f8c1a0846b05ae0f0c200836d22f31cc439f5137a26e170c2dd8b0aa26f2ff42de8b009ee73dcc89b8af6a2ef0f8c253517587c640aa8b9c01d00660b9a679c6450c8633ca8b8c5f31f3d45be2c488349f433e84644516d88da11c423a8a3099a319143218cd0a2d3170441a51618c3a186460351598a5208042a54fa188de11cc64d4e47985611ac5f8491992322e345df846b1749246672389191f41391e5c2847117393326602847117d1322652e8a3908d629324abcc8912ae391c8ac4c89999232248b04cc9999233642328c7e9913116c2388c88a2cf0c042bc516580d2019c0ba516199361164675515b8512237a8accccf08be321a8abc47713f945561e383c916f9454e23e8b84a2a311845c0499da1ba135c4ce507f86b60ed483f514f8a3a17342cf514d8c8a190c5d9514b8c3a186c5b05075882e41d420e51458b1216145e25143a28627f42318b80a28711e422f8a02a28316245c3513d978e16245c4513b970a16245de51399e9605c289bc5c3172544d623d846108ee28b2898c3eb1e05293e527846908fa3222527ca3108ca293a896c3c5068506de0458089036d419e833907ca25719143218cfca2470d045994ef19de20e4288ec7b320f640aa88dc8f7050e202a88bc2df05820d62889c2871855433614490cc9667135c4ce902496632cc42dd85bd0b722cca888c3c70786324a887c3c308ee140a661ccc30b7a16e45ab5103a20616ec2de8b34a2072d542e18cc4a1fb16f42dc8b0ca1e704440dc50ef8512308286dc3b107b543461f58481082d43361468a1a9f6719147d950bd878e026c1b74cc39a1a17045aa4b539a4e0e02598cb311986170c5a94b318b7e17045984e9d87d63a72849c42f0e921d4283fc3b71f0141f609e84529d3b120474e50758222126a825c3c30a05410e22a88358c2220d2802c32b064a0c647fd5001850e3002746c48d1d193fce1448bf89fdf) (ReplayFast.packedGroup 6 0xbb46a983809137274c3df80bd00da163c44d894107b6270c1e482ed1aa5261e4e688770b7a2734321861513a61ee483988f704c201ac0348067113608c40fa922f04e9226e2c08e8907922502447c3351052211433788a90f7e0a2430d859b118a223c84f88f0911f008c26a84d711b20644441c4c11a41211644789928cdf20a4454806900ce261a19ac8a90cde225419a8815891e413a19ac89b0f7e222422f866f112a21f431188a9017a22e44dc859b102a0cd442288b307b6170415785890792357c41a459b80d2019c2cd433588be1604034806702e204442088883102a191c15483349373142c454466f87fe22a403480670cde21b44c3c49302ed19be44d887d0c46160441487bf1136115c1ff88b90cde261a4d6c73b0e39261e44d88a90f7e01a40338493112a46e40ba48a9915221f445487db051620a445c48a9915226b41438986935b20a447b49879052202a4b6c3c91049256e2df809291d70ce42d648df8b520d622cdc11102e110ae32b88df0f7e10ac315862d12b620743d287010c0a166c47584c5096e05ec41b8289117d23ae2cd860500d2019c0118017032212dc260812905120a340b887dc8b6b060486e459b8c5620743d286110caa1d1414486450e9e1c0430b860311aa22fc1f2902504c6451c3cb83390b3608cc2da88ea92b71efc230888e91530a2414687dc906f098c152829c903b20dc40e488f8512235241bd095051223123a2c28911b110ae3df88df0c5a181405e806d00d2226c230862b115220dc26a84d7113e1d141f0842b0852225426084b5067222cc77b88ad06a2223c1ec83c71e4d1d16316889b0f7e20dc26b889f10fa18ac45488df08c218c430b806d00d622242c3909505da1eac3d187730e8a10cc1408fd10abe124c28e84c1115a23be2e28650906f01b4035883711de195c7e948ef8c5a18ac4ad8888906f21f431588a900d220dc2ac86570502195479c4837906e21f246fc8df0c4a22e246fc8ef0c5a237c31288f7135a264c1c6897b0c2e1efc4b68986935b264c1c6897b00d2008c00b880b024e125c09780f71d4925b61f0896d1e1e1ce43a28997850210ca4c3c8ef11be18943168993071a01b403584931fa125b60348067245d23be312862d132618ac4e182ed128123a6188900691bf18b43df86250c56264c4a089c311ee446c17688df106f195c41b48df8c4a181401184d509ae269c26084b5096e19441bd841d02220642452c4c10ca1207614488e28ffb03e420347bf905226e44528829137220744d686190f7e261c036806911be0a2c3fe88ef214618342278455090623a44b687a50e7623b44cb83e3209a100a477c607214523b6316806d00d2228e1f984f108a520762c787bf1146261a3dfc82913721efc41489b9103a22968ad88a4903b2074414842100d2019c0b88117092523a641489b900d6019c8308638903b20a44dc850b0f7f1ff414588de8a1701a40338176888f0f841f4cfed0c710e36210896312f6115c4dc438b8c52142a1b4c4cf23550cde2e48d228563171c1f4418f898a063a148c4c11d9109a626387be84cf190c14841c780c2432204cc38d0c9e0e2a037c14b103a0c5c82f87910022000c2234015a03a0cdc1588c3517b6005460484c70f7e146460a845517da01bc323861111de1942037c61b0f4e488a00acbdb066e1ef460f82b1186a01bc27c88ed11d211d41f18369182a13ac28a859109922a7c5fe80f5243a071c0c08bed08060b5c39c87431c8a41ec37f86b306760cfc253829d0356137c1348267013200523dec4bf24310da65ed836909aa0f8403782b1186a11d432386110f7a100c07680f5153e132c0d9865102f616dc81b47bd89aa2f6c39c874120f6129c0bd8181153e13b45ed8647056230d430888eb0d5244dc3ce436987c20ac461a806f08ea191c30883370a2a16442648a9f17fa03d40c084030e721d0c3a0907b0d661b540d583690f390ac619b806f0c4a1ef422a848b090a2fb46048c1507c2407489f85150b2212fc2649227153e2f6c60f8bfd0e721d0c07a8181032a0b5c83d86ff0d661b540d5829d06ca097c75b8f5900b60ac289fc3370f7a11545f6848b1812121460a83e1227e1d1c26a908f0b1a30b280ecbdb054e2c2a477c5b70f711ef619b88ef11d648b231fc4c921210cde19b8bfd07a64072285c4850c7d0cde19b836107ad0cde1df806f09da0ec41d590650cb63e043308bed186630543028617186a30b4233858905da488c3d287ab0f461cec39087450a160cdc25a8c1f07ca0544219450b897e131c60f87bd181101be03788ef11d6472c2858beca3974364832450b943e472c61a806f182a186c232850b091a302447788eb186639b48e387a517fa1cec8c0501d91de23ac05f450b943e472c61a8c1508ca186c5ed806f11de23ac2858c2d017e191c27683d30a2630cc5fe84cb23b60aa454f450b8c5602fc2769216866b424441a406f943e48948328c15242a01bc28a851909ce12342488c1f181230d45f683e50c3644fc3d2922280df287c9129065182a12fc60f83e509922ff42658a9f098e302490a88ef11d62f6c0c082a9245a12442858c3517da198430d82d7227e489c6168e450e3a1d1c3a1858705da40741b286b308660cd40d5812d00de48be0768170a45b145c27680bea457016c173522984da)) (q (ReplayFast.packedGroup 6 0xb8a4b3c033006209ba4b1c5c90a89251e26682df128e0cda480c6430b761cb242dc03107f2064435243498692139425a483389e244a23f8c6110b061e3a3dbc2af0e591e4627f81bf03ad1dee4fc8a1701f2276a3acc47108ea27f23a9cadb01f2336236bc96313251af656680f715251a9e017821c8d43173435080488d2b0f14744466382561a9226ec5d70ae9136e02980a4884f133416f841688130ef41da868086f716143bd433f80be01840328d9a846b07040dd8d9083ab186c26b906e8097012c05341a580aa029a0c9c86907c241da0c5c3e51d21062630986151401061e267841c82c30e9c36b4157875a0c1a0a7c6130e5903fe07f81a1033a394a07fce4303463cfa068c0d11c39034e758819f1d7d0346760819f1d65033e0a6815f02c63682020c041098e104c28c90b30a250106069815901863de40d280910ba2034c02083ff09f2033c0a78d311f16131c0ec86b90d6e1a5433e80ff01a2027c066815702c214544db813f0186076435a87591b46363c6cd81bf074a065c24f84dc82c314348708d9f1b1e0d944b38d9c82af131c28c851303263a646c7414f89f2030c0698041034a055c06ad04d03b1034e7bc8d311f16069426380d301aa053c28a85190ea600e483181bb037a0dec72888331d45053e7bc8f8b1a6205046bd84c71ef206947c58d3101a6035404885d1029e058416f89de82c302442e88d87078a27a20a7c12d10b5035628a85190122174427c89dd02be361c42d87531b060e640618e5121c235f406681bb03aa1adc35e86a70e6e06241e6849f06c20d946c283b50fcd034e7bc81a50122174469880d301aa057c4ee40d581aa143474c8d891af6053c4ee40d59f16131c2898d8b091610244db8aaf1b0610b46bd8e511afa35047bb8eb91561034e7bc8d31012217447c581a5098e13e4069817b1ca2064c28680d5227e3aa46bd8d8b085a1fc44f040d59ca226dc6c18e9f007206f448040d39f1626dc0618f791a6202442e881a5010213e426d81bb03aa1ae435b86b50cfa03546c18039013e02740698d411dbe41145148ed881a70d8402f81bb098e14341d78e990832395c76e8e9f059a05840698ed913c60cfc19d86630d06076c11a82431d9d035606181a509f23de47c58d3109b606ec0ea86b70cfa1c8c35380910ba2061c06a850d1d32109a06acd0f1a82362c82283a51b0a0ae425083470312062c00180d503e202720c3c0c3034a13e42638f791f1634c426d81bb03aa1adc33e86a70d721a7404885d10072027c04e8ea50a2635042459045030e05047538a291d41061e2e1831d0636061c06987b70296191c15387910c4620d44f54ea5834a13e401c831b1ef234c42868e9912023a92213cd891af6053c21389e09d7312846c24e999f16131c286841907e204fa514c4a102be278a26dc9b7012217446be8eb306363ae42868ebb02823f4c74c842d13c106960cd819f034606945148fd11f1626dc26d90d303263ae418d8eb2a1a7136c0d28a291fa23e2c7bc8d31033e068c26384f90a1a43d475d81bf0282434c74c50f58346394487a913f837e06f475350f583463aa672889b721a63a7c18e8ea921ab14f432850d38072030c0a5904d03ad136e0d28fd11f1626dc0618f791a62066c0cf81a309f2360c6be8e511af606f40c9850d1b160e9421687f103ae1ae435a869d0eb204d426d80cd093e065a0c9c4c7032543260f78242a1670ebc80e41938a26064c20c504da1aa01c280ec65106fe0f5a514ca291fa30694772837f098e104c697cf390a2528a62638651034a3de46988f8b06fe34bc5144eb58c3a186c5f24a299452026c4f84d31891a05e2688c0e5028506967bc84c70a32104c23f848b091a069469782df1a2134be0cf81a30fe1344651f8a2f813627da419c3171d3d06962638651098e1464246841308fe14543a98f7903490dee7598eb7062e35f20d2c1a3033e1fc40d286451a6234bc68883170f7a28ba0d2c19f03461fc42db8611034a1ecc37f883306f643944fd854304fd0dee061837a9067030c144837a8fe3057c42d8e511af90dee0d1819f0122174427c837b1ca2064406687f11af6216c7e847f1834620cc3f88e9f02963f42419c8331fa23a8a3f8c03907320c5c3f8809b15fd0dee27c8eb31d6e35f418b839900721fc41b28eb5011e0dec1da80be9fdb056442d4fd39d32052c6be485b909e216a0a3c2dd0069033e0678146858700cc01882c2828f06f40a381a3008242cc0eb42c384de0b0a7e8c1bd21ea04ca7bcc4c70d12123428c851305be3ce27acc043013d3ce61d783d69d93015c8694e5181c204fa184c3b3058e0c226afc6d305e6348e00680130f5d0b3e16784bb096e1524690c2c1230910ae2e2842a911f148c4474c1f86a21a9260ac4bf09ce12da4e6c0d9027d144627285110969270e2608dbc937313ac8e58516879f045c13f4397872e0f3a4c3c2071ef209e2081d1f1006a040c13d42cf8c1212dc25d82cf230925be30686070899226e30382788d430d8c2f0455d8d421572447c58f0a8d1676728859c908b13c48f648238c8e072c154896e8cdf019c87d459b873e0ae4178442b8a4a16ba19ac7bf1052223c4e9842b11520cd4422866f0b3620fc15689870c2a02f403688770b821714292889b104615144e182d305be25041ed895f0792) (ReplayFast.packedGroup 6 0x383c017821d0502385a05cc423077238940328e0f072a07141d68e211ec6033417f83b31c3e021c0e38145003601f478440658052008c05f80651c2e072409a8e1903c20e5403180e11c22020c07282ff017238741dc83b30776389425e8e1f1c52070c25085990d161ebc38890b10aa642ac7138d4b0b262ecc1448cfc817315bc71080651c2e072409a8e1903c20e5403180e11c22020c17f80cd1a3a347c2b18e29077a0edc7128e1f0386128428082b901721a1c34687af218a435c39485570ab606342cd8347052e0a6421485972069158e0f0839501c2384417f801b0ff61564368891b0e36070c2b18e2505720ed470f456f839204d470c839500ca385c0708e1105fe00a41d6915d075e38747148e250ab2070c48d41c980ca03840728f63042638841d783ab097a07242b6cd6709bb031c70941c99c223d8c71083ab1c3e0ebc71284a1075a38a40d88e991c26385c7b18e21075a38742ac8ad3039208a452a80091c2904d60708e11026a06ec7094135872a019470b806301c2384404182ff00361a2c343868d2162435c39481351c5213741d983ab1c3a38842ac8e530ac70e5417987870626359c753807c89bb0384708808305fe0e540328e1700c61a343948135005e1c441234135872a00bc1dd83bd076e38747128e1f09420ae409a43198b4e194c3074213804600a47b180bf076238820b6c3a7044a359c18b82270cca1544713406581ca038c017821d00ca38742b685730c1d019607280e3005e08741ce8e290a9e038470882ff05d2108c2228d6702da01940e18e25076a0c620b6c3a7005e3d8c71083ab075e089c70f8e251c4e0ae4250831d05e61c943898e190e4604d609a834680cb0e742228d671c520e9c032854f0106084c0b6444585d23f4a0b6c66521520c7401e816c84270e7471483a70a9e020c0a281410c5e183c2b18e27063a19940e18e250876084a18cce1f1c3a087410f854f1fa6089c70a8d671d4a389a17fc319088a0bfc017821d044e137218cc02900460c6417f8339006215bc7148571048115be222856b8b961c42222c2ff088a38a412d81e91c31111617f802f088a0872280c3171d72359a222c5db0847008c01480be873b15ac2b742ff80520bfc01180be85ff385c12e8e2904b2386401785d9048d086e12e8e2907623afa10cc65b0c0616b2109c1651c4507be2a9825d04261b4438585d283b714bc2a785cb006600bc7b181db1c1e050c09e844505fe18bc0a281ef03ce07b48b38e191c2a385c1178d6704321a7a0edc54f03b6086c70b41db85ea00ac01281db010e0c6670f83b3017d08668608671216d076e12e8061073a3d8c0ed86870d960a0410c42f5837a384a0b6ce150446389a006c3bb1eed002670b81dd1c3a1fec36686d12162417c38d800d00123894211842d1d51002670b8e1d03ba1fec366905f0d960e9c12e814500c6384c7bc8e211ec60044711816d1ca2383c3438281001100467b18e171c3a07743fd86d10e6e384c28085df1d6100361d3825d0ab2018c70982f705ea003400883191c4a3de47108f6306261a2c7288e22863305144ac8e0f02da388c11783191c4d3f9e36890c10e3619c4179800700ed3f4e11782250af103267b18e13037e42e40644f8d9f1a3f461138e169f1b156475d4f79875e3dde0108ece9ec7032c70943a9803e01f21d0c3a51c3a0ea41d08e291c3e0b1c4d84f3f83de091a784c1511acd3c1601e8e149dff131c20e4ef582a2383a76fc42d05e9174e12e83950ba51dd610f8e148b1700f419787a10cf21dd476f8e290bbe15442c54edf877a389401e832f0f421e4633b86bb1c260326064815f0f2100260048132827300842aa85531c3a4484714400b8012002c09c4ea18cb2389234fc1df04b2084a2cac421085a3a8209ac595048d004e0088013026a1a7c1094ed98e2e1c6482f90b1026a003c1094ecf80ce02fa760c317063638842868e229d7f09648788e189ca306f40dd8e0f1c2205b421d8e509d7719647144eb9862a3ac61178e269d53383c753c16d1c453a9601e84a29d43050c70747a1819201d2392c551057216643d08f8d0e4a10b421190d71c1e388c7a7830f063a386c6b3816d0d113a6611785789237021448d4e5380261fea0b0c31702c1390e3ba858a9b8304440954da39b4637b418b90029b470c2c1888e0498c3190c6304c89991229168d0916d08fa11dc5224d8b9e0a13ec784485f90be37040a88f0690bf059442f49f393e6362c53880f714cd362e07980f515d927ce4f989d701f227b2630c6450c8e31826c4c15f02a23bfa6c2cf631dad1cd639a8ee306ce388239ac36b06c6387a1cbc0c90e6a0e5a280c3990a020c4c1e84ac780b604a21cbc363072d27964f28ac701ee2a32256c4ad032924de1f189370949360e073819090a718541c0484f909e3fb44294d7d862e0c2c6f84d7b8642402a424c5bb223920661f58fe6836f047426781b69027206415688129033206415788489a830f1c2844d3187c2116c2014ab18b922ac2687c3e301ea100a409c2ab10252ac626682df242126be4d7885891f30a1c47c494f8c0e182c2ba48d781360dca0bfc581063a253a0bec17d02fe42fa068c8d701a115ee303857a955f19040b78ef50c7528a61f5847f089d1376315852b09b9277e1f984bc936f05346dd42e38b92))) (q (q (ReplayFast.packedGroup 6 0x23c8768e171c3a002c0088e29017e009402f81c31c31017e1cc80091ace0c5c7b182590009003670e800b000e0032008c25d0012359c7b18160801b389c0048d670456089c70a8e17007a00347148801218219c44d18e12801b00246b3803d000200a41de8e211c4a1654349400b800e002c70b854f002238840318e1d001a00246b3805f072a0ee41d983bb1c4a387c714808704ba0322031c0070016385c0088e210012359c713822b1c2a00f418b8f8d0f421e4471240378162383a009c6c50cf10036036800d017d00462a780291c52156470e83ad0f320036016830280170334003c0091ace0084003854f0016385c03590ed043e38540068e1d0aa238a486c80b6801b00246b380730319002e00380210aa6155471491a71c39001e003806d00d600246b38e1d063a385c0348def1c1d001e0068e290042001c03a8e16800f018c0068e29004200246b3800121da002c70e831d006e38841d58e1f0572001c38d867b043e385401e80b900ee004400940379ec602e43ba400b804200043cc82fb1c42002c01b81db20b9002e0048d6700421e64710832f0bbe002c3d04063804200246b380b31c2e43b410f8e1500c602e470e879900e6388205cc0091ace00f42518e1f075602de2c58e2081670034714802100eb02fc12e80210012359c1ca806300ea38743cc8e210bbe07bc0f08e1903c6077470a4075863a0012031c0090ad900460a2813c801b00840048d6721b2388405f8f6307760edc70e8e1f21ce1c6485884a3007a385410f8e170d8e078c70c4009804200347b18e210f3200847678e1d045238541128e17045e389c0108067001a3d8c71090d91c52154c40086d10e3600041d583af1c3e38947c4879f0842383c004813e801b089470b822f1c4e0084709806700023b3c1ca80110166086c12e8e211c52003403a83bd0272387470f8e25062a0ae427f82f30e2e1d742ca84de802308bc71380211d9e0e541128e171c26019c0088e2921b200341de8e211c3a389418a8555037e357a008c22f1c4e00847678395044a385c03182291c2a384c2a988010d9602dc34381bf1c4a0ebc72883b91c42004471140b79c4e385c2a985cb010e0a8c70f83b30af102c621f813e80eb0edc7674073816238941cd8f63043e385401e807307760ecc7148e1f044e389c19785df00ea0e5c33d8e1b0e6e0afc1e884fb1c460c1421a843d03da0872058c3b900e70084876406f8a4a152a032c565209226c42ee82cb0b8a152a014ce27076200a42a7822f0ace15946b38e171c3a0f5c1ed806100ca388c2868e251c260e84063815f09de407470d4065863605940328e1b06ea387c1cf82b905e61c6c33d807704563c12032c0b71c1e01a401090d880c30f5c26483da80530ec415e802907ae0f6c2e3895c805300a4033806900d6359c707817502a6385c14087dc80530af475790d8802700847b18e210f32387418e80b1015e383c77a8013085a389487d806b1c2e15541408fe7042d004e77a8e0f00423d8c71087991c3a0c7405880ad015e00a471290fb00d6385c2aa80131db20bca014cef51c1e00847b18e210f32387418e80b100c200a476f806b0aaa385a030c31d0e2e1c6c82f867b12b2000c03b40299ec6388401090d91c521e6405f8e1d0756001c15c8e1e8017390c33c4007863a3d3a000c031017238740708e1101ce03a40008395074e0e941cf8e291c4a387c259831906bd00060058e2501ca019470782f500ca383c0008e170502002c7128ebb0002385c05c8e1d05fe156438a80b91c3a000470b85590b96002c71280e11c2200c404280870546386470f83b509660d7c2d58e7a80030004014800b1c4a039405c8e1d00ca383c1128d6700de384a000c0651c1e00041128f08800300041128d66800302e470e80651c1e1084014800b1c4a039417f802f00020bd400340018172387418b800b1c4a03847088031010e000470f8073076a12cc1ab867b09ee0d8439b84f90799001e030868d21f21c6c003821d0a9e1e1a014c00b1c4a008c01480ea81cb008c0148f6301d5002e0708e1109aa00bc0058e17043a03a4073839d0cc103361138e268017039405c8e1d038e38a42ac80651c1e071421682ff019a04d400590ca838f07240e38e12839300bc04280871c32070c70f41c78426019470781c50172387421682ff019a05347a941c38b52091a0b6c6d31a460bda070c16d1c52038470b80651c1e070417f80290426070c76786cf1acd070e0b68e2900ca383c0e080830172387403082ff072a0edc1de83b10d1a387c7128e210e360ae4216850105e105b605c8e1d01c2385c2ac80651c1e05b4140813482db019470780e11c2e0a0405c8e1d074e019470781c105fe020c0708e170ab21c5209ac0b91c3a019470780cd004600a47b180bf1c420ebc1d58e250d22387a070c0e10d4d03ae87d8e2081c305ec07580651c1e070404180b91c3a018417f81351c52038422283a70446359c3418e150ce2054485b4135826a3884011802921b104d60bd80eb0a9e019470781c1010602e470e806105fe0e640b6868d1c521c6c2b38e27062a3b7c75040eb81720194109822701c3483c4a785750c1203aa05cc0e10172385c2b88573004600a409a418d875a388209ac9710cb5039603282811c1d02e60328e0f050202e2070c0b900ca) (ReplayFast.packedGroup 6 0x2e4c1e385bf01262eac1d3850f0a021e2c50581410e5a04bc69b450f879a2f243128bc7115a22c42f085cb0cb613cc05f43d190060f42280c3cd179218940498bab01662eec5e3881510da14045d085810c262e2427dc72d07921d9469d917f0a050f461e881cf151d0f465bb80b31776024c5d58bb309ae0f441e68bc9055216d40c0874f000e1d945d088151416450c84b43d1a122134426184cd151e2ecc5d08b7701262eac0598bbb08ae2f1c0c08e4913390f360498bab01662eec230861b07a224cc1e68b930986424427d43cd81662eec5e383c7227a0f3227dd13d074e20d21e8c0931756186c0598bbb178e2ecc26b8e3a879b02cc5dd8bc701262eac230861b0c721eac33683b38b7e179a174c2d30701024e27d83cd151e073c1e68a8f178e02cc5dd8b93078e0ecc5e4856312660f447c080930b962ecc0e1878b0f1a1cec38f8b890a1e25d417483328a1f0b4c16b850e87a32e4c1d98bc90ac602cc5dd8bc7078e16fc26a85031cfe1da2049cb9307662f242b180b317762f1c1e385bf079a2a3c8f683391e563a745c48ba10c260b5c3c180930e661e4c1e843b38aa21e9c3088bc70b7e24cc1d945518c222f1c2df855112660e9c3964551978e39bc5e0862f01662eec5e383c70eca140c26a878b0b7e108e435865a879b02cc5dd8bc708461d943d28b67079a2f242448a0b03961542211c42317420e9c4998bc7029e170457b44238182108a1e6c61d0799108e1d389330c5a02cc5dd8bc717260f1c2b387650f16140c28484d50396196c50585cb0912108c0e1456781662eec5e38b93078e16fc3968611179212041ee8d5885d30ba474e8ba08ac72f1c2adc4351711154672485088a1f43445d044fb971202cc5dd847708f213ec5e4450181662eec22f8b88838716fc0e144fb8912282a277c61310dd137e6889163083113762658f148967123482d44a38302463a059c0b309da22b445880be8943132c28c444581da46c221ac5850b1a2f02214c4cb0a25108e89e8bc887a3192c2f343cd9cda2e221adc2af0b821ee2059cbc7079a115405984c70996132425f850f17422a3c5c98bb30846282c07a8d150e761e941ad83d1078a2e22211c455178e12442438b8917922eac2c48e3723010f465d98a8f1742282c09280f51dd23b8c25081951d6d02ce1e68bc7115a22c40598bc909163e042428b891742172c5d583d10a2a108c8e38b92884716fc8c0873f0cda3f0c2f040b381660f465e38b89078a44245c940b396ce0f3405985cb0c3a2f1c22a8b89227a39b43d5866d21221782059cbc7079a11543308bc1016639bc3d5866d15ee17042f343cd8a262f1c26384cb099212fc5d08b93229a2ecc30985bf151e2d9c5bb89091f950d6e2638ba1097e13245e3907f06b62f2417983b717824194737845b1755071610081c487670e9c3dc43ad898e486a05bc0b720150e9e57b82a716ed069e07c81a687470a2461743a1808e193c10c4047808e12e21cfc0bf09e6380212bc2af013640bc12b439d81c609ba1cdc5c30f6d0e661cc846514810e661cc846908ea31ea1ccca2b08b628b21cbc44f01b24742093c05b082641a4093439384c60a9413a437f8c7a09e21bbc04b02e101be2e2806e827304e42d743758c8e09943cb434789e20d161f989be863308f43dd414b829606f486f42ff8876050217dc45f09ae408a17bc3ed06a2198c20e42f58b9201bc56482b085e718ac27682f18bb6196a170c2af05522c72167c06d23f10b2e3098e68857337ac1b28de8856b04c478f40ab81560c02151c02f00660b8c8b9429993ca0a6407a80f914110a6652380f3173d0a5e1c984c306be026213ecf691c9e09247b642599c7e3d341248f48844708f4030421b8b3e25e414d4213855226ba0f7ccb90b862d1a0f0d1d5222232da0edc5c7113107260198242838f11b441a41c5830615220e1c3c70bc106362a4860b04f905d6170898482db04d40b6413984660a6a09ac13520ca04e20a9c5f30bde21ba09ac153026905b630e8c1a82c318443c7415d898e14620a9c5db0c3a237446c80be8273186c30e8c0e826b186430e8c1c81d700c400f812081d303a407a80f7152103a656580f31745039e0728ac501e62e6a072c0f501ee2a22070cb5716960f1c59a40cd95c603cc5e540c981923a8c0ad8d9e819305240a88d868173185447240b79b460c8c6fc40b39782160c5e340b1819e217a03cc3eb084d01d62418d3c80e70abc2e18f5080c70abc2e18f5a80c316e48a7405f8b9a16142f040378b9610aa014c2b3059d00962e0864c8023133c83a400da1d206c2005c2a716e500267da8170800f19143099036800b266c0aa816502b900060068e21000a01b400580071c4e08ac1138e151c2e000433890c10d3e200470c8e29077643c2000c0091ace00f47b180010f4242dc196814502a200dc711400d800e00141d680291c5201b48788e1904b601847b58361001619441bb837f1c3e386c1d18599056a0d14393875f0ba900160038e271fa200246b384dd000e00440148e2904ba38741d3800d001600246b38001000a0f6c7608e251c2606fc2ca816c8023003470e800b1c42004470f80251c3243c40048d6721ce1c6c33d83171ec6215c03c40258022387c70e8e21000e389c7e8800b0012359c873871921621b1a008ce21001a)) (q (ReplayFast.packedGroup 6 0x1a4411582788d8b11b42c0861d0c32206c47188d90d891af63df83cf08da1d142c0806900ce05c4076883f0be618e43d2873b0d7920fe3a28581079e11b440e861108061cfc3a0866d0f5a18e430e88f1109617042f3886f07920aac444481d8bde17dc1f443cf8e8a1604034806713a621dc2e0850b08aa0f3c77588b9055620744bd817101da20fc24389410f7e0f242f38e890f1617dc6bf483f903a25ec4c983e100ce01a40b880ed10ee0f3c45c82ab1dd6142c22a89d30b822484323886e903b0f3c285848d10cd0f3e285845513a621dc2e087450456238413f83cf103a20fc076897b05c2184c43783e107c6264c47689a690fb0f8427747458e8a20743a2887700d6019c118820711720aac77589d30b8207d43dc9073135a03b41c98920903b191c49047458a161d14035806720a51d1622a895d10fa26b424389350b2226b4076894900da01ac2738659112a15e43a287a50dae2074444914511651d1639d8d150e8921f64f2845509261efc44a806900ce05c407686bd0e861d0437687ad113e222443e861d1cda22ca44fc06b00ce0a2445f823103ea0e4a35ec8ed0d7a1d1244ac94d11291d163a2889e92bb02f44f483d70b9225724f4c0bd07b52796432833492e31724816493b80da01a4033893b1e3a25c479349c5938a11f423287f2938b1fa4234892c8fb71f6c3ee49c38f7e01a4033880b01920f244e948b180d2019c19a81171162202a3edc28b05121f6a34bc7dd0d2e20924d7c28b1189198e3068662935b01a40338170933f121c28548d980da01ac32c8e9a8d8b23b446c869104f622fc07682a903021af439c87410dfe1eb43624865890621924cdc5bb1d59261e36c917f038524ae2c081c28daf201c31c412980d2019c0118017025205c4454438d871a1b5a348c06d00d224aa0ecc2a90d21074e0ec80ad03a525e61888f8291c301a403388e092e30c8c6cd4959a23622e24a4c48d0a15246e2608dcc9213127c1ab48f5823a0682474c5cd0125239e32287b891cb16f413348e1821e05c246fc11d23fa061a46ec06900ce36246cc814d1b7122c624d80b0915b0f842a848998b7217342f04871952e0a24542486789060cd2403c61b0c3a235220dc5711c1223a48064147822e4594010811704fe4214306841b00ba09b4403814690bf0a9c1548a6c90b743242d9457190ce15c46fd481f903e30e41e38c46903f0f0c1e48c5286ef3d2c1bb481595fa0abc54a480784d64212400c26504c62d8a3d0c5c905be13344a44775855a1dd20d0c4cf083d01162df8044833b06740d0819f1d890676000819d1cb11e7e0c091e88f330a245f747939a0a326466b479185ce1e3e2e48902861f0c3c6bd4787a012404418590188eeb1ff407c85de8edb403c80b8315203512be25783b505991da6263841e8ebf40a420e43a581060e923aec57308350fe626a83f909fa362a1fcc3f91e61001e154800687f313fc78342b58c1e0fec1fc8034826304c415a8e3506d63cba39bcdb5158e152a394c2a9054a2a4a393cccd1a0a33c422b8ce283831c9c0dd81c11df51c9e4708eee846b08d46d481bd1b1d1c9687181b88e470edc46f46db9cde1b6c03046938d26415238fc47108da2c8a38dc2a514d51c6607489e901f2283222ec71908ba288c22d8a1888bb117423a8c188e33285c601846918191c5e5878afb050e27da0ccc1b1100e0662231c421149e326c2318a388e2b193c28c44b1949e294c647847919d512b6258812b095a1062389c6070c1615da385c45920d626b419946f38b7e1eca2bfc0ab0afd1b4e2138609066d1b4622f83e509ae207a15bc2b71a29084e3688213233e2e72368c9fd140e11ac500446f8c8a191c5b8421388f211bc5bf41a78e061c1c39e86b10eaa34540d384fd22ed001e1f181810c8e001c43784fd04251b3e381873d1a290c0e31682bf0b2e0c0a363c3c70bcd1b168ee86388d7b11b468a46818bae1a02353c2d300dd1a7e2dc80928d2747fc47a469183020f8c37990e48d1b2d6454a80f917a1077e0ef81dd1f891a2e8348ac681cf039c52180f914091a1e1f58ed08cf719ec35e80f501e62e9233dca4d13d603e450740cd819a299233cc14f0eca184c16b83c308d60b2c28481a3068519c60498aa701f2315a332c3f309e236f431681f90899198e303844e8c7b39ac5d145ed8f8612d22efc2b704e917561f98dbd1b063c0a2e9c533087607e476645ab87e613c441989c30c5a159c0fc84530a66175c79545a98c0e183479f45a7933e0a941568aa88b372d8c23b8b5a8b2f13d47ae40e381c6050a2cac1910975162e8da80928ae7041408a8034834f0ab40d34571862a35f22b7c34d10b5144625f85108a1f00bc287456d899a46f21a4c4bf0691159e26085ec8ac7171488f45618b26261a2adc61923b5154630988e6874b0e94438450f80364782280c6150ed910d615689c487a30e648e643cd857e0b2420e43a78c2218545db431b80b2423205bc0b71b460c6c189830d1bd502de05b83a7064e0c7c6fb43a79ff60cb46f340b7816e3ff2059d171038d024e49980b31776024c5d583d117260f3426b8bb3074e2e221e6cbc7079a2f242ad80b317762f1c1e385010a061da433684348a030f342b08bc8886b02cc5dd8bc707670f1c1d943a781660f441ee83cd17922f1c21a8b671776) (q (ReplayFast.packedGroup 6 0x29401d805308390fee052803b00aa01ba1f4c0f907d10f3e2618351008d0e8626088ee873f001481f42b989da38020e2c4630961010632185ef0c8e19243228c3f188a142c1d08c4109ce12fc28987bd08aa0efc2168581073e312431c87a50e1a0ae432d860507f6305425a8c3906720dbc0e283cf008204ac20e41c5885a0e7c3238643188a191461f83a11882139c08b87bd057212fc32d8605182a16042f7851308aa312431c87a50e1a0efc61d881d01da14cc24381c51e961a5e1168170857310b42c085ef0c8e191461f83a1188212fc273851308aa0e7c62486390f5619b43de83bf0c920ae2299c4990c5a3b349038532873f00143238645187e190c62288ff073d10b6323842d10da3122216c6450c8e30fc1d08c410f7a0efc25f84e70a2611543218c450bde192434b86390f5619b421682b98b960ae2216c5ef0c8e191461f83a1188212fc273851308aa190c62286970c721e8c3778d63022e310c5e687bd0bf220cc6b28c3d02ae355c2ac842d05091a5e08b86919886160c62343a18c8e190c62283a10b8e19148418c3e874313e41ee8647103e2f341d08645187e13c43488657214d1a463238c3d09f231242308d5b0512126c249908b16d90e86323881f09f20f7461c8c470a16190c6228645187e357427e8d5b105231241e7869110660e8461e8493110607e469c9059085a354a348c5cb0bae310c2c18e6f1ec2070a1cfc625073d17f68c581c287f7130c1a885c7137e12e481e83fb032115f600280be8a17142c3238645187e12fc2618c4107ba207c6a3450b8c8e190c4778c448a0b139c28943cf8c8e190c6228645187e1314477438d898644121bdc4f108990ae62f08c46838b191c3218c450c8a30fc32484b5137e0ce461c86a706d9059e00281c4825318ac32d85cb053617f42cf41178bae198205ec645207101b616c909c80d7001408c91f480d339b42c48f610089019e15c8d6e804f0c447e6400590520012011c51d06f5005e6d2815f1e15001600b8023099e1944002811d11be1c9413f400580d2008c00281170fb6019c0134069802e008c2678651017a24ba033c06900ce02c442b841300d5009e14688888047045c03480670046127405881170046127405e83db002e01b403387e9016e244c81e80268047001408b81290fd21fb41c687db002e132c011816701da09ec0d987e10d210e36002811702521fa43f68471101216243ea85c1002e132c24c87f30a32186c1df91971cd9059e2388117101216243ea85c1002e1f7430e8e6d0f4a1eac39d866d1a2a179c3fb83bf09c61642094c017000a132c3288913017a0a2c462812900d5001600b811700d2019c4058005071a059c08e849901610e3608b895880d723740368067104a24ec1858323136d001608b89591282045c405801700d625ec00284cb0ca2244c46e82d712e2257a002c941022e202c05e806d00d2019c1ed849d016e0014489857d004d01ae4a08017022e02f47b2811d07b6270a00bc117017a01a40338023002e01ac1c6880b13a6215c4a08123016211fc3df83db12d90e3608b838d079e1fa41038117071a01ac1e787dd0c3a202403680690046005c13f82790246181c3488a2909aa427c3df43cf80d6045c05e806900ce008c00b8857024602c423f83db135e0a2c34b438d802e008c08b812102ce045c3ed80170046045c090885680d7045c03588a882cf045c42b880a80d701ac6a5414782a205346e1406b822e051c0b387cf00d60f3c36b87a7071a191c3f143cf822e27121c6c11710121f54308835a866b139c32d406b80d6019c8304167828e201c08b8023002e048c145881b109623544788469066a1704157828b00d2019c0b3815f118a344c8b7433580ce0a2c46a846911e2212c2e082af0c2201b40a8814d1b76345c21685050f7e0a2c46a846911e2212c2e08807118a162473687ab0cda179c1e289711195059e2e080ed118a39b419a87ad0d46059a19ac06d00d2162473687ab0cda179c1df83171276104c7944147822e008c00b8123132623dc4588941022e202c09780bd00d2019c0588413127604a64b883d6822f142c35e83cf0e8a160411581290d8a051c08b827f0669051e28586bd08aa0e340a38334822f1b5c3d286111042045c19a46c58a161af436241298e8a08ac28586bd079e160409486c591c20cd2094c7bf08da1b5c3d2873b0f4e0ffc36280ed04fe04a2362c46d0c222074787899110c20d6c415450b8d7a0f3c30887450b02008c28589ad12921154076822b0dae1e9439d86c511c209e40c8860d182a208468a8d31130120864bb885d104e24142e092208d8b1d142c083cf0d7a142c22a86d70f5619b44d680ed129224d426586c5125225dc42e85c10bce0f1432885c912891b163d5866d0f4a1cec6988407125a264443082d70b820b4c265822b0b0219442c785c911a601bc4a885e30b9a255235ec99f10ca0f3c3a285810d7a08ac4bb885d0b822254432806d00d2238413c8827119e18343038905055e1874227864720851af61e787450b021efc23686bd11c21b1431c87a50c2220e4410893d10aa170491088fa90730f3c3a285810f7e11b435e88e10d8a18e43d2873b0c2220fc1e4822b107209fc076891d080e488416985b7105920fe1e787450b0211b447086c50c721eb43b5850309aa) (ReplayFast.packedGroup 6 0x9ea02bc0570172083410383f723d621ba1fbc20d00ae02e429185812322081c48185c918e20b4c58f80410c221bbc5568c7f23120e02106c0570a6602e602b85890172081c6058b3b041a47ac8ce420d8b12160410389030b9232ac291919105a6337c321861115960e041e186ef19ad02e602b858918160a245d140578172081c1fb80b9041a18c42c0917d12060b4c2e4906900ae257c02091eb04fe45b407682cb0af60a9c42a457b90c22f321fbc0b9040e02e4106895f0b0245f4481864f0b9245cc83486ef05a609e413f860d01da016c3f685950af6217c1fb8b108af7010430887b905961cf4723886687ef217c1578aa481fb32840208611055e01cc3c783390682116c64c8c9301fa3232106c20d01720fdc10386310b0245f448185c920d2015e02b801f058247ac26e80a709323fd407e90a087ef02e4103820d017218c42c0917d120617241ee80210b0247ac13c827f093a046416787850af50a161fb8202841b160405c82710b120a1410686ef804202fa142c5b7204e240a106c5890172235448282070b02240c2e483dd22fa0b4c30e84710a4618c4010827904fe226c306825f01da016c20382cf0e7215d42bd86ef041a1964142812d08a6124c3c2c2250f09241658682af1541235623885890b02081c8be82d30f1f09fc3c888d48e2b081c3c742eb8e2a0bac2e847918c8e190c63540b98c6e02e435e80b9120a2d6c57480930c221e42482c0b912be0104308885705122fb45e6864d047a1c248a34791a2022db205cc58901721c9648285ff95f20a9c5bc40b98172024c2c48af90b7a17fc31585230c2200842c0899f040208244c08fb3176a0ad43928b7880af1e4491580570ba102e62ff85890a46160414489811866190c05c499f8b0245f448185c90c9e18ac1618791245622c22ffc5890b0217fa4c9c2c305cd255609280008bff148c30885ff01262be432185bd13023e7c7d983e1176a2eb44198b790b9625322ffc5230bfe07d448185b712a917fe14489810bfe190c6194955a2fa240c169864f0b920a341448c3314422a844c98643100a25524c9cc3315422ffc61489918c8619e24afc95f194216f4594495f8b72170459340b9851230cc58685bd1f66308426282cb01da06cc5ee817b017117fe4af82890bfe30cc5868aa10b7a23124c0c2d305ae258c4bdcbff05122e524bbc75f14da0aac542496d92ea2ed24afc2890eea2a824aec0f9000125662fb840092ab3e7c16583e101f22d822efc2ad0bbd254615782ab15052536153823d1f3e17ec1c749498b0e160c59445ed8c12139c2f68334921b243451b494585b6258a4a0c42b016a17641ab4123a3c6048a494c05500b206e2471c92911c5234e2e488d2927b0b7c4b1493b89d61452496c92d0b064502478c20711e124d61f888fe802312cc008492f804216042a4854d0c12149c294864f0ae61072496cbc30b0e2e2a494c5b90b822d32490caf5123b0a9c5ba491785560a9458b4913972a024c1a08bb4920b0aac1528b1a91ff0824100803491f700842c0888f1fde082401a48e18f9e238247bc5130fb61462478c0210b0215240c688ed8a4e14a444a48e39a0e16f45a7479388ee1e4a470c5731a892376236845b195d236601085810a9a151c172818291ab03b416548d3804216042a682db05c5233e0108581241a0b7c3d085450a5215ca465c48300f11a4e2938692849b093404c48c5855a03e427748bf8036029a45cc883076a22ca0aec48d02b922ce1f684c10b2b165406d84ba83f347b40fc89de9163015c0dc48a987da183a44fc1811091225608f8894832f036c0cb42578b86095a44ac10b006913962df88e68693139425a83490b220d4c1aa8f40911316fc8d745df87c203e42ef840290ef24641448cc890df28ac1458be2900f0fd44034867992231f2343c47f0d0d21965f4902108f6421c509486185162892299c53317c513767f884dd0851217635e8bcd15fe2a5c5ad8be717ca2f845f6884b84c6209e11e884a8d7b209c35e8b6c90af3eac574485593e20a2c57f45a3847a168a425c34107ca060476984aa907f06045e645d389e2174a41cc151029236321b5c4f50af90d8e098815100cf019c48b836306d635c2415c0210af90bc631684f505e1207e20e881f0341209e15282ab1621209626b908890430444267848d0372146417581a0903f0fac24d46a786a21a9a40dc6890461202e08e91fc8157259c055457f8c1218342bf475f855a0abc57446a582f61a92002c0050ebd0ad600282b48ebb00143ae431b800a0c6a2b9c0050ae5137600284dc854700141514809800a272a403c00523811fde00290ce830700140c147f3800a26e2081c00502050a0e00282828fdb00148ec4107800a041a3f4c00523e1025e00280968fc700148e342e3800a0b8a3f0c0051d191aa600286a88fbb001482b47db800a43ea101c00504051f560029040806b001401a47cf800a40a23dfc4eb090a144a3a2c4e7182a474c25c472584be07c22e9c62d0ba61992282c4bf0a0902fe00282f3017d1b5e36b870d851a0a2450946d7a3862d6a362c52b24251af615382a515d11a9e2e386808d4718740e3450b8a1602f2330c2a7241114ce1448b7e8a17135433044b18cc2172c4d98590895f00bc8d244638302026c0d542cd8c0a0b342578e00885b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42e26683f1213a106416c810b02ea0e7a296c3dd016d02e6305852d0171145e32f822904f2181c01080bf1d9e13b428b82bd857a196a170c2e109dd2ca611e8b3c964f12441bf8b258452197a58fc3c3198d2c5e32382a909dd25ce4b98c8b1906115c64b497392e6381c22c8ce692e725cc66a4b118e622bde1e282d711ad2b9e2a0886104f1219e6518d0d0b0a219c5218d0890470f244114add8b0a0f1456cc2d70e151e4e64c87931909054e32185b902a52b1e56389469597312c26b8c4e958f0b7c26685c9240a2b247784ac586723e820a9c15310692ade1698072956b2ac44a38337020a04540c14aad8a462aa62c7896286f70fcc316837a8ccb130c33242b58a460ad222dc45b08e211945cc445b9702116c5bf4aa79952118465349978a3a0f94335490392062e642308b9c8abf265c2af4aa58c5615d43074a9585be246a533c64314cd2a3e2b6820305c52a0e0ba827a93c308f41238e7893bb278423289dc94970bf438cc49d23a1046e08d81090305053e07a881d029d03a638c80e9149529f61e4889894db08f436d4a6b8b9a070a533c5bd0f6d23b619b8ab111da251a2b4c5970ad105d630681748d27148c34943038606473a151c02b0545075623081d485c715b41714951854e2542467c5c9119d251601e89a28b2f18b42cb450f8062143a2b6c5271289128e1f7856c82fb020c0be43bb8c8e128a1c7c643071d02ce23680b285f7191417d41538bd2054a032c3bb00c9035606380d48b3b16e42ce405f8b72017a17bc4c305ed19ae30a866a8fe7121c3f9471f8e3e47ba52fc5c32179008e30f802294ab163c44d4a4784ca2d7238fd1f30e3e11dc59c4a438b1e148c10391911483352c02d916a94532734914813e93d327a415782a7154d282e1548a6893d32c641548a7a9017148c40c4097823a202c0c38207012d27962c7917c836f047440591c4812f06dc04b47158b1e1c524efc5c90a8d15fe302857e917322cc1ac812b117115d63068d83182914be2c785232322352c851802100b60b3c2ba40b98a5e02e23c9c6310f25274e3f185149397318441a42f185e215f24e2c895040609fa0bac26b112a05d43f449c39ff244947f145758c5615d44dcc5db0af9267e3f4899e87e318341f883ef073d269e15382ab16f1002600484d1134d26de4db8aa9054e29f24dbc2a9055e2c6a4d9c643002926be315865b0bb620aa4d6c6470c862f6a15ac62b0569269e0539138933f040c017839e931713ac28b4205840a3df24c0c73d10d103f607e8a67054e2a0a42ec98110ba30124c0c46d08c2300a4a4c9cd000124b61448014921b0eb426a818a920b0ab47af490388da116c5d348fb83961422478c3af242d234e5508289152117762ee906490df2ef42368ba290cb09845ee485d88b630423c7c61d13151e1630c87848daf0f8c74846919b0604ac13d45338a660a9c1528ae48a672bf41558b58820f041c175418f87e6063c83e43a38c1a09b48e842eb84f209fc08c87e88343199c50a40fd855e0aa4573405780ae1e3c17583a30c6203f4437885c81fb1e3c4af80570dae1a442c189490f1e0e8c2998c770f1e0e8c02b82070b02428c433860b0342464c07e469180ae1e3c64e869116492176145890c8d230bac30891010d211e3e02b85890b0e0e8c3c78c2f10de0a2c52f478f8b12161c02b83a30f1e219c66d478f8b12161c02b8b4f15ba0e8c4718533197e0abc103847105ae1e3a299c2070a66234a2d1c2650b45215e323864318cd1e1630d861d182514ce13690a28747015c1d1853312590e8e02b892d0b0e162402b83a28e8b04ec34945ed897e17b236bcab50b062ada2f6c6030bd914ce14482eb97d6160c5f741a19902160c642405780ae219c0d082eb00ae14cc41086d683430684299895f0082184435e878483430bac2c080570a66226c4af8bef17c22d6c3a281a10dad1d16020861115fe0aac3ce876b0e662fb42678be910ca2f3436c823d23d213540bd8883036a2f9c04883410f950bae02b886710ba015c29989770e8a160444d852312be010430887b30dfe18ac17982eb12ee0a2442b887101262db45c18265047a0604150485d8a6625dc3a2895f008218443c2c7b30f3a1bfc3bb876b0b02015c299889b12be18dc1448857012644ec5c58b7d16da1e1436c47458b02015c299889b0a46257c020861117da2bfc5f78a9717c20abc3ce86b10e66219c3a28be90c560bcc13482eb10b91d1604d82af00820f1c3e5838106720d041698be712360fb426084bb01da05ec0d544b39166395a175c4c70e8906862c081a1096648341f888fa8343123408882eb034114ce02b853311aa219c42a48d580421f823a2c7451153360c454489b8a4624f2437c20723d514ce02b853310cf00844788d4b2146218616e826b112914ce29988558b12214642582892375212e5b4828d144114ce2c487910b02015c291893d0c2214cc1928465065611dc6748b491976421c1c08ad88a67015c845858100ae148c49e85890af614cc6148289227514ce2d387911662184439687b30eca1bfc3bb85330512024c57c8b9516f2412c3c2c23d09aa04a22bdc4cf06ef421c08881b906ee06ca299cc33161a2da45508bff17ba0c64825817b030213544418c2082ff05fc4288de7064237da1fbc2ab109508363f480b9912a) (ReplayFast.packedGroup 6 0xcac6f5406580ca36920bad0650762177208ec79b100e00d208cc8871dae0c4476d40c590ea361a058c7351b0a3b52035c0e300d60c9c18f8e0880d737c419690068027004c85d806a802701ac009810f023201f2035c56100d6004c0588ff10996089424c811d11be06e402e839f014d02c6249908b093501ae827806a815b3cc47918da080d7004c03580ad09a2137416d8685020d02b6103806b002606dc8b98247015a14bc10e881a815b01ac00984dd015a13442a082db0d0a0baa056c013048e13740ba806b00ba16041ee81b70a8241a4173827f027e0afc07680b1015a28e451580c5145902b60cd80ad03fe3814798803d02963e4a058c06b002606dc1239069027e02c2035c259002600841038549031a14a4293806a84b3004c1238013145223d412c84a112ae160413e82072146163c037825f016228d45128a330d2228dc53689f084fb096405b90a30b1e181c7a18f710cb5096600984dd0026073c1ee4247821e05e2071c0e3048e0c841918e0c848f38141949018847f329463c83c71935089608783a480cb3ccc1918f248027004c84583f100260194103827904fe008443041ff83fe296c1e28a3a80cb0194103806e841b41647b8871080cb004c103827904fe0084430802100ca08341db857c841b081c010801304fe047c13c826b041a019411d860711da089211dc3530af908968ca865a80cb0894103801304f208c413f811f0c1a0084135820d0c16181c16880650b1e3d0c32d4225840e09e430582270a91088620b864f0a9507162a1865082eb05d40e241ff87860f2451e4175949e05d20efc4cd0721004e0ff8013040e077a108c2b9105507fe102820704f209ac136801303fb090c0fdc06f0fda02d20efca4100dd051e82c85650e21048e2eb842a81c74024801832f1bd902be28e88ac80b7016c09140ad9ba23ee418b8fae809b3dc41684013802602bc0568a4903be28a40a38499009a038a0a3c63b0c0e013c13c40ad815e02b4114827f02de145a056c0af028e0514009827112e6124c0ef820704f209fc010826b02d2091c11280ad08261be46868ca30b0a34220efc22f015d051e5a48aae802f051c00b41d7999633bc7188ce0815f02bc1038279046209ac297821c815f081c01080af1482075c2b08499105a193c47b4027804e106a0ebc20704fe02bc8b5801f1482004c52480ed0b0212541bf8a43105a0c142e483dd016e322c6418ca3018b3ad422340af840e09e40108581002608144cf80c5164e197c22a89e90b1e01c4598857518c202bc0e0c7851069031632f85610925013602b8866802701343188057002612641e880c51452038e1088271044208b40ff8f971e6e091c0a686f8818b01343188013093214bc1038d4b00421e14514916b003e016c182882d0b6e193c2e488f700ae190c1ee80b7016228c45128a2b10be071a052c869167d004e0268013014a02b6114827f02de05a40a280570c6209c411282450df2145c4ab40a5845e004e103827904d6004c2978077843a08c2038c5c905b620b2009c04d040e09fc08982790c0e051413881df09f2197c4b880e30b52360c052852f044e0a5441584ed0cb63dc4009823500e201dc05682811b1e36446b48d97033e010c124867e815b0a3c89286f51b2e44546d740779b56371c88c8d9280e303146e2401380e202b40e0803d03ba01dc00981fa838309641408ef91dda08fc71740ad838202b401e80770ce619dc35f86bb03fa075c13e40ad9ed23d2411f8e5a80e308ec170803d03ba07ec35f82bd0ce602b403842e184b20a0478883171e19096614791250df6397433b8fdc847707044d1803d057a07ec0fe823b04fa096411f8e62857b1b0c35f86bb0ce6075c54142958a1a0af20efc63116710136026820704f209fc30581df22d6016c2a441df840e09fc076827904d609b430586070c1a01342b08271028a044c2a490eb1986008479f87ed059e193c2e4819100761c4c0b4816f044a104c0ef85190cde144a0efc2950dea1a6437b86bf0c86255c1ee882b13860ef40ef83f9191e2ae464383e105c10fe63b68f85169a13fc1fc8fdf22923d9a5a6cd050b0a34020efcfbd1d2a077c02181fa93873e8c0ef81fb00863a1c74b85991ced1c4e010827904d6197c2498231017e087237ccf371fc60a044e1441393721c4a026c5610b02081c13c827f04be104c8b584991452013452180b10d23190c51c8a6514a62934530861f07c20bb4309855d8a3a17342ae4413840e1584057c20504f209ac1178227048e028c1388145052a1bec33b86f90d7209e459c84f90d22038c20980af1fba00f471e8e5b1cba44647174b398926197a413c2af104d26d66e58dcf0616372220dc41b1bb903160628dad1baa35b44da8db693473e6418b8f9c800f184c003441b9bae0c2c6ec43a584f6038c0b84027804e0c8c18b8fc8804f009c7e740c59ada37740628d951b5a37641d28dde842309fc026916a83af031c0eb417f82fe106a057c2950dea1bec8608677134601c47ee80af1c9a38b41088e4e95073f745414413846a0a5437a869908262ce406181d680bb016c02e827e969308b41bf816f04fd2ce66b48d6d229235aa541ce59062e3952209cd911b6e45246d443f1809e01f408f827e873f104c16c8a8282eb05d423c845f14a505d652e846719d5)) (q (ReplayFast.packedGroup 6 0x235c1a083bf1842057452b44a196622be44898f6e881b2e3c1448bf4874313541d641f38dde09a40288b310026113c3c286390f4a1eac3bc87730cda07cc20683a1074a128426982ab14e629e40118a7a89a7024c3508a8c89430abc15680930d422bd2206c785106a26cc144893283e709a43c286390f561c840f9883507420be41d2c3a31e8e2a1a1d1c2af055a2baa1d0c75f10e10be631c87ab0cda0b861e285e6853f0fb42738c150322159c0188f410f7909ee56985cd15a907ce32386430082215c62891e718b5014613d80130a4a0144037829f22e641a40f984d311dd0a7e1d0829e859f13042d5429f80de0b74028852509fe44c213dc01300a209a4037906922e614940fe81f384de0b1a028c63100a211540f989570a0a07f20f9c051002612bc0f0d021051202968df847722a10146037827b22e61134318806f03c209ec159858f22e6087414f83dd092641a43c285c50a4a08ec1698013089e172c31c87a50e7609bc12181f300a20b3c28b83a5094221a405242cf8a5e010214fc4bf09ce0be41aa8f1884f70e840f0c1fd00de063c159858f05a61714009844f1dca1944207840d0f0a18e43d2874f046643240f0827b0caa1c4419c82e10a3225441d1427b8f0a18e43d286550e220ce4295827a83c30f7432286471ab6078462f427b8e9e1c043c286110e5a0a7c13d82ce8a5f346c6aa83171ab514ae15680fc8a332af455d9025157d0e8e31c87a70c22170c10588e712b62b4216ac1c309ca2b4214fc7010c2201cc39682d50746060414f45178c721eac33685e3041514362e285a484f716fc13d829b228e291a13dcc39189e09ec84f40a5814a32c227fc60d0c0e43244a044e988e20102257c5c51dc912862e0840710d229cc07c8aee84ff256439640a5874a170c05241fd8b8a01bc292917320d2113413f81fc88db0ce42b54457a1fa2c2c2e08c32889f16041598056889b090c21543a387462c4c2df8b1a88370b5c0c941ed895e07b2209cec3048216c21fcc4831a990fd66328c5908ae31721f8c5d90af903fe316884509e203fa1e8c7650f16261a1e7cc0b130e2fca1dec5cd068216721d2c3a51956170c59d43a58b8216fc59643a38b861704629439f902a0a9c50541078c221cb43d2878b00ae0e7c23681c70c4e17d4083439f97e630245358c0687232f6c5eb8bcf14d62f621bfc1810542166436a437985421b541abc23306a70ce405a433187da17b455242d18b9a072c16842ff85fe32f2196c37900dd0cae1958c190c3e30c2195c6210c4633b2193ca95158d0c962639204861f2d0404d8cb2861b16f42d142ff88ae32ca17cc4bf09ce011a175c5810ac6015a170ca7714e6409453a427d84fa2cd42df8b5685ab19243258b43168a156c59742d18bfa3502167ccbb196e409465842c787e63c0a15fd08101dd0af623582ca85733f5c202429588f2208a147cccf19ba0bb4643428599da337422b8d00831f250416080b481ff3cac0c740d381fe034c00042838c8e190c636427f803e00742ec824306ae16ca13ec5c30b82331a13dcacb189909e67e08ef084db22648528ef684d7139c1e7423f8c5608fa12cc93f12220c8c4bc41fb994631e41a08c9483e714940f981fa849b026c3e2423f8a563d5c819857684773b0c89985ac844b481c17f8882842314ac103c1e30b65081626588ee839333845948c5880bb14c40e4805c8407012c0dc416b816e08b408fc16b200a047c80383131ffd05ae3c3830f20060c547fe411f863e0c34806411384860b52087d01f047d042e1208ec31381041e61681f11611038e31685d9236d02e6322864718c501c666b893719e901761a782d480b70f1c744401380b6004c01090a3040e352c3ea86070c161ea40b78169089e0174117854880b7016c038801309ba121c7f8810700620fd42be90a3027a13a417c8926812f0f245ff40718ac2008402d8107003e00c400987d500e22a3c04b810f02e2029c0cc409780b6025c00980e3047501c66a5802100b6041c01982430a4e007c0188013012e043c24e80b90456428c038860707460174795854b0506428426c40e3806218bc52540b983f609dc071405b840e008405c80130fe602e4010810b04fe09e430586070026047c02d8a430a96193c47b82951275042e009847f0216044a08fc2790c0e0842089c47f098e0892081c23d155502e62b081130172411c010810304fe09ec564826d00ba02641638202820702e4089802102063f041038ec304f201c402e824c8227044c01080b92146004c306860704da1c64102899f040e01c2089c0b9040e23b2081c7150173158405c816b023e081c010801304fe09e4306860704d609f40898259020509f624e916b003e47fc12fd1270899047e103801302d6008413f8279023e1fa412cc2f90af9082e4db883482d702e411d820b0042004c115827f04f21f54303826d0e320dac0b58452841702e4105823b840e09e4118826b0439082e00983eb21160084115827f04f22b9c08f86070c1601bc3f4820b047607fa05cc0210026096417e80b9040e09fc91589e4817302e440c826d04d6271212cc58f040e008413c89b9129d05ae0b58448848f0c447d6405d80ba0b3a112cd2f0a3107fe833803106b906de04d91fa831b3e5418b8f8681c73c0c8cc828480d701ac0718331064a) (ReplayFast.packedGroup 6 0x18c40288919001724cc7b988350c72002c1b887ab0f5a0f1c336876b0a060e8c26a89ae86df166c810828d210e433423b8a1285f300a405780290b8a20c40fe4175814a421c8ab8a06815f171412540698052004c22783e91fe2137422a80af02ea208423f884b09fe0be41468a19142a284c05f861b00d2173450e42f995ca2d6411e86db017e2d920bac3e9089e004c01480af09ba1154598853309fe0be44d984cb0c221cb43dc8e89106a1ecc3c5873d077e186c83d81750f7a303c5fa836f18050be629984dd08aa132c6058b6917fe2c345ee828d04c608f4510829b17de201438182d71302305a057c4dd08aa2cc430e828b051202bc4108a0d13fa0be44ff40af8512024c30e84dd08aa3fc459884cb015e18e43d5866d0bce0efc2c8840d89da15f2057c64305120a2c30e8b79172a28345d180bf04ca20145c58bc3175a0b5c05743e9840a00a21d2c6450c8e2f521d1c3a3054a0aac58a8917163229ac58943a38126002c1b88a6b124105d626584eb127612c40ba43a184ca0a9c150439f85a627921bfc05f11ce2ed21bac96d17450dc657582a716dd01462ff805086df45d42228d148017002c579405f80be2be42e18b94866b2bc41578a88863f0bcc2eb862b0d020cd43f342d5878a45545c2405f8b7e1704575405181262e8c5de8b690c861a8a014c029002618c402f887700be00a400980510c7a39c4238879881fb00843f9405180be014459880290026113c07e831f08aa141416a431f92ee0ab4155847114e10b5616a828917e611c45f042d58c220b54144801517ce2f8c54b83e3107e212216ac61108e211941e28cd11a760a242e59065180503f602f80130052116c02889331662113c83280fd0b96058202fc051166200a4009844f00be0b542d3831f16621e641d082891866302c614899115410c7e0498ba315222e545de899117150b5616a8905063e0a2454c8bf317fa03e40a9431f86de0104144831f152d0dbe1b78289153a2a6c54f82d70c8602ca1b7c289063e190c60480f910390c7e30888350e5a17cc30b83d1118a301216ac93301fa09ee30888350e5a185c30e8b5d07a22d8a02fc05f0052014400982d50f320e8413d8b31051230cc6058aa1161a308416b834112ea0b868bc8f6e85ab2cc45d18a9115f22e545c582d705aa15d42f682c7175a460439f87bd0e620efc46b42d5972a2ed4250917912e9017e01480510026113c02f827b897e139c3de87f7008d017e598805f026b03f415682ab0e35017e02f827b051220d409a85f317e6231454c427b8c8a17bc2fb864319a20fa456a41358c2220d43ca84ff0be217cc30b81350efa40ec1a084d51efd017e3088933012620d4396864d0f6617d430e81350f161c2483d8b5f16ba2d6c540804506fe2d62014c02900be09ec170801305120b52170cc2908ee2fba16acbbd053f11dc5c5427b8026017c014845500a209ec4bd85a716620a7c67d86110f2a0a243988c3315422c345f78c2109a6026c1a0831f06dd0a7e67d861114a22a4457c8913156e1a1a13dc3ed1cae14441489117116505b60b682ad0556275a0b6c9ed055e276202fc02900a22cc4009805f04f60a7c0b682d51fe611dc7df42d59fd62e4214fc013059e078213dc97708ee07cc53b82ab151507ce15782d482db004c0b68643002618443ca87310efa07cc1a0804904f62794169895b23460dc4591809b156509ee13d8289184a11dc5f5427b970e11dc5dc41f383e60a2460d847717cd07ce5d88477170505b60498289184e11dc5f6405f805211540288b310026184428282690dde017c65a83a50f6613fc206846518e631d45f0899716f9017e13484ff02da07cc02f416d82da017e30889010f16190c30887950efa09ec144805f17ce1e245f5405f88ca0f1402f8c1284f709ec5c18789170d09ee23283c500be2ea20f9c81312ee1f8423e89dc82db204c15787e113e900a6009816d12f605b4028844f005218e4313861d18662a846178b0d17ba09142c789e5013608f401d8e788053004c0b685a700a22cc422781f300520b3c3c881c083e71e943088cfb0e5905b6227816d03e618e4737861b0c3a2fd45fd88cd05e107ce0288b31002618443d281f315822a1c5378643235107ce3d280511662004c1d186110e5a48843218c5082db113c0b68029059e1e140f9863880530fb426085230b1e18ac454802883e705b40288013089e2cc43d5866d059e1e1414f883505c201020b6c1f300a22cc4227861104f618e42f785f30c2e18741cf872d07a205b46138a9d113e2f5a13dc1f300a2004c22786110f561eb43d3866d0ed609ec315898706ea2b4453b8a8b055613921baccf30f4e18441ba835b05ab0ab4579427b8f5619b40f980510026113c308851704f614644bb82ab122e01142e68a7a84f71eac33687a709ca09ec16a451981262a2c5428a7d1519145e0288013089e2cc41ba82af055a0a7c30c8af486eb1e9c3d286111202139473e429f85f225da0f9c1f300a2004c22786ef053e0dd44bd43a185122ffa1bac2690dfa13fc1ba87470ee2145c144828d1842305c5f78c2f14420f941d0908e8a2f2f0c5da8bad17162da428e83e505da157a1bac4ff04d21bf4308874f06ea0a241468c21182e2434510437597862ed45d68b690a3a0f941ba8b7889ff24b404944d39ede))) (q (q (ReplayFast.packedGroup 6 0x20a405281750c2a1be40208ab1119e232c1ce800514aa109c306804d03be11544af897701422fc41958b2b1946325455c8c9f04c20d6c28e91ac814301040e04005956a2ac416f84cd01420444100800482eb1c345f882871471029641480130df222345ad8b8d051618744fe80a5170e160c1088a8515d20ba42e484d106fa2e1417c86fd009a0b7c0ba826d01250df600982110df220a45c68b5b051602945c3897105d10be60098b7f15d217045c6858300821af45c242e980262e34542858313fa2d6c30e8b7d001615ec5bf82e9170a24640838e6e85d3132c26e81a50372115424380ed088e0e72108c82900262e34308804104222df400581f504ae2ba2108c82900262e3437c80a5170e160c5ad828b13fa187444685c90422013426682df084e024c22a85ec8423004c37c8829171a2d6c30e828b13fa02945c382110c22010448c8e6f0f4e0d6c57442118b06004c44680410c1a1324574875f0b8220d4402845a814b004c0528b850026223405f40a5802620a45c68b5b15d2163c291828b13fa1be430880a50e26015c2b182d3042224f4174837d150908462c7856305a6171437c801315d21704308804116fe084454289771f3e3ecc1ef83e117060e7431782f906fb01045be86bf07010846009858f0b8a148c17f888d04220f5434042118b8a163c2b1856d11fe04044c7837d04211c4e0098ae90b8227f45ad861d0c22010431c87a50f6e2a141748b7f0d7b1af40e342e98b1e148c49e857a814b13e40098829171a2d6c574858f0a460a2c4fe8611111a010422a8919014a109c1f5905b20da2df435f82e915091bf627c85c1171a1844020878b0f1a1edc3d38a850c721bee0ba89188df31be40098b8a8df320a43cc8ca4873b0e740098b80873b2f941448829191d0bfe291858f13be002a0f2c2ff195905260f2839c826302c40a481308def118477e4389855a098c0c08389034e0ce415086f5846602d21c4c0f903020e4c72086d4860341640ab91cf071102ae055830087530ea418243cd879a0c1236dc94700151b4630a91348d87186c78946bfa2aa2e2a350c4d5077506760ce86a11e891a8e1e487628d4306747db8eb68d33327c22c8cdc8d23135c3b146858c8a209233bc2ed083519661768e828c93358441a463d898e123447087cf05ba105a306c48d084d0b862e1918105ae0b8202ac0a300360154171460b845a152a184cc9f16a2181c6608adf16221cfa164cf4306120c1416484b48c0f327c6768cdd230233022fec64509ae0eea2f8c5c90a4a01bc1a882068bdf2bec2e08bca8bdb18e43d5866d04d90cb6328832d001516c62d885291279173e28e838e8a930f7480542f98a4a15220efc3ed0b92109c16f849b22b2246c00882f9022a077a2d8c56d0ae61e82026c525009a163c49e404d919601321a6cab50015013629282df099a2ad48ac82090f9e0014026857283bf0d340ef45318b0a14c2213c06d0da624d421345ab8a4a076a2d4c94103ce090a2d1c9f30b8203a22cfcae101f233822ceccdd01f22b7a2cdc17b106d166659e80f914fd15de26a82a8879b03ac1e6457594fe03cc4fb4119830220da062c1190189128e07584a28ad70f24811455b88b2156a2b2c72916f60ab455545618ac22bec1538b7a8ac30aac1528b1c8abf462c2f045318a6229f22adc3e10c3e15422a4c35110b514c63b780228a5f2efc48f8ba48a273e947d4831713690a4e36686fb0525043e0878d05163e32920efc0a303bd11ee67c8cc119da0f0c17d417582ea11ec8a944b391ba2a9a1a7c48d0966144a16cc455099223da026c2d913420d3c026452b8c5a0dac32d45198cae19641dc8e5e8a2f13cc90f431b83ce0c6c13787d88143043405043b38c8e0a9439641078f5619b41d940b38166041c85044b386a212ca289c48d02ba3c6c25945118c6221da11fc5d7047d13fe1e488fa866b0cd41568335055629d2272c26310c9038e071857c89a7121c4c544b18c8e27ea250c28910b911a61448a1088a718645e144458eb22c82218c01310a1101e145828d08d22d821f7d18308b50046843801080570074015406d87de01b21f4c61312990eee2df85ce83a319140e843698c8a1b42154c2a90775059e291874480230da4008402b8056059a0d3c0f9034d0f3e3bc859e86933fc426583490af90e8e4b387d88723121c289427f88e20b5c13f4377809606c21b7c10d11610bf602291a30b9623aa17cc291123615cc24d42c187d6120c3ae427f8c2209ec3d286390bde45c213dc73b04fd039e323864318ad0396203897501ca039c4f14187824a190c4f38d328237182408d8186840712cc72b8291058222e208ec4cf21e5041e45f87c88167132c2184069a3c61cda028c11d006a183417e8452805305bc101400b8052004c227806905f2002c028836f0a6626b489b80b3051a041c4d691370c221e543ce88350cda1dac30b85f504f6261c5fe8bcf03e22c0213dcc33161a07c45ee4107899e0ddc50d40b384f62da2028c069001618c4664861100d20be4009800b0a6626b489b879d0ed61e54336844f106a185c2fa861900a20f3c05982d313ca30bc083839080a3309c58381f117ad002e01482f900d2004c227828b051201440ba82890c3a184431c87a5001624cc7b987250e59014617c801300d20a247b9861d089e) (ReplayFast.packedGroup 6 0x1ee018807189922012018c013178a00c461840658a1a004c5e2804318620194038834f006101c66348d0916a208f40388ced1862004c5e2826100862b7c1578cdd0b3a0f8434c84030e721bfc14d4071897e30c40098bc509c60e44018406596a234242de8c3100262f146858031097e010c2828805091a0c2466e404396a2010c1558038808700e402189711862010c0328cdd104200c2032ccc1008630c41ff807100ca00c2038c043040a34243218b510b86019e30a87b880cb1cf426e84870c0d010e5a88c3100262f1430a8261008634240f88c688087010c5a88013178a0aac30a81cf198217146858d01138e038c4188ced050a17f467c40618c8e31a2021c013178a073c618857b006100fe1198353095500f61db80988073004c5e24031850e2982016c615076500a61438c0c804f02dc01b4019954603e4606400d80ca00346ca85531b4d003619783291e4100261d491cf060a055c018813f0159000e010800d045e000c1b5865e8007003411780a502e20444010803700c2050c0018259039e0022006c00d006e0184001802102863e1400c8027063a0c546df40279f060cbc6dd400d806e0184001802102863e1c7ca818d0626370c00c8f96800700dc030800300f608bc0078027001a00a408f81cf0096047483484f3214100a6001801980f608bc11480190b9201ec1178229207a0066014864f099e482a006c01904520284016816f001900b60b9811f02020444151905d058a0b8c26c8546804f00dc030807b045e003c2be8019811600b405d8e4b1fca1aa4173816f023d000e001800f877220aa004c009003200b417340098b2614f4897836b0925000e010800306d60022001c0210afa0e543ee803700c2023c0a2819b02e2031c0de800f0296000c01e8039007e431c140802700860cbc03381df043e3f52033c22b044e3e62021ce811ff606bc7644027862e0c74013821f04563f82013c3170422089c7ce400f828a023c01b806100421f742be839502e2031c088810d0202003c7058df71bfe021c0138dcf00863774113817f054601dc4048518808706f40ee825d0ab21ebc86180c302a636ca013cdf71c16087c1158ddd1c1215e42aa828104ba30bc10b85890525003e0a2808f006e018401087dd0afa0e540b880c7037a0cfc0cd80cb215e1ae435a869d0d96009c0218315001e019c10f82271ba5003e140813702660bb4007821480cf37141158de0808737f46fa8dcb0d82097410f8dd8804f066c0a2808f006e018401087dd0afa0e540b880c7037a42bc35a80cb067e07d40138dfd1bea1b0412e825b1bb2378c11382b303d1009e0cd8145011e00dc03080210fba15f41ca8171018e06f485786b70cfa1ae434e86b5019605dc22a8111021a03b419f8315004e010c03380708087000c02181331aee0a0406a4027862a0c2c05381af013e021c3418651070e15c46f9822704ba009a04fd0ad1bd101c601b84d5028a066c0da84cb098a06ec04f83c507860d9403841bb9ad635dc8a480d5844e35b2033c19b215e1ad406581ad00ce35c46bb8d79044e1b0412e8d6c80cf42bc35b867d0196027c33f836106ca019c124917304863792063c19b018e369c6ce8d9f1b36021c06583151b4a08ac1138d931b2a077412e87fb0ab21ebc36486cd046a19f435d81ad03a635a41e18f58818f066c0638251062e08ec01e894521be035433981bb078619f4779809f035a38ca128cf351e4e0c74799822b044e3c4478b894503ba42d43fd423b862e0cbc786822b1e59084686f831d007a3eea0efd0af0d7219d419789451f6101863ed8ff100c1054e0d68d7282870ee42be40a5887600260a1916300360022047c08f076a15f2050c169221605a41bb4061811602ec35483d88093166457d40418c621bea01bc6f9008220a4052861502ea0124030828900162f840fa85bf15fe0aac0d28257152e15ec5f18e8b0f72094433690730e7a08cc01b8be90ba213740768fa6806f16fc1e386c70bca00dc02b40618df201244148c790b7e02945f8826102ea1854020806119360284595857b05562ae487b87b301361ccc37f87cb0672312430a81f1228e1bd465140a190522cac024882900c2326c37c80a517e20984624861518f216fc02082ab0f661bfc3ca866d03e2451c65182330a4a171405a842b07aa172c4954061814a20a40ba8b2b05561be40248c790b7e2fc413089430c2a010407e839d1892018464383e10f721ecc0f885010dfe328c28d91470b8a08cc89780b515720f5407c8b17045e115432f406182ba12341d6866f0cbd012605286f9014201241448be3039e2a5c15680f900c218d430c863302a62fac5f6858f047d018605080a500920a245f181cf152e03e41568061014a012414486f90b822bfa030c2890c2a01043dc90730e7a018431b844f03ea3992030c8c90082071c41a82d917d101260e788291656077c0508829190e2ae405280f9055a2fc413085c90c2a1be4020835b20e61cf413a81f5111e327c0248ca30a4a01bc169823b0ffa101422a83df0c5a0844224404984c20ab407c861500820d6c83982750b821e543be88e500c201241ef83e304920ce464a86a5127108464a1836a83bf20a4050839d03be25c44ab41df9052028464383e11572029407c86150df20104201873d06b62caa050c5c90026)) (q (ReplayFast.packedGroup 6 0xcc146828b11022d6c23e804f15ca25c40548b5d01362154009800d00e635dc74a815b08fe2552027c07d009e006c03d800a801b004c0a9813f10da0a1c00688bd017d054e09f800d00e621b40198c1916d6054c44d81570e2d06360fa839e82ef0ce455b41579802031c1988bdf186a0fdc611415380e6049409f886d16d604fc43680730066306460680ef0e861bb422e82ad01e61264699814b03ea0acc6618f9a82970e4c5ef413f80e621b4019828d051604fc22e801322962d845af80ef0e821eb45ad8e6d10a104fe009828b051a01cc006886d0066101c8a582ff11362b945ae8f7b16b60abc2e1809b026f21442c48d2b10690036039886d006604dc009800d0f0a0a342038b6516c204fc5af84c7079a2d6c572858705da0abc6ab916910a104fe0098137001a0a345b08b6500e6101c436803301de1d043d68e6f10a10036009813700e621b40198b6b01e604fc092845d183200c45f8849905da003476e413f80e621b40198013026e2dac0798c190062131c5f883cd05da04fc77081438b0a30da09fc86d006204dc5f889cd0f5230dc2c28016826f21b4145828700262e34143828b10da004c5d7812f006201cc23382ed0012131c1e68137027e03348a281411e5904de039801300622ebc1768009098e0f344e681371e5904fe0188013175e0bb47708137a28a2f2a004c4990cf604940048edc806700cc143828b00262a4a019caa3051a004c540400da39e0ea40ab83051ee200cc0a0821d019200340a888390642360205dc0f501e62d7a039cff10afa02ec03987e307620ebc099c65b016618141a4407389da164202fc4c90f7d001603985c500be2ed40028ba3026e1cf4099912f152204fc50684751a1d04fe09981370e921cf403980c7178600145d180fd17162eb45288d3110d20bb443980ed05a604b42b1869700dd04ce09b873d0f4e01cc0638bc300be001443783750266189a09bcb7900e62da41328af9134e017c5da80051746184409181811522073c1bf41238ea21c0c1bc40c78bae045c31580c680e72de45b48265012618440f88af880bf2be402f809316f208f40398a9100be024c3218803001607d45ca861100c62be2039cb790246017c049880300162be4373823d00e5048e2ff805f0126190c4018f7300ae00145d18bbd038e18745b4407380be200c02b800b000a2e8c5ca912f0a8614fc0918fe880bf17142d28525100623bc2628137175a0fcc27882c7022e360c5e184bd0c320ce45488b790c8e00144378b950c22017c57c820b026601ca09bc5a716f2191c002886f17460f8430d805f04163e7c099c2d305d5048e16b86f8822b0b4c2f840058df2048c5488005172a2be404d85a700163dec02f8133022a2ef423b83c307ba3a4c693858f08a620d2099c00502462a4408a8bbd172a184417582d317160f741e18af90076026c5a94123800a15ec4284115800a22dc00588510402082431e400585be04cc5de8005022a0bd45da8123026d00160028850826722dc3068850822b045409982df05221234428411582662144036c32705be1724266848d022a01b40518ef08267024c5488133026f2eb4465885082672ef414f82df05d6184430d86390f4a299c57c41238c360b7c17581d50dee0efc19c90708243171418f8562821b39b430e89f881bf18ec32086030c5224f424a40d5941e18444fd89ed0cb627e413280c7019707c404940c78b8a048c362840920664324221857e816f2b3c1768ab8815b30140098b9d10520a2466c40a597960a9463740a1920614ba04fc49d099e207a047c1250242037c20b407b8ada23fc171406588e20e72030c5b9071d010e22c8892807335245e540319862010c56f8b510062340468580611982026c0098bc5050e298430a83c707ba00e4169803b16a500e6030803107ba327c6188013178a098430a8d0b1a0233041e38b5100862b7c04d85c100720abc03281f51ef6349c3dc907304ea03b448d83f908f50196021803916a2342c2e080611982004c5e2861515be0abc497806f1a12190c34a4061818200e601c8cdd008600c4680859d00ca33b4787873d1a16184c0218adf16a201841ad406580861674618826119ba184c56f80311a022d4415780651a12190c2de807b0b921edc3dc878b20e609d40fa8c9f08d60b2c169854d1a1616041e485e680f72d440328d090b7a190c02180311a022d4456f8cc119ba0abc03d4065808616741388cdd15be2d442e2852500ca33041fd809b00021cdc06e80df1e0501ee33c8c9e80cb2d4403285c11a1501960218adf006234041a38cf9000e31a2018c08f1a12149403d806519f200c467683e500862b7c6188013178a18545a88c69013e33041fd85c301360a1c53080a10aee0eb2050ccf915be31a40c083e5178a33742ce843500021ab435581970e6e1cf483d80d91a2a129c2128e2a813f019467c804315be06040188ced1862004c5e2826116a20abc4e3828714c2183434c8cdd0b3a177c68a87390e861bfc35982a1049210d2047cb5100f600c4676804315be019467c865112e2131c6608cdd06820b8464f407b80ca33e40188ced1862004c5e2826116a2010c56f85c50b923424660882718d100c60328cf9006201ec6608c6916a2010c56f809b00262f144e38181100a131c66e84350d5641ec8ba80e31a11) (q (ReplayFast.packedGroup 6 0x246c15882f7035a307a08dc615055604362e0879c8213444c00441078d36062a072c10718ca004c07241078b262f5c0098b73051221b463240e596e60a245eb40df861e2b3a023c82b09ce12fc3de83ab07a60ec4099804681b723a45e540d59d7a2eda064c0f315b502be13a82611445025e19b800a80f30ee47ae405f808217247ed8097140201044fe80790426475c02f8a0e812f025c2c68041012e27f429181cf13b228040c48a0d141e04343d287a70e7602bc07282d3155102be0208a0d0d4e24cc0644097831220a45048041039e27645068a0f1cde1e9c4f6835b0c8a24cc1c68a04808328340208a0f10da01042c98a0e808327fc2df800b0082025c05780db0b1e282430c853f09620354897816d1069036e0068040815f01042c080570b0604845044041815e010206ac593088a283a067c5bf15ed03261ad89ec816f0f7469340af815e281c4ff80b7038627f43c684770f4e043204bc041012e002a020c04113fe276450185bf0c2227f42c486c30f4a48844fd40b793fe172c4fe8477021a1eb43b5910f09aa44a2020c9fd001627fc2c480410f5619b402285cb016d01062c486c3021a280c2228041012f025c34340b793fe18c405b80930b9a282431580d4816f16241028041140e041c086407993fa1154232844500f2280a057c58913f9027e65182ed19dd025e2a0800c81130b5c1ce401980322daa03dc5270a9501ae5668acf158602dc56c4053947e28bc4f54029854e08f4044400980a6163c01880130bde2f2c5b58b7b0ac2002404992010111002600980530b1e05140188153117a2dac0718baf041a04bc176800902b205047804009828a004c029815316d622f42c787170bde00c42b0806b01c62ebc0978029040a0bb4004820d006614945bd809700ba09ac16f8337176e01ec47f81811d3e036c77940978066051438b815107f6026c4a48e32805311cc233802904d22eba044c2650a3a173410d406b828a2dec0a98bcb0b022dac5df8479079201ac04985250b8a025c4e48089049608cc01985af11f6172c2af40978792191c744408984ca2724125803311f61d94380829a80d7088c7558a7c80a705140098b6b00a601ac018871716f6031c12291f704ca024c0f889c91a86226c0af814d02b2058c0e58d191a6a34b46a780330096481c20881b480f727348cd898480d7004c00b828705162f2c2f78089002e0a1c145801300d601ea044c0130b96173404982b300fb078c215407b8026005c1458717050e178c3c5866d0ef201ec5bd85610c8e088c7458093015e00a203dc01705161c5c14380330ef22dec11192210126272415985c50ac6441c45281e3031d01ae2c28b8c80a7005c006886d00360a1c1458013177d006e52e90cd0026281a00bc00d0036005c029886d1855014e146801316c501461278274809f0e3461140178026005a015c64717bd005e436801b00f6025c00683dd006e11e403e80170056013c02891271dcd01460ac8f92809f481c006849d024e103c7c881b3240e013a015c00d0ac600ac028910d00d605fc21f849a80a301448018e8f06ce404a028c00d093610fc0bf87a9240e027c027c19d006500ae795811f0936127421b8441044a07fa00bc037001a0f7400d8097002e443434485630f5204c4795811f093612741f5856312361074098864f1ce60d7200bc00d07ba006c04b80c9002e049c0678f92802f00dc00683dd0036158c035817f0936127421c843d1e560d8c04484db00a6042408d801700560144027409796ba0a34600407d8786025a03dc01b001a073c88484cd024a037c24e8cc90066072c05d8ec6809f0bac0a18030803721b40098a2313f2284c0278a19001a286c308807b003601f41d98a1080fb11dc3d29095143a226c3178a1500fa0f44510404f801a286c4368a2308c2186c210807b1426126c027864900fb1624510407b803601ec50f8525127a28542e189ee80f716f44f7404f802601ec4fc401b801a006c00989f9009e01ee15589ee809f12745118a171436284c2358613144216246b089ef0b82071c30b84fa80374634006c00d0036013c4368a22809f0034039804f003621b44f5404f90da003400d804f12e228fa027c01b001a013c43689f6809f006c006886d14ca01cc009809b00360d84054886d017e131c006807b03ea0acc51c83c500fa0b4c34389e5009e00c203eca630c86214c507407b801a004c00d8a0f04c201cc04d80bf00f6003400d8013141e28e41e2807d01da203c2e1809b055e0c940db86e10e660dcc1698eff126a279203ec2af04ea1ba436f81b680f701cc009809b003602fc263800d006209a4027ca53017e28e41e685850cb1006e009863100e6003400d828913b60ab44b8800b142a3dec33389ef0b86013c1348a1902ea186c2328136809f276c092895d142d006e4b8800d00e627640058f7b13f627fc4f6809b0402191c00d805713c2024a00dc9ed13fe184429285c50ac605dc103400d802600341c5804f003623e445e401b827e01f400d807b001a0e2c009804f0f523e2c039910d017e00cc0a8809b0e2d054e0ba8b8c805300a45d2413f809e00341c5801300e625c438b80330152054404d80bf027e3e2c0aa8165224e35a20a8d001172d04fe05f8f8b08fe449c6ba81511c7102fe33d8954809f00341c5801300e6) (ReplayFast.packedGroup 6 0x191c526867b017e048c52c8e03031e294a091c1811c8e1cf409140bf8102004c02983fb017d03be04085c5002625c4328805307f6131c05f4085810a2992043c06f05a60204009805f02be0a94323852514ca185427c8083147e0cdc6448a4d0cf60b2c042c5c113ed020604081cf147d020647784cf0101020e1e385bf00de0acc169858112b611b469d4081898a2964532820514ba057c009805f054a185440781b10bfa038c529407f972e2a4c04d8afa808701fc0218013028901fe077813f0086020c03f88db002600243ef8081089e0d3431c88c708e22342040c01310fe19140218611010202140fa884d0b820aac69f407f80860a2c144813f0106004c02f80870412080401b804300fe39b42388477112e18f401440878026010c227834d0c72222c23888968107010c30e8083002621fa041c0430c3a23042d087070eaa010c30e85f301de020c04384ab11b5054623b803681df010c00986310c22020c04280ef02861b8c43f88850c8e09944188847026a170445540ef8086020c042828911e62304077884c828b22d414488f2827f1e943808083010a004c09f85a1108e0e8443f413f8026010c4608289110904ce308872d09d204ca07ac4d7204a0f9430f82ed08be424a077c5c123d1010e0218013028a010c09f904f0026124422a815101de1b8c02f88170ca203d425f8953114103be077904f090a1244041808110221f5c43182bf08690546021813f209e1244245801302a103be827801309161244077815180121fba077d04f08aa1244242801301de052c3e8814584aa44ba077c2af028a1ab439e80ef01f2100c1f080090fe903be02f80ef113905160418081086a06ac07a805e827f05141388255027e21040218083010e020432885a5098e26a44be86d50e9a10d209fc879027e273c2de8081010a004c45d82ab02a21b74129415181061bfc18c8922827f0814021c13f02a2010c4918087010604fc0a88043135205544be86d50eae1c242d0814482ab04fc0a88043029620340418081211622ec12a824b10820ab40bb81a90d561bfc0aa417782a204fc02189a90296203484582550496020c043808502ee12ac81284a907be265427e84830c5a06548648f5482ef04fc0a880430296203484588bb0eae1c240aac5a11245010e009904f08aa020c021815502ee00243f784810fea00dc1f284d721ba1d443a4908f1bb505de12a904f08aa254c0bb805f01ea205c0e5903d1121072e8278455010e020c72282d7111505de04380830daa1d5c38487510e7a36c42d087e482ab010c00487f88087413c04180810912123c02188a1130624c44b4890f0b421c0c383873d0d62460421a894b039e20ba021d04f091e12240218489209e123c0aa87570e1216840bb404382aa1d443a4889d1116010c44b417782aa1d443a48907121623f4021c4d70086376a0aac083010e1b54812896482a304fc4dd899902a226241f28083010e004c25580290eae1c242d080e482a3413c22a80130902122401480ad0ffe03dc4a9414b802600220a2c0131175047e16f811e827f020c0408013105222ec49185a10e0e1ac409f8841086a0954452897c827f004c12a88308067004c0a1400980660a1c14588290011042628e915f02a900ce0e98033027e0a340a280170b1e00c2019c1d3027e0a3430a8145002e160461b8717055617040a580330056073c0a8816300b604220b1c0470165052e09f828d028a30dc38b85c1006e18540a58109052a2f7a0a5c145027e0a3438b8bdf051a011c6118c37030220dc0c080f305560a3438187050e0e41cc39e877d0d62052c1118859035607d461a8163013601bc6878c0105be303209fc145002e163c5b28b5b028a005c2c981770052072c5408145002e1604004847d15ca050c15785c11cde1e9409f8b5f098e44243e0800a82ef072c5408145002e160423c81d30012186431c81430f5a1dac0bb41d3828a164c00b41cb828a005c2c98145002e00240e781c78456002a0dec513136a0c8c12341bb8d3e050a0dbc4f103f2228a0d8c455209e32220d7c64718b106b62ba8afa82ef11e427f40eb81d605da05dc77b01762a6c07b8a80833b0fac7c78d4c81d703ac09291ff07d6097a0bbc177024904f69039127027a22fc0d8419788b23dd20c7c87d02b3116401b408f80ca056446a808e80cb063c032818f2306004c5cc418f88ca00da0c5c631094202820acc01303c1023e527839908aa056426384dd001a1504009808f0ed106262518278821b0a9c323810c82ef0fac1cb41658b8213ea047c059011d057e4148a27002611a402f415b8512004c02f408f811e107a0acc6d30015055e176900a82ab161453e41539562109a0a7cab10b6105362618516828700145e541418c860fa209fc475029d04de321830c8267184c13d41318b86235a097c5bb0ec1048628e899a819716ec1f34029805220a45df402982422bcc065809316c62ee45de85bd00520392065c63101962a2c0f981211772186457988a7025e04c42d58bbd176217042c18645106a115421389188263172c5de85c101ca191c3f8412f81962a2c0f98121177218445798b910b8604bc2e58bbd0b06039432382d51a7504be03e800a81972bcc45381cf00160394065812783c60fc42154121818e2bcc07280cb90021844065411f87da))))) (q (q (q (ReplayFast.packedGroup 6 0x2e09580110026002c00b85c50a4a081c16683a30b51005e00b8011001604ac02080b311e2006c269822b0019010600b800b002201042ee817f00350106377801680372cc4009813501d205ba00bc0e70082002c100801b00220084047800b0c62004c29385230a6e14ec07f82c1002d023e09580130016080410480e7008200843e7860f04de478c0a4801118c2006c09a80370202115404782f1033904063088b3100261cb43b2800b0292015c41a861d01d204040a8910f09f61354218848312dd054630e8611002600a40728b07226a309a080cbff09f62fe2073c0110016078c095801301cd0106009801b026a004400581f50256184402b8c61166200dc39687650082172c32d84d5020202b423b910f09f632aa080c05708e209fc41a85f50c3a2fdc54c80f716b901065988c6100ae004c09a8611008220d42f9861d020213bc8c3868d16022ff489a8b5c820306a460540418c221e4c23881a88037004400581e30256004c01080410036039e2e28525040e0e8c4a04041801608240958011034a08a4073864f0082060c080819902e1010611582010412054400989930a89006e095801118c2015c0058201041200840a886310c22004c59880090862010400d815f02ea0a9452284fa82a3004c12584cf0f9e150c29c841d23c64792095c151025505b61008655089904ae0958013026a05b4316861700222cc40b7412b82da002c095801102ff132c49480a701cd05be02b808f139505b64b8812a82d7132432b89d2825704ac0a8c5c50caa1c4421581e3065904ce2e2860b0ac504ae316808f00ae18ac30b80110c22004c63086390f4a1eac33680ff039e2cc4095828902a200a40498005106a17340e18370825714cc39640ff98c2023c02b813501fd039e0da87c7037102ee00983a306bd004600880470c6202ec24980bb106604ac07384c3039e174c29185d481cf039c005412b8c5a211432e81b71b0615a416340e78c5a004c1d183b706b21f0c39185c50bae0b1c2098149114502ee00980bb10660dec27881f901ce002c3e18149058d039e0e7866480cb004c04780e700c902ee05d8803038d03fe07f81c081cf191c32180e70ce22072092c6390f4a03fc41a813301cd02ee02380110026062c05d8011024a04ac02b412581760044092812b8a4a0acc1038351056614941ea8206824b02ec418801100263584032c06501ff18c40dd828908ad02ee05d85c9164a002a032c013026a0194074c6110026186c30e914b0b162f4c89a8b02817704ac05d88310a86004431884c5008e073c2e280ff092e143c0098f3b0412080413782b505920f740b58036817700440238631093a004405d8013024a04ac4018f7b02de000205dc0bb002605b205dc0110256200c05d8047148902ee0098f7b0176031c14c80e90b4618642c188351a5205be0b78289001206820b7c009008102ee0c380ba82db00240b640178012005a05dc05713e6279c2de88350c3a02ea095c8030015004600880c1001500462608011038a0a42008c12b098207341f68013069a00440b78541123604142ca8dc11106195c18d416f808e13040a783dd069a00441f681d30406072c48d816f0b2a3cac0bf803683a7158c0e5c4c1038a0d32008c3ed1062150c008412b808e18c409581cf1062171407f849a8257011c318812b09e2126a095c6311106072c095891a8397011c16f82cf093506c623b846b19a5054657a8151039624740d841cb8c8e2dd20d8c78f15ea2f0c2e086110f721e9c736803682a3054401441af84c2239489a83e318c505de16e807a82c3124c2964139802604e407e8160827306bc0098ba50556272467185c10f661bfc09c8ce100262e9462c82630cc104e662c81770026338c2e08ba50556004c5d28263139206bc3d986ff0a4a171415981390b02321c2e581a882ef004c0bb41a98f9a02b20bbcba518b2272413181f119c225fc0934161801229320aec6f912be05820add06922e609ba021c043217d05566628b35047a31520a2c84f02e2009209fc3ad1e72057201fc6ff20f6060401f87ba81ef03e415b827481df004c0148ceb015a177c56d40bf92e2300200bc01702b60092048c6530b59021e31280130ac1019602b8065106900ce0428821006610a42c884cb19c6021c07680f70ba200942438cf10df2194404883bf0b6e0e148d98cc6810f31bc019842904e2021c671848d015f00240124087885211540238cff1a2a1ce437f914716ae08f41028d0c810b052c012405f87460d62012c02514c627dc009805f0c2a44d40af4081821a1ccc3e54067878a04c2029c9e50061009601280ef14b90096009805f02be02140fa8081004a19ec1c986eb0e8241cc4f58a4d054a191c532861507123c3c3dc8a5914a616fc1a38a3e804b02140fa808113d6004c02f815f054a191c5328615101e009451f806720e602bc0768209040227dc02987cf010e297408680630e6608cc1a987ca810f00342a08efe80cf009451f8a650b7e004c02f815f054a191c0334025810e1bb40af801300be0a943238a650c2a00944fb40878026020425182df010a07d402f815f054a203c05780ed126a2612042c08500de0b4c040801300be057c152864714ca185404382df006e28fc029912c810f021c52e808500de0b4c04089eb0026017c0af82a504c6) (ReplayFast.packedGroup 6 0xb4c076812d12c61a5c2a54015803e011c312912b002600540208afb003e189431680471f8e18ac0188013161e14744e4861704c21e5c3b88b4100462caa020c62516a9005600f80470c4a18b47e3862b0062004c4e48617002a2dac5db80930a3a25c45cb8341026e2dea00ac01f008e1894895862b0062004c4e482ab0082005461180bf0b9a04843bb86f280830aac00f80470c4a18b47e3862b006200ac00989c904c200f44728cc519de328c04f8adc807b25c400f402b803e011c0098625139218ac3168617000a00c47e38cd3174a333c6068ce30c8a09840158ce10a3a1e5c3b88023190d00ae00f85c5225e1894002897f024e0014312801f19c62cf40238cd300262e94566862d1f8e316401f8c870e5601bc169802b00ce32b2015c625000a007c4bf816a803f001400f80130c4a2724315862d0c2e1814018804100aa00ac0a6804f007a098402b80650112190c28e808719d60f843478c9b0ee6008a043c6250c5600c42e685b90c8618b4048839d079216140438d3a81231894315803104c20f8404382668113130c0188d030926328c164809f07920f6c805406580ae0154015804f0c4a18ac018862d015a024466740578c4a338c04380550056013c3128d0d008200f4312862b0062004c4e4862d00ae16f45ab405784c2099c1f08cf0807b0154015849f0082189400989c9181a00f461b86250c5600c428e86430c5a30641f086170b7243fc5ef402b8c4a007c02b8c0d180230dc043862500560b5c5f8402b8b7e18b43128c1907c200ac7cf40578c4a015c65e8d050b7e18b467580ad07c2010413080550c5600c400f80131392180c5a5808700ca340c2e2883115b603bc1fd80f9013607d4000868b0a950196130826680af015c312862b006201946718089012333842988c86811318940328cad19c60f1c00f862b0c5a124c147820d0a910196043805700ca022400f83e100820984312862b006218b430b80910aa2473c24983dd021e45cc805821d0aae3f7a048c01f0c5a189424983dd021e356a044c01f00ae01941f086250c5a09f47cf84931aa1019602b83e100820984312862b0062004c4e4862d0c060b4c13e808700c2099c662813318f208340b0406185ae00da02bc04100aa189400f8013139218b46678cb3011218b43128cb30c5600c402b8cef0b7633c42e68c5d02822d0202bc62d0c4a33c431686251966181402b84010ffa17dc5678c5d054a0eec562895a80af18b43128cb30e7e1cc43c183390caa1c4202ac6250c5600c400f862d0c063f1c02a805720a2333c6728cb3073a0b5c8bd840119de1cfc2e287310cda33c42df858505f9015e02a86250c5600c400f861700ae30346158c231802135c33b8bf080af018402a86250c5a3f1c00f805719a632b426b86250c5600c4643908f0e921d9c36c8ce280af018402a86250c5600c402b803719720f0c1768ad90b0a33fa02bc6250082018426b826100aa18b47e3862b0062007c00989c90c2e015c032851d198a328c04f841a80cb135c1b481fb03a1015e03085c50c4a18ac018801f0c5a124c1068057006d018602080550c4a18b47e3862b0062007c30b80ad19ee32f4030851d1a06124c1068c9b07ba043c0ab40618c8a0984901855080ab015401b86250c5a01043158031003e004c4e4861700c244ac7e3858500ca33ac6158d0305da09842ae4065a2563f1c0328c1919de09840844065879214c4670869119f901866868d05186e33c467f851d04c20da202ac6250c5600c400f862d0b8e0154249820d19e233fc37c8d0500af0bb430184d701ea0ce4048900e80ab1894316862b003e01540568ccf19a6135c2498c87051e08341e4900f08a2402a02ac6250c5a3f1c020801f00aa339432281cf159e23142e08b4080ab189400f862b006201043168fc70926083402b81cf00aa00dc5a38ad705da17046aa88c480af189464d81cf0c4a010467b862d1f8e2b6c07c81970e7200fc072405589ae1a8c01b404f8c0618140ed8653137d010600986250bde050c5d2862d175e0f84014862b0062007c4e48603008215845bd86471f3e0b4c099820d171a05841e482fb0be22eda020c01315f6050c04980db0ac214748fb8060807b013c61a401f8c5a18944ab401b8966079200bc1ed043900460028084801703240144005801625c400d800b002e0084008800518c2073c009812b0a560104838801f05a614441788057026a049430c916111c645c200fc00b0b92073c00d80110256001401080170a5601042e58c61002604d402b8631007a163c04c86691f82028c00f82091362152c304836b089211540ae80c5037a09cc0dd878f106901061db80ba807b17242b68055007a0a5a00dc0170042436c2954017800a002c0e780110082149c02b85c9002e14ec03284cd04f20c9a00bc013002e006a047c22f02f1010600581cf000a04ac00d8013012e0c9c0a9820123c6102c8f2401b80ae019200bc5c9156a133436d82df0311001675785250026005c04b8037000a11c423280e307dd001600b806f05a6149404b844f0016073c0098135018e004400d8785008211bc002863922d21e94576883b15e1010609a82890082234c87784e518162f7407c812280830e9431c91690f462bf45828a69166e00fa00dceaf01c5005e00585250b92081c1a58eaf0af9)) (q (ReplayFast.packedGroup 6 0x130400b413387e6005a08fc525026501ae0358036822b191c79e40a1879200da026c1c7036a06c408682a70c8e01343ce81650e82005c1a3811f029e0284081811510d1013602689c882cb06c40a1810d054e191c01480370792451417d814f038618b40b241c7806e06d411f85810c56050c08682a70c8e00a40e189c902cb24640b241c3836a01362e38175009a00420dac1b1028604341538647004606d42e680310212099433086ff0f6629544e441b5836a008c0d88143021a0a9c3238029038627243d9879d0b9e1bfc3bb876b006204a426a8037123242620e1c0370792070c69d85e10bd60f3c3c541c5878e05020e1c581113645120e0c42b004506f630a807f1a4906ee03782d3057a00da06ac27504c6098406a41b98cb6172c10d408789e2005a002c005010d06de002875280a7001402940af800a02ba02dc00500b504e60028138801700140054155800a055203fc00500fd00ce0028032835b00140d64145800a051200cc005003100960028024814b001405240df800a037a024c005009101ae002806a8073001401c4031800a00c20dac005240106c600285ee835f001414741a9800a15820d0c0050b3106760028564833300146a44197800a0fd2087c005021d0636002827c831700140e44189800a1ca20c3c0050cf5033600280cc81c30014070417f800a47220bec005198505e6002896082eb001445e4171800a20f20b7c005108505b600289bc82d700144bf4161800a27520afc005199d05760028cf082af001460c4153800a31720a8c00519d5053e0028bae829b00146564149800a30020a3c005166905060028b96826b0014659412d800a331a095c0051979049e0028ac2824b001456d4123800a2b8a090c00514fd04360028b7a821300145b54103800a2e92080c005167903fe0028b5681ef00145a540f5800a21ea077c0051a0903a60028c5481cf001458e40db800a31ba06ac00517bd033e0028c588193001449240c5800a2c3a05fc005186d02ee0028aaa817300145a040a3800a2bea042c005152501ce0028ace80db00145664047800a338a011c00518da0014039801301262b8415686150c8e098c0a5802500da008c46584831986080c32680170e12060414e4023800a01cc00980930b3e33840238d0d00da18b43238d0315c20ab430a8b55198600dc4c681650146008a036c0051a1a0014677807315c2011c681806d002e16d43aa80850c8e004c04982ad0c2a43dc0608cc480db00140428cef0296009403980471a06004c0498ae10c2a274403684d516aa159c6868339021a1ccc52f8cc5064e172416f856f22b215ca042c00519de004c0498073008e340c30a8ce10b3e3c3c3a08b55021a3432036c0050c8e01cc0238d030026024c57082ad0c2a00dc22f8d0d198615aa023c005010a001402380730026024c07e8c3504c202e4036813e8173001405c8047002e004c049807315c20ab467081d701ed02e6002807315c2011c00b8013012607d40088c6d030203f401b8cef017233842cf81970e721bfc41b40b9956a04fa059c003084501ce0e7800500e6052c01280130126330c68680031a0631b4662857b078e0054016865b0f1621aa051c6150f721cf483982cb031a399204fc5c905b601ea04cc3ed002d025e1a280168123246c00b408f896a005a044c883002d021e02481c9240203e4081859e80a7440c141856101262bec0148b7b24022a4c5cb807f02861e5403183c706861df40fa82d30446014a03ec57b000600541f8865a80cf120c177400d8b260032032c047002d016e5518623159d01560a3820c809f130c00bc829002d01162c28036802f001402780450166005a027c013176e0e9c01b8b4718c60a9c05c8cff008a07bc65c89ab19ee00b43c583c500b6179401185cb0a4618ac32d852b0a3213da022c1cf002d01061e28036802f00144148013015e20a40028045197217240278b470b82004c5db8c2315ae0e9c0208017029e334c07c80b904c21ee4839827503ea223c1598031035e33f200bc829000a2b5c0098bb7008a32e401b805505be334c07c853505a6308c2c780310c4216042e4804f168e170413089a513560e9c02080b918c60054181819500d2019467b87f3011e339400b8455115a0bb42ef85210a3e1c2c7658eb303ee0f041e5820f02f9019600a81b109f5015600288290b1e00c42c080451972172402a902d19ed015602780051052004c1d3804107922d1c2e080b91a76172c2e68cfd00fa01ba022c00510522d1c56b8013009e0e9c1b0809b00aa33dc1e380370172318c1ee839b070202043c582d3067201942c0858f008a00c42e585cd0e2233f2032cc63168e158c054824519fa08f473a40559052001402a8b4680af033c01b4055905200141b0801300aa334c09f80ae80ab00dc414800515ae004c5db89ab009e03e406782d70e5e1cf406a82b90fe60092027c829000a33fa020c013066900f603480008057190c09787330235008e2c285890061007e2108956802b005400f8047007a07f40b68015800a007c015804700261894315862d00623f1c89580151a1a050c61b8cf10a3a19ac39c8023198e460437c40238c4a007c023862d19e2004c0a1802b0c5600c47e38c370cd61ce4300802513921c3c3a582610c2e180c2e486f908b20bb42ad81970866) (ReplayFast.packedGroup 6 0x6a4102808500fe06040d586af0e6201ba01dc79d0ed603b401d4075816a008a01ec015002614942e283fb0079016e031805b14bd01be02081310f620b4c19c8341004602d40f1806e803b01d407480e70026032406d8009004a007407280190fe6054c09f804107ca033c03084050e7e1cc40978131004601f405d401d80260024012807501ce06a407480db003a063403d85cb010602ec0a48003002a196a041c10d0c2a43dc3998a5f049a0d0411981c080f70074009810d0c2a06340d480e901b61e5433683c70bc901d6009810d0c2a03a40d480db003a063403280e50f2a0f1c3368075001200940a48003002a108a03ac01d002606340d4806501b6039c07280e9021a046c39980bb14be0ce430a876b00c6015c067806782ca02640e3808e803b19143218023003a06d4477401d8c86008c1fd80bb003a036c074864500ca03941e380b6807700ec3ce873301da02640b281e9083a1154169810f06860db40d18339024a1a84047403b878e3504342803a80b3043c09e403b813205947ec40358c2a1ee4839827503ea06ea015c6450c86021c04b8022801f053407c81268017426c0078f8b11860f74087800b01ae120c03a83f90c9e059417282dd006a0acc2a3802b0046074c0b3901503060d040bc4035801e035c1fc802105ba120c47f813b0afa13d42cb844a8057003c06b80750c9e120c005854702ce2362005d09b001e002c03a80108017426c007800b0a8200d2005c165099e193c2c0909b001e3e2c461810f07ba05dc009800b0056016401d83f900de008c0e9834101623a1404d81ac80b3426c007801302ca19147c588c3021e05e409681410c2a0ab40c68d3b0b9614aa01dc02b0b02002c84d800f0026230c7c5803b028603fc08783dd013600041398e6080770b4c84d800f002605943228f8b1186043c01d80290c2a05ca01dd09b001e004c0b284cf1f16230c08783dd0c8a06740de808300b100ae84d800f0026059432284cf0c9e16047c588c3021e02140938123024a185403382d3033a0484041802b0045002e0b284cf0c9e426c0078f8b1186043c0058127024600ec033c54b00de223c28d8023077a00c2005c00f1186133c1c1909b0026193c7c580671a9a0fe42a5806f08aa00944478023006201ec066800b05a203ca03dc00f1a9a426c7c588c3021e0f746c38ed703be15a476d4067801e133c461803a80b3016c4ad403587f20042007d09b00220fac84d807b001e016484388cb020a019c16e820111fe1fb482e8f7b01ea022c757817902de05841eb81cd0046026c02083411d09003e84d814b004a120c01a80d912de003c33140d9a13600d40a5802509061a4c89840d7a136004201ac0d701b2037417281832262037406b807b05ca0b7406c912702d200d40f590d50461037603d909b00ce004203dc3eb0c9e133c20a841101ba06bc110807b0c0614a429180d70ae6225407541af81ba036420a864f00b208ac2a280d7030503762088415099a131c32786930a9615143e983dd035e004c8ac822d004e071406e9130838b1fac1379198835f0fac317880b23c6079c13b826e834b0c6401141878062187c0ee8192826f05840a587b500fa0092055c51d0061003603283e5084200c41528019040a04dc1b0800c80d7004c0d480650c2a419400c815d017e0f94311806b006202ac0118205024604de0c0809b007e1aac0d540ab8682147409b406b85e618ac83280130156399a006c00d027e0104022806a830b0f74692404d814625c402640638f2a020c39881f514be0d5c031417383da04aa0b8c0bb01f2033a0b5c16b0051024e03080928293052c0a4416b838a050a0a4c57b004905160ea860e827b076c4ce40f183ae255c09c871e815f0f8c0bf8139020102561f1907922ed024e0eb8fb280ef41ec0f783390d01016e1a080228087031404d8148803b0074073400d80260034057401d813603a200cc829003a04f400c80f902de10340098173003a061c07e813d003203e402d807302b202ec131817101f603c403286450072012403b804b024e01040308975115a1cfc39c87310dfe0db41b98837228e0cec15d8095030a08dc11c80428033004c0b9801d027a021408680190126019426a81d8827b00740b9806d02d6004c0c380ed01fa019400a81950afa13b403c82f3009606bc05480d080ef170401c404b899214541e9882a803b03b42e884cb03e61454214912f003a0e142428391009604f40a2401d81da174426581f30a2a44bc1c280a7003a069402581b31e9605142c6859300ed07ce0018829002103ce0a080f3024d05ce07681f31f16131c24684df02e507ce378801083df03bc812815c83db0e0407b41e98132059420c4113875e25aa017c1c9009e044c0e6802f0321024e008810900ca06740428175075a040c00a83e30cb604340c090e50e0e1d540f4814120560fc404941e98992274a0e8c04f039207420e3c1650132135436c8455095a105c69081cc80bf18ac32d808f0bb6017a0e1c5d9038e070c10c41e585e61a041d1890883c304cc0438016806f0ccc01b41df862200da0eec2ed006d076e22f803683af11ac01b41d5893e0ff20e9c49f06b9065624f8194802f12dc00b41d18972005a0e6c4bb002d072e25e801683930d4400b41c786aa005a0e1c4f3002d06d6262801682cb))) (q (q (ReplayFast.packedGroup 6 0x7400981b0803b1704080818d003a13e42dc80230b6e1c7c0628261004200c44478aad03ea0b4c3ba87b5024100862e0801d09f206342dc80230e3e09c408085250b6e153c00a81cf00d204840d080e700ba042c010800907c600fc39c8d1480431c7c05c801f8926077476e401d8b8216dc0c6902d01ed006e099802e801f00ac000400d80e20002005c59b03c100260438096800725c4000c00f003a191c00684f9000206340018013139200240c4800b08420504081891f010a0f84277804900c6014a007c00f0002003427c801f0015003e0008009001a000c0c6801d0c8e13e400580130312003c1e389c90f2a19b400a83bb09aa108a007c421029a006c007887c801300340058421000213e400880210012006c03e83dd021e124c12281551fed0026008801d0c8e0034000818d0006004c4e481a90f2a19b400a83c70165000e016802900460074009814304c6002401280ff047a000a016c0290046002c0008047003a004c0a18263001a066478787390dfe198407f40298016000402383e1001a13e421087270026050c00e8647031a04dc46281228017004c0d4800b0052028c0098175028605040008103003a191c0c689c90f2a1df43d986ff006e004c00089c9003a191c87b8755031a088c11e80310252135436b80868053007400981a900022724323818d005a00cc45787b30efa1bfc01a80230052088c11e80310f3e021c0944029806a008c0068033003a004c0d48001139213e40c68147020203840144035802606a4016803501ea038a01ac01d0c8e0034000818d04c604e407c8034806700b40cd8001025a066407f809b006600f40114033805a03fc000804702c2007413180130352272400a818d047a02fc01982f1006100ce32386210a3a06e426a808703020252001c01d002606a40008015031a000c4d780ab037100b600e803b005a05e40938033028d00ee00e8161024603fc019c14b004a01f43688022805b00b4090816f006600de071802280671b4400e402d801a0f1c0c6801d005a1e2c0a58025000621ac894400b803a004c0d48001139200540068647031a057c0a7813502ba02e41e390f7005a1ccc3c5805700e6055c14380b300490006006801d0c8e0634009800b0002053c09a815d0c2a0a9487b8733029201cc06f80b90f960ce487b876b0e66016c031806680030004008811d0066044404884cf06de029a019c001002200342678111036605ec27c8058800300041f2800d09ae010430a8013003a06240c682a9024600dc09340018082004c00e8189001a06340008033028e048407f80430c2a191c0ed8889033e0452019c01d0c8e063400981890082185400684f900021ee4839802d0eca00cc093803b072603b40d181e908aa043c284403b831a185400e86470f661bfc0168765001a13e412487bb02f6067c04484d5021e141a019c18d002600740c480410c2a191c00684f900021ecc37f87b920e6026c091803b072609248a34001813205940208013003a0624008800d09f20634016871d0eca0004096812700c203b40f4809108aa0b4c08780330a0600c426a811700bd00063238615115e1cc404c8165085a13e4000812300c203b404882d3021e0dca030c6470c2a193435984f9035605ec04484d5021e076c81140018132059427c803b0f96000419c810503220732020c013003a062400684f90c8e06340a18141010a01840b28099008243dc01d80a300fe1ac40d5808102f60ce40e640418026003427c816b00810186009800d0282050c00e8189006d010603f842d030900de0ed83c70bfa448c26b83e5166617a401186d9067217143b386810e9200c40ee842e8067077402280368053191c3d986ff0f721cf43ca87310126075c030888907760b2c3fe895b06e621a47cf81bf0186135407d8339067a13841ef875b039619f40bd83190139003600680ef005213ac09680650026050c00e80a5003200cc07f8123023224542314029801a04b40778065003a004c0a18263014a05741f280ff0052048c04d8181104e00640d58023007e1aaa014c00d02ba03fc07780650026050c096801d00d6081401985cb0046135411e8106801b0034011801d00260024012802900ca03f402080a3028204240a7826502c6209c04240418026002401280fd00320194011801d02c604fc0208147017204840808341030201840ac8e448083185400e80130352008c03c804100de1e043bf86b30e66118c097806100d901e60938135029a06040ac86cf063100a60098021005203dc8ef800d0046007433087050efa088c018862b137215f403c8e6680df008c1a0801d047a004c0d4818d0446032c81880310bf6172c285400d80de00342e285251d5e01940098009004a44bc3f9813f032a051c08080a90242005403d806100d2034a03dc013002a0b0c834815b028900360378013003a17140328009004a12bc00a81e500621494757807b003244bc3f98195015201a401e820d01be00340ee80d1024d01be0098009004a0074014812b02da03dc03e81250136022c037872b010600fc00583e502a1022e012816d00fa03dc09581250136004c01485c5018e0fec04181c30062002c183808b02a1023e0228d3a81170f7408781dd1d01020e07b812b024a026c0db803c80f7004c014801900ca004c0a080a3003a) (ReplayFast.packedGroup 4 0x98c30a914703e208cc03a4005802a00043238615004a006c15280070f661bfc131865b0b9620dc0028181024207c401180c70062028404740058c8e1854012801b054a1ecc37f883702f6451c27c8271009e074400b8023000a062c1ef86d10e3e13ba003c00700260292003c0db0026050c131802500720054091800301de0004023801b01fe001c011823d00123c3c0ae801f0302069c18c401f809e021c0f081330372360c28d8f028013001c01180db002603fc0a182630e721bfc33040078002011c00180db004a048c00980150072172407f81430a4a031c0348031000e1ce40108009009e05743938301003d001e00980250072048c06d800301de0004023801b1e1e05740038008804b073c00040218dfe0f8c0c0803f03490076322800f00ca054c0cb849303ba355200dc18d003a073c09180470042192c00981b1007203fc0be80db0a4a098c00d83e3030200fc35586e500a206aa010c021004616f400e80fe804318fc00e815d008e14942db8727004207242d98233004a0b4c434873900261bfc34081b10062187c0ee819309aa07440bd87bb01b500960e485250b66078c2a54021803a03bc0ae84d70e4e011c29285b7092600841698963023e2ab402a8031004e0774089900e804303bc0ae84d710d21ce403b8186803b)) (q (ReplayFast.packedGroup 3 0x18541ad907301a9002600281f50006039400380cf004a05c415586150036000400a809f0b9203c4050888f011a00c426a80450cb6172c120801d1a7500160028009004a00640db40098002009430a801b054a191c3d986ff00220024005800d02fe012c26a80170179002e30a801b054a009432387b30dfe001408c812480130a9430a801b0c8e00043d986ff000a0194027800b015a063c0a840058002185400d82a50c8e1e743a087b30dfe0014027800b003e0004131861503e200240e48022803f0094138810100923c3c05c4005800a13543238615004a006c15287b30dfe41ec05784a5002f0aa419c81210013) (q (ReplayFast.packedGroup 1 0xc06080008007004c001804d0001000e001800501cd000e0018005004a02ec0678009000e17e40078153032e177a003c005000e009405d81710556) (ReplayFast.packedGroup 0 0x1052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30815 : (runProg 6 (evenMask 217) (s30815,get4 s30815 0) p30815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3910 := (m.poolC true [25] [2, 4] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [57] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [57] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 20] [57] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 20] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h46 h64 h80 h84 h94 h96 h100 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u95 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96) u128 128)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u87 := (R u95 (R u88 (R u71 Z1163 71) 88) 95)
  have u24 := (R u88 Z1182 88)
  have u86 := (R u96 (R u88 (R u84 Z1219 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30815 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4024,Z7806,(R u1 Z4 1)⟩,⟨(R u114 (R u84 Z894 84) 114),Z4789,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R Z2157 u46 46),(R Z5462 u91 91),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2948 57),Z6872,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4256 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z1349 28),(R Z4937 u91 91),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2271,(R Z5667 u100 100),Z2271,Z2271⟩,⟨Z3378,Z7017,Z3378,Z3378⟩⟩,⟨⟨Z467,(R Z4379 u93 93),Z467,Z467⟩,⟨(R Z1813 u100 100),(R (R Z5211 u86 86) u91 91),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2472,Z5845,Z2472,Z2472⟩,⟨Z3591,(R Z7195 u80 80),Z3591,Z3591⟩⟩,⟨⟨Z609,Z4590,Z609,Z609⟩,⟨Z1963,(R Z5354 u100 100),Z1963,Z1963⟩,⟨Z2666,Z6740,Z2666,Z2666⟩,⟨Z3809,(R Z7468 u80 80),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4074 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z999 84),(R (R Z4810 u91 91) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2189,(R (R Z5485 u91 91) u120 120),Z2189,Z2189⟩,⟨(R u57 Z3033 57),Z6896,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z291,Z4283,Z291,Z291⟩,⟨Z1472,(R (R Z4963 u91 91) u120 120),Z1472,Z1472⟩,⟨Z2310,(R (R Z5702 u100 100) u120 120),Z2310,Z2310⟩,⟨Z3428,Z7047,Z3428,Z3428⟩⟩,⟨⟨Z487,(R Z4414 u93 93),Z487,Z487⟩,⟨Z1830,(R (R Z5249 u86 86) u100 100),Z1830,Z1830⟩,⟨(R u57 Z2522 57),Z6053,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3656,Z7267,Z3656,Z3656⟩⟩,⟨⟨Z657,Z4636,Z657,Z657⟩,⟨(R u7 Z1992 7),Z5378,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2743,Z6760,Z2743,Z2743⟩,⟨Z3854,Z7506,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4115,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,Z4859,Z1049,Z1049⟩,⟨Z2225,(R (R Z5525 u93 93) u100 100),Z2225,Z2225⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6920,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4315 u91 91) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1692 65),Z5008,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2380 126),Z5745,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3491,(R Z7075 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4506 u100 100),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1879,(R Z5283 u86 86),Z1879,Z1879⟩,⟨(R u114 Z2602 114),Z6281,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3713,(R Z7300 u80 80),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z716 7),(R Z4699 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2036,Z5408,Z2036,Z2036⟩,⟨(R u62 Z2787 62),(R Z6789 u80 80),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3881,Z7572,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4218 u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1239 57),Z4896,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,(R Z5562 u93 93),Z2248,Z2248⟩,⟨Z3319,Z6954,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z424 65),(R Z4344 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1756,Z5052,Z1756,Z1756⟩,⟨(R Z2427 u63 63),Z5784,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3533,Z7156,Z3533,Z3533⟩⟩,⟨⟨Z564,Z4548,Z564,Z564⟩,⟨Z1924,(R Z5318 u91 91),Z1924,Z1924⟩,⟨Z2640,Z6695,Z2640,Z2640⟩,⟨Z3757,Z7385,Z3757,Z3757⟩⟩,⟨⟨(R u1 Z823 1),Z4742,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2086 57),(R (R Z5443 u91 91) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2899 u64 64),Z6816,(R Z2899 u64 64),(R Z2899 u64 64)⟩,⟨(R Z3992 u91 91),Z7625,(R Z3992 u91 91),(R Z3992 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4038 u120 120),Z7813,(R u1 Z12 1)⟩,⟨(R u114 (R u84 Z906 84) 114),Z4794,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z2164,(R Z5469 u91 91),Z2164,Z2164⟩,⟨(R u121 Z2961 121),Z6876,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4266 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z1398 28),Z4944,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2278,(R Z5673 u100 100),Z2278,Z2278⟩,⟨Z3386,Z7024,Z3386,Z3386⟩⟩,⟨⟨Z473,(R Z4384 u93 93),Z473,Z473⟩,⟨Z1817,(R (R Z5217 u86 86) u91 91),Z1817,Z1817⟩,⟨(R (R Z2480 u46 46) u64 64),Z5864,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3596,(R Z7199 u80 80),Z3596,Z3596⟩⟩,⟨⟨Z621,Z4595,Z621,Z621⟩,⟨Z1971,(R Z5359 u100 100),Z1971,Z1971⟩,⟨Z2683,Z6744,Z2683,Z2683⟩,⟨Z3826,(R Z7474 u80 80),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4084,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z4838 u100 100),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z2200,(R (R Z5491 u91 91) u120 120),Z2200,Z2200⟩,⟨(R u121 Z3047 121),Z6900,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z4294,(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨(R u62 Z1510 62),(R (R Z4976 u93 93) u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2319 u46 46),Z5710,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3446,Z7051,Z3446,Z3446⟩⟩,⟨⟨Z491,(R Z4474 u100 100),Z491,Z491⟩,⟨Z1834,(R (R (R Z5255 u86 86) u100 100) u120 120),Z1834,Z1834⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6087,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3670,Z7274,Z3670,Z3670⟩⟩,⟨⟨(R Z676 u46 46),Z4643,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u7 Z1997 7),Z5385,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2761,(R Z6764 u80 80),Z2761,Z2761⟩,⟨Z3861,Z7541,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4192 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,Z4864,Z1082,Z1082⟩,⟨Z2236,(R (R Z5530 u93 93) u100 100),Z2236,Z2236⟩,⟨(R u62 Z3181 62),Z6927,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4324 u91 91) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1700 65),Z5017,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2388 126),Z5754,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,Z7089,Z3500,Z3500⟩⟩,⟨⟨(R u28 Z549 28),Z4520,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1899,(R (R Z5295 u86 86) u120 120),Z1899,Z1899⟩,⟨(R (R u114 Z2610 114) u122 122),Z6429,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3719,Z7307,Z3719,Z3719⟩⟩,⟨⟨Z769,(R Z4711 u120 120),Z769,Z769⟩,⟨Z2047,Z5413,Z2047,Z2047⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6798,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,⟨Z3942,Z7605,Z3942,Z3942⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4224 u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1254 57),(R (R Z4922 u86 86) u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2252,(R Z5579 u93 93),Z2252,Z2252⟩,⟨Z3326,Z6965,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z431 65),(R Z4353 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1765,(R (R Z5196 u86 86) u100 100),Z1765,Z1765⟩,⟨Z2432,(R Z5799 u120 120),Z2432,Z2432⟩,⟨Z3568,Z7164,Z3568,Z3568⟩⟩,⟨⟨Z574,Z4559,Z574,Z574⟩,⟨Z1934,(R (R Z5324 u91 91) u120 120),Z1934,Z1934⟩,⟨Z2651,Z6714,Z2651,Z2651⟩,⟨Z3761,(R Z7398 u80 80),Z3761,Z3761⟩⟩,⟨⟨(R u65 Z849 65),(R Z4748 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2102 57),(R (R Z5447 u91 91) u100 100),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2933 57),Z6857,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R Z4002 u100 100),Z7665,(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4055 u86 86),Z7828,(R u1 Z16 1)⟩,⟨(R Z938 u20 20),(R (R Z4799 u91 91) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2175,(R Z5474 u91 91),Z2175,Z2175⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6885,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z247,Z4271,Z247,Z247⟩,⟨(R (R u28 Z1417 28) u32 32),(R Z4949 u120 120),(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨Z2287,(R Z5680 u100 100),Z2287,Z2287⟩,⟨Z3412,Z7028,Z3412,Z3412⟩⟩,⟨⟨Z479,(R Z4392 u93 93),Z479,Z479⟩,⟨Z1822,(R (R (R Z5223 u86 86) u93 93) u100 100),Z1822,Z1822⟩,⟨(R Z2501 u128 128),Z5959,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3642,Z7210,Z3642,Z3642⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4610 u120 120),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1975,Z5366,Z1975,Z1975⟩,⟨(R u84 Z2701 84),(R Z6749 u80 80),(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3830,(R Z7478 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4092,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z4842 u100 100),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2212,(R Z5501 u91 91),Z2212,Z2212⟩,⟨Z3071,Z6909,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z306 7),Z4300,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1659,(R Z4994 u100 100),Z1659,Z1659⟩,⟨Z2334,(R Z5722 u120 120),Z2334,Z2334⟩,⟨Z3456,Z7060,Z3456,Z3456⟩⟩,⟨⟨Z512,(R Z4483 u100 100),Z512,Z512⟩,⟨Z1838,(R Z5264 u86 86),Z1838,Z1838⟩,⟨(R u121 Z2550 121),Z6151,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3675,Z7283,Z3675,Z3675⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4656,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u71 Z2013 71),Z5390,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2769 u125 125),Z6773,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3868,Z7550,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4199 u86 86) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1098 u24 24),Z4872,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2240,(R Z5538 u93 93),Z2240,Z2240⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z6934 u80 80),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4331 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1706,Z5029,Z1706,Z1706⟩,⟨(R u126 Z2394 126),Z5764,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3506,Z7112,Z3506,Z3506⟩⟩,⟨⟨(R u28 Z554 28),Z4534,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1905,(R Z5305 u86 86),Z1905,Z1905⟩,⟨Z2619,Z6615,Z2619,Z2619⟩,⟨Z3737,Z7329,Z3737,Z3737⟩⟩,⟨⟨Z780,Z4716,Z780,Z780⟩,⟨Z2055,(R (R Z5421 u91 91) u93 93),Z2055,Z2055⟩,⟨Z2848,Z6802,Z2848,Z2848⟩,⟨Z3975,Z7614,Z3975,Z3975⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4240 u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1288,(R Z4927 u86 86),Z1288,Z1288⟩,⟨Z2256,(R Z5653 u100 100),Z2256,Z2256⟩,⟨Z3351,Z6975,Z3351,Z3351⟩⟩,⟨⟨Z450,(R (R Z4358 u91 91) u120 120),Z450,Z450⟩,⟨Z1787,(R Z5200 u86 86),Z1787,Z1787⟩,⟨(R u127 Z2439 127),(R Z5814 u120 120),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3574,Z7176,Z3574,Z3574⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4571,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R Z1949 u46 46),(R Z5332 u93 93),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2658,Z6725,Z2658,Z2658⟩,⟨Z3786,(R Z7417 u80 80),Z3786,Z3786⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4772 u86 86) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2119 121),(R (R Z5452 u91 91) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2939 57),Z6861,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4012,Z7675,Z4012,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4060,Z7844,(R u65 Z20 65)⟩,⟨Z943,(R Z4804 u91 91),Z943,Z943⟩,⟨(R Z2185 u122 122),(R Z5479 u91 91),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3020 57),Z6889,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z265,Z4276,Z265,Z265⟩,⟨Z1464,(R Z4955 u91 91),Z1464,Z1464⟩,⟨(R Z2292 u100 100),(R (R Z5690 u100 100) u120 120),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3422,Z7037,Z3422,Z3422⟩⟩,⟨⟨Z483,(R Z4407 u93 93),Z483,Z483⟩,⟨Z1826,(R (R Z5231 u86 86) u93 93),Z1826,Z1826⟩,⟨(R (R Z2506 u80 80) u128 128),Z5981,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3649,Z7232,Z3649,Z3649⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4623,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u7 Z1984 7),Z5373,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2735,Z6756,Z2735,Z2735⟩,⟨Z3837,Z7494,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4110 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1028,(R Z4847 u100 100),Z1028,Z1028⟩,⟨Z2220,(R (R Z5521 u93 93) u100 100),Z2220,Z2220⟩,⟨(R Z3092 u64 64),Z6913,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4306,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u1 Z1672 1),(R Z5000 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2345 u125 125),Z5730,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3471,Z7064,Z3471,Z3471⟩⟩,⟨⟨Z519,(R Z4499 u100 100),Z519,Z519⟩,⟨Z1871,(R Z5270 u86 86),Z1871,Z1871⟩,⟨(R u114 Z2593 114),Z6215,(R u114 Z2593 114),(R u114 Z2593 114)⟩,⟨Z3707,Z7291,Z3707,Z3707⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4666,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u71 Z2021 71),Z5398,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2774 62),(R Z6785 u80 80),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3876,Z7557,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4211 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),Z4881,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2244,(R Z5549 u93 93),Z2244,Z2244⟩,⟨(R u127 (R u95 Z3257 95) 127),(R Z6941 u80 80),(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4338 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1743,(R Z5039 u120 120),Z1743,Z1743⟩,⟨Z2406,Z5772,Z2406,Z2406⟩,⟨Z3522,Z7152,Z3522,Z3522⟩⟩,⟨⟨(R u28 Z558 28),Z4540,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1920,(R (R Z5313 u91 91) u93 93),Z1920,Z1920⟩,⟨Z2632,Z6673,Z2632,Z2632⟩,⟨Z3750,Z7372,Z3750,Z3750⟩⟩,⟨⟨(R Z784 u32 32),Z4735,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z2080 u72 72) u120 120),(R (R Z5426 u91 91) u93 93),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u127 Z2865 127),Z6811,(R u127 Z2865 127),(R u127 Z2865 127)⟩,⟨(R Z3984 u86 86),Z7619,(R Z3984 u86 86),(R Z3984 u86 86)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4247 u86 86),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z4932 u86 86),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2260,(R Z5661 u100 100),Z2260,Z2260⟩,⟨Z3357,Z6980,Z3357,Z3357⟩⟩,⟨⟨Z459,(R Z4364 u91 91),Z459,Z459⟩,⟨Z1802,(R (R Z5205 u86 86) u120 120),Z1802,Z1802⟩,⟨Z2454,Z5830,Z2454,Z2454⟩,⟨Z3583,(R Z7188 u80 80),Z3583,Z3583⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z4580 u120 120),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨Z1955,(R (R Z5337 u93 93) u120 120),Z1955,Z1955⟩,⟨Z2662,Z6730,Z2662,Z2662⟩,⟨Z3803,(R Z7431 u80 80),Z3803,Z3803⟩⟩,⟨⟨(R Z885 u20 20),(R Z4784 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u121 Z2126 121),(R Z5457 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2944 57),Z6865,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4019,Z7683,Z4019,Z4019⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4031,Z7808,(R u1 Z5 1)⟩,⟨(R u114 Z899 114),Z4790,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z2159 u46 46),(R Z5464 u91 91),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2955 121),Z6873,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4258 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z1350 28),(R Z4938 u93 93),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2272,(R Z5668 u100 100),Z2272,Z2272⟩,⟨Z3382,Z7020,Z3382,Z3382⟩⟩,⟨⟨Z469,(R Z4380 u93 93),Z469,Z469⟩,⟨(R Z1814 u100 100),(R (R Z5213 u86 86) u91 91),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5848,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3593,(R Z7196 u80 80),Z3593,Z3593⟩⟩,⟨⟨Z611,Z4591,Z611,Z611⟩,⟨Z1965,(R Z5355 u100 100),Z1965,Z1965⟩,⟨Z2671,Z6741,Z2671,Z2671⟩,⟨Z3823,(R Z7469 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4076 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1000 84),(R Z4811 u91 91),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2194,(R Z5486 u91 91),Z2194,Z2194⟩,⟨(R u57 Z3034 57),Z6897,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4284,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R Z1473 u31 31),(R Z4964 u91 91),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2313,(R Z5703 u100 100),Z2313,Z2313⟩,⟨Z3437,Z7048,Z3437,Z3437⟩⟩,⟨⟨Z488,(R Z4415 u93 93),Z488,Z488⟩,⟨Z1831,(R (R Z5251 u86 86) u100 100),Z1831,Z1831⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6077,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3663,Z7268,Z3663,Z3663⟩⟩,⟨⟨Z663,(R Z4640 u120 120),Z663,Z663⟩,⟨(R u7 Z1993 7),(R Z5379 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2744,Z6761,Z2744,Z2744⟩,⟨Z3858,Z7508,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4116,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1070 u86 86) u87 87) u93 93),Z4860,(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,⟨Z2226,(R (R Z5527 u93 93) u100 100),Z2226,Z2226⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6924,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4316 u91 91) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1694 65),Z5010,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2382 126),(R Z5747 u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3493,(R Z7076 u80 80),Z3493,Z3493⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4508 u100 100),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1888,(R Z5287 u86 86),Z1888,Z1888⟩,⟨(R u114 Z2605 114),(R Z6301 u80 80),(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3715,(R Z7301 u80 80),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z720 7),Z4702,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2041,(R Z5409 u120 120),Z2041,Z2041⟩,⟨(R u62 Z2792 62),(R Z6791 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3910,Z7573,Z3910,Z3910⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4219 u86 86),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1242 57),Z4899,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2249,(R Z5564 u93 93),Z2249,Z2249⟩,⟨Z3321,Z6959,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z427 65),(R Z4350 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u114 Z1757 114),(R Z5054 u120 120),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2428,(R Z5786 u120 120),Z2428,Z2428⟩,⟨Z3534,Z7158,Z3534,Z3534⟩⟩,⟨⟨(R u28 Z565 28),Z4554,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1925,(R Z5320 u91 91),Z1925,Z1925⟩,⟨Z2643,Z6703,Z2643,Z2643⟩,⟨Z3758,Z7386,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z843 65),Z4743,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2089 57),(R (R Z5444 u91 91) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2900 u24 24) u64 64),Z6822,(R (R Z2900 u24 24) u64 64),(R (R Z2900 u24 24) u64 64)⟩,⟨(R Z3994 u93 93),Z7628,(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4042,Z7823,(R u1 Z13 1)⟩,⟨(R u114 Z910 114),Z4795,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z2166,(R (R Z5470 u91 91) u120 120),Z2166,Z2166⟩,⟨(R u121 Z2962 121),Z6877,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4267 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z1404 28),Z4945,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2280,(R Z5676 u100 100),Z2280,Z2280⟩,⟨Z3388,Z7025,Z3388,Z3388⟩⟩,⟨⟨Z476,(R Z4387 u93 93),Z476,Z476⟩,⟨Z1819,(R (R Z5218 u86 86) u91 91),Z1819,Z1819⟩,⟨Z2481,(R Z5866 u120 120),Z2481,Z2481⟩,⟨Z3613,(R Z7200 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z623,Z4603,Z623,Z623⟩,⟨Z1972,(R (R Z5360 u100 100) u120 120),Z1972,Z1972⟩,⟨(R (R Z2689 u20 20) u50 50),Z6745,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩,⟨Z3827,(R Z7475 u80 80),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4086,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z4839 u100 100),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z2202,(R Z5492 u91 91),Z2202,Z2202⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6901,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z302 7),Z4295,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u62 Z1518 62),(R Z4977 u93 93),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2320 u46 46),(R Z5714 u120 120),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3451,(R Z7053 u80 80),Z3451,Z3451⟩⟩,⟨⟨Z492,(R Z4476 u100 100),Z492,Z492⟩,⟨Z1835,(R (R Z5256 u86 86) u100 100),Z1835,Z1835⟩,⟨(R u121 Z2544 121),Z6095,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3671,Z7275,Z3671,Z3671⟩⟩,⟨⟨(R Z677 u46 46),Z4644,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u71 Z2007 71),Z5386,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2764,Z6765,Z2764,Z2764⟩,⟨Z3862,Z7546,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4194 u86 86) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1083,(R Z4865 u120 120),Z1083,Z1083⟩,⟨Z2237,(R Z5533 u93 93),Z2237,Z2237⟩,⟨(R u62 Z3192 62),Z6928,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4326 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1701 65),(R Z5018 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2390 126),Z5757,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3501,Z7100,Z3501,Z3501⟩⟩,⟨⟨Z551,Z4523,Z551,Z551⟩,⟨Z1900,(R Z5296 u86 86),Z1900,Z1900⟩,⟨(R (R u114 Z2611 114) u122 122),Z6469,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3722,Z7314,Z3722,Z3722⟩⟩,⟨⟨Z771,(R Z4712 u120 120),Z771,Z771⟩,⟨Z2049,(R Z5415 u120 120),Z2049,Z2049⟩,⟨Z2825,Z6799,Z2825,Z2825⟩,⟨Z3955,Z7606,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4227 u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1270 121),(R (R Z4923 u86 86) u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2253,(R (R Z5581 u93 93) u120 120),Z2253,Z2253⟩,⟨Z3327,Z6966,Z3327,Z3327⟩⟩,⟨⟨Z436,(R Z4354 u91 91),Z436,Z436⟩,⟨Z1771,(R Z5197 u86 86),Z1771,Z1771⟩,⟨(R u127 Z2433 127),Z5800,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3569,(R Z7173 u80 80),Z3569,Z3569⟩⟩,⟨⟨Z576,Z4560,Z576,Z576⟩,⟨Z1937,(R Z5325 u91 91),Z1937,Z1937⟩,⟨Z2652,Z6715,Z2652,Z2652⟩,⟨Z3762,(R Z7405 u80 80),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z851 65),Z4749,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2112 121),(R (R Z5449 u91 91) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2935 57),Z6858,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z4008,Z7667,Z4008,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4056 u86 86),Z7833,(R u1 Z17 1)⟩,⟨(R Z940 u20 20),(R (R Z4801 u91 91) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2177,(R Z5476 u91 91),Z2177,Z2177⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6886 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z261,Z4272,Z261,Z261⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z4950,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R Z2289 u100 100),(R (R Z5684 u100 100) u120 120),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3413,Z7029,Z3413,Z3413⟩⟩,⟨⟨Z480,(R Z4396 u93 93),Z480,Z480⟩,⟨Z1823,(R (R Z5224 u86 86) u93 93),Z1823,Z1823⟩,⟨(R (R Z2503 u80 80) u128 128),Z5963,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3644,Z7212,Z3644,Z3644⟩⟩,⟨⟨(R Z647 u79 79),Z4614,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1976,Z5369,Z1976,Z1976⟩,⟨(R u114 (R u84 Z2707 84) 114),Z6750,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩,⟨Z3831,(R Z7479 u80 80),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4096,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z4844 u100 100),Z1023,Z1023⟩,⟨Z2213,(R (R Z5503 u91 91) u120 120),Z2213,Z2213⟩,⟨(R u28 Z3080 28),Z6910,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4302 u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u1 Z1663 1),(R Z4995 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2336,Z5723,Z2336,Z2336⟩,⟨Z3458,Z7061,Z3458,Z3458⟩⟩,⟨⟨Z514,(R Z4484 u100 100),Z514,Z514⟩,⟨Z1839,(R (R Z5265 u86 86) u120 120),Z1839,Z1839⟩,⟨(R u114 Z2587 114),Z6155,(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3677,Z7285,Z3677,Z3677⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4659,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u71 Z2016 71),Z5393,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2770 u125 125),Z6774,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3873,Z7552,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4200 u86 86) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1100 u24 24),Z4874,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2241,(R (R Z5539 u93 93) u120 120),Z2241,Z2241⟩,⟨(R u127 Z3254 127),(R Z6938 u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4332 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1712,Z5031,Z1712,Z1712⟩,⟨Z2396,Z5766,Z2396,Z2396⟩,⟨Z3517,Z7145,Z3517,Z3517⟩⟩,⟨⟨Z555,Z4535,Z555,Z555⟩,⟨Z1908,(R (R Z5307 u86 86) u120 120),Z1908,Z1908⟩,⟨Z2620,Z6635,Z2620,Z2620⟩,⟨Z3738,Z7337,Z3738,Z3738⟩⟩,⟨⟨(R Z781 u32 32),(R Z4722 u120 120),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z2058,(R (R Z5422 u91 91) u93 93),Z2058,Z2058⟩,⟨(R Z2850 u63 63),Z6804,(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z3976,Z7615,Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4243 u86 86) u120 120),Z163,Z163⟩,⟨(R u28 Z1302 28),(R Z4928 u86 86),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2257,(R Z5655 u100 100),Z2257,Z2257⟩,⟨Z3352,Z6976,Z3352,Z3352⟩⟩,⟨⟨Z452,(R (R Z4359 u91 91) u120 120),Z452,Z452⟩,⟨Z1788,(R Z5201 u86 86),Z1788,Z1788⟩,⟨(R u127 Z2441 127),Z5819,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3575,Z7181,Z3575,Z3575⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4575,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R Z1950 u46 46),(R Z5333 u93 93),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2659,Z6726,Z2659,Z2659⟩,⟨Z3789,(R Z7420 u80 80),Z3789,Z3789⟩⟩,⟨⟨Z859,(R Z4774 u86 86),Z859,Z859⟩,⟨(R u121 Z2121 121),(R Z5454 u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2940 57),Z6862,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4014,Z7676,Z4014,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4062 u91 91),Z7849,(R u65 Z21 65)⟩,⟨(R u84 Z947 84),(R Z4806 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z2186 u122 122),(R Z5481 u91 91),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3021 57),Z6893,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z267,Z4278,Z267,Z267⟩,⟨(R Z1469 u31 31),(R Z4956 u91 91),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2293 u100 100),(R Z5691 u100 100),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3424,(R Z7038 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z484,(R Z4408 u93 93),Z484,Z484⟩,⟨Z1827,(R (R (R Z5232 u86 86) u93 93) u120 120),Z1827,Z1827⟩,⟨Z2507,Z6015,Z2507,Z2507⟩,⟨Z3651,Z7235,Z3651,Z3651⟩⟩,⟨⟨Z652,Z4624,Z652,Z652⟩,⟨(R u7 Z1986 7),Z5374,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2738,Z6757,Z2738,Z2738⟩,⟨Z3839,Z7495,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4112 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1030,Z4852,Z1030,Z1030⟩,⟨Z2222,(R (R Z5522 u93 93) u100 100),Z2222,Z2222⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6914,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4307,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u1 Z1678 1),Z5003,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2346 u125 125),(R Z5735 u120 120),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3472,Z7065,Z3472,Z3472⟩⟩,⟨⟨Z523,(R Z4500 u100 100),Z523,Z523⟩,⟨Z1873,(R (R Z5274 u86 86) u120 120),Z1873,Z1873⟩,⟨(R u114 Z2596 114),Z6245,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3708,(R Z7294 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z707 7),Z4667,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u71 Z2022 71),Z5399,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2780 62),(R Z6786 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3877,Z7559,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4212 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),(R Z4886 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2245,(R Z5555 u93 93),Z2245,Z2245⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6946,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4339 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u114 Z1744 114),Z5040,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2423,(R Z5780 u120 120),Z2423,Z2423⟩,⟨Z3524,Z7153,Z3524,Z3524⟩⟩,⟨⟨(R u28 Z560 28),(R Z4542 u120 120),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1921,(R (R Z5315 u91 91) u100 100),Z1921,Z1921⟩,⟨Z2633,Z6675,Z2633,Z2633⟩,⟨Z3752,Z7377,Z3752,Z3752⟩⟩,⟨⟨Z811,(R Z4736 u91 91),Z811,Z811⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R Z5427 u91 91) u93 93),(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,⟨(R u127 Z2868 127),Z6812,(R u127 Z2868 127),(R u127 Z2868 127)⟩,⟨Z3986,Z7620,Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4248 u86 86),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z4933 u86 86),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2261,(R Z5663 u100 100),Z2261,Z2261⟩,⟨Z3359,Z7010,Z3359,Z3359⟩⟩,⟨⟨Z460,(R (R Z4374 u93 93) u100 100),Z460,Z460⟩,⟨Z1803,(R Z5206 u86 86),Z1803,Z1803⟩,⟨Z2459,(R Z5832 u120 120),Z2459,Z2459⟩,⟨Z3585,(R Z7189 u80 80),Z3585,Z3585⟩⟩,⟨⟨Z599,Z4582,Z599,Z599⟩,⟨Z1956,(R Z5338 u93 93),Z1956,Z1956⟩,⟨Z2663,Z6731,Z2663,Z2663⟩,⟨Z3805,(R Z7461 u80 80),Z3805,Z3805⟩⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R Z4785 u93 93),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R u121 Z2128 121),(R Z5459 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2945 57),Z6867,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4020,Z7798,Z4020,Z4020⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4035,Z7809,(R u1 Z6 1)⟩,⟨(R u84 Z904 84),Z4791,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z2161 u46 46),(R Z5466 u91 91),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2956 121),Z6874,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4259 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1367 u31 31),(R Z4940 u100 100),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2274,(R (R Z5669 u100 100) u120 120),Z2274,Z2274⟩,⟨Z3384,Z7022,Z3384,Z3384⟩⟩,⟨⟨Z470,(R Z4382 u93 93),Z470,Z470⟩,⟨(R Z1815 u100 100),(R (R Z5214 u86 86) u91 91),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5850 u120 120),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3594,(R Z7197 u80 80),Z3594,Z3594⟩⟩,⟨⟨Z615,Z4592,Z615,Z615⟩,⟨Z1966,(R Z5356 u100 100),Z1966,Z1966⟩,⟨Z2672,Z6742,Z2672,Z2672⟩,⟨Z3824,(R Z7470 u80 80),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4080,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4814 u93 93) u100 100),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2196,(R Z5489 u91 91),Z2196,Z2196⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6898,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z295 u72 72),Z4286,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u62 Z1507 62),(R (R Z4967 u93 93) u100 100),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2316 u46 46),(R (R Z5705 u100 100) u120 120),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3441,Z7049,Z3441,Z3441⟩⟩,⟨⟨Z489,(R Z4416 u93 93),Z489,Z489⟩,⟨Z1832,(R (R Z5253 u86 86) u100 100),Z1832,Z1832⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6081,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3665,Z7270,Z3665,Z3665⟩⟩,⟨⟨Z666,Z4641,Z666,Z666⟩,⟨(R u7 Z1995 7),Z5380,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2748,Z6762,Z2748,Z2748⟩,⟨Z3859,Z7539,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4190 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1073 u86 86) u87 87) u93 93),Z4861,(R (R (R Z1073 u86 86) u87 87) u93 93),(R (R (R Z1073 u86 86) u87 87) u93 93)⟩,⟨Z2230,(R (R Z5528 u93 93) u100 100),Z2230,Z2230⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6925,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4322 u91 91) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1695 65),Z5013,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2384 126),Z5748,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3495,(R Z7077 u80 80),Z3495,Z3495⟩⟩,⟨⟨Z546,Z4514,Z546,Z546⟩,⟨Z1894,(R (R Z5289 u86 86) u120 120),Z1894,Z1894⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z6325 u80 80),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3716,(R Z7302 u80 80),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z723 7),Z4703,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2042,Z5410,Z2042,Z2042⟩,⟨(R u126 (R u114 Z2803 114) 126),Z6793,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩,⟨Z3911,Z7574,Z3911,Z3911⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4220 u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1248 57),(R Z4901 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2250,(R Z5570 u93 93),Z2250,Z2250⟩,⟨Z3322,Z6963,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z428 65),(R Z4351 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u114 Z1758 114),(R (R Z5193 u86 86) u91 91),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2429,Z5794,Z2429,Z2429⟩,⟨Z3563,Z7161,Z3563,Z3563⟩⟩,⟨⟨(R u28 Z566 28),Z4555,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1928,(R Z5322 u91 91),Z1928,Z1928⟩,⟨Z2645,Z6711,Z2645,Z2645⟩,⟨Z3759,Z7387,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z845 65),Z4746,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2095 57),(R (R Z5445 u91 91) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2902 u24 24) u64 64),Z6823,(R (R Z2902 u24 24) u64 64),(R (R Z2902 u24 24) u64 64)⟩,⟨(R Z3995 u93 93),Z7661,(R Z3995 u93 93),(R Z3995 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4043,Z7825,(R u1 Z14 1)⟩,⟨Z917,(R Z4796 u120 120),Z917,Z917⟩,⟨Z2167,(R Z5471 u91 91),Z2167,Z2167⟩,⟨(R u121 Z2963 121),Z6879,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4268 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z1410 28),Z4947,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2281,(R (R Z5677 u100 100) u120 120),Z2281,Z2281⟩,⟨Z3390,Z7026,Z3390,Z3390⟩⟩,⟨⟨Z477,(R Z4388 u93 93),Z477,Z477⟩,⟨Z1820,(R (R (R Z5219 u86 86) u91 91) u120 120),Z1820,Z1820⟩,⟨Z2485,(R Z5869 u120 120),Z2485,Z2485⟩,⟨Z3620,Z7208,Z3620,Z3620⟩⟩,⟨⟨Z625,Z4607,Z625,Z625⟩,⟨Z1973,(R Z5361 u100 100),Z1973,Z1973⟩,⟨(R u114 Z2694 114),Z6746,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3828,(R Z7476 u80 80),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4088,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1012 84),(R Z4840 u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2207,(R Z5499 u91 91),Z2207,Z2207⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z6902 u80 80),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4298,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u62 Z1519 62),(R Z4992 u100 100),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2325,Z5715,Z2325,Z2325⟩,⟨Z3454,Z7055,Z3454,Z3454⟩⟩,⟨⟨Z493,(R Z4478 u100 100),Z493,Z493⟩,⟨Z1836,(R Z5258 u86 86),Z1836,Z1836⟩,⟨(R u121 Z2547 121),Z6121,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3672,Z7276,Z3672,Z3672⟩⟩,⟨⟨Z683,Z4654,Z683,Z683⟩,⟨(R u71 Z2010 71),(R Z5387 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2766 u125 125),Z6766,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3863,Z7547,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4195 u86 86) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1086,Z4866,Z1086,Z1086⟩,⟨Z2238,(R Z5534 u93 93),Z2238,Z2238⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),(R Z6932 u80 80),(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩,⟨⟨Z387,(R Z4328 u91 91),Z387,Z387⟩,⟨(R u65 Z1703 65),Z5019,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2391 126),(R Z5758 u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3503,Z7101,Z3503,Z3503⟩⟩,⟨⟨(R u28 Z552 28),Z4524,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1902,(R Z5303 u86 86),Z1902,Z1902⟩,⟨(R (R u114 Z2612 114) u122 122),Z6471,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3733,Z7320,Z3733,Z3733⟩⟩,⟨⟨Z773,Z4714,Z773,Z773⟩,⟨Z2052,(R (R (R Z5419 u91 91) u93 93) u100 100),Z2052,Z2052⟩,⟨Z2826,Z6800,Z2826,Z2826⟩,⟨Z3966,Z7607,Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4228 u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1271 121),(R (R Z4925 u86 86) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2254,(R Z5582 u93 93),Z2254,Z2254⟩,⟨Z3335,Z6968,Z3335,Z3335⟩⟩,⟨⟨Z440,(R Z4355 u91 91),Z440,Z440⟩,⟨Z1773,(R Z5198 u86 86),Z1773,Z1773⟩,⟨(R u127 Z2435 127),Z5809,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3570,Z7174,Z3570,Z3570⟩⟩,⟨⟨Z581,Z4562,Z581,Z581⟩,⟨(R Z1945 u46 46),(R (R Z5328 u93 93) u100 100),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2655,Z6718,Z2655,Z2655⟩,⟨Z3763,(R Z7411 u80 80),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z853 65),(R Z4768 u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2115 121),(R (R Z5450 u91 91) u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2936 57),Z6859,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z4010,Z7673,Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4058,Z7835,(R u1 Z18 1)⟩,⟨(R Z941 u20 20),(R Z4802 u91 91),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2180,(R Z5477 u91 91),Z2180,Z2180⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6887,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z263,Z4274,Z263,Z263⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R Z4952 u91 91) u93 93),(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨(R Z2290 u100 100),(R Z5685 u100 100),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3415,Z7032,Z3415,Z3415⟩⟩,⟨⟨Z481,(R Z4403 u93 93),Z481,Z481⟩,⟨Z1824,(R (R Z5228 u86 86) u93 93),Z1824,Z1824⟩,⟨(R (R Z2504 u80 80) u128 128),Z5965,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3645,Z7221,Z3645,Z3645⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4615,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1977,(R Z5370 u120 120),Z1977,Z1977⟩,⟨Z2719,Z6751,Z2719,Z2719⟩,⟨Z3833,(R Z7481 u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4103,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1024,(R Z4845 u100 100),Z1024,Z1024⟩,⟨Z2217,(R Z5504 u91 91),Z2217,Z2217⟩,⟨(R u28 Z3081 28),Z6911,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4303 u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u1 Z1666 1),(R Z4997 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2342 u125 125),Z5728,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3469,Z7062,Z3469,Z3469⟩⟩,⟨⟨Z515,(R Z4488 u100 100),Z515,Z515⟩,⟨Z1842,(R Z5266 u86 86),Z1842,Z1842⟩,⟨(R u114 Z2589 114),Z6185,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3691,Z7286,Z3691,Z3691⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4660,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u71 Z2018 71),(R Z5394 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2771 u125 125),Z6775,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3874,Z7553,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4206 u86 86) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1101,Z4878,Z1101,Z1101⟩,⟨Z2242,(R Z5540 u93 93),Z2242,Z2242⟩,⟨(R u127 (R u95 Z3255 95) 127),(R Z6939 u80 80),(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4334 u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1717,Z5032,Z1717,Z1717⟩,⟨Z2401,Z5770,Z2401,Z2401⟩,⟨Z3519,Z7146,Z3519,Z3519⟩⟩,⟨⟨(R u28 Z556 28),Z4538,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1911,(R Z5308 u86 86),Z1911,Z1911⟩,⟨Z2623,Z6639,Z2623,Z2623⟩,⟨Z3739,Z7339,Z3739,Z3739⟩⟩,⟨⟨(R Z782 u32 32),(R Z4724 u120 120),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R Z2078 u72 72) u100 100),(R (R Z5423 u91 91) u93 93),(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,⟨(R Z2851 u63 63),Z6806,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨(R Z3982 u86 86),Z7616,(R Z3982 u86 86),(R Z3982 u86 86)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4244 u86 86) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1313,(R Z4929 u86 86),Z1313,Z1313⟩,⟨Z2258,(R Z5658 u100 100),Z2258,Z2258⟩,⟨Z3353,Z6977,Z3353,Z3353⟩⟩,⟨⟨Z453,(R (R Z4360 u91 91) u120 120),Z453,Z453⟩,⟨Z1790,(R Z5203 u86 86),Z1790,Z1790⟩,⟨(R u127 Z2444 127),(R Z5820 u120 120),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3581,Z7182,Z3581,Z3581⟩⟩,⟨⟨(R Z596 u92 92),Z4576,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1951,(R Z5335 u93 93),Z1951,Z1951⟩,⟨Z2660,Z6727,Z2660,Z2660⟩,⟨Z3799,(R Z7427 u80 80),Z3799,Z3799⟩⟩,⟨⟨Z864,(R Z4775 u86 86),Z864,Z864⟩,⟨(R u121 Z2123 121),(R Z5455 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2941 57),Z6863,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4015,Z7677,Z4015,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4064 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4808 u91 91),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z2187 u122 122),(R Z5483 u91 91),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3022 57),Z6894,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z268,Z4279,Z268,Z268⟩,⟨(R Z1470 u31 31),(R Z4959 u91 91),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2294 u100 100),(R Z5698 u100 100),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3425,Z7041,Z3425,Z3425⟩⟩,⟨⟨Z485,(R (R Z4410 u93 93) u120 120),Z485,Z485⟩,⟨Z1828,(R (R Z5233 u86 86) u93 93),Z1828,Z1828⟩,⟨(R u57 Z2518 57),Z6029,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3653,Z7265,Z3653,Z3653⟩⟩,⟨⟨Z653,Z4631,Z653,Z653⟩,⟨(R u7 Z1987 7),Z5375,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2740,Z6758,Z2740,Z2740⟩,⟨Z3840,Z7496,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4113,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R Z4856 u120 120),Z1032,Z1032⟩,⟨Z2223,(R (R Z5523 u93 93) u100 100),Z2223,Z2223⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6918,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4308,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1680,Z5004,Z1680,Z1680⟩,⟨(R Z2347 u125 125),Z5736,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3475,(R Z7070 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4502 u100 100) u120 120),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1874,(R Z5275 u86 86),Z1874,Z1874⟩,⟨(R u114 Z2598 114),Z6269,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3710,(R Z7295 u80 80),Z3710,Z3710⟩⟩,⟨⟨(R u7 Z710 7),Z4668,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2023 71),(R Z5400 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2781 62),(R Z6787 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3878,Z7562,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4214 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),Z4887,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2246,(R Z5557 u93 93),Z2246,Z2246⟩,⟨Z3317,Z6947,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z421 65),(R Z4340 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u114 Z1746 114),(R Z5048 u120 120),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R Z2425 u63 63),Z5781,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3527,Z7154,Z3527,Z3527⟩⟩,⟨⟨(R u28 Z562 28),(R Z4544 u120 120),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1922,(R Z5316 u91 91),Z1922,Z1922⟩,⟨Z2634,Z6679,Z2634,Z2634⟩,⟨Z3754,Z7383,Z3754,Z3754⟩⟩,⟨⟨(R u1 Z814 1),(R Z4739 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z5428 u91 91) u93 93) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,⟨(R (R Z2874 u87 87) u120 120),Z6813,(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩,⟨(R Z3990 u91 91),Z7622,(R Z3990 u91 91),(R Z3990 u91 91)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R Z4254 u91 91),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z4934 u86 86) u120 120),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2262,(R Z5664 u100 100),Z2262,Z2262⟩,⟨Z3373,Z7011,Z3373,Z3373⟩⟩,⟨⟨Z461,(R (R Z4375 u93 93) u100 100),Z461,Z461⟩,⟨Z1805,(R (R (R Z5208 u86 86) u91 91) u93 93),Z1805,Z1805⟩,⟨Z2461,Z5833,Z2461,Z2461⟩,⟨Z3586,(R Z7190 u80 80),Z3586,Z3586⟩⟩,⟨⟨Z602,Z4583,Z602,Z602⟩,⟨Z1957,(R Z5352 u100 100),Z1957,Z1957⟩,⟨Z2664,Z6732,Z2664,Z2664⟩,⟨Z3806,(R Z7462 u80 80),Z3806,Z3806⟩⟩,⟨⟨(R (R Z890 u20 20) u50 50),(R Z4787 u100 100),(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨Z2131,(R Z5460 u91 91),Z2131,Z2131⟩,⟨(R u57 Z2946 57),Z6868,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4022,Z7799,Z4022,Z4022⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4036,Z7810,(R u1 Z7 1)⟩,⟨(R u114 (R u84 Z905 84) 114),Z4792,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R Z2162 u46 46),(R Z5468 u91 91),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2957 121),Z6875,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4260 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z1397 28),Z4941,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2275,(R Z5670 u100 100),Z2275,Z2275⟩,⟨Z3385,Z7023,Z3385,Z3385⟩⟩,⟨⟨Z472,(R Z4383 u93 93),Z472,Z472⟩,⟨(R Z1816 u100 100),(R (R Z5215 u86 86) u91 91),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5863 u120 120),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3595,(R Z7198 u80 80),Z3595,Z3595⟩⟩,⟨⟨Z620,Z4594,Z620,Z620⟩,⟨Z1969,(R Z5358 u100 100),Z1969,Z1969⟩,⟨Z2674,Z6743,Z2674,Z2674⟩,⟨Z3825,(R Z7472 u80 80),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4082,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4824 u93 93),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2198,(R Z5490 u91 91),Z2198,Z2198⟩,⟨(R u121 Z3046 121),Z6899,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z4288,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u62 Z1509 62),(R Z4975 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2318 u46 46),Z5708,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3443,Z7050,Z3443,Z3443⟩⟩,⟨⟨Z490,(R Z4472 u100 100),Z490,Z490⟩,⟨Z1833,(R (R Z5254 u86 86) u100 100),Z1833,Z1833⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6083,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3668,Z7273,Z3668,Z3668⟩⟩,⟨⟨(R Z675 u46 46),Z4642,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u7 Z1996 7),Z5383,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2757,Z6763,Z2757,Z2757⟩,⟨Z3860,Z7540,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4191 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1074 u86 86) u93 93),Z4863,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2233,(R (R (R Z5529 u93 93) u100 100) u120 120),Z2233,Z2233⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6926,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4323 u91 91) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1698 65),Z5016,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2386 126),(R Z5750 u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,(R Z7078 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z547,Z4516,Z547,Z547⟩,⟨Z1897,(R Z5290 u86 86),Z1897,Z1897⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z6331 u80 80),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3718,(R Z7303 u80 80),Z3718,Z3718⟩⟩,⟨⟨Z759,Z4704,Z759,Z759⟩,⟨Z2044,(R Z5412 u120 120),Z2044,Z2044⟩,⟨(R u126 Z2806 126),Z6794,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨(R Z3914 u91 91),Z7575,(R Z3914 u91 91),(R Z3914 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4223 u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1253 57),(R Z4921 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2251,(R Z5577 u93 93),Z2251,Z2251⟩,⟨Z3325,Z6964,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z430 65),(R Z4352 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1760 u100 100),(R (R Z5194 u86 86) u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u127 Z2430 127),Z5798,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3566,Z7163,Z3566,Z3566⟩⟩,⟨⟨Z568,Z4556,Z568,Z568⟩,⟨Z1931,(R Z5323 u91 91),Z1931,Z1931⟩,⟨Z2646,Z6713,Z2646,Z2646⟩,⟨Z3760,Z7388,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z847 65),Z4747,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2100 57),(R (R Z5446 u91 91) u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z2904 u24 24) u64 64),Z6856,(R (R Z2904 u24 24) u64 64),(R (R Z2904 u24 24) u64 64)⟩,⟨(R Z3996 u93 93),Z7662,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4044,Z7827,(R u1 Z15 1)⟩,⟨Z935,Z4797,Z935,Z935⟩,⟨Z2173,(R Z5473 u91 91),Z2173,Z2173⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6884,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4270,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z4948,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨Z2284,(R Z5678 u100 100),Z2284,Z2284⟩,⟨Z3408,Z7027,Z3408,Z3408⟩⟩,⟨⟨Z478,(R Z4391 u93 93),Z478,Z478⟩,⟨Z1821,(R (R Z5220 u86 86) u91 91),Z1821,Z1821⟩,⟨Z2491,Z5957,Z2491,Z2491⟩,⟨Z3627,Z7209,Z3627,Z3627⟩⟩,⟨⟨Z632,Z4608,Z632,Z632⟩,⟨Z1974,Z5364,Z1974,Z1974⟩,⟨(R u114 (R u84 Z2696 84) 114),Z6748,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩,⟨Z3829,(R Z7477 u80 80),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4091,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4841 u100 100),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2210,(R (R Z5500 u91 91) u120 120),Z2210,Z2210⟩,⟨(R u121 Z3058 121),Z6903,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4299,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u62 Z1520 62),(R Z4993 u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2332,Z5718,Z2332,Z2332⟩,⟨Z3455,Z7056,Z3455,Z3455⟩⟩,⟨⟨Z503,(R Z4480 u100 100),Z503,Z503⟩,⟨Z1837,(R Z5260 u86 86),Z1837,Z1837⟩,⟨(R u121 Z2548 121),Z6143,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3674,Z7278,Z3674,Z3674⟩⟩,⟨⟨Z696,Z4655,Z696,Z696⟩,⟨(R u71 Z2012 71),Z5388,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2767 u125 125),Z6767,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3866,Z7548,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4196 u86 86) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,Z4869,Z1095,Z1095⟩,⟨Z2239,(R Z5535 u93 93),Z2239,Z2239⟩,⟨(R u126 Z3207 126),(R Z6933 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4330 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1704 65),Z5027,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2393 126),Z5759,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3505,Z7111,Z3505,Z3505⟩⟩,⟨⟨Z553,Z4528,Z553,Z553⟩,⟨Z1903,(R (R Z5304 u86 86) u120 120),Z1903,Z1903⟩,⟨Z2613,Z6477,Z2613,Z2613⟩,⟨Z3735,Z7326,Z3735,Z3735⟩⟩,⟨⟨(R Z779 u32 32),Z4715,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z2053,(R (R Z5420 u91 91) u93 93),Z2053,Z2053⟩,⟨Z2829,Z6801,Z2829,Z2829⟩,⟨Z3974,Z7613,Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z141,(R Z4235 u86 86),Z141,Z141⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z4926 u86 86),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2255,(R (R Z5584 u93 93) u120 120),Z2255,Z2255⟩,⟨Z3337,Z6974,Z3337,Z3337⟩⟩,⟨⟨Z447,(R Z4356 u91 91),Z447,Z447⟩,⟨Z1777,(R Z5199 u86 86),Z1777,Z1777⟩,⟨Z2438,Z5812,Z2438,Z2438⟩,⟨Z3572,Z7175,Z3572,Z3572⟩⟩,⟨⟨Z587,Z4564,Z587,Z587⟩,⟨(R Z1948 u46 46),(R Z5329 u93 93),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2657,Z6723,Z2657,Z2657⟩,⟨Z3784,(R Z7416 u80 80),Z3784,Z3784⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4769 u86 86) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2117 121),(R (R (R Z5451 u91 91) u100 100) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2938 57),Z6860,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4011,Z7674,Z4011,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4059,Z7843,(R u65 Z19 65)⟩,⟨(R Z942 u20 20),(R Z4803 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z2183 u122 122),(R (R Z5478 u91 91) u120 120),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3018,Z6888,Z3018,Z3018⟩⟩,⟨⟨Z264,Z4275,Z264,Z264⟩,⟨Z1455,(R (R Z4954 u91 91) u100 100),Z1455,Z1455⟩,⟨Z2291,(R Z5689 u100 100),Z2291,Z2291⟩,⟨Z3418,Z7033,Z3418,Z3418⟩⟩,⟨⟨Z482,(R Z4404 u93 93),Z482,Z482⟩,⟨Z1825,(R (R Z5230 u86 86) u93 93),Z1825,Z1825⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z5971 u80 80),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3647,Z7222,Z3647,Z3647⟩⟩,⟨⟨(R Z650 u93 93),Z4622,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u7 Z1981 7),Z5371,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2729,Z6752,Z2729,Z2729⟩,⟨Z3835,(R Z7484 u80 80),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z35,Z4108,Z35,Z35⟩,⟨Z1025,(R (R Z4846 u100 100) u120 120),Z1025,Z1025⟩,⟨Z2219,(R (R Z5506 u91 91) u120 120),Z2219,Z2219⟩,⟨(R u28 Z3091 28),Z6912,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4304 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u1 Z1669 1),(R (R Z4999 u100 100) u120 120),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2344 u125 125),(R Z5729 u120 120),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3470,Z7063,Z3470,Z3470⟩⟩,⟨⟨Z518,(R Z4495 u100 100),Z518,Z518⟩,⟨Z1843,(R Z5268 u86 86),Z1843,Z1843⟩,⟨(R u114 Z2590 114),Z6213,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3696,Z7288,Z3696,Z3696⟩⟩,⟨⟨(R Z703 u94 94),(R Z4664 u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u71 Z2019 71),Z5395,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2772,(R Z6780 u80 80),Z2772,Z2772⟩,⟨Z3875,Z7555,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4208 u86 86) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1102 u24 24),(R Z4880 u120 120),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2243,(R Z5547 u93 93),Z2243,Z2243⟩,⟨(R u127 (R u95 Z3256 95) 127),(R Z6940 u80 80),(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨Z410,(R Z4336 u91 91),Z410,Z410⟩,⟨Z1723,Z5034,Z1723,Z1723⟩,⟨Z2402,(R Z5771 u120 120),Z2402,Z2402⟩,⟨Z3521,Z7147,Z3521,Z3521⟩⟩,⟨⟨Z557,Z4539,Z557,Z557⟩,⟨Z1919,(R (R Z5310 u86 86) u120 120),Z1919,Z1919⟩,⟨Z2629,Z6647,Z2629,Z2629⟩,⟨Z3741,Z7371,Z3741,Z3741⟩⟩,⟨⟨(R Z783 u32 32),(R Z4734 u86 86),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R Z5424 u91 91) u93 93),(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R (R Z2079 u72 72) u100 100) u120 120)⟩,⟨(R u127 Z2862 127),Z6810,(R u127 Z2862 127),(R u127 Z2862 127)⟩,⟨(R Z3983 u86 86),Z7618,(R Z3983 u86 86),(R Z3983 u86 86)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4246 u86 86),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1322,(R Z4930 u86 86),Z1322,Z1322⟩,⟨Z2259,(R (R Z5660 u100 100) u120 120),Z2259,Z2259⟩,⟨Z3355,Z6978,Z3355,Z3355⟩⟩,⟨⟨Z456,(R Z4362 u91 91),Z456,Z456⟩,⟨Z1791,(R Z5204 u86 86),Z1791,Z1791⟩,⟨(R Z2449 u79 79),Z5821,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3582,Z7185,Z3582,Z3582⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R Z4578 u120 120),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨Z1953,(R Z5336 u93 93),Z1953,Z1953⟩,⟨Z2661,Z6729,Z2661,Z2661⟩,⟨Z3801,(R Z7428 u80 80),Z3801,Z3801⟩⟩,⟨⟨Z881,(R Z4782 u86 86),Z881,Z881⟩,⟨(R u121 Z2125 121),(R Z5456 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2943 57),Z6864,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z4018,Z7678,Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4068 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4809 u91 91),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R Z2188 u122 122),(R Z5484 u91 91),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3032 57),Z6895,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z269,Z4282,Z269,Z269⟩,⟨(R Z1471 u31 31),(R Z4962 u91 91),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2295,(R Z5700 u100 100),Z2295,Z2295⟩,⟨Z3427,Z7046,Z3427,Z3427⟩⟩,⟨⟨Z486,(R (R Z4412 u93 93) u120 120),Z486,Z486⟩,⟨Z1829,(R (R Z5248 u86 86) u100 100),Z1829,Z1829⟩,⟨(R u57 Z2521 57),Z6031,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3654,Z7266,Z3654,Z3654⟩⟩,⟨⟨Z654,Z4635,Z654,Z654⟩,⟨(R u7 Z1990 7),Z5377,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2741,Z6759,Z2741,Z2741⟩,⟨Z3841,Z7498,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4114,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,Z4857,Z1046,Z1046⟩,⟨Z2224,(R (R Z5524 u93 93) u100 100),Z2224,Z2224⟩,⟨(R (R Z3121 u92 92) u122 122),Z6919,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87),(R (R Z4314 u91 91) u93 93),(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87),(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87)⟩,⟨(R u65 Z1689 65),Z5005,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2377 126),(R Z5744 u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3489,(R Z7074 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4504 u100 100) u120 120),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1876,(R (R Z5282 u86 86) u120 120),Z1876,Z1876⟩,⟨(R u114 Z2599 114),Z6271,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3712,(R Z7299 u80 80),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z714 7),Z4695,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z2030,Z5401,Z2030,Z2030⟩,⟨(R u62 Z2786 62),(R Z6788 u80 80),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3879,Z7563,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4216 u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1235,(R Z4895 u120 120),Z1235,Z1235⟩,⟨Z2247,(R Z5559 u93 93),Z2247,Z2247⟩,⟨Z3318,Z6953,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z422 65),(R Z4342 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u114 Z1755 114),Z5049,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2426 u63 63),(R Z5783 u120 120),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3531,Z7155,Z3531,Z3531⟩⟩,⟨⟨(R u28 Z563 28),Z4546,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1923,(R Z5317 u91 91),Z1923,Z1923⟩,⟨Z2637,Z6683,Z2637,Z2637⟩,⟨Z3756,Z7384,Z3756,Z3756⟩⟩,⟨⟨(R u1 Z817 1),Z4740,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2083,(R (R Z5429 u91 91) u93 93),Z2083,Z2083⟩,⟨Z2884,Z6815,Z2884,Z2884⟩,⟨(R Z3991 u91 91),Z7623,(R Z3991 u91 91),(R Z3991 u91 91)⟩⟩⟩,⟨⟨⟨Z194,(R Z4255 u91 91),Z194,Z194⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z4935 u86 86),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2269,(R Z5665 u100 100),Z2269,Z2269⟩,⟨Z3376,Z7016,Z3376,Z3376⟩⟩,⟨⟨Z462,(R (R Z4376 u93 93) u100 100),Z462,Z462⟩,⟨Z1808,(R (R (R Z5210 u86 86) u91 91) u100 100),Z1808,Z1808⟩,⟨Z2463,(R Z5835 u120 120),Z2463,Z2463⟩,⟨Z3589,(R Z7194 u80 80),Z3589,Z3589⟩⟩,⟨⟨Z605,Z4584,Z605,Z605⟩,⟨Z1962,(R Z5353 u100 100),Z1962,Z1962⟩,⟨Z2665,(R Z6733 u80 80),Z2665,Z2665⟩,⟨Z3808,(R Z7463 u80 80),Z3808,Z3808⟩⟩,⟨⟨(R u84 Z892 84),Z4788,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z2136,(R (R Z5461 u91 91) u120 120),Z2136,Z2136⟩,⟨(R u57 Z2947 57),Z6869,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4023,Z7801,Z4023,Z4023⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30815 ok30815)
