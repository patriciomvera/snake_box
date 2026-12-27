import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s30827 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8456634375) (lf 57349) (lf 57349)) (node (lf 11879637129) (lf 112157702848576) (lf 11879637129) (lf 11879637129)) (node (lf 50032947060803) (lf 6493884492663606050824) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076833871) (lf 999890383050309670) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1663115) (lf 9150404801462079504412) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 8486529206778466173004) (lf 11879702695) (lf 11879702695)) (node (lf 62127843418185) (lf 8191183105831576469512) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438225983) (lf 999903577189695550) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12147957907) (lf 837768491032854580) (lf 12147957907) (lf 12147957907)) (node (lf 9076626847213796245654) (lf 1130514566271811592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106505241) (lf 999876089399001100) (lf 48934106505241) (lf 48934106505241)) (lf 3244331)) (node (node (lf 1286173) (lf 981884781841825846) (lf 1286173) (lf 1286173)) (node (lf 4362592305) (lf 1103492970520854566) (lf 4362592305) (lf 4362592305)) (node (lf 7181475939) (lf 7453313352777456877594) (lf 7181475939) (lf 7181475939)) (lf 3539301))) (node (node (node (lf 1335431) (lf 7379517368183718068248) (lf 1335431) (lf 1335431)) (node (lf 32438613270563) (lf 119854284357696) (lf 32438613270563) (lf 32438613270563)) (node (lf 8634058124478226456714) (lf 7453160220494521352200) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856716849) (lf 7674674293757002055728) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 385041) (lf 819749694476828716) (lf 385041) (lf 385041)) (node (lf 11216124835161333678124) (lf 1117009264277127252) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1008921229322191048) (lf 999873890375745544) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3252619) (lf 114355115524166) (lf 3252619) (lf 3252619))) (node (node (lf 954862087519273106) (lf 8486421107193269551156) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16711622839) (lf 1130517865075179532) (lf 16711622839) (lf 16711622839)) (node (lf 122610379350171) (lf 6789149499130388987926) (lf 122610379350171) (lf 122610379350171)) (lf 3244351)) (node (node (lf 2080595991) (lf 1116992771602710582) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 1130534359763107882) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676901) (lf 7010528450110397169700) (lf 15906676901) (lf 15906676901)) (lf 3252619))) (node (node (node (lf 1122437) (lf 900803495874592792) (lf 1122437) (lf 1122437)) (node (lf 26941055131685) (lf 128651317035072) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301325) (lf 7231862342004387381256) (lf 121510062301325) (lf 121510062301325)) (node (lf 9224480056518695862450) (lf 8781560002974881234992) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695919) (lf 8486403088396713525292) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 119855224062042) (lf 12282388627) (lf 12282388627)) (node (lf 14430134467) (lf 675616915825278988) (lf 14430134467) (lf 14430134467)) (lf 3293453)) (node (node (lf 963870386017198214) (lf 8412553067204515938358) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9224227824150620029098) (lf 1130534358420930582) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832738461) (lf 828744800714293270) (lf 14832738461) (lf 14832738461)) (lf 3195211)) (node (node (lf 2617548835) (lf 7822338323837052616762) (lf 2617548835) (lf 2617548835)) (node (lf 43435608825923) (lf 1130534360702631992) (lf 43435608825923) (lf 43435608825923)) (node (lf 2040037) (lf 999889283538534436) (lf 2040037) (lf 2040037)) (lf 98965375664180))) (node (node (node (lf 1122313) (lf 1008889886931681304) (lf 1122313) (lf 1122313)) (node (lf 8707655931444491223180) (lf 981894678385999944) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989323) (lf 7231889363602151653384) (lf 6375989323) (lf 6375989323)) (node (lf 136905708437688) (lf 936849882932101176) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1450129) (lf 8634112148975479734316) (lf 1450129) (lf 1450129)) (node (lf 34638441930775) (lf 1117019159881777254) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106488855) (lf 7010555458514021908492) (lf 48934106488855) (lf 48934106488855)) (lf 3244315)) (node (node (lf 1269787) (lf 9150485880549023481910) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 1130496975964553252) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195727) (lf 936831191771381782) (lf 123710025195727) (lf 123710025195727)) (lf 3277145)) (node (node (lf 12148121765) (lf 8634112156672061128762) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964805) (lf 16845045830) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224444023324234301610) (lf 8781478932684030279718) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 9060614208)))) (node (node (node (node (lf 286731) (lf 9150287705672744402968) (lf 286731) (lf 286731)) (node (lf 12416589989) (lf 981901273039798336) (lf 12416589989) (lf 12416589989)) (node (lf 99739700883462732043010058) (lf 7674476113383164837896) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110621361578709332567638062) (lf 792726998811541546) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 81000833945388945089052676) (lf 85769423683612) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 8265105231896812109908) (lf 12819226795) (lf 12819226795)) (node (lf 62127843385361) (lf 7453340364479616499720) (lf 62127843385361) (lf 62127843385361)) (node (lf 1040449) (lf 936853182003937342) (lf 1040449) (lf 1040449))) (node (node (lf 14295670931) (lf 900818886352961588) (lf 14295670931) (lf 14295670931)) (node (lf 35737953558581) (lf 1130534357481406472) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426865689) (lf 8781559983183671934988) (lf 66526426865689) (lf 66526426865689)) (lf 3211569)) (node (node (lf 1286299) (lf 1008906379606097974) (lf 1286299) (lf 1286299)) (node (lf 5033730115) (lf 1130525563401519142) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 8191210137324945391642) (lf 15369789635) (lf 15369789635)) (lf 3457387))) (node (node (node (lf 1597579) (lf 837753097870065688) (lf 1597579) (lf 1597579)) (node (lf 90068884532267570048622602) (lf 1035951066443415616) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921925) (lf 8781325793804024987656) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056437) (lf 8191210149419573297200) (lf 2056437) (lf 2056437))) (node (node (lf 385055) (lf 7527109346167288709164) (lf 385055) (lf 385055)) (node (lf 11879702701) (lf 1035945569556414550) (lf 11879702701) (lf 11879702701)) (node (lf 1008921229322158224) (lf 8191264170624869285896) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3350935) (lf 1071978764487606342) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 9150566944242804670516) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 1130488178931875862) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029609626) (lf 747680007421476886) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3547567)) (node (node (lf 6375596055) (lf 963872580610555962) (lf 6375596055) (lf 6375596055)) (node (lf 112713432342723) (lf 138000521019440) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808365639) (lf 7010555471708161441828) (lf 61029808365639) (lf 61029808365639)) (lf 3416479))) (node (node (node (lf 11074117765) (lf 918817894384107544) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 8486421118188385828936) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 738665111585325064) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007221) (lf 7231979461982978293816) (lf 2007221) (lf 2007221))) (node (node (lf 3288473613) (lf 8265060173910305767468) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 1117015861346893920) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 7010501415318493364236) (lf 1744981) (lf 1744981)) (lf 3244303)) (node (node (lf 48929945346057) (lf 9150422830154240180278) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227823600260169882) (lf 1130500273828397082) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701911) (lf 7453340372176197894166) (lf 69825498701911) (lf 69825498701911)) (lf 3211601)) (node (node (lf 12013838499) (lf 918836587021303866) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 1130517868430622782) (lf 56630151028807) (lf 56630151028807)) (node (lf 1925227) (lf 999889283538681892) (lf 1925227) (lf 1925227)) (lf 100064887291958))) (node (node (node (lf 9740205138888510980100) (lf 1026904286380720152) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 8634112164368642523208) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 7231916385199915925512) (lf 7449862223) (lf 7449862223)) (node (lf 2056429) (lf 7674755362948341383224) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 1053936878321745964) (lf 1812127763) (lf 1812127763)) (node (lf 65424633159703) (lf 136347898544240) (lf 65424633159703) (lf 65424633159703)) (node (lf 135254830145746) (lf 7010591487311040937996) (lf 135254830145746) (lf 135254830145746)) (lf 3440925)) (node (node (lf 50031738740763) (lf 8043699250522946633782) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216705567) (lf 137999715713060) (lf 69823216705567) (lf 69823216705567)) (node (lf 123160269373654) (lf 738675005982015514) (lf 123160269373654) (lf 123160269373654)) (lf 3490139)) (node (node (lf 8412526040113556504708) (lf 1053944575842664506) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964745) (lf 138002265997386) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726093) (lf 855775194571587622) (lf 15906726093) (lf 15906726093)) (lf 8456241163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150359763266782461976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515685) (lf 116556688949312) (lf 1515685) (lf 1515685)) (node (lf 120410416455883) (lf 6051207670890045292552) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407344877774) (lf 909820588183830570) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 6346382602072256233604) (lf 9150593952646429409308) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 1008922873220038740) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461298454544) (lf 882780298453483528) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 925793) (lf 107758045675588) (lf 925793) (lf 925793))) (node (node (lf 14295441541) (lf 1008905279020466228) (lf 14295441541) (lf 14295441541)) (node (lf 66524816023607) (lf 1130494775330652172) (lf 66524816023607) (lf 66524816023607)) (node (lf 103972048137830297584074776) (lf 7010456384819777716246) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3424565)) (node (node (lf 14832345243) (lf 1026920779055136822) (lf 14832345243) (lf 14832345243)) (node (lf 15235326147) (lf 1130507971483648042) (lf 15235326147) (lf 15235326147)) (node (lf 8634112179769926238370) (lf 999883785980395546) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309935))) (node (node (node (lf 7158066364012550996100) (lf 963853888912883736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082649251) (lf 1035953265466703936) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724082885) (lf 7231817306008113594376) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 882802289893998640) (lf 2023635) (lf 2023635))) (node (node (lf 1187979) (lf 837764097147093036) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 117656200806486) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 999873890375893000) (lf 6107603027) (lf 6107603027)) (node (lf 3227913) (lf 8781650089261079969866) (lf 3227913) (lf 3227913))) (node (node (lf 84023517438318590189256710) (lf 1035926877858742324) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576050203) (lf 1130500273559961622) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853205) (lf 792716002487304214) (lf 14832853205) (lf 14832853205)) (lf 3162439)) (node (node (lf 15100780689) (lf 1053944574500143162) (lf 15100780689) (lf 15100780689)) (node (lf 117111747322053) (lf 1130525564072607792) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 7453313358275015016484) (lf 16577847527) (lf 16577847527)) (lf 1116976279800709144))) (node (node (node (lf 13221798021) (lf 954846692342661144) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 8265096218100487585864) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 6789149491433807593480) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986667575) (lf 8191210153817619808312) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436219409) (lf 963864886713696300) (lf 5436219409) (lf 5436219409)) (node (lf 12685058227) (lf 1053967664647323748) (lf 12685058227) (lf 12685058227)) (node (lf 186922681647172) (lf 738667310608580620) (lf 186922681647172) (lf 186922681647172)) (lf 3162391)) (node (node (lf 10268893321) (lf 981884780365217846) (lf 10268893321) (lf 10268893321)) (node (lf 12685058221) (lf 137999044624410) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451407) (lf 882787995034877974) (lf 69825364451407) (lf 69825364451407)) (lf 3391829)) (node (node (lf 15235113123) (lf 963872583295090746) (lf 15235113123) (lf 15235113123)) (node (lf 56630687883331) (lf 138001863196740) (lf 56630687883331) (lf 56630687883331)) (node (lf 1630361895557480490) (lf 7453277330577507614758) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1035930177937129530))) (node (node (node (lf 7379382255801213173892) (lf 1116976278525575192) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449485359) (lf 1053952272424058952) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 792708307113869320) (lf 14966972619) (lf 14966972619)) (node (lf 1941725) (lf 999900278654959672) (lf 1941725) (lf 1941725))) (node (node (lf 1269907) (lf 1116987274044571692) (lf 1269907) (lf 1269907)) (node (lf 101717107859607) (lf 1130493675550572552) (lf 101717107859607) (lf 101717107859607)) (node (lf 135254830145686) (lf 7231979437793722482700) (lf 135254830145686) (lf 135254830145686)) (lf 3162407)) (node (node (lf 85232590957989897477251082) (lf 954863184077553718) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911309487) (lf 1130534359360454692) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 7453232287984164061210) (lf 1843297) (lf 1843297)) (lf 3244383)) (node (node (lf 10847144912193109417990) (lf 981894675969933376) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933703852041) (lf 1130525566220091472) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906480301) (lf 909818389160575014) (lf 15906480301) (lf 15906480301)) (lf 119855223881735)))) (node (node (node (node (lf 1335429) (lf 810731503327019032) (lf 1335429) (lf 1335429)) (node (lf 1450121) (lf 1008926169741606976) (lf 1450121) (lf 1450121)) (node (lf 129206509461699) (lf 6789077433839769534472) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407076245678) (lf 909820589123387434) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046286980775231620) (lf 1053928083168247836) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 1035944470984310868) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085556937) (lf 8191237149027105013768) (lf 123709085556937) (lf 123709085556937)) (node (lf 3187075) (lf 1071964470836396100) (lf 3187075) (lf 3187075))) (node (node (lf 14295670941) (lf 98964502741044) (lf 14295670941) (lf 14295670941)) (node (lf 66524279119897) (lf 1130511268005314572) (lf 66524279119897) (lf 66524279119897)) (node (lf 1558297154224275530) (lf 8191048005539336503318) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3359035)) (node (node (lf 12684861581) (lf 1053942375879884854) (lf 12684861581) (lf 12684861581)) (node (lf 1613893) (lf 1130514568553513002) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 999883785980543002) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391859))) (node (node (node (lf 4630585349) (lf 7527172385566955733016) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695816810634) (lf 126451354222656) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130305886871749) (lf 693629115311538184) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056371) (lf 999895880608301104) (lf 2056371) (lf 2056371))) (node (node (lf 1433739) (lf 1053936877918748716) (lf 1433739) (lf 1433739)) (node (lf 12148170915) (lf 1035947769519194202) (lf 12148170915) (lf 12148170915)) (node (lf 14698586323) (lf 6493929530858903093260) (lf 14698586323) (lf 14698586323)) (lf 3178765)) (node (node (lf 118209782145171) (lf 7379535399074901999670) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916399583387) (lf 1103492969447112726) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305037) (lf 7010591492808599076886) (lf 15101305037) (lf 15101305037)) (lf 3293511)) (node (node (lf 15033663640) (lf 8043681238323460374586) (lf 15033663640) (lf 15033663640)) (node (lf 8412634141899923931268) (lf 1130514569493037112) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 855774095059959844) (lf 1892581) (lf 1892581)) (lf 94567060717612))) (node (node (node (lf 581639) (lf 963853891597418520) (lf 581639) (lf 581639)) (node (lf 103915460010125) (lf 8265105225299742343240) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 747672310840082440) (lf 5436465223) (lf 5436465223)) (node (lf 16577781975) (lf 882806687940509752) (lf 16577781975) (lf 16577781975))) (node (node (lf 14026940557) (lf 1008900882047959084) (lf 14026940557) (lf 14026940557)) (node (lf 12685058213) (lf 9150639029324633423974) (lf 12685058213) (lf 12685058213)) (node (lf 1098999269653364932) (lf 7010528436916257636364) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3293463)) (node (node (lf 1253513) (lf 1053942375476887606) (lf 1253513) (lf 1253513)) (node (lf 1564735) (lf 137999044771866) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664121374) (lf 82469278236694) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3539285)) (node (node (lf 10773132750418740527108) (lf 981886980865081402) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821735768226848774) (lf 1130525565414785092) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411962059) (lf 7453313359374526644262) (lf 131407411962059) (lf 131407411962059)) (lf 102263642112058))) (node (node (node (lf 614411) (lf 6715425576528734748700) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 954875278705459276) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 828737102924939272) (lf 1712209) (lf 1712209)) (node (lf 8523800671) (lf 882809986475393086) (lf 8523800671) (lf 8523800671))) (node (node (lf 12013723795) (lf 8633895980591412068404) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322647) (lf 1130504670667014152) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106603545) (lf 882782497476739084) (lf 48934106603545) (lf 48934106603545)) (lf 3309863)) (node (node (lf 837755303000948874) (lf 8634040096878999814198) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12819284142) (lf 1130504672680280102) (lf 12819284142) (lf 12819284142)) (node (lf 15101321425) (lf 792718201510559770) (lf 15101321425) (lf 15101321425)) (lf 3514795)) (node (node (lf 8486322024707295297670) (lf 1117002666804314176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490495625) (lf 1130534363252768862) (lf 13490495625) (lf 13490495625)) (node (lf 69826572574827) (lf 7674755353052736733222) (lf 69826572574827) (lf 69826572574827)) (lf 126452897923174))))) (node (node (node (node (node (lf 155653) (lf 9060728944) (lf 155653) (lf 155653)) (node (lf 1450151) (lf 1117004865827602496) (lf 1450151) (lf 1450151)) (node (lf 58829979623499) (lf 7231754255613330292744) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324303) (lf 7010555475006696325162) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1155085) (lf 819740902544556060) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 1026932873683042380) (lf 12819243183) (lf 12819243183)) (node (lf 44535388905489) (lf 8781478916191355863048) (lf 44535388905489) (lf 44535388905489)) (node (lf 1040505) (lf 1071961172301365310) (lf 1040505) (lf 1040505))) (node (node (lf 14295441555) (lf 8633913994989921583156) (lf 14295441555) (lf 14295441555)) (node (lf 9076653869361651826838) (lf 1130517864806744072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 7674755338759085572108) (lf 53332287332425) (lf 53332287332425)) (lf 3260715)) (node (node (lf 19059154970) (lf 9150566945342316298294) (lf 19059154970) (lf 19059154970)) (node (lf 4362543153) (lf 1130514568285077542) (lf 4362543153) (lf 4362543153)) (node (lf 6778806339) (lf 828746999737548826) (lf 6778806339) (lf 6778806339)) (lf 3408231))) (node (node (node (lf 1597575) (lf 819738702581776408) (lf 1597575) (lf 1597575)) (node (lf 58827831877675) (lf 1117012562409111616) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058123378647646346) (lf 7674521149379438624776) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7583965233) (lf 828759094365454384) (lf 7583965233) (lf 7583965233))) (node (node (lf 647185) (lf 819749697698054188) (lf 647185) (lf 647185)) (node (lf 11216124826914795126800) (lf 981902374967394390) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8265082710607389065360) (lf 1071931485487415304) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3285391) (lf 1071971067906097222) (lf 3285391) (lf 3285391))) (node (node (lf 954862087250788484) (lf 954862085505450036) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 136901614297241) (lf 137998105247756) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245001371) (lf 747680006213517334) (lf 122610245001371) (lf 122610245001371)) (lf 3277119)) (node (node (lf 4228112411) (lf 900822184887844922) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 1130504673351368752) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 765702101304426532) (lf 15369543845) (lf 15369543845)) (lf 3449251))) (node (node (node (lf 11074084997) (lf 9150485864056349065240) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 136347495825472) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323533) (lf 738665110377365512) (lf 130306155323533) (lf 130306155323533)) (node (lf 2040053) (lf 936845485422542896) (lf 2040053) (lf 2040053))) (node (node (lf 927837190414745734) (lf 900814490990870572) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12550824099) (lf 1117012562812010586) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 693631313126834188) (lf 14430134419) (lf 14430134419)) (lf 3326221)) (node (node (lf 963870385950048390) (lf 8486340043499488362550) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150620029082) (lf 1130493676758532122) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 8191183113528157863958) (lf 1826911) (lf 1826911)) (lf 3244363)) (node (node (lf 2885984291) (lf 8043699252721969889338) (lf 2885984291) (lf 2885984291)) (node (lf 47833655337027) (lf 1130511271360757822) (lf 47833655337027) (lf 47833655337027)) (node (lf 1876169) (lf 7674755351953225105444) (lf 1876169) (lf 1876169)) (lf 837769595577647158))) (node (node (node (lf 40133852209157) (lf 9150593950447406153752) (lf 40133852209157) (lf 40133852209157)) (node (lf 8707709976289488486540) (lf 9150593976835685220424) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731147) (lf 7453250292487068925960) (lf 7449731147) (lf 7449731147)) (node (lf 2056427) (lf 101160975908920) (lf 2056427) (lf 2056427))) (node (node (lf 1712273) (lf 1035922479812231212) (lf 1712273) (lf 1712273)) (node (lf 31339772698647) (lf 1117021358502314090) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 792710504929165324) (lf 52232641372183) (lf 52232641372183)) (lf 3277083)) (node (node (lf 17044376608787) (lf 900819989488533558) (lf 17044376608787) (lf 17044376608787)) (node (lf 34638576148527) (lf 1130500274499485732) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025162959) (lf 8781587010278994346006) (lf 123710025162959) (lf 123710025162959)) (lf 3342681)) (node (node (lf 12148056197) (lf 1035930176393625658) (lf 12148056197) (lf 12148056197)) (node (lf 40136939708425) (lf 138003608223814) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224435015574619766954) (lf 7231979452087373643814) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 7516717067)))) (node (node (node (node (lf 286739) (lf 774702703086764056) (lf 286739) (lf 286739)) (node (lf 11879620745) (lf 1008922871206674496) (lf 11879620745) (lf 11879620745)) (node (lf 99740291179273090748661770) (lf 630578720528236552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110621361578709332299202606) (lf 7453313361573549899818) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 81000834017446539126980612) (lf 1116978477548437532) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 9150548947436481200212) (lf 16040452267) (lf 16040452267)) (node (lf 101553310987325458780586000) (lf 7674701293364533772296) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 991345) (lf 999903577189843006) (lf 991345) (lf 991345))) (node (node (lf 12147990681) (lf 954862082686713908) (lf 12147990681) (lf 12147990681)) (node (lf 31339772813337) (lf 1130485979237498892) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287234073) (lf 936825694213242892) (lf 53332287234073) (lf 53332287234073)) (lf 3244337)) (node (node (lf 10537361549) (lf 9150593966940080570422) (lf 10537361549) (lf 10537361549)) (node (lf 5033746499) (lf 1130534359494672422) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 7453367395972985421850) (lf 15772475619) (lf 15772475619)) (lf 3162479))) (node (node (node (lf 1335443) (lf 9150422813661565763608) (lf 1335443) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 123152819290176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 6125012661583527231496) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 8781505959779352690736) (lf 2007251) (lf 2007251))) (node (node (lf 647199) (lf 7896044227642150830124) (lf 647199) (lf 647199)) (node (lf 97318457409680) (lf 1035945570495938646) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229187940496) (lf 8781559980984648679432) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3449251) (lf 936859779073704010) (lf 3449251) (lf 3449251))) (node (node (lf 47830433718291) (lf 981883683269722164) (lf 47830433718291) (lf 47830433718291)) (node (lf 1116994424628740248) (lf 1130493676490096662) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 9224362949183415074970) (lf 8191102048734865047574) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178821)) (node (node (lf 6375858207) (lf 981886979388473402) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853827) (lf 1130514568956166192) (lf 117111478853827) (lf 117111478853827)) (node (lf 65428391780423) (lf 792723699068698660) (lf 65428391780423) (lf 65428391780423)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 7896161310237346398232) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 918844282663174216) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 8781388844198808289288) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023543) (lf 855785088968278072) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 8486466138791496826924) (lf 5435957261) (lf 5435957261)) (node (lf 1387139475112869924) (lf 8634112179761805312100) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531272257522516036) (lf 7231862344203410636812) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3260687)) (node (node (lf 48932092846103) (lf 900819985864589366) (lf 48932092846103) (lf 48932092846103)) (node (lf 12685107381) (lf 1130504671874973722) (lf 12685107381) (lf 12685107381)) (node (lf 52232909938767) (lf 855766398478565398) (lf 52232909938767) (lf 52232909938767)) (lf 3244369)) (node (node (lf 15235063971) (lf 954865384040333370) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 138001460691006) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076604459) (lf 6789167522324991524902) (lf 61030076604459) (lf 61030076604459)) (lf 102258876825607))) (node (node (node (lf 9740205143286557491204) (lf 1035911484695953432) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3288719403) (lf 1035937872975020104) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 792708305905909768) (lf 14027448523) (lf 14027448523)) (node (lf 2056413) (lf 909828285704781880) (lf 2056413) (lf 2056413))) (node (node (lf 3422773267) (lf 1053936879261270060) (lf 3422773267) (lf 3422773267)) (node (lf 101717107957911) (lf 1130480481410842632) (lf 101717107957911) (lf 101717107957911)) (node (lf 122060220809366) (lf 7453313345080875483148) (lf 122060220809366) (lf 122060220809366)) (lf 3490077)) (node (node (lf 50031738707987) (lf 8486421108292781178934) (lf 50031738707987) (lf 50031738707987)) (node (lf 96111964126363120197550110) (lf 1130514568150859812) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123160269373646) (lf 7453223280784909303834) (lf 123160269373646) (lf 123160269373646)) (lf 3539291)) (node (node (lf 1368103) (lf 102263038017594) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 1130525565817438282) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726061) (lf 8191210143922015158310) (lf 15906726061) (lf 15906726061)) (lf 9329164352)))) (node (node (node (node (lf 1106053) (lf 774702707247513624) (lf 1106053) (lf 1106053)) (node (lf 1351817) (lf 1035945568885194816) (lf 1351817) (lf 1351817)) (node (lf 120410282221763) (lf 6124994647185017716744) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407344877742) (lf 93464394514474) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7526974222789667537028) (lf 8634112140179386712092) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959783715651750) (lf 1026937271729553492) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461164236816) (lf 7453367386077380771848) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 925761) (lf 1071964470836248644) (lf 925761) (lf 925761))) (node (node (lf 14295670937) (lf 1035926877187342388) (lf 14295670937) (lf 14295670937)) (node (lf 66524279136281) (lf 1130496974353940492) (lf 66524279136281) (lf 66524279136281)) (node (lf 1794139) (lf 693636810684973078) (lf 1794139) (lf 1794139)) (lf 3473717)) (node (node (lf 1286285) (lf 8634112154473037873206) (lf 1286285) (lf 1286285)) (node (lf 14161633475) (lf 1130511270018580522) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 7674755346455666966554) (lf 1876069) (lf 1876069)) (lf 3342703))) (node (node (node (lf 1089541) (lf 83570400428056) (lf 1089541) (lf 1089541)) (node (lf 129205167022243) (lf 125351842578496) (lf 129205167022243) (lf 129205167022243)) (node (lf 121510062301387) (lf 693629114103578632) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023603) (lf 909823886718713904) (lf 2023603) (lf 2023603))) (node (node (lf 1187975) (lf 900814488306450476) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 9150593986731289870426) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 1071931485487562760) (lf 6107619411) (lf 6107619411)) (node (lf 3260681) (lf 1071971067906162768) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546408279848181766) (lf 98964503134260) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 32439015923739) (lf 1130507970141470742) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853197) (lf 7453277321781414592534) (lf 14832853197) (lf 14832853197)) (lf 3211591)) (node (node (lf 15100747921) (lf 102262098100282) (lf 15100747921) (lf 15100747921)) (node (lf 125908377247941) (lf 1130534360165761072) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 7674674287159932289060) (lf 16040911015) (lf 16040911015)) (lf 83572212875288))) (node (node (node (lf 73735) (lf 8043744270026546003992) (lf 73735) (lf 73735)) (node (lf 130304007577765) (lf 954873079682203720) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 747672309632122888) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712130791) (lf 8781505964177399201848) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 8486484153190006341676) (lf 9731940489) (lf 9731940489)) (node (lf 12148170917) (lf 1053967665586847844) (lf 12148170917) (lf 12148170917)) (node (lf 186922882998340) (lf 6789149493632830849036) (lf 186922882998340) (lf 186922882998340)) (lf 3211543)) (node (node (lf 12416393367) (lf 1008906378532094006) (lf 12416393367) (lf 12416393367)) (node (lf 12685058205) (lf 1103492969715548186) (lf 12685058205) (lf 12685058205)) (node (lf 69825364451359) (lf 882787996242837526) (lf 69825364451359) (lf 69825364451359)) (lf 3424597)) (node (node (lf 8338730055520019054755) (lf 8265123232001670463546) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687948871) (lf 1130514570298343492) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407546245323) (lf 7010591501604692099110) (lf 131407546245323) (lf 131407546245323)) (lf 1053944574500093963))) (node (node (node (lf 106507) (lf 83571340345368) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 109959619412040) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 8781442887394336833544) (lf 16040714443) (lf 16040714443)) (node (lf 1941693) (lf 1071957873766629432) (lf 1941693) (lf 1941693))) (node (node (lf 1466515) (lf 6863008549512073887796) (lf 1466515) (lf 1466515)) (node (lf 135802102669463) (lf 1130494775062216712) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951382) (lf 7453340366678639755276) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211559)) (node (node (lf 85232590957989897410068490) (lf 954863185017077814) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015844192430) (lf 1130496976098770982) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332690018385) (lf 747682206444732442) (lf 53332690018385) (lf 53332690018385)) (lf 3277151)) (node (node (lf 88859811120685952352403462) (lf 1008916274136809536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101460473106039095364) (lf 1130534362313244752) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1067481769849749676) (lf 936839987327451174) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 119855828156506)))) (node (node (node (node (lf 1597573) (lf 9150395792063801491480) (lf 1597573) (lf 1597573)) (node (lf 1515657) (lf 1026940568519524416) (lf 1515657) (lf 1515657)) (node (lf 8634058124478226456770) (lf 7010438362724686807048) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1076488969238724782) (lf 8191264189316566958122) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 139275) (lf 85770363600924) (lf 139275) (lf 139275)) (node (lf 62125695672337) (lf 1053958868554301524) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912724066449) (lf 909801896486158344) (lf 114912724066449) (lf 114912724066449)) (node (lf 3195139) (lf 111056580591686) (lf 3195139) (lf 3195139))) (node (node (lf 14295670917) (lf 8043681235024925491252) (lf 14295670917) (lf 14295670917)) (node (lf 66524816023577) (lf 137998105100300) (lf 66524816023577) (lf 66524816023577)) (node (lf 1558297154224275482) (lf 6272631657866327261206) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3440955)) (node (node (lf 14832345229) (lf 9150639002936354357302) (lf 14832345229) (lf 14832345229)) (node (lf 55530236715075) (lf 1130517867088445482) (lf 55530236715075) (lf 55530236715075)) (node (lf 195719848296484) (lf 1071941381092212762) (lf 195719848296484) (lf 195719848296484)) (lf 3424627))) (node (node (node (lf 2483134469) (lf 7822320290746845429784) (lf 2483134469) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 126452293746752) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 112713566560397) (lf 8191047997842755108872) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 7674755358550294872112) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 94565516705836) (lf 1695883) (lf 1695883)) (node (lf 12148170899) (lf 1053962167089184858) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 6789077436038792790028) (lf 14295916739) (lf 14295916739)) (lf 3195149)) (node (node (lf 819738705199775878) (lf 7822257256844736544822) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015911276699) (lf 1130514567211335702) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101304989) (lf 828744799506333718) (lf 15101304989) (lf 15101304989)) (lf 3342663)) (node (node (lf 15033663632) (lf 8486403096093294919738) (lf 15033663632) (lf 15033663632)) (node (lf 8412670170696942895236) (lf 1130517868027969592) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16711999689) (lf 909817289648947236) (lf 16711999689) (lf 16711999689)) (lf 94567329153068))) (node (node (node (lf 1122439) (lf 8265123213309972791320) (lf 1122439) (lf 1122439)) (node (lf 130303739076749) (lf 963880278936961096) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 8191102041038283653128) (lf 6376005711) (lf 6376005711)) (node (lf 16577650871) (lf 8191237175415384080440) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187977) (lf 1008900882987483180) (lf 1187977) (lf 1187977)) (node (lf 9002857885867424759972) (lf 1053968765098475622) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 765688907164893196) (lf 1761367) (lf 1761367)) (lf 3326231)) (node (node (lf 1515673) (lf 100063074844726) (lf 1515673) (lf 1515673)) (node (lf 35738356244535) (lf 1130525562596212762) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658228184424395685918) (lf 999881586957139990) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3178841)) (node (node (lf 10773348923200854310916) (lf 981886981804605498) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821735768159698950) (lf 1130534361507938372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411765419) (lf 7674674288259443916838) (lf 131407411765419) (lf 131407411765419)) (lf 102263910547514))) (node (node (node (lf 1155211) (lf 810733699129049116) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 8043744298613848326220) (lf 7449468967) (lf 7449468967)) (node (lf 44535523156041) (lf 7453313342881852227592) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523735135) (lf 909831583300108350) (lf 8523735135) (lf 8523735135))) (node (node (lf 14161207443) (lf 819754095744565300) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 1130507969201946632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 909804095509413900) (lf 53332287348809) (lf 53332287348809)) (lf 3326247)) (node (node (lf 981870491076804746) (lf 963870383332311094) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105015844192430) (lf 1130507971215212582) (lf 105015844192430) (lf 105015844192430)) (node (lf 15101305041) (lf 7453277323980437848090) (lf 15101305041) (lf 15101305041)) (lf 3375461)) (node (node (lf 11879637157) (lf 109959619084352) (lf 11879637157) (lf 11879637157)) (node (lf 14027399305) (lf 5682227753418909384712) (lf 14027399305) (lf 14027399305)) (node (lf 69826572574823) (lf 909818390100131878) (lf 69826572574823) (lf 69826572574823)) (lf 126452293746699))))) (node (node (node (node (node (lf 286725) (lf 8456634379) (lf 286725) (lf 286725)) (node (lf 1515687) (lf 112158642372672) (lf 1515687) (lf 1515687)) (node (lf 58829979639883) (lf 630578719320277000) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438291535) (lf 792726997603581994) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 42334217805837) (lf 900805692213428252) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468655) (lf 112158642667596) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192781) (lf 7231979435594699227144) (lf 62128917192781) (lf 62128917192781)) (node (lf 1040497) (lf 7674755366246876266558) (lf 1040497) (lf 1040497))) (node (node (lf 12147990675) (lf 9150422829054728552500) (lf 12147990675) (lf 12147990675)) (node (lf 9076653868811560468630) (lf 137997836812296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332377) (lf 909804096448970764) (lf 53332287332377) (lf 53332287332377)) (lf 3309867)) (node (node (lf 156132597514252) (lf 981884782781349942) (lf 156132597514252) (lf 156132597514252)) (node (lf 1597507) (lf 1130517866820010022) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 7453340374375221149722) (lf 7181492323) (lf 7181492323)) (lf 3359083))) (node (node (node (lf 1204363) (lf 9150404799263056248856) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 119855223881792) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058124478159274122) (lf 675614716802023432) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 679987) (lf 7231979457584931782704) (lf 679987) (lf 679987))) (node (node (lf 253963) (lf 819749698637578284) (lf 253963) (lf 253963)) (node (lf 91882494649641645491191824) (lf 1026938371241181270) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 941365585509941392) (lf 7674755336560062316552) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293443) (lf 122052099637318) (lf 3293443) (lf 3293443))) (node (node (lf 954862087519223940) (lf 8043744285419708792884) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12416622745) (lf 1130525561656688652) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675210) (lf 7453232285785140805654) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309887)) (node (node (lf 6375596059) (lf 918836583665762362) (lf 6375596059) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 1130507971886301232) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 7453250307880231714852) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3187075))) (node (node (node (lf 13221568645) (lf 900803496814116888) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 8456634432) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 7453223270889304653832) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007269) (lf 999895880608448560) (lf 2007269) (lf 2007269))) (node (node (lf 1187857) (lf 900814491930394668) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 1053965465624068192) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 7453178237092054122508) (lf 14698569923) (lf 14698569923)) (lf 3162383)) (node (node (lf 1253401) (lf 8633913996089433210934) (lf 1253401) (lf 1253401)) (node (lf 9224227824150619963546) (lf 1130494776270176282) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690034775) (lf 8781478923887937257494) (lf 53332690034775) (lf 53332690034775)) (lf 3293515)) (node (node (lf 2886000675) (lf 8486421110491804434490) (lf 2886000675) (lf 2886000675)) (node (lf 56629748359235) (lf 138001460543550) (lf 56629748359235) (lf 56629748359235)) (node (lf 2040009) (lf 8191264186018032074788) (lf 2040009) (lf 2040009)) (lf 100064886784054))) (node (node (node (lf 9739988966106397196292) (lf 1008889887871205400) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707709974640019669132) (lf 1026930673720262728) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989319) (lf 765686709349597192) (lf 6375989319) (lf 6375989319)) (node (lf 2056411) (lf 999900278654812216) (lf 2056411) (lf 2056411))) (node (node (lf 14027202705) (lf 9150620983040286703660) (lf 14027202705) (lf 14027202705)) (node (lf 30239992635415) (lf 128651317084266) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976631447) (lf 7453277316283856453644) (lf 122609976631447) (lf 122609976631447)) (lf 3293467)) (node (node (lf 50029725442067) (lf 7822338321638029361206) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576148511) (lf 1130507971080994852) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245099727) (lf 999881586957287446) (lf 122610245099727) (lf 122610245099727)) (lf 3359067)) (node (node (lf 15369412773) (lf 1035930177333149754) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852103) (lf 138004682096710) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224444022773874507946) (lf 855775193363628070) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 136348770959424)))) (node (node (node (node (lf 548883) (lf 8043555118842196099096) (lf 548883) (lf 548883)) (node (lf 1450149) (lf 116555749425216) (lf 1450149) (lf 1450149)) (node (lf 99740291233317385855918090) (lf 8190984947447971807240) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 110621361574202983892762670) (lf 7453340383171314171946) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 81000834017453136398098442) (lf 85770363207708) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226791) (lf 963886876946251860) (lf 12819226791) (lf 12819226791)) (node (lf 101553901283135817486237712) (lf 855758701897170952) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 991329) (lf 1071961172301512766) (lf 991329) (lf 991329))) (node (node (lf 14295474329) (lf 963869282075672628) (lf 14295474329) (lf 14295474329)) (node (lf 66524279136309) (lf 1130488178260787212) (lf 66524279136309) (lf 66524279136309)) (node (lf 103971162662587912732344344) (lf 999876089399148556) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3309873)) (node (node (lf 10537361549) (lf 8486529194683838267446) (lf 10537361549) (lf 10537361549)) (node (lf 13624713411) (lf 1130500274902138922) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 936833390257684506) (lf 15772442819) (lf 15772442819)) (lf 3244399))) (node (node (node (lf 1597587) (lf 837753102030815256) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 1117015860944044096) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 6493947543058389352456) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056439) (lf 882802288686039088) (lf 2056439) (lf 2056439))) (node (node (lf 647215) (lf 8043618180232095678508) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 1053959968065929302) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 936823495189987336) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 999910174259609674) (lf 3178761) (lf 3178761))) (node (node (lf 47832447000599) (lf 1008905280094470196) (lf 47832447000599) (lf 47832447000599)) (node (lf 1531963) (lf 1130494776001740822) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 6494019608349008805910) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195205)) (node (node (lf 10537345169) (lf 1026922976333267002) (lf 10537345169) (lf 10537345169)) (node (lf 117111747289283) (lf 1130517867491098672) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 7453277329477995986980) (lf 61029808136231) (lf 61029808136231)) (lf 900803497686532120))) (node (node (node (lf 1351813) (lf 8265096191712208519192) (lf 1351813) (lf 1351813)) (node (lf 103915460059301) (lf 918844283602698312) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707800064226900869260) (lf 6272640657369000624136) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523800679) (lf 7453340390867895566392) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473609) (lf 8634040091381441675308) (lf 3288473609) (lf 3288473609)) (node (lf 169328549208114) (lf 1035953266137808996) (lf 169328549208114) (lf 169328549208114)) (node (lf 186922882998354) (lf 738667309400621068) (lf 186922882998354) (lf 186922882998354)) (lf 3293455)) (node (node (lf 48932092846089) (lf 954863182198341686) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685107373) (lf 1130507970409906202) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451415) (lf 8191210135125922136086) (lf 69825364451415) (lf 69825364451415)) (lf 3342673)) (node (node (lf 11476983971) (lf 8043744288718243676218) (lf 11476983971) (lf 11476983971)) (node (lf 47834057990211) (lf 1130525565012131902) (lf 47834057990211) (lf 47834057990211)) (node (lf 1630363545429098570) (lf 7453250308979743342630) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 981886982408585274))) (node (node (node (lf 9740205143287027277830) (lf 1035911485635477528) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3288719399) (lf 1035937873914544200) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 7453277314084833198088) (lf 14966989007) (lf 14966989007)) (node (lf 2056381) (lf 936849883469054008) (lf 2056381) (lf 2056381))) (node (node (lf 5570256915) (lf 1116987273641852972) (lf 5570256915) (lf 5570256915)) (node (lf 105015777091735) (lf 1130485978969063432) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568553951382) (lf 7674674273965792755724) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3522845)) (node (node (lf 85231410240267290920763402) (lf 918834387058524214) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96114251527134608856825886) (lf 1130517866685792292) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123160269340878) (lf 738675007189975066) (lf 123160269340878) (lf 123160269340878)) (lf 3162463)) (node (node (lf 10846928735012479320070) (lf 1116994970625966138) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 1130534361910591562) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676941) (lf 7453367402570055188518) (lf 15906676941) (lf 15906676941)) (lf 1035947767908483083)))) (node (node (node (node (lf 1138821) (lf 6715425574329711493144) (lf 1138821) (lf 1138821)) (node (lf 12416589961) (lf 117655261069376) (lf 12416589961) (lf 12416589961)) (node (lf 129206375243971) (lf 6272568599774962565128) (lf 129206375243971) (lf 129206375243971)) (node (lf 1076488969238724782) (lf 1071950177185087530) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7527046280383705464964) (lf 1035913683719208988) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 8634112170965712289876) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 7674728314962298044424) (lf 123709085573325) (lf 123709085573325)) (node (lf 794689) (lf 936856480538820676) (lf 794689) (lf 794689))) (node (node (lf 12147990661) (lf 98963563216948) (lf 12147990661) (lf 12147990661)) (node (lf 35737953542169) (lf 1130500272888872972) (lf 35737953542169) (lf 35737953542169)) (node (lf 52232909905947) (lf 7453178242589612261398) (lf 52232909905947) (lf 52232909905947)) (lf 3522869)) (node (node (lf 1548445) (lf 1035927977370370102) (lf 1548445) (lf 1548445)) (node (lf 15235375299) (lf 138000118366250) (lf 15235375299) (lf 15235375299)) (node (lf 195719848542276) (lf 909811793030365210) (lf 195719848542276) (lf 195719848542276)) (lf 3482023))) (node (node (node (lf 872488965) (lf 1116976278525181976) (lf 872488965) (lf 872488965)) (node (lf 6862972516324592599178) (lf 125352782102592) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323595) (lf 7453178234893030866952) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056419) (lf 936845484885590064) (lf 2056419) (lf 2056419))) (node (node (lf 1433745) (lf 918828887084367916) (lf 1433745) (lf 1433745)) (node (lf 12282405043) (lf 8634112174264247173210) (lf 12282405043) (lf 12282405043)) (node (lf 5839151171) (lf 6051207673089068548108) (lf 5839151171) (lf 5839151171)) (lf 3293449)) (node (node (lf 84023517546408279781031942) (lf 1116991672091082804) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814629418) (lf 1130511268676403222) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853149) (lf 792716003695263766) (lf 14832853149) (lf 14832853149)) (lf 3227975)) (node (node (lf 10470228112) (lf 1116994970222854202) (lf 10470228112) (lf 10470228112)) (node (lf 8412670172896167502018) (lf 1130507972423172152) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846502) (lf 828752497295687716) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 837764092583575559))) (node (node (node (lf 188423) (lf 8265105198911463276568) (lf 188423) (lf 188423)) (node (lf 103915728511117) (lf 9150539933640156676168) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 7453232278088559411208) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 882806686732550200) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187981) (lf 9150566939844758159404) (lf 1187981) (lf 1187981)) (node (lf 12685090997) (lf 125352782200932) (lf 12685090997) (lf 12685090997)) (node (lf 14832804051) (lf 7453232280287582666764) (lf 14832804051) (lf 14832804051)) (lf 3227927)) (node (node (lf 10268893321) (lf 1026920777310011446) (lf 10268893321) (lf 10268893321)) (node (lf 12684992669) (lf 1130514567479771162) (lf 12684992669) (lf 12684992669)) (node (lf 69825364418639) (lf 909809593067552790) (lf 69825364418639) (lf 69825364418639)) (lf 3473749)) (node (node (lf 1351717) (lf 8486484160886587736122) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 1130517868833275972) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407546245291) (lf 7231952430489609371686) (lf 131407546245291) (lf 131407546245291)) (lf 1053944576715079738))) (node (node (node (lf 221195) (lf 1116976278928293912) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 1117002667207360584) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 7010591485112017682440) (lf 16040845519) (lf 16040845519)) (node (lf 1810621) (lf 882809985267433534) (lf 1810621) (lf 1810621))) (node (node (lf 1728659) (lf 819754092523339828) (lf 1728659) (lf 1728659)) (node (lf 105015642841239) (lf 1130496974085505032) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348821) (lf 855760900920426508) (lf 53332287348821) (lf 53332287348821)) (lf 3227943)) (node (node (lf 102814874558611) (lf 8043744286519220420662) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819316918) (lf 1130500274633703462) (lf 12819316918) (lf 12819316918)) (node (lf 6510338129) (lf 7453250302382673575962) (lf 6510338129) (lf 6510338129)) (lf 3293535)) (node (node (lf 11745419427) (lf 1026930672914726976) (lf 11745419427) (lf 11745419427)) (node (lf 14027399365) (lf 138003608223832) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 91265371258918) (lf 1957999) (lf 1957999)) (lf 119856096591962)))) (node (node (node (node (lf 1138823) (lf 6863008534118911098904) (lf 1138823) (lf 1138823)) (node (lf 828759099600830600) (lf 1035947767908483136) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8043708269824413548682) (lf 7231799291609604079624) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211025) (lf 8781559999676346351658) (lf 7584211025) (lf 7584211025))) (node (node (lf 139271) (lf 1116978477951549468) (lf 139271) (lf 139271)) (node (lf 62126769446929) (lf 1053958869493825620) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085556881) (lf 936823494653034504) (lf 123709085556881) (lf 123709085556881)) (node (lf 3219847) (lf 999910174259494982) (lf 3219847) (lf 3219847))) (node (node (lf 810733705035399300) (lf 900818889037381684) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 11511308765289750364184) (lf 1103492968776024076) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1558297154224209946) (lf 6493992586751244533782) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3506491)) (node (node (lf 12684861581) (lf 1053942376819408950) (lf 12684861581) (lf 12684861581)) (node (lf 46734412161093) (lf 138000118513706) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789637) (lf 6789149506826970382372) (lf 15369789637) (lf 15369789637)) (lf 3473779))) (node (node (node (lf 4630618117) (lf 7896107267041817853976) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 128650377510976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130306155323589) (lf 6272631650169745866760) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859763) (lf 909823887658270768) (lf 1859763) (lf 1859763))) (node (node (lf 1433735) (lf 1116987273641459756) (lf 1433735) (lf 1433735)) (node (lf 12550856883) (lf 1053962168028708954) (lf 12550856883) (lf 12550856883)) (node (lf 14295916691) (lf 675616914617319436) (lf 14295916691) (lf 14295916691)) (lf 3244301)) (node (node (lf 963853893275631750) (lf 7896044233139708969014) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911211163) (lf 1130517865746268182) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832804045) (lf 7453313350578433622038) (lf 14832804045) (lf 14832804045)) (lf 3408201)) (node (node (lf 15033630864) (lf 8633977048683239768122) (lf 15033630864) (lf 15033630864)) (node (lf 8412670172895966150788) (lf 138001058037816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2040039) (lf 936838887815823396) (lf 2040039) (lf 2040039)) (lf 98965107228724))) (node (node (node (lf 1237127) (lf 9150566928849641881624) (lf 1237127) (lf 1237127)) (node (lf 6936768500368374268044) (lf 9150548940839411433544) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747535) (lf 8781397851398063046664) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 8781532985775163473976) (lf 2039929) (lf 2039929))) (node (node (lf 11879456905) (lf 1026915280557473836) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 1117019159479058534) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 7453250294686092181516) (lf 52232775721031) (lf 52232775721031)) (lf 3162395)) (node (node (lf 12416393353) (lf 1116992771199598646) (lf 12416393353) (lf 12416393353)) (node (lf 35738356244511) (lf 1130534358689366042) (lf 35738356244511) (lf 35738356244511)) (node (lf 105785658223678075989245982) (lf 7674755344256643710998) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211609)) (node (node (lf 12148056227) (lf 9150593969139103825978) (lf 12148056227) (lf 12148056227)) (node (lf 1646665) (lf 138002265882694) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234498250) (lf 828753596807315494) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 128649974513675))) (node (node (node (lf 1269899) (lf 9150395794262824747036) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 981896877409255500) (lf 7449600047) (lf 7449600047)) (node (lf 62127843434569) (lf 7674674271766769500168) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735103) (lf 936853181466984510) (lf 8523735103) (lf 8523735103))) (node (node (lf 12013756563) (lf 9150404814656219037748) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 1130511267736879112) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348761) (lf 936825693676290060) (lf 53332287348761) (lf 53332287348761)) (lf 3162411)) (node (node (lf 981886983818403978) (lf 963870384271835190) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 35738356228145) (lf 1130511269750145062) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709958095056) (lf 792718202718519322) (lf 123709958095056) (lf 123709958095056)) (lf 3457381)) (node (node (lf 12416508069) (lf 954875276826345536) (lf 12416508069) (lf 12416508069)) (node (lf 114362699776136) (lf 6051162634893771505672) (lf 114362699776136) (lf 114362699776136)) (node (lf 69826572574799) (lf 8191264187117543702566) (lf 69826572574799) (lf 69826572574799)) (lf 128651317035019))))) (node (node (node (node (node (lf 548869) (lf 702645109048705048) (lf 548869) (lf 548869)) (node (lf 1368201) (lf 963886874261880896) (lf 1368201) (lf 1368201)) (node (lf 58829979607107) (lf 7453115184498247565320) (lf 58829979607107) (lf 58829979607107)) (node (lf 110620845065368920025317422) (lf 7453277332776530870314) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 80999653353768227677749252) (lf 954848888547180572) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 1117004866230616140) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 855758700689211400) (lf 62128917192777) (lf 62128917192777)) (node (lf 1040481) (lf 909831584239665214) (lf 1040481) (lf 1040481))) (node (node (lf 14295474323) (lf 837768495193604148) (lf 14295474323) (lf 14295474323)) (node (lf 1515577) (lf 1130525561388253192) (lf 1515577) (lf 1515577)) (node (lf 48933972287513) (lf 8191264172823892541452) (lf 48933972287513) (lf 48933972287513)) (lf 3178801)) (node (node (lf 19059154956) (lf 8412724203990356328502) (lf 19059154956) (lf 19059154956)) (node (lf 4765294659) (lf 137999850078246) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 855768597501820954) (lf 15772459235) (lf 15772459235)) (lf 3441003))) (node (node (node (lf 1335435) (lf 819738703521300504) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 1026943867054456896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 8191029983444245594120) (lf 1679437) (lf 1679437)) (node (lf 1666396739890462770) (lf 7453340386469849055280) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 253959) (lf 837764092986343468) (lf 253959) (lf 253959)) (node (lf 11216124835161333678096) (lf 8634112172065223917654) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1008921229322190992) (lf 909801897425715208) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3318163) (lf 130849266401350) (lf 3318163) (lf 3318163))) (node (node (lf 954862087519273092) (lf 963869283820683316) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16711622837) (lf 1130534357749841932) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 7674593214670058078230) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3350935)) (node (node (lf 4228112407) (lf 954865381221597242) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 1130511270421233712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 765702102512386084) (lf 1892455) (lf 1892455)) (lf 3219847))) (node (node (node (lf 1155205) (lf 8265060162915189489688) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 136347898544192) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 7674584199774221926408) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007253) (lf 1071953475720118320) (lf 2007253) (lf 2007253))) (node (node (lf 1140957193) (lf 8043699245025388494892) (lf 1140957193) (lf 1140957193)) (node (lf 6863008549520194945170) (lf 123153758945376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8043744303020015894674) (lf 693631314334793740) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211535)) (node (node (lf 31337759301641) (lf 837769593765707830) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224218816401005428890) (lf 1130496975293464602) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701915) (lf 855766397270605846) (lf 69825498701915) (lf 69825498701915)) (lf 3178833)) (node (node (lf 11476967587) (lf 8633995063081749282874) (lf 11476967587) (lf 11476967587)) (node (lf 47834058006599) (lf 1130514569895690302) (lf 47834058006599) (lf 47834058006599)) (node (lf 136354878750920) (lf 936838888352776228) (lf 136354878750920) (lf 136354878750920)) (lf 1116992772475125814))) (node (node (node (lf 79791760533807327459983364) (lf 1026904285441196056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709976289488437388) (lf 1026930674659786824) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 7010555456314998652936) (lf 7449731143) (lf 7449731143)) (node (lf 2056379) (lf 1071957873766481976) (lf 2056379) (lf 2056379))) (node (node (lf 1204243) (lf 1035922480751755308) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 1117021358905032810) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 792710506137124876) (lf 135804653068439) (lf 135804653068439)) (lf 3375389)) (node (node (lf 50031738724379) (lf 7896125297933001785398) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705591) (lf 1130511269615927332) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926708973774) (lf 1071939182068957206) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3440987)) (node (node (lf 125906229436549) (lf 1053944574903140410) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 1130517869235929162) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726117) (lf 7453340380972290916390) (lf 15906726117) (lf 15906726117)) (lf 9060728896)))) (node (node (node (node (lf 548899) (lf 774702706307989528) (lf 548899) (lf 548899)) (node (lf 12416491657) (lf 1117009263874179136) (lf 12416491657) (lf 12416491657)) (node (lf 99740291233317385788735498) (lf 5682272789415183171592) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994799) (lf 8781505956480817807402) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 112711552966797) (lf 7896107269240841109532) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 9150593983432754987092) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298487312) (lf 8781505937789120135176) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 991297) (lf 936856480001867844) (lf 991297) (lf 991297))) (node (node (lf 12147957893) (lf 981883680853590068) (lf 12147957893) (lf 12147957893)) (node (lf 35737953558553) (lf 1130493675819008012) (lf 35737953558553) (lf 35737953558553)) (node (lf 103972048137830297584173080) (lf 1071933684510818316) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 3375413)) (node (node (lf 12684861595) (lf 1026920778115612726) (lf 12684861595) (lf 12684861595)) (node (lf 14161584323) (lf 1130504672948715562) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 84668301492250) (lf 15772442787) (lf 15772442787)) (lf 3285391))) (node (node (node (lf 1597603) (lf 900803493190172696) (lf 1597603) (lf 1597603)) (node (lf 129205167038635) (lf 123153758814272) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 6789095448238279049224) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 7453367408067613327408) (lf 2023651) (lf 2023651))) (node (node (lf 81605370723245044590002182) (lf 8633913990591875072044) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 1053959969005453398) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 8781587002582412951560) (lf 5839167571) (lf 5839167571)) (node (lf 3211529) (lf 1071967769371279434) (lf 3211529) (lf 3211529))) (node (node (lf 84022336846697872777953286) (lf 8486529193584326639668) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576115739) (lf 1130496975025029142) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305051) (lf 7453250300183650320406) (lf 15101305051) (lf 15101305051)) (lf 3342661)) (node (node (lf 15100780697) (lf 1035930175722225722) (lf 15100780697) (lf 15100780697)) (node (lf 125908377182403) (lf 138000521166896) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219142) (lf 792723700276658212) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 83572212760600))) (node (node (node (lf 1613957) (lf 9150539907251877609496) (lf 1613957) (lf 1613957)) (node (lf 95119232770189) (lf 7896161336625625464904) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 6494001586253917896712) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986798679) (lf 855785090176237624) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957257) (lf 963864885774172204) (lf 5435957257) (lf 5435957257)) (node (lf 169328549208100) (lf 1035953267077333092) (lf 169328549208100) (lf 169328549208100)) (node (lf 1531272257522516036) (lf 7453223273088327909388) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3326223)) (node (node (lf 1253527) (lf 963870381587300406) (lf 1253527) (lf 1253527)) (node (lf 12685107357) (lf 1130511268944838682) (lf 12685107357) (lf 12685107357)) (node (lf 52232909938719) (lf 8781505945485701529622) (lf 52232909938719) (lf 52232909938719)) (lf 3375445)) (node (node (lf 12013887651) (lf 963872582355566650) (lf 12013887651) (lf 12013887651)) (node (lf 56630151012419) (lf 1130534361105285182) (lf 56630151012419) (lf 56630151012419)) (node (lf 1630363545429098538) (lf 6789194543922755797030) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 981886982677020730))) (node (node (node (lf 13490135177) (lf 9150638986443679940632) (lf 13490135177) (lf 13490135177)) (node (lf 4228259887) (lf 1053952271484534856) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 7674638242969750470664) (lf 16040730831) (lf 16040730831)) (node (lf 2007229) (lf 8781587028970692018232) (lf 2007229) (lf 2007229))) (node (node (lf 1237139) (lf 94566456623148) (lf 1237139) (lf 1237139)) (node (lf 135802505339063) (lf 1130488177992351752) (lf 135802505339063) (lf 135802505339063)) (node (lf 135254360342678) (lf 828739303156154380) (lf 135254360342678) (lf 135254360342678)) (lf 3195173)) (node (node (lf 85232590831888008332066826) (lf 918834387998048310) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96114251522628260181950494) (lf 1130525563267301412) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610177982670) (lf 6789149501329412243482) (lf 122610177982670) (lf 122610177982670)) (lf 3211615)) (node (node (lf 10847144907794593103878) (lf 954873077803057216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166948361) (lf 138002668650576) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 882796792335859750) (lf 15906676909) (lf 15906676909)) (lf 119856096477274)))) (node (node (node (node (lf 1204357) (lf 810731500105793560) (lf 1204357) (lf 1204357)) (node (lf 1515697) (lf 117656200593472) (lf 1515697) (lf 1515697)) (node (lf 129207314784459) (lf 6493929528659879837704) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407344681134) (lf 7674755355251759988778) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 7527046286980976582794) (lf 1035913684658733084) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416605713) (lf 1035944470044786772) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085573321) (lf 882780299661443080) (lf 123709085573321) (lf 123709085573321)) (node (lf 3162371) (lf 999906875724726340) (lf 3162371) (lf 3162371))) (node (node (lf 14295474309) (lf 1116991671687970868) (lf 14295474309) (lf 14295474309)) (node (lf 66524816023605) (lf 1130507969470382092) (lf 66524816023605) (lf 66524816023605)) (node (lf 52232909840411) (lf 693636811892932630) (lf 52232909840411) (lf 52232909840411)) (lf 3227961)) (node (node (lf 1810589) (lf 1035927978309894198) (lf 1810589) (lf 1810589)) (node (lf 1017928978064244931) (lf 1103492970789290026) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 195719848542244) (lf 936833390794637338) (lf 195719848542244) (lf 195719848542244)) (lf 3359091))) (node (node (node (lf 2483101701) (lf 83571339952152) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 1053968763756265536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082829) (lf 7674539163777948139528) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056403) (lf 96762929397808) (lf 2056403) (lf 2056403))) (node (node (lf 1695889) (lf 981879282807078956) (lf 1695889) (lf 1695889)) (node (lf 12550840499) (lf 1035947768579670106) (lf 12550840499) (lf 12550840499)) (node (lf 14430150867) (lf 6272568601973985820684) (lf 14430150867) (lf 14430150867)) (lf 3326217)) (node (node (lf 118209782161559) (lf 837769590544482358) (lf 118209782161559) (lf 118209782161559)) (node (lf 1414164371814629402) (lf 137998776188950) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305045) (lf 8191147084731138834454) (lf 15101305045) (lf 15101305045)) (lf 3260743)) (node (node (lf 123155772539024) (lf 102263037624378) (lf 123155772539024) (lf 123155772539024)) (node (lf 7822338331541218279556) (lf 1103492971728814136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711999717) (lf 7453340379872779288612) (lf 16711999717) (lf 16711999717)) (lf 1053936880133685292))) (node (node (node (lf 319495) (lf 9150548914451132366872) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 954873080621727816) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 7674593206973476683784) (lf 5436465227) (lf 5436465227)) (node (lf 16712130743) (lf 7674728341350577111096) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456909) (lf 981879285223211052) (lf 11879456909) (lf 11879456909)) (node (lf 12416622757) (lf 1053968764158951526) (lf 12416622757) (lf 12416622757)) (node (lf 14295916741) (lf 747674509863337996) (lf 14295916741) (lf 14295916741)) (lf 3277079)) (node (node (lf 12416393367) (lf 1035927976698970166) (lf 12416393367) (lf 12416393367)) (node (lf 851282596235411612) (lf 1130517866014703642) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 105784551419033653416149022) (lf 936831191234428950) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490133)) (node (node (lf 55528894341157) (lf 8634058113476532584506) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 138001863344196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307900137643) (lf 828753595599355942) (lf 130307900137643) (lf 130307900137643)) (lf 102262098051079))) (node (node (node (lf 352267) (lf 774704906270769180) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 8486457149184428113996) (lf 7449468971) (lf 7449468971)) (node (lf 1071978771065200842) (lf 7231952413996934955016) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1126034063100707004) (lf 7674728344649111994430) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 10403111059) (lf 8043600170231632674868) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 1130500272620437512) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603593) (lf 8781505939988143390732) (lf 48934106603593) (lf 48934106603593)) (lf 3260711)) (node (node (lf 120409073885339) (lf 8265105215404137693238) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819316910) (lf 1103483074916057126) (lf 12819316910) (lf 12819316910)) (node (lf 123710025212113) (lf 7010555466210603302938) (lf 123710025212113) (lf 123710025212113)) (lf 3318163)) (node (node (lf 12282355879) (lf 109958679560256) (lf 12282355879) (lf 12282355879)) (node (lf 114912455598217) (lf 138004682096728) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856929895) (lf 999890383050162214) (lf 62129856929895) (lf 62129856929895)) (lf 1053968763756265483)))) (node (node (node (node (lf 1204359) (lf 819738699360550936) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1053962166686400576) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 675614715594063880) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584210993) (lf 7453313364872084783152) (lf 7584210993) (lf 7584210993))) (node (node (lf 253969) (lf 6863008545114027376684) (lf 253969) (lf 253969)) (node (lf 11215908654132681342992) (lf 116556689178708) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085524113) (lf 74772696842248) (lf 123709085524113) (lf 123709085524113)) (node (lf 3227907) (lf 1071967769371164742) (lf 3227907) (lf 3227907))) (node (node (lf 954848893111255172) (lf 900818889976905780) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12416639129) (lf 1130514566540247052) (lf 12416639129) (lf 12416639129)) (node (lf 1558295504352788506) (lf 7453223278585886048278) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211583)) (node (node (lf 14832345229) (lf 100064014762038) (lf 14832345229) (lf 14832345229)) (node (lf 55530505183301) (lf 1130525563669954602) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676933) (lf 7453232293481722200100) (lf 15906676933) (lf 15906676933)) (lf 3506547))) (node (node (node (lf 9463472261) (lf 8265042148516679974936) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 1117021358502264896) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 6493992579054663139336) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 8191264192615101841456) (lf 1728691) (lf 1728691))) (node (node (lf 1695879) (lf 94566456229932) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 1117012562409291866) (lf 12282388643) (lf 12282388643)) (node (lf 14698602707) (lf 7453160222693544607756) (lf 14698602707) (lf 14698602707)) (lf 3260685)) (node (node (lf 7896026202252887867526) (lf 8043618185729653817398) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010609527555859234970) (lf 1130525562327777302) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832803997) (lf 7674674279463350894614) (lf 14832803997) (lf 14832803997)) (lf 3162443)) (node (node (lf 1335331) (lf 900822188511789114) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167501956) (lf 1130525564609478712) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892553) (lf 90165859631140) (lf 1892553) (lf 1892553)) (lf 98964502642699))) (node (node (node (lf 1368199) (lf 981868290106933272) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486564) (lf 963880279876485192) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302214727) (lf 6494019600652427411464) (lf 5302214727) (lf 5302214727)) (node (lf 16712130745) (lf 909828284765225016) (lf 16712130745) (lf 16712130745))) (node (node (lf 14026940553) (lf 1026915281496997932) (lf 14026940553) (lf 14026940553)) (node (lf 34638441930791) (lf 126452293828710) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775720983) (lf 765688908372852748) (lf 52232775720983) (lf 52232775720983)) (lf 3195163)) (node (node (lf 12416393353) (lf 100064014368822) (lf 12416393353) (lf 12416393353)) (node (lf 69823350956091) (lf 1130494776941264932) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195735) (lf 909809594007109654) (lf 123710025195735) (lf 123710025195735)) (lf 3227993)) (node (node (lf 125906229436579) (lf 1026922978078392378) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453701) (lf 138002668585030) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444023324234498218) (lf 8191183122324250886182) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 128652189450304))) (node (node (node (lf 1400971) (lf 819740898383806492) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 9150593979034708475980) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395977) (lf 828737104132898824) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523604031) (lf 104459510792254) (lf 8523604031) (lf 8523604031))) (node (node (lf 14161240211) (lf 819754096684089396) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 137997836664840) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882121) (lf 76971720097804) (lf 66526426882121) (lf 66526426882121)) (lf 3195179)) (node (node (lf 981886983751221386) (lf 8634058111277509328950) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4362592313) (lf 137999849930790) (lf 4362592313) (lf 4362592313)) (node (lf 6913040483) (lf 828746998529589274) (lf 6913040483) (lf 6913040483)) (lf 3506533)) (node (node (lf 1368229) (lf 1035940071326974016) (lf 1368229) (lf 1368229)) (node (lf 1663051) (lf 6272523563778688778248) (lf 1663051) (lf 1663051)) (node (lf 69826438324327) (lf 936839987864404006) (lf 69826438324327) (lf 69826438324327)) (lf 128652189614186))))))
set_option maxRecDepth 524288 in
private def p30827 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c3648739015e06945d88ec11ef62eb27c3c6670cc601d403b8b49171a3c4c1448f85805608f27c0cf8304f6015c05786c90d421bd47a08f7d80ae199c33181ed014e06fc5c6828904793d063338f409eaf23747ab4f798cce0dd47ac80a51efa2eb45ba8f370d562e340e2827b00ae0b740f686f50d421b2458a80731f0618e43168f79015e031c57b8f8104360c027c1c46717513e0658a80730cca3b045d88469015e031c57b81550cca3b0402e86370c5a03bc7a34f7f88d211ac5d58ba90b960e2c28b840e9ef319947bc8f23169206947608bb09efb2dd479b86ab171a071413d805705ba07b437a86a10d922c5403980cb08ba02bc7bc8f23169206947be8bb09e4701f47914f7d80e6117437c86a70e721bcc34e87411ef611c45d58ba90b9610ac1c5840a9ef7117402b86650ade136c5d78ba907ca16b41ec4f799eae3dde0788f1291d3198c47188e90bfe23ba7bac055006a031c0a38f1a9ec703a47b14f7380ca000c09742a581a211741524f71810e0a7c7b7c6bb1edb1e9c3844f6b810211ac0614f639ec602ba7b4c7a10da93d9e36a8f658f421b227b1c6cb1dca04ba152c0af0c421b34152870d8d4e1c327b0c1a1034a2cfa7afc00707ad3d7603a8077168d3d6e06880cd16053d6614688da9ea73d4c7aa82411eaf2d240d08b309eab2d1c0d08b2e9ea72cac0d08b429e2f01ec0c98f169ea31e943684f1b80ca02bc78d86ac9e9f1e3c3714b6796ce2bc41f18b689e9b199c33181cd04793d2e14483769e930a2446d4f4789d204f27a2c26d00ae199c05786c90d420dd437a82dd03d93d0e0538f4185ba0dd23dcc7b90de13c663328f191e422fcc7888f249e6b068409740a5814a3cf433386390c5a053c1bb815b051a0c02052c0a51e6a3cfe0c981b491bb062c46e4f3d8cce0dd279dc7a50de1029605288f11e6d3ce63d386de9e6f19b433486670cc6098c133807f05123cba79ac6671e6702d41bb4f3184ce3cbe0e3823c9e5b115c3cd4ecb884e199421d843717ca2f6c5f9805908b20e1c1ef8f2717f211c42b5856f0ae2136c7654f298f4a1cc2793c45900b2069405786c50d921a6435087470e6a122c2a283d49e2b1b7c76fc7a70d8d23c633388ed85060dda33cc0af0cf21b3246ec6670cca05f603e817c814b029446dc66706ed2336077813a814b02d405c86ab174202941418bb304822dc41218b270092064c04848778dae1e3c37b4813825e01943ddc6d10f731e9435640a58cca029446b8689116d029605286670c5a18a41ba8377117e030446682ed17821ee4468813710260c6c33088f08f73199c45887bb1e462d740b388770f72199433184db0ade2fe42a2851711b62fb40d78425005a04f2466c667014a0ddc14688bf06ea18e4316830106421a3c47848ab8f561e5a355c6670cc601fc7934333886e1082052c0a50cce0dd41bb82dd05ee09a4141828917162ecc5d08057038a07b437886990e0e1a2434282a0814b0294333866516820ccc5fc837701820a242b78ba109b61aac07380e91e291e6e7608bf28f0f020476f43339682029433386650a9a0ccc28b8b5d00fa05fc79480e717421aae02a866706ea0ddc16e8269051a04d45c586d9038a19e60f6849f8d4e1be2199c54d0a8623b446e86670cca198c31b862d17da020479484f3174222ac46685810b9a1e1c355879b06662d740bf802d084a03041bb43338a2a0ccc33c849e9e571be405786a70d993c8e33386651e453ca633386631e4f0a2411c4f259d822fe2052c667014a0dda406c66705da0dd2053c1c503d9029605480a7014a027c333866501720304146828305123c945c58bb317422fe40e2856f06ea0b740f686f10de61a6434e87070dfe0a7c112880d16ba2356078817e901b19943168629034205a45a082ed026e2f04330880d06362352792c6670cca06a40d28b4116ba3c8e07b817e9e430a7c78fc0af1e3b1c1c78dc7a50d893c66068829f0e0e1a6436280af08b22f9278bc04701213c462328be491db170478888ed1e221a144784f1596ba3c4e333866500fa05fa788c6830d1623ba787c6671e1b0a441bb4f0b8c8e0ec429e84d89e13191c3304f07826e0c02782c1670305237e0e580308f471ba43a9c7a30ea5237646f868511b93c0e3b487790e391d3e3a78f018f561d9277fc6e90e231e8c3884efd805600b42c844ab850e08da250c4a1016e12aa77dc4f71df312bc2654ef7802e00b41db4ef586860d1c03f81c7051208da779c2d301e60472778c14f1ddf03bc08e4eed85461bc4775c7a50e0d0d1e33383469dd3016c06d815900e13b9e39b8ee58f1e1b5a771c34b056e0b6a770c0bb017e00c20e5c1c90396190276fc47108493b7606d815503693b6e23a80c29db3144c7608ec28edb1e943b64ed7829e03bc08f4ed58a72114a45ec8bd069a26d2769c5791da311b42544ecf8cc6199c4f44ecd81c20aaa765c3d509163b263988ec78f4a1d1a278c2850c3113ae278863109d53b162bd86768aef15dc33b4ec39602145c58341e781020e340f34ec18af211b42b5462b80b6037c1fb807083cf10c4235841c83bf1304261863f0c560b6c0f381df00613afe2a083550ced3af62a086769d77073411a4eb98c6e18ac2f88eb78a7219da24fc5810c4d125e24b849f018512f625d84bd00613ad60e6828703f1) (ReplayFast.packedGroup 6 0x2745a281c51eae1bc437986990d3a1c1c37f82270b962d541998b5701a218847c9409d8cda19a4127821f0d4e097c27f80771eb23e3431686350b6a029404d82710cca0274465880d11a618847cb8b8517be07147ab846704261bcc7ad869d1e8a1bfc0b4822711cb17e455c48d380f619943318895011e108406088da901b01dc333866517ce3e945c180d10c4207147a28ab702d2278a04ec66d0cd2093c10f86a704be13fc03b809d1eb23e3431686350b6a029404d827101b20ccc7d288cb170607147ab86f30d3a1bfc113822511a63de440648d38cca17e455c821302d22c040668f449197198c2e5861f15ad20365c18b011eae033477646a79eb218b431a85b50d4e029227fc09d01360294332880d09fe1174234846717be23067608be2901b017433286370c5a031406880cd01922c845758ec102aa01c400b8f4689ff199c7998f37049e02747ac862d0c6a16d4791809b014a13fc7c786a704862c6c59083e71ef22baa353c66311c2239c2fc88e889ff20347c68f2304e2199431b862d0c523b04353824311a6239c460866109d22394465854d09fe2fd2353c07716222c345928fa11ead093e7ac8f8d014a026c13886a7049e2dcc5ca8af508ce03347d18b1310d6238a7d4c6c50f4a1ae27d1cfa90d4e3d641278af5172a01ec7d183e707c62e6c5c980d9087e012c04a4fa98d4e3d641278af5172a3cdc7d1886b87d22e72127c6670cc601fc1448239049e3cda353c09d00ba199c33186a700fe0a2411c823d1e6e0064069886a8d4f027435380df1ef13e9e03d803f01213e5e333866313ca17e44f048958cce199455b89e302ce22527bcc05d008221ae0aa80708d4f02945ca809d1eb218b431a85b501362e6c3108a6b07ca2e7204ecf591f1a18b431a85b5014a026c13883dd013a3cdc35586a716262dcc5ca80c908ce238c57a83fb1736188443548e3806a3d7c03481ef0d5a003c34c873107ad1a9e791809d1e6e0f747ac862d0c6a16d4052809b04e2198c3538f791f2e3e9c12188e111ce17e44714fa79f1a2c4458d8aeb1eae119c7af4f798cca03340648aeb1d823de2353cf8f01a20324590409d87ba3d6431686350b6a3c8c04d80a5013a093c7ae8fa30d4e3d6c7c746a78d4e0cce23583328d4f09c433286631f4a1a9c0668aef16023b642e58ab49f4b118c2338bdc8d4f3e3433386650cc61a9c5bf8b5117ba3d5c2e586f513c22ad47c8c6a102d23e72353cfa51eae1be47af86a716021ce47c84fa58cce19943318b451706172c1c589e1156a0f5c0b486a98e7602bc35486ce9ebf1bc437c86990d4e1ab439c8f5e9f473d64127807b1f1a18b431a85b51e46029404d827116e62e5457a8467019a3e6c06c8fa301820ccc5cc838b07ae1cc439c86990d4e1ab437c8069000a07ba7d1cf23168e3d7402e866706f6030c16e846d03e22e7c7d0c6f5034a3e7e3508f9d8d9202ba127c07b0cce198c144823906f6093c176821c9f373d6c13886670cca3d745a38b9517362bd42338621156e278c0b48f7b815e1b1436486990d421ab439a8f5f9ebe01a204ec07b1eb218b431a85b51e46029404d80d300de02747cb83fb1ef621aa7ccc7a10e692ef6127823890d701bc435866d0cd618e431b86290436084c1fc85c505b6136456e8931152e0c642848bbc9ef70f747c6805d04e2199c33186370c5a18845ef8b9b08ce0a247bd823d09d200ac09e4f9787ba0fec7c74f958df21ddc39c4f8f80ee3e3431686350b6a09c43518f8f1eae1bc437a86990d421c1c3648f930c422f7c5ab8bf108ce06940574f938cce198c56b89e304460a8a7c7c07704e2199c3318b85168a2e2422e8621034a2b5c4f180af04461b3438682a29f1b015c02c8b7e8d4701dc13886670cca198c351845d0c422b5c55b89e304460a8c38386990d8a1bc40578f5702d22d12351c665170a2f7c7ab84671f1d0276069807b07ba3d64052809b04e2199404e80a301a21a8c7c683fb170a2f7c7ab8f8f8df21a9c39c83d707b20e2c26d8be708e215ba7c6c6651d823dee02e866717362e145ef828906f6030c16e847103e22f9c37c838b0d4e1ce41eb46a381a2027403d82710cce198c7bc8f7b0d460fec5cd8b8505123e2e0f78f83837e08f27bcc0d11ef23dee1fd8bf09ef3034404e82710d463d5c1fd8b849eaf07140f746a381a2028c04e86f90d4e1ce435183fb17bd1a8e1ee83d707b20e1c26e8bef07ee2f5a04dcf59014a2dd402b827b1f063de47ab80c50d4601747a48b8d038a026c01f8f8f175a055403883dd1ef62ec47c581ef0df21a9c39c8ba907b213745d74f7b84f6015c7bd87390d4e1be47c64f7b9f06015c7bd847117522eac2d68f9187160f5a7c7c03f00ba05547bfc3fb00e1026e5ba8f49171a07147918b49018a026c13d80570cca2bdc0678bad101a3b0410e8bb100923dfc34e86f31f193dfe03d8f830dfe1d047bf83331756172c28b8227081a08fc7a0c42701290cce03d86650cc60cca351cf57018a027c7bc80a51eb22dd413d805716623d245c681c511ba3d045a481ed01d21bdc35186d7025e3e260a28f3e9f0f088c4f14f818716138c1ed4f579ef201ec7ac8b75014a3e1c7a48b8d11b603047c48f571f013e260e2827b00ae3e247c6c1ef1f1716b45d44f899e462d247c1827b00ae199437a86f90d42)) (q (ReplayFast.packedGroup 6 0x29433386650cc6026c138809d0c0208845c18b2d1e6e020402a8b7f08ce3d245b9807706ea0b7446d80c1084a00b47898b45034203a405786c90d421b5409a84db09c615bc5c44221813a3d6433386390c5a088456b46ab81a202ba110c21104411a763d587188443086c30080a5013609c47ac86350c5a16d41108b6b16d22bc43c684670b5a1a745b6862107ce2b7c53585c50d062b7234ecaf116d2015c332833303ce2c3c5b388e28443029404d860100ae09c47ac81c104422c0414d8fa517ba03340f78f5f0d330fa45f44221814a026c04e86010d3a3d6431686350b6a088434c85ad0bee19b433488db0512097c5ca824111d11a6604d878d03823d6431686350b6a015c052827103de1bc434c86ad0d562bfc01b806502922f823c6c0cd01923d6c1998aea8d57029423386f10d321c1c35c80810136199433187f70d560ccc23581e715d6108457e8073048e00f43c646ab814a026c1388b030c420a8c7c9823f0d562bd23fbc6f10d321ae404086650cc600dc7af83e707c61fdc5ea88db071a030421247f781021994331833308d6079c58c842100e6091c3c6c42701151a7602b82710cca2cec5958aed166e070406684670b5a07bc7af83e707c62cf40f38b348443180404e80a5013609c47ac86670c7218b41ba83010f1a08845968211166e2cac2d68241101908867ac809b013a18043c6821f00ee18b431c866706ea0c0416e80a50cda19a433286630c6a01543fb80810b6a1a7410888db04be2d7c0608241084a238401682211e262d1234ecf590c5a029404d86010cce0dd416e8639013a0c043c68055043e01dc13881c5014e1bcc34e86ff044e0904121821b04222c3c5b48af111ba119c0668f531e811fde03b82711706071405386f30d3a1bfc113824104222daa3c6cf911e8a0154333837505ba029413886650cc618d431680810b6a236c0608289084a2dcc5ca802d08ce16b47898a370fee07c47aa86f50d421b243c680af053a181a7a2cf4917313bb633286630102108458d843717bd180677686011e8a071405285cb1f0e015c03c809b04e2199c331837505ba0c8405386f30d3a1bfc11382971f1f28fc3418a409ddb02947a285cb1f1e3e1c300846300f2026c1388f4103423bb4120824304222d0c46e8b0e9ddb071402b8eec9e83015c13886671e813d16052809b013a01e423186011f0e3e847a286ab018a034406680c917362bd4589805b02be00fc038807b012a3e8e24c81bc9e8b1aac7a28f771ea93d167a281c104222d827d0cf870cda19a47a4821104bd3e3e7c38601014a027404d8f8f1f233d245974f8f80f209c433686690cc6087c2e581c5043608445768b2b04be0334120880d044e23ac2fd8f6d8dfe3db41514f87813a3d6433386390c5a2b5a7b2c241161d3ba60208ee88c0302747ac86670c7218b43008ad786020dd2300c0a51eb2026c7a48b730b9619b433486630422097c5af824111d61a2445c409d8cce3d2c04e429b970616b45ee409d813a3c8c052809b04e23d647ae8ad705360a843008b831f1a2dfc2338f37044217dc2ff8f1e9e8f3dbc0454f438f4e1aea78fc6670cca2b044f5822302d22b6e78f82a284433d6404d8f37014a2b6c1104f3781a20324799cb8506662c42110c0a51eb2198c3328b7f08ce3e3404d827104420a8c38386991e662aea110c6630cca2dfc7c686670482090c5af8b11042608441998af316f22e1455d89e707ce08845378f470b8a1a6457186ad0e0e01b418d82a695b7198c31085fb170a0ccc79b8b11048623aa300c0a51eb23c8c04e829b05422b5c7ae80a50b5a071402b809b04e2199c5ee8f4315b602942d6809b0cce199430085f70bfe3e1c1998f371636235c45880c91ec93e1e04d86670cca2f7c56089eb01a23d960b48f449e8702942d6809b04e2199c120824316d22c6c109833317be3d6c22e86211e8617fc11189ea9e87015c33386650cc62aec4f381691e8302bc36486a10dea3d0a14dcf23013a3d64052829b05432d142d68b508537029456b809b1eb20a6c1504ed98cca03447608b8485433c8c7ae861f0b9619943318f8d1576187c2e5846304e23b6479986990e0e0a843448f409e671b1437e82270452070c0b48b5f015e084c0668af29db3187c2e5846304e2199c331824116be084c1088af316f203341c182a70e0e1a647a3822113cd0a6e0528ad70b96118c1ff8f231eba027404d82710cc6015c0e285ad1e660a6c76c8f470d321c1c30f82a70d122b927a3c6c50dfa02bc0b4822a9db319943318abd0bf62aea14dc6650cc6031406880cd05362f7c55d8ed907f63de27a0c66315c93cce0e280570b9609c4776c66715b7089c37f869d0de63d0a455c62711561dea33dc67b15792b5e04e80a51eb22dcc473c5ad1729234e06c88cb80920242406c07700ae07147ab86a7844e17f637985538f4e1bfa27fcf650de9093e02b8f56813b3c8c052809b1eb218d431685b5049e13fc04e86a7048208fc03b8f8d04e2199433186211f2e0a6c1118adb156a20342fe80d90666232c05781690aa63b045ad48cb80f601dc7c686c70d921a7435087410dea3d5c5bf8b8316be0e2c20580491e81203603b8f8d170a2f7c5ab8f5708ce3e4437a46a78cce198c7c38ad6813b13fc12780771eb23e3431686350b6a3c8c052809b04e2) (ReplayFast.packedGroup 6 0x26141af893e9fa71b2c7e8c78f0e451b8607481a100ee0cc4173816d1f623da43704fcf8d9a08947e6c7770e093cbe331866716c62e3403f8f2e9f933f245ae4249838e09227e5c73507a93f261988ba08e4b068c03a87249f8f09fc5b94b1981de2c627e2c7270e75092e03d86630cce092c11c4fc3850a185a392c36b02da1c947e0c7770dc93ea67d480ae9f7f1b1c0574f15815e3c540b64fbd971a0cc45d24fb980fe266a124c6630cce01fc124823a9f67180435e4fb181d204ba7d7c07704493d9613f823c9337198c333899a9e9b1e3c38146c38e4e1b0a775c7050eee1b02520c68514813b3e03d80d704a2232a4cdc1cd050e08f245cc7770d491f7659f868116811f4e7b487008ea31b3405747458f521d4237ec2b1059907ee158833683ef1d140fd86fd03ed1ede10d8afa8dfb1edc7d741f79eca198c3338b4d03ee1bf44cd8fb91d9d1bf67b28b4d03ee0a9224bc6fd1dd60a7a152c6630cce1f4a0fbc49703f62d247b28b4d04de1d1416e81f7168a015c45c828b16ba2d2413786650cc63d341c08a4106d21a045ad8ec116ae1f741524f4d96ba2d2433286630cce3b3c3408b5b1d822d5c51fc62113cd22e602b8b471eba1ffe0e286a78d4e029a24bcf6503f61d1424b8b4d0f6e198c3338f4d0ffe22e445747ff8cda19a40ff825e8fa7266c4d847b78cda19a4331807f00f6098c3db4497968a07ec5a48f65169a09bc3a2866d0cd2198c33384971d9e22bc3ea87d313620d841be89451f5a2d2c37a831f0f421c041148b47047a071c13387fd81aa3cfa24bcf65147e01745a281fb16922d343a286390c5a266c17e831f0ffa031406680d1019206f45778b57161a3de403d84968ffb266c16e805704de198c7d8835f06ba1ffc7d686f90eee1b347d987fd015d3ece33184550186185c0718b5d08ba2d5a7d6c0570cc6199c7d64fb180ae198c33387df053e1c2c3d086f51f5b029c0f68f83168d28fe5a28b4d0c7218b4331866716520c14173899b128923e637a81ec83f723c40fd86390c5a23e45a6899b042e3eca475c21705f922e6475835f1171266e3318fad0cc626741af895891f3085c47c49038d262b9247ccf230c7218b417f81fb0cc623e44ac8a4106ce240c59948f98c7218b417f81fb0cc623e41af835b133923e631c862d05fe2ccc481820d0cc62ed433686290c7218b416d88f9062e19844cd4903976a0b8c1018b7a83f719b431486390c5a198c3338ecf136223c451f8f23042e0bfc4a2836116662ed4171830916f6240c0fd82da947f085c7d88b4c8e8b1d144788a3e9f6f1e847d0c6f5014d1d1651f87451f42085c7db4fb986c225127dbcb4d0cc6199c4d88fb19d9e18e431686630cce0d847d989449f433b3c33686290c7218b433186671e46085c17f894513620d845998bb506120b8c4818b7b03fe0b6a51fc7451d9e18e431686630cce3d947db8f23147e3ec45d28fa113613ec63318667136228fc7918ecf0c7218b433186671f623e861b08945040a0c1251fc23f147e3c8c76786390c5a198c33382ff136225141b08fa117493ede5a487450cc6199c4f3829913613eae11587010f421bd47c9cf571e7b169c30847459eca1d147db8ba5042e1d1479e8b4d1e463e4c3448faa9f6f1d145a68fb1847e28fc7d0cb9104863ec279ec7451f423edc16e8f3d047e28fc5c88f2316660b8c7dc82451f613eee5e38463179d28fe03e86630cce28fa7dccbb500fa08fc331866716ca08245d288dd162e090c5c881c704753ede16e8f3d16f63edc0ff8b649f6f3c4c16e8f3d00fa08fc3318667005608ec5c8824104062e927d8c8dd162d3e8616e87450cce2d347aa837a8e8b198c7d68744947f08ec0158f128e8b28fc1ac86390c5a198c7db835f1f621d147918fa08e8b08fc3318667168e1d1403f8fb49f6f28fc1ac823f0cc6199c3ff8f931e462d1c3a28fb5837e08ea7d8c6631f620c847c74fb18cc625627d7c6650cce23523a2c23f0cca198c3338b4700fe08ec11c8019005e071c0e680b5018209a413f828b084a2d0c5a28b4916ba2d54123805703da01e42318b0d0df202543bb84270d9a1d142058389169e10fc5ab80d10c4202bc1b48ae4947f0d6451f8faf1f620d7c7da82111f6a18e4316866312b207fc17e4fb5847e2d0c1228f4516193ec61ac8663133a3ec45a182411692085c31c862d1f67080c17e4fb186b218e4316866304220bf45a581fb16920df45204faf8cc63eb251fc663147e3eb61b3835b148128fe79183591f260d7c51f4fab9e4618e431686631f4128fe79186390c5a198c51f8fa185fe256251fcf231f26198c4ac866306421a0c51f4f938c7218b4331899d05fe0c845208f918d1e2b9a7c3cb4d1ecf01f446a4f658cce0ddc7aac2910506026a7a9c2b306ce0cda7a2c0d51e2d3d0633182911e6f11bc30b4edf968e172c5aa4ec39d862bba5f4c6630c2d2d9e23780c296c30e2c0084b3588ca2dfa176c2ed06f52cae0698fa6852b3c3c14a4b1980ba2c6214ac29501352c66176813a95fb057c56bc0db036928de0578edf0dfd23a63d286fc8d431a847b28b1291cf199433184211dda109c01a808891c3015c05388e703e11fde05784ff014d1e363d086f48e3303340648aea8d43091c1218b608c031e8435842218b962e0a04ec055015e3d9c09a409b9eb2))) (q (q (ReplayFast.packedGroup 6 0x14c1c5904ca0b7014c826c3e707ad402e04b8beb17e2199c805809717c60f9c1c580bb08ae033c03a80530cc6068c3fb8b9f04ea02bc36487a10e6a0f5c819c5a70c251fde02986630cce266c11e8b89038e09e480d8b6e812f01d43328663034a145c04b80b9018209a4142828f05220a2c3fb903317222f145e38ba5084210c421280cd070a3cf482c50338fee11e404b828b051e0a1413480c10172145c0d2816b00ea1994331904d08420ccc2188425070a414c82b80530cc618442d3905916fe40cc5d4505980a611947cf9054a0af03340638b14a0ab014c39a86f507ae0f8c7ab8b7ca0a7069403a805320522e545c980c7006a1194829504d85160a3c14282690182014c5cc8bab17060334819c1c50cc6199c30885a703de3cac37a85510f4227ac3808721044a0a641b647f7812e0a4413480c10172145c33286630fee2f145e38bc908421094213838520691fde04b828f050a09a406080b90a2e069403a86650cc61fdc8198421084a109c1c2838d1e7a4132829c3e3203941360d28075209a2eb45ef8bd5019a1194828c3e31ef541360d2807500a6033c22d90351ff62dfa819c0530cc62f9c5c180cf08b6071479bcf3d1e553c9e1c082a68fef025c14580bd034a3c9a04bc6631e6e2fa404b90330a2e069403a866708aa11cc5ee8bc70fee2f9c1bd9023019e0b7407484e3013a09ac820c8f1175540ce28b8667200240fc1bb8b90a003199c1bb8bc6812f198c79b809696c3198c333807f047a00848204097a08a2d8413a904d0a2e06940b5807500a6198c8118be701d2033c22d80af0d8a1b1c3d287a70d5a1d1c36f86ff02da185c5f380cf017602dc5ee83e72002025c1124b618a2e069403a86650cc62d84819808108e6008c212504d8cc63cdc82650418cda19a4331866700fe08e411e80c3038e4102826c05d02d640cc13a90450cc6413430b504f88b6033c02983e7092215141ec504d80ea145c5f380cf034a014c22d80af0d921e8439a86c70f4e1bfc36f86c50f4a1d1c356805d017602dc5ee83e72002089404b816d01ce0034001904b87aa019c823c4db028a04f2800c0532001025e0c0866b0cd208fc8238091012e012c224504797ce116c33586690cce113c58f80851392151c24550338a2e069403a8b61207e3c9e8198b9496c32f9c22d903117b905ae0b4816b1e4e411c1488b611799411e3338b6120170ddc5e64f2782ce05a403a805320163c9c23c904704d20a14148828b20062e447fc8ba5018e00d41218fa9010d412601180c2a07711bc5f44f27a01601d433586650cd2198c81d808108e610842128427070a0e342298083208e09a414890031e4e2f12823d03b208b11cc5f4503ba016145c7878bc6a017145c33286630cce0cc481d8021003a008c05e80bf047a402a5b0c0750cc6199c1988b9f00fe266c145903f047a2e245f581bf038e09e45b7803716c23cdc5f84b6180a6033c22b80af0d8e1e9c34d8b6117c51fde5f3845b00a6199c5e38be70522033c1bd82dd05ee2e0c13987f6a0870354061503b8a2e0cc481d8b95207e2f72820c0d904cd40fe333807f0cc60a2c11e802f0cca11cc212503d8b4e3caa81dc3310a2e059c0b4807500a619943318465206611e4071846f20722e6481480810842031c01a80c3084e02241348fa8a067119428b80750cd619943348663206202042398421084a109c0178385071a114c81980d5206a030c1458b9aa063014c331866717322f9c03f899b0516033c818503988de198c81bc28b0c2d40d603a8f27819e0f9c79350338cc6199c134826f018608f406b8b8ca06308f41f38b83038e09e45b5901b815e00dc80d502f97f2138c5a04aa38c6e18b4279866517222cbc5cf8ba109c61a04551502d964a0ccc5f8502b964e0ccc5f9501597da2fac3409014a0072f345e48b170a2e400a814cb9f16262e6c28b8333173119ee33d8bc6a04f2d045e780e9066205ca812c6cf015d401e19886630cce401a811cb3f0a2e2cea810c7a10d3d407e7ee8b9104ee2f3a3eecf5d0cca199c80f89db02e603a43ee501f9f920cc45978b9f0d02138c2ae501d815e406e36287a50d5a01a280cc4270841405e213848a8067014c0198068a02b18dc2a1862d09e6199433389db13a2145c2718b3aa02707dc76f8b5ca0232c7c5938517081f172c2074fdd84ea3f72807c6c50f4a1ab4029900d80720f8c034500b884a2e62804c6010e95401e2e5867d13d1101e13a8331001a003c0b9840704553dee0298f7a9f4b3e945f2845f17d9401636280aea0070ccc5e35001800a01a27ffcfdf04de2e427fecf5d168e3fee0e28f2a9e3b3c741534ff988ca2f127fbcff704f609f45bd4ff7971609e45e74ff58cca2e445cc86810a2e2ae27f9c5ad1ead3f662d68fd89e573cac0f7467b8b9619ea7e9c7770df207ba3d4cfd3015d1e663d487990c4d3fc60e28331047e089247cc7a111f13f5633286671faa0d6c1b089da9fdf19943338951144a0d9c4d54fe580a63f927f6c33106d53fae300870a9fd3014c0364fe789b615c42b44fe5806e01927f1c5a70c353f865d0824916e13f7e13a826b17493f7613e8ba09fb72f1c1708bb89fb30f8c1eb4fd78b66186a409c0531ee61ddc37c81ed001600144094f7380a61ad436c8f729e2311a478844ff89fe07c27eac6650cce) (ReplayFast.packedGroup 6 0x2f12449c0970c5a198c39086350b6a02340d280750cce0cc444988f98d02419244bd06313d122561c680d708a5224e44980c7019e40aa449cb8b038a09d4331866501023c4402980af0d8a1b1c36486cb0f4a1e9c3d0878f0d5a1d1c37f87350e4608944498bb30b52090c1c68b270876108a449c6630cca2f940408f110b56023c5f987db88d603948248424811f014c1f3808e8b570dbc16f82171781023e04086650cc615342a383d509160e142138422811b0234047832f9f723d645c8408f812e023428a872101023c440d280750cca198c197808f018209a4144827f084a2f145bd8ba5071a16b406690511785023e1978097011a145439086672016023c1bb8ff6811f199433180810cce08f40178423084e10942358239047e18b431a85b51e22069403a8053015e1b143d286b90e8e4104793843b011e16ac2a387db112a123c5c285ad17bd1f6e33185f90bf63e5c0b388928a2b02945e7432f811a1c8404b8f11034a01d40298ba116e62e4413d851520163e7c1974515812e2e845b9827b172a1c8404086650cc603042108425084e0e141c6903520a50cbe37a827b0cce0dec16e88e0811b1c8404080971e22069403a80530cca198c19780c104d210941c6808d1f720a045ca8b93171a00e41f180cd2039023639080810cca198c19780c1084a00bc13486670a2a09fc11d808d0fb30334067879da0ae0ccc5d6408d847e025c31686630cca1c8431a85b5010210941c684211e22069403a80530cce02bc36287a50d5a16a434085ab08f20ccc832807500a602bc36287a50d72198c04086650842109c0b3808d11ce2c4458a85ad0fb516ae33586690cc6199c229808f20ce198c44b45a980a62f948068bda8a2b1c8404086650cc60cbc0608425070a10842138269012e2e545d0903511f2031c814432f8e42025c78881a500ea014c332900b0fb23ee45ca8fdd015e0cbc0f3900f17250cbe28a85171f722e6c5d086810cce0cbc101906917190cbe7dc8b9b1e2201d40d280531fba02bc36687770f222e843408663065e41ac2d485ab0c4e1e743ca878904062e3431085d115c941ae30e860aa01702043318667018a033406380cf205208f401080c308d62eb41258b208fb3025c1ac8ff70c5a198c33287210c6a16d40408f11034a01d40298667015e1b143d286b90fb21a0447c8239047a00bc212842308d6402c833c16720cb27a44f290638bee27aa820c0350115402e213823f00a602bc36287a50d7218b431a85b50cc60234793808f112f226c44c85f7112d3c9e5908b1116360f9c765c5ad1ef523e634080971e2201d40d283591fee014c05786cd0eee1e4436287a50d7218b433186650e4218d42da80810cce2e545b985ad13ca182c0b3861d173640a42358035203202223ecc08100ea19943318667174208e411e823f005e071c2118b71084e3b2c01b808b164d1c8628b87d920d6145c7938b990fb209a404b8bed1e22069403a805306621a0439082811756033405786cb0f1e1c8c1c0836c8e43025c28b8bed0d023c9c5cc83310fb209a405e81a51706071439082dd05ce0b7c8118bb902ae2332390c05306de23e43904fab89b60502793c0971e2201d40d287d904d2014c28b827f1756033405c899b17da0a245e3868105361f6e05786cd0eee1e4430f860a8fb33c9c04b851717da3c440d2807500a63eac5cc827720161f645e387db015e1b2436587a10f1e1bd43918f5920cd1f6e06690408fb32e6433383310d021f6c3ec901581c6030a805c0970a2e2fb47d58b9904ee3c440d2807500a6402c05780cd175623c45e383310d02418a805c0970a2e2fb47d58b9904ee199c36487a10dea40545e3837b05ba402c7ac8b82a02b1b2c3c7872317ba02fc5f68277034a18b431b83310d020dbc1b6901505ba418c5d5837d1772055c2748140a0c7080c5f686350c5a199c8364fab812e145c5f68f11034a01d483280cd018e2eac1258b1e9e4f025c28b8f11034a01d40298be7019e418c13480af0d961e3c3918f2717323eac835cf55178d3eae05a851717ce2fb433383310d023eac140906a9f57145c7d58beca0db16d414d89e49e4f3c4403a81a517ce033c0298269015e1b143d2870717da0a2413f8bc71756188479350638a2e2f9c067809717da3c440d2807500a6418c8328b9904ee02bc36486cb0f421e3c37a872320ce017c8368f59178d41b65f38bed0cce0cc434087db01860384835cbab20d318844f5506784ee199c5c19067178e0dec16e900aa0cf09dc0d2866706621a043ed87d906da030c07083811755419602986630cce01fc4cd823d170606fc13d829b1e55418e04b8476a017014c0534fab8662069413b868106de145c3358b8305ce0b7c8118bb902ae05ae2be81bc812f01d402986650cc605ac04b8fab010211cc81f842517c62e7c1c68bd900720f8c8058bf106662c94063904504d20a141478bb11712090c0e2822500d2417e3008700a01701d402980cf08b22fa41348291179a068c80e4fab812e05ac03a80530cc62fac805846f20be09a4142828f05220a2c5d88b89179a2e7c06681c50346418c2028faaa0c711bc830c0530cc63cda82fd03b2017025c5f5807500a6198c5f880cf08ae402c0608269051e0a441458b89179a2e7c0e281a31e6d41763838f26a017402c5f4504d88ae)) (q (ReplayFast.packedGroup 6 0x1e9c34d86c50f4a1ae403a805316d62c3c1c5803506db0db4043500b84fa01d40d18053015e1b243d0873517322dcc5ca80530cca0e2c2d683db209a136c5cd8f2d88da15ba78fc08d1e3e19945f68f2d174201fc4cd83591fee068c03a8053015e1b1436487a50f421ab439a8bbd17c9400e26d809c977b0e2c5de8fe187d22fda5dec07f00a61994331866707aa01a426d8035006e15bc5938b7101822ef27ecc6c90f421bd436287a50d5a2e8403f899b17160d647fb80530cc6199c7f0827f03823f9411e81ed028a008401582dd05ce04ec5a04f1f8cc611d478f8f9f851e3f5a78fc8f91e923dec78f4f8b85ce204a7bdcf7b17ba2e5422b903917bd3dee22f8459173240e45f34f4984de09e45ba4f1f88ea068c03a80530cc602bc36487a10e6a1bd478f8b951e673c9c1458fe29e4f014c331866716fe2e5403f828b1f153c7e33284750ade136c029866317b20e2c1ed83d50b4e0fa430d828b17392f665cc9039206123e623a85ab8cc63f0a04bc0e905ce0272046c097011a16ac47c87d10c162f32449c5ad1e551f46449807503460cc43e84893818e033c81647d197f209dc44986630cca2f8c233808100a602bc36287a50d721f445d88f7b17862fc4199846b0f3a2c925e1c6630cce18844f585ff13cd1f464498bf917c6119c13b8053015e1b143d286ad0d921e8439a86f504062fe413b8be308ce014c31a862d0cce2e242da81c50b5a07cc3e883d707b20b74173800709b62cfc0338ba7828a050247cc097011a2fe42d58be308ce020403a8b9f13362e2413d85ad174e3d245e681a311f12e9e0468b9f0b560334805827f176123e64498f7b17c5224e3328be307c60f9c5ec81e717e116ae04b808d17f201d45f585ab019a031c5d88b2511e22f341258b9f0b960cc410186630cce27a40668bb1018e2c941258b9f01422fe45c481c504561c043d086f51126225e2fd89e6912702840298f568e4316d430fc5ad13c1092e13f824a8b5702345f585ab179a025c305c8f1013516ae04b808d17f216ac7dc9007173d16ae04b808d17f2118c03a81a300a609f405786c70f4e1bfc5c485ab173e172c19881c5045516ae046809717f2118c03a81a300a609f405785ab1762187c13e80af0d8a1e9482e45ab80fe1b1c3d3869b0d8a1e9435c808d00ea014c331866704fe092c11c823d164a08fc0df803508034104043840106db0594008408d812e1c8404685ab06da182c06380cf1eb2400a305c08d012e1c842d5836d0a2a09dc0408f11034a01d402986650cc602bc36286c90d9a1e943d087770d721d1c39a87910c163d645d28bc5011e2f2444990028f3b090c3ce408f811e188424d86088c17025c788808d0e4216ac1b6860b0a29126e04080530cca198c1f387d90bee126a3ecc3e70102014c33286631785182e14087db00ea069413b860b0e4723c45e4460b979e014c05786c50f4a1d1c36487a10e6a0204332866307ce187424dc491091a151421383d5070a108a1b6c1a500ea0cc424d82810fb20204332866309360304212838d070a0a0413a821f1e22014c33686690cce02bc47c86c50d921b2c36686810f4a1e843c787770e8e1cd439187911e3e0db4793833304c622c444b860b174e0a645d448978cce198c44b4ba780a6182c1eb829907c62e9a24dc05f0102126c06280cd019e030c23582031759126e13a805f043e198c33280811e22014c33686690cce02bc36286c90d961e943d0878f0e8e1cd4391820311f21a041b68f1f1e4e0ccc0f3846b04c6108406189eb1162126c14c8ba7137e0f8c5d44f27975a0df41028bba9e3f198c33389e90cca0204788805313d617dc3108ba907ce2f0e82d83d9070a1514562d017084523e6788827500a602bc365878f0e461b243d087350d8a1e943a386b917ca2ecc47c808f06da0df41028bc091f30204332866320562fcc449c24308d61e7680c90408b5702343908097112616ac47c80cd018e033c80182830f3923e604b8721011a224c2d585150102199433180c1084a0e341c282691e22069403a8053015e1b1436487a50f421ab439a88f9050640a482c85ad201a2df247cc0970a2a014c5e28b7b1fb22f0a2d5c0810cca198c0608425071a0e14134862d0c6a16d410f8f11034a01d4029866706b20cc414985ab015e031c0678eed20561a044f285ad1e6516ae134862d0c6a16d40d286630cce23e4365878f0e461b243d087351e22014c5c58be517b616ac1f1854d07a9224e3908893158a033406380cf200623c43ce4ac5811a025c449851504ee198c332872101023c440d2807500a602bc36286c90f4a1e843a386f51f3e40a45628f1f1e4e11ac212802320293c7e7888075034a145413b8053015e1b243d087350d8a1e943a38f1f0b5a18748274f1f8a2a09dc03a80530cc62dd43108f1f15c92b1637a873504ee020433286630a8e023c79381e708d610842128023070a030c82a849d0bfe17ec562502981362f127cfc0971e2201d40d2808d1126145413b8053015e1b243d086f50e6a1b143d287470e421f6c81490351f3d41262d6900e9f3f01d40d2827700a602bc7cf900ea06b023c5e750299e4e2f7a7cfcf9f179d403e4788b7a9f3f1b343bb879104ee16b483547db8102199433187da9e4f09dc0298667170a2f240e285ad06f60b740f94bcf91e2) (ReplayFast.packedGroup 6 0x271c4e485ff13890596019808d08aa01d40b481670d7605941b6886b84961c864788b9086db00cc04684750a2a11c422a8b1306da2c4235dc033011a11d428a847108aa2e645c1836d84f60db20b2c035071610ac04486bd0d761e843d387350e922da2019c08d0cca00cc0678165202d124e2368bde82cb023401980c7019e21ac03d80cd0f361c8419880c500c2199431a862d0cc6199c2498bd70b56059481585b5066610845c2843b0b5a2dac1fe89ba97af017c14080c289270234238849290d719947608b2082cb19942d58ec117ce2fcc2e581648f3719947608bac8e43199476086239642092c5cd44938066033c06380cd011a11b45ed8be7175a2c8412590071735059631a862d0cc6199c3908b84806700cc0b2879b01021994331808d08e210941c68bd10ad615c4210842710d616ac5d490170072014c1f680690d621e843a58623092521ae3328be508ba405a3cdc165011a00cc238886b0cc6119c22c879b1f3e2f5604086650cc611c4212838d070a00b40118ec104ea01d40298b8517aa071401c83e300d21ab43d286970de2004405380e905ba0b7c59e813b02a62eea3cdc6650f3602320b2c665011a00cc238856b0ae215bc26d80810cc610941c683850842109c4358275034601d402980af0d8a1b243d287a10d721d1c39a8bd717a200e40b28b7f0d362ea44738eed0486022a473c3ed09151a6e04086650cc610941c68023084219a414087db0186035c76a4165806602043328663011a11c4212838d0ad6108421383850ade136c435827500ea068c02980af0d8a1e943a386c90f421cd45eb8bd100721b1c3d3869b0d7215c40e2801102ca239c5f083f109152f5e02983d516d70fa41f18bd6806702340198b6b17ba02340198b6b08ae3f76332901696d7199422f845916d500ce43580331fba401c5ee4fdd806602343ea8be51fba3f9e3318f9e9fbb02343ea886b04ea01d40d1866316fe07145f28fc38c222f4e029903c812f068c03a80968fab11d45f2403390d609d403a81a300a602bc36487a10e6a1b1c3d386ff0d8a1e943a38331011a19943338033200e1f542b7856b09b615c434c83d507b2003c1c3822b17a619f42fb89bf09220fd45f347d590d600cc80387d506620234333846d17ce080c5d586210cfa27aa7a3c053000e01a278fc57109211f56019886b04ea01d40d18053200e2e0c14d8ffa8067023433187d500662fb423a8f9e806721ac13a80750346014c05786c90f421cd436387a70dfe1b7c0468665080e00cc060828f1fba15ba3eac7d510d609d403a81a300a602bc36487a10dea02343318f1f17da2e0c23a8f929e3f21ac13a80750346014c05786c90f421cd436387a70dfe1b7c36287a50e8e0cc410f8359011a199433184071e8e2f6c78f856f0526136c79e83da8fab02343318fc3050200cc5f684750c2d00ce435827500ea068c02980af0d921e8439a86c70f4e1bfc36f86c50f4a1d1c3568331011a19943318667080e3c7c1f38b6907aa109c201842b09b600cc3ea82290ade08fc05b8475012a2c9a7e1c08d0cc63f9c5f684751f853f9e435827500ea068c02980af0d921e8439a86c70f4e1bfc36f86c50f4a1d1c198808d0cca101c7a38bdb1e3e15bc1428fdd89b63f841ea4f4780a619941f38b6907aa100c26d822b0ade071423a8b8a9e3f014c332866317b615bc26d83d507b60fa42d3861b17ed2f6e236847517e52da6029866507ce0f547f3848a90d7068c04680750cca198c3338b69010211c42108425084e00bc1c6886b16fa40fc11e823b04fe08fc5ed8be517522f4422e80391dda3d1c8144bdb88ce11645ed902b0b5200e47d9808a96fb19945ca84591d822e6a435c66508e215bc26d80810cc610941c68385004600bc1ac80530cce21ac4cd903f047a3fdc13f80af0d8a1b243d287a10d5a1cd42d48b7d166e2dfa5bec05307aa0f6c1f185ad16f921ae33284710102198c212838500a62e5443587350f421b240578269208a3f725b4c08d0cca3c7c5b4845d08c62dae7608be696d33c7c13e81a3011a01d402980af0d8a1b243d287a10e8e1cd45b48fb917322e547dc80530cca0e2c435846d04062e6c5c6862107ce12447f383d490d7014c332856f09b621ac1ea4b699e3e09f40d1808d20160db45b5808d034601d45bf827d00a602bc80a80bd166f01fc36487a10dea1b143d287070d5a09f402986630cce2ea4814823f047600ac0df81c703da2da416e82e71fca2cdc0a2813aa05309f433282a30c42405e7608bdea02b01fc3318667047208fc36287a50e0e09f45d48ba787020a7a5b5c07f04fa01d40d18053015e1b243d086f50e6a1b143d286ad0cc6199c2008b83053607bc0f881bf001e001416e82e7047a0f6c0328b3b017a136c5d3440180ea014c05786c90f421cd4332838b08024034060856f09b62dac1ea500d80fe1b143d286ad00a6198c333823d038e2d7c01b806916d70fa45c34401871601fc02980af0d921e8439a86650cc6199c2d683db09b615bc060823d037e3caa1b6c07f00ea014c05786630cce09fc124824b047208f411f81bf06da10045ee4b0f81c2030a200c6c70f4e1a6c36287a50d7201d40298b69163600dc200436d80ea014c05786c70f4e1a6c36287a50d722c3c01b889317062c441c5836c9127014c4494b0f8d8e)))) (q (q (q (ReplayFast.packedGroup 6 0x68c02980af0d8e1e9c3a086ff0d8a1e94356862d08ea18d42da8471017e00cc2038bdd07a23d1c204440780ea068c02980af0d921e8439a86c70f4e1b7c36287a50d5a00cc3328667080e0cc40b989d501ce003400180e90b5a0f5403390471681101e03a81a300a602bc7658fd882cb05945e2840702ca00cc2d589c8958b05cc001806893cf014c05786c50f4a1ab403480051e55101e0b284071789278e2078409172210ac1258b16880f05940198053080e27822bac5750ab11576340855c93c300cc4e4c6650c6a18b43318be317ca16d43408abd157217dc56044078346115406080bb00ea198c333847317ba2dfc13c80af0d8a1b1c3d287a70d721b7c37f874107a21024003840713772e541258239163608fc04543d184f202dc05d8075084e10a42158bd11636092c0258b951fe202520b2c03300ea014c33286350c5a198c22c83e702ca16ac7fb85b507a22f345bd8515034a16b40578ab9156a1b1436485f90f4a1e843a38735092215241ec43d182ca16ac7fb83e708b200cc03a816100a6199431c862d0cc6068c05786c70d921b2c3d387a10f1e1b7c39a877307b2136c07083d101021094011802d018609fc3ee8143027a055c17e43d18d921e8439a86c70f4e1d0431686350b6a1164019807507a2416c4dd829b0b5a10244e3c40f08562dcc1258b1093772fe426e8bf687a319941c583d117d62fb43fbc68115710f661ea83d9070a0e2c4e2829b17d905961f38459006601d402986650c6a18b43318165179a2dec0d287f70a2a3fdc2da85ad015e2ae455a86c50d9217e43d287a10e8e1cd4248854907b11fde0608459006601d4029866308e62f1c1c587f7206641323fbc7330e6a1e9c3d087410d921024057842b04e6182e58b824b172105961f3845908f201d402981a302ca3fdc23b80af0d8a1e943a3860b09b61fdc0a780bf01761994331813d0d8600b42b88ac48fef01d40d18053015e1b2c3c787730d8e1e9c36f80c1017600cc0b086630cce1f7481787f7047a138c0df88931659182e36487a10e6a1b1c3d386df0d8a1e943a386ad034602dc05d83e708b200cc03a80530cca198c1ea8385000e0034211806702de109c0a28181091615c40db41658346116403a80530c160594057827917121cee26e8b868d8702dc0de460b88e6068c06080bb07ce116403a80530cc6199c19780af04ea09e45ec8b730716092c11c83d5162208fc39d842b0d864102197c0530d8e1b243d387a10dbe1cd404683d482cb11cc06084590cc61b1c36487a70f421b7c39a808d2066416a046c1a3006601d4006838b02e60cc45ec4033811a00cc0b280cd019e106c478879a84ef3d0428a416584ee182c0b28033178909de01981651e1e2f120b2c277065e00cc04681650136106e332841a8e43198c134861682cb09dc0b28033011a19945f4829108373b045e44277865e199404681650ad615c42b784db006601d4029845907ce106c7dc8fe70a2a3d645c88ba504ee1884248874b0e9a1e8439387350d9e0f6405781691785106e1f38459065e199404681650ad615c42b784db006601d402988970a2a0db43908169015e187420d47218c5a18d42da87211375225e1f3845900a62fa4134829105162e445bd81c50e460f541c2838b138a2f1a391c6630e721ddc37c8f3d03dd0cbe101832e85ef0bdc1bd46a38b4e225a197c033011a0cbc3328ec10e451a6623386650ade136c02986a3070a0e2c4e2829b0d320f624e2c6650cc626f604084248d47119c332856f09b6014c1ea83db07d216b45c3432f806605942d585152092014c0b2808d0cca15bc26d856b0ae200cc2d5851507ce0cbc20d84670c5a18d42da80750d4626ee2338f97112f0f6476484908837119c33286630d8a1b243d287a10e8e1cd424583d507b2109c1c2841b05350cbe1f3803302ca16ac28a84670c5a18d42da8665011a15ac2b8856f09b601d4029838b07aa1cc439a87a50f421d1c36484910916100c19786a382d202bc13d900e865f198c33389e90bf61aea0b2c033011a11d40b28bc5013600cc5e781658066023423a846d02ca2f2404d8033011a11b439181658066023423a851508e2115403a80530cc6199c1f3816504ee0cbc3518f59178e2e942e5862113ce2b940b480af0d8a1e943a3886b8d0e1242351c08d08ea11b419780330a2a059413b83e708e2115403a816100a618d431686630cce16d435185cb0c3a02bc0b486bb112e27a2351c05317560a6c351461d8d921e8439a86c50f4a1d1c1f380530cca0e2c82683d50b5a136c5ba85690c423c7a197c033011a11c430e832f0066023423a851502ca198c33385cb13d221ac44b89e090d7199c33183e70b7e26f2197c08d08e200cc197861d91e22f1a197c45500ea00cc04684750a2a059413b805302d202bc36487a10e6a1b143d2874707ce19941c583d509b615a42b8861d09210596019832f011a11d4236816507ce00cc28a847108aa030405d81610c6a18b433186670b6a018411c823f080205a435d87218b5a2f0c5ba46bb8cce3e5c4f1440186da01d402984011756188456d436d84e209ec5ba406180a601845c68b730b5a3e6a0b2c03302ca3ee439041658066023423a851508e211b406086350c5a16d40b2900106da21ac01988f1162d0db63358669010610ac22786630cce) (ReplayFast.packedGroup 6 0x19945d086211582124434085710ad62e7a203c16505ee0184019807500a618d43168ff70b6a101c05781a30a2a2f445d244078c5a18d42da8ff707ce199436286c90f4a1e8435687350dea101c26d856f15762f44817805d17792f46310861c977b136c0298b8b205e01a40368005028a07b416e8140957718b431a85b50cca2e945ba8bb31762225e34085ad15710bde030866305ee21ae148861685ef01847f3866505ee068c4e4856f09b6225a17bc06107ce059403a80530cc60bdc7ef80af0d8a1b1c36487a50f4e1e8435686df0e6a1bd4562833116f6279c053806900da169c16e8007028a186c1ea80bd09b604b40a08b328feb01d402981651fbe02bc36487a10e6a1b1c3d386df0d8a1e94356821f006619943338fbd0f9a05cc073800d000603a41ea8067208e2cc217bc16505ee1fd47a4826d16f51fd603083e700ea014c33180af065e40fc1458fe30fe90cbe03a866316e63cf44f342f782ca2e945c6903f05162f82030c1650066199433180611f720bdc7ac837b065e068c4e48515172211c43108bc70b962aea197c03302ca01847dc82f71eb20dec80f83e700ea014c33280af0d8a1b1c36487a50f4e1e8435687470dbe1cd41978ac506621454310886b15812b16019807500a62b121bdc6650cc6199c7de8bb313ae276c1b6c5f913b10cbe332866317222e345d0862115822aec34085ff173e41342388b9885ef0184060866708ea0cbc4e482f71ec10cbe060866706ee11cc060816500ea014c3318bef08e611d40308fb907ce059403a805317222e7c1978b8c80c30f9c0b280330c6a18b45e885b506da01840d185150c3a18841bd8ba48c3b19943318ac1157617fc55b437b80a62dd41bd85ad1ebd01860b28bd1013605945e8836d00c2087c03a8053015e18b431a85b507ce2fdc5de8b8916f62e2c23883310c3a0a6c35d4bf7843e05941b68033177a2dec5e78b8a977b01d402980af0d8e1e9c36f86c50f4a1ab4019816113ce01a42d680030a2a3f240b94401974a2f3c5d9436d9fee0db405240618cd219b40b28663018202ec333816108f20f9c5e88061047208f40e38267047e00bc03a8053015e1b1436487a50f421ab43a3873517ee3b2423b8401177a2fb2764c3e70cca198c21184270876123431085a880c318b431a85b500c22e825fbcb751e5e2ecc0e0889297a30304333847517a20ddc4e44bd18cce03041bb8bd086f70304333837b05ba02ec7be8b7497a311d406083e700ea198c5e88b89179a09e481989e697a311cc06080bb07ce059403a80530cc6199c5fb8bd1047a071c5f08b7b174a2d94136901a97c3059403a80530cc63d245f04bf788e603040b2807500a6198c5f7cfdf17c302bc81987f497a311cc0b2807500a62e345c8832f84de02bc19784dd17391a6e3328bf117ce1a6c2b5449389262e545e18bc517c62f3e332866706621a044ed4bc397ca2e1e2378bde96d311d42378bf095cb13bc2b747d1806601d45fc8b9f0fa22fac207c38b081d274e332866713b6274c2a489cc82cb080c0b249e1978a2e544f18be29393068c0d28bcc8feb1b243d087350d8e1e9c36f904d20b602345e3416591e205923f9c00500c913fe27f80ae881b09cc05343d988362f320b2c3d9006605942d58bc50a2a2dec33286350c5a198c2d685b513c105960b283d917922dec01986650c6a18b4331846f178a16d4596851487b3059401983d908aa10342d58fdd0cca11542b5803302c2198c33384671f4a2fcc04084210fb6079c24c827f16d63f244dc440d881a3c445fc84671391103622a85aa87b310340b287f3034601d402985ab1fee02bc36487a10e6a0f6434c8fdc87b319942b784db00a62f947f083d88fe700cc33286350c5a199c236847517b6124c5c285b50b5a275455c835f143910360b280330cca199c20685ab15ca2e245c28b8b0d0203944ed87f30fea030c1988fc695cb068c03a8053081a16ac7fb80af0066199431a862d0cc616d44e48ae5165b16b44f0cab5157217e455b440d881a3fdc4f081a300ea014c05786cb0f1e1dcc01986350c5a16d45968b8917161cee39d855c965b068c03a8053015e1b243d086f5018202ec01986650cc6199c59685ad13aa2ae419883670d022e7c7c181f2965b068c03a8053015e2b9601986650cce2fe47ec89e3866219fc4ed440d8182068c0b2807500a611cc2378be7170a2f7c1c58279015e1b243d0873507a20f5c1f48bee87a3198c8194165881a0f445bd8165006619944f1856f0ad616ac26d85710a2a2f1433286350c5a198c1f384070b5a16d43988ab9156a1e942fc87470921278e019807508ea11c45e28515178e16b41c5904d13c6271e39989bb8f4e1d021e8c3d1081b115422c845d0b562f921e8c16507a216ac7fb840c8fab01fc13f80c2881b19942b784db0b5601d40d18053015e1b243d08735080e1b1c3d387410d8a1e943a386ad0ad615c43318be517c20fc42458427081a2f740408420881b00cc03a8f470856103c58d824b1729101e02983e707b10f460d18165006601d4029847508e23fdc05786c50d8e1b243d287a70f421d1c3a0873507a22dfc5c18b8b0716271c5b443d180ea068c02980af0d8e1e9c3a086ff0d8a1e9435c8471018202ec01986630cce101c1f387d517ba0f4420684090b96001c4dd440780ea)) (q (ReplayFast.packedGroup 6 0x3ac030832f00ea014c0528165011a3ee47ff80af0d8a1e943838033174209dc1108b9484ef2e447ff86650cc62e3c1be8a1f144a17e41534221844202347dc806117362e440758ba1065e01d402980a502ca3ffc05786cb0f1e1dcc36387a70e821b7c02f803302c2199413b8ec10fba1f440ab8fab0ab909de7dc80750cca0b741788aa3165e15bc0749002844302347dc806117362e440758ba1065e01d402980a502ca3ffc05786cb0f1e1dcc36387a70e821b143d28707006611b43e886810ab21a5434882a681d70184197807500a602940b2808d1f723ffc05786c70f4e1bfc36f8663051e088413b80eb179109de1478061006601d4332866706621f3c0b9817100160604112823f0486090481d8b2116da3f9c02680b7012108861478fb90cc62e6c075c46f1fad0236030832f014a01d4029808d1fee02bc36286c70d921e943d387a10d5a1c1c36f86ff0dea0d6413b8bc50066018410f84931fee0cbc03a86650cc6199c19889d702e6002c11282431dda03ac1108b8a81d70184197807500660cc40b9800301ce199c33287cd13b6014c0538f5700ca0b7407581450276409a13bc359178a0d645bf835900c20cbc03a8053011a3fdc05780a502ca00cc203827706f602f405a85a917c903ae33286630cce17fc2fd80eb13ad16a6365878f0ee61b143d287070cca18e43168663166e2f8c3408abd0ab217dc2b882a71faa0c1417e81570379101e1ac8b9486f701fc05786c50f4a1c1c331866709fe3cac16e81bf1faa08ec11f829e84ef01fc05286630cce09da1acc061065e01d4029808d1fee02bc36487a10dea1b1c3d386ff0dbe1b143d286ad014a00cc1ac837b080e0cc45bd8ff30a29101e31686350b6a00cc03a86650cc6199c4eb89db0f9e05cc0b889d5001606042ff82250b5208fc121804f164e0364048437b8c5a023431a85b51fee018419780a5006601d402986650cc6199c1bd8b7b1722145403f85ad156a3cac55c81bf0bf208ec11f8ada86f700cc030808d065e01d40298ff7015e1b2c3c787730d921e8439a837b17162dcc20386990e762e22203c0c120190dee019816500c202341ac862d0c6a16d4197807500a63fdc05786c90f421bd420385af16c202d431686350b6a00cc33286630bea16b41bd861c8beb00cc030835900ea014c05786c70f4e1d0436287a50d5a19942d481e717da0e2c1fa85f48b5f19943338ba111c216b44ea83671571101e0198061011a0d6431686350b6a0cbc03a80531fee02bc36387a70e820294331866701760304236846b080e09de11e82770471101e5d087d10b5a3fd21acc62d0c6a16d43328663170a2cb45f9408d80c20cbc0b280750cc602345c383591fbe19342d7840716f516be03a8053015e1b1c3d386ff0dbe01845c380a50066199433383310f9e05cc0b8800b0302089411f8243048241842d7464d80c20cbc03a816506b23f7c0468b870cc62e14203c1c51f850d66030832f011a2f14030832f011a2e1c052807500a609bc05786c90f421bd4203432f8346106c4e4408d811a0cbc0b28fdf014a00cc03a80530cca199c05786c70f4e1b7c37f835916f60cc43e7817302e2002c0c08225047e090c12085af9622234c5af43598d921e8437a846f00a6198c7c9432f82ca3f7c05280610066199431c862d0cce2e145e481c503460cc42d7824116da084417e8fd513550236019807500a61994331835908de40e43908b91034602bc19786c707ba0f8c3d38b930dbe1d040f3808d0c2e2f6405a85f58812109c2524359814a01843318667170a2e6c5e4827900fe0a2c11e8239034609de0df823f0b5d02960b280a5013602941ac806102ca2eb42fa8276814b05945d48165174a068c03a80530c9a2ecc13e80af0d921e8439a806100661a8c7dc80a48d472ecc5d68abb08da1a62326c165175205945d281a300c22eb481c80a5971a1fd41f48bae80c3018422c845d17ca3c3c05245bf86620b9c49f40a588b211745f2866308aa185c1458b950c2200cc3328667178a0cc44ec847d0b7e26e2030c165014a026c03040ed847e3ed2075c35f054d0186075806101da2f147dc80a500c200cc332866717ca2e54310833113b103b607580a500c200cc07645af80ea014c05786c90f421bd40198f2103da0b747ea42f78cca18843408ac081db18d43168be50b6a2f42075c16500c22ea2052cf0f00c200cc3328667014a3ee47f3847513c1029603080a503462f12052c061178a018405285f5006601d402986650cc6199c13780af0d8e1e9c36f82f70662275c4ed8173001603b407586a313aa161432685af0f321e0a351cbd316fd0bde03a805300c2029413780af0d921e8437a82f7080f2e543318f3285ef01d40298663018211d44e48b7f178a09e405786c90f421bd48198b7f00a63d5c79340a582ca2ea2030c1650066199431a862d0cc60bdc0308f59014a16d45e8861d16ea16b41bdc8e5156901860b282f700c20f9c01980530cca101c7dc837b0fde068c4e485150ade15ac3108bd109b615c435147ef85ee101c7dc901f006605941bd806107ce01d402986650cc602bc36286c70f4a1e9c3a38741158a14545c88621081e1fbc2469019178d2b1617b84071f72407c03a8053015e1b1c3d386df0d8a1e943a386ad006605941bd806107ce2ef41988ac4977b) (ReplayFast.packedGroup 6 0x157423c80810842109444a8bd680c301840fbc6650cce3d9c23b406181363fdc18f803300a61994331866700c215bc26d81f701021094017802d070a3c4c5ae8b450542119c1ed87390eee1be47b2803300a63d5c5a341f7863e1994030856f09b6026c7fb862d0c6e07dc79184ee83ef3e94019805316ba2d145aa855d0b5a0e2c12483db16861ce40e08fd280c318b404d86350b6a3fdc18f803300a6199433180a500c20204212802d070a0e347898b4f16ba2d6c15083e308ce1a041eb87fb0e6a1e8436480af018e02b41998b0c80c318b404d86350b6a3fdc18f803303ee18e431b8fa500c215d4791801f060a13cc13f83d900ee101c2e5829b17d62cec340849a880f1994333807d02fe039c7918033014a2d048178b8b05ce027406384068aeb18b431a85b500662d5c5ae8b4516b6157407286810b5a01fc13f87f90185018604d8033014a3fdc33286671ece033c7d2803316ba2d145aa85ad00c1007e3328667003d15760199012863f080c18f43d1806607dc5ab8b5d0fb63b7a18fc033063e155406080bb03ee1994331866707a22f0c5a8817f005608f45ca85cb17ba1f6c5ef4555818202ec01981f70cca198c333846d17b611c45ab8be702fe172c015823d17350f46316809b0c6a16d418f80c1006618dc1e887db17e62d5c5c28bf10b5a3c8c3408b3d09e6126e2718aaa87a300cc052809b1fee02ec332866711aa0f421ecc62d0c6a16d45cf840107b10f4622a80c1017600cc0fb86630cce2d745a28b551dbe01e4125823d161a06fc0638892863f0f4418f447780662d421e8c09b07a2103e33380bb0cca2352203c8dd164d10065d085ad16e50f665d08b73165e1a04173899687a3033c22a803303ee014c5ae827d07a23ee47ae8edf08e202945ad80af0d021b1436486cb0f4a1e843c787470e6a1dcc24d857487a300cc5ae827d07ce033c22a81f70cca18d431685b5168a16b41e88edf08e22d6c1ac87f687a300cc029824b11c62c321acc03316ba2d142d6862d0c6a16d413e80cf08f2115402980a508ee2d6c34087fb015e1b1436487a50f421d1c39a87d8863f02ec18f409b813600cc7bb8b4c803f01f40bf801f161d026e0b280ad013616aa056c033018e033c59088dd16ad026e0198475014a11cc22a80bb015a09d40b282850cca199c18f809b11aa2d5a18fc0330cca199c178c8d516a1026e01986650cce026c46a8b54815b05940568fb900663ddc5a3427787aa088679486ac82cb11bc2d540ad8b560bc41428033017611cc23a8221015a0594052827904ed0bc606380cf0c4509de03c8455050a00cc02980af0d921e8439a809b16ae2da41e88f231f022cf2056c0330cca198c3338b51015a2e52110c0330cca198c3338b45015a2dca0b2c0330cca198c3338b55173202b67c2817e814b069c0d58b3f1e462d6a04dc663011b40cc030c05300f21aa4826403380660184787809a80c323c4019c061019e0334019808d02ca02943cd84011761029610181650066018406680c7019e023405286650cc602b420d8b170a2a2f34199867a82cb00cc03080cd019e02340b290570f362e3403d899b15762ea20b2c061018e182c10180ad806618e431688eb065d029633286350c5a198c3338bad17922fcc3118331179e275c4ed8bf10b9617fc5f389d508e21a6c2da408d80c20334019808d08de16ac5d2832f011a11bc2d58061019e03340528ba50662199c0198665018a415c03d87cd01860a3c5ba809f014201d402986390c5a0b7418282fd014e055c203408d80c2033c06380cd00662eb45e486230662080c5e486650c7218b43338b85042e0bf45dd82df127d01860b2806101360234030866308aa21aa030c08d006619943318667044202b478882f100c20cc44eb89db0c063c92030c08d015a3c44030851504ee2f32056c359015a0a3c81d40ad811a01840568ff907b102b61ac86651d82103c019822106b20234197833100662e2405580ad00ea014c31c862d05ba0bf4053831f0df21ddc372817101c6124e0c081b4881f0d6411083310cce00cc33289db011a15544e68b3501c60cbc01980ab015a01d402986390c5a0b7418280a7026e101e37c8777036a1b940c0817086db090c4564359844201845e48bdf011a11547f3806108be11945f38bd517e10cbe7ea8fee8443023433282211e220bc4197846711810cbe3328f2485e30234788806117e62fc413bc4671fb9088604680eb172a11945be8b9e81d740fc7bd40a5975a2e341458b60811b0594046809b1e1e0236052806102ca00cc03a8053065e02347dc8fff015e1b1c3d386df0dfe03ac11082f1178a124c7ff832f00ea199433186670662275c3e7817302e209dc0058181044a08fc12182411dda0d642e58bdc85e308840758061065e01d402980a502ca02347dc8fff015e1b1c3d387410d8a1e9435c80330cca198c1788bc90a2a103c5e38081066611ac3ce8b1685e308840758061065e01d402980a502ca02347dc8fff015e1b243d087350d8e1e9c3a086ff0dbe00cc33286630cce0cc44eb89db0f9e05cc0b8800d00160604112823f0486090413b82f106b22f3c2ff87d107b6136c2b74359964e234c5b842f18cce199401983310f9e276c03a80b708da11ac3e890110d0202440268b7084ef199c33289db0cc6275c1b68bf28443))) (q (q (ReplayFast.packedGroup 6 0xf66335862d0c6e145c274857d13a50f4603a8bb101a202bc36387a70dfe08941b4c23f1e890d665cf829b8a2e086c17b424b8cda19ac33286690cce098c227824b06620ccc14d8bad17e2090c28b88ac866719b433482630cca199c58a8b250a2e22b4350820f05ef18e431682fd065d0a6e3328667085622a44e182430a2e2ec2125c66d0cd2098c33286390c5a199c5c68b13173e2e6c28b842b118e270c53e86a106ce083c17e896884933d240d1807500122bcc5818af515ee015c06884570662071405786c70f4e1bfc112823f04863d14575416589be25f204dc0570dc1023e04d8b9e811b0024046821915dd0236004808d0cce023c331807f04fe08f40108249049608e411f816500ea068c10c8fa51f1a002458082f705360c7e072846d01850a6e31686350b6a00243328af316122bfc7618897160d0596333808f0cc601fc13f823d0496002433586390c5a19a431b8165089e0ccc23a829b16b62d445a68b5515de2d145ab8b0d063e10ac1828b2909e60b9c27189668537023c19984750cd219ac1258165089e199c331807f04fe08f410f80090cca18b431b829b15f62f1c5e4860b179a2f1418f842b0a2e2ccc27984e314f50cce331827f0c2d0a6e03a829b02ca198c047807f04fe199c11c823f047a092c124821f1f1a23e47bd8333063e0d645c18b3b17ba2f9c58f8beb04f20b9c07484e3019602721acc8f90c5a18e41828f8d00ea092c0b286670cc601fc13f823d037e08e411f824906b203a41b48517065d0da65f88be316de2c941c5803b0856032c045801120421af21acc6690cd6113c332866720462cf4585842b138629f41b389688667002417b8b00863f00ac01086390c5a18dc10a82fd09d2050a17bc00915e62c0c5788aeb04f200ec21580cb05e33ea4045429b85362d3447c80a4853723e44e441f78a2e408c1738b88811f023c0fb829a811f07dc31c862d011e0c145c88b73165e0b9c5d086350c5a2e542da84010cfa265a0fbc6390c5a023c18281f7169a2d1459482e70c5a18dc47c8b5109e62d6c271867f12f907de04781f70c7218b418286650c6e23e427982f105ee2f1c5bd8bc5179a2ccc271851712ea0b8c10a8bb485ef18dc31688f909e6199c198832f20460bdc5c18bdd17d60b9c271893c85ef18dc31684f30cce408c28b8b8917c60b9c49e84e117e90bc631c862d060a0024332866715e62bb457d8ec30b7d07de31c862d060a2e445cc8b73165e0b9c59786650c5a18dc47c8b9509e62e7c271851712e9023e04781f705370a6c80942a197160b7c5e0429b843209de00486350c5a198c3338af315f62c0458483310b9616d430f8afe83ef16ac004862d0c6e11d40fb827715dd07de23a80090c5a18dc14d81f704ee2c1a14dc0090c5a18dc13b8b0083ef07dc047427789d2055402e86390c5a050410a82fc83ef11d407081650cd605fc0b5c15502d505fe28b80090cca199c4f18afa81372e8431a862d172a16d42008ff4811f002410c8af4811b086457d406197060b7c5dc4033844a002c0e281731706145c5c4400980123d5446d80098066199433380091f0d007e23a8fe68013007c01980530cca198c03080810012017c7dc808d03ee023c04f80ab014a11c42b7856b138a108404d84db070a0e342138f2316922d445ae8b6b0af20f545ab87311d8e0a6a047c6630cca020401980530c5a199c31b808f17ca2ea45a88b95019a3c8c0bf8077005a1094211845508d611c421380af17be2f8c27986c50c420bdc34087a515621d1c2a2848e811f1994040866704ee2354047429b87ce1884246408f8066014c3328b4916523d745ae80cd08ce02bc36286c90d9a1e943d087770e8e1cd43c8808f138a0e141c68b4f07c60f5426d84e30ade2d6a13bc03300a63c8c5a48f5d16ba033423380af0d8a1b2436687a50f421ddc35687470e6a1e4404789c5005a0e141c68b4f00720f8c825408f80662d742338b49019a11ac2388b5716b6023c17b41f788e63f9a004c66500c200cc0298009013e02ac05284710ade271404d84db070a0e347918b4f16a22dac01c827700d100263328061010200cc33382f1003e018433186650102199c004817f005a103c21240099e9207dc019805316ba2d245a282a108ce03347fe829b138a0e345a783e313ce3d7c00481ee853700cc5ae846705422d14332862d0c6a16d4235847105362d5c1ac87ec83ef198c019805308e640fc4e2802d071a3c4c5a78b4916a22d145a3803907c6033403486ad0f4a1bc47c9406183ee018418f8fb91eee157218fc01f00c23fdc7bb862d0c6a16d47d280330cca2d745a48b55168a16b418f80a51d822d5c35d862106d22b7a18fc5ad00f200cc5a480cd00a63cac27f81c105be2d0c1088b4a853701fc01980530cc6199c060823d037e3cac0f780a51ebe0f9c2aa406183ee3ddc030409b80661994316863715ca0292030c06100662d547f3838b08be007c0198b4904de2d145f4828b168e071404d8b590cca15bc26d805307d202b639183d4813700cc5a28be905162d1c0e2845f00f209bc06680530cc6029479b4061803e199433380bb11aa0182046cfdf1ffe2e32030c03308ea029423780ad08aa03043318b4916aa2d5c5a8826f0119007e01986650cce3e1c04d866b0cca19a4331831f00c23ee4140801f07a2) (ReplayFast.packedGroup 6 0x3b606d866b02d5023e022862a80c300243db403380ea0234004866503463d24019808f1d8203b45808b8317562fb45f3805708ba034431080af0d8a1b243d287a10e8e1b540bf814502aa057c59d80611f6105fe06d805b037a01042b8822481db00cc0468665011e3b0431c862d01da07dc0bf82fd0702092e13b862104962e1213bc667136629141b3895a84970a9431085f91776092616f895e82ff0234019808f0cca3b0407681f708c63d240d180750012199c0bf824915e63b645c2805b01b6057c31081bd008215c403883dd09221d3439386cf081e1f5c1af8800849301d40d1808d1e9200cc332808f1d8203b40fb821b00ae118c3328ec11eb602bc36487a10e6a00243328ec11606015c2318aff071616b41eb83e5160907de31c862d16ea09dc17e8ba305be0dfc12440ed9e92068c03a86630cce2ecc5c58bf300ae115c06880af0d8e1b243d387a10dfe1bd40fb807f05360a845e0837d1e3203b40f6422580e20f7424841f780ea2e847e481c5044a08fc1218f45164d05fe10d800915e63d6c5818057015e188478e40eb8012198c3338af516060cc42e58a3e811f00cc04680090c7218b40478b0117562fb45f5868104360bf45dc806106fa257a047c033011a002431c862d07a205fc04780eb160e2e2410d82fd177e0df416f824881d7118c7a481a30c7218b428b868105ee0cbc1828157043601d43fe86650fe203ac38c80b5015e06f436585710f1e1dcc2ac408f811a00cc0bf83d10cca198c33383d9011e2e245cf824b0662172c0fb8332811f023401983d10a2e2f3c17b808f16e50f660048af51d862f3c58343d19e92068c03a80090c7218b45848b8b17f2016c06d80571e22145c17b832f02be083c16e830516e23b740e081bd030207b42b886f90eee1b943ba816f0aae039c26d813c8537002410d8b0884ef002410d8af6811f0234019829b07a20f64019808d0cca198c333808f04ee0cc42e5824b03ef07dc4eb43d9811a0a6c0198333011d0f46004866d0cca19a43338b0917423f245fc820f0a2e097c5b8837b848222b214dc00915ee2dd45c684010495092633e895e83df015c0f740eb80fe19b433486630cce3cc411c4033811a3d240d18075001219b433486630cce00cc10f807f051608e411e823f0042071c13380d501d6030c124846f16022eac5f38f8d0436034414d8bb8849319a4336808d0cc600cc03f828b0cce08e411e81c704ce0354010823f043e3d240d1807501d6030c23784751f1a05fc124821b05ee145c5b48bbf01a20a6e1be8f2084930a2c331800915e63b0c7ad903306f505fe004829b15ed00ce0468f49034601d4004866d0cca18e431686690cce05fc5808b8317562e6402b81c50662092401984750ad63b04203825f041e0bf45dc806106fa24da019c009160200fc1988b8300ae2eac7a481a300ea2fac01987a70d8e1b4c1318be706da05140aa815f16763f6c7d8436d81b6016c7bf426381a2116c057424997322eac33686650cd2199c1318b1f04860324456822511621bfc3d386c7015e15445f58ec117ce11645ee417f811a19941248ec101c60f64200833302fe016c01f81f705ee057c7bf41f7807e100419886651d823d240d180750cda19a433385171712015c01987a70d8e1bcc38f836d015e07dc1be8297177e0f4405341f780b60cc407186651d82068c331866713623fb420181f7134a05547d1807086db1994760845f17c500ce03a86df0dfe0da4019417f8cca3b04004817f160d0cce198808d1e92068c03a866d0cca19a4331866704c60db41998243019222b43da88af0a2e10145c480af038a3f3a1b6c0090cca199c761836d15d5100619886651d82002433686690cce2bdc5d8851705ee083c12f8b63115a09147a28b1487b3038c3328ec11e92068c0048af5171a2dcc5cf805b00ae118428b82f702be0f6401f8f7e87b3002457a815f0cca3b045cf80e300ea2c4c06480af0d8a1b1c36587a50f4e1e3c35c86df0ee60f640db85710aae2e7426e8b9487b3032403a818102de083c00186a1010d0f461b088b1041e097a1acc6cb015d0a6e14d8bb0849302347a481a300ea19b433286690cce09241ac8b8516e62dd422b80d106620f4423a856b07b2101c11f825f041e2de41be87cb1e410f665ba8b73170a19b433586690cce098c2278b110856090c45443d196e60cc41ec8b8886b302341248f49034601d433686650cd2015c12584750ad60d641e88331038a101c11f825f0802089410786ff0e0a1e9c3bb86cd0e3e103c5dd837d05be3fb2207c4570d55101e01f807b01b6016c33586691f4e02540d7844907f201c2200c1c50662015c7a480750cda19a411f825f044a083c3808ba30f420b7c7d043d188ea19942b784db1e92068c03a8b8d17362e7406883d086b311d4332856f09b615ac2b880571e9219b433586690cc6199c131844f08020cc41ac8bad1642090c45788ad080622a21acc057034601d422b8407162a2c8c06880af0d921e841ac8b1a880f115c19880db00ae016c0d180750cce032c21580af012e22a43628243048a1e945988b630e8e0554021848b07ba01c2200c4750cca15bc26d8f49034601d45c68b1317362e7406483d188ae02bc3648b950f420d661c583e51f95092e02b8f490346092c1ac8331038a0f645f8845707a1)) (q (ReplayFast.packedGroup 6 0xb9c0b986d70f1e1bdc02b826f03da070414bc2131b49080613782011a2a0b9c0e2807700ae034c05386f50f421c04113823f1e2d08060e2807704de061e198822b0e021e8437a805704de029c10d80ec82e7068c02b82e71f61023e01f80d300b637346b88d2500ee0cc40d18055030e028c0688df91bf6080438081730f42051439a8071011e0f746f68df109c20e1c1ea42019a4a03a4198807701a609bc115822907b2070c14b81811b3e1c9410780ec82e703a402a87010e0a1e843bb86d50dca04c40b984db09be144c7968dfc830f349407481a31b9a0cc403b826f030e06040b686e30f1e1c0c11581c31b3e083c0768dd906fa1c920c3c0d304de3e9c1ec823f0dfe1e9c384829f06fa086c6ec406d8402061c6f38e271b0a3834644806d1a9109261e78e7a80db01b40a48e8680db03a40d080cd038a01d4136805706d2089c38086ff0f421e9c35886d50d8e01b409880af078e39ea0c3c201049237446e68c551ae2349403b8331034603a41e88173030e05b2197c2111b3d061e0c0805300ee09bc04180d507b21c043d086d5065e0dec09884b30a321d943d586e7030d0cbe37f87a70d8e1c043d086d5065d0f6603b807b045608a40e1823f1196367a1e8c33100ee09bc371878f0e060da411443c186f6068c0668053066209bc7d886d10f4a1ab402980771ee61ddc38287f304550dfe2a6854b0f520dba124c201049203b419fc0d505ef064c13bc15b0369092613c8057049235d403b81c504c7029c37a87a10e023d1411f8226849309e402b8075067e068c13c82f71c0d080613b820104c603b41248dd11b9a31546b88d2519aa09bc03b833100a603340d180e9006a090c11487010dfe1c143d087a70eee1ac436a86c70d82021c0c0815b065e37f40dc85791bf637e40a483f100cd0cbe066805304de02bc2a5837b0261092617382491a29098e13b826304ee01d40d1832f1ba2373462a8d2519aa09bc1988053048608a438087a10daa3ec41bdc1491bf50cbe0d1807500ae09e41978c6d1c0e34cc6728331038a03a4063803504561c0437f87a10f4e1a7c37a86c7002207cc057836d879e38ca197c27900ae01d4197833f86620714199c22b1f6e1c02197c27903460bde17b8d2e84ef379c7138d851c1a32246a48cf300ae09b403a81c5019a068407480350486089c38086ff0f421e9c34f86b10d8e004403480af078239ea100c2770402098e6b88d7b198a35d402b827900e6090c3ff420184ee01d40d18263034601d413c82011c0e34cc19881c501d205cc14dc24b0455080613c81a3053603a410082f798c60334152c8130543052470c420184f2015c0d180750662080214dc27900ae01d46978cbf0662029c12185fd045109de13b8d7105ce345213bc07503460924131cdd11b9a349466a826f066203a412181730452092e7a686e28493068c03a805704f20b9c6998c211a5e32fc0668331038a00d4121822b0e021bfc38287a10f4e1ddc35886c70e121b0403480af0546022c1ee845508fa109c6ae822581c61292100c0a702e63f0437c41fd828e07de0d082e3102505fe703837d1c1505a6076816902fe14a44a8898506be24fc1a283490ce618f42f1417f8ce219d42f183450c7614b449f895106be2612076c0ed1a4a0b846ec416992fe26744ac852d0a520d7c31f8675067e2512076c2e705be34f2075c7a50db902b6478801e814b01cc06482470076021a019c01111721be200fcf77001200cc00f820715dd007e0198009014a00cc10380ed066202b40198fb9001219943338af701d6007c0b481fd15f20df44d5416980122bdc33686650cd2199c578825f06f5007e004801f1d8503ae0048af71602199458483d91d8203aa076c0331f7200241038af4815b00cc07680ad040200245809007161103b601982810cc616cc30940ad80663ee4004820115e902961038afa80c328dc11540338cca18e4316808d00662d345aa8b49014a3b040568b5d00c20bf45a5837d049502b63328ec116ae115c5a28057169a3d2423a856f09b62d645a8838b07ca2fa41ea828b0e4607145a340a580662d145aa8079011a2d345a486390c5a2d6c0528b5d0d02018417e8b4b06fa0922052cb5b00122bbc06d8b49168a2d3431c862d0c6e029403082fd16960bdc1be82df12be15344a783fb1ef213b2052cb5b169a02945a280571e922d245ab82630d921e8437a8061168a015c5a686390c5a0bf45a5837d05be1f147d680a705162d1a030c00904362bba019c08d001201d40198afb178e2dec5d2805704da02b428a8fbb01da106c068862102d2103c03086c50d922ed43d287a10e8e1b540bf814502aa2ccc1718fb082d314545bd86350c5a16d45e28bd10b5a05a435d40ed80122bec5d28b7b179a145c0308bb501da05ae1fd8ee8815b2dec5d2800915f605ac20d8bcb015a084c5b240ad8cca11d42b784db08ae09b402b81c1178a0e2c1f280ac82d72e945bd89c9179a145c0308bb501da05ac81c8b9082d72ed431c862d05fa145c2308b7b00ea18a433281c502d619844c08a2106222afa0b5c46f16f609b402b800915f6199433186110b4e3cac064829d162e254401f82e306da055459940ed979a27240048afb01b609b402b80751792098c36386c90f4e1e8436f86d501da2ccc07482e302de04bc0c081450369) (q (ReplayFast.packedGroup 6 0x6d4246c181010e1af43008065084305346fd438186061082197ccd5065e0c0e064824304d601dc0e182270836154c38486930545066e0cc819b0ced0bce1c8838f0c81096e024825b088e025216bc1a50cd50a6e03287bb0b7d08061e88c550402367c0c9829a854b188422e848c8537012406a8b8317020244049829b03750806066826b006e09040e182270e021804032817f828a1ff2036c06d05ba0804355801f00da08041818d750d8e337415280c91c1a0b740578c63006a0b5c705817f093e1ad403282eb829a38620cbc0e3094505fe00f8e0d19ba0a9463182d702fe00d40648b9704da0b740f681bf0382369417586a7047e053c077804d027a196c17e82d30b5e07a40ca81970b4219da175c181029e03bc2d786c902790b5e01a80c9034601d4136805705ae1bcc24f8f430d6a1d44034845507ba0bac6d285b50112109c23d82251c2d0bae0648f3b0e0e09b41238ba685af055c13682dd03da06fc0e08da50b6a0e0417582f3006a01740648b9704da1a9c11f80ef05ae013409e81e9024612dc32085890b0e1f7c01845b5830216d2057c297019209b401d81c1048e07b43798f43015e021a152ce0d05f634bc16e8075034603a43678c63019209b415246cf84da083c09a8da48b6b03bc2da43038402071413686c700da0b741818cc50486089c366c7010d971e342064303838a09b4181822b044e0cc41218cf28d8f080403682dd0d560f44100806d0d8e35d463180cd04da1aa470681a305ba0a9469746c784021b1c03646c98cb60bf2363c2dd038a09b4362c40d0de61aee2a986b186d2089a355ce271af6381c13a8331038a0f0611583038e021e340f642fb85f618cc181436b83e23e541eb420180da0b746b88de71b9a374419882750782335412180c904521c0438185531f9a18047e887090d820dac1be8dd902b6080462a80350d32021c0c081b501c637e4151848100d1080666a80c91b9a090c6b88201041e3b746cf8181038609221e0cde71b9a374403682dd07a231546b883c11a4a1aa60a787fc86ff06ac1bf441b84d6106a124c27504911a9e0398f7085e301cc17846a580b23d7a351c0731ee9023e13a808e8d43033c473409784f2025a34fc6671de91a6e22c905a8d3301cc820469784e62032205c0091d8501a6029806880cb014c032406b80a601aa033c05300cd05b603a816c83db015c0f6408b80e6022a113c077044d05be03a816e87af01641eb408780e6021a03cc07908150f5602c83d487b701641ed417180ea05c20f9c05703e507c602b81f082630154098413380aa04ca097c055025d102603c8408811301cc044422b80ee08aa114c077045119f63d0875e8cf71e8438b466b8f4a40122eec7a50bb919a63d2878a8cc31e9439f464d8e521c5231cc7290dd918d63bc87688c571de43ab46298ef21baa313c7950f11188e3ca877c8bbf1eac2ef461f8f561e1230ec7270f25185e39387628c171c9c3a646038e4e1cba2fec78f0ee517d63c787608bcb1e9c39645e38f4e1bba2f0c79f0c4d177e3cb862680231a9400845dd8d2e00421b5c331034609d41b5440d80ae10322dfc0e900aa3cd22dac2d7009a056c08e45b38caa3c22255c07f095516be0268ef28b57038c769441d8102107204cc07b0131025603d8094883f020420f44238102108a2d4c6630bbd07e602f81f8847b01fc11e423580fe08d211bc07f046d08e603f82388b4b01fc75d423b80fe08ea1a1c6670685149e33285268a57198c2f145298cca14a2292c6650a55050e33285248277017409d414180ba0502038c05d0285016e02d8070812701ec049409180f6024209fc05d027d04f602e813c8aeb19142d244d98c8e13622b5c6630bc1157633185e48ab3198c2ee42db8c920b6a2aac6430cc10d263338348868b199c1a243418cce0d020bdc07d02f505e603e8178815b0ffc056454b82a62c62296c6491dc5146602f8eb48a2b002458244ff80122c0a24dc0091601125e0048afe88fb002457b447780122bea1e8c19302b20f42221c4430ced10961488b668843084c6cf441b892e089a207c05d02ae04ea203c58d006110162f486768803110c76243d181aa06d2036c06d078f053c199c05d11990a6e2f882591d6d055602e81550275098e22c8e10849301dc198822b0e0a1ddc360808f0006021a0c3c2270e0a1ddc3608493010d02be0c08edc814f090c1208cce811f01dc0d18331053605b2036c06d011e379c7138d851c1a35240e280e9034201d41368057030e33cc0648243044e1c0437f87a10f4e1bd436380af049236dc1078e4d05c6029a124c26d00ea071412182270e021e8434f8057007620341248010830f061c10d8e4c830f0714136805705c6098a047c08f1af637447038d3300ea068c19880e904f2071411587010e0a1e843bb86d50dca05cc0b6814503022b5a047c26f011e08040c38d751a5e337403a81a301d20b9c09a8da5041e382c1e783c6826b032402b81c1007607b437c87770d9a1a9436c80af002204d41e68e10830f09bc03b81c50666061c68a433385ce071403b805704de0ccc66282430d4d0cce17381c500ee015c1378331066508061378dcd1ae2349466a807703460cc4074824304521c143bb86e502da060406d81590369023e04782011aea34bc1e3821b1c160f3e0a58e18878f) (ReplayFast.packedGroup 6 0x379c14185a11b3e0f440508df1006e070c6fd83e900d61ab447486b08b430a0c06b825105550f460c983d082ff064c0bf4441838608346cf44258412367a1ecc331034605b21e8c1b5006e0e060a785a11a490db610b801082ff31547678d9f006e035c5c18b8104ea0cc41ec87010c0201940678df91e8a011c0cf825502fd0cfe15e8346863f15ac4a2418785060c7a0bfc2570ced04d636c80af823e049c07982da814f12dc785406d870e0f52024c2190023061c0248d7b1c3e01b40088c6d029a38f2008c01102fe04d2008ce0702fe3394020814501b6016c0578dd100ea00440e2827300ae1d447e680a6815f11041fd8e3a80db01246bd8dd1030e387c03680af067e31b21b4c0ef00e10cfe70386a71a6609cc1b480c50146033c0638e3b19ca01ec19f8e411c6616b412786fb0c3a181c342860c86d30da46728297806a0a5c032436980ba0714139805700f603541b4836d1c7e0a4472085ad1c650db606a807b00ea06941b6845508d20e021b6c6bb1f7d0da61b48696867f017421242978d5a3cec100c33f0819058e16e840c826b3394065816b1c7502be0248e07030e387c6e88d7b0d4e34cc1e880af19c900461098dd1038a01d413980571b5a00ec122825907f2089c0b18e331c5e3f341c38010815f071413983c705ba10343798553014f089c12282131b5901260c382010092382c05380af05d6318a057c3d119ba382c1e780ae81570b8c2df40a78092029c06480cd19ba0f4463140a780da08040c380491c1635d4136813518c607dc697829719ba029c055814f1c16318c01a80650d5a3cec794826d03ee34bc19f81ed001e03bc09e84db1c3238441f483d4814f015c13680751c16318c01a80650d5a19ac79d81f71a5e0cfc0f885a708aa384423380a71c390cfe16e83c6852f01241008d75030e382c09a829718c50a461488eda865f161c295429784da07dc3548d2e826b08040248d7507a2337409a81a1015f02bc697420f85c616fc43b81f0826b01241e88cdd0402061c6ba8135015f0f1c16e80ae826b382c03a826d1a5e03a41718135052d012610081c504da083c12182270e021e340c380491b02103416e82e3078e3452107c201030e01246c08cc5038a09b47a287fd047e053c1138d150e020b8c365418780da0cfc0c3820f1ba10966122832e841f381c6bd8ce5043631b406380350a9634cc0d0836d029238f20c3c20104da0cfc3728d75198a071412180c9044e1c047e686010d82083c61a803500ca01a434c8259028a12040c380e31b25083e1078afd1ad6060419746e584020cfc036804919ba086c63186e505421bba372c21b18c6032413686e50ddf152c69746e5806a01943568f5100ea015c0d080e9053604c433582dd0dca385c071815b037a15e470c84df1c351b9622e86ab1c3908066b882011b990db603a80e904e6071402b80650d5a3cec33585dd06da093a220c4591c65067e06c819f0882024a36fc02f07710f4e32186768703030c1488e4084c300ac0f440a785221862024c049014e08040368381016a038c06681c504d61b7c13083d30dda090c01a822704b21c047e686010d8201a4240869884c303340e280770a96098437246eb8bbe1ab236fc0cd04d6177c35680651fd200d468183f11a09177e0e286de8703012405380cd04020714135806d0bbe05140a7815b0da2090c01a83808bbf07140c385df0dd61bb6675814d1a091bae2a586e5997e1b8e0a48d048bbf07140c380cd0bbe333c10886d1078e0b74206849f0d6a3fa468283e919f5061e066826b00ee090c01a81868dc31ab436fcf3b11d21b760f6822b05ba16ba125c16d049608aa36cc53d0ced0126053820101aa3e2402446d5839607a2363c60100d1012606a80cd0012071413587fd0d8e01240cc815b1e8a064c0a7823f044e1c043008fe90dae1a9c59c8d5f08020fc436a46d781aa00245db8e6b08020fc473442a5819a0fc415246c78bbe056c6d886a7029e347a2efc0cd04d60904246441b8c92190c19543038bbe1c3a053c201014e0c0c06880c9180e05ac6814303838a01dc1818261180d0f4e0e2826b00ee340c7348243044e106c18786cc814f05fc10083d301921b1c6038213014d0a761c383d6814f03240e2826b04ba029c11387010f1a07b416e829d078e1b4214ec15f10160a744074401812610040dd46d59cd21a9c6ae43d384021b1c1e94261848609821e9c1c500ae09ac03b8303180e090c34b82270e023f347b4878d03da0b741e38c21034203a4098875107a6326a181c21306051b4667586a7197d0c0e0e280a704b2071434980770606106c1218cce84c3106c349825884bb0984339825c8d8f1b1c10046cf81ea3c2a363c0d5032606d40ac815b029e31ec3538c2084b309ac7b682268333012406a825903320242355c29106f1110e59d8b3908863572353c2e30b6b103443b85be8b5f0cb41b945898c023fa2246c1c3006e0e06113905f00c90cbe01d81c3010e3bac113430380ee09040e1841a840301b41008cd50192090c135832f1bb20e0462a80350606051403286b50e1a0a7e1518693053d0c0e01a83031b3e03241218b831702162405880b3016a16d469280ef078e04f417c848d01de01342d781b91dae12dc29b81cb0c8213641c880308b6b00d40a385a185360b741bc4589806a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3da43c68173040232fa035c00b0136033c05080c502fe00440768283008e3d140c983d905ee177c0dd825504a2024c19f86ad0a7200dc03581db0dad03b6005809b019e00240bf80a1002207147a28193047e095c12a82270e023da43c6840d05ba0f1c0ec827701da05a213bc15b0372106c76241d99d0a05cc6ae409b8022026c005817f0022076413b80c505ca31ec14186a704a63082172c54b06fe308213bc283018a05640b1425b896e13620cec255033a2caa0edc6a708850766008817f001602840ed81c50142085464481d906620f1c115824f85ba1b320edc219015507660e28c8918420cc40b987d3045502ae0e28c8918f6023619882df0781002e0bf8011001635d4046824f03b6382c0ec8cdd006a01943568f51015634bc14180e104a7053c0b141d98326076c7058d7517322e5c06b80471d9e02440498da5047e095c12a81c1006e3f9435686af1ea2178c05581d91a5e0b2407786d90249076e1418d750a9634bc0d080e903b6337401a806505361ab416e80eb04a60604070827683b7152c69780e903420c1c141807500ae035c10480471b4a070401b8fe505361ab435782dd05d20b947a880eb0bba178c09884b503b6094e2d7816c83b70604048823f03b2076c16685830605093e046800b02fe0044706827906da382c16f8187041a36920a9c18102a603840da418783823f943dc81ec82c7092c0da408d8016004410c8c62801705fc008808d0016058c0c38cc5006a0a0c13981c50dc201920c3c0d702c62d4c00481870d5a3f940328d6b00723b3c12d8d8a830f0a0c13985de82c7058c10b825282c7085c0b181a5050609cc03d824f0bbe1ab47f483cd00ba12340c3836505d912362d08dc4879b168419f436587ce08346dd42ed8b42370a127c28304e607143708fe482c7058c12782538506002413980e10bbe1ab40328365006a1b4458e8252849f0714139824f04560cb417643659fca019401a8cce85db0bb414182730bbe0dcc10486ad05ba3f942da8d1e82c70a0c13986eb01ae01ec1418fe502c6085c22a80c300ba123419f400b811a05fc008800b1b0a0f3430e85a706ca1ab22d3c5a719891ac62bc81bc8c3b0234005801102fe0f346c28cc5006a09cc0e2824f00ca089c35682451e7635ac20682df041236021e6cd85079a0d943568fe51ad612360c98ece86cb09cc0e28f3b11d210341b2822a879b361413981c5079a360416f86c4879b035c6c282731f1634540c9815e879300d41f6842f0703019c14bcfb301110a460a9811c82bf055c0da400b811a05fc008815f0016068c14b81a30521002e008817f011a057c13981c50016093c1158331052f0a5c679424f84e601dc02b87010aa618043c68fbf00ca3fa41278035079233ea005c01102fe0234005829184e60a447a241f78bd214aa005c273038a01dc02b8331001608ac0c087010aa63b3c300878d1f7e3f947f4824f079236ea0afc273038a057c6a48331001608ac0c087010c023f940328d1f006a0e020afc27303ee057c40982e71c9a03a41e682091b6d0f36139881305ce071403b8057006e3f943568f510cd6177409883cd1cf50e067678cbe852308fc128848d1b6d02360bf8011011a026c070821904e60e04610861d00ba0a4434bcc0704b2083462242538506053c0de81b50a76065433b825305550a46141807b018611540b181a519520a446558c9b0b5a183434b461d83021ac21c0c37f0d4e31ea1bfc155030209da19fcd1f0d4e36c2176c28305d90c7e76e824b86ee0de41a7833e82c709cc0e2807700ae3e743a8878d1f9a1b720aac28304e607140d080e904960cb41b982dd0b69023600880e10022023404dc219186902360bf8011011a09cc0e2861d02aa3224198809b045630843808381078d0556139825906fe09cc0e28331011e08ac07387010f1a0c7c0b181548c3b09cc0e281810c3a3224198822b0e023da40b98c210d63053c0da461d8c3a085472686a71dba352230ec273038a0cc411587010f1a3b7418fc215063d0236046817f00923224603809b18420f660a78f3e87031e340b1437f841636da046c08d030205fc13981c500ee015c1bf8c89180e0cc40d1807b04561c042a98f691f7e05cc22a8c2100ba030a1bfc17f04e60714008837f19e60cc411587011ed205cc76e8cbe86ff09cc0e28b2b047e089c3808f690f1a3b7410a8169063f03b420641699a9202ac726415f834606846a4408d830205fc008828504e6071403b805703760c7c2bc808d191232ac6548331034611a4030408d80220a140dd8579036a0234139807700ae3b740af82fb070233cc6848d07197e0cc4076816908d20dfc04b431f836a00441428077063e18741c08c8907b232aa1c0c2a916550c7e0088e85194a340c1c083311dba057c12a825705f603b41a2831e8c3b01dc6798d0907b30cc40d1845d00c10e066528b2b1a0505fe0088d71009231540bf8cd507b20e0414180c7006a038403286af1e86021c306c23f0555181e2bf85988b4f00d403243818506031c01a818101c20e040da444181c212921eccd711b9a012462a817f19aa031c01a801100ca379c19882750d5a23a4220822a87a315e40dd425b84b6066a005c00b0d5a01940018005011d002e198827501d623a41ec800b045505fe00880d7009231546e68d7102fe) (ReplayFast.packedGroup 6 0x1072302c34f1d79178e02a81a90ea1178626083950c8102ce05980b1071a013c01845df829e04f22eec4730bb20e5420f45d1896e16d632d86408b5f195c19085548b4f0e842d0c5810b29165e1cf85948b1712e42bc806b0a4d160e32d84e88a97012c04c42538b02165c12987808177155405d80b9010201fc31786530a9511467288d4d05c637aa115c399045501ee31885548093020403f804900f600a400a85e908a115762f085518c56132a2a5c6190ab91146228844f09320eea28fc6230e2513ce15782cc896b09141208ce0891b33241218da888f716042cb4425810201f4298842488870b34220c64d0eb1109625c852488430ca4200441b8c461652206c40d0f920d7c3e2440d86b60d9c3f54407806a019c7d98698880319542aa412f8f7604ba1ecc1cf03a219021e8c64103a20d1a1e7c463071616b41ed433d867a05e21e6c539087219da021c04300b50f061df83c10d0a1a2452143c195d21a4c52343bf8d161a0c3478a44841712fc10543b58b0216621b2c365018601f41a3437f8aba17a420e437b806a10ac044436f8a2e10220b6c1a101d205b217bc03b05ed0db67d9808686cb01fc14480c2867f0a0c1bc432f816a0de218fcc290b9630820e2c243038a3eba0e1c1c3048a3eba181c26b0386090411342f78856091c0458f6f05450bb611185f91c1d0bae6ee82e11a510ba62bf859685cb14dc26c42a1897e149a093c0f102f104860938017024109de25c8f0a84eb0a241bc427389721362131c7110df909661da801b077d0956025843b071a0eda129c64d059509462358224849f0adc1a342498cb613ca115c753099508561d98574841705dc29342098bca1d22100c34d0ced07ce0d880c283b7079416d41d98d3a1b9a0cec1c7046d05fe2c085d082e312c428f416b80f6410a0b1c5330a49057e025809282a7057c0d0815282bf057c68881a91b11057e0d381a3035634620aac0e307a1054e0d281a31a9904d67a1873281ff0f5c110806881bb0374633827d18e503b62c5855881bb09c41378c8e815700fc04940a181ee05e204fc5f108a1023e25f852f0abe050a035c0f1031205e2024c5e7065d00460bc817d01fe050a005c6170db50026008800b001201246e6406181821292024c06118c601241758e0a80930184631814500922e645cb80cf018e385c06e8cdc809301846318d7500d6337401a808f1a5e152c1e381531c1a0b7413c82091b4a07040f680490de6127c22a8f430d6a0224034842707ba11ec2208e16811f01841508c6280d7038417b4061828a2e645cb816b1c2e0184065806b19b901861058da5038235d470b82151c16098c1e78d2f078e0b740248e0d05060c7a024c07500ae09e40d186788013002c00880a10092031404780cf018e027c0308009028a1bb47a28193008e095c12a8251037202bc3238ec480c3002403080ab198901860048273038a02ac3718cbf0a960f1c67982dd00c102ae13981c51e8a064c11f825704aa089c1278276813f051479f8d02811f012400581450022023c5aa8b53186a01ac0b58cc50196364a047c08f00920314050800b028a00440b180aa811f012404f80c5014209cc0e2800b028a004409a808f078e152c0af8215037a0b7464481930662301c11580cb0e0632947e8857906de19fc654408f81da012406280a100160514008816b1842058c07481c51912124c04740ed8092002c00880c5028a03b40da819302aa05c40a58eab019634120b8cd5d019632fa0aace69019633aa055c219015503b60628215194a032c17b8c06811b163c203406186620f02024c049014209cc00581450022018404680e1036a06040c98209198a09646b5408d9b0205346ca406180220384005814502c6004400580a1009203b410b80e1038a05140da81bd0302064c2bc817f02aa0f1c16e819d011a018467582850c1a0922030c273038a015c19881a300c208ac38087030f1a3d3c7e881f302e20dbc2a886051d6105fe074814902fd03b6008800b01420124070814502c603b20aacd3d029a357a076c14501da06740e28057034602340aa40ed81c209cc0da8181032603b413981c50662023c11580e90e021e341008cbf04b2082468f419d9c9a0534743417f811e3a1a0b1c28302c503b610480ec82e714fc33b416984aa19da046c273038a02320aace4d1cd2397c22c80608093004407080a104e6002c0a28049036a06040c98696815709cc0554135842a30d2076ccf304b236da050c04918aa2e0c5c0800b028a004405080cf018e37e466a80dd9e8a064c12b82551d8a06e2050c04918aa002c05084211bb10286008800b009231540a280a119aa03b40c081351bce152c06e413584ea096421240ed81c2057c06ec37b1a4902860708f3e81370d4c16d406180ee09d4198806080d70374020805b042a082c0ce8f450326095c05781b901263b141d885390891002e008800b018a01ac5cb8b990136318c06780c71c2e028466e409b80d6002c04d8cdd019605ac70b409b80d62e645cb800b018a004401f8215033a3d140c9815904ae094409a809280d7002c06280110136002406780c700d62d4c6c98cc50143011c7a2819304aa1002035c00b0136031c05080c502fe004403580ed19e60a0c0aa82530da105562a5815b197e06d40c0815481db0714198822b0e02)) (q (ReplayFast.packedGroup 6 0x17fc2fc85bb156d0bf629d871f0ade11d4238845509320f74213857105fa3abc7598ea701a20e2c245840913761d2217ec53b0e3e06c42b780c108ea0aac72342999582235c51282990a761c7c0d8856f018211d41558e470bee16ec55c422b8e420bf4387873509620dc432b822b08221f7c344879313ed0dc639a84b10a261c3c1a78643098e05841b884110fbe1a2450a89f70a9a0e84265851a8fbf1e4c53944118d261a143c989fa845712c4289853b069e126438f854304ea15bc0b0818b08e2146c225822b0ecd0dc629d84990e3e15bc0c584710fbe154217ec7f305fa0dc420887f08fe71fb43f8c7d70fdf1a243498ac08faf28943428a2088230d3c2e7870f02ee08dc0d88021018610442b085348acb127424a80c2835b0d3c3338177097e1fb40d68237068e196c32483d885971f5c16541ad835a1fb21b2c6250a3506b60ba834f02ee082c1a182370aca0dc400c8021035a0d923f6c34f0fd705dc13a47e994460c244c147e383ba078c01847df8732112a3eec6610d711f6e068862104e22b6a220c44109a11f661d183a114951f5e28f83b48bfb1d7c1da435986b217f42ab4175869e00ac0ba47d3869e09d22aec3a10ab914fe29f825a8fa3075416d478b8a8e152442943d18cce0f4411b474d88261f12129c1d704a51686268875f0b41100e20183a3017e1d343aa81610c4e1e2c1a344c78cce08dc1a3802b005e131c1ec450b803200ac09144fd8a16293c27e883a8f9f1f3c52c84f9107d1f3e27b850710a9142e27d850b109509d61a3827506851f36238841e8f9712c428d47c9956612c454747bb8632205440b831110351ede238856c8f571eac3db401d80fa00741a247b98042074c11880c28b9f01f4013823686330c643dd87b88b0b16142fb85ce868b0d0c1a2807f0f8905d60ba82368f8b0b0c16280308f770c5c184831510491ee64ae830b10690c661868319062e207a3dbc98b061228b23dac0551ec51eae186831712a50bf632b82bd069e0d041a181cd02ea0bf23d4c18902f50c16023809084e714c413942fd860a0bf4191813c8f4f0ecc26c47a5808e035c0484237868e0d0c14482368f4314c425c84d90f3f0e343cec04f07711e6e34a88908f33281404288be8f2f0de41a0479589621e4a2a8c5510b411e4e1d085a70aa315443bf479183f20872302c6670c091e3e53a868714c51e2e10f817e8887110c26946d18da21dfa3c1c3a109a51d063c1868f0e811e26235857c8f0b0e8c2ca4783913a1a2444547818c72060a3beca030d122a1a100c6670401160e2c184ea8ef303c408e47778eee1a243418a228eef28943478ac28e1b1ddc344870c8eef28443478aa08eeb3e3c3448f908ed31da43b9c68d0d1e1a0c51747698ed21a2434a8ac88ed3291c3438a2c8ecb00b400d81228ec7130401841ad835a048a3b0c53907a51d7e315877e8eb3038c25447578bc226f23a8ca9b0bf62a523a7c5f90bfe29aa282c5f90bfe2a5a27ac50509e91d36258817109971d3c26547418d06223239fc64307811cee344868f13d91cd639a8a110d0a283239ac6890d262a7a399c5f715311cc639886890d2a2a42398ca0b0d0e2842397ca170d262ac2396c35f139d1c3e39686930d2a1c3a396c72d0d0e1a14515472d948a1a445174729939e1a4c4d4472787423bea392c6930d2a24b2391c9110d222452390c7210d12240a37cc6f914dd1c865208a3c8e3f12642be4719860e1552131c30704c51c5e38882cc8e2b1c54342869312311c56499868912291c3e563868914551c363418a0e8d7703c409244f58a0613d441e464d819e193225ac0cf0d75123625a848c84bf17ac12f46e580761b92375c0570dd5162e29b858a8ba3191c2e8470585062c3a1e4c0cb079114d629a87048957115c25540498a720122105c53504151a660638698833f011c0cf45a5850e1692002c5ad00091c160bb85288d4b1a94382470988ea0a2c0614705900a1a243f146a58d0a1a4c3f442fd857a0bf22c1c583078d0dfe1bf85a8800b00143524703809a049237fc6f914da17dc53846f98bf617e4534436d806a0db237bc1c104f207b2055c0d301551bd602080ef02a2047a255c389085210220e6c1cd09550db6063836d00c919e62f4858d082a1562309c01b071a178415a86788c231844060861284bf08bc12f45e580960242104c3eb085e00f40658459070e082434b87331f3217943a583a50a0a122a104c3eb085e00f406584f909fa0e94104848a8d8301141fc805a8cff16b433f40bf8962132a011c4b10dd9004e05f8023002610e436083b88acf144c2b346f38a4605ea378c1a909c604c2377c3a109ee3a42376c74509951bae039826d01924092372c24701151b8e1f18d528dc30f9c736449b87e2398214dc035053507be3c681ee815b02b424d42d585aa19da222c0351e3505a6222816881ff105c2ac400f87161022002c00f000a03fa1d3c03900ce0e9c2f286ae8dbb15fc2ca46db8d5a3ca41ea4135826a022236bc5ef0ced1b4631584d28d9712dc27746c78cae1552362ce0109c234aa360c5e7083d1aee359873707ce0f5400380668d4b1a940f746b58c7618fc0e946a7869a0d0a34bc38707c20f52345c1c10cff09ec0f7467982460474329c53f09b1193624586c70e95187601f80d300b5185e21d860d871a) (ReplayFast.packedGroup 6 0x1e9a32bc4750cad157625f855c80ab014c02a8059183d20be25b865b026e13ba416c52f0a7605ea04ac03f01290a4625b84d9009e0a4240ec5371037013c26c429f848e03243c6870b053d205e07880f50a4d1a7e03f828b0d3d205651d89af06ce255a002c4670009204e0638068901f038c2be472d942a1cb4558480d80560472098c0e90261202e177811c82df03a40b7480587b208d2400c4710c191ffe289817a8fa7168c3e947fd89c21432148c0ef05211fee01a8066866f005c3fd42b385660cda3fdc02d07710b1e017802d058e0bca3fcc7f91bae0b9c72547f985c60b846f247f78b8a18723fac0f702791fce0208eee8fdf036c0de47ed871a1f323efc41702c51e262b0878902851f4e02881e88f77040401843958c76149c29283950f991e8e238841c8f2b01442d340039e06146a000c0750002000c78a418d831a05ea3c9c05320391e2e2328696871711642708696850f01fc14380c28703117c1c583d484730fbc216838083a308e411a81d10ab11e1e2ed90368e8b1d1439e477d85ce393a043c23f010d1dde063829a86870d3c1a147758bb6107a372c2e105be34aa2f6c4dd1a5100ce0e080330ded12d622c84b4842b17b410a425f869a097a309c0c90dc90a8629782a0889b03bc2ef43938726184a225c44d0ce2112a0f8c5ad079e3e540f8475787da00e4033474d8082016a38fc35103c20b6a38cc3cb1cc51c4e1a88676876f013c1db469f81c62d9a32ecf051dfe1bf2266c4b1099a1e8c7824657850a2c3a180c13906010c6632b895f061a246205cc0b9121e0c344a842fd9c1e33dc1218e2a81730c5c18888f6803b0d3c03e807f0172092c00e40d39342291c1848934812b034c04a417f82fe0c6417e465786220c5c47f42ff8c7a18bc17f418b83161a0c129465186be2072313c0b503791516027812288fb151452342a18abe0a8214ac29508f9188e7248e5b0d023972246c48d1c0633641238da08b4f02042d345b58cca16d22fec5fd1c12339c1228dae8bfb17f4120824719bd17f666882431b4d173e1b0835f113d16d605e84bf0b69173613f82850b510cd611183348627252c189882e8b77071c11d45af81ee04ea2d3c38d006116064e2801e8abb0e4c20e4551827a0c022a2c9ed06b6268215ac2b50b69100e20185448a8f0d7c49c42bf860203ee07d8640820b041401842bb85720aec01840bd857e151a02ec05f017a01722a3c2c10061128e23684a28a8b26d41b3895c8987196c26182c10c8114d632d8f0685f704dc17d450b86be0d8449e44fd86b620b227ac78b10b6153442a44cb89ea13f2208c85f0a8a2162207c9a706ce2532201c36106be25221e8ca230a8e28b21a3c53b07a50bbe07980f50c810b162f586630ced017602e837705f5094e16282530a0e13dc42c42c5951a21442808a5684a7297c27c88448027004c10fc5af0781082e10586930d1221ca105c833035b1a1441b418b8822103c28384f914b9004e00983c082eb10d433b40138026008601086890d0a22ea010c8ef0d2622fa009c021002612dc0868655020e0dc2009c70f069e14ec33383d30026087c31f82c3058a045c26c83ad087a3b841e840138e1e05d429d84b90fda082c177801309b105d613b83468043100c01087210e1e1004183818b0e2a075c129847b0c4a1dec78087f1055a1c3c29d81750fa6058428d8543035a15f2010c0210b8a1c3c0d784c78e6a131c26584f710b21a2441844cb90821a1442244c78a0e13e4256ca5b0d0a297a208ca8b109e140452a440f908613dc42b4403856e087a1e8c56f0af90dc609d84ee8417045c0bb820a868f0ec424c8f0b097614ec2be81930f0e112a17ec65d0f760c6c18988f485df05dc292402180420f02165c63109b108ae0c4827480430084323870f0a760d3c33383d30be608ac31f863305860b1415e84d9022e0eb41e6843d1dc215f41e3818909de14942b7422b8b5e087e0c487d2841718fc212874d0a4905fe18c87bb122e0c3c47e4021877e008205fc7e305b5008601083c10e1e0d3c29d866707a617cc0bf87210e1e062c15b8633055a171439a8715059612c405f417f8e421c3c15e82b70c660ab439a821f02fe12c42e2820b017f02fc11584110d1223ba05fc4b103ae02fc1d08411053329cc34489f682ff05fc14c82cb85961fbc11542cb83ae0bbc1d0871905950bbe530868913e10a6617e829882ff24ac17e817e843f14ec15b8633055a18fc0bb852507fe155418385c505de1c5410f87130599087e2c086230c4e169c10f85cc85df094c38a420b896216041058927123a23ec328855c84171a4c3c9890882ff160449288f7123612bc32888ab0b4d00860bf80208317157c105417f82fe062c1e0428994ea1a244fc40bf8bfa02fa0c5c18b046f0c84200422b916e1e54459418b83161c820d6c401081e15e4275418b8e6a06b438781750caa1004333834f0a76190c2078275031613ac2b18ec10eae112c1cc84ef095a154210fc8c30bf223120bfc22b00430dc41a7870d00421ddc3ba84030ef900863ba834f02ee09d40bf80210e1905fe1a7870f02ee08dc0d7850a80430d3c0bb8343068e0a2411b80210d3e173c32482db05de0f44256870f043e13343aa862702fe0ffc29a856103e50dc6387834f0a76199c2f983d2845708ac1e042fd85fa))) (q (q (ReplayFast.packedGroup 6 0xc344454317862e1a3c184887c862f21e418b888087af0f5c20188f3062e2522201c68f061224121ebc93712020c3445e432b869a0dd4050835502fa361c1a8830708020caa1acc0750a2e11841ac4365813a15e41aec4eb026e0f1a178c4ed05e22232195c0d30d06100a178c36710fd0276178835506a20f5c08e80ef096e02741a6867511660ddc14886cb0cb61a0c0bf832b0806393a178c35506a20482073c42b01cd0b3625b82e481cf115c178409d8f1602841a6867506a20d5404e81b501b6038407389b7024212dc347829113d90ac60c186e90dce1c4478083650599039e459837702fa039c512883702ce228461c818307ae1ba477887111a2e051c37e40e7824212dc1eb8ef101ce361c0b3868f05222b0a073c35b01ce261432d86ca81cf0ac40b38f051afa1ba41be8716813b1e2c05084db06aa0d441a685b30a86158c0be891912561f0448387bf0f7a13340b3892307ae22cc2bc81b5023a3bc458783771b2e031407388c11e0a345c6be8d870dce09bc1ae8f01013a115c28e478b86aa0d440908675096e0a443a045b386aa19d425fc80f036902861a684bf06aa0a84050855f09d512fe25f876889db0d7c1ad8882897f0d541a6870f0caa12fc150855f09d90a4632a85b3052213ba0f6c26d03820a7c0f647898852232a3c3c897113d07ee1af81fa84f305e429241118206044401841c584da07120f6c27903d9058e2098162885314bc3c440138b26004a007c45f001d04ce21481328def116437b470b82a21fca37dc0c70ff51a9e01a88128d3711cc3c3428789ba1e2a02fc05f050d0076014801c8d17064c45843d7896e207206cc0d910790e4e32d839287730b0c3dc42bf85820afa17bc45d0fb50ad606482f683e309ec0f8401d802a007214ec649056902e605c87e912510a0602688de83d70a04587415d823a0484027827282630684098409582ba037a01dc1c10cfe3cec35686fb1f8a16b4233829d1cb200ec677809507ba0f5c003858707f231fa01dc1c10cfe3cec356827b0076161c63f829f0432388a04ac1c10cfe1bec7e285ad053a39643c6870b04f607540f583b91cd610ec3458e23043a034431088a901290ee60e0867f0df63f142d6904d1dd231fa025c04b071a10ec1dc468b8b5a1a2c79d86ad0d36001c2c386a68d3716b434586fb1f8a1a6c353c21918fd148623586a6832303c40c88520914b0a2c2ed819c86d709ec1b546998d3222941f483e507c2325234cc69911b60fbc1f58c9c91b73a3c1f88c908d331a6474848d78a6e15f246ac41b1df1234e20d8726919b03bc09e4755896e13a2100c5f10401106e20d87548d331a6475048cb901e12942be48c7918614641a048c59582059c44d489d9586059c44e431986322b742ff8ae2863317e42fd8ad881a70c64069484d95c22ba42fb8ae6888b01cc02980c708890dae23385ad06d51f3e295855905161862265c4cb0f9e29444268501151122e629e84d8912722e44498cb686e313bc0778370846708cc0e948c3851a07e2460c16706b63c140ec82b28c6f0b6c26ac6330aa90b5632186310c6e135416a85548bcf17a430245758bce15d2191c32308011f663ec8a53073e29e22c8c6d70b223bf400c811c917f013c3b283ba9173020c4498d1b048e34b245bc0190056047a459c0b50369142e2858a068db70d6c1b389fa883b11ac20e436f88c20dba2c2c58708b21b6a111c2230b091d8e07a876291630354049c047012503fe2f480fe915f00bc11a823b051619e2414c5eb045e0d3413246d7805a006c08e46458c8a1b5a383ccb119661a046464699914a0fb464f42a38d721ab438386991026120415147138c921c4a3d4c5eb045e14aa328c0f10f5105ce1a786670c8e05ca0d5c45b035619aa0c6c0f1031913f632884fd06c20d9c41448ad8c221864239852a8a4314840bd48a9847e0a8a39cc5bd07811a9e21884a48b0f0f9c034429d88b20f7c14e45758b0e15d2254c4a50a7212a20f6c2e703d9073635381cd06911bde1ef806c893f0b9c37b413388ae0e2403c40fb89c2052c09940f981f203ea1edc3db0b5a1ce424f868a80d3033c03448a781a209ec1f3800487b716b41c3846707b522964528c9707ce3a52452c3df07c632b2450ca11136e2894266888c902b20544f2835b132d227e4c88a3506b6277a44bc89712aa0d9c4d6489786c20d7c4a04895902a0d841af89428b9f173c45088a706ce22fa2e7c5cf114a0d6c45844fd8ca213f441b46518ca2209a23ec40308f9224e4498245048232e2449ccb504863472203c0c7080d2246023812490ef013c092481f819e0fc4248900900cd003600683d48dcb0c1c37284508ca3194440f40df81be1d322a3c3610a8d21ce4b989cb06b62842435c9d112fa0d6c50b4865803200bc1dd485f8be23afa12fc25f10be2ff41208c0090bf090c1228c3e863f0c7c60a485b989a172c62e485997f6145c606424f80fe01f41a5824e84bf2ffc61e824718bd058e01684c502f2058a06bc22f069a097c13280d70125010e06d804289db02842764853830204d2110c2210701214621b80d908d61292425c8ab0b292116794872a907b10fc0af413581960e0421581348eaf033c3ab44f588561932208c4f50822219241dc64706aa05ca41ac12702c51b7e00c86de9063036c0db47a78a7a) (ReplayFast.packedGroup 6 0x34a307c5f90bfe26522f5c375003d0c9619281e50a590ab615687d0870f1a144fd42a9870e0aa22c2c6590a8312dc1b84239818e08e2080c2b70201004e2a0801285af034416b43b989ae183a151c0e30d610a7e136829e80af032c151403380ae00ca1c9c02d072508e601e8238804f009c1dc42a987ce161206bc5eb01ad02be02780ae84cb099c13282a904791a3674a8e310c423a621dec04f07791a0e1d0839f138110a61aa856e85770c9415d84288b4f12ec05f44298b4e00ac05f427784e609dc25c842904f20eac20f4101864a0d2c08044b3956212cc560466f8bf22b3a32ecd39029231d208ac8951029041608a81dd0209045604d81150575195e1bc82b7069614b40ce83408c9f17c410a4647875e0ae615c811a8c731a245194635816e0aaa307c0f50a89166629b84750af902b6056801e8b2334346588d650eee36622a8c0b70375151e3af8598852b16444054279897214c413c80f10a4902b605682948237046c2a3453d8a7a154426c83ad0221154625d811081cf198c0734547821200c215fc2bf0aa1134e14486830d1e27ea189c53909a5055e0ab894b02ae1b6c4d1415782ae0d6c2a3896284f709ec18989f880c302d40304355816e06d203fc35500fd0c8e1aa832281cf0d54073428186aa0a02088c355022117f61aa87628ba30d547b545b586aa1e522d9c3550d3d169e1aa87ba8b2f0d5432b456586aa169a2b1c3550b690aee1aa82ba8a6b0d542b240bd86aa02f2295c3550fc514761aa87c4868b0d541a2451b86aa1f52284c355161d140e1aa870482d70d540b541f386aa07ca0efc35503bd030e1aa80c280630d5401844bd86aa12f2276c2b7064a1c7a269c5f10e25004e10085e700250046008852889871e3c347868d13e51246529869313dd11ce532869313e90e560468640830f14c42128395011b0d540464101820202fe1aa80be825f06240da40a9818e061c7f280a9025d0c6e1d688b8862304743678120838b1b340e2410586aa0454082427b84f6210c187896084f70c4418d882081f303e409e400584f60012224c3870749106e1d0857f11a5100e12f85fd0292224a1ffc45907a90bfe17f8d4c87af138c69a43d1993e051c6ac4367895e193c2bf83a110950d561aa868906aa1a4c40143658ff2351c16f8d2286ab0d543f3435d85fe352a1aac6850fc10cae2ac852b05162012191c07d01850c6613582711c2901d603a87b4862f3a843108e36861b138426f8e3885ff0bfc27184df1cfd0bfe74084e11d150bee22c845d08ae3a7a178ca150d122ac216bc45d0c42124202fc05f0f9d0ace239877480ff01fc38442b180ea0b5a148c4df0261098e5248a7707422a02002c0c70009085632386d883f717141e041eb89c20e020eccee7026101de03b826b1f3900ee7398db51cda398c01d8ddc830b0c64426400f801e271c1c0417d87461b443c2417189ba137c6a34167889e179422440d389ee3bec3a283f28143027c2bf88aa813f15fc2cb40838f4e18ec10a405d86aa01740be80d303b21e6c02e817d014207640698291069a19d40f589dd1566059c13183150f56218c4178a8f0f9207ec38d871d0ea618a431a84d1030a05c41cc842d01060ffc04f8a7e83f7059c0fd8ac884c7197455941eb8d2a034a0ecc05d06aa10840dc40d383d605f402e80a106aa0d4433a81d9143228b451480d3141612c413185c1144d098e2bf85c513e60e8420d84d083b302841aa81eb02fa0d4433a81d9144628740698a0904c6286c15885c513e10ac62bf85030742106c269426383b202840be85c1144507660ec86910cea0d441aa826301a62832131c69105220d541a6826308020c1c444865d1365098e0be805d01420d5411f88bd1116059c13187cb0f021daa148c05d06a21c8c1a8805d0e49098e1e88a4683d716f40ecc05d0ed105f602e877282af151c4df40e7817a00c42c785d08173032c073405d80ba0f0204ec0250239017605083550cea0d4404e854302fa01740ab8693118a226c49980b9158105f61a6805d02ae1a4c4f541578d12017209bc0b1036903b6016801b0249017633a835106aa01741e080d3896e0a4204ec40109d6055c25f405d80ba19d41aa84bf00ba0d7202fc60f01d9017602e80a106aa0d441a6854300be1f5c04e89a71216221c0b3870d0173100418382b0813b027440385070e821714442409d813a02e434289b2817312c40b3851b0ed618e4782409d896220dc4db89190a12059c523851b0802098c3b3400382ce12c4001405f8a8602841aa8351069a017c05c809d060e100406940b980be02841aa823f0d06108405c400380060aca05cc8bd1116288c4ae8167030607647a9409d911a26dc48c83171449017e19183c080bb027405c867506ca06cc2be8563105e0d340ad805d06aa0d4402f88ed06ee3d2c146853505822244381825c80bf056c09b835506a219bc33682ff05f6130c02f812511221c0c00a81eb04b902e604e8365069a02841aa8351047e02e421083750cea15f42a1817d05e21cec45e8683136d0bc6178830d06b61a3c6c3868911390c36178830d130a23fc441831782ce0ac2186c68306be22044c181671b0d0bc6178895f0d062572178c15b1b06393c178836702ce289205cc0a106aa0d441a6823f060e100405c832b07ae059c18b887f10f6)) (q (ReplayFast.packedGroup 6 0xf0400181090136079408c8663068e0dd42c685c50bd2096410681ff005201ec1cb4029805210642e985d7052607ca032c14d0f0e055c1d0806482130b4c084410180920084337828f043902be0608378811f0644282875080cb05340c584fd09f2019203fc58d115e1052032c787029a04540c584af0afe151c2674049816a02dc30c4021850a0aaa001c1370092109c010824f00060404016852d056e043c047853900ca09d40bd807102c213140a181b300fe19e4057849907521302057c32509da0efc0d98091049e040426285130ae214b40ea83850226051416483c10b7a155410981ff041a18bc1cb81550732052c32c80af0306064427b8ab10bf22aba0c8ca9f0e662a720c1c6cd0ea213dc55385fb155902be1538717015e06447508d61030616b4171899683230bec31080d1091e1d2c3a4867b13760c7420482e31abd060e7508d610b5a0b8c30789928297052c0c887350e4211cc1da85a10efe12bc3148183111d06460c883e507e2328a0c8ccaf07d23a8a0a5ceb31d4e32cc68782fb07ce00d4326407f8d5601fc1a0408f826e0124010824f00060404276808f005a0adc0bd8533098a050c2b680c108ea19e432b408f811e17143b4408f8042093c001810f02020c94276808f0caa1da209bc0490042093c0018101005a0adc209817a811f093c01785fd056e199c32482f309d219042c682750cae064405a867701223b44225404983f60122032c08f02f501260018021064a044c12c852d03aa093c0808213078210042de85550c6218bc1cb804904a21a62024c49108e601243bf862b03c6134425784ac8093166c17483a304c500860ed81f700061c3c032804902261ce41e084010c6e17140ea85bb041a3d1404c861106ea04dc39a80210e4211ec3bd877f0d3a18ac0a5865905f9052e1d087270b421ca43128334826f173c08a814d02ae0ba43bd81e10e42187c27b872904461cb2024c113021e1bfc0248137057607742c6814a80cb01940fbc5c107810196032809981322b5404fc69314690266342863880cb07ec39c8003021e02640898375028a09641e084010c6e084c0ff820d0e6a027c0f18e7919e239246428e751c4a378c01a83e9070609b41c3806483c71f641d083a30d9d027e0ab809f09ee062e43586850e590536439840f06be0d8449d409f813e055a09bc66305b6043c31f86330c7a04da0a5c5e903ee0a2c2ac41378c921bfc2f4832a82371c44348865c803721bc415887110220bb443a400383f63ba43878003056e14b438f81dd03c60f042de820d0036155431882b7118e0ccc1278537023613641c2831b0a96082c1aa88b3044a18641bc81370df21bf40a6814b18ea320c63c8c1905ce0daa0a5c70902961a4461482df06d505361758cb306d6327a09bc707026e126c384814b029a0f94611413785d60a9c38b80af06fa047e4af80bf8d0a256a057ce7318fe39b44538e628037047c0788274800704dc0ed80bf06ea000c2e081e505b602bc31f86330b7215d41df861106e211f40c2818b1d19000e05f801b116e1c3c32486e3000610042de86370666155429581ff0c5a18bc2028355116615ec0aa8ec5046a1864465881706fe10d415c84c706ea1c4410542b986ea13f40ab82b904a6141c280850a85731a3c15c84cc880b006c37183750d32055c26382eb0e222082001c0bf00360dd43878649080a0d542bd83c700d6055407185810cee13ac0c584a5086a0efc294847d0e22000a202c69909a50d6e3318404813f1e1c08a81e10afe165404f83a10d0625941ad89fc83c31dfc31587830e69076e0f081098c6e0f0205fc70f0a6e04242d384d9017e076c13c83550b0a15bc46547119a9632340a38e4e8e0f191c348849a8b0b10042c285c68d23052c0a68c1a8c8f3a2464683e71cfd076e32381da8b4f18fc2d340bf875a02fa13cc7a104f118d6060863482f705ec13a466f85561e422f0c5a50439172e3d986850f5d000e404869110ba209442780031055130610983fc882b10540fb40798bee19ba004c0790011112e26085e10c82112c2c685f2899b172c38384cc87db1c6c38883e307da39f238dce77190a0f9c73a43bb805a0eea365c6cb10cd1c5e6388e4307ce38da242c8411072121441f4711990e0f7c6454709829a052c60f46e189361b82381c70310c2120442346e78dce3142382c1a50352303a348c85710ba153443a46598d221962381c47f090e212237fc081082a0aea37ecc5918a2052c60946f98dd21be437e81491a7632ec0028d448dfb33bc73180051ce51be60a681471ab2359c0028cc08dd31ba46ee81491a411ba60a681471a51164617185908dc3398c3708c7e8dcf375c1f38dda8dcb22b42d4428b851608d2371c04f07751b6e6ce8cd3048a372a175c2eb0db61df46a046db85c60b7c6a542eb85d637a2153cc591bea0f9c6ff4065819a0a9c7f5806488a31b942288d4305ce377a266c4cd1539006e016801b023d172e6328cb30b96329a348c6ff0d211b6642d8c548d9f1a1452642b9828e1b8c6ac40bf857202fa24dc49b18fa0f9463c449b87d2126a2fcc5f90bee2aaa366c5f90a0a17fc27b8aa88d1f1a3c72c46cb8d0a21a2358c685104d1a7e34289908d231d3c539468f98fe0f8c73146598df229c2069c48101a5133644c89e9099a2af2069c39d0796) (ReplayFast.packedGroup 6 0xcc47868dd2805f373c6ce802f1f66184a042c4db070101de0718ddb1bbe01dc2b98ddc80ef377c6eb80d519a6036c03b80d31bb101de06d8c51006a02140718ddb08b602cc32680e11b9e036c628807300b2038c6ed845b0166031405b80b116ee109c21780ff0bba37546e5838d0c1a09ac20f85c900ee1c042a98fcd0c023efc2f186fb005e0694690814500a235bc07b813c80ef090c1358059044e0c0c0df8d9d0b6a04dc03b81a5035235bc07b8d2081ff109c21782b3071a3752042cde101fe01cc02c80e31bb6116c05980c5016e2ddc5bc827105ae1d2c3a487470c023d0c33581ab0562036c01781a91ba635bc62880d31a4200d437d8dd901ee02140a28427085e04ec3fa8dd505f215740e585b48177168c05d402f98a200bc6ce41378c021a9a07fc0e11b9d039606a8cd281a7314401a80e31bb6116c27a80b381c6376c6ee83f101b63142050c6f31add022e2038613047e090c6ce88a51b95021604580890486060419e8dca80ff02f43644071896e04e412440218862148436f83370165004600d80e50aaa16c400882130afa14e429d80ab0ce21b1c3258401000614bc33a88d70b82086413382590042034c03f86930966267c56f8933150a0abc05040218d0a1a245008a0d122a22ec5198889073a0212008c57d0a72235c00886990b820962008c0e50aaa16c446b857d0cea14e420086c70c66184403886710c5e03fc00884f1009212b41428021015e04dc14540ff8c220a3c28c86e480e301c477b869900350046072821d01ca10042be853911ae0a4c34c84ad01ca15542d886110c5e18c4363857d05321aac349853b1296004422840e5843617042be853911ae096434c82990a5e000c18383210d0a258c5308a57123e03fc07241e38c8e098c0f142938b460962145c15702e305c41ae427f90320c24419427b8a461e8a136c389085a0dbc3ee808884cb0064406426387e20fa473e4261822e12f2008c9fb0a8615344f8852f00221e22128c19506ad04f609e85630275093e1178e3681fb19040e580fd0b69091663d8c810a2e30ba002cdd318ea392c67480051ca5071e02680ba82ff06440bf40bb838e000c0f440118a6617a400880ba8477075c3034077819201da006cf511e52138c232800d0de108ce1178e4482eb10cc0ba422f861a34dc26e8d30845701240de42238fd615ba0b8c17105fd07ce34488d083cb138461141e3990e0f9464541e18cce0dd423b80d7092d0776280818a832f1b0c0cb40ff94ce03fc5264017802e0eea0edc35504490756237861882c318c40b041d19bae11946ef407f942228ec50b888d13f61e6403f8a04838305ac13341638cb6058a0c8c307030b1b1c1e040d394ce2a9456a8a931506034c5674183848a38120bdc5fb15a5059e2b2844e82c70b0418041618c7618fc15f41398272039a0a5c57f11a904fe4228448826f08bc3cb411b809a098408e410f8586043a042c1d7010a332a08cc81b09b20cdc08e410f8b1e08ca085c4bb0635042600186d4820b06941ac4057806a015a03ac1a100e9040625b858281ff0e8c1cf8a5681cb12c422084f28023105c07f85330f521f3c23a801081af062c0ab83cb022902ee20b80ff0f9e012423781668137070414f867e8133198c1ca407f873a0f2c67c4003843e000a03dc42911ad019606b8047105101163818484806f343c6738c0b1a1633fc4538cd6805f00dc2c3402d8972105c41a400380060c9c1e04029808a016a001c1fb0006006e14c86850d2627ea001c01b05b2000a00dc70f0782100439c801b0b82000c1a5835106a619d4339807b00ca0964371802f005a0e340b181791e8a113c24e84951dd202ec30883750cde0da42b7826902a601fc04c86930d0a00a204cc2f109ee1cd203fcc8d1cfe393c6a58cf51d1a119c3514065869610041ba81131dd20504032810a80f717041a8834b00fe01ec12c407f86a20d4c1a5867302263ba42aa862f11661b9476685e080cb04540c584fd079614041e88e6280373ba4001834b0e720f042e0870f0802026c05d801b06ea01fc032809880ff39d464283e91cf1019630880650742023c746401b8e1e0f042e0873900060d2c1a883530cea19cc168809b1dd2100405d837507da006c03f856b0b4a074413f821c80ff0404237858f0f9d006e1ba840101760fb403f846b003618bc2aa401b8b52006c2d284a501ca087200dc5a90b4a006c10e40bb8f0e04540a6841b031501fe2ec807f0201026e33982d505c901fe34d88ad03ea074a03dc07f0dc501961f783e1190d006e2e687a505560394229400380360adc11580028053285c51a8a11083628ea00dc7390e1e000c1ba8029077e184400d8105035e01942e2847d030a1f1c3f287b1061e394a032c0030e1e006c08283c7035e04640588029077e0dd439c874d00f6170420080650236172a03dc3c70c220dd423e818500f61ec200dc1fb0035019603282ad0175006e3878003035e006a03dc07b1ca5006e001801b02120dd42008ee90e72170408c809b03aa0194016813f0217046c105410989aa006a05dc14d0f0e04540c5836702ad01ee6a78147191d006e01787390052184400183bf030a171c08c810b003607942f7819304c9006e1df847d06ea394c13d802f04761c3400d85071d1900a600183c1005202ec08240298e1e)))) (q (q (q (ReplayFast.packedGroup 6 0xbc01f803907020f546ec800704aa019c66986af00623d0c6b780890262060476b8d20814f00fc21f843119a603146ec40879bae00bc01f83b7071a376406280e480d31acc01f83e9096a1bec6ed843f19a500c60c481ba805f375c0538ddd00d2376c264803f00722ddc5bc83e501fa136c25b810701de03fc2b98ddf1dd21aa40a783c709ce314466987ad036e03dc01a80c50302045c6ea80871bb202f4018802e820f03f425b8ddd00d2376c1f280a709de19542614101807e12d477281310ca235ba07fc0fd09b637740348ddb07ca029c264803f107e14340a885f5096a314207ecddd00d2376c1f280a701f212b2053cddd00d2376c26483dd014e03f46ea8dd707fa039c07b80ff19a5039e27080e702a2348207fc0fd00d20ff40ac8193106103f605383dd1bba01a46ed84c907620eac1fc8c511bae039406fc0df01f313842268d2081bf00fc37d86b30bea1ab47a880c50a1a37642b98ddf089a09ec0558d20814f37740348ddb007e00e45bb84db014e375c07c810d022e041c29f86c10756314425a8ee50d1606246698d6f018a04c46ec8d210102037c0c3813c81f301a46eb80a709b60f746ee8ddb099200fc01c809319a603dc6ea83ab07f2314425a80c51dca17d46ec850d0ae6377c13d81b71ade053c0988d2081ef1bdc01e842f027d039e27088cd1a41037e21187a301ce0ccc2754069807201a406f8dd501ee128c6ef8dd71bba0f8426e8101095903de06f8dd501ee37641c48069099200fc01c83dd1bba03e4089810d0126334c01e842d074a1cac3018f290d6e1bec628870b1bae07ac69040f981be03dc6ec80fd04e603e207ec3dd1baa0e2426484db04b6067c669803d085a0e943958f290702375a07cc03f0ad210446ef40f780d203ce01c846b094d037e1fa80de81cb1a2c66940df80d2128206acee918a101a60348dd6818b0fa405a40ab826235ba034cddd007e01a421f83b10862334c6ec80ab1dd2053c6288d2107d2138405ac2210df502ae01c81bc80d3377401f8dd5117209cc25b8f2d0ca211346ef8d6f1a42137c0ec8286807f00e40a281bd00062de40348ddb01563144374844d078e196c01c814501de06d40ca8b77016a060409782a10af2377c6b7803f19a600d406387650a8a37541368dd902ea107205ac5790ea902ae0348ddb028a0fec06f40998242047407a84d8807f064c04c81450c3a00fc0558003062101a60348145007206d2034c19300d1026635486e918a101a603480b51baa051401c86e90d823142034c44d028a0ccc26d8069016a3754669814500722ddc5bc86c100fe00c40408dd909263144065847906f61af47cc8dd70dce0e0203fcc51006a013c26d847916f20e3c1c8838d053a37646eb86e710a63bc2018c04f02c6196c018807f0506000c0da812f07720f64125408789b62ddc5bc83931bb204d46eb402f8102375c0278b7716f213a41408099005e109c3f64069816a37540a280390d8202d46ea80c50006334c065814516ee2de4628821d006a01a402885a30d5e3d0c374844d078e3bc41dc865b0302021c08440c5828a00e43608c5101770fc46ee40b599a602ec6ee40b388ba116c6f085971bbd01de001812080af000c091403980ee00e402b863d0c662ddc5bc80db18a203540728dd5016202dc05a85091b9e05ac66980db18a2015c319863f0166038c6ed8b7716f21bec35688e9018a109c2158dd9071a1f342e480f3009e00c414081cf1b3a0c0c6e540c581661bec3578f43006a015c319863f018a02d40588b7716f2101c3098089047e090c6ce81811b9607240288109046a14741d782b701d9039605880b7016a14246e7816b19a6036c62880570c6618fc05980e31bb603145bb8b79085e0394203823f048e3674079804d050204241c28593074d039606d8c510072015c31e863316ee2de406ac14501f21ba2035c6510a26148c2558dd88073036c26d806b1baa038c6ed8c511bae00e4154406b81c6376c035808d88b2375a035c06b00ae036c628808d0dd20bd41e3408d80d6314426d8057016602dc05a816b19a61bec3568f51011a34840988d6f06760dda046c05705ea0cba035c4db00ae18f4319863f0166038c6ed80b7016a02c45bb8b791ba6035466980db0a1231446e7826f011a068c0d38d6f1a42375c03586fb0d5a3ca41ff8381070a376413d80fd084e00ba035c1450b5e0af4035408d98a200d403980b3018a1e4a02bc0e51bba038c6ed808d1baa015c05dc2091bad015e0468dd500ae02c405b80b50a12373c06d8c511bba02cc0718ddb0df6101c35686b7047e091c12186610c1636746e582a5033a37842e485db02663762046c057016202dc05a85091b9e036c62880b3011a101c11f8247048636746e580510175034e22b8dd8811b015c05880b700ee02d428480db18a2038c6ed8b7716f2051437488cd01de139c27282f3050200bc6eb4057816202dc03b80b50a12373c06d8c51006a377405980e31bb6109c215842f1bb237541c687ed1002172402b8de108ba09c4310808d0df61ab433486090d0e207a046c0db18a202c45bb81450dd2013c07b80ef0119015e213807701c6376c2158dd9085e37541c6827b1ade1fb42e480b1016e02d42848dcf01b6314407f8dcb04d6090c069822911d2015a07bc0b1009e03bc09e40d3865a) (ReplayFast.packedGroup 6 0x375c01a8dd51bba00bc0038571007e0f8400784c90a6e136407a80391a4213843fe875b1e523d4400683810262377c0508dd88073001c0078035059a1132007c02f000e00e45bc803d001e334c18280411a4203bc1898890808300f401780071bba00d46ea83e109c20104256849900d60ff2020cddd09c204a401e8039005e003c66983050be200d46ea8007007e2ddc5bc84eb0abe01740c685771ade021c6ed403d807200bc0498cd3001f00f46ed8007001e3484020857903a1003e01e8ddb1bba00d46ea83e1005e001c01f86f518a21bec3568f29050e003a020cddd006a37541f080070ae200fc270806d0e6e17d41df8510807b377401a8dd507c200bc003857108b201a4065803d091631443a580411f320e2c69040359bba00bc003803f1bae00d46ed80d919a6014c6ec806718a2031426e800e80cf00d46ed83f71dd1014e01a8ddb1bae377401c805318a20fa401c80351bb6014c628838d086200bc06c8cd31bae00fc37d86b30bea019c26483f5076d019e6ee80070ae200fc3fe850d1a42015e26d844c80a70fdc29040359bae3774017803f00720f9402980350e9618040338dd900ae334c37d806b18a1015e21d8092806b375c6ee83e5000e15c401f806f18a200d466986fb0d6617d41df80570a2101be029802f00d7056403b40679bba0f947cc838100af136c07c40539bae37741f28459005e001c2b8803900a60e340858dd902be334c065842b00ae122c628874b00d63e6404240538992375c6ee83e500ce01ac62880cf00a6033c6ee83e508b2001c2b880350916334c21380de80d7375c6ee83e501ce0fe4256406789ae13246eb8ddd07ca11640038571007e136c286875b0cfa3ca43a583811bb2160c2af84710f46185c2138cd30196122a02bc03f1bba0fc437d86b70c161abc7a180c7000e15c4245845d08ae37846ec8081011602cc6e74035805e03646ed8039012637740038571019e0fc401a4053814e1d2a01ec02f000e15c401f80690eae4024350402f805e019a01ac4270876034c245402f807a314401a802f1baa013c0c08007007e06bc0c481951ade014c69080ef078e113426d82a100ae376c03f86e7016a109c2158dd90102108c40080710b06048c0ef83bc80af00fc0f38ddd1bb203146eb4053807e068402985791bbe377414886d31e7205bc289851703ce3762029cc51018e014c0398ddb00d6023402b406b9bb6314401f86ad01761bea02bc1a1007e3d44075866b0b7e05b4134836305ba0cb41b98dd2807b00bc6ea8007007206bc360402f9bba0e64003853b03022ddc5bc802f1a4200f4628804102a20b340a0816109b100f601e8007007e0fbc05a83c90472109c6ed8dd908d615e41e3844d0cb61574274402f805e13846eb40318a2615ba017c00700621cdc0178dd6806300fc055402f87160a1c6ed800f8af2377a003c03f16ee2de4017800707ba00c402b8dd5001e01ac0c0806f084e10dc669803d016a31440208ddd1bae348427080a301121af47b481311ade063c0ba40a3800e00c401f83dd00d606040378427001e10dc66980571baa00f405a8c511bae377401780411a42138405186970e6e02ae0c48ee5015502d637d80c7052d01be01880f3001d01ae0078031007201ac21b809280d701ac628802f00ee01bc003406b800e00c41ee8cd3007e1bec3578f43001e11ac01c806b1b3a129c21384070c261b6c28d8dce80d7001c018803f001e11ac0178039009a0f7400185c3024a129c015842703d208fc203400f9bba00bc007804118a2015c6ea8dd9071200c400383dd007e375c22f806b19a61bec21680b50d5a136c26e86611bbe1024236856680d7064c023802f1dae003e6ec8031000e0f7401f80391a420fec6ee8dd718a2138403580b50702334c39b80931dca109c098800f1ade144c0c6406b80ae375401f81810472019e0c98cd280af00c41fa8006806300bc0188dd5009e019c077814f00ad019e6908ddb1bba019c6ef80311baa001c1ee803f1bae13841fc8c51020212d42898ee5026235bc2918dd9001e02d421380e480cf00e40338d21029e06f2033cddb08b637742b98007017a31440358066817b377426f81291bb615cc2a1803f02b213ac42a406787ba00fc033406b89be06a401f8f510eda0a442ab8d6f0a261942033c0cf0d5a3fa2018cddb00ce377c22d8ddd0ae600fc01c80311a42137c03581a91ade06243288513036e155c0ac877118a218043ab406b80ce377c6ee8ddb0062348426f803f010e375a018c02f0072053c02081b700623142033c03900ce05640de4067805e001c1cc80bd1a42376c01f8c510eae1ab47a8866100d635bc09884db00cd02f61fe804181de01040a88056814f314401f8588810f076437b40698072109c217809319a500c601f818103260f246694007800e37546ee80311dd231441f784c2806337740038dd5007200c42008ed11bb60fac256806701ce375a033c5690a2600fc62887570d5a198425587b71bb100c66ef84011bba001c6ea8ee9089a314469083ef09be12b2003cdd7000e37740188ddf09ba12b41f480d4806300bc0038ddd0996375c01c8ed11bb60f9425684e1029e3482003c4db1bae00fc01c8ddd1dd231441f4808700d23b940538ddb08b2033c0038fc50d6e1bec66981930375001e2138dd7009e)) (q (ReplayFast.packedGroup 6 0x39da104c0a702fe39d2100c1f710c907ae6348e2d02de38c20f4c00303d21c3c0d9826483d306c4387404983ee03d400381db03d2004600188bf003e00fc1dc87390022012423a8031025e04f20f4c00703b61ce411541e79b8e05bc6de41e39c8605bc71a414d829a02ac3c34035806a257a0f0c7610781004600883c083bf1fdc1e041dd86420f020edc3290781076632f83c083af16dc1e041cb8d122b7a0c9ce431b8e37fc6b0849f053e064c685405d86ea02bc1a78222800f01740e58003000e0c2438a41cb80ba001c0c880350d12017208fc191131a0c24497405d878216f41e08401039607ec08f80f31d42053c02e41cb83f6047c51d81ad01e6053c75041ad88020f0208fc1fb0782100408f80f3035a001c0c8816f09c20da40ac8c22823f001c0c883691aae047c0c882e305c237cc0948e7c835b000c00380390d26001c0018039039606b2017c02f0c1e25e2003c3c10b8a001a0e8c4210781073e03c80ab011d001e7308e6d02de31f40ac8e6d0e7239840b7815d18fa395c30e8029043233b41038213009238840038db3013639ba063c447018d072e1e0800300a6072c63e81450802233469f81491cd9072e1e080db028a17143a641b7816e030423681b68393235c010819a83830d5401840b3924202cc49841bd8aaa0f020a5c0ab029506ee6508c9b0a2e30ca084c109016623620dbc5d1033505de3ff8244826b307c1708c86820304d41a140b5816a04f2062c0c501ca321c0b48e7e81cb05740bb8c8c818b39e4642816f1ce902064b7868512d901c663a8e4f02de392a036c3c100e20314250401f8a6e1c3a002c005003e0b9407a8eb903b5007e29b800301ca02042f7806d0c8a0ebc0968143003e168c4598355020102061e08003010215540db85bd064207820dbc64f00fd020629b86310c5a193c08c407d80fa02020bccc7f1cb205dc7314133826605e20cdc107033505e60bc813c8357167c05d403f8782195401f84210a81069667f8175181506860d08c0502ae33f20d0c17f02de30220cfc19f1b1a055c619419f82fe05bc61b4081810204f209cc1390af9067607887fe833704cc08241998d1203ca07cc0f90a3e08ea00dc3f30035063e1e2801a831b0f0c00d418787be006a0c1c483003505fe1f2801a82f7122400d417787c6006a0bac3e7003505be1f4801a80c7018c00d416987de006a0b3c39b0035058e283801a82c3121c00d415d87c2006a0abc3f100350546280801a829f0f2c00d414789f6006a0a1c513084504fe29387f0827b14943f8413b882e1fc209cc5610fe104de29187f0826b05dc3f841338a621fc2096c6650fe104a614683788073064401c4113869a09d201cc053007103ae12b80ea80f7044c03d8cdb0482338a03dc07b0305049636284e30bd9048e7138d770a2e38a208ece8d1cf236e46f483db1cfd045e00d818b01ae053437787868227368c66682431b55042623f801a81430efc2874079814201e2083c4b90fe104160a187f08203140c0e040ff89ee006a07eccfd1c6a091c6de40f983ae0b3a07bcc310a2e324a07ac69907fa006a028c25900a2005c29c85f102cd03ce50a8685142d03be39f829480ff1cfc03f40eb8e7e05a2073c73f02e9039639f82c481bf1cfc2f340d98e7e0b1a06ac73f1009034e39f885e818f1cfc0cd40c58e7e181205fc73f079902f639f8ec481771cfc33b40b58a661fc2009c73f002502ce240801a81570e8400d406f8e7e01ba053c3eb0035028e07686e2814302842ff85f715a901e65658079159902860bd8ad080e314ec03840838106358a04ec46f0449026620687c280671a9401940938d4a0bda046c6a50cd502263528f9c80bf012430881d508de148402f40878d12267a03dc243048e368a02ec6851471005600a809c80a70514183805d0616014c200830f0322171400d807b121a14041e5812d0282356203dc05d0616014c2de830f122501a634f898e80bb017403483150322257a034c315032202fa02ec19111ea1a4c02040438cce17aa01fc237078100f632986b504c100960128336805b3a8475985ad1bfd00ae17082e31cfe230c6fa40058ce619b441d81b900ba0f04002834d036a038c03d802d0b8209e2002c6730cda20ec0dc867500d219b4339883b010e00ac0cc86730cda20ec459835503720d3402e82770b16010c22683bf0cda19cc41d834d04ee0ddc108805d069a00f436385bd03fe186c002801b03c60454046803e807b00f43708288805719cc336883b11660d541a686750e260224212850902d6097411e802b02b90226339866d107606e433a808900d315e425f403f89fa062c1e5803e800b00140ab818b022a023438c400580d20012046c4fd03ba055a045caab0d12284a044c6730cda20ec043c1b90ce619b441d805d00f5020e69385ad1aad009601580250a7a005a036c3b30106013404c402d8a72190c1ad84b900da00b2042ce9b09c6357a03fc04f0dae04743ce859d05dd003e071800e80ef11bc2cc4073860e0d92038c667069e0f4a037c539040101b60c787de80d701ac23084691d3d01ae74e84631d5101a67278e4b07d231d2033c0c90209014e0a2803c8083000c47d403f9ab2051c7748c9e807b000c0bf403984fe208a01ac693133d00be4cf89970bee2672007c5790945003628989bc800f) (ReplayFast.packedGroup 6 0x22c00585fb12f900660c8801b000a001c0db846f03f616ac0048739007e000c00c803912f601044ad899f028e1534026837d06be3aa41198495035e251c3078635041a01944cc40198d0a0644035400983f600147318191015e006c73f802b0012001c2d5846f1d4a3a9c3408034801307ec7318191000a006c01580030012004c08686c28027014c0c881af0d6200e2004c4791cc6064400d802b1ab202bc73f800300a611541aa855100ee3a9c13e8ee90206327c09c80cf00ea363a002c1fb03ee1ce40018005028a087c00980090032007c00d870f035e06f40d986310c5a18cc31784d91dd2040c01081c900fa0554061800700a235640158c9f019e009c09b804b1b1e0a6c0d2402783f6007c03e80c3020613640998e9b065a015c29e806f03ea08c42f280271bea384c0d2820d038a38da02bc01f09b2057c0d2842b01010146134801f00fa13640fd81c9007e003477481af003605140ba845900f206346128051026e329c02b815f0166302c215896b061227fa02bc269084e14f420481bf03ea1d0c0f78c5880a307ec7748c39027a083c025879f0276316402880be804300fc00681fb1dd2006c00f80310ffe235c465843d004210fc05e87cf00760144011812500ae16446b2405789c6145c68b40239d4a145c6c7401b807e0da200cc00503a20024009821f03f607dc00183c700ae006423c80e30b5612a40de8631001a1cd40a7802b00d202ac748801b00421cf401181048057356417082e31cfe04a46fa401980ae000c39c81fb043e004c00483c7003201e46ac802b03ee07ec10f8057000e0014004805f035e016203cc14f0019017e2b6805f12f6267c4c4814f0a923a9202fc1610e6225dc0a5898680af1c3c39c808b03ee07ec10f8005078e06bc02b805982b2000c05180f480af00140d780030e7207dc0fd80130e6a12bc02b80ab001211e42d586ed0e7a03b43718d531d2e138c00d4057823e28c2004c013043e0014001800900ae0162004c013043e00140fd80030012001c0ab817f00b2136c07f8735003e1c3c0de81b311ae18c4018807d1dd2030c02f8079010e256a03cc0c300be1a14035c69312bd017e60f813505c60a34629405983a20032026c989061228aa004c013043e000c0d6800d001200140fd8759037a18bc319862d0c621ce40d780e3095208942d58013043e07dc00180ff0e6a040c26c83ad03923ba421e8021087e1ffc05e805f00d61f3c0dd8051009a0cfc106851b069205c403981d301320442028c1ff0a32080c094825d039a0942026c14503ee0874117805d019a0c64026854f09be111465e404d9b22356c0fe8df6801300140ac8008808f03fc39a400d81e61a4c005c0f3039e25ea004c1fb02de057402c80050eb206f4317862d0c6206bc2b880e3095208942d581450006002426c8c99183a03b426e84650352002c19181270d7603c4134832d009a011c3ff8c41180604142ab80e70ede0ce42a981c318c1002e64c81a9095204fc61880f7026210d442885d1001a3da460182690b9a022406481ea801300140fd816f0eb206f4317862d044a109c0d781ad0ae216ac0718013043e05140fb87390006009421e8021087e21dc05e805f033613243ff80091876309c270813100160282004c1fb02de05140fb873909ba1194382808b0142063c3ae875b13763d443b6855b00a2002402e851b0439017612681c68013002436c831f05c603ea028c1ff0a32080c12f825d0d0a233a009c00503f607dc00180130eb216ac0d7805100f205bc0ac805d004a008443b8177033501e60fd8051035e16ac0ac8e6503ee000c63c81691caa009401088771cbe066c28b87ff1afd01760ae816f18ed01460d781fb0b5639c40fb80031dd205e4012802110ee39ac0cd85170ffe360a009c00503f6001c0ac8012800b06b40024013802631fc0ba8e628027055c0bf8c78800b004c002805103f607dc00187ef117e03d2028c00500261ce40fd81f7000606140de863300a214ec2be803100ba040445f822080a31ce40fd80050026061400c88b303f207dc00181b502d6038406d821d01ea01443e940058e7207ec0fb800300f206e44598185036a02c40f480e101b600140fc811b043901e600f801303f607dc38788d7037a06c401886310c5a13640978195027a02fc3cf401383f6038c3ac8225095206f4318862d0026136421e81e100db06540da401383f608940718739010a023c0da81fb03ee1ce4001806d0026037c21e80790d96014c72e8e6702ba39ca047c61103aa037c4594085810a07ec0718185028216ac39c81f706ea042410981df00520864103808f022e16cc0b8848d03e603ca084c37503ee1ce400188bf022e0312047c18506ea07ec0fb8739042600a408b8171023a0664129408583f606f431680e3044a034c0da405b8212232434a88b480770214756401984020062017c03b005e055c0bf8c868077322c73e816f1d1100be64681751cfd00660f4801901ea016c10981f70436081c017810f06ea08240d68116805f03d410d8007040e08640018611030e00bc01d868d1d323a446f785ad132a28e41848930805f18440bf8e551c5a3a4c310808f01fe074401780f3039f0c2449341878c22061c05381cf1d4d04e641687ff0271088608b8209841239fc74481871cf108261048e7d02ba))) (q (q (ReplayFast.packedGroup 5 0x12000c0050022085c0004011840a0012000c005003e00fc77484d702b6000c08c81950f3e1a2c05680bb042207640c4813d03021e74226821f01b20cb4008870f11ae001c018802f08aa009c015800102ea055c71b8ea71b7e3a6c137831705690006065802f00aa0374014802d033e05fc0d180010172326a016cc2518e232cc0d380928057068401b4029805205fc621824718d500a663882471891009e01380fd005231bc62b8c47195e026c604402981fa078c0f3816f048e342a013c7390302009c0458029032606840a8836c805332b40f28c9c804f00b404181a1033e05b47a786bf004a31bc0528c46804b05241b64011800a1e7c3458ee902b61ce402480110c4e1b0c30a88290baa0114201805a804330b40b78d788033093c119822f07ad005e0ed80048027310c27085df18210036183800480131a1451d4007815e00c2002c21f0e1e0014057800903f607dc001800d0032004c00388bf1cb1001e00281ad001202dc0fd81f704a6005c003817f02ae39540148c78802f16ac237849504b2188a009c019001a06b400280af001207ec009815d014e094c00385ab08de399473386811c95004e006800503f6002400c81bd0c6602bc0fb8e4f00260532006c00303ee07ec00481ad001a011c02981bd0c6600140578ee9002e006400984fd1cfe039473c4019800607dc0fd8009002e06b477481bd0c6618c400280af0e7206bc07a80c50b5615ec2358117020a067400c4017802e22fc0d78876801300140fd8739000600fc00f8009004e0644057801b004a06f431884d91dd2008400680d7005e16ac0b84025804a0012013c21f0012007c01f800503f61ce4057800b00e2035c01281bd00420b2a012c6c3021a1542010c005015e07ec0fb81bd0c66004c012810d003204e43ff81b68033001405780c103ee1ce41a482750226146402e8ecd0439004e05b8355025e0d0a005c1fb1dd100260fd801f000a115405b81f700060024005847902ae0064010819100a602bc00d870f037a004c03b86310c5a0d5426c881b004a3ba409c802f183e328c0cf827d00ea05ec0c180cb01a225b40d08c6b01d60242010c1fb0012002c0ab8ee918f100660fd80090016055c00282dd015e006c00c8d3b18f2081c3fc401980e6081c09a400b801207ec39c803f000a03040fb8003000e16ac237800b05ba02bc00d801900e6081c0fc813502d200340b8870f05c2125436f8d50803339947338e4b1a761a0426f872e80170014003846f03f616ac004800b1cca399c10f803f015e006c7258d3b0d020592005c005000e11bc0fd85ab0e7200fc0018191015e006c00c81711d06) (ReplayFast.packedGroup 4 0x3c331812d028602b2007c04f0006001c00083b3001e065400f81aa801f0014001815b06aa0894009812d03b201fa003c00502b606243bc4001800a1ce40ec80010006135c027815b003e001c096813d087204ec10a819501dd001e0028ee9001e00040ad80070872006410a81950025006628a84ff02fe125a003c005007e3ba4007821f0086084410b80010216135c027815b0026034c06381950032001439c81d9000e00c401783450182035c2e780d500f5006646b870e802700fc0dc81c111ad003e00280011dd2135c0ad801f01c610c421e82a3025e02d4205806d017500060028ee9007e000c26b844d02b6007c19b868b0f3e04640c08189027a00040078197004e08440308225013a1154008800503ba0de40118021004a216406e81bb0ae201540098c4f024a316c0338c2a802703740dd815300aa004c60b8019024631cc17381f080270324375808d1f8a1ae40528c4b00260f3a012cc6d188a322462a8c0703da3082011c023004a00a428b8d5f1c7a37ec6828e870076032404b40299ae6366c6be8d6d0136331a012cdc91aca39147458d0d03da3802011c0231d3500860b78021005637c467d8d551cf600a46dd402182de00846618d691a26091c012402b8a2e356c6e08df71a023a04014c0e902920b9c0544027842e)) (q (ReplayFast.packedGroup 3 0x7dc04f401180021cd405586d10db900160fd800702c60012003c0010e69001600b820a800307ec0018001002e001400e801480031c3c003801103ee002c002800105ca03d40098173007a0984087822d046214d42f94013802600fc00f80b7101e00c4083800105c9004e00b81b4800b087c0fd80210e72004c01f80d7022a006c0c58005002e000427e8011000e07dc0a8801900c61e1c6ac8e911b7e37d4173812b02ce00ca010c00b000203d2009c37503f6004c0008005018900660a78151193d004e0fd800b005d003600680f8801f00342214005812a0012003c2110009000602780031dd2001c00083b3075e) (q (ReplayFast.packedGroup 2 0x21b2000c0011531002e39c800b000a0022005c0050e7228e2003c163055e003a002c00103ee087c00b871503f6002c00285150022001c4c789710afe02ac0be800d12da228c0698120800f0004008800503f607dc38a82af000e1cd40078a32800f0abc3448ad5000e003e055800e80231a1400281fb0022) (ReplayFast.packedGroup 1 0xfd8003000a00040eb8007039628e2003c00103ae0014349800880031ce40058005000e1a240004007843e002c34480170e2a00145678997000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30827 : (runProg 6 (evenMask 217) (s30827,get4 s30827 0) p30827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h64 h74 h79 h80 h84 h96 h99 h108 h116 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s30827 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4725 u120 120) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1002 84),(R (R Z5605 u96 96) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1876,Z6720,Z1876,Z1876⟩,⟨Z2837,(R Z7627 u108 108),Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4964,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),Z5738,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2042,Z6845,Z2042,Z2042⟩,⟨Z3231,(R Z7779 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u74 Z469 74),(R Z5327 u96 96),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨Z1391,Z6008,Z1391,Z1391⟩,⟨Z2251,(R Z7019 u99 99),Z2251,Z2251⟩,Z3521⟩,⟨⟨Z652,(R Z5485 u120 120),Z652,Z652⟩,⟨(R u64 Z1615 64),Z6426,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u57 Z2512 57),Z7356,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4801,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1028,(R (R Z5629 u96 96) u120 120),Z1028,Z1028⟩,⟨Z1921,Z6758,Z1921,Z1921⟩,⟨Z2888,Z7692,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z305 7),(R Z5209 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1204 u20 20),(R Z5788 u127 127),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R Z2077 u120 120),(R Z6866 u99 99),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3322,(R (R Z7823 u99 99) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u74 Z489 74),Z5368,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u84 Z1429 84),Z6084,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2325,Z7217,Z2325,Z2325⟩,Z3609⟩,⟨⟨(R u7 Z716 7),(R Z5508 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,Z6492,Z1726,Z1726⟩,⟨(R u116 Z2599 116),Z7503,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4846 u120 120),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1077,(R (R Z5649 u96 96) u127 127),Z1077,Z1077⟩,⟨Z1965,Z6798,Z1965,Z1965⟩,⟨(R u121 Z2964 121),Z7722,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z332 71),Z5253,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R (R Z5836 u120 120) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2123 121),(R Z6913 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3378⟩,⟨⟨(R Z544 u79 79),Z5425,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1495,Z6232,Z1495,Z1495⟩,⟨(R u126 Z2394 126),(R Z7253 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3663⟩,⟨⟨(R u1 Z814 1),Z5532,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1766,Z6568,Z1766,Z1766⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7549 u99 99),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R Z4312 u127 127)⟩⟩,⟨⟨⟨Z141,(R Z4886 u120 120),Z141,Z141⟩,⟨Z1125,(R Z5686 u127 127),Z1125,Z1125⟩,⟨(R u7 Z1992 7),Z6821,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7749 u99 99),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5303,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1347,(R Z5868 u127 127),Z1347,Z1347⟩,⟨Z2198,Z6983,Z2198,Z2198⟩,Z3445⟩,⟨⟨Z599,Z5452,Z599,Z599⟩,⟨Z1560,Z6356,Z1560,Z1560⟩,⟨Z2429,(R Z7283 u108 108),Z2429,Z2429⟩,Z3729⟩,⟨⟨(R u84 Z901 84),Z5577,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1820,(R (R Z6640 u99 99) u108 108),Z1820,Z1820⟩,⟨Z2769,Z7596,Z2769,Z2769⟩,(R (R Z4458 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4749,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1007 84),(R Z5609 u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1893,Z6726,Z1893,Z1893⟩,⟨Z2849,(R Z7639 u108 108),Z2849,Z2849⟩⟩,⟨⟨Z269,(R (R Z4988 u96 96) u120 120),Z269,Z269⟩,⟨(R u71 Z1169 71),Z5754,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2049,Z6850,Z2049,Z2049⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7787 u108 108),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u74 Z476 74),(R Z5340 u96 96),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1395,Z6028,Z1395,Z1395⟩,⟨Z2258,Z7026,Z2258,Z2258⟩,Z3546⟩,⟨⟨(R u80 (R u74 Z679 74) 80),(R Z5491 u120 120),(R u80 (R u74 Z679 74) 80),(R u80 (R u74 Z679 74) 80)⟩,⟨(R u1 Z1666 1),Z6440,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z7367,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4813 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1047,(R Z5633 u96 96),Z1047,Z1047⟩,⟨Z1925,Z6763,Z1925,Z1925⟩,⟨(R u121 Z2950 121),Z7702,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z314 7),Z5224,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1209 84),(R Z5808 u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2081 u120 120),Z6871,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3328,(R Z7831 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z493,Z5395,Z493,Z493⟩,⟨(R u84 Z1440 84),Z6172,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2345,(R Z7223 u108 108),Z2345,Z2345⟩,Z3620⟩,⟨⟨(R u7 Z723 7),(R Z5512 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1739,(R Z6508 u99 99),Z1739,Z1739⟩,⟨Z2625,Z7513,Z2625,Z2625⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4856 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,Z5658,Z1103,Z1103⟩,⟨Z1971,(R Z6802 u108 108),Z1971,Z1971⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7733,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z5261,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1288,(R Z5852 u127 127),Z1288,Z1288⟩,⟨Z2136,Z6950,Z2136,Z2136⟩,Z3385⟩,⟨⟨Z555,Z5429,Z555,Z555⟩,⟨Z1499,Z6252,Z1499,Z1499⟩,⟨Z2407,Z7259,Z2407,Z2407⟩,Z3690⟩,⟨⟨(R u65 Z845 65),(R Z5541 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,Z6584,Z1771,Z1771⟩,⟨Z2719,(R Z7561 u108 108),Z2719,Z2719⟩,(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4893 u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1129,Z5698,Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z6831,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3197 126),Z7754,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5307 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1361,(R (R Z5872 u120 120) u127 127),Z1361,Z1361⟩,⟨(R (R Z2236 u99 99) u108 108),Z6992,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3454⟩,⟨⟨Z615,Z5456,Z615,Z615⟩,⟨Z1569,(R Z6376 u99 99),Z1569,Z1569⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z7313 u99 99),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3739⟩,⟨⟨Z915,(R Z5583 u127 127),Z915,Z915⟩,⟨Z1827,(R Z6660 u108 108),Z1827,Z1827⟩,⟨(R u126 Z2806 126),(R Z7601 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4467 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4782,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5616 u96 96) u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1899,Z6750,Z1899,Z1899⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7667 u99 99),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z294,Z5040,Z294,Z294⟩,⟨(R u71 Z1175 71),(R Z5773 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2055,(R Z6856 u99 99),Z2055,Z2055⟩,⟨(R u64 (R u62 Z3278 62) 64),(R (R Z7799 u99 99) u108 108),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u74 Z481 74),(R Z5345 u96 96),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨Z1401,Z6052,Z1401,Z1401⟩,⟨Z2267,Z7179,Z2267,Z2267⟩,Z3566⟩,⟨⟨(R u74 Z685 74),(R Z5498 u127 127),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u65 Z1695 65),Z6460,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2556,(R Z7380 u99 99),Z2556,Z2556⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4829 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1060,(R Z5638 u96 96),Z1060,Z1060⟩,⟨Z1951,Z6771,Z1951,Z1951⟩,⟨(R u121 Z2956 121),(R Z7708 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z5234 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R (R Z5815 u120 120) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),(R Z6878 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3353,Z7841,Z3353,Z3353⟩⟩,⟨⟨Z515,(R Z5409 u120 120),Z515,Z515⟩,⟨Z1461,Z6192,Z1461,Z1461⟩,⟨(R u126 Z2380 126),(R Z7241 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3642⟩,⟨⟨(R u80 Z799 80),(R Z5517 u96 96),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1749,Z6524,Z1749,Z1749⟩,⟨(R u116 Z2644 116),Z7525,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4867 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,Z5665,Z1114,Z1114⟩,⟨Z1975,Z6808,Z1975,Z1975⟩,⟨(R u57 Z3034 57),Z7738,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z5284 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u74 Z1320 74),(R Z5857 u120 120),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z6955 u108 108),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,Z3422⟩,⟨⟨(R u74 Z574 74),(R Z5435 u96 96),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u126 Z1544 126),(R Z6268 u99 99),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2415,(R Z7265 u99 99),Z2415,Z2415⟩,Z3708⟩,⟨⟨(R u65 Z856 65),(R Z5558 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1779,(R Z6604 u99 99),Z1779,Z1779⟩,⟨(R (R Z2744 u54 54) u61 61),Z7582,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4402⟩⟩,⟨⟨⟨Z189,(R Z4901 u120 120),Z189,Z189⟩,⟨(R u7 Z1139 7),(R Z5704 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R Z6835 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3207 126),(R Z7763 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5312 u127 127),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1375,Z5976,Z1375,Z1375⟩,⟨(R (R Z2240 u99 99) u108 108),Z7001,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3498⟩,⟨⟨Z623,(R Z5470 u120 120),Z623,Z623⟩,⟨Z1590,Z6400,Z1590,Z1590⟩,⟨Z2454,Z7326,Z2454,Z2454⟩,Z3753⟩,⟨⟨(R Z942 u20 20),(R Z5590 u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1836,Z6680,Z1836,Z1836⟩,⟨(R u126 Z2818 126),(R Z7612 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4645 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4796 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5625 u96 96),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1909,Z6754,Z1909,Z1909⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7674 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z298,(R Z5053 u127 127),Z298,Z298⟩,⟨Z1197,(R Z5782 u127 127),Z1197,Z1197⟩,⟨Z2067,Z6860,Z2067,Z2067⟩,⟨Z3318,(R Z7814 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u74 Z485 74),(R (R Z5351 u96 96) u127 127),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1410,Z6072,Z1410,Z1410⟩,⟨(R (R Z2316 u46 46) u61 61),Z7185,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3589⟩,⟨⟨(R u80 Z692 80),(R Z5503 u120 120),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1712,Z6472,Z1712,Z1712⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7392 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4838,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1073,(R (R Z5644 u96 96) u120 120),Z1073,Z1073⟩,⟨Z1956,(R Z6775 u108 108),Z1956,Z1956⟩,⟨(R u121 Z2960 121),(R Z7715 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z5243 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1270 121),(R Z5831 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2115 121),Z6906,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3372⟩,⟨⟨Z535,Z5419,Z535,Z535⟩,⟨Z1481,Z6210,Z1481,Z1481⟩,⟨(R u126 Z2388 126),Z7248,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3649⟩,⟨⟨(R (R u80 (R Z807 u79 79) 80) u96 96),Z5524,(R (R u80 (R Z807 u79 79) 80) u96 96),(R (R u80 (R Z807 u79 79) 80) u96 96)⟩,⟨Z1761,Z6548,Z1761,Z1761⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7535 u108 108),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4875 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1119,Z5673,Z1119,Z1119⟩,⟨(R u7 Z1984 7),(R Z6814 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3058 121),(R Z7744 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z5295 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u74 Z1331 74),Z5864,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R Z2183 u108 108),Z6973,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3428⟩,⟨⟨(R u80 (R u74 Z583 74) 80),(R Z5439 u96 96),(R u80 (R u74 Z583 74) 80),(R u80 (R u74 Z583 74) 80)⟩,⟨Z1553,(R Z6280 u108 108),Z1553,Z1553⟩,⟨Z2425,(R (R Z7274 u99 99) u108 108),Z2425,Z2425⟩,Z3715⟩,⟨⟨(R Z885 u20 20),(R Z5563 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1790,Z6620,Z1790,Z1790⟩,⟨Z2757,Z7591,Z2757,Z2757⟩,(R Z4418 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4937,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5714 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R Z6841 u99 99),Z2030,Z2030⟩,⟨(R u64 Z3217 64),(R Z7772 u108 108),(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R u65 Z427 65),Z5323,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1386,Z5992,Z1386,Z1386⟩,⟨Z2246,(R Z7009 u99 99),Z2246,Z2246⟩,Z3505⟩,⟨⟨(R Z646 u79 79),Z5477,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z6412,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u80 Z2489 80),(R Z7346 u99 99),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3763⟩,⟨⟨Z969,(R Z5596 u96 96),Z969,Z969⟩,⟨(R u116 Z1860 116),Z6708,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2827,Z7618,Z2827,Z2827⟩,(R Z4706 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4726 u120 120) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5606 u96 96),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1879,Z6723,Z1879,Z1879⟩,⟨Z2839,Z7634,Z2839,Z2839⟩⟩,⟨⟨Z247,(R Z4965 u127 127),Z247,Z247⟩,⟨(R u71 Z1163 71),(R Z5742 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2043,Z6847,Z2043,Z2043⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7781 u99 99),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u74 Z470 74),Z5336,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨Z1392,Z6012,Z1392,Z1392⟩,⟨Z2253,Z7022,Z2253,Z2253⟩,Z3522⟩,⟨⟨(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),Z5486,(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R u64 Z1624 64),Z6428,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u57 Z2515 57),(R Z7358 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4810 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,(R Z5630 u96 96),Z1032,Z1032⟩,⟨Z1922,Z6759,Z1922,Z1922⟩,⟨(R u64 Z2898 64),(R Z7693 u108 108),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z5219 u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1205 u20 20),(R Z5795 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2078,(R Z6868 u99 99),Z2078,Z2078⟩,⟨Z3324,(R Z7826 u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u74 Z490 74),(R Z5381 u127 127),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨Z1430,(R Z6088 u108 108),Z1430,Z1430⟩,⟨Z2336,(R Z7220 u99 99),Z2336,Z2336⟩,Z3610⟩,⟨⟨(R u7 Z719 7),(R Z5509 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,Z6496,Z1729,Z1729⟩,⟨(R u116 Z2602 116),(R Z7505 u99 99),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4847,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,(R (R Z5650 u96 96) u120 120),Z1079,Z1079⟩,⟨Z1966,(R Z6799 u99 99),Z1966,Z1966⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7723 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5255 u120 120),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u121 Z1279 121),(R Z5837 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),(R Z6925 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3380⟩,⟨⟨(R Z545 u79 79),Z5426,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1496,Z6240,Z1496,Z1496⟩,⟨Z2401,Z7254,Z2401,Z2401⟩,Z3665⟩,⟨⟨(R u1 Z817 1),Z5534,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1767,Z6572,Z1767,Z1767⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7552,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z4316⟩⟩,⟨⟨⟨Z156,Z4887,Z156,Z156⟩,⟨Z1126,Z5691,Z1126,Z1126⟩,⟨(R u7 Z1993 7),Z6823,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7750 u99 99) u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5304 u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1349,(R Z5869 u120 120),Z1349,Z1349⟩,⟨Z2207,(R Z6985 u99 99),Z2207,Z2207⟩,Z3446⟩,⟨⟨Z600,(R Z5453 u127 127),Z600,Z600⟩,⟨Z1564,Z6360,Z1564,Z1564⟩,⟨Z2432,Z7286,Z2432,Z2432⟩,Z3732⟩,⟨⟨(R u84 Z904 84),(R Z5578 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1822,(R Z6644 u99 99),Z1822,Z1822⟩,⟨Z2770,Z7597,Z2770,Z2770⟩,(R (R Z4459 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4771 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1008 84),(R Z5610 u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1894,(R Z6727 u108 108),Z1894,Z1894⟩,⟨Z2850,Z7646,Z2850,Z2850⟩⟩,⟨⟨Z270,(R Z4989 u96 96),Z270,Z270⟩,⟨(R u71 Z1171 71),Z5759,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2052,Z6851,Z2052,Z2052⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7791 u108 108),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u74 Z478 74),(R Z5342 u96 96),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1397,Z6036,Z1397,Z1397⟩,⟨Z2260,(R Z7027 u108 108),Z2260,Z2260⟩,Z3547⟩,⟨⟨(R u80 Z680 80),Z5492,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u1 Z1672 1),Z6448,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),Z7371,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4824,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1049,(R (R Z5635 u96 96) u120 120),Z1049,Z1049⟩,⟨Z1928,Z6766,Z1928,Z1928⟩,⟨(R u121 Z2952 121),Z7704,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z315 7),Z5226,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5810 u127 127),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2082 u120 120),Z6873,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3333,(R Z7833 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z497,(R Z5396 u127 127),Z497,Z497⟩,⟨(R Z1443 u96 96),Z6180,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2346,Z7224,Z2346,Z2346⟩,Z3632⟩,⟨⟨(R u7 Z725 7),(R Z5513 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1740,Z6512,Z1740,Z1740⟩,⟨Z2630,(R Z7515 u99 99),Z2630,Z2630⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4859,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R Z5660 u120 120),Z1105,Z1105⟩,⟨Z1972,Z6805,Z1972,Z1972⟩,⟨Z3018,(R Z7734 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),Z5280,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5853,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6951,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3386⟩,⟨⟨Z556,(R Z5431 u96 96),Z556,Z556⟩,⟨(R u126 Z1533 126),Z6256,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2412,(R Z7261 u108 108),Z2412,Z2412⟩,Z3691⟩,⟨⟨(R u65 Z847 65),(R Z5550 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,(R Z6588 u108 108),Z1773,Z1773⟩,⟨Z2735,Z7568,Z2735,Z2735⟩,(R Z4369 u96 96)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4895 u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1132 7),(R Z5699 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),(R Z6832 u99 99),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3198 126),(R Z7755 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z5309 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1370,Z5956,Z1370,Z1370⟩,⟨(R (R Z2237 u99 99) u108 108),Z6995,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3456⟩,⟨⟨Z618,Z5459,Z618,Z618⟩,⟨Z1574,Z6380,Z1574,Z1574⟩,⟨(R (R Z2451 u79 79) u127 127),Z7314,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3741⟩,⟨⟨Z917,(R (R Z5585 u120 120) u127 127),Z917,Z917⟩,⟨Z1829,Z6664,Z1829,Z1829⟩,⟨(R u126 Z2807 126),Z7602,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4468 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4783 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5620 u96 96),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1902,Z6751,Z1902,Z1902⟩,⟨(R (R Z2873 u120 120) u127 127),(R (R Z7669 u99 99) u108 108),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z295,Z5047,Z295,Z295⟩,⟨Z1177,(R Z5778 u127 127),Z1177,Z1177⟩,⟨Z2056,Z6857,Z2056,Z2056⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7802 u99 99),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u74 Z482 74),(R Z5347 u96 96),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1404,Z6056,Z1404,Z1404⟩,⟨Z2295,(R Z7181 u99 99),Z2295,Z2295⟩,Z3568⟩,⟨⟨(R u80 (R u74 Z689 74) 80),Z5499,(R u80 (R u74 Z689 74) 80),(R u80 (R u74 Z689 74) 80)⟩,⟨(R u65 Z1703 65),Z6464,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z7383,Z2560,Z2560⟩,Z3825⟩⟩,⟨⟨⟨Z35,(R (R Z4835 u96 96) u120 120),Z35,Z35⟩,⟨Z1067,(R (R Z5640 u96 96) u120 120),Z1067,Z1067⟩,⟨Z1952,(R Z6772 u99 99),Z1952,Z1952⟩,⟨(R u121 Z2957 121),(R Z7712 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5235 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),Z5821,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),(R Z6880 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3355,(R Z7845 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z518,(R (R Z5416 u120 120) u127 127),Z518,Z518⟩,⟨Z1464,Z6200,Z1464,Z1464⟩,⟨(R u126 Z2382 126),Z7242,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3644⟩,⟨⟨(R u80 Z802 80),(R (R Z5518 u96 96) u120 120),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1755,Z6532,Z1755,Z1755⟩,⟨(R u116 Z2646 116),Z7526,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4048 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4868,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1115,(R Z5669 u120 120),Z1115,Z1115⟩,⟨Z1976,(R Z6811 u99 99),Z1976,Z1976⟩,⟨(R u121 Z3046 121),Z7740,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z361 71),Z5287,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u74 Z1322 74),(R Z5859 u127 127),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z6961,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,Z3424⟩,⟨⟨(R u74 Z575 74),(R Z5436 u96 96),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R u126 Z1545 126),Z6270,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2417,(R Z7268 u108 108),Z2417,Z2417⟩,Z3710⟩,⟨⟨Z859,Z5559,Z859,Z859⟩,⟨Z1782,Z6608,Z1782,Z1782⟩,⟨Z2748,Z7588,Z2748,Z2748⟩,Z4407⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4902 u120 120) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5706 u120 120) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z6838,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3208 126),(R Z7765 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z5313,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1377,Z5980,Z1377,Z1377⟩,⟨(R Z2241 u99 99),Z7003,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3500⟩,⟨⟨Z625,(R Z5472 u127 127),Z625,Z625⟩,⟨(R (R Z1600 u79 79) u96 96),Z6404,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2459,(R Z7328 u108 108),Z2459,Z2459⟩,Z3754⟩,⟨⟨Z943,(R Z5591 u96 96),Z943,Z943⟩,⟨(R Z1839 u52 52),Z6688,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2821 u120 120),(R Z7613 u99 99),(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R Z4646 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4797,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5626 u96 96),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1918,Z6755,Z1918,Z1918⟩,⟨(R Z2877 u127 127),Z7675,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z5055 u120 120) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1198,(R Z5783 u120 120),Z1198,Z1198⟩,⟨Z2069,(R Z6863 u99 99),Z2069,Z2069⟩,⟨Z3319,(R (R Z7819 u99 99) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u74 Z486 74),Z5355,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1413,(R Z6076 u99 99),Z1413,Z1413⟩,⟨(R (R Z2318 u46 46) u61 61),Z7203,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3593⟩,⟨⟨(R u80 Z693 80),Z5504,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1715,Z6476,Z1715,Z1715⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7394 u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4839,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1074,(R (R Z5646 u96 96) u127 127),Z1074,Z1074⟩,⟨Z1957,Z6776,Z1957,Z1957⟩,⟨(R u121 Z2961 121),Z7718,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5244 u96 96) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1271 121),(R Z5832 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),Z6907,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3373⟩,⟨⟨(R Z540 u79 79),Z5421,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1485,Z6212,Z1485,Z1485⟩,⟨(R u126 Z2390 126),(R Z7250 u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3651⟩,⟨⟨(R (R u80 (R Z808 u79 79) 80) u96 96),Z5527,(R (R u80 (R Z808 u79 79) 80) u96 96),(R (R u80 (R Z808 u79 79) 80) u96 96)⟩,⟨Z1762,Z6552,Z1762,Z1762⟩,⟨(R u116 Z2700 116),(R Z7546 u99 99),(R u116 Z2700 116),(R u116 Z2700 116)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4876,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1121,(R Z5677 u120 120),Z1121,Z1121⟩,⟨(R u7 Z1986 7),Z6815,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3060 121),Z7745,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5297 u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1336,(R Z5865 u127 127),Z1336,Z1336⟩,⟨Z2189,(R Z6975 u99 99),Z2189,Z2189⟩,Z3430⟩,⟨⟨(R u80 (R u74 Z584 74) 80),(R (R Z5440 u96 96) u120 120),(R u80 (R u74 Z584 74) 80),(R u80 (R u74 Z584 74) 80)⟩,⟨Z1554,Z6284,Z1554,Z1554⟩,⟨Z2426,(R Z7275 u99 99),Z2426,Z2426⟩,Z3725⟩,⟨⟨(R Z887 u20 20),(R Z5565 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1791,Z6628,Z1791,Z1791⟩,⟨Z2761,Z7592,Z2761,Z2761⟩,(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4939 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),Z5717,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2031,Z6842,Z2031,Z2031⟩,⟨(R u64 Z3219 64),(R Z7776 u99 99),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5324 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,Z5996,Z1388,Z1388⟩,⟨Z2247,(R Z7016 u99 99),Z2247,Z2247⟩,Z3506⟩,⟨⟨(R Z647 u79 79),(R Z5478 u120 120),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R Z1605 u79 79) u127 127),Z6416,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u80 Z2495 80),Z7347,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3775⟩,⟨⟨(R u84 Z997 84),(R (R Z5597 u96 96) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u116 Z1863 116),Z6715,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2830,(R Z7619 u108 108),Z2830,Z2830⟩,(R Z4707 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4727 u120 120) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5607 u96 96) u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1885,(R Z6724 u99 99),Z1885,Z1885⟩,⟨Z2842,(R Z7636 u99 99),Z2842,Z2842⟩⟩,⟨⟨Z267,(R Z4979 u96 96),Z267,Z267⟩,⟨(R u71 Z1165 71),(R (R Z5751 u120 120) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2044,Z6848,Z2044,Z2044⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7782,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u74 Z472 74),Z5338,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1393,(R Z6016 u108 108),Z1393,Z1393⟩,⟨Z2255,(R Z7023 u108 108),Z2255,Z2255⟩,Z3524⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z5487 u127 127),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1659,Z6432,Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z7364,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4811,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,(R (R Z5631 u96 96) u127 127),Z1044,Z1044⟩,⟨Z1923,(R Z6760 u108 108),Z1923,Z1923⟩,⟨(R u57 Z2947 57),Z7697,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z5221 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1206,(R Z5806 u127 127),Z1206,Z1206⟩,⟨(R Z2079 u120 120),Z6869,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3325,(R (R Z7827 u99 99) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u74 Z491 74),Z5382,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u84 Z1434 84),Z6092,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2342,Z7221,Z2342,Z2342⟩,Z3611⟩,⟨⟨(R u7 Z720 7),(R Z5510 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1734,Z6500,Z1734,Z1734⟩,⟨Z2611,Z7506,Z2611,Z2611⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4848 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R (R (R Z5651 u96 96) u120 120) u127 127),Z1082,Z1082⟩,⟨Z1968,Z6800,Z1968,Z1968⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7727 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z334,(R Z5257 u127 127),Z334,Z334⟩,⟨(R u121 Z1280 121),(R Z5847 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),Z6926,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3382⟩,⟨⟨Z546,Z5427,Z546,Z546⟩,⟨Z1497,Z6244,Z1497,Z1497⟩,⟨Z2402,Z7256,Z2402,Z2402⟩,Z3668⟩,⟨⟨(R u1 Z823 1),Z5537,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1768,(R Z6576 u99 99),Z1768,Z1768⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7554,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,(R Z4320 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4888 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1127,(R Z5695 u120 120),Z1127,Z1127⟩,⟨(R u7 Z1995 7),(R Z6825 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7751 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z5305,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1355,(R (R Z5870 u120 120) u127 127),Z1355,Z1355⟩,⟨Z2228,Z6986,Z2228,Z2228⟩,Z3447⟩,⟨⟨Z606,Z5454,Z606,Z606⟩,⟨Z1565,Z6368,Z1565,Z1565⟩,⟨Z2438,(R Z7287 u108 108),Z2438,Z2438⟩,Z3733⟩,⟨⟨(R u84 Z905 84),(R Z5580 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1823,(R Z6652 u99 99),Z1823,Z1823⟩,⟨Z2771,(R Z7598 u99 99),Z2771,Z2771⟩,(R Z4464 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4776,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5614 u96 96) u120 120),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1895,Z6728,Z1895,Z1895⟩,⟨Z2851,Z7654,Z2851,Z2851⟩⟩,⟨⟨Z271,(R (R Z4990 u96 96) u127 127),Z271,Z271⟩,⟨(R u71 Z1172 71),(R Z5760 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2053,(R Z6852 u108 108),Z2053,Z2053⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7793 u108 108),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u74 Z479 74),(R Z5343 u96 96),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z1398,Z6040,Z1398,Z1398⟩,⟨Z2264,(R Z7031 u108 108),Z2264,Z2264⟩,Z3550⟩,⟨⟨(R u74 Z683 74),Z5494,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u65 Z1692 65),Z6452,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),(R Z7378 u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4825 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1054,(R Z5636 u96 96),Z1054,Z1054⟩,⟨Z1931,Z6768,Z1931,Z1931⟩,⟨(R u121 Z2954 121),(R Z7705 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z316 7),Z5227,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,(R Z5811 u120 120),Z1235,Z1235⟩,⟨Z2083,(R Z6874 u108 108),Z2083,Z2083⟩,⟨Z3351,(R Z7837 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z503,(R Z5400 u120 120),Z503,Z503⟩,⟨Z1447,Z6184,Z1447,Z1447⟩,⟨Z2347,Z7227,Z2347,Z2347⟩,Z3633⟩,⟨⟨(R u80 Z795 80),(R Z5515 u96 96),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1743,Z6516,Z1743,Z1743⟩,⟨Z2632,Z7516,Z2632,Z2632⟩,Z4004⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4861,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1107,(R Z5662 u127 127),Z1107,Z1107⟩,⟨Z1973,Z6806,Z1973,Z1973⟩,⟨(R u57 Z3029 57),Z7735,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z340 7),Z5281,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),(R Z5854 u120 120),(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),(R Z6952 u99 99),(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,Z3388⟩,⟨⟨Z566,(R Z5433 u96 96),Z566,Z566⟩,⟨(R u126 Z1535 126),Z6260,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2413,Z7262,Z2413,Z2413⟩,Z3696⟩,⟨⟨(R u65 Z849 65),Z5551,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1776,Z6592,Z1776,Z1776⟩,⟨(R (R Z2740 u54 54) u61 61),Z7572,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4390⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4897 u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1135 7),(R Z5701 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),Z6833,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3199 126),(R Z7759 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z5310 u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1373,Z5964,Z1373,Z1373⟩,⟨(R Z2238 u108 108),Z6996,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3458⟩,⟨⟨Z620,(R Z5461 u120 120),Z620,Z620⟩,⟨Z1577,Z6384,Z1577,Z1577⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z7316 u108 108),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3750⟩,⟨⟨(R Z938 u20 20),(R Z5586 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1831,Z6672,Z1831,Z1831⟩,⟨(R u126 Z2815 126),Z7606,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4631⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4784,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1013 84),(R (R Z5622 u96 96) u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1903,Z6752,Z1903,Z1903⟩,⟨(R Z2874 u120 120),(R Z7672 u99 99),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z296,(R Z5048 u120 120),Z296,Z296⟩,⟨Z1182,Z5779,Z1182,Z1182⟩,⟨Z2058,Z6858,Z2058,Z2058⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7808 u108 108),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u74 Z483 74),(R (R Z5349 u96 96) u120 120),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1406,Z6060,Z1406,Z1406⟩,⟨Z2308,Z7182,Z2308,Z2308⟩,Z3570⟩,⟨⟨(R u80 (R u74 Z690 74) 80),(R Z5500 u120 120),(R u80 (R u74 Z690 74) 80),(R u80 (R u74 Z690 74) 80)⟩,⟨(R u65 Z1704 65),(R Z6468 u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7384 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4836 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1070,(R (R Z5642 u96 96) u127 127),Z1070,Z1070⟩,⟨Z1953,Z6773,Z1953,Z1953⟩,⟨(R u121 Z2958 121),(R Z7713 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5236 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1265 121),Z5828,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2097 57),Z6903,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3357⟩,⟨⟨Z519,(R Z5417 u127 127),Z519,Z519⟩,⟨(R (R Z1469 u30 30) u61 61),Z6204,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),(R Z7244 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3645⟩,⟨⟨(R (R u80 (R Z805 u79 79) 80) u96 96),(R Z5519 u96 96),(R (R u80 (R Z805 u79 79) 80) u96 96),(R (R u80 (R Z805 u79 79) 80) u96 96)⟩,⟨Z1759,Z6536,Z1759,Z1759⟩,⟨(R Z2665 u99 99),(R Z7527 u108 108),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z4197⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4869,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1116,Z5670,Z1116,Z1116⟩,⟨Z1977,Z6812,Z1977,Z1977⟩,⟨(R u121 Z3047 121),(R Z7741 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5290,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u74 Z1326 74),(R (R Z5861 u120 120) u127 127),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u74 Z2169 74),Z6965,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3425⟩,⟨⟨(R u80 Z577 80),(R Z5437 u96 96),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u126 Z1546 126),Z6272,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2418,(R Z7272 u99 99),Z2418,Z2418⟩,Z3712⟩,⟨⟨Z864,Z5561,Z864,Z864⟩,⟨Z1787,Z6612,Z1787,Z1787⟩,⟨Z2749,Z7589,Z2749,Z2749⟩,Z4408⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4903 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5707 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),Z6839,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3209 126),(R Z7769 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z5314 u96 96),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1379,Z5984,Z1379,Z1379⟩,⟨Z2243,(R Z7005 u108 108),Z2243,Z2243⟩,Z3501⟩,⟨⟨Z631,Z5473,Z631,Z631⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6408,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R u64 Z2462 64),Z7337,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3755⟩,⟨⟨(R u84 Z944 84),(R Z5592 u96 96),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u116 Z1856 116),(R Z6692 u108 108),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2825,(R (R Z7614 u99 99) u108 108),Z2825,Z2825⟩,(R Z4648 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1017 84),(R Z5627 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1919,Z6756,Z1919,Z1919⟩,⟨(R u64 Z2886 64),Z7677,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u7 Z303 7),(R Z5056 u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1202,(R Z5785 u127 127),Z1202,Z1202⟩,⟨Z2071,(R Z6864 u99 99),Z2071,Z2071⟩,⟨Z3320,(R Z7820 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u74 Z487 74),(R Z5360 u120 120),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R Z1418 u20 20),Z6078,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7204,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3595⟩,⟨⟨(R u74 Z695 74),(R Z5505 u127 127),(R u74 Z695 74),(R u74 Z695 74)⟩,⟨Z1723,(R Z6480 u108 108),Z1723,Z1723⟩,⟨(R u116 Z2589 116),Z7491,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4840,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1075,(R (R Z5647 u96 96) u120 120),Z1075,Z1075⟩,⟨Z1962,Z6794,Z1962,Z1962⟩,⟨(R u121 Z2962 121),(R Z7719 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z5245 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1274 121),(R Z5834 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),(R Z6910 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3375⟩,⟨⟨(R Z541 u79 79),Z5422,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1487,Z6216,Z1487,Z1487⟩,⟨(R u126 Z2391 126),Z7251,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3653⟩,⟨⟨(R (R u80 (R Z809 u79 79) 80) u96 96),Z5528,(R (R u80 (R Z809 u79 79) 80) u96 96),(R (R u80 (R Z809 u79 79) 80) u96 96)⟩,⟨Z1763,(R Z6556 u108 108),Z1763,Z1763⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7547 u99 99),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4881,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1123,Z5678,Z1123,Z1123⟩,⟨(R u7 Z1987 7),Z6817,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,Z7747,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z366 71),(R Z5300 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,(R Z5866 u120 120),Z1341,Z1341⟩,⟨Z2194,Z6976,Z2194,Z2194⟩,Z3441⟩,⟨⟨(R u74 Z586 74),(R Z5441 u96 96),(R u74 Z586 74),(R u74 Z586 74)⟩,⟨Z1556,Z6292,Z1556,Z1556⟩,⟨Z2427,Z7278,Z2427,Z2427⟩,Z3726⟩,⟨⟨(R u84 Z892 84),Z5570,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1818,(R Z6632 u99 99),Z1818,Z1818⟩,⟨Z2766,(R Z7593 u108 108),Z2766,Z2766⟩,(R Z4455 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4950,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5731 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2036,Z6843,Z2036,Z2036⟩,⟨(R u64 Z3220 64),(R Z7777 u99 99),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u65 Z430 65),Z5325,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1389,Z6000,Z1389,Z1389⟩,⟨Z2249,(R Z7017 u99 99),Z2249,Z2249⟩,Z3517⟩,⟨⟨(R Z649 u79 79),(R Z5480 u127 127),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1611,Z6420,Z1611,Z1611⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z7349 u108 108),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3780⟩,⟨⟨(R u84 Z998 84),(R Z5598 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1866 u99 99) u108 108),Z6717,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2833,Z7620,Z2833,Z2833⟩,(R Z4719 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4738 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5608 u96 96),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1888,Z6725,Z1888,Z1888⟩,⟨Z2848,Z7637,Z2848,Z2848⟩⟩,⟨⟨Z268,(R Z4981 u96 96),Z268,Z268⟩,⟨(R u71 Z1167 71),(R Z5752 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2047,(R Z6849 u99 99),Z2047,Z2047⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7783 u108 108),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u74 Z473 74),(R Z5339 u127 127),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1394,Z6020,Z1394,Z1394⟩,⟨Z2257,Z7024,Z2257,Z2257⟩,Z3545⟩,⟨⟨(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),Z5488,(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z6436 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),(R Z7366 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4812 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R Z5632 u96 96),Z1046,Z1046⟩,⟨Z1924,Z6761,Z1924,Z1924⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7699,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z311 7),(R Z5222 u96 96),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1207 u20 20),Z5807,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2080 u120 120),(R Z6870 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3326,(R (R Z7829 u99 99) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u74 Z492 74),(R Z5387 u120 120),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u84 Z1435 84),Z6100,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2344,Z7222,Z2344,Z2344⟩,Z3613⟩,⟨⟨(R u7 Z722 7),(R Z5511 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1735,Z6504,Z1735,Z1735⟩,⟨Z2613,(R Z7508 u108 108),Z2613,Z2613⟩,Z3868⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4852,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1088,(R (R Z5652 u96 96) u127 127),Z1088,Z1088⟩,⟨Z1969,Z6801,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7729 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z5260,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1282,(R (R Z5851 u120 120) u127 127),Z1282,Z1282⟩,⟨Z2131,(R Z6928 u108 108),Z2131,Z2131⟩,Z3384⟩,⟨⟨Z554,(R Z5428 u120 120),Z554,Z554⟩,⟨Z1498,Z6248,Z1498,Z1498⟩,⟨Z2404,(R Z7258 u99 99),Z2404,Z2404⟩,Z3689⟩,⟨⟨(R u65 Z843 65),Z5538,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1770,Z6580,Z1770,Z1770⟩,⟨(R (R u116 Z2713 116) u120 120),(R Z7557 u108 108),(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩,Z4364⟩⟩,⟨⟨⟨Z163,(R Z4891 u120 120),Z163,Z163⟩,⟨Z1128,(R Z5697 u127 127),Z1128,Z1128⟩,⟨(R u7 Z1996 7),Z6830,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7753 u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z387,(R Z5306 u127 127),Z387,Z387⟩,⟨Z1358,(R Z5871 u127 127),Z1358,Z1358⟩,⟨Z2234,(R Z6988 u108 108),Z2234,Z2234⟩,Z3451⟩,⟨⟨Z609,Z5455,Z609,Z609⟩,⟨Z1566,Z6372,Z1566,Z1566⟩,⟨(R Z2449 u79 79),(R Z7289 u108 108),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3737⟩,⟨⟨Z910,(R Z5581 u120 120),Z910,Z910⟩,⟨Z1825,Z6656,Z1825,Z1825⟩,⟨(R u126 Z2803 126),Z7599,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4466 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4781 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1010 84),(R Z5615 u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1897,Z6748,Z1897,Z1897⟩,⟨Z2864,Z7659,Z2864,Z2864⟩⟩,⟨⟨Z293,Z4993,Z293,Z293⟩,⟨(R u71 Z1174 71),Z5772,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2054,Z6855,Z2054,Z2054⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7798 u99 99),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u74 Z480 74),(R Z5344 u96 96),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨Z1400,Z6048,Z1400,Z1400⟩,⟨Z2265,(R Z7033 u108 108),Z2265,Z2265⟩,Z3563⟩,⟨⟨(R u74 Z684 74),(R Z5496 u120 120),(R u74 Z684 74),(R u74 Z684 74)⟩,⟨(R u65 Z1694 65),Z6456,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),(R (R Z7379 u99 99) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4826 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1058,(R (R Z5637 u96 96) u127 127),Z1058,Z1058⟩,⟨Z1937,Z6769,Z1937,Z1937⟩,⟨(R u121 Z2955 121),Z7706,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z317 7),Z5231,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),(R Z5813 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),Z6877,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3352,(R Z7839 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z514,Z5403,Z514,Z514⟩,⟨Z1459,Z6188,Z1459,Z1459⟩,⟨(R u126 Z2377 126),Z7232,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3641⟩,⟨⟨(R u80 Z797 80),(R Z5516 u96 96),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1746,(R Z6520 u108 108),Z1746,Z1746⟩,⟨(R Z2634 u52 52),(R Z7518 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4040 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4866,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1108,Z5663,Z1108,Z1108⟩,⟨Z1974,Z6807,Z1974,Z1974⟩,⟨(R u57 Z3032 57),(R Z7737 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z5282 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),(R Z5856 u127 127),(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨(R (R Z2160 u10 10) u58 58),Z6953,(R (R Z2160 u10 10) u58 58),(R (R Z2160 u10 10) u58 58)⟩,Z3390⟩,⟨⟨(R u80 (R u74 Z573 74) 80),(R Z5434 u96 96),(R u80 (R u74 Z573 74) 80),(R u80 (R u74 Z573 74) 80)⟩,⟨(R u126 Z1536 126),Z6264,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2414,Z7264,Z2414,Z2414⟩,Z3707⟩,⟨⟨(R u65 Z854 65),(R Z5556 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1777,Z6600,Z1777,Z1777⟩,⟨(R (R Z2741 u54 54) u61 61),Z7578,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4392⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4899,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1137 7),(R Z5702 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),Z6834,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3206 126),Z7762,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z5311 u120 120) u127 127),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1374,Z5968,Z1374,Z1374⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6997 u108 108),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3489⟩,⟨⟨Z621,(R Z5463 u127 127),Z621,Z621⟩,⟨Z1579,Z6392,Z1579,Z1579⟩,⟨(R (R Z2453 u79 79) u127 127),Z7322,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3752⟩,⟨⟨(R Z940 u20 20),(R Z5588 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1833,(R Z6676 u108 108),Z1833,Z1833⟩,⟨(R u126 Z2816 126),(R Z7608 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4640 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4786 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5624 u96 96) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1905,Z6753,Z1905,Z1905⟩,⟨(R (R Z2875 u120 120) u127 127),Z7673,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z297,(R Z5050 u127 127),Z297,Z297⟩,⟨Z1196,(R Z5780 u120 120),Z1196,Z1196⟩,⟨Z2061,(R Z6859 u108 108),Z2061,Z2061⟩,⟨Z3317,(R Z7812 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u74 Z484 74),(R Z5350 u96 96),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1407,Z6068,Z1407,Z1407⟩,⟨Z2310,(R Z7184 u108 108),Z2310,Z2310⟩,Z3583⟩,⟨⟨(R u80 (R u74 Z691 74) 80),(R Z5502 u127 127),(R u80 (R u74 Z691 74) 80),(R u80 (R u74 Z691 74) 80)⟩,⟨(R Z1706 u99 99),Z6470,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7388 u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4837 u96 96) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1072,(R Z5643 u96 96),Z1072,Z1072⟩,⟨Z1954,Z6774,Z1954,Z1954⟩,⟨(R u121 Z2959 121),(R (R Z7714 u99 99) u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5239 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1268 121),(R Z5829 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2112 121),Z6905,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3359⟩,⟨⟨Z529,(R Z5418 u96 96),Z529,Z529⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6208 u99 99),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z7245,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3647⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R (R Z5520 u96 96) u127 127),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨Z1760,Z6546,Z1760,Z1760⟩,⟨(R u116 Z2694 116),Z7533,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4240⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4874,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,(R Z5671 u127 127),Z1118,Z1118⟩,⟨(R u7 Z1981 7),Z6813,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3048 121),Z7743,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z5291 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u74 Z1328 74),(R Z5863 u120 120),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u74 Z2171 74),(R Z6967 u108 108),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3427⟩,⟨⟨(R u80 Z578 80),(R Z5438 u96 96),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R Z1547 u96 96),Z6276,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2423,(R Z7273 u99 99),Z2423,Z2423⟩,Z3713⟩,⟨⟨Z882,Z5562,Z882,Z882⟩,⟨Z1788,(R Z6616 u108 108),Z1788,Z1788⟩,⟨Z2755,(R Z7590 u99 99),Z2755,Z2755⟩,(R Z4409 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4936 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),Z5712,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2024 u99 99),Z6840,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7771,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z5319,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,Z5988,Z1384,Z1384⟩,⟨Z2244,Z7008,Z2244,Z2244⟩,Z3503⟩,⟨⟨Z635,Z5474,Z635,Z635⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z6410,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2482,Z7344,Z2482,Z2482⟩,Z3756⟩,⟨⟨(R u84 Z948 84),(R (R Z5595 u96 96) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1857,(R Z6700 u108 108),Z1857,Z1857⟩,⟨Z2826,(R Z7615 u99 99),Z2826,Z2826⟩,Z4695⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4800 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z5628 u96 96),Z1023,Z1023⟩,⟨Z1920,(R Z6757 u99 99),Z1920,Z1920⟩,⟨(R u64 Z2887 64),Z7691,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u7 Z304 7),Z5208,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1203 u20 20),(R (R Z5787 u120 120) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2074,(R (R Z6865 u99 99) u108 108),Z2074,Z2074⟩,⟨Z3321,(R Z7822 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u74 Z488 74),(R Z5362 u127 127),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u84 Z1428 84),Z6080,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7209,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3608⟩,⟨⟨(R u74 Z696 74),(R (R Z5507 u120 120) u127 127),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1724,Z6484,Z1724,Z1724⟩,⟨(R u116 Z2598 116),Z7495,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4842,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R Z5648 u96 96),Z1076,Z1076⟩,⟨Z1963,Z6795,Z1963,Z1963⟩,⟨(R u121 Z2963 121),Z7720,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5246 u96 96) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),(R Z5835 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2121 121),Z6911,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3376⟩,⟨⟨Z543,Z5423,Z543,Z543⟩,⟨Z1494,Z6224,Z1494,Z1494⟩,⟨(R u126 Z2393 126),Z7252,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3661⟩,⟨⟨Z811,(R Z5531 u127 127),Z811,Z811⟩,⟨Z1764,Z6560,Z1764,Z1764⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z7548 u99 99) u108 108),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4882 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1124,(R Z5679 u127 127),Z1124,Z1124⟩,⟨(R u7 Z1990 7),Z6818,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z3106 116),(R Z7748 u99 99),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z367 71),(R Z5302 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1346,(R (R Z5867 u120 120) u127 127),Z1346,Z1346⟩,⟨Z2196,(R Z6978 u108 108),Z2196,Z2196⟩,Z3443⟩,⟨⟨(R u80 Z589 80),(R (R Z5442 u96 96) u127 127),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1557,Z6352,Z1557,Z1557⟩,⟨Z2428,(R Z7279 u108 108),Z2428,Z2428⟩,Z3727⟩,⟨⟨Z899,(R Z5576 u127 127),Z899,Z899⟩,⟨Z1819,(R Z6636 u99 99),Z1819,Z1819⟩,⟨Z2767,Z7594,Z2767,Z2767⟩,(R Z4456 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4953 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),Z5736,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2041,(R Z6844 u108 108),Z2041,Z2041⟩,⟨(R u64 Z3221 64),(R (R Z7778 u99 99) u108 108),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5326 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1390,(R Z6004 u99 99),Z1390,Z1390⟩,⟨Z2250,(R (R Z7018 u99 99) u108 108),Z2250,Z2250⟩,Z3519⟩,⟨⟨(R Z651 u79 79),Z5484,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u64 Z1613 64),(R Z6424 u99 99),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u57 Z2509 57),(R Z7355 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3782⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5603 u96 96),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1871,Z6719,Z1871,Z1871⟩,⟨Z2836,(R Z7623 u108 108),Z2836,Z2836⟩,(R Z4720 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30827 ok30827)
