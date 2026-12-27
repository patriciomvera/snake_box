import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def s13372 : Store4 := (node (node (node (node (node (lf 1106053) (lf 1663051) (lf 810731505138958360) (lf 7822239241346715402292)) (node (lf 117108525670533) (lf 999919527894007962) (lf 8264898033328603856920) (lf 9371972912422530613306)) (node (lf 12013838499) (lf 16712081637) (lf 9150611964845915668504) (lf 9150639029324633423974)) (node (lf 3288703017) (lf 16712130743) (lf 8412724189696705167388) (lf 3288703017))) (node (node (lf 1237127) (lf 13758972044) (lf 1008898684568207400) (lf 8265105214304626065460)) (node (lf 7896026202252887867526) (lf 123710025195735) (lf 7896017195049270280216) (lf 8486466160781729382484)) (node (lf 125906229436549) (lf 130857656139978) (lf 6862963500321660567580) (lf 7010501415318493364236)) (node (lf 99517749035156) (lf 140203773386943) (lf 8412490009113151242280) (lf 99517749035156))) (node (node (lf 1302673) (lf 8043744303020015894674) (lf 1008922873824018516) (lf 9150666023434607001652)) (node (lf 120407060603027) (lf 7181475939) (lf 9150404799263056248856) (lf 9371999948313946046548)) (node (lf 2751782921) (lf 140203773485287) (lf 8486322014807327686684) (lf 7010528450110397169700)) (node (lf 991273) (lf 3244363) (lf 9150503887250951602216) (lf 991273))) (node (node (lf 10134659219) (lf 15101239449) (lf 6715317487938654404632) (lf 8486466144289054965814)) (node (lf 14966579351) (lf 15369789605) (lf 8265105198911463276568) (lf 9371954915616207143002)) (node (lf 26941055082509) (lf 2023635) (lf 9150503880653881835548) (lf 26941055082509)) (node (lf 8523341879) (lf 3457393) (lf 8264952087519248678956) (lf 8523341879)))) (node (node (node (lf 1597573) (lf 120410282221763) (lf 1035911486507892760) (lf 9150422829054728552500)) (node (lf 7822230220957885309074) (lf 745501) (lf 9150341748868272947224) (lf 8486457149184428113996)) (node (lf 15235080355) (lf 1876137) (lf 9150638986443679940632) (lf 9372063010803357253738)) (node (lf 1080961229026328744) (lf 16577781975) (lf 9150593952646429409308) (lf 1080961229026328744))) (node (node (lf 1269899) (lf 14966972619) (lf 819754097288069172) (lf 8265123228703135580212)) (node (lf 1677910037) (lf 140202833862863) (lf 8486313005409049673752) (lf 8486511196778003169364)) (node (lf 1368103) (lf 1957999) (lf 9371720694350722990108) (lf 5903633724897170210836)) (node (lf 1107989974220161174) (lf 140203706269886) (lf 8264952085320225423400) (lf 1107989974220161174))) (node (node (lf 1433739) (lf 14430134423) (lf 1035947770391609434) (lf 9150422830154240180278)) (node (lf 15944730714125) (lf 15369789635) (lf 9371783742546483036184) (lf 8855419057754612645974)) (node (lf 97318121824421) (lf 140203773452495) (lf 7822257242551085383708) (lf 8781442906086034505770)) (node (lf 1414162721943142426) (lf 3457381) (lf 9150539916047970631720) (lf 1414162721943142426))) (node (node (lf 10403111059) (lf 2040033) (lf 8264843990133075312664) (lf 8486511180285328752694)) (node (lf 6509830173) (lf 15504007335) (lf 8265123213309972791320) (lf 9372063002007264231514)) (node (lf 11611234469) (lf 1728691) (lf 8412670146501176623132) (lf 11611234469)) (node (lf 860289795624386718) (lf 3408249) (lf 7822257251347178405932) (lf 860289795624386718)))) (node (node (node (lf 1597579) (lf 8043708269824413548682) (lf 1008892087498440732) (lf 8043735278220454035508)) (node (lf 100615582834835) (lf 696397) (lf 8264916047727113371672) (lf 8486484170782192386124)) (node (lf 1351717) (lf 2039977) (lf 6715371533333206204444) (lf 855765297221763080)) (node (lf 12282405043) (lf 2039929) (lf 9371972895929856196636) (lf 12282405043))) (node (node (lf 112709673787525) (lf 14698586323) (lf 1116991672695062580) (lf 8486511179185817124916)) (node (lf 1677893641) (lf 140202699612319) (lf 9371756720948718764056) (lf 9371954912317672259668)) (node (lf 127005875314855) (lf 69826438324327) (lf 8264952078723155656732) (lf 8781505944386189901844)) (node (lf 450601) (lf 3391789) (lf 7822239234749645635624) (lf 450601))) (node (node (lf 1695879) (lf 15101255893) (lf 1117015861950873696) (lf 8043735279319965663286)) (node (lf 10805829787) (lf 15504007331) (lf 9150503878454858579992) (lf 9150611998930776129622)) (node (lf 58827831877675) (lf 8855513644349823500462) (lf 9150422815860589019164) (lf 58827831877675)) (node (lf 1532077) (lf 3457383) (lf 8412724196293774934056) (lf 1532077))) (node (node (lf 7748434236364146507923) (lf 1117015867253227672) (lf 9371648634557661675544) (lf 9372062982216054931510)) (node (lf 123705863905425) (lf 1892581) (lf 9371927857734559154200) (lf 9150666047623862812768)) (node (lf 12819243183) (lf 8121147495) (lf 9150539909450900865052) (lf 12819243183)) (node (lf 516145) (lf 3416479) (lf 9150539918246993887276) (lf 516145)))) (node (node (node (lf 7158066364012550996100) (lf 5436448837) (lf 774711504212951080) (lf 8634031088580233429044)) (node (lf 118209782145171) (lf 53332690034775) (lf 6715425574329711493144) (lf 9150593979034708475980)) (node (lf 99517145063587) (lf 1630361895557480490) (lf 8264898035527627112476) (lf 747687700647411720)) (node (lf 12282388627) (lf 1720444884563640382) (lf 9150638988642703196188) (lf 12282388627))) (node (node (lf 112711552835717) (lf 14430134467) (lf 1116992772206690358) (lf 9371954894725486215220)) (node (lf 10805780629) (lf 9371950412022486253726) (lf 8412535036313332006936) (lf 9150621005030519259220)) (node (lf 8486322024707295297670) (lf 132507192090799) (lf 7822239228152575868956) (lf 8191147090228696973344)) (node (lf 434201) (lf 3375425) (lf 7822257249148155150376) (lf 434201))) (node (node (lf 7600842271574581133446) (lf 2040023) (lf 1144050654123114616) (lf 8634031089679745056822)) (node (lf 10671579287) (lf 1876069) (lf 8412670144302153367576) (lf 9372062999808240975958)) (node (lf 8633913990596238000266) (lf 202317723467824) (lf 8412634117704157593628) (lf 8633913990596238000266)) (node (lf 1417373) (lf 3457387) (lf 9150638995239772962856) (lf 1417373))) (node (node (lf 117110136283283) (lf 122060489244874) (lf 6862945483724127797272) (lf 9371900854828492554298)) (node (lf 1008894837821472912) (lf 16175128745) (lf 9150593950447406153752) (lf 8855491123045232099428)) (node (lf 16040452267) (lf 8523800663) (lf 8634058096983858167836) (lf 16040452267)) (node (lf 5033730115) (lf 3473791) (lf 9371972904725949218860) (lf 5033730115))))) (node (node (node (node (lf 1138821) (lf 99739700883462732043010058) (lf 819738704125280280) (lf 8264961099116549947444)) (node (lf 117110136348821) (lf 794715) (lf 8412471985918548705304) (lf 9372062984415078187066)) (node (lf 15235063971) (lf 1974501) (lf 8634112137980363456536) (lf 9150666050922397696102)) (node (lf 7583703085) (lf 17114783975) (lf 8486511165991677591580) (lf 7583703085))) (node (node (lf 1368199) (lf 13758972044) (lf 1026913083346157608) (lf 8486466143189543338036)) (node (lf 7896026205551489900678) (lf 123710025195727) (lf 8043591147639215128600) (lf 8265123246295321624660)) (node (lf 8412490009117514285188) (lf 130857656139946) (lf 7527046286976412385308) (lf 7010528436916257636364)) (node (lf 105015642742935) (lf 140204243271902) (lf 9150359772062875484200) (lf 105015642742935))) (node (node (lf 1433745) (lf 1744981) (lf 1117009264881107028) (lf 9372062981116543303732)) (node (lf 120409073885339) (lf 7181492323) (lf 9371765728147973521432) (lf 9150666041026793046100)) (node (lf 3288670245) (lf 131407411994799) (lf 8855256896282189807644) (lf 7010555471708161441828)) (node (lf 991257) (lf 3375461) (lf 8043735271623384268840) (lf 991257))) (node (node (lf 10403094675) (lf 2040021) (lf 7526974227183351070744) (lf 9150548930943806783542)) (node (lf 14966841503) (lf 15369781412) (lf 8486466127796380549144) (lf 9371972930014716657754)) (node (lf 1351106279510458404) (lf 2023603) (lf 9371864809538799108124) (lf 1351106279510458404)) (node (lf 140200551866551) (lf 3482023) (lf 9150395803058917769260) (lf 140200551866551)))) (node (node (node (lf 1204359) (lf 129206375243971) (lf 1116976279532273688) (lf 7822338320538517733428)) (node (lf 7822230218758660702340) (lf 794709) (lf 9371702677753190219800) (lf 8855392030659290234956)) (node (lf 12013887651) (lf 2040049) (lf 9150666008041444212760) (lf 9372063014101892137072)) (node (lf 1080961229026328720) (lf 16577781943) (lf 9371954881531346681884) (lf 1080961229026328720))) (node (node (lf 1400971) (lf 16040714443) (lf 954862086109429812) (lf 9150566944242804670516)) (node (lf 2214797335) (lf 140202833862815) (lf 8633886957998994522136) (lf 8634085149367948017748)) (node (lf 96218610196643) (lf 62129856929895) (lf 6715425576528734748700) (lf 7010438369321756573716)) (node (lf 1107986125593821334) (lf 1148553160883421374) (lf 8412526037910170271784) (lf 1107986125593821334))) (node (node (lf 1695883) (lf 14967038103) (lf 1053962168901124186) (lf 7822338321638029361206)) (node (lf 2214830093) (lf 15369789603) (lf 8043699234030272217112) (lf 9150566962934502342742)) (node (lf 11342766245) (lf 140203773452463) (lf 8043618171436002656284) (lf 8781505956480817807402)) (node (lf 105015911211163) (lf 3539301) (lf 9371900844932887904296) (lf 105015911211163))) (node (node (lf 12013723795) (lf 1843353) (lf 8412417942723020161048) (lf 8634085132875273601078)) (node (lf 6509830169) (lf 16040911015) (lf 8412697165899917639704) (lf 9150612004428334268512)) (node (lf 11611185293) (lf 135255098540210) (lf 8486457122796149047324) (lf 11611185293)) (node (lf 1144019321196298414) (lf 3424633) (lf 8412553061706957799468) (lf 1144019321196298414)))) (node (node (node (lf 1335443) (lf 8634004080183119200394) (lf 1026906486276390940) (lf 8265096207105371308084)) (node (lf 100615985504407) (lf 696349) (lf 8486276976612030644248) (lf 8855419052257054507084)) (node (lf 55528357437477) (lf 1117024664420122792) (lf 7527028272577902870556) (lf 720658405899026440)) (node (lf 12148170915) (lf 25233924214) (lf 8634112140179386712092) (lf 12148170915))) (node (node (lf 112710479126669) (lf 14295916739) (lf 1116991672963498036) (lf 8634085131775761973300)) (node (lf 2214797321) (lf 8265145767599913156766) (lf 6863008534118911098904) (lf 9150611997831264501844)) (node (lf 127005875298467) (lf 132507192090855) (lf 9150395794262824747036) (lf 7010483406417541988374)) (node (lf 450585) (lf 3522861) (lf 8264961092519480180776) (lf 450585))) (node (node (lf 1433759) (lf 1761493) (lf 1117018061242564708) (lf 8265096208204882935862)) (node (lf 10805829783) (lf 15772442819) (lf 9371864807339775852568) (lf 9150621006130030886998)) (node (lf 6862972516324592599178) (lf 9372026984762365821102) (lf 9371783744745506291740) (lf 6862972516324592599178)) (node (lf 1532061) (lf 3359083) (lf 9150593959243499175976) (lf 1532061))) (node (node (lf 46731190542357) (lf 1794139) (lf 6346436649659320827928) (lf 8265096210403906191418)) (node (lf 725166411895472272) (lf 15504023721) (lf 8412724187497681911832) (lf 9372026976508780085344)) (node (lf 16040468655) (lf 8121147479) (lf 9371900838335818137628) (lf 16040468655)) (node (lf 516129) (lf 3359103) (lf 9371900847131911159852) (lf 516129)))) (node (node (node (lf 10000375941) (lf 5436448781) (lf 810740300963545128) (lf 8855392017465150701620)) (node (lf 118209782210711) (lf 69825498701915) (lf 6862999526919656341528) (lf 9371954907919625748556)) (node (lf 125906229436579) (lf 131407411962059) (lf 8412471988117571960860) (lf 792723697592205320)) (node (lf 12148170917) (lf 1720444884563509310) (lf 9371999917527620468764) (lf 12148170917))) (node (node (lf 6346382602072256233604) (lf 14430134419) (lf 1116994971498381370) (lf 9150611980239078457396)) (node (lf 87971199107220) (lf 15101313184) (lf 8486322012608304431128) (lf 9371981933915436531796)) (node (lf 1384489) (lf 140203907735783) (lf 8043600157037493141532) (lf 8191210140623480274976)) (node (lf 991285) (lf 3522881) (lf 9150422822457658785832) (lf 991285))) (node (node (lf 10805715085) (lf 1761433) (lf 6198808653873847435288) (lf 8855392018564662329398)) (node (lf 12819095707) (lf 195719848542276) (lf 8855392002071987912728) (lf 8634085152666482901082)) (node (lf 26941055131685) (lf 16175186096) (lf 8486421093999130017820) (lf 26941055131685)) (node (lf 1564735) (lf 3375473) (lf 9150666016837537234984) (lf 1564735))) (node (node (lf 99516339658901) (lf 122060489244826) (lf 7527028270378879615000) (lf 8265123232001670463546)) (node (lf 1008894837687255184) (lf 2040039) (lf 9371954879332323426328) (lf 9371999957110039068772)) (node (lf 12819226791) (lf 8523800631) (lf 8855419025868775440412) (lf 12819226791)) (node (lf 14161633475) (lf 3539327) (lf 9150620983040286703660) (lf 14161633475))))) (node (node (node (node (lf 1204357) (lf 120410416455883) (lf 1008889888475185176) (lf 9150404814656219037748)) (node (lf 117110136283269) (lf 745557) (lf 8486258962213521129496) (lf 8265096220299510841420)) (node (lf 11476983971) (lf 2040037) (lf 9150620972045170425880) (lf 9372063008604333998182)) (node (lf 7583703081) (lf 17114783959) (lf 8634085118581622439964) (lf 7583703081))) (node (node (lf 614411) (lf 1679500) (lf 1080956278874701864) (lf 9150548929844295155764)) (node (lf 7896026205551422750854) (lf 140202833862875) (lf 8264952076524132401176) (lf 9150566961834990714964)) (node (lf 8412526037914533249156) (lf 130857655943338) (lf 8043555121041219354652) (lf 7010555458514021908492)) (node (lf 855784546461073558) (lf 140204243271870) (lf 6715425583125804515368) (lf 855784546461073558))) (node (node (lf 1695889) (lf 14295916693) (lf 1008926172627337306) (lf 7822257256844736544822)) (node (lf 6862900449933387776138) (lf 15504023779) (lf 8264979098121896673304) (lf 9372026969911710318676)) (node (lf 2751766537) (lf 140203773485263) (lf 9150404801462079504412) (lf 8781442902787499622436)) (node (lf 34638576050203) (lf 3391845) (lf 8265096200508301541416) (lf 34638576050203))) (node (node (lf 12013707411) (lf 1745049) (lf 7822122132363240767512) (lf 8265123229802647207990)) (node (lf 1318945) (lf 13208400242012121219110) (lf 9150548914451132366872) (lf 9150666044325327929434)) (node (lf 1351106279510458380) (lf 1859795) (lf 8043735265026314502172) (lf 1351106279510458380)) (node (lf 140200551833775) (lf 3252619) (lf 7822239236948668891180) (lf 140200551833775)))) (node (node (node (lf 1204363) (lf 129207314784459) (lf 1116976279800709144) (lf 8265060178308352278580)) (node (lf 7822230220957885309060) (lf 794701) (lf 6641602569237720039448) (lf 9150539935839179931724)) (node (lf 15235113123) (lf 16712081577) (lf 9372062965723380514840) (lf 675621309442588680)) (node (lf 1080961228892078224) (lf 16577650871) (lf 8486529180390187106332) (lf 1080961228892078224))) (node (node (lf 1663115) (lf 16040845519) (lf 1008905281637974068) (lf 9371927873127721943092)) (node (lf 1677910025) (lf 140202699612375) (lf 8855247886883911794712) (lf 8855446078252865290324)) (node (lf 100616656707747) (lf 69826572574827) (lf 7527082315773431414812) (lf 6272613642368306118676)) (node (lf 1107989974220062870) (lf 3482023) (lf 8633886966795087544360) (lf 1107989974220062870))) (node (node (lf 1302663) (lf 16577650839) (lf 1117012563684425818) (lf 8265060179407863906358)) (node (lf 86322065875085) (lf 15772475619) (lf 8265060162915189489688) (lf 8855446079352376918102)) (node (lf 96768366002340) (lf 9372026984762366017742) (lf 8264979100320919928860) (lf 8191210149419573297200)) (node (lf 855786745484361882) (lf 3359079) (lf 8486466136592473571368) (lf 855786745484361882))) (node (node (lf 14161207443) (lf 16711950489) (lf 8855139800492854706200) (lf 8855446061760190873654)) (node (lf 123705863954589) (lf 1108016365720846502) (lf 8855419023669752184856) (lf 9150621011627589025888)) (node (lf 11879702699) (lf 2023543) (lf 8634031075386093895708) (lf 11879702699)) (node (lf 1144019321196298398) (lf 3449251) (lf 8043699245025388494892) (lf 1144019321196298398)))) (node (node (node (lf 1597587) (lf 8634058124478159274122) (lf 1035913685531148316) (lf 8412670159695316156468)) (node (lf 118209782161559) (lf 630813) (lf 9150359763266782461976) (lf 8634085144969901506636)) (node (lf 55528894341157) (lf 1630363545429098570) (lf 7822176177757792567324) (lf 855766396733407240)) (node (lf 12550856883) (lf 2089087) (lf 9150620974244193681436) (lf 12550856883))) (node (node (lf 112711552868493) (lf 14295916691) (lf 954863185621057590) (lf 8855446060660679245876)) (node (lf 10268893333) (lf 9371954918371161129118) (lf 7822239225953552613400) (lf 8634112170965712289876)) (node (lf 127005875364007) (lf 140203907735787) (lf 6863008536317934354460) (lf 8781505945485701529622)) (node (lf 991287) (lf 3359035) (lf 9150404808059149271080) (lf 991287))) (node (node (lf 1695903) (lf 14430150809) (lf 1117021359777448042) (lf 8412670160794827784246)) (node (lf 12819112095) (lf 15772442787) (lf 8043735262827291246616) (lf 9371981935014948159574)) (node (lf 8633859947400709554314) (lf 9372026984762097385646) (lf 7822338307344378200092) (lf 8633859947400709554314)) (node (lf 1482925) (lf 3391851) (lf 9150611973642008690728) (lf 1482925))) (node (node (lf 99516071190675) (lf 6107521051) (lf 6641584554839210524696) (lf 8486457139288823463994)) (node (lf 1008894837821505688) (lf 16712081639) (lf 8634085116382599184408) (lf 9372063005305799114848)) (node (lf 11745452199) (lf 8121147447) (lf 8486466129995403804700) (lf 11745452199)) (node (lf 401441) (lf 3383707) (lf 9150593961442522431532) (lf 401441)))) (node (node (node (lf 11074117765) (lf 1679562) (lf 819747500218302504) (lf 9150539922645040398388)) (node (lf 6715326495144419672198) (lf 69825498701911) (lf 7527082313574408159256) (lf 8486529206778466173004)) (node (lf 99517145063557) (lf 131407411962027) (lf 9150341751067296202780) (lf 1071961172301299720)) (node (lf 12148170901) (lf 1720444884026638398) (lf 9150666010240467468316) (lf 12148170901))) (node (node (lf 1187979) (lf 14698569923) (lf 981896878281670732) (lf 9150620987438333214772)) (node (lf 1269787) (lf 1859683) (lf 8633895965198249279512) (lf 8855491114249139077204)) (node (lf 2751782949) (lf 140203907735759) (lf 8264961085922410414108) (lf 8781505950983259668512)) (node (lf 8120606745) (lf 3547567) (lf 7822338313941447966760) (lf 8120606745))) (node (node (lf 11879456909) (lf 16711868569) (lf 6346382606463792283672) (lf 9150539923744552026166)) (node (lf 14966579355) (lf 195719848542244) (lf 9150539907251877609496) (lf 8855446081551400173658)) (node (lf 26941055131661) (lf 974899) (lf 8633995046589074866204) (lf 26941055131661)) (node (lf 4228341815) (lf 3408241) (lf 9372062974519473537064) (lf 4228341815))) (node (node (lf 99516071190661) (lf 122060489179290) (lf 7822176175558769311768) (lf 9150593969139103825978)) (node (lf 11208532131) (lf 16711999657) (lf 8486529178191163850776) (lf 9372026978707803340900)) (node (lf 16040452263) (lf 7986798679) (lf 9150566931048665137180) (lf 16040452263)) (node (lf 15235375299) (lf 756688309341978648) (lf 9150666019036560490540) (lf 15235375299))))) (node (node (node (node (lf 1335429) (lf 129206509478091) (lf 1026904287253135384) (lf 9371765743541136310324)) (node (lf 7822122132367603810436) (lf 745549) (lf 8633832914803465977880) (lf 8412670172889455689804)) (node (lf 12013854883) (lf 16711983273) (lf 9371981900930087698456) (lf 9150666053121420951658)) (node (lf 797232803100295312) (lf 17114783927) (lf 8855446047466539712540) (lf 797232803100295312))) (node (node (lf 1155211) (lf 7449731147) (lf 1116987274916986924) (lf 9371909858729212428340)) (node (lf 1253401) (lf 123710025195679) (lf 8412526029114077249560) (lf 8412724220483030745172)) (node (lf 8412526040113556504708) (lf 129207784521898) (lf 9150359765465805717532) (lf 8781442889593360089100)) (node (lf 1107989974220161190) (lf 140204243140798) (lf 7822230227550390878248) (lf 1107989974220161190))) (node (node (lf 1302667) (lf 14295908500) (lf 1026940571136852058) (lf 8264979114614571089974)) (node (lf 8043618172539944263818) (lf 15772459235) (lf 9150422813661565763608) (lf 9372062998708729348180)) (node (lf 3288670217) (lf 140203773485231) (lf 9371765730346996776988) (lf 7010555475006696325162)) (node (lf 1414164371814629402) (lf 3424613) (lf 8412670153098246389800) (lf 1414164371814629402))) (node (node (lf 14161191059) (lf 16711852185) (lf 8043483061248158040088) (lf 8412724203990356328502)) (node (lf 2214830105) (lf 16040911075) (lf 9371909843336049639448) (lf 9372026973210245202010)) (node (lf 1351106279510409228) (lf 1859763) (lf 8265096193911231774748) (lf 1351106279510409228)) (node (lf 140200551833759) (lf 3375481) (lf 8264961094718503436332) (lf 140200551833759)))) (node (node (node (lf 1335435) (lf 129207314768067) (lf 819740903148535836) (lf 9150503893848021368884)) (node (lf 87421443301523) (lf 794653) (lf 6862963498122637312024) (lf 9371900864724097204300)) (node (lf 8338730055520019054755) (lf 1974441) (lf 6641584557038233780252) (lf 720657306387382280)) (node (lf 3959857203) (lf 9372063017957162926262) (lf 9150611967044938924060) (lf 3959857203))) (node (node (lf 1155085) (lf 14430150867) (lf 1026919680415924276) (lf 8412724202890844700724)) (node (lf 2214797333) (lf 140202699612367) (lf 9150395792063801491480) (lf 9150593983432754987092)) (node (lf 100617059377319) (lf 69826572574823) (lf 7822230220953321111580) (lf 6493974571253223391252)) (node (lf 450613) (lf 3375405) (lf 9150395800859894513704) (lf 450613))) (node (node (lf 1433735) (lf 1108007568553951382) (lf 1053965467436007520) (lf 9150503894947532996662)) (node (lf 10805813389) (lf 15504007363) (lf 8486421091800106762264) (lf 9150593984532266614870)) (node (lf 1400875) (lf 9372026984762366017710) (lf 8486340029205837201436) (lf 1400875)) (node (lf 1532085) (lf 3424615) (lf 9150566937645734903848) (lf 1532085))) (node (node (lf 14161240211) (lf 2039961) (lf 9150287705672744402968) (lf 9150593966940080570422)) (node (lf 123705863938193) (lf 16711999717) (lf 9150566928849641881624) (lf 9150639026026098540640)) (node (lf 11879702695) (lf 8523817079) (lf 8855392004271011168284) (lf 11879702695)) (node (lf 1144019321196232862) (lf 3473785) (lf 8486457131592242069548) (lf 1144019321196232862)))) (node (node (node (lf 1597603) (lf 5167996997) (lf 1116978478823964700) (lf 8486457135990288580660)) (node (lf 100615985488019) (lf 1826911) (lf 9371720692151699734552) (lf 8855446073854818779212)) (node (lf 55528357404677) (lf 1630363545429098538) (lf 8043537106642709839900) (lf 855771894291628040)) (node (lf 12282388643) (lf 1720444884563640414) (lf 9371981903129110954012) (lf 12282388643))) (node (node (lf 112710479093893) (lf 14698602707) (lf 1008906381149601846) (lf 9150593965840568942644)) (node (lf 10805780631) (lf 9371954918370892693662) (lf 8264961083723387158552) (lf 8855473099850629562452)) (node (lf 8486285992611741450374) (lf 132507192090831) (lf 7527091322972686172188) (lf 6493974574551758274586)) (node (lf 434217) (lf 3391803) (lf 9371765736944066543656) (lf 434217))) (node (node (lf 1695919) (lf 1843415) (lf 1117024658312331376) (lf 8486457137089800208438)) (node (lf 14966595743) (lf 8634112179769926238370) (lf 8265096191712208519192) (lf 9372026971011221946454)) (node (lf 8633913991695816810634) (lf 202317723713584) (lf 8265060165114212745244) (lf 8633913991695816810634)) (node (lf 1482909) (lf 3441003) (lf 9150620980841263448104) (lf 1482909))) (node (node (lf 117108525670547) (lf 122610245066955) (lf 6715371531134182948888) (lf 9150539925943575281722)) (node (lf 1008894837821505680) (lf 1974503) (lf 8855446045267516456984) (lf 9371981942711529554020)) (node (lf 12819226795) (lf 8523800679) (lf 8265123215508996046876) (lf 12819226795)) (node (lf 175926021586976) (lf 3408255) (lf 9150611975841031946284) (lf 175926021586976)))) (node (node (node (lf 11074183301) (lf 13758972044) (lf 837761898996252712) (lf 8043744285419708792884)) (node (lf 7895918115861830975622) (lf 69825364451415) (lf 7822230218754297856024) (lf 9371972922318135263308)) (node (lf 125906229469349) (lf 131407411765419) (lf 6715389547731715719196) (lf 6493974566855176880140)) (node (lf 12148056213) (lf 140204310388959) (lf 9372062967922403770396) (lf 12148056213))) (node (node (lf 1187975) (lf 14698569875) (lf 1008918476045942860) (lf 9150639001836842729524)) (node (lf 120407194837147) (lf 6913040483) (lf 8855256894083166552088) (lf 9150639019429028773972)) (node (lf 3288670247) (lf 140203907735727) (lf 8412535038512355262492) (lf 6494001601647080685604)) (node (lf 335897) (lf 3227973) (lf 8265060171711282511912) (lf 335897))) (node (node (lf 11879587985) (lf 1843413) (lf 6641530511643681980440) (lf 9371900852629469298742)) (node (lf 12819095703) (lf 195719848296484) (lf 8043744270026546003992) (lf 9150593986731289870426)) (node (lf 24741897609229) (lf 2023651) (lf 8855355975473992138780) (lf 24741897609229)) (node (lf 8523341883) (lf 3441009) (lf 7822230229749414133804) (lf 8523341883))) (node (node (lf 117110136316053) (lf 120410617757850) (lf 8043537104443686584344) (lf 9150611983537613340730)) (node (lf 11476967587) (lf 1892521) (lf 8855464059666025971736) (lf 9372063007504822370404)) (node (lf 16040583343) (lf 17114800375) (lf 9371927859933582409756) (lf 16040583343)) (node (lf 11953868503918561476612) (lf 810731504870522904) (lf 7527091336166825705524) (lf 11953868503918561476612))))))
set_option maxRecDepth 524288 in
private def p13372 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b3a40ec81d0dbe0a242c4481d85060a3c2be44a9838612a240dc7590725206600d82248d371a6c2b0828d0b111a6e14a828f0d3114c6298869b052a162a298c28d051e158a296c52d0c1a0a54298452d851a0a3c29647758462007c12346a386621a143ba87ba8acf194414186528acb159414182890acd1596351828f0ac90e5e3428775072d15de1498285051615da258c1c309610e5e1988377072d155e0988556902f0a14145862880b7016c01d481586c20e9a29ec28b0a79204e147861290230e2c0d5480f80a603ca406c28b0a6100c6018822490170dfc1d14687852a1a1a404c2950c1515661488558900f0a4429647d383f61f4a342c2c306620c522abc38b0fc115562ab86850aaa0a342b34685851e0a54342455785220a2c1498556900715c414a868c8feb1fd4401861c8feb06ec3fa4801835e19ba3f7c7ef03762002402c1fd05ad193e0d7864e900706bc32e4801836e174a3ffc17f06b51ff60dc85008ff707042d347f9837214323fbc1b90a111fd60da86008e87070c255413d827a0b92176c38305d91af60da86028af30a0c2bc43eb87d61d0a35ac6bd065e1ad235bc32d06621ada3f9c23b06d51fc603081aa8fdf16a40e086368fdb0cac35d467f83be19fa3f5c7a107260dcc31343d9865a1d5a1ccc3d907f20e623f4c32f0f750fae1f587cc8fcf06dc2e3452b836a14aa3f2c37f074d1d6e25781b5093105760bc835282b7056c0ae45af838616ba0bac1750eb51f8e116817900b11f860ca81a68fbf0da40d547dd845605e418f83508fb70ab43d944d5838606ec24d437d86fa0dcc1bc870488cb135414484648fb303fc0914789846209ea3b4c0dd01191ca6168801883db0dbc0f6839682ab04140aa471383de1e240f4434f85a6082c190434d869a015c1a743cd857e1ed419783cc8e1f0d94123441d83be1d2a1fec2c505c503e610683208117077c3b4403f822a0b7a000c001007e1c4c137831103620ff201fc3c1001709bc18883be8003013401f800b0002029c07c870f083a0f04131808a883b0c440d981bf08391c4e13784028e1f008438743c187020f02387c3fb0e1e02bc386c0ab0e191c3e01083fb08371c4c054870e87f702cc05880ad0e510eee1dd83fa8783008c010819103550efe1df81bf0372106a1dfc3ff036e0ff20ffc1d50245009601281ff077e0f023ebc46f0376117a3eac38707491f4e0fe836a819b033404645af837e06e42d747d1804604dc007805886770cec3e7c38307451f361b88392845f08bc3e5c38d06d50b6e16082da8edb0834111474386560b0c18a472587061db2390c7550731056e0af815b0e490576390815d0e851f26016802704411f1e16082dc8f8b00b401482a504f91f0e01680290f8308c413f47bf805a00a43c147bd82ea041409b414982de03f40a481368217042c086836a8f770ddc1cc47b981aa016206bc0d700b11ede00a818d0ea6021a1f9c3f307cd0636167838b06d506260c6804303111d2e0a8832d0e951ed615f82dc879b0b941e683c28f6708dc13d408d80c60312044c08d000a02223d8c32d07310f5e1de83d68f5f0ec41ee47ad8462091a3d5c38d049d1e960c887a48f530e340d447a7832206823d2c38d012a06a23d1c20d04f11e861b783928f3f0204123479d85960b2400c479b846209e23ccc33f067a03b607682ba8f2f0cfc02c40ed81de03b402c43eb87d60f5a3cac2c106311e4e11583508f23009c02d80588f1f0b34190478d81b201a4062406f818a031c03782788f0b0b543c2478b85ae0daa3c4c38707451e1e0eb808687eb008406f805887e30d141d143ed866a0c92101c22d04050f8e163832684070e8410143cf8202048a101c17f06a905ae0b581e8824f0404093416b82fe0e8a04ec0610139033e00e805b02d6033c01d41ad813e0e340d341a5834a0d8c0d64025804a080a1e3c3ed079d0ef61f683c687630fc41d843bb877a0eea1d9c3bd07650f661f183d887a30f8c1e843c987c60f221e9c3f507a50f361fa83cc82ab00ac0aa476580561d92081c02b020508460168210842700b41094139804604e209bc023026d054e015815282af00ac0ab475b80561d6a0acc02b02b10276010809c8147008405140a58042029201dc0270075028601080a0813f008404f40c5805203123a8c0230ea11e1616980188f0708dc13f478181fa048a3aec02b0eb914d60f08534842b00b410a43e581be069a1dfc3e5077d0ede1f883b687d70fb41f5477f825e069a1cdc379053a0e6a1f9c3f507e61da21dac3f507691df63aa83c28ef703540f7477981b607ba3b7c0410edd1dde0b881ee818f00a4063477380561dca3b1c02d0ec51dd61fb83d587e20f523b9c17702ad1dc6011817b01fa04da1f0c3f906ae0eb61d683e08edf010c0f7475786de0e640f6c757072507ae0f6805303d51db619d83a4820f041c084836a8ed702540d5476986de0e6a3b3c013002a0b5a3b2c17702a505560ba815482d3083410e410381fe05a40a940518096014400c41018202040c1b547638452085207dc067048103de01f804d01ed03d607d804101e91d8602980f680bf017c0c5475f8242046c00c475d82f2055a3adc10502a51d661f483c587e20f123abc3e70eab0fd41f94753846608d400c435983060d623a8c10502ea04e23a7c18302c5) (q (ReplayFast.packedGroup 6 0xe0c168446988d21534145854888d30a3c149867287c7005411e80e584fe039413c42db90360b6a1dcc571051616221dac28f051615a21aec35d0cf60a3c2a5435d85120a0c2a643198afe0a3c37042f5805600b41f142f38af2161414486da85df070c0dd84a683eb04e40a641f383ea07cc27d42758f621df43e3422d859a0d04191421782a21f1c3e0874e83f7044c3e340cb819615da0fbc1e7013d07260fd82770429032e06584f5037612940da84b7059a0e0c0c8836b06821e3c1d283a303ce08b413b84e9056608bc14284d68263069c0d580df0e7208bc04f40cb85ea032c0ea8490819709d417784f305820bcc27b83830aae13140a8821706ba0dd41b984b709c207241e183af07720b74089811509021294098819103ae069c23481db030607dc065816483930ed41e981c8842f0bbc27982c107260fa41ea83190402085c10e84cc8aaf0bbc279838303a611a414484e90aae211c08a81cf0949155e1ba8373096e13840f182ad074d09d617784f305820b6c1e183c9076a0f4c1f7839303820d741ba8373090212dc27081c9098a078c2ab41c982a2072418c80bd04ea1f6c274464384fe17fe3b482788aef0bec27c42f583761292179c2f305f21202179c2f50aed0bbe17982ef090215de0e084f889bf190c00c422d845a08a43c7406380c6019c13d433386661e3a238c18f0a1911461b084de8887042c0a941cb81b6072c037444182161d92052c06d0149039606e80c481b3038405140af815e03941fd870c80d301a406c40eb81d6162c07384fa81d703ac0748470885b083413f442b854a09ea210c061014110460da81bb0bfd10160c8874710b507f61b2827b04fe07f441a43c1845208421dfc33706450c7e1078278831f1fa43be87b481a30344062410d82ae054c086832082bb0c7c0ae400b801609941df407b866a0c8a005c00b078201ec0dd818e87830efc1e0826508550f06145807a877f0efc1e083ff03860c4421843c1837206ec188840a838f01ec0c7c28b0885013e0a88318809b063c0e3402386ce0d7c0d54021809e013401180210322073c0d281ab070e07ba03dc3c108a201ec20240f78f6a1d643e6407b87821144210807b017203da03dc021017601ec03f84110526110207bc0210176075c07b440583861012210c1bb08590f061e08311084110de38782e2878307040db81b108a210b41e08436879b0ddc1e645658aee15923cbc0170f6d0dfe1bf83a302fe1f921a5c38306960e9225ec1c3097907de0c181f6867b0cf43cb4857854a0aea1f9c3f30f412086014802d04fd190e1268642886702440d5440d881a06e42194401838606ec20046bd90421af2313c75b0c4d20e61b3835f03511fce096810e8da70dbc36944b383be12ca36fc0e303dd1b3e3bd80ba853b1b3c14e86de8dab0e3441c437d86fa1b52257c4af0376215a3a3c0fd0ed51d0619c886106b51c8e0a881628d330a843d9468d8466091a1c4c3890fe505860b086af051a1a320b0c28b05221a620adc15b0e8e1c8c0b0874090c700f4024818690a30304428416d82da055a3e5c2370f9521860b681730645036606c809e90bf1dbc0b8818681ff03fc0ac485d83f6084242cc1ab034e037c04f483d90b2190c41e482580822092369c37d0da5216e04a876b0f5220b60bd81368d0720b413f46718d060774338485983221f2a417c1c10917070c24541ad835a069205fc0bf04f50c5e1e983168ff706ec3fd473b83be19da39cc1ab0d9701b41b54643871a1fca2d7c3270672054a126c1970b5d0926126824906d516be0cc801889e305f409b429d853a1b2a273c38d047606641b544df86d2069a258c643037612c2264c1dd099107d626f84e9053e13820f9c4f10532139a0f8c1f303e207d439d41f38e9a07cc39c44af895e16bc41748578b5e070423a45b58b6a06c40d984888b6b13040df85b488ef070c0da81c108ed210e2e481b70c3919260f081df0c91026e04d87aa8b4b210c2d281b308e90196032806706d50dee1b7837a90ab06640d3485383be1fa2428c23f04f51b561b886d4906706ec41947f9847a084a3adc39103861d6a369c3770da512be2d784ae8bf717ec08a863c8c871fe4321431585820c5230dc1bb0c35213e0dc861c8cc71f040b3437b86f20dec3314825808a0ae23ccc7990745199614286648e5306e427c462b87120dac167c2cf0e51189e412862689df13bc315484d8232047400c476b871a1daa0c6c2390319212e0dd862e909306ec30a4801900218da327c64f0c1d211e1c987590f8d21160e184b48e4306dc2e843db8e420f6a1ddc3bb03ed1b2614d829d0d91137e14d829d09bd0e661cc8840908706e40d781b708ed210616083168f830ecc1e5461185160a0c30840c381861f0241fc045056d20f611c875e907706cc2d9483984720daa41bc2010439182e146828b0c1520d61148212906706d40e085a490630a2c14286de905f06dc244475b904a1d6a102c205043920b611482b690570a0c352462d85860cac18b4627895e06cc302461f8c3e18b414c86268c3f0a7414d861e9053070c2524827808a0aca412c1bb035e06e42604823851a0a0c26548218376200240fc18306ad1576147828d0ab915e614785788d2b1a5414a858489df06e427742d185a20daa02ec01b00ba00ea367c29f0536) (ReplayFast.packedGroup 6 0x14f6149853c8e6f03f409b452d837614b213cc2a5080608fc3c982788e5f025c0d444e183ce1382032c065010d01b603681a88e5716ac409852e867f079419f87d48e5316f414a85148a270a44289471385920b2c0ca40df86be0d9c1b282c700c2027c02980df0e251c8e07982ba8daf06ec36b469185120a54348471f8f7a13c4191471b81320b1a389c2cb026e1322388c77b0349081610282b685570e1c0f382aa8e1f0a442ad44e78ece139a254c1bb0951141e0e185068c4706ec311470d802e0024091470b8f1208a430fc2310c8507ce215836a837b07cc0de861e8b7f0a2c14885be8c57010441f443984620daa219c1e500b110a60048438832b02142194155832a1f8421481548b030d94127443380f200620ccc199086513fe0e184fe881b103442c4579823a15da1e9c3b50526160211cc2390c5504360a883988217042c0ac407b866a15e4086807a87870f0c1e988408dab01fc3d343a980861d82173c2eb05ce04c206ac3a901aa1c4a079c04500aa03ca155c2ab074d030e10680c2869707941a5400180021b5229ac0010a691c060008700847f000411f44df8002137a06bc00101ad03b600080ec859f0004167462b800218aa0bfc00102fd0cf6000833c8e0f00043ce4673800219ca382c0010f310936000824c8c6700044264439800218ca21ac0010f2110c6000875e80b3000402c401980020062215c0010ea510a603481a887e30a943d143ed854a10ac3fc827c80df01bc13e417782ee1f1a1e0c111034105de38383ca821b05dc08683f1088101ee1f683c100f50fc61b0885d0e0a0fc2101c20d09fa0c9416682028397083427e81cb04f90c7e000823f063e006218dc2a506ca0d7c13c831b0805103e0dd84aa881700043c240f181e2215a201c2a507450ffe0008119109a0b4c38043c185a60f021a0c3410f9d071e030809e80d701ac04f40218656207a005c369048d000600081b50376002c214802103ae103a010c00b000206d41ff8265052610d2005c3ff04d60084005400180020ffc132826b038d0ffe000840307fe070c0dc802108610ffe0008403081606ec01083fe880710e40da81c3080510e621c81b308151c2609f871a800309a4000462981f20d943d1462186420c9c0bc844287af0f5c18a461f8c3e1884314470787661c8a382c277045221722fec047039e07ba0c2c181030a17f236ac753048d137e36a84de8e0706440d4470186d608fe11f823d00310ae61d282b8824b03f43c081d502491bd60e0845a8dcf176c0c185a286870d0c33d44ad837612b2320c50b03721902370c751064502a605680a90e211a5e39580b10e2918e60ba8773034d0e161c2855f051e1a5a29ac02b0fc5077629a81dd0aa5188631c829f0c41158640182930522158236ec231047e021a357c6bd0d5d1b6e1c382a5074d05c60f781710ffd182626e829308dd15261b38365013201c226ac4d50c110d0e1a1878e82f715240bd85ac8a6b077429a46d78386127a358c28f0a65182630481b9098d19f639486368c9f094c1dc45478cfa0a3c2a84385851a0a542c342ad8ae60a3c35841dd83be07742a340db855a1f6c1c283a702d6036a2d5c293101914ce3eb85ab038614ca2d5c1b90fad05ae11b82ad0fb61e343d540db81b605aa208c4110c9d12b60e184ac894f129c2d581b90905129e0df81b7094d1b4e125878d0f6501360ef804c8c7f0a7437442c386ee0b0a1f1c20907c507a60d181e889e7034c279415d845605721cac3950da50df61c8837c8c6700443cb440d83321ce2200c40108190df61b7837c8c3311dc2da45ad86c21f7a255c6d70c661864255863f04ca1d0a255c6d70c660c442d6861904ca06fc25546198516186236bc2690c7e09ac3a146cb84621dd41e74089833e022235ec6bd0e060cc438346bd865a0cbc38046af8e0a1c2c195870885870b0c19882e48d470d043c741f7870e069c0fb81aa8d130834321823f010e006c3b6467b864e0c840bc8354858f06a40d5817b058d0e76197839c8ce7064441e4671855a08dc3d143e183be0e6a1cec3e10739198e118820d0c86091a1a4c38305520d241d1465f800e004c04346498086203a0b5c16b074d07a606f817b03d118b60a8862c8c1f0b6418945ff8bfe1e0a2e5c6bd100116e614e86f4869f005c0a9815902f20d3a2c4c013000a048a2bfc66305b915e619a83a48aef064403e81a08aaf06443b540d7805a08a406b454d85321b5a2a5c6dd0d921b9a2a4c36106d206a20e2c053026d02f605e81c504fe080435144fd841a0c9a1dcc3b905260a3c35744fb906220ac35744c986ce0d7c0d3431786560b0c18b417f82fe1ee2259c4b303c2132227ac34d06aa08ac19344f3816e027a163c107026d074616382e2839b0ba41b5415583a205540e641c986460722035c06b0d9513a6070809e89c3024c0d4433d867a0d6a26bc1c309f9113e22781b90386183a266c5cb03be16e2264c4c9096712cc261449d8c9219c2227c4d103761272225c1a901b601c2222c28b051e145220dc20d06490fee32f81dd0cf102be1fd80af083510fe14982950d1110f6222843f050610f2222c287051a11121d7c391095d0c5e3918151062e0eba064c72f0e3e032439b415b804e00ac0ad429b83be00ac0c1874b0e9a113c14d844a898b00b4015832685a3))) (q (ReplayFast.packedGroup 6 0x75400b871d00be067c07f8731016209ac2c8405f802e09ac17f800b06ea1abc0e7849d03d60d3438e81d500be0684398836906c602c4085859080bf073c0058375093a0bfc357834d061207ac0ea81d7011e197c0ac857300be164404e80b28017005c13581cf03ae02940cf800b03ba005c12b80a101b2028c06982ba814b0bfc0ae801703aa075c0e780a5015209ac32f805f03ba0aec14b80ab0036089409c40ab852e04e41128689104a00ea054c25f002d029612b8016814307ac0548470802f0c240e781d503ae0bfc00b8375069a07d435780a504a6062c0e78375093a07ac0ea81d700f201fc05080f50e6a1cf407580ab06f6131a052c3750771023e129807f015a14142868377098d005e17f80170016073c0ea81d702e609c40ae8119023a066c04780bb019e0412047c38f04e202941b28179011e1592052c53f06d6014c052417386120bfc00b800b039e075c12d84b503d60574088818f01521b4c0e1829d0806119a0aec1d5039e05ca005c00b048e046408e855a820b08942aa4017833e067417f81cf03aa075c119824f04e20e3c03a807d02ba005c16a810506d619ec07d820d0aa905760bc815c849f096c32f815d0ae60d9404e825b01ea05741af857d049e12cc14b858084670674129808500f209141c7836b03270b540bc40ad8e3a02b405884210e6105ce0d083670326057629f886102e61b840a6412b82ba13d4095810e83eb0dd4024804b06a5062e1198246811f023c3c6850282fb156c123405d80ba08920bcc40b063a00ac0a2410580ae01140bc818b020a0532054c0a90d2d02b639a80ad0e3905ce1aa817303ea05f40a644c78a12131c280850d021a12521a9c353005607ac22a84270876116422b849d0e95111e22386b70d690d3e1a7851686ab010c0228354863b0d34205831d0092148a0b9c173031512d62bd84b2888f1b143f686c083c306d429c41dd83ba0a4c0f043fb888e1a94144857083c30fec0ef81e10c89051e1938147064111c625a8608831f063c285850508e214020c7c1b5031d165636382930b3d164628484c70a1612543a5850c8273158c1f9856080bf192402f814d05fe04e22c0c5810b0b11bc14784f88b030fcc326457d83d602cc2bdc1c3093915ce029804103e9156e1b284c50855063e25f84bb0972063c26140b38ab602cc05587148ab71ccc056871681cb16bc1904015802a03922a6c0530082062a2a5c1b30a8907d60c581f4841f083c30f45438d5e0d5a29fc15302f1119e37482850d8d039610780e488cb1194149828508cd149626284de8a470b4c0a2805106a9145e10583268a071a0c13d4403877e063c375828f0b1d0efe2ca82930d710e2642387b50a050a762ce82890dc90a6614e85b90c7e0a6436c4239871208e400c42c5858a037a108c3bf04210c963ec814482f313d4191414782f2054a0a2c323064a00b42054009802a00240434141828e05140a0873e87af0f5c3e3429f88060a7a223c293050a15f214fc6cd0de60a7c2a544038d9215342a543ed8d22156a143c3ed052a0a1c29243ed8a460a242f6421385560e1c22382a5080601bc115821307da005406245158a2e0a1428a444783c61b6a209c3870805089e1ea8837062903c61558349069603c402c41f98f86104c1448446804b1e5442081f9044e009228fc6550526075c29f43758a3e09ac1ba453b8bca0a2c2f3451f836a0dd428f826503ae14f228fc375072209942b9400b8016068226dc53b05160a4c2c2443d8f8610f2265c5df0516178225ec68d0af6091a231c463052a0a24265446388ce0a1c231437586ea11da236c4db052611b21bac4bd0bfe0dd412884b4897b17fc230437586ea06d425e43758b0206d417f837507260fbc1d68591061e17fc2fe82930c1a147c01085428bff075c3ad45fd83aa1d6a2c8c1b5108a16063ad81d704be118227bc2e30f921c4c21b422986be16020e4c22903910e0e11b85fe811b064442d40558c3e084c02a808d0e1507ce1c181f284670da411a82330c660682276c66d0516196a167c4ed050613da0f9c2cf03e5162e02485fc8adb164414486e28a771aac147856c86330c6414182890b1514e629c8293050a14ea29cc651051214e2318c6550516199a1ecc1df07b1159e2b3828b0cc9157636082930b35147e2f282930a3d12de2ae869488c306d40e18461051e12da2dfc69f052a164226cc4d9052611aa2dec5bf0b8a0a342de45838c620a2c30b456b8ad60a2c14985828ad71aa4147856a887f194c21f870e8b0f161c403852e8b0f0a4c40445698e8e15a22b7c5870ade0a3c356458785160a4c2c345698d160a542b745378a6e15a21bac37106e915a634385688ca710fc2b545978b2e0a4c35d460d8cae150614985408c17182c30982910c1919360da84c28b97172c32682910ca5192e335828b0cb1172e146828b0c9515ce3fa828b0b95158e33085730522158a330c293052a1a3a289c1b50a2512d60e181b5096a0a4c2304559836a14f629e8653051e14e229bc2930ab114ae14a852a8a27144c32582950a71144e14982910a6d0f4e39482930a250ed61da83d30d4d11163a184450b8916362c682950d390dd61b983750cc115ee11a84308abf1a4c2af82870af51a4e14a82890d251d1e14982910abd1d0e149828b0a311ce6149828b0b15) (q (ReplayFast.packedGroup 6 0x8ac1d1405580aa1f4c30f416b8622000434d800104be15820b2c387035213a41d3415d8eba1dcc1d24157882e0a24226400183aa000205fc2b1017d0006184800082a71e9c2738632829b1f2c40283828297162c11f810a825703dc0954145823a04640c8838d0a4a06ac0d382d30132162c319410f8b161322038c1910f4a155c04a810f025e01d411d8071039e1de2056c19103560f94056413989d209ea095c40b069e0062087c57903221e942ab858b025a102c26f40b981720aea085c7790dbe09ea000c30f000102a603c8085032202a207bc0470b16131404f88388163052c42c40ad8322069c0e7877702990296096814d0a9a05b43bb84c9021d022e1c381e50efd00560eb85548023102c00c87d306420c9c1a3815280030bfc0e780b1015a004408c8001023a005405281110116075c0ae819a811702b405880010022046408e8015014a075c12a82610115029608881d7032203dc0be8079014a02a60c9822e814b0df41c983e70eaa0fbc1d683e9078a029416f810b0f6a0af40ce8195069e157c14380a907d90296052856c81ef01fc0be40158022046408880ad0162075c0008191002a03dc1b6839307d20fbc1f383d5075a1d54015813902d6029626b817309fd00ae03f87ac802b02c411887c30022047408c81d7002a06540be4011815a02c40eb80010f4e01fc008802b04be0c64179835d07b2070c167408b86fa0e4c1f3875506320bcc1ae808b07b20a7a015c011015a02c43d3807f00f200040eb81910f8600ac1f18195025a094c42c835f021e055c3b98053035900ae30f820100aa1f4c1b6839307d20fbc1f383d5075a1d5401585bf0b1a05cc34286f8805700ac12f83848057187c100825f0a6212dc1968314802302b405887a700fe01e4042800103ae06440c9822f098a00ac008805d8f4e075c1a78195025a01740a6401186fa0e4c1f783ad0abe0a1c40f8329028a053c0e180108057000405680b103221e9c03c8085032608bc1be8393098a01fc0eb820f0c3e0654106812b028a053c12f838507ce1d540e18011092e123c429849280230fbc1d683e90762207c0c1835902ca086c269832f099d00060e780ad070e02c40eb81910056062c0888119023a000407b801108560dac15e819b02160944179835d0386029410b82ce8023004416b822f03f2067415f810a81ef08c421c87ad100a190a000c11103ae01fc3d680f70001062e0568387032200ac05887a70316003c00882d7031f09141b5418b805602b40c880b103ae1e9c03c807f0316063c0eec7a700fe01e41c3819103960654096825303ed072e3e9821c831f070c231418b870e094c21c861f03ee04b4402402b831600ac08880b103ae063c07bc1f901ee067620a82890891063e056818b005604440c7811d023202c40eb8387032210ac1b582bd04a6042c0cdc1c309d60a24235410b82160b720c7c2650161062e015811d015a0e1c05881910f86028c03c818a82170f241f7810b072500ae05683870162075c0c887a7010a01e403f80a3026200ac0a28329031e1f340e18408831f0fbc1d687c9050e207c2af4131870e102c1b58131025a10aa051c7c3014502c60eb80b082e7214c197881f0bd505ae37b86fd0d0217e431686fa82bb04e41b8836f0a0d04e61c983e9078a070c1c4410b86e20dcc0e184e281b31f1413c40b185fe02c2059c1910d1208340d08119028e0d941af842d0f461e3405988388163073c058816b027203641b8836f0b2d036609c839307ce1d540ae825702720e4c058817301b2165c075c18f07ce1d541f783ad01d60a4c0ee819a81b305cc058813907260364085818f838611b2085c3e70eaa0fbc1d6810b01d615741498853033505ce05680b10726063c1f483c5032205cc21f8689041a0684088811905ba0af40a3418f838613620b9c139015a0e4c1f483c501621ed408887a70d12036606c856882730bfc0e780b1027205ae0e18464827302b40b5813906e60dc42ba82930d4104e605880ad07260fa41f783c507a205cc037813882e705cc1da80ab0a6d05ce1c3819102e6104c18d80ab0652103421f8129057e0b920b9c56b0aaa1ed434483c08163073c17f80b104b609ac0b940d986fa0e4c1f3875507de0eb40ce829301b2063c42981df011603ac0e5843e831f158c0b480ea81b3036433c818f0ce906761be839307ce1d541f783ad07d2066c0ce81dd87b2214c0ef808b087e164c0e5c09d0ead06761ea85970ac614a431681690b35066e06c85530a9e063e197881e82e70df41c983e70eaa05762b7856b08d2214c39c82ac81630bfc05880ff84d61592058c0ad0af203fc058806e81ff03fc09cc5550ade15ac26d810b906e0faa07fc1690aa903ae223881f0bd217bc42985f281b3148414985e880df1b6c15582a5082607943c9806e819f083408c81470af206441ff823f012220e43d180b38882080a058c38703220aac15284130f8a0c6c03787010fba04643f940ad83ae02b412f80ad03c2002c1ba80ab0a2502b60eb855903ae099423040838462020c321407b866a01ec1d140ab854a0c6c1f881cb102902a610c8358814b1244147845c8147102c21c40a1851e19ba04ec297065218a2047c6b30526163a02fc7c90315002e187800a802f140c2b2400b86220bfc005834d039e07ac1ba849d0d5e) (ReplayFast.packedGroup 6 0x49400e81048063000406780a1032200240a980b50b1203141c38011014600ac0388111034e079404a822d00620d9406d82ec81e30614373403186d6037c13d882103fa0abc018805881b70ca41d0827d0402136c1eb83b4819f0bc400840b5814200240ea8191002215dc3d3807f00d602d4099817500e20e1c17482eb0e020dac1d181c9004e088c2aa40b5814200243d38191016a204204ac77301ee03c2035c00904d6002405087a700fe1592008c00101420024008805784aa0e1c0c88095058e08dc035401180020c4c00880a1032200240a983870002033c3b8811b0e6e048438184f10092015c04883ab08621c1c15c823d06d5033e0508009002200043d3857700ea0b8c065c1090e0e012409b401181420e1c0c88009035602d40008011062501ee3838700802302840518191070e00240cc81d50f4e046c090801100de01ec17087010f921552051c00900f603fa008c2f5002101ee1328009839e0022032c2e900c9002603d800904a6036c2b2407b84ae0022035c2570ac9018e0a880ce8013073c0508009067e01ac00080630cbe01ec17b813680f7018c079827080c70284004833f00d60e1c0c8800100f201ec0ea81cb03ee05940f381e904be028c19d80630081028e0508191070e000412282c680f701ac0428079014200241c3819100f60154065833b0e4a10a40f380a30266014412f82b2819701ac050838700120cfc00080a3026e091408340a3814206441c3806b00f2216203dc08500f2028c03d40098196000400480678772070422240098202019c050800905d6104a004c06b014206441c380cb00ce040400480fa81e70284079806a81f703ec0e641018142019c03580cb032209c415581c7102103ce1c381910556052a033c0a100d6032c32f8387032200040338137105a014c0e381a880cf01ac00080a1070e0644079806700c20b1a079c0a1070e064442c40cb814201ac04280790322091412f80cb05a204ac0f940cb8002032c18940df80020f3a065c0a103220e1c035824506d6000406f406b839e0404086836500d603cc13880cb01420e1c0c882e7023d032e08680f304e208c403580a1046a03d41b28387032210340b281e9015e208c06540f383aa01ac1a480a10696046408683650202000408e870d0b1204bc12f824109fa0aac079412f8232000408e85890e1a01ac08681010142097c120822d04250476178806b821a01ac1388235023202840c88001025e0e1c08e412f897a04ae3e4843c80d70754035811901420e1c0c880010b1204ac36d877110b104ae08c806b00021624386810d04be0902035c10d023202841c38365055601ac08d836503220004206817b026d047e10e81c9074504360ea810d0142047c08c8191000216240fb812b03d20592095c191070e0dac17481aa80830104159818700960cf208fc10d023207540508387032200042c4811d86260cfc39b885881e7087411280f3086a215a020c041104d04663d380a0821b02840c8838706d60b843d3410183aa073c0508387032205d408080f106ca1032080c0a1070e057207bc34104ee1a8a078c3870882110c1a387d481c701d403e8018819f0f0c3e340c782021e2a059c347068a0162050c1d7014101ee0ea807a8163145414482930b85028605080b104ca15641dc400b80161b0a058c26b014102b62e9828f0a3902ae2e782890a3902a62e482930a3902962c48324814300042da809b800211da027c2c1009d025e2cc828f0ddd01c63e280f080030bfc000406384621eb43e182d10329000618881cf0001017e293828f0be901760ef810c80170a2c378400183ae0c3c02f819f00e2017c050805d069a002c0c881d5029a000404d83e300c601d403e80a5003205642c5842708b210ec22b841d08a9018e2ca83bf1032021c04b80630be21b0c39d829703060e7204dc07102ad025e04386dd00c6190c14b8201077e0a4c1cb859880e3017c0cf814d00be0174050800b0322075403883e30f8602940ca40718002097c40e405f80ba028400581d500021e9c088811f00be02c202ec0a1001607540a6805d012e0e3403880a9015a05cc1b2812f032220641c6808700c206a40f780e30135025e005838d03221e9c0a28119023a14941b281790a92025c063405d829a028400080b300ba02ac34483fa80bb053400581d500fe01e404280f7032604ac08c805c8167028400581d5029a1e9c08c805f031602cc106814706ca0d7c41080ce8317017c0abc00107f5017e02f814c812f025c2254153870e13820a5c1c70355028618781d50141035603f83b8816302c406a82930b1e167429382170b3103562f886b30d86085c35f40b18aa20a4c33b40a18142099400080ab84d60ee2050c14d014202ac18480b101aa19c41f187bf0296054a06ac00107f602c612980ab8142053400080ab07f602cc0378270815702ac0508191070e053402f8079016102ae050814d000202ac1fd80b300de0ee2055c001014205340ee87c302ad028600080ab0b0a152c0d980a0815700040a6825f07f60a9405580d481e708543b1872281ab215c079864906a203520b5c37f06a105360eb816a8297064432f814c828b002c3df87a7023a04641c68191028a0ffc097809902961ea2056c00b033e02b2072c21101c905f633f86fe82e704b4097853e82db)))) (q (q (ReplayFast.packedGroup 6 0x2c05a809d004200cc022804f850a13ba022c0b3008a010c00a80010016027415280ed010900ce00a8001001602d404e8021050a13bc00082910526113c29980c100661e8c02780b8806b0054000800b09aa01dc25883790146027405881db073205440508293006902c622880b0816b097c01040b190aa06940348138806b07642994021802a002c010800100690086187802080ef18940dc84e4809b0cc41bb84d503be1eec1cc83f702a202f41db81d9009a178a010c253002a000400580770041020628281b90c7901de33e828f00e3074c299402185fe0054000800b0cfa0a341478283089e14cc27787ad0462020403b8021070e02fc0098019041209fc066821e804319f4146844f050613bc118828f0a661904258807103b20e5405186bd09aa077c3d88275073200841fb85fb017a178c1db804c81471fdc25540a1892a06e42f1409d909e137201ac0350372026e31b828b0c3900d627c828b09b9002e135800a80430f6c40f400b861e0c44132800b002a07641dc400b8002099401a82ff0016005401086370dda17d415f8183022a15fc017822480430054132803505fe002c14580010c3a17c435c81150f6a0f2c1e283b307ba000430e83b909f600840ec85f0804304540c1802102c6207c35f814f0652106a005c015001500d600a831104ca0582015c7a301f213f4216862b01ba14d2013c2310a0500963c387a6802b0b6401a80250006003c0158123004e00ac00a83ae80570054012839100021002013c02d004e075c110802a80d7127c14584a4809f0d840094025802a009403580010386070406f804f01070a4c23e407f852a036a027c0350002070c0e080df00ae0b643d083e9052a0a241e283d501b611fc02781110d961ed41c58484809f000423981cf0f4e11e43318083090e0804027406b83ae009201cc38703c60552012c01507220094299829300721b5a01fc81100c22162012c015004a00e412b86d7006a06ec0e1848d072212841b98291050a0e4c22784a307de0eb401f84b1070e104c04d8329103e12b201fc1c3037601ac1c884af03be1d5c04e840f07b20cc425682f9095100e612f8025802a02d401c8253002a009405a83910d61009600a80b5004a00e614586d6804b005405a81bb0386009414184a2804b00541c880b5007206ec0e18035091a12841b9839307d20a3422783d5048609cc0e980c309aa103c01f884702a2045c0124039802a02d41c884b100720f9c3aa81bb038612841f0806b83a6126a00ac25b002a099413581d700d50056135801504ca028a00ac26b061e0bfc03f826507260fbc1d681bb002a00d405080b109560a2c2c185e1004218d2058c03504ca0bfc0dd807f072600541f783ad014205a440b40a1837602c430985df0c36008425581690c2100fe1c983e9078a0b6c01f84aa802b09941358015014100d60ea8034811713c40a4835a806b00d4135808a812b1dc40d5408b83aa022c01ac035075d022e01a826503aa028a02cc28b0ff500e60dd87ea806b07640008035072202541358035000206ec395403583b200d2009c013032e04b442c403585fe0c3c00080eb04a601fc01a8265095a12a40b48393081e0fa41958226806b000417f80eb04a6097c1c8830f006a099425684a9096206f419781ec806b1f2417f830f00020e1c13284ad095208741128201006a00e41f5840f040e082c126808b026201640f3872e81d7097c000852c818300dc1124033841a0a8c1538221006601641a183650816030421640c38462030c106879f085a1e8c060840b01f20e7c31040b990a202e206bc0d702d9033e09f83cc813b1d5c04e83f280e3097c106823104a61e6c21680dd040900460e180108063218c0ad402b8062033c038800101b61b5401540db8386070423d4071819e0e4422780710a59033e067852d051a0a5400081c10a3101c6130807081670aac1c380b307461f541548432819f00c4067800101b61b5414a80df83861bd206dc0cf000200aa067c39100e20a5413085328063033c0188832819f06ec1c880010a561042065c2bf077a0f1c09e87b4811b000404640c780021012062c0df024d02e618f8029005a09f205ac1bb1051028e1c880a2816306ec30b40a38ff60a2c3f740a18376182a04dc7c5054a1c12033c39100cd025636b8085852614ca03fc37306e2188a038c1bb0b0d019e18484ae80ab1e34163405181c21e22020c1d503ae0bc40e081cf07220024020805100ce0b8a028c1d100a20c0c02a839100120004245406785960b2400087a70aee01d407180cb021d0156000839100121e8407580b080a30ff40e081cf03a20e440208067060600241a680010312064421b808500f213dc171835f05920b2c383825f00aa0144023858b0832107c21282b50535019e02086d500af0e440048001105d01060e883748063144c132809a805707041e9400983ae0022008c1c1090500260e7801105ee0004050800900ae004417b81d501420044018802b000201042c4838703220cfc39b81ab00e21b2c0334071854a13cc15d406b8382000422240418142002401887a7008201fc000806680830a9405c403180120044015806b04d602841c3819100020cfc386858902a601041d18335018e0994120402b860600460ea80a1001200040678011016a028c01580710062) (q (ReplayFast.packedGroup 6 0x940c881a10236073c00080190176001c0138361004600240128265039e024c3c68016804f001c010802504ca06440d0812102360004040809100f61592012c0070042008c0128270802706440d082e1000206440d08013009d00960c884bd0341004e20687710025008e18280218006001c00080230042009c0e0808e8043001c0118009004200040e781d504c2000c01280310382163c37f86d102fa1bac0c0839b01d20eea018c5d1051e146a013c51b0526171a012c5a1038217da011c00704de008600080030042004600885d5037e1402010c19100020e0401c8021004e01e442c8109031d00860c8800103420754028401d82d6202a00cc3a9016e04dc388401586ca0b241c6824d0e360062009c06d06d5001e007826b000d003e007800300ce0bba007c007001e09ac13484ae801f0c240018007062218ec13587fc800f003c00980070fde0164007800704ca12ba009c00f000e1fbc257828b04ca210a007c3090026003c001884a80270c24007800305de09941458848801f001c001800f06121baa007c309000e000c31d87fd05160994359400b803a016a003c311000e000c182800e800f0c1418880030016099c003400b8516002a007c7210c5d002e3f38614800f0c140018311094d001616282e280070b6400a800b006e0114002800f000607fc0e7843b001211642c581d503be00c42134005800a09ac0104005808a075c02281d5000e00141c58021008a064401b800b002a0b6412881cf0056008c0448589004a18e40198013003a00fa009c38b032204940628013102100ce244851d0bb217242dd80ab01ce01cc0a8869901a21cb2012c0450322005401b82cd0f960fea011c015001600dc0228021000e09443d380230036009401f80aa804b064415087cb009a08a2011c005008a0644010800704a21e9c32f8239010e009404c8022800f01140eb804503aa00dc00a8045000a0e2c0c8800b05b2018c05480070066162442c8781003a00d201fc007006b0894148805e8067005401b804503221e9c01f8035004b01143d3838b00c9004e1b28191049100160108257008a075c0024007837e1372002c021000e001402281d505b200540058037008a0024189802b039e067c012825f0cbe00cc0098035803608942b0403389e204dc0b7835a804b17742eb80690bb216ec198805c800b01140ea8015001600dc0038021008a064400482d9039e067c307803300c600d432f835f0e3e004c00280528027005400580370056044c0228009004a01840d2885f0025018e12f80208067147414485cf02d20a542e04007804201140c880370012002c00a82d9039e06840ea8111005616240038033012a07ec1e283dd00aa014c07e808a80a701c4042805302e1015602a80f10a8500ce2ee85d70bb216ec1988062800f002c01b804503aa06440d082d90b12073c010800904be00d41af83130066001c07e80a506720216038877b0dbe0aea038c1ad034a034c07082ba80671c342c481230e3e0074112874102060c8c0728337006606b40d280d3054e0aea010c04503aa008202fc1bf09a100ae03885a2804300dc022800900160b64042809d0e1a00843d28557018e03f407181cf00ed008601b804503ae00540058021013a0ee408881d70012073c05685470d36207402f818102ee08c40158096813b00dc00a8045010a075c36a83b8812b06fc2844085808a075c01b800b002a02b40df858480e306fc24a4021808a075c01040558bb606fc28540218042005401b864e804301140eb804503aa00dc00a800b01e206240388055004209941dc4077826a068c36740218716002c16c8589006e00540228191001203d442c8781026a007400f81cf0042068c3bc80af09f211bc07480c8804301140c8838b01ea00dc0048015035213a41dc8021053207c2038c015006e01143d3805501aa1e9c0c88429007e04cc038403f871600fa038c19504e1015600580370c1d0116038826b008900ae106802b085a0ccc1b3835f00a901c60388037002a002c3f7828b108501c61328045806e002c257403784d200da01cc1d5006900de0388039006e002c022809d00ee07640db85aa808b099c01c800b008900e601b800b0072099c04a81d901090276005809583b21112042c28b051e06dc2974039851e00dc00581d90072116c0dc850e8103064404a870280ef17140db861280e3075401b406f86ee0cbc06583df06ae050c067406986ee0de42e6403784de098c17d8381006e002c16c8259006b06440eb8035034201462c4804f90b21dc439b81a900a6027a01bc00b008a00dc0df81b700d500de02781b9006d013e145847c809b073c3694045808a06fc0db84a4808b12040dc85a8807306fc0db845e806f0a2c2d340358cbe009e013882d0fe22162013c1a9034e07140e3401382821c2438c400b8002002c0098311080100860348051004d004e188802104ae0c3c00940338ede0fd42d6810a80270054000800b016a027401082ff006600d4027800b070e004c01c80150002027420986db10ae01bc0f280ef02fe0a4406c80d7089e00dc10f4035802a00040058641013a00d40058001052601c201ac0150002002c04e808101460cac258828509de13540228129006a0d8427784b101020274149804d0a65011616183d107f2214a019c0150002) (ReplayFast.packedGroup 5 0x4e00b83110025005e00180a7002d002600482690035007e0df81b1097d006e0048263000d001600e81d70036001200ec0030b49002e134826b0015006e131801984ca002a00bc1bf0b49005600186050026000c2608003002e0054001829304c2197200bc0030cde0a3c00ac1d70a89004e053800a801b000c0dc81bf0c0e00042db400b801a002a008c00b062211d40db800303621262003c01103ae001c0da81b3035e026c137806a800f0044001801d000606ec0db80070032004c18386308027000c0db80190376001c0098115002a0bf400b40158026000c00f84ed0306004400a856703a6006c15f83170afe192c017876c803f000c008801f003206dc00ec1d70039007e0018001003a06ec1868006802f000c32b828b0cd1005600a85bd002e07040b0401d8c060a2c300401b8c8a0a2c32340198b620a2c2d94017802e000c2e54017862206c42de4015800600042e581af0c15004e00881d90026000c29d4013802207640eb81af09950046001853d002206bc3954011800614f400081b108890036000800c801f000c419400d80061862005c0030c4d001e32e828b0cdd0016041845a800700140058007000609743d280090b15000e005826b0016001c001826f0011000e00280070002000c007801105e20032008c2fb001f00140258047056e001c2c5800b03ae0004024803d005a00a43e88451050209942b2400d88460704229400b8016003c17881910002001400582f500960124023803d001a1f440d6858b00120e1c0fb83010356092c00e400b800a000c20381b9037e10bc0008422800b00441788005000e0644008818d00161e942ab813304ba038c0e7800900ed004600280070022004c04680c705960b8a009c0070022001400983030029004e0098001003e005a00ac007000a00440ea80010312004c0e781d700820064004802b01e2094c32f81d105c60564357834d002a1d143a4801b02be1c9a00cc3050021005e08d80150ce5004e0c880010342046c090801509bd0046002825b0026001c000800306160042009c005000e0004005825d0625002e00180070002004412c8005800a0bc4003800b03ae004c13580030769004e132800b8006001c000801105f6001600381d7000e00140cf800a800b001c010800b000a01f403a870705c5001600080048017005c1358017000e008401180250606004c1af81910342048408d81d5039e00040058225003207042b0400b80120444000802f001600ec15d8043052e14fc01380df00ae0fcc0e082930999009e01580f100aa1ebc0b34019803202a2012c25f002d006603f80de802f001c01080230012))) (q (ReplayFast.packedGroup 2 0x6dc00481c1002900260018009001a09b4007c267000d0036185801e80130c140048003001e004400682670a3d0036001800900220bec007826700de195c0eb85408013000c0078009001a09bc261401185f60044001806f037e12e2008c003037e12ea007c1b70006004c008800f04de1812007c13b001d) (q (ReplayFast.packedGroup 1 0x2c00080090022003c00240118012002c00080a7002206cc14781d70a21004e18880078032001a008c00910760012003c00b000d003600e80098362) (ReplayFast.packedGroup 0 0x4c000800d04de001a000c003000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13372 : (runProg 6 (evenMask 217) (s13372,get4 s13372 0) p13372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h94 h96 h100 h108 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s13372 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z1871,Z3988,Z5317⟩,⟨Z484,(R Z2347 u125 125),Z4761,Z5576⟩,⟨(R u65 Z845 65),(R u116 Z2703 116),Z4892,Z5864⟩,⟨(R u32 Z1193 32),(R u121 Z3048 121),Z5036,(R u32 Z1193 32)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1974 u104 104) u110 110) u118 118),Z4162,Z5383⟩,⟨Z543,Z2428,Z4790,Z5756⟩,⟨Z910,(R (R Z2766 u118 118) u125 125),Z4923,Z6950⟩,⟨(R (R Z1338 u92 92) u122 122),Z3257,Z5067,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),Z2131,Z4562,Z5415⟩,⟨Z632,(R u57 Z2512 57),Z4811,Z5785⟩,⟨(R u28 Z978 28),Z2862,Z4961,Z7503⟩,⟨(R u32 (R u28 Z1412 28) 32),Z3665,Z5146,(R u32 (R u28 Z1412 28) 32)⟩⟩,⟨⟨(R u65 Z415 65),(R u108 Z2281 108),Z4736,Z5476⟩,⟨(R u71 Z749 71),(R u116 Z2590 116),Z4869,Z5822⟩,⟨Z1088,(R u121 Z2956 121),Z5010,Z1088⟩,⟨(R u32 Z1560 32),Z3829,Z5201,(R u32 Z1560 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1902,Z4032,Z5338⟩,⟨Z489,(R u62 (R u46 Z2358 46) 62),Z4766,Z5712⟩,⟨(R u65 Z853 65),(R u116 (R u100 Z2708 100) 116),Z4899,Z5871⟩,⟨(R Z1230 u96 96),(R u121 Z3058 121),Z5040,(R Z1230 u96 96)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u71 Z2018 71),Z4254,Z5390⟩,⟨(R u28 Z549 28),Z2435,Z4794,Z5769⟩,⟨Z917,Z2825,Z4936,Z7038⟩,⟨(R Z1390 u92 92),(R (R Z3261 u125 125) u128 128),Z5081,(R Z1390 u92 92)⟩⟩,⟨⟨(R u71 Z325 71),(R u108 Z2219 108),Z4632,Z5429⟩,⟨Z657,(R u121 Z2541 121),Z4825,Z5793⟩,⟨Z997,Z2868,Z4969,Z7642⟩,⟨(R (R Z1472 u30 30) u61 61),Z3780,Z5155,(R (R Z1472 u30 30) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R u108 (R u100 Z2285 100) 108),Z4744,Z5489⟩,⟨(R u32 Z774 32),(R u116 Z2643 116),Z4876,Z5837⟩,⟨(R u94 Z1107 94),(R u121 Z2963 121),Z5015,(R u94 Z1107 94)⟩,⟨(R Z1600 u96 96),Z3859,Z5225,(R Z1600 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1919,Z4094,Z5374⟩,⟨Z522,(R u62 (R u46 Z2365 46) 62),Z4777,Z5727⟩,⟨Z864,(R u116 (R u100 Z2712 100) 116),Z4906,(R Z6739 u68 68)⟩,⟨(R u121 Z1265 121),Z3071,Z5046,(R u121 Z1265 121)⟩⟩,⟨⟨Z286,(R u121 Z2115 121),Z4306,Z5398⟩,⟨(R u28 Z560 28),Z2443,Z4798,Z5773⟩,⟨Z952,Z2836,Z4945,Z7144⟩,⟨(R u32 (R u28 Z1399 28) 32),Z3528,Z5092,(R u32 (R u28 Z1399 28) 32)⟩⟩,⟨⟨(R u71 Z329 71),(R u108 Z2269 108),Z4666,Z5465⟩,⟨(R u71 Z733 71),(R u121 Z2548 121),Z4857,Z5805⟩,⟨Z1032,Z2874,Z4977,Z1032⟩,⟨(R u126 (R u94 Z1535 94) 126),Z3789,Z5172,(R u126 (R u94 Z1535 94) 126)⟩⟩,⟨⟨Z436,(R u108 Z2291 108),Z4750,Z5508⟩,⟨Z802,(R u116 (R u100 Z2695 100) 116),Z4882,Z5850⟩,⟨(R u71 Z1163 71),(R u57 Z3020 57),Z5019,(R u71 Z1163 71)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z3875,Z5275,(R u32 (R u28 Z1611 28) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u46 Z1935 46),Z4124,Z5378⟩,⟨Z535,Z2402,Z4784,Z5736⟩,⟨Z892,(R (R Z2744 u54 54) u61 61),Z4914,(R Z6793 u68 68)⟩,⟨(R u121 Z1277 121),(R (R Z3233 u61 61) u64 64),Z5052,(R u121 Z1277 121)⟩⟩,⟨⟨Z292,(R u121 Z2123 121),Z4362,Z5402⟩,⟨(R u108 Z585 108),Z2453,Z4807,Z5781⟩,⟨Z969,Z2855,Z4956,Z7441⟩,⟨(R u32 (R u28 Z1406 28) 32),Z3614,Z5105,(R u32 (R u28 Z1406 28) 32)⟩⟩,⟨⟨(R u71 Z333 71),(R u108 (R u100 Z2276 100) 108),Z4732,Z5469⟩,⟨(R u71 Z742 71),Z2560,Z4862,Z5816⟩,⟨Z1074,(R (R (R Z2904 u52 52) u54 54) u64 64),Z5006,Z1074⟩,⟨(R u126 (R u94 Z1546 94) 126),Z3806,Z5188,(R u126 (R u94 Z1546 94) 126)⟩⟩,⟨⟨Z476,(R (R Z2342 u110 110) u125 125),Z4754,Z5550⟩,⟨(R Z809 u96 96),(R u116 Z2699 116),Z4887,Z5857⟩,⟨(R u71 Z1171 71),(R u57 Z3030 57),Z5032,(R u71 Z1171 71)⟩,⟨(R u1 Z1666 1),Z3884,Z5302,(R u1 Z1666 1)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1893,Z3990,Z5320⟩,⟨Z485,(R u62 (R u46 Z2351 46) 62),Z4762,Z5586⟩,⟨(R u65 Z847 65),(R u116 (R u100 Z2704 100) 116),Z4894,Z5866⟩,⟨(R u32 Z1197 32),(R u121 Z3055 121),Z5037,(R u32 Z1197 32)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1975 u98 98) u110 110) u118 118),Z4168,Z5385⟩,⟨Z544,Z2429,Z4791,Z5761⟩,⟨Z913,(R (R Z2767 u118 118) u125 125),Z4926,Z6973⟩,⟨Z1384,(R (R Z3258 u125 125) u128 128),Z5071,Z1384⟩⟩,⟨⟨(R u71 Z321 71),Z2136,Z4582,Z5417⟩,⟨Z635,(R u57 Z2518 57),Z4812,Z5786⟩,⟨(R u28 Z981 28),Z2864,Z4963,Z7513⟩,⟨(R u32 (R u28 Z1413 28) 32),Z3775,Z5149,(R u32 (R u28 Z1413 28) 32)⟩⟩,⟨⟨(R u65 Z418 65),(R u108 (R u100 Z2282 100) 108),Z4740,Z5479⟩,⟨(R u71 Z751 71),(R (R (R Z2611 u98 98) u118 118) u122 122),Z4871,Z5827⟩,⟨(R (R Z1098 u30 30) u54 54),(R u121 Z2957 121),Z5011,(R (R Z1098 u30 30) u54 54)⟩,⟨Z1592,Z3830,Z5206,Z1592⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1903,Z4042,Z5363⟩,⟨Z490,(R u62 (R u46 Z2360 46) 62),Z4767,Z5714⟩,⟨(R u65 Z854 65),(R u116 (R u100 Z2709 100) 116),Z4901,Z5872⟩,⟨(R Z1232 u96 96),(R u121 Z3059 121),Z5041,(R Z1232 u96 96)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u71 Z2019 71),Z4274,Z5395⟩,⟨(R u28 Z552 28),Z2437,Z4795,Z5770⟩,⟨Z944,Z2826,Z4937,Z7044⟩,⟨(R Z1391 u92 92),(R Z3263 u125 125),Z5082,(R Z1391 u92 92)⟩⟩,⟨⟨(R u71 Z326 71),(R u108 Z2222 108),Z4636,Z5454⟩,⟨(R u46 Z667 46),(R u121 Z2542 121),Z4851,Z5794⟩,⟨(R u116 Z1000 116),Z2869,Z4971,Z7659⟩,⟨Z1487,Z3783,Z5156,Z1487⟩⟩,⟨⟨(R u65 Z427 65),(R u108 (R u100 Z2286 100) 108),Z4745,Z5490⟩,⟨(R u32 Z777 32),(R u116 Z2646 116),Z4877,Z5841⟩,⟨(R u94 Z1119 94),(R (R (R u121 Z2964 121) u122 122) u125 125),Z5016,(R u94 Z1119 94)⟩,⟨(R Z1601 u96 96),Z3860,Z5229,(R Z1601 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1920,Z4100,Z5375⟩,⟨Z525,(R u62 (R u46 Z2367 46) 62),Z4779,Z5729⟩,⟨Z877,(R u116 Z2714 116),Z4910,(R Z6749 u68 68)⟩,⟨(R u121 Z1270 121),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z5047,(R u121 Z1270 121)⟩⟩,⟨⟨Z288,(R u121 Z2117 121),Z4308,Z5399⟩,⟨(R u28 Z563 28),Z2449,Z4799,Z5777⟩,⟨Z958,Z2852,Z4950,Z7193⟩,⟨(R u32 (R u28 Z1400 28) 32),Z3534,Z5095,(R u32 (R u28 Z1400 28) 32)⟩⟩,⟨⟨(R u71 Z330 71),(R u108 (R u100 Z2270 100) 108),Z4688,Z5466⟩,⟨(R u71 Z736 71),(R u121 Z2550 121),Z4858,Z5809⟩,⟨Z1070,Z2875,Z4978,Z1070⟩,⟨(R u126 (R u94 Z1536 94) 126),Z3801,Z5176,(R u126 (R u94 Z1536 94) 126)⟩⟩,⟨⟨Z453,Z2295,Z4751,Z5544⟩,⟨(R Z805 u96 96),(R u116 Z2696 116),Z4883,Z5851⟩,⟨(R u71 Z1165 71),(R u57 Z3021 57),Z5020,(R u71 Z1165 71)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z3880,Z5276,(R u32 (R u28 Z1612 28) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u46 Z1939 46),Z4126,Z5379⟩,⟨Z538,Z2404,Z4785,Z5737⟩,⟨Z899,Z2757,Z4915,(R Z6795 u68 68)⟩,⟨(R u94 Z1319 94),(R (R Z3234 u61 61) u64 64),Z5053,(R u94 Z1319 94)⟩⟩,⟨⟨Z294,(R u121 Z2125 121),Z4416,Z5406⟩,⟨(R (R Z593 u68 68) u92 92),(R (R (R Z2504 u104 104) u110 110) u128 128),Z4808,Z5782⟩,⟨Z970,Z2856,Z4958,Z7458⟩,⟨(R u32 (R u28 Z1407 28) 32),Z3619,Z5113,(R u32 (R u28 Z1407 28) 32)⟩⟩,⟨⟨(R u71 Z362 71),(R u108 (R u100 Z2277 100) 108),Z4733,Z5470⟩,⟨(R u71 Z745 71),(R (R (R Z2581 u52 52) u54 54) u58 58),Z4865,Z5819⟩,⟨Z1077,(R (R (R Z2928 u104 104) u118 118) u128 128),Z5007,Z1077⟩,⟨Z1553,Z3826,Z5190,Z1553⟩⟩,⟨⟨Z478,(R (R Z2344 u110 110) u125 125),Z4757,Z5559⟩,⟨(R Z810 u96 96),(R u116 (R u100 Z2700 100) 116),Z4888,Z5859⟩,⟨(R u71 Z1172 71),(R u57 Z3031 57),Z5033,(R u71 Z1172 71)⟩,⟨(R u65 Z1703 65),Z3886,Z5305,(R u65 Z1703 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1899,Z4022,Z5325⟩,⟨Z486,(R u62 (R u46 Z2354 46) 62),Z4763,Z5710⟩,⟨(R u65 Z849 65),(R u116 (R u100 Z2706 100) 116),Z4896,Z5868⟩,⟨(R u32 Z1200 32),(R u121 Z3056 121),Z5038,(R u32 Z1200 32)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),Z4180,Z5388⟩,⟨Z545,Z2430,Z4792,Z5766⟩,⟨Z914,(R (R Z2769 u118 118) u125 125),Z4929,Z6983⟩,⟨(R Z1388 u92 92),(R (R Z3259 u125 125) u128 128),Z5073,(R Z1388 u92 92)⟩⟩,⟨⟨(R u71 Z322 71),(R u108 Z2166 108),Z4624,Z5421⟩,⟨Z646,(R u121 Z2535 121),Z4819,Z5787⟩,⟨(R u28 Z984 28),Z2865,Z4964,Z7521⟩,⟨Z1461,Z3776,Z5150,Z1461⟩⟩,⟨⟨(R u65 Z421 65),(R u108 (R u100 Z2283 100) 108),Z4741,Z5481⟩,⟨Z758,(R Z2635 u52 52),Z4874,Z5835⟩,⟨(R (R Z1100 u30 30) u54 54),(R u121 Z2961 121),Z5013,(R (R Z1100 u30 30) u54 54)⟩,⟨Z1597,Z3854,Z5212,Z1597⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1905,Z4044,Z5366⟩,⟨Z492,(R u62 (R u46 Z2362 46) 62),Z4768,Z5715⟩,⟨(R u65 Z856 65),(R u116 Z2710 116),Z4903,(R Z6731 u68 68)⟩,⟨(R Z1234 u96 96),(R u121 Z3060 121),Z5042,(R Z1234 u96 96)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u71 Z2023 71),Z4286,Z5396⟩,⟨(R u28 Z554 28),Z2439,Z4796,Z5771⟩,⟨Z945,Z2827,Z4941,Z7070⟩,⟨(R Z1392 u92 92),Z3335,Z5084,(R Z1392 u92 92)⟩⟩,⟨⟨(R u71 Z327 71),(R u108 Z2225 108),Z4644,Z5457⟩,⟨Z683,(R u121 Z2544 121),Z4852,Z5799⟩,⟨(R (R Z1017 u68 68) u92 92),Z2872,Z4972,Z7702⟩,⟨(R Z1499 u125 125),Z3784,Z5160,(R Z1499 u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R u108 Z2287 108),Z4748,Z5491⟩,⟨Z788,(R Z2665 u99 99),Z4880,Z5845⟩,⟨(R u71 Z1158 71),Z3018,Z5017,(R u71 Z1158 71)⟩,⟨(R Z1602 u96 96),Z3861,Z5260,(R Z1602 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1923,Z4104,Z5376⟩,⟨Z529,(R u62 (R u46 Z2368 46) 62),Z4782,Z5734⟩,⟨Z882,(R (R Z2740 u54 54) u61 61),Z4911,(R Z6755 u68 68)⟩,⟨(R u121 Z1274 121),Z3211,Z5049,(R u121 Z1274 121)⟩⟩,⟨⟨Z289,(R u121 Z2119 121),Z4330,Z5400⟩,⟨(R u108 Z576 108),Z2451,Z4803,Z5779⟩,⟨Z961,Z2853,Z4952,Z7264⟩,⟨(R u32 (R u28 Z1401 28) 32),Z3589,Z5100,(R u32 (R u28 Z1401 28) 32)⟩⟩,⟨⟨(R u71 Z331 71),(R u108 Z2272 108),Z4716,Z5467⟩,⟨(R u71 Z739 71),(R u121 Z2551 121),Z4860,Z5810⟩,⟨Z1072,Z2876,Z5002,Z1072⟩,⟨(R u126 (R u94 Z1544 94) 126),Z3803,Z5181,(R u126 (R u94 Z1544 94) 126)⟩⟩,⟨⟨Z469,(R u46 Z2304 46),Z4752,Z5546⟩,⟨(R Z807 u96 96),(R u116 Z2697 116),Z4885,Z5852⟩,⟨(R u71 Z1167 71),(R u57 Z3022 57),Z5024,(R u71 Z1167 71)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z3881,Z5296,(R u32 (R u28 Z1623 28) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),Z4130,Z5380⟩,⟨Z540,Z2407,Z4788,Z5738⟩,⟨Z904,Z2758,Z4919,(R Z6855 u68 68)⟩,⟨(R u94 Z1320 94),(R (R Z3235 u61 61) u64 64),Z5054,(R u94 Z1320 94)⟩⟩,⟨⟨(R u71 Z318 71),(R u121 Z2126 121),Z4524,Z5410⟩,⟨Z599,Z2507,Z4809,Z5783⟩,⟨(R u28 Z972 28),Z2859,Z4959,Z7460⟩,⟨(R u28 Z1410 28),Z3620,Z5138,(R u28 Z1410 28)⟩⟩,⟨⟨(R u71 Z363 71),(R u108 Z2278 108),Z4734,Z5471⟩,⟨(R u71 Z746 71),(R (R (R Z2582 u52 52) u54 54) u58 58),Z4866,Z5820⟩,⟨Z1079,(R u57 Z2941 57),Z5008,Z1079⟩,⟨(R u32 Z1554 32),Z3827,Z5192,(R u32 Z1554 32)⟩⟩,⟨⟨Z480,(R (R Z2345 u110 110) u125 125),Z4758,Z5570⟩,⟨(R u65 Z840 65),(R u116 Z2701 116),Z4889,Z5861⟩,⟨(R u71 Z1174 71),(R u57 Z3032 57),Z5034,(R u71 Z1174 71)⟩,⟨(R u65 Z1704 65),Z3978,Z5310,(R u65 Z1704 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1900,Z4028,Z5326⟩,⟨Z488,(R u62 (R u46 Z2356 46) 62),Z4764,Z5711⟩,⟨(R u65 Z851 65),(R u116 Z2707 116),Z4897,Z5869⟩,⟨(R Z1229 u96 96),(R u121 Z3057 121),Z5039,(R Z1229 u96 96)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u7 Z1993 7),Z4248,Z5389⟩,⟨Z546,Z2431,Z4793,Z5768⟩,⟨Z915,(R (R Z2770 u118 118) u125 125),Z4935,Z6991⟩,⟨(R Z1389 u92 92),(R (R Z3260 u125 125) u128 128),Z5078,(R Z1389 u92 92)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z2187 u98 98) u110 110) u122 122),Z4628,Z5424⟩,⟨Z649,(R u121 Z2538 121),Z4824,Z5788⟩,⟨(R u28 Z987 28),Z2866,Z4965,Z7634⟩,⟨(R (R Z1470 u30 30) u61 61),Z3778,Z5151,(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R u108 Z2284 108),Z4743,Z5488⟩,⟨(R u32 Z770 32),(R u116 Z2640 116),Z4875,Z5836⟩,⟨(R (R Z1102 u30 30) u54 54),(R u121 Z2962 121),Z5014,(R (R Z1102 u30 30) u54 54)⟩,⟨Z1598,Z3858,Z5215,Z1598⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1914,Z4062,Z5371⟩,⟨Z520,(R u62 (R u46 Z2364 46) 62),Z4770,Z5716⟩,⟨Z859,(R u116 (R u100 Z2711 100) 116),Z4905,(R Z6733 u68 68)⟩,⟨(R u57 Z1242 57),Z3069,Z5045,(R u57 Z1242 57)⟩⟩,⟨⟨Z247,(R u121 Z2112 121),Z4292,Z5397⟩,⟨(R u28 Z558 28),Z2441,Z4797,Z5772⟩,⟨Z948,Z2830,Z4942,Z7071⟩,⟨(R u32 (R u28 Z1395 28) 32),Z3527,Z5086,(R u32 (R u28 Z1395 28) 32)⟩⟩,⟨⟨(R u71 Z328 71),(R Z2241 u99 99),Z4660,Z5462⟩,⟨(R u94 Z692 94),(R u121 Z2547 121),Z4854,Z5800⟩,⟨Z1023,Z2873,Z4974,Z1023⟩,⟨(R u126 (R u94 Z1533 94) 126),Z3787,Z5170,(R u126 (R u94 Z1533 94) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R u108 (R u100 Z2288 100) 108),Z4749,Z5492⟩,⟨Z799,(R u116 Z2694 116),Z4881,Z5848⟩,⟨(R u71 Z1161 71),(R u57 Z3019 57),Z5018,(R u71 Z1161 71)⟩,⟨(R Z1603 u96 96),Z3862,Z5272,(R Z1603 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u46 Z1929 46),Z4116,Z5377⟩,⟨Z531,Z2401,Z4783,Z5735⟩,⟨Z883,(R (R Z2741 u54 54) u61 61),Z4913,(R Z6784 u68 68)⟩,⟨(R u121 Z1276 121),(R (R Z3232 u61 61) u64 64),Z5050,(R u121 Z1276 121)⟩⟩,⟨⟨Z291,(R u121 Z2121 121),Z4342,Z5401⟩,⟨(R u108 Z579 108),Z2452,Z4806,Z5780⟩,⟨Z966,Z2854,Z4955,Z7296⟩,⟨(R u32 (R u28 Z1405 28) 32),Z3591,Z5101,(R u32 (R u28 Z1405 28) 32)⟩⟩,⟨⟨(R u71 Z332 71),(R u108 (R u100 Z2273 100) 108),Z4724,Z5468⟩,⟨(R u71 Z740 71),Z2556,Z4861,Z5815⟩,⟨Z1073,(R (R (R Z2900 u52 52) u54 54) u64 64),Z5005,Z1073⟩,⟨(R u126 (R u94 Z1545 94) 126),Z3805,Z5185,(R u126 (R u94 Z1545 94) 126)⟩⟩,⟨⟨Z473,Z2332,Z4753,Z5549⟩,⟨(R Z808 u96 96),(R u116 (R u100 Z2698 100) 116),Z4886,Z5856⟩,⟨(R u71 Z1169 71),(R u57 Z3029 57),Z5029,(R u71 Z1169 71)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z3882,Z5301,(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z1973 u98 98) u104 104) u118 118),Z4136,Z5382⟩,⟨Z541,Z2413,Z4789,Z5742⟩,⟨Z905,Z2761,Z4922,Z6935⟩,⟨(R u94 Z1331 94),Z3254,Z5056,(R u94 Z1331 94)⟩⟩,⟨⟨(R u71 Z319 71),(R u121 Z2128 121),Z4528,Z5413⟩,⟨Z629,(R u57 Z2509 57),Z4810,Z5784⟩,⟨(R u28 Z975 28),Z2860,Z4960,Z7490⟩,⟨(R u32 (R u28 Z1411 28) 32),Z3635,Z5141,(R u32 (R u28 Z1411 28) 32)⟩⟩,⟨⟨(R u71 Z368 71),(R u108 (R u100 Z2279 100) 108),Z4735,Z5472⟩,⟨(R u71 Z748 71),(R (R (R Z2586 u52 52) u54 54) u58 58),Z4868,Z5821⟩,⟨Z1082,(R u121 Z2955 121),Z5009,Z1082⟩,⟨(R u32 Z1557 32),Z3828,Z5198,(R u32 Z1557 32)⟩⟩,⟨⟨Z482,(R (R Z2346 u110 110) u125 125),Z4760,Z5575⟩,⟨(R u65 Z843 65),(R u116 (R u100 Z2702 100) 116),Z4891,Z5862⟩,⟨(R u71 Z1175 71),(R u121 Z3045 121),Z5035,(R u71 Z1175 71)⟩,⟨(R Z1734 u36 36),Z3986,Z5316,(R Z1734 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13372 ok13372)
