import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s21377 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1053965467167572064) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351106279510458380) (lf 1035927976699183158) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1777753) (lf 7969786150348663422988) (lf 1777753) (lf 1777753)) (lf 3309863)) (node (node (lf 253969) (lf 8412580074508629049372) (lf 253969) (lf 253969)) (node (lf 105015642742935) (lf 1026926274868363328) (lf 105015642742935) (lf 105015642742935)) (node (lf 8634112179769926238370) (lf 8560262118987189125158) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424633)) (node (node (lf 118209782145171) (lf 8265006130714777223212) (lf 118209782145171) (lf 118209782145171)) (node (lf 125908377247941) (lf 8486529206778466173004) (lf 125908377247941) (lf 125908377247941)) (lf 129207851638955) (lf 1035926879670681652)) (node (node (lf 1351717) (lf 9150539922645040398388) (lf 1351717) (lf 1351717)) (node (lf 1062963875027648652) (lf 9150666049822886068324) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1108019663920054450) (lf 9328869448))) (node (node (node (lf 7158066364012550996100) (lf 1117019159478976523) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452199) (lf 7822284280641524072506) (lf 11745452199) (lf 11745452199)) (node (lf 16711885015) (lf 6494019608349008805910) (lf 16711885015) (lf 16711885015)) (lf 3473729)) (node (node (lf 1695903) (lf 8412634117704157593628) (lf 1695903) (lf 1695903)) (node (lf 1414162721943142426) (lf 9150639008433912496192) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1892455) (lf 7453340386469849055280) (lf 1892455) (lf 1892455)) (lf 85771235688476)) (node (node (lf 102815008792731) (lf 8855401020266358947884) (lf 102815008792731) (lf 102815008792731)) (node (lf 1035945575395639430) (lf 8412724220483030745172) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8855504637150434525356) (lf 1008906381149601846)) (node (node (lf 125906229436549) (lf 9150593965840568942644) (lf 125906229436549) (lf 125906229436549)) (node (lf 101553901283135817486237712) (lf 7010456377123196321800) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2023655) (lf 1035940073810214988))) (node (node (node (lf 1237127) (lf 7822230220953321111580) (lf 1237127) (lf 1237127)) (node (lf 16174817457) (lf 918839882200711232) (lf 16174817457) (lf 16174817457)) (node (lf 696397) (lf 8191246163922941165590) (lf 696397) (lf 696397)) (lf 3514795)) (node (node (lf 10403094675) (lf 1026906483659063324) (lf 10403094675) (lf 10403094675)) (node (lf 12953575607) (lf 117653784674376) (lf 12953575607) (lf 12953575607)) (node (lf 8781695141208057757862) (lf 8560226107782356140102) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 1116978477548142603)) (node (node (lf 10671579287) (lf 8855256909476329340980) (lf 10671579287) (lf 10671579287)) (node (lf 57730333745221) (lf 1035945568885227606) (lf 57730333745221) (lf 57730333745221)) (lf 16040911055) (lf 1035930175722176523)) (node (node (lf 11879620745) (lf 8486367065097252634678) (lf 11879620745) (lf 11879620745)) (node (lf 14430150867) (lf 7305766411889671651336) (lf 14430150867) (lf 14430150867)) (lf 16577716415) (lf 1117009264881107028))) (node (node (node (lf 1400971) (lf 8412535038512355262492) (lf 1400971) (lf 1400971)) (node (lf 6863008549520194945170) (lf 7896161332227578953792) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101321425) (lf 7453340379872779288612) (lf 15101321425) (lf 15101321425)) (lf 3539307)) (node (node (lf 14295474325) (lf 9150638988642703196188) (lf 14295474325) (lf 14295474325)) (node (lf 13356277955) (lf 1117024657037197384) (lf 13356277955) (lf 13356277955)) (lf 132506789404901) (lf 864790093830291508)) (node (node (lf 15101075613) (lf 1008905279020531764) (lf 15101075613) (lf 15101075613)) (node (lf 927853687049044106) (lf 1117018059967332442) (lf 927853687049044106) (lf 927853687049044106)) (lf 1085498367650955440) (lf 1026926277217255488)) (node (node (lf 58827831861283) (lf 8855355989767643299894) (lf 58827831861283) (lf 58827831861283)) (node (lf 48934106488855) (lf 7453160222693544607756) (lf 48934106488855) (lf 48934106488855)) (lf 3195149) (lf 125353654517850)))) (node (node (node (node (lf 1335429) (lf 1117015862219309152) (lf 1335429) (lf 1335429)) (node (lf 792728653582860428) (lf 8412724203990356328502) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287348809) (lf 8560181039900245147660) (lf 53332287348809) (lf 53332287348809)) (lf 3440941)) (node (node (lf 1187979) (lf 9150449837458353291292) (lf 1187979) (lf 1187979)) (node (lf 1107986125593821334) (lf 1116998268757950528) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1603338648727339044) (lf 7969786166841337839658) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3187075)) (node (node (lf 10134659209) (lf 954857684640268332) (lf 10134659209) (lf 10134659209)) (node (lf 1026937276964839618) (lf 9150621000632472748108) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1062978719843958954) (lf 1116991671687872523)) (node (node (lf 12148056227) (lf 8486466143189543338036) (lf 12148056227) (lf 12148056227)) (node (lf 14966989007) (lf 1103500665357533196) (lf 14966989007) (lf 14966989007)) (lf 2007221) (lf 126450682888203))) (node (node (node (lf 13221568645) (lf 1117024658312331376) (lf 13221568645) (lf 13221568645)) (node (lf 16040452263) (lf 9150503897146556252218) (lf 16040452263) (lf 16040452263)) (node (lf 16711950553) (lf 8781442895090918227990) (lf 16711950553) (lf 16711950553)) (lf 3457353)) (node (node (lf 3288473613) (lf 7896161312436369653788) (lf 3288473613) (lf 3288473613)) (node (lf 104466155454618) (lf 1008918473160097864) (lf 104466155454618) (lf 104466155454618)) (node (lf 56631493189671) (lf 8560181059691454447664) (lf 56631493189671) (lf 56631493189671)) (lf 954848892238331932)) (node (node (lf 837756402579759242) (lf 8855446056262632734764) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 48933166964805) (lf 9150593983432754987092) (lf 48933166964805) (lf 48933166964805)) (lf 16175194347) (lf 1035927978913873974)) (node (node (lf 10847144912193109417990) (lf 8634112153373526245428) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 123709085556881) (lf 6494019600652427411464) (lf 123709085556881) (lf 123709085556881)) (lf 16577781943) (lf 963886877550231636))) (node (node (node (lf 1188959098322862084) (lf 8412526031313100505116) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3691421747) (lf 1008911876090298432) (lf 3691421747) (lf 3691421747)) (node (lf 53332690034775) (lf 7010528444612839030810) (lf 53332690034775) (lf 53332690034775)) (lf 3457381)) (node (node (lf 14161207443) (lf 1116978477548650524) (lf 14161207443) (lf 14161207443)) (node (lf 12819325111) (lf 125351037190216) (lf 12819325111) (lf 12819325111)) (node (lf 1908841) (lf 8560289163674697580624) (lf 1908841) (lf 1908841)) (lf 819749699509993516)) (node (node (lf 14966579351) (lf 7822284277342989189172) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852041) (lf 8486511197877514797142) (lf 48933703852041) (lf 48933703852041)) (lf 1657386792662138960) (lf 1116994971498381370)) (node (node (lf 127555161342116) (lf 954863182198407222) (lf 127555161342116) (lf 127555161342116)) (node (lf 14430134419) (lf 7969876220142187741192) (lf 14430134419) (lf 14430134419)) (lf 16510599358) (lf 1008923973335646294))) (node (node (node (lf 42333143932933) (lf 7084387479601361141788) (lf 42333143932933) (lf 42333143932933)) (node (lf 3557072917) (lf 8486457142587358347328) (lf 3557072917) (lf 3557072917)) (node (lf 6913040483) (lf 8781415882289246978086) (lf 6913040483) (lf 6913040483)) (lf 3441009)) (node (node (lf 99516339626117) (lf 7896017206044386557996) (lf 99516339626117) (lf 99516339626117)) (node (lf 13624729795) (lf 8486457149184428113996) (lf 13624729795) (lf 13624729795)) (lf 16175145189) (lf 918833289358835764)) (node (node (lf 15101075601) (lf 1116991671688036404) (lf 15101075601) (lf 15101075601)) (node (lf 1679437) (lf 1117021358502264922) (lf 1679437) (lf 1679437)) (lf 811091) (lf 1035933476740448320)) (node (node (lf 129205167022243) (lf 8265096208204882935862) (lf 129205167022243) (lf 129205167022243)) (node (lf 103367511432038939215151174) (lf 7305604284502109274124) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244303) (lf 128651921014874)))) (node (node (node (node (lf 1335431) (lf 1080989263955099748) (lf 1335431) (lf 1335431)) (node (lf 1062946280693858444) (lf 9150593966940080570422) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526963769429) (lf 7305676346494193844244) (lf 66526963769429) (lf 66526963769429)) (lf 3522869)) (node (node (lf 1695889) (lf 1008892084880998428) (lf 1695889) (lf 1695889)) (node (lf 8120623157) (lf 8855446067257749012544) (lf 8120623157) (lf 8120623157)) (node (lf 125909316706469) (lf 8560172049193664806954) (lf 125909316706469) (lf 125909316706469)) (lf 126452897726475)) (node (node (lf 14563860617) (lf 9150503889449974857772) (lf 14563860617) (lf 14563860617)) (node (lf 1026937276964839556) (lf 8486466160781729382484) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15906726093) (lf 100064618414134)) (node (node (lf 12148121765) (lf 1035926877187555380) (lf 12148121765) (lf 12148121765)) (node (lf 16040714443) (lf 7010393326728413020168) (lf 16040714443) (lf 16040714443)) (lf 8121147447) (lf 136348502523976))) (node (node (node (lf 13221666949) (lf 774704903854850076) (lf 13221666949) (lf 13221666949)) (node (lf 11216124835161333678096) (lf 8412670162993851039802) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12765570287405265141786) (lf 8191210135125922136086) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3391829)) (node (node (lf 14026940557) (lf 8486457122796149047324) (lf 14026940557) (lf 14026940557)) (node (lf 1564735) (lf 963886874261880904) (lf 1564735) (lf 1564735)) (node (lf 108203214782563297027211302) (lf 7969885260326791331908) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 1008892087498440732)) (node (node (lf 86321998758028) (lf 7527091336166825705524) (lf 86321998758028) (lf 86321998758028)) (node (lf 57729796874311) (lf 9150611997831264501844) (lf 57729796874311) (lf 57729796874311)) (lf 132507192058031) (lf 1116992772206690358)) (node (node (lf 15503581351) (lf 837769592289312822) (lf 15503581351) (lf 15503581351)) (node (lf 1008921229322190992) (lf 7674611221371986198536) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 136905775456473) (lf 116557561413716))) (node (node (node (lf 1187977) (lf 9150395794262824747036) (lf 1187977) (lf 1187977)) (node (lf 12550840499) (lf 1116998268757803072) (lf 12550840499) (lf 12550840499)) (node (lf 15101321423) (lf 8781442897289941483546) (lf 15101321423) (lf 15101321423)) (lf 3408231)) (node (node (lf 1220629) (lf 8855446047466539712540) (lf 1220629) (lf 1220629)) (node (lf 12819292319) (lf 1035951066443415624) (lf 12819292319) (lf 12819292319)) (lf 66528037642343) (lf 1008900883859898412)) (node (node (lf 15100797085) (lf 8412580087702768582708) (lf 15100797085) (lf 15100797085)) (node (lf 99135754527527676485861384) (lf 8855473100950141190230) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 132507192107217) (lf 954868683179196480)) (node (node (lf 127555161325704) (lf 1026920777310076982) (lf 127555161325704) (lf 127555161325704)) (node (lf 12544182333624451366932) (lf 8560181037701221892104) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3318163) (lf 1080981567373705302))) (node (node (node (lf 112710479126669) (lf 8855274910680699322396) (lf 112710479126669) (lf 112710479126669)) (node (lf 134152566751380) (lf 963875879414054976) (lf 134152566751380) (lf 134152566751380)) (node (lf 15772459235) (lf 7674701309857208188966) (lf 15772459235) (lf 15772459235)) (lf 3359091)) (node (node (lf 7822230220957683957892) (lf 8486313016404165951532) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15235375299) (lf 8855401037858544992332) (lf 15235375299) (lf 15235375299)) (lf 1630363545429098570) (lf 963869285632622644)) (node (node (lf 11208532131) (lf 8412634130898297126964) (lf 11208532131) (lf 11208532131)) (node (lf 5167996941) (lf 9150612004428334268512) (lf 5167996941) (lf 5167996941)) (lf 2007251) (lf 1080969473014235200)) (node (node (lf 8633913990596238000266) (lf 8855392018564662329398) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 135804250415303) (lf 7969732107153134878732) (lf 135804250415303) (lf 135804250415303)) (lf 3162391) (lf 136348502523994)))) (node (node (node (node (lf 1597579) (lf 1080990363466727526) (lf 1597579) (lf 1597579)) (node (lf 11879702699) (lf 8855473083357955145782) (lf 11879702699) (lf 11879702699)) (node (lf 136903762043093) (lf 7305658333195195957270) (lf 136903762043093) (lf 136903762043093)) (lf 3440955)) (node (node (lf 1302663) (lf 1116978477548503068) (lf 1302663) (lf 1302663)) (node (lf 34638576050203) (lf 9150611986836148224064) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003074085041039229092) (lf 8560181056392919564330) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 819740903148535836)) (node (node (lf 118757323341960) (lf 8412670155297269645356) (lf 118757323341960) (lf 118757323341960)) (node (lf 127008023044291) (lf 1035944469373599828) (lf 127008023044291) (lf 127008023044291)) (lf 16175177901) (lf 963870384875814966)) (node (node (lf 15369412773) (lf 8412724202890844700724) (lf 15369412773) (lf 15369412773)) (node (lf 1712209) (lf 7231799291609604079624) (lf 1712209) (lf 1712209)) (lf 2040055) (lf 112159514902604))) (node (node (node (lf 188423) (lf 6715425576528734748700) (lf 188423) (lf 188423)) (node (lf 11879686289) (lf 1008908577555562554) (lf 11879686289) (lf 11879686289)) (node (lf 745501) (lf 7453367393773962166294) (lf 745501) (lf 745501)) (lf 3490135)) (node (node (lf 1712273) (lf 8265105201110486532124) (lf 1712273) (lf 1712273)) (node (lf 106115691405495) (lf 1035944469373550664) (lf 106115691405495) (lf 106115691405495)) (node (lf 131407143526599) (lf 8560226106682844512324) (lf 131407143526599) (lf 131407143526599)) (lf 1026906486276390940)) (node (node (lf 1302683) (lf 8264961099116549947444) (lf 1302683) (lf 1302683)) (node (lf 57729259986953) (lf 8855491114249139077204) (lf 57729259986953) (lf 57729259986953)) (lf 131407411994831) (lf 864793392365174842)) (node (node (lf 11879637157) (lf 7896071254737473241142) (lf 11879637157) (lf 11879637157)) (node (lf 1728595) (lf 7231916385199915925512) (lf 1728595) (lf 1728595)) (lf 136905574121688) (lf 1035944471588290644))) (node (node (node (lf 352267) (lf 7822239228152575868956) (lf 352267) (lf 352267)) (node (lf 12282388643) (lf 8412634137495366893632) (lf 12282388643) (lf 12282388643)) (node (lf 1008928926440472734) (lf 7969759141945038684196) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3359083)) (node (node (lf 99516339626131) (lf 9150611967044938924060) (lf 99516339626131) (lf 99516339626131)) (node (lf 175926223028272) (lf 1080989262411497544) (lf 175926223028272) (lf 175926223028272)) (lf 62129454227529) (lf 819754097288069172)) (node (node (lf 1581213) (lf 918833285130944564) (lf 1581213) (lf 1581213)) (node (lf 58829979639883) (lf 1053965465221333082) (lf 58829979639883) (lf 58829979639883)) (lf 132507057660081) (lf 105562176700480)) (node (node (lf 32438613270563) (lf 7822338321638029361206) (lf 32438613270563) (lf 32438613270563)) (node (lf 1098997070630109332) (lf 8560226073697495678984) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3227913) (lf 123154362794074))) (node (node (node (lf 112711552966797) (lf 7822284264148849655836) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228309031) (lf 8634040102376557953088) (lf 4228309031) (lf 4228309031)) (node (lf 15504007363) (lf 7674737338654227218470) (lf 15504007363) (lf 15504007363)) (lf 3506547)) (node (node (lf 12282159251) (lf 864785691287486508) (lf 12282159251) (lf 12282159251)) (node (lf 55531042054213) (lf 1117004865827717196) (lf 55531042054213) (lf 55531042054213)) (lf 131407546245323) (lf 1008905281906409524)) (node (node (lf 11476983971) (lf 8265096207105371308084) (lf 11476983971) (lf 11476983971)) (node (lf 1062963875027697860) (lf 9150666047623862812768) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2023603) (lf 112159514787912)) (node (node (lf 26941055131661) (lf 8486466144289054965814) (lf 26941055131661) (lf 26941055131661)) (node (lf 9076798002144061571222) (lf 7305676342096147333132) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3277083) (lf 1026943869671735392))))) (node (node (node (node (node (lf 1106053) (lf 1080987064931844192) (lf 1106053) (lf 1106053)) (node (lf 1351104630041640972) (lf 1053942375477100598) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53332287348821) (lf 8781442889593360089100) (lf 53332287348821) (lf 53332287348821)) (lf 3195179)) (node (node (lf 385041) (lf 8486367050803601473564) (lf 385041) (lf 385041)) (node (lf 855784546461073558) (lf 1035933474257322048) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1876069) (lf 7010555475006696325162) (lf 1876069) (lf 1876069)) (lf 3449251)) (node (node (lf 118209782210711) (lf 8412580083304722071596) (lf 118209782210711) (lf 118209782210711)) (node (lf 117111747289221) (lf 8855464088253328293964) (lf 117111747289221) (lf 117111747289221)) (lf 1071986469458690250) (lf 1080962875676033076)) (node (node (lf 55528894341157) (lf 963869282344288308) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302214727) (lf 9150666050922397696102) (lf 5302214727) (lf 5302214727)) (lf 2040053) (lf 123154362794056))) (node (node (node (lf 872488965) (lf 1117019160754192486) (lf 872488965) (lf 872488965)) (node (lf 12819226795) (lf 8265006138411358617658) (lf 12819226795) (lf 12819226795)) (node (lf 136904298930389) (lf 7010528442413815775254) (lf 136904298930389) (lf 136904298930389)) (lf 3522881)) (node (node (lf 1695919) (lf 8486421093999130017820) (lf 1695919) (lf 1695919)) (node (lf 105015911276699) (lf 9150666030031676768320) (lf 105015911276699) (lf 105015911276699)) (node (lf 61029942616135) (lf 7305793455477668479024) (lf 61029942616135) (lf 61029942616135)) (lf 918820095219302428)) (node (node (lf 102814874558611) (lf 1008900880974168108) (lf 102814874558611) (lf 102814874558611)) (node (lf 1035945575865442438) (lf 8486511196778003169364) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1957999) (lf 1008906381418037302)) (node (node (lf 8412526040113556504708) (lf 8486529193584326639668) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 123709085573325) (lf 7305604282303086018568) (lf 123709085573325) (lf 123709085573325)) (lf 2023639) (lf 1080976070084001868))) (node (node (node (lf 1368199) (lf 7896017197248293535772) (lf 1368199) (lf 1368199)) (node (lf 16174686353) (lf 954868679756546112) (lf 16174686353) (lf 16174686353)) (node (lf 696349) (lf 7674755344256643710998) (lf 696349) (lf 696349)) (lf 3375461)) (node (node (lf 12013707411) (lf 1035913683048022044) (lf 12013707411) (lf 12013707411)) (node (lf 12953575599) (lf 1008923970718318664) (lf 12953575599) (lf 12953575599)) (node (lf 9076843046387410583718) (lf 8560262136579375169606) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 1116978478823964700)) (node (node (lf 12819095707) (lf 8486340042399976734772) (lf 12819095707) (lf 12819095707)) (node (lf 48933166948361) (lf 1053959967663145046) (lf 48933166948361) (lf 48933166948361)) (lf 16040911023) (lf 1053944576715079738)) (node (node (lf 15637717129) (lf 8633941017687197483062) (lf 15637717129) (lf 15637717129)) (node (lf 14295916739) (lf 7453340364479616499720) (lf 14295916739) (lf 14295916739)) (lf 16040845503) (lf 1117009265149542484))) (node (node (node (lf 1663115) (lf 8633895967397272535068) (lf 1663115) (lf 1663115)) (node (lf 1482805) (lf 954868680159297600) (lf 1482805) (lf 1482805)) (node (lf 15101272273) (lf 7010528451209908797478) (lf 15101272273) (lf 15101272273)) (lf 3285391)) (node (node (lf 12147925125) (lf 9150666010240467468316) (lf 12147925125) (lf 12147925125)) (node (lf 13624713411) (lf 954875277229064268) (lf 13624713411) (lf 13624713411)) (lf 15638257893) (lf 98965106786356)) (node (node (lf 1581201) (lf 1026919677798449204) (lf 1581201) (lf 1581201)) (node (lf 1053955576194228362) (lf 1053968763756265562) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1085497268139327664) (lf 1026926277485690944)) (node (node (lf 90067113590792198824411146) (lf 9150503894947532996662) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232641470487) (lf 7674521151578461880332) (lf 52232641470487) (lf 52232641470487)) (lf 3244301) (lf 126452897726554)))) (node (node (node (node (lf 1597573) (lf 1035953267681312868) (lf 1597573) (lf 1597573)) (node (lf 1062946280693907620) (lf 8486511180285328752694) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526963769431) (lf 8781559983183671934988) (lf 66526963769431) (lf 66526963769431)) (lf 3522861)) (node (node (lf 1187975) (lf 918820090991411228) (lf 1187975) (lf 1187975)) (node (lf 1107989974220062870) (lf 8412724209487914467392) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1603336999258325028) (lf 8781442906086034505770) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3219847)) (node (node (lf 14563860629) (lf 8412634126500250615852) (lf 14563860629) (lf 14563860629)) (node (lf 954875284410613892) (lf 9150639015030982262860) (lf 954875284410613892) (lf 954875284410613892)) (lf 1071985919098699946) (lf 1116991672963498036)) (node (node (lf 15369281699) (lf 8855401024664405458996) (lf 15369281699) (lf 15369281699)) (node (lf 16040730831) (lf 1103509461450686476) (lf 16040730831) (lf 16040730831)) (lf 2023543) (lf 126453166161992))) (node (node (node (lf 11074117765) (lf 6715389547731715719196) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 7896161328929044070458) (lf 16040583343) (lf 16040583343)) (node (lf 1117015867454570708) (lf 7231979443291280621590) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3490121)) (node (node (lf 5435957261) (lf 954848888949997596) (lf 5435957261) (lf 5435957261)) (node (lf 104466155389082) (lf 1035940071326974024) (lf 104466155389082) (lf 104466155389082)) (node (lf 61029808136231) (lf 8781541988576371720240) (lf 61029808136231) (lf 61029808136231)) (lf 963856091493089308)) (node (node (lf 837756402512576650) (lf 9150593961442522431532) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 57729259987013) (lf 8486529211176512684116) (lf 57729259987013) (lf 57729259987013)) (lf 132507192090831) (lf 1035927976698888203)) (node (node (lf 12282290339) (lf 8855473082258443518004) (lf 12282290339) (lf 12282290339)) (node (lf 132505178579089) (lf 7010528434717234380808) (lf 132505178579089) (lf 132505178579089)) (lf 16577650871) (lf 963886877818667092))) (node (node (node (lf 9740205138888510980100) (lf 8486313007608072929308) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959857203) (lf 1026926274868215872) (lf 3959857203) (lf 3959857203)) (node (lf 12913148743045081579550) (lf 7305676349792728727578) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3506533)) (node (node (lf 12013756563) (lf 8412724189696705167388) (lf 12013756563) (lf 12013756563)) (node (lf 12819325103) (lf 126450683035720) (lf 12819325103) (lf 12819325103)) (lf 62129454243941) (lf 864785695515344940)) (node (node (lf 14966841503) (lf 7896071253637961613364) (lf 14966841503) (lf 14966841503)) (node (lf 57729796874249) (lf 8855446079352376918102) (lf 57729796874249) (lf 57729796874249)) (lf 1657386792662138928) (lf 105562176553024)) (node (node (lf 1044931881714614408) (lf 963870381587365942) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 963886882651390098) (lf 8560172030501967134728) (lf 963886882651390098) (lf 963886882651390098)) (lf 15973728446) (lf 1008923973604081750))) (node (node (node (lf 42334217805837) (lf 7822257242551085383708) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387137825643986964) (lf 8634031095177303195712) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 7181475939) (lf 8781442903887011250214) (lf 7181475939) (lf 7181475939)) (lf 3457393)) (node (node (lf 117108525670533) (lf 810742496966901804) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161600707) (lf 8855392030659290234956) (lf 14161600707) (lf 14161600707)) (lf 16712016101) (lf 954862086109429812)) (node (node (lf 1008911880251736208) (lf 7822338320538517733428) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 44535388921925) (lf 1117024657037197402) (lf 44535388921925) (lf 44535388921925)) (lf 1666396739890462770) (lf 1053947874981527616)) (node (node (lf 6862972516324592599178) (lf 8412670160794827784246) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 103367511405016791359471638) (lf 7453178237092054122508) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260687) (lf 128652189450330)))) (node (node (node (node (lf 1597575) (lf 1080989264223535204) (lf 1597575) (lf 1597575)) (node (lf 4228259887) (lf 8486529194683838267446) (lf 4228259887) (lf 4228259887)) (node (lf 66526426865737) (lf 7674701299961603538964) (lf 66526426865737) (lf 66526426865737)) (lf 3178809)) (node (node (lf 1302667) (lf 1026906483658915868) (lf 1302667) (lf 1302667)) (node (lf 8120705079) (lf 9150593972437638709312) (lf 8120705079) (lf 8120705079)) (node (lf 130307766132933) (lf 7453376411968333201450) (lf 130307766132933) (lf 130307766132933)) (lf 136348770959367)) (node (node (lf 1220745) (lf 7896161321232462676012) (lf 1220745) (lf 1220745)) (node (lf 56630687899719) (lf 9150548947436481200212) (lf 56630687899719) (lf 56630687899719)) (lf 15906726061) (lf 918834388602028086)) (node (node (lf 11611185285) (lf 1053941275965472820) (lf 11611185285) (lf 11611185285)) (node (lf 14966972615) (lf 6124994647185017716744) (lf 14966972615) (lf 14966972615)) (lf 7986798679) (lf 136348770959432))) (node (node (node (lf 13221798021) (lf 8264916049926136627228) (lf 13221798021) (lf 13221798021)) (node (lf 11879702701) (lf 9150539925943575281722) (lf 11879702701) (lf 11879702701)) (node (lf 794715) (lf 8560145016600784257046) (lf 794715) (lf 794715)) (lf 3490133)) (node (node (lf 11879456905) (lf 8855392004271011168284) (lf 11879456905) (lf 11879456905)) (node (lf 35738356244535) (lf 116554273030216) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108608643271) (lf 8560181070686570725444) (lf 128108608643271) (lf 128108608643271)) (lf 1008892084880637963)) (node (node (lf 2080595991) (lf 7822239241346715402292) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453641) (lf 8634112170965712289876) (lf 44535120453641) (lf 44535120453641)) (lf 16175194319) (lf 1116992771199516683)) (node (node (lf 15503646887) (lf 864791188845625398) (lf 15503646887) (lf 15503646887)) (node (lf 1080978823360118928) (lf 8191120055436793167880) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 136905708437736) (lf 1008922873824018516))) (node (node (node (lf 1138699) (lf 7084369465202851627036) (lf 1138699) (lf 1138699)) (node (lf 12148170915) (lf 7822338327135587500096) (lf 12148170915) (lf 12148170915)) (node (lf 15101321375) (lf 7453340374375221149722) (lf 15101321375) (lf 15101321375)) (lf 3424615)) (node (node (lf 10537312403) (lf 9150593952646429409308) (lf 10537312403) (lf 10537312403)) (node (lf 7084410014100092207262) (lf 1080987063388209224) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 62129454243913) (lf 1035922479140667403)) (node (node (lf 1581215) (lf 8486367063997741006900) (lf 1581215) (lf 1581215)) (node (lf 1663051) (lf 8855491115348650704982) (lf 1663051) (lf 1663051)) (lf 132507192074449) (lf 954868683447631936)) (node (node (lf 1400875) (lf 1035927976699035702) (lf 1400875) (lf 1400875)) (node (lf 119311307530437) (lf 7674755336560062316552) (lf 119311307530437) (lf 119311307530437)) (lf 3482023) (lf 1080981567642140758))) (node (node (node (lf 112711552868493) (lf 9150422815860589019164) (lf 112711552868493) (lf 112711552868493)) (node (lf 1098977826827436180) (lf 8265105220901695832128) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15369789635) (lf 8560145025396877279270) (lf 15369789635) (lf 15369789635)) (lf 3391859)) (node (node (lf 1237015) (lf 819749696221659180) (lf 1237015) (lf 1237015)) (node (lf 8338874188302428700867) (lf 9150548943038434689100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1630363545429098538) (lf 98965106933812)) (node (node (lf 11476967587) (lf 9150503893848021368884) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 8855473106447699329120) (lf 44535388872717) (lf 44535388872717)) (lf 2007219) (lf 1116998269764829248)) (node (node (lf 8633913991695749628042) (lf 9150539923744552026166) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 122609976631495) (lf 7453232280287582666764) (lf 122609976631495) (lf 122609976631495)) (lf 3277079) (lf 136347495645195)))) (node (node (node (node (lf 1335443) (lf 1080990361923141643) (lf 1335443) (lf 1335443)) (node (lf 11879702695) (lf 9150620988537844842550) (lf 11879702695) (lf 11879702695)) (node (lf 14564384981) (lf 7674593214670058078230) (lf 14564384981) (lf 14564384981)) (lf 3473723)) (node (node (lf 1433735) (lf 7822338307344378200092) (lf 1433735) (lf 1433735)) (node (lf 1414164371814629418) (lf 8634112159970596012096) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9003056068993060733092) (lf 8781541985277836836906) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 819740903416971292)) (node (node (lf 1269787) (lf 8486457131592242069548) (lf 1269787) (lf 1269787)) (node (lf 127008023109831) (lf 1053958868151517268) (lf 127008023109831) (lf 127008023109831)) (lf 15906676941) (lf 963870385144250422)) (node (node (lf 15369281669) (lf 8486511179185817124916) (lf 15369281669) (lf 15369281669)) (node (lf 53331750395977) (lf 7305586267904576503816) (lf 53331750395977) (lf 53331750395977)) (lf 16712130791) (lf 1008918473160097803))) (node (node (node (lf 319495) (lf 7084360458003596869660) (lf 319495) (lf 319495)) (node (lf 16174686381) (lf 1116994970223067194) (lf 16174686381) (lf 16174686381)) (node (lf 794709) (lf 7674728322658879438870) (lf 794709) (lf 794709)) (lf 3473755)) (node (node (lf 14027202705) (lf 8855401011470265925660) (lf 14027202705) (lf 14027202705)) (node (lf 12953575611) (lf 1053958868151468104) (lf 12953575611) (lf 12953575611)) (node (lf 131407143297191) (lf 8560262135479863541828) (lf 131407143297191) (lf 131407143297191)) (lf 1035913683047514123)) (node (node (lf 1302679) (lf 8412535051706494795828) (lf 1302679) (lf 1302679)) (node (lf 48933703852101) (lf 9150639019429028773972) (lf 48933703852101) (lf 48933703852101)) (lf 131407411994799) (lf 102263910105146)) (node (node (lf 11208532105) (lf 864791190053584950) (lf 11208532105) (lf 11208532105)) (node (lf 5839167571) (lf 7305703361494888349704) (lf 5839167571) (lf 5839167571)) (lf 1999084) (lf 1035944469373550603))) (node (node (node (lf 614411) (lf 7896026204447548293148) (lf 614411) (lf 614411)) (node (lf 12282388627) (lf 8633995066380284166208) (lf 12282388627) (lf 12282388627)) (node (lf 1843297) (lf 7969786163542802956324) (lf 1843297) (lf 1843297)) (lf 3391851)) (node (node (lf 117108525670547) (lf 8855473069064303984668) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953575601) (lf 1117018059967332424) (lf 12953575601) (lf 12953575601)) (lf 66527500738633) (lf 819754091852234763)) (node (node (lf 1843357) (lf 954862082686779444) (lf 1843357) (lf 1843357)) (node (lf 99739700883462732043010058) (lf 1080987063388209242) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1085498367919587536) (lf 105562445135936)) (node (node (lf 58826892337187) (lf 7896125297933001785398) (lf 58826892337187) (lf 58826892337187)) (node (lf 1098995421161226388) (lf 8560262102494514708488) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260681) (lf 123151745499147))) (node (node (node (lf 6346382602072256233604) (lf 7896071240443822080028) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228309015) (lf 8855401031261475225664) (lf 4228309015) (lf 4228309015)) (node (lf 15504007331) (lf 7969885243834116915238) (lf 15504007331) (lf 15504007331)) (lf 3252619)) (node (node (lf 12282224791) (lf 7822284272944942678060) (lf 12282224791) (lf 12282224791)) (node (lf 117111747289283) (lf 8412724216084984234060) (lf 117111747289283) (lf 117111747289283)) (lf 131407546245291) (lf 1026919680415924276)) (node (node (lf 12013887651) (lf 8412670159695316156468) (lf 12013887651) (lf 12013887651)) (node (lf 936861435992506508) (lf 8855473108646722584676) (lf 936861435992506508) (lf 936861435992506508)) (lf 1859795) (lf 116557292929096)) (node (node (lf 24741897609229) (lf 8855401025763917086774) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076770979996205891734) (lf 7453250294686092181516) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195173) (lf 1035951068658057312))))) (node (node (node (node (node (lf 1138821) (lf 1117015861950873696) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 1080963973643976758) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106603593) (lf 7453340366678639755276) (lf 48934106603593) (lf 48934106603593)) (lf 3375405)) (node (node (lf 385055) (lf 8633941003393546321948) (lf 385055) (lf 385055)) (node (lf 1107989974220161190) (lf 1053947873035239488) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 55531981545509) (lf 7305703380186586021930) (lf 55531981545509) (lf 55531981545509)) (lf 3473785)) (node (node (lf 7896026205551422750854) (lf 8486367059599694495788) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125907840311429) (lf 9150611993433217990732) (lf 125907840311429) (lf 125907840311429)) (lf 1071986469458690218) (lf 1080962875944468532)) (node (node (lf 10773132750418740527108) (lf 8265105214304626065460) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14027448523) (lf 1103500665089097736) (lf 14027448523) (lf 14027448523)) (lf 2007269) (lf 123154631229512))) (node (node (node (lf 1409359877) (lf 1080992562758418538) (lf 1409359877) (lf 1409359877)) (node (lf 16040452267) (lf 8486367067296275890234) (lf 16040452267) (lf 16040452267)) (node (lf 15101272277) (lf 7305676347593705472022) (lf 15101272277) (lf 15101272277)) (lf 3547567)) (node (node (lf 7600842271574581133446) (lf 8855355975473992138780) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015911211163) (lf 954875276826345544) (lf 105015911211163) (lf 105015911211163)) (node (lf 61029942616103) (lf 7674728336952530599984) (lf 61029942616103) (lf 61029942616103)) (lf 954848891969896476)) (node (node (lf 6862900449933387776138) (lf 1116987273641672748) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8486466157489704943750) (lf 8634085149367948017748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 62129856929895) (lf 1026920779659116598)) (node (node (lf 1368103) (lf 8855464075059188760628) (lf 1368103) (lf 1368103)) (node (lf 132505178595533) (lf 6272640657369000624136) (lf 132505178595533) (lf 132505178595533)) (lf 2023607) (lf 1117004865827602439))) (node (node (node (lf 1630343) (lf 810733700873879580) (lf 1630343) (lf 1630343)) (node (lf 8855301943827497320592) (lf 963875879145504832) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 630813) (lf 8781650060673777647638) (lf 630813) (lf 630813)) (lf 3391845)) (node (node (lf 14161191059) (lf 1053928081825939484) (lf 14161191059) (lf 14161191059)) (node (lf 12953575583) (lf 1117010363385823304) (lf 12953575583) (lf 12953575583)) (node (lf 9076870068535266164902) (lf 7969930299621600002122) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 810742500255236140)) (node (node (lf 14966579355) (lf 864790089333997620) (lf 14966579355) (lf 14966579355)) (node (lf 57729259970569) (lf 1080981565830021206) (lf 57729259970569) (lf 57729259970569)) (lf 8855513644349823500462) (lf 1080966174479351866)) (node (node (lf 15637815433) (lf 8855301946572114755638) (lf 15637815433) (lf 15637815433)) (node (lf 14295916691) (lf 7305793433487435923464) (lf 14295916691) (lf 14295916691)) (lf 16510730462) (lf 117656804606038))) (node (node (node (lf 1155085) (lf 8855256896282189807644) (lf 1155085) (lf 1155085)) (node (lf 3557187621) (lf 8265096213702441074752) (lf 3557187621) (lf 3557187621)) (node (lf 123709958062288) (lf 7305676356389798494246) (lf 123709958062288) (lf 123709958062288)) (lf 3375473)) (node (node (lf 14295408773) (lf 810742495758942252) (lf 14295408773) (lf 14295408773)) (node (lf 14161584323) (lf 8265096220299510841420) (lf 14161584323) (lf 14161584323)) (lf 16175145191) (lf 98965375221812)) (node (node (lf 1843345) (lf 1035926877187407924) (lf 1843345) (lf 1843345)) (node (lf 1053954476615417994) (lf 1080990361923141722) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 974947) (lf 1035933476472012864)) (node (node (lf 129204361732267) (lf 7896161326730020814902) (lf 129204361732267) (lf 129204361732267)) (node (lf 47834326425623) (lf 6125012663782550487052) (lf 47834326425623) (lf 47834326425623)) (lf 3162383) (lf 126450683035659)))) (node (node (node (node (lf 1138823) (lf 1035953265466703883) (lf 1138823) (lf 1138823)) (node (lf 1062946280693907596) (lf 8634085132875273601078) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526426882121) (lf 8560262104693537964044) (lf 66526426882121) (lf 66526426882121)) (lf 3309873)) (node (node (lf 1302673) (lf 954848888547246108) (lf 1302673) (lf 1302673)) (node (lf 9076653868811560468630) (lf 8486511185782886891584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1603338648727093284) (lf 7305766430581369323562) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3416479)) (node (node (lf 1237129) (lf 8486421102795223040044) (lf 1237129) (lf 1237129)) (node (lf 1026932878448541828) (lf 963886874530332756) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16175177963) (lf 864791193073483830)) (node (node (lf 125905692565667) (lf 1008905279020679220) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198023) (lf 1103509466550960216) (lf 13893198023) (lf 13893198023)) (lf 8121147495) (lf 128652189450312))) (node (node (node (lf 13221601413) (lf 7084324429206577840156) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 954865381624414266) (lf 1450033) (lf 1450033)) (node (lf 6107521051) (lf 7305766419586253045782) (lf 6107521051) (lf 6107521051)) (lf 3342667)) (node (node (lf 1187981) (lf 8265096193911231774748) (lf 1187981) (lf 1187981)) (node (lf 102816283967642) (lf 1080976068271767624) (lf 102816283967642) (lf 102816283967642)) (node (lf 108203214782563847118798918) (lf 8781560002974881234992) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 85767946993675)) (node (node (lf 15944730714125) (lf 9150611975841031946284) (lf 15944730714125) (lf 15944730714125)) (node (lf 40136939708425) (lf 8634103163766457532500) (lf 40136939708425) (lf 40136939708425)) (lf 16175194343) (lf 1080963975187660854)) (node (node (lf 15503515811) (lf 9150620987438333214772) (lf 15503515811) (lf 15503515811)) (node (lf 132506252353681) (lf 7305676339897124077576) (lf 132506252353681) (lf 132506252353681)) (lf 2039929) (lf 116557292978260))) (node (node (node (lf 9740205138888510980100) (lf 8633886960198017777692) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959873587) (lf 1035933474257174592) (lf 3959873587) (lf 3959873587)) (node (lf 15101321431) (lf 7453250302382673575962) (lf 15101321431) (lf 15101321431)) (lf 3539301)) (node (node (lf 14161240211) (lf 8486511165991677591580) (lf 14161240211) (lf 14161240211)) (node (lf 12819325087) (lf 136347495645256) (lf 12819325087) (lf 12819325087)) (lf 66527500755045) (lf 864785695783780396)) (node (node (lf 1302685) (lf 864790090541957172) (lf 1302685) (lf 1302685)) (node (lf 57730333745161) (lf 9150593984532266614870) (lf 57730333745161) (lf 57730333745161)) (lf 1657386792259289136) (lf 105562444988480)) (node (node (lf 127554490237064) (lf 100061598515254) (lf 127554490237064) (lf 127554490237064)) (node (lf 5704933445) (lf 7674737322161552801800) (lf 5704933445) (lf 5704933445)) (lf 135255903944894) (lf 1026938371845161046))) (node (node (node (lf 81000834017446539126980612) (lf 837755298638151708) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99517816152213) (lf 8855392024062220468288) (lf 99517816152213) (lf 99517816152213)) (node (lf 7181492323) (lf 7231979452087373643814) (lf 7181492323) (lf 7181492323)) (lf 3482023)) (node (node (lf 117110136348821) (lf 8264952087519248678956) (lf 117110136348821) (lf 117110136348821)) (node (lf 15235342531) (lf 9150539935839179931724) (lf 15235342531) (lf 15235342531)) (lf 16712081641) (lf 954862086377865268)) (node (node (lf 2617548835) (lf 918833286070501428) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921869) (lf 8486529217773582450784) (lf 44535388921869) (lf 44535388921869)) (lf 2023669) (lf 1053947875249963072)) (node (node (lf 8633859947400709554314) (lf 8486457137089800208438) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 122610110881991) (lf 8781343810401557757964) (lf 122610110881991) (lf 122610110881991)) (lf 3293455) (lf 131950455947354)))) (node (node (node (node (lf 1204363) (lf 1117018061242564708) (lf 1204363) (lf 1204363)) (node (lf 3154468903) (lf 8855464076158700388406) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769417) (lf 7305604289999667413014) (lf 66526963769417) (lf 66526963769417)) (lf 3359035)) (node (node (lf 1433739) (lf 1035913683047874588) (lf 1433739) (lf 1433739)) (node (lf 8120705077) (lf 8486529200181396406336) (lf 8120705077) (lf 8120705077)) (node (lf 128108474179749) (lf 7674737340853250474026) (lf 128108474179749) (lf 128108474179749)) (lf 774704907143184412)) (node (node (lf 1777813) (lf 954857685043019820) (lf 1777813) (lf 1777813)) (node (lf 98531217785703672605851654) (lf 1008922871206723668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175177957) (lf 918834388870463542)) (node (node (lf 15369347237) (lf 1080962874132348980) (lf 15369347237) (lf 15369347237)) (node (lf 16040714439) (lf 6272568599774962565128) (lf 16040714439) (lf 16040714439)) (lf 7986798647) (lf 954875280517398604))) (node (node (node (lf 7231862348606289805445) (lf 8855211860285916020764) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16174686383) (lf 963872580879171642) (lf 16174686383) (lf 16174686383)) (node (lf 745557) (lf 8781505945485701529622) (lf 745557) (lf 745557)) (lf 3359063)) (node (node (lf 14026940553) (lf 9150539909450900865052) (lf 14026940553) (lf 14026940553)) (node (lf 35738356244527) (lf 1008922871206674504) (lf 35738356244527) (lf 35738356244527)) (node (lf 131407277777095) (lf 7969930296323065118788) (lf 131407277777095) (lf 131407277777095)) (lf 1008892087766876188)) (node (node (lf 4228112411) (lf 7896026217641687826484) (lf 4228112411) (lf 4228112411)) (node (lf 57730333745223) (lf 8855473099850629562452) (lf 57730333745223) (lf 57730333745223)) (lf 16175194287) (lf 1116992772475125814)) (node (node (lf 127005875298467) (lf 7527136373262611120182) (lf 127005875298467) (lf 127005875298467)) (node (lf 1080987069898670224) (lf 8781415865796572561416) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 136905708437720) (lf 1008922874092453972))) (node (node (node (lf 106507) (lf 819740898920677404) (lf 106507) (lf 106507)) (node (lf 12148170899) (lf 918839883140268096) (lf 12148170899) (lf 12148170899)) (node (lf 14967038159) (lf 8560172040397571784730) (lf 14967038159) (lf 14967038159)) (lf 3457383)) (node (node (lf 12147925139) (lf 8486529180390187106332) (lf 12147925139) (lf 12147925139)) (node (lf 1581121) (lf 1117015860944044104) (lf 1581121) (lf 1581121)) (lf 66527500755017) (lf 1080958477897957420)) (node (node (lf 1843359) (lf 8633941016587685855284) (lf 1843359) (lf 1843359)) (node (lf 58829174317131) (lf 1026943867054456922) (lf 58829174317131) (lf 58829174317131)) (lf 132507191877809) (lf 963875882433953856)) (node (node (lf 32438747504683) (lf 1080963973643829302) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311307415701) (lf 7969930263337716285448) (lf 119311307415701) (lf 119311307415701)) (lf 3178761) (lf 1117010364392734806))) (node (node (node (lf 95118293049477) (lf 864776895194464284) (lf 95118293049477) (lf 95118293049477)) (node (lf 134152566636692) (lf 8412679173491640680512) (lf 134152566636692) (lf 134152566636692)) (node (lf 15369789603) (lf 7305793449980110340134) (lf 15369789603) (lf 15369789603)) (lf 3424627)) (node (node (lf 10256632915856606773254) (lf 8264961094718503436332) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1613893) (lf 1008918473160212556) (lf 1613893) (lf 1613893)) (lf 1630363545428901930) (lf 98965375369268)) (node (node (lf 12013838499) (lf 7896161325630509187124) (lf 12013838499) (lf 12013838499)) (node (lf 112713566560397) (lf 9150621011627589025888) (lf 112713566560397) (lf 112713566560397)) (lf 2023651) (lf 1116998268757737483)) (node (node (lf 1417261) (lf 963870381855916086) (lf 1417261) (lf 1417261)) (node (lf 118211661586583) (lf 6494019602851450667020) (lf 118211661586583) (lf 118211661586583)) (lf 3293463) (lf 136348770959450)))) (node (node (node (node (lf 1597587) (lf 1080990363735162982) (lf 1597587) (lf 1597587)) (node (lf 12819243183) (lf 9150639002936354357302) (lf 12819243183) (lf 12819243183)) (node (lf 136904298930391) (lf 8560036930209727168534) (lf 136904298930391) (lf 136904298930391)) (lf 3522875)) (node (node (lf 1695879) (lf 918820091930968092) (lf 1695879) (lf 1695879)) (node (lf 1414164371814629402) (lf 8855473088855513284672) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9003074083391570215076) (lf 8560262121186212380714) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 864776899422322716)) (node (node (lf 50031738724379) (lf 9150539918246993887276) (lf 50031738724379) (lf 50031738724379)) (node (lf 963883583311200390) (lf 1080980466318393428) (lf 963883583311200390) (lf 963883583311200390)) (lf 15906676909) (lf 100064618561590)) (node (node (lf 99517413499013) (lf 8634085131775761973300) (lf 99517413499013) (lf 99517413499013)) (node (lf 62127843418185) (lf 7674521149379438624776) (lf 62127843418185) (lf 62127843418185)) (lf 16712130775) (lf 1008918476045942860))) (node (node (node (lf 581639) (lf 810733699665920028) (lf 581639) (lf 581639)) (node (lf 132504104607917) (lf 9150593969139103825978) (lf 132504104607917) (lf 132504104607917)) (node (lf 794701) (lf 7674737329858134196246) (lf 794701) (lf 794701)) (lf 3342687)) (node (node (lf 1543675923) (lf 9150548916650155622428) (lf 1543675923) (lf 1543675923)) (node (lf 106115691372719) (lf 1080980466318344264) (lf 106115691372719) (lf 106115691372719)) (node (lf 9076870068535266394310) (lf 7969930297422576746566) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 1080949681804935196)) (node (node (lf 1564831) (lf 8486322028001467220020) (lf 1564831) (lf 1564831)) (node (lf 57729796874309) (lf 9150666041026793046100) (lf 57729796874309) (lf 57729796874309)) (lf 16040943823) (lf 102263641817146)) (node (node (lf 15637733541) (lf 8265006136212335362102) (lf 15637733541) (lf 15637733541)) (node (lf 6107603027) (lf 7674638242969750470664) (lf 6107603027) (lf 6107603027)) (lf 16577847519) (lf 1080980467862077524))) (node (node (node (lf 1155211) (lf 819740900128636956) (lf 1155211) (lf 1155211)) (node (lf 12550824099) (lf 8855355995265201438784) (lf 12550824099) (lf 12550824099)) (node (lf 1585320401457315920) (lf 8781442902787499622436) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3441003)) (node (node (lf 117110136283283) (lf 9150620974244193681436) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953567408) (lf 1080990361923141704) (lf 12953567408) (lf 12953567408)) (lf 66528037642313) (lf 864790093561856052)) (node (node (lf 12953297041) (lf 963869282075738164) (lf 12953297041) (lf 12953297041)) (node (lf 129206509478091) (lf 1117015860944044122) (lf 129206509478091) (lf 129206509478091)) (lf 1085498367919587504) (lf 1008911878707740736)) (node (node (lf 58827831877675) (lf 918834385582129206) (lf 58827831877675) (lf 58827831877675)) (node (lf 1098997070629994644) (lf 7231799293808627335180) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3293449) (lf 123154631229530))) (node (node (node (lf 7526974222789667537028) (lf 864776896402423836) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3691307031) (lf 9150548936441364922432) (lf 3691307031) (lf 3691307031)) (node (lf 15772442819) (lf 8191246172719034187814) (lf 15772442819) (lf 15772442819)) (lf 3375481)) (node (node (lf 14429708439) (lf 7896071249239915102252) (lf 14429708439) (lf 14429708439)) (node (lf 125907840311491) (lf 8855446073854818779212) (lf 125907840311491) (lf 125907840311491)) (lf 131407411962027) (lf 1035926879402246196)) (node (node (lf 15235113123) (lf 8486457135990288580660) (lf 15235113123) (lf 15235113123)) (node (lf 1062963875027697804) (lf 9150621013826612281444) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1859763) (lf 116557561364552)) (node (node (lf 26941055082509) (lf 1008906378532306998) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798002144061472918) (lf 7969759128750899150860) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162407) (lf 1035951066443415563))))) (node (node (node (node (node (lf 1204357) (lf 1117015860944044043) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 1116992771199811638) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426882133) (lf 7453376395475658784780) (lf 66526426882133) (lf 66526426882133)) (lf 3391789)) (node (node (lf 81605370723245044590002182) (lf 8855301932278463594524) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1107989974220161174) (lf 1080969471202115648) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1603338648727339076) (lf 7453277332776530870314) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3506553)) (node (node (lf 1237141) (lf 918828887084433452) (lf 1237141) (lf 1237141)) (node (lf 125908377182341) (lf 8855473095452583051340) (lf 125908377182341) (lf 125908377182341)) (lf 1071986469458493610) (lf 1116991672695062580)) (node (node (lf 11611185315) (lf 8412679166894570913844) (lf 11611185315) (lf 11611185315)) (node (lf 14027448519) (lf 1103509461182251016) (lf 14027448519) (lf 14027448519)) (lf 2007253) (lf 125353654517832))) (node (node (node (lf 11074084997) (lf 1117021359777448042) (lf 11074084997) (lf 11074084997)) (node (lf 12819226791) (lf 954865381221662778) (lf 12819226791) (lf 12819226791)) (node (lf 16711885013) (lf 7010555464011580047382) (lf 16711885013) (lf 16711885013)) (lf 3162439)) (node (node (lf 1140957193) (lf 9150503880653881835548) (lf 1140957193) (lf 1140957193)) (node (lf 104466155454634) (lf 112156226453576) (lf 104466155454634) (lf 104466155454634)) (node (lf 57731273252903) (lf 7674737344151785357360) (lf 57731273252903) (lf 57731273252903)) (lf 954848888546885643)) (node (node (lf 711654513434574986) (lf 8486511174787770613804) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 44535120453701) (lf 8855446078252865290324) (lf 44535120453701) (lf 44535120453701)) (lf 132507192090855) (lf 1026920779927552054)) (node (node (lf 10846928735012479320070) (lf 9150611980239078457396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 132506252353741) (lf 7010510420318724866056) (lf 132506252353741) (lf 132506252353741)) (lf 16577781975) (lf 1117004867103031372))) (node (node (node (lf 1122313) (lf 8264952078723155656732) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 105559156654144) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 6494019610548032061466) (lf 1826911) (lf 1826911)) (lf 3424613)) (node (node (lf 10403111059) (lf 1080949679992815644) (lf 10403111059) (lf 10403111059)) (node (lf 105015911309471) (lf 123151745499208) (lf 105015911309471) (lf 105015911309471)) (node (lf 9076870067985174806694) (lf 8560262142076933308496) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 819749699241558060)) (node (node (lf 12819095703) (lf 7527136372163099492404) (lf 12819095703) (lf 12819095703)) (node (lf 57730333810761) (lf 1117010363385856086) (lf 57730333810761) (lf 57730333810761)) (lf 1974385) (lf 1116994971229945914)) (node (node (lf 96768164659336) (lf 918834384642572342) (lf 96768164659336) (lf 96768164659336)) (node (lf 14430134467) (lf 7674728314962298044424) (lf 14430134467) (lf 14430134467)) (lf 16510730430) (lf 117657073041494))) (node (node (node (lf 42334217707533) (lf 9150404801462079504412) (lf 42334217707533) (lf 42334217707533)) (node (lf 3557187605) (lf 8412670166292385923136) (lf 3557187605) (lf 3557187605)) (node (lf 1859683) (lf 7453250308979743342630) (lf 1859683) (lf 1859683)) (lf 3408241)) (node (node (lf 14295670933) (lf 7822230229749414133804) (lf 14295670933) (lf 14295670933)) (node (lf 15235326147) (lf 8412670172889455689804) (lf 15235326147) (lf 15235326147)) (lf 16712016103) (lf 918833289090400308)) (node (node (lf 1843393) (lf 1080962874132201524) (lf 1843393) (lf 1843393)) (node (lf 1053955576127045770) (lf 1117019159478976602) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 974899) (lf 1035933474257109003)) (node (node (lf 129204361715875) (lf 954863182601158710) (lf 129204361715875) (lf 129204361715875)) (node (lf 52232641372183) (lf 6272586616372495335436) (lf 52232641372183) (lf 52232641372183)) (lf 3211535) (lf 126453166162010)))) (node (node (node (node (lf 1204359) (lf 1035953267949748324) (lf 1204359) (lf 1204359)) (node (lf 1062944631225090188) (lf 8855446061760190873654) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287332425) (lf 7305586274501646270484) (lf 53332287332425) (lf 53332287332425)) (lf 3375413)) (node (node (lf 1433745) (lf 85767947354140) (lf 1433745) (lf 1433745)) (node (lf 4362526773) (lf 8634085138372831739968) (lf 4362526773) (lf 4362526773)) (node (lf 130307497681093) (lf 7453340383171314171946) (lf 130307497681093) (lf 130307497681093)) (lf 3383707)) (node (node (lf 1777815) (lf 8855355984270085161004) (lf 1777815) (lf 1777815)) (node (lf 1026937276495052932) (lf 8265105231896812109908) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15906726117) (lf 864791188308672523)) (node (node (lf 125906229436579) (lf 1026919677798596660) (lf 125906229436579) (lf 125906229436579)) (node (lf 14966972619) (lf 6272523563778688778248) (lf 14966972619) (lf 14966972619)) (lf 8121147479) (lf 131950724382792))) (node (node (node (lf 11074183301) (lf 7822194192156302082076) (lf 11074183301) (lf 11074183301)) (node (lf 62126769446957) (lf 8265096210403906191418) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232909840411) (lf 7674701301061115166742) (lf 52232909840411) (lf 52232909840411)) (lf 3178833)) (node (node (lf 11879456909) (lf 8412670146501176623132) (lf 11879456909) (lf 11879456909)) (node (lf 855786745484361882) (lf 1117004865827602504) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 108203214755541699262988326) (lf 7674737355146901635140) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 85771235835932)) (node (node (lf 10537361557) (lf 819754093060210740) (lf 10537361557) (lf 10537361557)) (node (lf 48933703852103) (lf 8855464092651374805076) (lf 48933703852103) (lf 48933703852103)) (lf 132507192058063) (lf 1080963975456096310)) (node (node (lf 12282355879) (lf 9150666023434607001652) (lf 12282355879) (lf 12282355879)) (node (lf 1080987069898670284) (lf 7453250292487068925960) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1693419988264484952) (lf 116554273030155))) (node (node (node (lf 1122437) (lf 8855247889082935050268) (lf 1122437) (lf 1122437)) (node (lf 12282405043) (lf 1080969471201968192) (lf 12282405043) (lf 12282405043)) (node (lf 123710025162911) (lf 7010555466210603302938) (lf 123710025162911) (lf 123710025162911)) (lf 3359079)) (node (node (lf 7748434236364146507923) (lf 8634085118581622439964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819292335) (lf 1026943867054456904) (lf 12819292335) (lf 12819292335)) (lf 57731273498697) (lf 94567328858156)) (node (node (lf 12953313437) (lf 8265006135112823734324) (lf 12953313437) (lf 12953313437)) (node (lf 99135754527527676485877828) (lf 9150611998930776129622) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132507192107241) (lf 918839886428602432)) (node (node (lf 127555161342088) (lf 1008906378532159542) (lf 127555161342088) (lf 127555161342088)) (node (lf 5704818709) (lf 7969885227341442498568) (lf 5704818709) (lf 5704818709)) (lf 3195139) (lf 1035945568885194763))) (node (node (node (lf 81000834017453136398098442) (lf 8264979100320919928860) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 134152566751396) (lf 9150539929242110165056) (lf 134152566751396) (lf 134152566751396)) (node (lf 15504023779) (lf 7305766428382346068006) (lf 15504023779) (lf 15504023779)) (lf 3539313)) (node (node (lf 117110136283269) (lf 8412526040109193527340) (lf 117110136283269) (lf 117110136283269)) (node (lf 14161633475) (lf 963882476483821644) (lf 14161633475) (lf 14161633475)) (lf 1117024664621465828) (lf 963869285364187188)) (node (node (lf 2886000675) (lf 8265060178308352278580) (lf 2886000675) (lf 2886000675)) (node (lf 42336231399437) (lf 8855464099248444571744) (lf 42336231399437) (lf 42336231399437)) (lf 2007267) (lf 1080969472745799744)) (node (node (lf 8633913991695816810634) (lf 8634031089679745056822) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 122610110881943) (lf 7231862344203410636812) (lf 122610110881943) (lf 122610110881943)) (lf 3326223) (lf 131950724382810)))) (node (node (node (node (lf 1335435) (lf 1053968763756265483) (lf 1335435) (lf 1335435)) (node (lf 7449468967) (lf 9150611981338590085174) (lf 7449468967) (lf 7449468967)) (node (lf 123709622509781) (lf 6272640665065582018582) (lf 123709622509781) (lf 123709622509781)) (lf 3391803)) (node (node (lf 1695883) (lf 1080949679992668188) (lf 1695883) (lf 1695883)) (node (lf 171528109342772) (lf 8855464081656258527296) (lf 171528109342772) (lf 171528109342772)) (node (lf 9003074085041039229124) (lf 7969885246033140170794) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 810733703893778460)) (node (node (lf 1777801) (lf 8265096202707324796972) (lf 1777801) (lf 1777801)) (node (lf 127007486173379) (lf 1026937269984641108) (lf 127007486173379) (lf 127007486173379)) (lf 16175177933) (lf 954863185621057590)) (node (node (lf 12148056197) (lf 1116991671688183860) (lf 12148056197) (lf 12148056197)) (node (lf 16040845519) (lf 7010438362724686807048) (lf 16040845519) (lf 16040845519)) (lf 7986667575) (lf 112156226453515))) (node (node (node (lf 73735) (lf 9150359765465805717532) (lf 73735) (lf 73735)) (node (lf 12953460909) (lf 8855401027962940342330) (lf 12953460909) (lf 12953460909)) (node (lf 745549) (lf 7305793441184017317910) (lf 745549) (lf 745549)) (lf 3408215)) (node (node (lf 1450129) (lf 963856088204754972) (lf 1450129) (lf 1450129)) (node (lf 35738356244511) (lf 1026937269984591944) (lf 35738356244511) (lf 35738356244511)) (node (lf 135805324288199) (lf 8191291225207982391364) (lf 135805324288199) (lf 135805324288199)) (lf 1026906486007955484)) (node (node (lf 6375596055) (lf 819754094268170292) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964745) (lf 9150621005030519259220) (lf 48933166964745) (lf 48933166964745)) (lf 16040943847) (lf 864793392096739386)) (node (node (lf 8486322024707295297670) (lf 7822284278442500816950) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1080987069898653840) (lf 7010555456314998652936) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1121531563521933528) (lf 1026937272601968724))) (node (node (node (lf 221195) (lf 7527091322972686172188) (lf 221195) (lf 221195)) (node (lf 12550856883) (lf 8265060184905422045248) (lf 12550856883) (lf 12550856883)) (node (lf 14967038111) (lf 7305676355290286866468) (lf 14967038111) (lf 14967038111)) (lf 3342697)) (node (node (lf 14295408787) (lf 8855464061865049227292) (lf 14295408787) (lf 14295408787)) (node (lf 4362592305) (lf 1035953265466703944) (lf 4362592305) (lf 4362592305)) (lf 66528037642341) (lf 1116987274916986924)) (node (node (lf 1286289) (lf 8855301945472603127860) (lf 1286289) (lf 1286289)) (node (lf 58829979623499) (lf 1035951066443415642) (lf 58829979623499) (lf 58829979623499)) (lf 132507057856721) (lf 963875882702389312)) (node (node (lf 58827026571307) (lf 1116992771199664182) (lf 58827026571307) (lf 58827026571307)) (node (lf 1098997070630109380) (lf 8191291192222633558024) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3211529) (lf 1117010364661170262))) (node (node (node (lf 112710479093893) (lf 7527136358968959959068) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499191) (lf 8486466149786613104704) (lf 1499191) (lf 1499191)) (node (lf 15772475619) (lf 8560172046994641551398) (lf 15772475619) (lf 15772475619)) (lf 3473779)) (node (node (lf 84023517546408279781031942) (lf 8264979109117012951084) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55530505183301) (lf 1035940071327088716) (lf 55530505183301) (lf 55530505183301)) (lf 1630361895557480490) (lf 1008905281637974068)) (node (node (lf 15235063971) (lf 954862083089530932) (lf 15235063971) (lf 15235063971)) (node (lf 114912724033677) (lf 9150639026026098540640) (lf 114912724033677) (lf 114912724033677)) (lf 2023635) (lf 1116998270033264704)) (node (node (lf 26941055131685) (lf 8265105215404137693238) (lf 26941055131685) (lf 26941055131685)) (node (lf 8191327264458147414166) (lf 7010528436916257636364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326231) (lf 1026943869403299936)))) (node (node (node (node (lf 1597603) (lf 1117019160485757030) (lf 1597603) (lf 1597603)) (node (lf 16040468655) (lf 9150666024534118629430) (lf 16040468655) (lf 16040468655)) (node (lf 15101272279) (lf 8781397859094644441110) (lf 15101272279) (lf 15101272279)) (lf 3350935)) (node (node (lf 1433759) (lf 8265060165114212745244) (lf 1433759) (lf 1433759)) (node (lf 1414164371814563866) (lf 9150620994035402981440) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9003074085041038983332) (lf 7305766433879904206896) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 864776899690758172)) (node (node (lf 85232590831888008332066826) (lf 8265105209906579554348) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1035941177349128326) (lf 1117009263874228308) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15906480301) (lf 100064886997046)) (node (node (lf 125906229502117) (lf 8855446060660679245876) (lf 125906229502117) (lf 125906229502117)) (node (lf 62128917192777) (lf 6272586614173472079880) (lf 62128917192777) (lf 62128917192777)) (lf 16712130743) (lf 1035940071326973963))) (node (node (node (lf 1122439) (lf 7527082315773431414812) (lf 1122439) (lf 1122439)) (node (lf 12953460881) (lf 9150611983537613340730) (lf 12953460881) (lf 12953460881)) (node (lf 794653) (lf 7969885235038023893014) (lf 794653) (lf 794653)) (lf 3490145)) (node (node (lf 1812127763) (lf 1008892084881145884) (lf 1812127763) (lf 1812127763)) (node (lf 106115691372703) (lf 1117009263874179144) (lf 106115691372703) (lf 106115691372703)) (node (lf 9076870068535266394278) (lf 8191291226307494019142) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 1116978478555529244)) (node (node (lf 1826975) (lf 8633895980591412068404) (lf 1826975) (lf 1826975)) (node (lf 44535120437257) (lf 1008923970718351446) (lf 44535120437257) (lf 44535120437257)) (lf 16040943791) (lf 102263910252602)) (node (node (lf 11879637129) (lf 8412580088802280210486) (lf 11879637129) (lf 11879637129)) (node (lf 6107619411) (lf 8781442887394336833544) (lf 6107619411) (lf 6107619411)) (lf 16577847487) (lf 1080980468130512980))) (node (node (node (lf 1269899) (lf 8264961085922410414108) (lf 1269899) (lf 1269899)) (node (lf 12550824083) (lf 9150503900445091135552) (lf 12550824083) (lf 12550824083)) (node (lf 15101321433) (lf 7305766427282834440228) (lf 15101321433) (lf 15101321433)) (lf 3457387)) (node (node (lf 12147990677) (lf 8855491083462813499420) (lf 12147990677) (lf 12147990677)) (node (lf 5033746499) (lf 1117019159478976584) (lf 5033746499) (lf 5033746499)) (lf 13282196226605860028488) (lf 864790088797028363)) (node (node (lf 15100780689) (lf 98962086887476) (lf 15100780689) (lf 15100780689)) (node (lf 129206375243971) (lf 1080989262411497562) (lf 129206375243971) (lf 129206375243971)) (lf 1085498367919390896) (lf 1008911878976176192)) (node (node (lf 58827831894059) (lf 8265060179407863906358) (lf 58827831894059) (lf 58827831894059)) (node (lf 52232775720983) (lf 7305586270103599759372) (lf 52232775720983) (lf 52232775720983)) (lf 3326217) (lf 125353386082394))) (node (node (node (lf 7527046280383705464964) (lf 8265006121918684200988) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 30239992635415) (lf 1008911876090445888) (lf 30239992635415) (lf 30239992635415)) (node (lf 15772442787) (lf 8560181054193896308774) (lf 15772442787) (lf 15772442787)) (lf 3408249)) (node (node (lf 14429905047) (lf 864785692495446060) (lf 14429905047) (lf 14429905047)) (node (lf 125908377182403) (lf 9150593979034708475980) (lf 125908377182403) (lf 125908377182403)) (lf 131407411765419) (lf 1035926877187244043)) (node (node (lf 8338730055520019054755) (lf 8855392017465150701620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1062962225558880396) (lf 9150639028225121796196) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1728691) (lf 9060433992)) (node (node (lf 1351106279510458404) (lf 1026920777310224438) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 9076798001593970114710) (lf 7010555458514021908492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260711) (lf 1035951068926492768))))))
set_option maxRecDepth 524288 in
private def p21377 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x360611b82dc9aff0e241d680a49afb016c02c85150a1a203440b8d7b88d613da6bcc5130b75350e02e80ad014901f6016807c98170d8c6a1836688c302e423041a985be0ce40d445e9827e02e42f445d988ee140a0d4c1a90bb2012a603cc0b0956301a6bbc21f0aaa0e2c2a24d7588b2168c2e34d418a1e35026b9c56d0b75353623f8d4c843b08741224d71889a11926b7c2ed05d616021c3c387063d35b629985c49ad70e5418f4d69849e09ba6b3c13d014935962d1844d0b91358e28885089ac314f42e24d5f88e2125a6aec50d1ab714a4283413b808204ea6acc0a7004601222acc5590b751186230816a9aaf052c1694627843a052c3134cfb829633ea6aac4770a11354e28b85ba9aa319e41874cfb845633ea6a0c4710a11344e1c9831c9a07092c14d4d01861e146c1be4a7d870e0ec22abc5570b751a3e00f830c8bcb160c2dd403987ce00e21d0c5e507411a2e34582d282eb05d40d145fd8bfa05ba346c2d30b461a2e11585c48c73168c2e245f384fa05bc2f98d12892b1254187456b8c7215aa344c0b106ee01fa341c2e1061d19e617382e50b0117c602485f11a2519d6169822b0ce3168c22685c48bbb18042ee80488cdb02e41d8428b821a0a0e14185790515194e2648d02862b333c53e406d80aa01b20d3c3491a01012601b8048809700dc025403b8076069a08fc057023d06a601e831481ef00ec0d44039807203da1adc05b06b501be02a806e8c8f1a0c33a46418d06194a312c6830c8d181e34686068bcb1a242f246238c4a188a30ec6250c39184631286108c171894305463f8c8218fa31cc6410c7118ce32086328c571904315465f8cda197a32ac66d0ca918a633686288c9319b432446598d1e19c232bc68f0cb1193e347864e8c3f187c32b463d8c3e18f22fdc68b0bf515ae33c856a8cef19dc2b546718ce215aa0b7c03b02dd344e05f80391a8116d62ce85b49a1f01846894d0d80c2343267fc0611a1d33b60228cec86c3018c1b0407f80ba01fa24cc585093109ce2c4827286cb018c1b241b7808606da0f9c06103e507ae03081ea83db01840f641ef80c207ba673c06119cd07c603081f087b3161c1ec44fb80c213ea18fc045063d0416020810480fb017403e407b80ba01ea24bc585092d127e2c2849e8937161424d449d8b0a12721eec58707b90f5e2c383d687b7161c1ed42718b1209c213ac58904e916ce2c185b28b6f160c2db4cdb80be336a093c05f024d049602f8124864301141904323808a0c8a18ec04506390e362c48cfe85d30ba41c64cd38086334a6a7c51b0b75353623e80209a9714442dd4ce98a3e0de247fc46307690c9602283248c5b187c316467391d6249414a88fe827704ec0524663821a0a1a317c0f9019d17ae0308ce8810f17ac0434627817617a61c480a48bb3189c2ea4215895a173c328416f842a05ba1b1c06306c50d9e031836680db008c036404d809a021a1d0c62f074101362f485d9009917be2f780868bff03ec14345e58bca021a2e7c68d0ce615aa000c001010e17fc2e745e78bce021a2f1c5d90bc5078e02c81e28c2f1a3430b420780ba02bc1038662933b10cc4ce46818d061a022f6c5ed010d18c63468630853b092c14e4d49835e0a126a3c1b3050927be4f7843b141935161c580a48cf7052c05245d98cf6176230ac68f0c29350e17183808bc31a2c2f04d3d891234ee2b58d3b0c85198e015807a8c071a2c30140f5807203d2306c385014903d604385eb096e03d22e8c5d10c1917e633185f88bfb34f42fe4d41826603d269fc6890bf9189e34486268bff1a2c2f3412980be04a22f9c5f30cc617fa2f8c5f11a7b1a242ea4d3b8d1e19c2335c0610cd533f60318cfc9a7300e407a46018ba2180232dc68d0cb519ae11181ee82df05bc0d345d38ba619aa69bc19904dd04ae02f812a9a6b14b42e345b58b0e10642da4d338b3234c62138d189a5f161c2dd4d2d81fe0a22695c58d09aa16ba694c0df1a4f162469343e98b260c4c1f44d27849e09c2692c59f1a3123be14a88ee9a4705d40104d218b3a160c21085b49a3f037c2c1825104e134762c383c1083603841ec4d1b8b0e094407382709a33160c2da46758cea15aa68bc5990b8d18d634786349a2b0aa4155825d03d9344e0be822503d934462b785ba9a1f088c0f54d0d844207b21dbc51b06020de21d7c3af01220eda685c58507ad3426003801d0615341e15482ad00c205cc11181ec9a0b0aec15443fd85d20ff2137c58904dd340e6818bd506622f3a681cd0117b20cd45e64d01868e0cbc5e844b78cc617ca259c4b3096e160267fc25104dd05de04b809d004105d60ba81770b010e36022838d063933f61c7836699f70e5c0524cf98aea15ec1fc4cf7827e116267ac08b013205aa2dcc5830b7133ce2c185990b690ff6031838d06c10fde1fe857707ed33c62c48199093d33be02282e1063d33b61c3831c99d706840c7802089f713ec674c22503dd339e0bc81ea99cb19fc322c68d0c89338e2b88ce18a3e16ea66fc57f0aee06cc1444cdd8a8212f266dc0cd024d33661e183c50041335e117854c99ab0934159829a99a705e411081b699a310241cd8cca999f333c205840d1491333e522841514e5272e66789cb082a27da667c40b081a273a53eca7d152610245284ccd845e07fa665c313069d) (ReplayFast.packedGroup 6 0x16c4200804300820a241238e170f661f243fb87fb0776387a70bccf3084e154c7058e1d09da385a70fc4690ad5382e7058cf29c3b16642d94e1b8a2a125a70cc3bb07d1385e1cf87bd0876200a70ac39f0e59384e08c80df19e938462cf8bd69c1f1674706c04500820f041fd45538aa633ca705c4270ef5310602280430082310413e8c7c9c03167c2d94d97808a010c29684c4997f010c02082c904ae0a3265bc51d033e365c1374bd78086010412782888aa71664022803f0026000c21384210b6638042e2855317ae32fc275830f196e0cb43bd4e0988761c5a703c0450086381623784c29c070be463a4e01813a026422c477b8ef610ec3c1456b8b2615ac1f44de586260be46574553813a022c2a94c0b808601045b2c2c105052d4e2bd857f02fd2d460bb831e968b11dc285437586ea0b8c1b04a378b4a171a118c2d704610bc617885809243162467047ed85a61f4e0b480a48cbf197c3388d650b1a1f4c20bc4171baa041c6f247d384561f4c21a84390f7e1ef459a88b30a8205423e9c22b16ca1fb458e87ef0a82110c0a888c68cbf163c5a2858d0b1e2d442c889fb0cbe0b3c168892108a21f4c3e880a508723802490c7d30fa2162c2e285410872054445d465f8b1e15942c585670b2216345a887d30fa227ec2e485c708a6114429185430a6e029432f8921146d2bc614a898a9243095c3e987d1054e248421b8af0924302941d4892103da01cc28f8c0a924306d4142465f96a610dc5788e050a3e2484701865e9c0b0ea45a98e030cbe24840398c0b98160df2701c11d1c03057c45d454f8b32345c2a785b69bff14b46fec5a10b8937ee2c685ae9bf30f042d585809bef0be46fac46b090d37ce2d282c10b9137c612a80dd04e513c6292846d09e137be28f80790419355603180611aa9189631286689a030174030851d033e083a61ac05d00c208dc0c88208983f30d413c8c1e98c7018c02e8019000a34041bd4c2398c609f46114ded82c210e43614deb901210cc3fa4d3590122f8e21d87c297bb168469a436f88761ec21b5c36f17c60dac5ee436f86da0dbc61d4de98b3616ca2a9c5530769379e2118cf29bc716646f0c4291a31363e20e8d8e9aeb35d40ac8de31bc137961e0844d0b460fe26f1c43902ce1f726f0c1670d69377603180611a82017400c80050a2237726adc50d1ab535d60ac843f08661aba2e5cd750b95377e2be826e9ba7145c6e94ddd861e0dfa6edc44508721e626ecc1950411375e02e8061047a372a6eac4171019374e031805d074e0df26e8c46b091131260ee8c489b9f1b0c21c87f49b9b08dc1064dcb8a32083232fc1dd054213cc30dc65f0c35371e26c87928e2b0acc38a41a9870606a26adc06300c2356a6dfc191041d041600a80931b8e04146e5841b1b7e373421a86a89b9b10e46e5c0150126371c082841f1b7e1abc21f87dc9b8f024c00a81051b7e041c4068dc70f62110c3574dc7812600540828dbf012a371c1698d651b93024c044816a9b8f059c6df843908661ad26e2c3b506f9370e39a87771b830a3c3854dbf80ba017c08381309b7b14a42af4dbb805a01fa677c0ff07820f5c1fc83fb072633ba6dcc17b02fa16026dbc0e304e902de05b813f01490c8e1ca83229b6b05cc0f54add89b6135c56e4ad989a213542668ad89b6301046d8448b88d6122a6d9cdaf014a017c1564db1808a0fda1f6c3950b890bb61f682ed0b8a12e418f4daf80c2088c0524dad819604aa6d5c033004136a623c85a90b01369e1c98322854b050c152822305a5369615c8257054d368e23484889b43193c3214d3d88d234f26cfc0df04e1367607382709b3714342dd4d998a3a16ea188c18104dd0c2628a856280170c2400583109b2f15f424e4d9585f2121a6c7c59d1a31361e12882ac9afb067c1394d7b84a209c26a7c0ff104316ac1ff481b8482157240bc19904e920361e083d88ffb093c13947e5860212723e7c5890b751eee23885028f3f15cc2dd47898b5603fc20d83f88ecf11d401046ff8b1235e2369c1911ad11aee2c28d4e8c7703ac1ed44f588ea11cc010429f8fca0a7c31d865f09ea205c6bd880d0b0a16ec28d84370f3d0a7e14f87bb086a1f92348c5350a660542218c53501490a7e14f85870d760a7c6c387fd08621b4c2e285330a6a1a44029815182be054405246d38af2161c14f86d30d771aec2dd8517088a1e7a369c58700aa01642dd85150a3235f440686d30cc2182c101818103061bfc3a0c0ed04e51cae07083d8853f361c3fe8431053e1f9427ac437086a1e7c3dd85111a5d10c602b805b088e11343f287cf077e10c214fc8171b321e7c40d829f0aee15b42c585a50b321cac41087e5086a1e243dd429f902e206c02b805b00b217242e282b10a4613d433086230c3a363c14f87670e820b64164822f0e561b4c149851f1b2d363611585448f131e246ca867f0cb636326ccc4370fc9365e2f288208f1313743c44d958b5e100414883d901ce1bfa6c6cd7b1a9e203227cc4f90b75361e6c3843b1b19364e2c285ba9b2318541504d8f80ae0164158829f05761d026c6cd2f0f75362e12882a69b1305cc0f64d7b80b601646bd4d8780b6015402c843d087e10ec3cf86bb0f76147c288851b0da6205c406846b09ee198430582030302060c37f8d8581da09d26c1c6810cb9)) (q (ReplayFast.packedGroup 6 0x16ba79dc87d086621fa79cc1b5098d3cde2c38d529e6b0bd41ed4f338522277a798c43f0d7d3cbe274849e9e5b11d40c584989e5710f44664f298a2a11bc27084969e4f03940104f258b4e1602790cf21114e10f44694f21888a10fc57f48a19e4210f421f88a09e473c8c52b844510fd3c8e21e843f10ed3c8657d844511953c7e78f896f088a211a78fc43d087e20fa78ecb19086e2ba278dc9e7086627a278cc9150866245a456c9d9086e279a455c8ab086610e445648ab962a10fc4554f1794c610cc5324f15886e294a789c43715d93c4658f843316510abe12b82ae9e1f25dc21b896a9e1b0a3c50145e58a2e1792785c3bb168d3c2628a8d929e0f132470e4eff88863bfa782c4e509793c0e21988c49e0310d421d8b589dff10d421d88be9df710d477d4efd852227f2759c1b31d653bee220896c9df310ec21a8b5c9def110457c4ef5886a10ec4c64ef3886a110421d8af49de30bdc4ad4eef8882229a776c5770b913bae21d885e9dd30a544334ee78d0a195425645958492165432c4767893e126418287669dcb0a444f44ee384820b72770c43f12f13b7e20a895a9dbb13a42b14edb8b520a2276cc43b11a53b5e148885e9dab090c0524ed38876211a768c5ab01fe0fe2767c59f1d6d3b361d384649d970e9c2ad4ec9848608d40524ec79a1a03da762c4db1bed3b0e2cc85c49d8313b470e4ebf888a25aa75ec44110ed254614989509d770a544404eb98af216ca178c2ef05e13ade27685b29d6b095c15c82a89d6716a407b4e459c8a25e244dceb31d6a226c21e88ac9d6b10fc2228ae49d67110421d8443113d3ac645a844515d93abe529844510f13ab614a896a9d3b3a1c4c08e9d14dd3a1e7438e7a9d370a5474d4eab851e2842754c4cd1bf53a9e11d819504153a9614789e2958b2b1441d4e5788de138424c4385870a395a751c2c90b4a1722750c29514b13a7e14a89f29d3b0a3c4f94e9b851e219a74cc28f140d390e721875c9d2f168c2c04e9581220d9a749c5a7098d3a4611d855e9d1f036c01044f189e2360c7354e8d86ce0e141c04e4d937e3932745c01d06cd18ee181863a9cab133c2348e509c7338e472a8e898ee60a443864e87852a26de14889b6937f0a544df4e85952e0a4c50a4e83852226ea740c295150139fe1e380209cfb0a4c4a94e7b92920a4c499493b9276254273cc939129d39de14989369ceb05340524e7385ea13246fa45cd859216942e64e6f872208947374e718b42131a737c1f3003e0d9a72ece5d12ed39b614a8a849cd713446fd4a9d852a2a72734c41108262b4a733c4dd0b5d399623784e3097905061438141018e049a731c29514d124e614989389cc3135c2a54e5f852a2a5a72ec43312f1396e1638286840b073c10281cc9563102c20a8ab08ca70f242c041a78ca6069a72cc3c90202208272bc3910abd395614a8e53851e1cc2728c313095913de323865d09ed393e18e84c69c9b2a641478a1693870a544e14e4b91020a4c4304e49852a29d253cc29514f124ee149893a9c8f0a3c50a4e4596520a545324e43852a2012720cb77052a2a3a71fc295151538f626a8b6c9c770a4450449bf852226fa562c29310710886207840312b905e60bc822103e526be2cc85c892af103c208840315891a0634085ae9283255c4a08293135d270e14889c29c731b7438382930db13896207841112d10fc6497829312d10bb61f882ec8463084c1184cef883633ba56fc39915bd18f619c863c9c47388c7124df98b0e37e256ec4cd15b938be2658da288c304fc230406d814e01b2707c4ab053d1eee28787ba9a7305147174d0f8832383a673c4fd1a1d1e5e1108ce68c0310cc21e87968beb00ac0d145dd872e089405245db8306080a25bc5791a0903de12b8284817b139c6f44085858228da041c5a9051202062be84c2809311c42878498804b09f405e8025009234e404280810bba03da024c0250bea12dc30085db01ee020c024416d8afe0a2201dc16d007538de01780f09c4310d422184411139383626c84d309ba2df256fc3331965194e56f8652834f2b7c5ec81a717b52b7e7108e0c95b3132c26c84d715bd2b5e56d8ad915ad38d624686250a9538ce23d80209c630b846764d0d82f23432717c0cd025538b6288847d06be140a715ce2b14ca101c5494e2b8806102c5374e29805a01ea61dc057017e04cc0004b9980822e6419683331875389e37783130df932ce659833f068a3302659ccaf069632ca705c497173b15ec1ed4b99808200fc5cc8327173918f61988e0a8bef18f42fb4cd583ba335219ac33506822f12712ce2519620d346594e2586860d146614e23865a0ce419b8cba9c430cdc1998339198d33be2d58cee9c3f2f441948bca9c2f14642dd4cbf8b4a32fa706ce0d06920d2c6614e0d997a0d346604e0b86562f1a6cbc46f093131d62bd857507f50d461a8862b0d0d13162348486898313142ba84c0892b004c00184949033147c03c83809023004c00185170a2a0c323e8c5a11b2d18de2d18e0c8b63060c24645539c1638742648cf30802154c27384ed09d616c470a842708421ef41cf87b30f921fdc3fd83bb05f211a41f484870c8a18da3dec01300060c3c022804300821ef440888190fa20be41898c3704fa31d270ace150e4116c66798421084e387427584e71c16) (q (ReplayFast.packedGroup 6 0x183c26684d714d229b45ee82c9136d183e2d78ce51ba1153e21a8b54891734847b6854e879f11ac1dd86590c86183c24583cf04d53de64918435122d153e699854e9ec726bc7ef84588a9f153c7b18d1f1fce3bd421a8f789fcf3f9c4bc47d9886a1f627f3c9e9051e2992323c2490b2e191a315c62b0c953eae0c082729ec310cc5af4f5b88763c6a78cc43308762452723c0e1084e0f622dccdd10c1619322a7c58307de153c2dd85170b72345415d81211a2e3db47ad85230b6a3f8c7238f0d88763eaa723ce471ce710ec7f34e4791d60e7c26c85490cce10ec78c86450306374458d48eb887610cc55945b98a9e160c2dd85171ec60fbc68f88eb1ce616e47238a968b7316e4219828f140939ce1f785831ec6153c2dd8d1f11d639cc786828f1e893c362198a809ce716e47398433051e23ca739c183045e10cc739839f09b23c342a645b9887610cc54289bb14c611ac1248d1d01c2109c2dc8a7107b2190c2cb83b90cb123ae28b88eb08662652475cf4b1fc23d8421988ea9ec33c1c21d843312ee257c4c9839f1ec216e2786c6670c8a37447864fe388763f8a7f3c433162d3f962198b189fc710cc4bb4fe1886625327efcd17072e26ba7abc39105e20d9a2a7c3ef1eae0aec7b68ae30b0610642dd854f0a413d6e15d8d8a9eaf10cc21e8f631eb63d5c52a4fdd83063f6e2678da29eb710cc21e8d1f12d939ce14789cc8b73109c7ad8e730b713f666b783249faf10244ad46218ba61882507c293141d362e6c585cb03da05cc1c645cb814608942e54fd582423f4e1cb84589fa316842e34fcf83320e3274bc3c71d2d3f361288d9e86c70e3c1b14fcb8332126a7e4c3c70b013f1e4bc843513193f1601681309f8708bc2a54f6385923d8a332c64f0cc93f062208afc87df0fbc35d8ae29ef33de453f4fbf887610f44b54fbd9f7e3ef268ac2bb1a293efe21d843d15d93ef6594844115fd3eee29185c49de711bc24d4e578a2a395a72ec515093d2b8e7798ae2962b3bec72e40ad826202b403f4ae58012007c18542b99b4a34342d282b895c72b9421e843315c52b96572843716293ee6552843d15693ede274819b093d27b62c8858d13d93ed623a818b09393ec6508840f13ad3b7e7d88a649c4b38944b489a1081e2602712cfb51c4a3b7a7dac961082625e27d8c41514853e9e4f48413139d371621d8ac3886a29fa558c05d00c6022404b8dc492af2b0c4ab8ab11f4d3eae2198b1c9ddb3bb41534ac39f622b0c7d54fb388662c7a7d8cb0f1652103455a4ac3880e104c5614faf863a13027d6c041007e04627d5cad5080a2d327d4c2910e413e9e5898409157d3d7607084271eba0f627c1c6f90dee3e0a7d2c0e11b77055c6dd81309f47102c4ae4f6d8b320aec7c48d17072e11640498f6c9f430e3c1c88ec29f3f11b429284f29f3b39e44d043ef87de3e6e1288f9981da09c21f7c6bb07de3e3a7cbc43312bd3e3e7c7896e9f2b13744b24f9192c213744cf4f8f887a10cc4b64f7185520aac0308eec8927017c03082aa87df124c1f7830102b23d02249c3ef0b0a3dc42dd84931c393e0e776802102463d327b8c3ef06020a547ac4f518122116279fc43312493bb612e825f00413a3e02f805d02610fbe68e8f91088e3cfc2cc855307de3e0c67b83db01d6036c04b838f072605dc74782f287df1aec7c883ef1dda3e3c15d8f709e7f3cfc7a1412f857604bc68ac2ab055201842bc8d149e7f1aec7c883ef1dda3e3c15d8f3f052a0a3c7a84f919f223d0a25bc4b71f113e4e1cf8cd69f230fbc77685771f121aec7b8cf3f1eaf0a3c7464f51940e10dc4f14e8d887a10cc4ee45cd9d1a0dfa1f7c58504ae0b242d28f67054e04841f781ed1eae36e21f7c2c904ae0a9c7a880a3044a17347c7845907de0f5a776ceed1e853db60a28f6c9ddb3bb47c782bb1eae3dc2776cf430aee3e247768f719ee23d6c74c4f8f87823e3a68ac2bb1a2a0aac7c5c2250b8d27de2c7859113ed3dc668e8f711e853d4612b82c90b4a3d441464f719f163d5c7c782bb1ee13e3e2bf85770552051422c83970b8d3e3605184589eaf15fc2bb82c91ead3e2e7a185771f123dc4776c2c91dd93e2615d85c89f0f15fc2bb82c9050d3e1621e8b0a9f07161412e84750b013e062648de89eff16a40d9846f09c612fa7bec29114093dee2d48d469ef30a3c4fe42b9857203da747c57b08ea11cc74783da9eef167c21385b69eeb0f0420c83d69ee73a647b8c291052a26f27b7c4c3097e0e561ca831c9edb027c0a58d149ed727f421b89de9ed3095c7ab4f5b884e3d6a763c2b91b4a16ac7634f6784ae0b241544f6584ae0b242d28f569ec7095c2cf8f56963710ec2198b1a9ec3189466b4f5f89d638727aec5771a61181e303867e933b26744c94f03887e3c0a7adc0e107b939b672084331cd93d667ac843708662bfa7accb5d087a2be27abcec7054d3d562d4847b0b013aae5b0843316e13a667558a9295133a6454448d39ea62d7421c88d29ea710cc21f88c892df25bc21b898c9ea334341534f398af615dc79c4f4f886626421c0c07706060e027a6c2ad0552088c0f64f4b931e10cc4cc4315862a3d2614989ca908f3d24423843913193d26219843f10893d1e1488f45941210cc4ff4f4381c20f6a7a0cf3f14ae10dc53f4f3f886610f452a4f3d99ca) (ReplayFast.packedGroup 6 0x109c1874d0f89da027404583b50f06139c3fd84eb0026000c5cc8313061e343c3e4502b8a3208f42ae50298e4216a45eb4fb79b3e3bfe3d98e6f88861ac26f0cd210f9110762ce841c8a6313942984da98a2a3eda455ceff11551f9627f8e6e8bdb146c3f245d18a3a36a2118c59f1bc1084e10985ed0ba208c2813c0271a4540962cc85c5045626ba2dbc1951b2d107620e85b6a04719142465021832209ba80fc5a10a86171a80ecdff0a5a2f7427086270ab90ae6018830a855702e46a240cb8b8e089415c82ab0196049a80dc181091940660b4900ca023056c80850178a2a13a424c5015884a0f6216cc22f05b110c62998430a02706441c6501190c610e4501500fa01a171c2e482dd016f087c05b500d858a0b0c052500b8a0a1e5c263500980ba018c1bf432b9c462f241958bdaa00f04041fd8ca507f13f5e7d98fd6a00b3d6c7f9500381f20a22298c2350a621582541ca8308662a32800c46f1ff93ffe0ee8c929ffb16a40d98f6e9ff33fe47f94ffb88e60bfc24b4ff99e820a4c7464c01980229542208a629fef07746814ff5886a11043cc4ff39ee639e27f8c515060e3eda7f5c57d0aea0a1a7dccfb9087611045544fc98b52130a653c051039d2a4e6538a929f630c1c7d84f15878a04aa789c0e11d1d36a623a818d0931322609c812a87630ec42b041238042048c7b8462f8b563f22069c0d30c5d316e1278da898b307740ff4a459e26101c2098a44980310d478a4bfd85fe0f0c1ed46538b4e194a5f8c05f00c20ab20fec0631fd507e60a582a883ef07dc6448c0103f6316a0fbc1f903ee07f45fe41f997e207e462c4faf91f610ec4804efd9dfa3eba7f7c1dd05353fb60a1812a9fd70b8c0104fe9844607ca177c2ef06c13f9e07683db1f4f15fc1384f0b884a0f72653cfa7082a3f9a652c393063d2ef65de8ca5065a329a195c32b179d35ae1c38d6b0ac10e8e1d18f0b163d3f9e4e489cf0822275a7efc5a91f66160232bc65709e5032614480c90b013f5e2d586529bbf377c24c40d981b200827eac25304aa00827d8c2ff1f613ece12c8fb28d1300b43444fb384b600827d8c0ed1be209cc12980209f3b16ac1e4825b0b0108861108fd712e938967128295081d3e66098814d02553b4607f8ed107ee0f1c18f4f8b81fe0a0a7c1c0df04e93db62bf828495273ec44f9440f9dbe2944537840f15253b7e76f841308222922202cb271696101456941498b860522061c0c3018a160273ac1571ce905260a482829e8f03fc1ff48e5852a2392728ce5114d93c4e521840d14c13bf62d384be9def056c097455188ca15442e24b8385c20c82542c4cf1705270e21a844113b9255621a8a84927f25541498295127d25564e189549dab10d44a64d7f9bfe2f742728ed5059635fa76acdff0a5a2f74228856105963b52778c43513293b961648a369ca30a544bf4e3b9cf609ba502c29314090ef61de83bb14e13456536829313e12a262268dfe937f10d44cb496f9df63c3a4b5c5251ca124ee15d8d648c43152c31082d892673bc44b546918d2210d478946919dee2c7a245cd3b1c5d0486166812105510fbe16585350b8d0ea634885c487470ef41df8b1285730b2c7c582a684bb0ea41d180a4825f04bc1f7825d09162dc415c825104ae38ec4cc425d9512095c128825d025e0fbc7a38f4a879f10ec533425f937e24ea12ec12f09160fbc755412f879e0ae42bc812f1a3a3452097c12f12663b92097c2b904a224cc12f83cf04ae09742bf8e79025e25bc1ed863b05f63e0a12fc48b12660ae42bf83cf100a202412f825d1dfa3d626c5c433140524ce6c58d1d12653da62e98f929b170ae42bc8d151b160ae412b82511eb710cc4a64d8b89160ae46c5857f04be09747ad4d15857634547c48fd50b8d3d6e2198f590fea1fc477ec63b00420bec7a142b982b20ae277acb7909b22b5215cc2b915123b962458f651ee53b1e2d385811c6711e471941ad88f606b42614ea59eaa008274fc985081a258215cc15905722a242458f991eca3e72741c2fb07b52a2621981591eca2a246cf894c951310cc0ac8f651b3e3a0c2458a889d07122c4cb4e7b8312065c01049bd937a297a696c5ab1a590ae61f783cf1b1639ec7e689991d060a4415c8a089d070f3c1f78e7b1b163f3471fce3f133139ee1f783cf1ce5391614a897a9b170f3c24583ef16e22b0e21d8b30879f0f3c4998e451cf62b0c6c58ec71d053a6669d8da29d0710d477e8ef4958724cc7e68e7b1c8a2b0c14a8ef49cf739141e789331cf6362c4bc8ec71dc9362e15d8d150242362a73dc9331c8a29947e68f6c9cef135c2dcc5b919993916499848b1df22ca2715ce99134124ce21d8932929b253414a8e76929b3a0c4a64a118a5a37fc2ae86270ab526f67528972936f2a244cb4933879e122c4de8fcd12663b1c7f182911eb524ce4db85a31ed224ca4dbc2c9126726dc1498e9f126526de4db8948937b122c7d94939886a27f21e7c1591f9a39ec2458e45137a0f3c14a8f6509163f3473d8e45137a24e41e7c48b16ee24ac5a689a103060f3c7b28a10879f09242cb83ce937b39145498901151e29cc4a781831c56163c30784cd09ae2a345488bdd059226f412483ce9edb0a544bc4e7b8876122c7e68f6d1f663d9414a8e7a9edb29bc530894911f629ac715858f0306)))) (q (q (ReplayFast.packedGroup 6 0x1bf44da829512611bf61498291128d1bde36c8fb31a591a9601981a28b37132435289110dce242c2d9859b121a133c48346e783323ae413746a589921a9448684cd09a2242c48781990a2a377a352c6e70d491bbe7ea802101aa09c2373c1991cae243c26e89068dc7132470046d988f20c6426146c78b4a093c69382c1020e0a1a352c90b09b6241a173c51503323cb4678849904e60b9c01880d500411a1e1c783608d0315fc2bc83f88cf7162462d462d81ce09d2306c57904dd180e26b82f9082612346728e668a5706cc1414385870a14ac28145ef875619ea2f3c24109d215722f0c4e3093112a60cc8d6886b700cc0fe41e380823dc4063802082fb286c54f828f135901be09c805f0172183201ec2df070600f402d81330bde179c31686030bc20d6c0f1811d00dd013601b804c826f07bc0f5817d0a0500e609b803887c711c428243e18a52157213fc39f07c5020e04183e104fd020e041800f052a0a4425485c188661d622a5c5290a0912a660581590a950f9621d875087c70c4c61e827d18f10f86007855319e6109c21d87a908921eb2041c1250dd634cc00780831c7205641f041258876003a041c6ef001e0494383858f081604540218041051215cc37183e50e06020c343863f0dc6003c1f1839b1aa61b9a041c5af1a56132404186fc87cb1b8c37787070b1e003c2058e67073e1a1c31f83e387ca1172092ccf3084e04920e5c1a3039509fe00784330fe1045608a827f07be166438385a51ca50f7e2cc877284ff045413f82950526169436c427f8dba0a442d2870c822b003c1f1827f022a12a41ef45bd887610fc35243df8b4216941ef867f0c8a15b42dd82910e5216f4363843d0e26145c28d872d0e4a060c71745bd8a3e10f438944a98b4a003c20585bc87bf12a41ef45bd85221c62254cd2b05221c4213fc00f022a1bbc13f83e588921bca13fc5a50db20f8c0078115008a010c020827f07ca31f43408c1887cb04542d08e270dc509fe2d286d90b421bf4377840b0b16010437b84ab094e16bc33e827f04fa31142df8279186109fe2d086fd0952169436c858b0b7a0f9413f86588b7b17042de85a10dfa12ac2d286d90086010460f46f78b4a1b6402280411882170413e827918591a062e0867784f631ba2cec32d19710f8e007859902b23cc208ac00f0b3a04541f18d1d1e610f8e08a85ab07c6003c1488d1d0a9710fc34c43e3801e34741f0c43f0d2d0f7e1488728822b1674007811508761f0208ac115038f003c092c43b0dd5045600785ab05223822007c3df100a003c3e481150dee04942d58fa8824b0f7c4028125022a1bdc2bf804300820a247d44125801e1f240228041038d045600787c9008a010409281150afe071e1fd841b0ced04962bc81159b3a3eda007c1250dee04543fd9029024a1bdc021803f001e071c0e681990fee073c11681150ff60114260852307be20142c7827d05261d74120880309ae398463f866907c21a020e3c1250dee132408a87fb09c61fdc272880307be20143c1840d0b1e399c33f864507c61a142e980450086071c73843e388ce15f41888488838f010c01f85230a9608b40e3853703023744400412587be20145b283e30e4104565c987d90e420494021803f022a07325c9c12507be2014021803f099a1fdc5c986f7033207325c9c7d90e422d961ef829110091f6609283df100a026c0458043007e073c0e68c0b0eba1f641228191052a1bda3eccc0b008600fc09281cd039e000c008823b0fb2068c410c5a517ad1f661ef81991c861bda3d9c04300821ac62be85750511049609286b10ded0496092872109920f7c4028d69030206643fb8469091219243428783081a3aa2358c1250e420f7c40283e3852a302c3ae412d84961962092c12507be201414886f71f062e4c13a4125899204560c0800f07be20142c7827d05221bdc0cc87f708d2122432186490c9e1a1425783e11d51020e02280430082020a007c3df100a010c020800f0dee0a4414a872116ca1d72007c00f0f6610041f183df100a163c04e808b022a349c390829304f21d7440b827504e21fdc0c085790afa0494264812d0ff613943c183b51006399c5cc82db8cfe0bd4811412d86261e0a092c3df100a01140218041007e073c26182db0ff61334619400f8f660f7c40287d905220a4c37b875d0132022c0228041001e000c08a8159181e35ec13a86b1024a064460a807b025a2f7a3ecc04107be201402187210506208469386f7052a1f62410c04300821c8414183df100a208414a86f701be2e4e0738efe90431c843ecc2c10eb91ece020803f02321f643d9882101be39ba410c3df100a003c00186f701e20a540ac875c8fb3010401f811907be201407380e10dee33d46058fa887c701040228043183200fc5c9809d01161e0c19c83330626307460d87fb09ca0ed21efc78307c60f7c6f046778fb21eca1f1c3e3008a010c020803f1726306419c8d0f18390f7e1f18553008a010c1f383df18f6109c7af87b30f060114021801300061fdc1878e0287c7154c2238045008601045cd8c370e42167c70082890992139c275857f048e1fec3fb8783104211a43e4859306260f8c33b8655095a148c7614c3784fa2e6e70e809d01160114020803f0026000c27684eb1a1e1e0c1da8c3d17360cfc1a48c37187e) (q (ReplayFast.packedGroup 6 0x17c2648829010e1b5c122822f021a208c265881516b2209c2a28525195a32ac6458c5118061fe41c182df03ba075c0ed80a7004630ec3a48c2905020aba086c005002e16a40d98e050395021e7838829001a021c264851d032a365c08f40ab80ba01846e540879b8e2052026c383014e013201cc4c9067232ca000c0010992380401c403d815612942518c64807310bc0438bb3007a2d64264882710461b5c23681df0eee00e40fd874903ba043428a855d0a4613cc330860b0c3a08dc3858d0303920b5c0c08c58846f06640e441fb97e2000201cc1df0eee10bc0438bb30dae00f44118b59104e025c04a805d00c200e42a288290a4a08bc6458c03177e07ec0dd8c5c80730694217808717661b5c0ef877716b2209c01e882308da0004264851517e21d240ee855d0a4613cc2d2865d0cc2190430e8039037612642bd8793046e0ac42e1829b1e8e159c3eb8313096108de0dd84990afa198a01cc06100be2e7c5d68ba909460b5c01c41df810e00040dfc2c105b9043601e8823085e2d644138097012a01842a288290a4a02ae0558c9a810f00f4000842f16b2025c04a806100be13240438e011d6a090411b882710461d242a288290dae07742928bb5193606fc055c4a718d1021e01e8001085e2d64030805f09923804349882710461ddc08f85470a2a08ec36b83e7093215f42ba82ad0e9207740ef8087037e0434144408780ba014c030805f010e2e7c5c78bad09460e0c5da8d77176200e419880ab06da0adc15a83a087cf132421780011c0200f408f823b0dae208c5ac882700c206e40e08087053307745f8874883bf018c0308baf037e0f9a08fc4c91c0201a6411882909a61e4a01ec001085e132423781b31f91000621784c9000200f46ba846f1732025404482451cae06646f48dc2807b000421784c9007a35d40348b9517461b9c0064087975a129c5d240699b0e00366ba84c9001900f602e8061007a14740ca820e807b025400b81b716b2018426481c1007a1b9c6c38735104e1b5c3a48105172a35d40ee87770566308a01ec095011213246ba82450a2a12642ba85b31b85003670e8dc280030004264800d172a0aec70e8776801b000404a809305aa13241698d871c3a370439a4001885e2d64031805d00a6018402f8d75001a3c1c3498735104e1ddc63581050e920a641598ba117562e445e18bb7172e077c0ee81e101520e0c16f8133017e00f4043800106ae17e4034811e98d735d43bb8c670e692e8e3bb8735012a005c41181b717461d24633cd871b812e8e14c82b3094e2e9a14cc06100be2eb414c8ba2801b132470e8b59104e1cd404a800d00320014030801700be35d43bb8bb30dae319c0db81bb1cae20a47b8822f0e920acc0ee8c8298cf35d439a84c903921ddc0cc8dc0976701740308dd88ff331ac2538caa885f10bc3fc4b95812a024c75447f99e0e205404a809300c2017c71388230f2613644148bdd0b4214b4782857d055a3aa2040c579010117de3fc84330fc1112e7138822885f132470e88151c8639bc41143e780c6018464984a718cd00e613b806300c22ebc5d58bb507060a042e18b95176602fc09983e7085e112c2fb803897e3095c5f843d587aa0c3a759c1b3098615f41424ea99aea0b4a737ce6f036613026c3c06100be361a5e0c6d5104a07743a2429985322f02737c52d1cc3371c4144e539e0e390e40a8e27899e1e4a704c7a706ae1fd2701cf0710451d9e28d876684c3007c00e82609bc3146c24b4ddf83223e0a5cec301173a17b26b8c4db0b1e34ea6a3ca65087e21e23aec75d087e1a7269dcf3d1be9343e26d890c99eb3b6445a486d887e10ec457486b90da10e421a886a90db21b42218a2c90df21bc51c843f10d921be21c843310dd339679d843f087229fa5acc06100c635020c6c475031a17b2467cf03119e10e45ac4c7d8322082a63cc4c705d2140a421c83f088221022f1c8430872260a036c5e300d92ca621f8b2898df252421d894e98b73b5474e4c4586ba140a4c5c98b073e2572620cce51c5d30f614789d6986f10ec53940fd9aca19c46b8822b01fa0aaa618cd3b090d0dde4ad8295148501f61bb807c983f261414a8a7292f70a5437849338b0a161c2c4893312f530762188670983711546b64c1982b222aa2b8c5350ab903f62b6857101fa04fc1fc4c158ada15c4020804507f512de05b855a851b16a414642a1849607741504139827e04e425b4c0f8a6e141211cc239042116e60ee85b898170b046c04bdf849e351a5ebc2c91d652e6e158829a8d1f00243474b99832a2e4e28e849896cb0c041eb4a9f9fae008254dc52d09c2145480e855a944b0b046f9808505ba02de1cb80b69437168c22b85c883f305140fc49ad8b4214dc25f496b89a625aa4d4c90515360774512404d804601324a1c8f1128607744d4493182a60b0451b81630861243e1e085ab01fe0fea3c4c3c10f11243676284131e7916de28e85b69217149c2ec49078aee3db2025c0a7009520162a283970b91200e11281f2900313a402447fb836607223fbd00d0b911f6605c84648f93006418647ad8a1e16ea3c1cdb903d51cb66dc8cfe8e0f001c3834721803a001c288850f06191c4e02c805717cd1c1e00e830c8cef09f433b4703849e00bc13845e78a2a179a1f1c50f07c5178623785e08dfb) (ReplayFast.packedGroup 6 0x14b42d08037097900060f0800109aa04cc21b87a083f7047c0f0c00109aa019c01e81330992374c04384330ffd021e296808683b30f0479241a98dd20a543a7410584121bb201ec001007a136c03381d50265029e0768e8e807b000401e86fb014e0a543b140a7807a1bec0338001000a005c2648dd70482068c05387fb05a900f66ba813300021d8c0828d2900790416149872680cf019c16b40bf8e5e0a4c3b84067817e019c3df8435026502fe0338133000213740d4406780ce02fc3a6806702b2072c0f04067817e019c0e58b590266000426e81050e0a1dc40ec81590d79076602f81d91d6a0aba0f0cddb0d41041600084c909aa13742db881c817f0004033838309ba0a54382406783962d64099809501260224031805f1b0e34040738d75095209141698105017e07ec747818500ce166c364869506ae0acc08e8c52830b078436640bf96b2000441284dd017d019e031806103ba019c3d1872f06ae0acc6474133812a024c04482011b0e1cfc6ba875b02660dc40c287ef16b2340425487eb0d9e0914169810500cd04ce00082b70402066411b40f581be3a3a033c1dd00c60174029806100be08bc0338715190502fe5ac878c80cf07746438c4718422fd46418355026602fc03382b5056603d21b8c201030a146c0cc837087371b1414a86cc87070a5437240a78002029c3c384d5101d0dc600084c9030a1fbc6cb84d10fcd08de0008e57046d0dbe14a875e86db0db43da843d0f290db621d84410f390b7e16f840708221f2a16fc7ab08161ed216bc2d70002136c26e881285af00043c784d70f0d0b561488726855f0a44397420184020abc6e987dd06de00040e582b78fc2136c3c042af8dea00046ed86af02b20aba100c20100010abe14a875a853306cc7c542378fce13543c04209852a1d4a100c7ef09ba1e020fdc0011b0e1d1426e873a83b31b545e081d90f45072e28d81ca83c31a7c3b6875b0e9e1ce40efc1dd03b1076e02e80611b7d0766031805d00c2017c0358bfb17ce0d5c08e874283af075c2218445087e1e546e987b483af1aa4220843b0d46374c35a41d5886e10cc3bc8dd30f09072e1809008835310d43be418580021fbc26b87e0823f047c3ce84330f31047e21b843d0fb900360028017001904367fa87b1086e1e52053c00109b613343c540478fc200f621c86b8801b08ec0d14001807a029c3d380470fea00344048001012e018c00c8005021a1e4c18e839b0782106c40683d7061a2d644138357198a0d340898bd2821b022453e40a7808e029c0068587012e02246a983b4814f00f4031805d076e0df440a85171cc1021e2c285150ab615642ae404b812e006418e4047801a34d401ec0010032005400280171f022d42006c001012e0064264800d083a0c72006c00d1ba61e9c21b87f4806f025c00c852d0ce20c72006c00d0dae00dc0b086c300c201746e6851f088a1e9a011c5131aa90036000800d0562011a006c03702c21b0c03080231b4a1d24006805f010a0b0429b87f5104e04746244037801a008c01b88270eee20a404a808900c601845f88749009600f40068001012e0064264808680971fd40118bf10e9200040068037104e20a404b80190992012c043c793063a1364338881509722e62025c77710520254044806100be1b5c122822f03ba10b46234047812e00646b2831c807b1b5c122822f03ba321a01bc53700d1008e000809700320c7439a809501261fd46f687771aca319c169400d800200640028017002a2d42000c00d00021b8c1278d370046390c4114001806e3c1c04a800d0046005c0db8001008e13240e681991c8500de7018023899237a4250800d1b0e0004023805d00c213243a4803d0e6a00dc02590211aea1b5c5ca8777056601a441381dd00462fda034c06300c22d12011c023014e018c0308c8f03523232025c5790afa12f201bc4c90002011c006803d0e6a361c3a484a104c60254049806300ba018401b81f5186a0644680877705a608241078815056608ec289851f1052209c3d384d900d2012c0f08371191d01a6031805d1c123012025c0a70046012c2eb85fb030a317c0d48c60806f041439a8749006e0254044806300ba018402f8d750dae2e543bb82b30a5a20a4122822f189e320c64f8bff1942309c0ec81d507060b7c0538023187500f66c38749049e06cc81084c11f92073c0e686d70a46119c23b822d0302209c62c81dd0cae1812006c4c91e0e003401e877700d216a41608eb280d33c1c006803d0eee01a41608ee280d33c1c034403d801a000478380470992021c01e823b17662054225804d8366073a01ec00d0002011c0028017099200f42d481b31c0a068c0e6403d80023c1c36b80870a8e003403088231ca6120c5ac804d0396209c1168bf10e92077401e810d0aaa047c19c834b1929072e78388230dae00342418b59104e013411681b90532021c2a380011e0e1c2c006827700c2017c08680a70046047c1a6833918ae325c62582690be230440858c24823f008c26f804b0c3e177a086c46d00ba01841008bf90c0a128c32b404d80023c1c4118b59104e11b40438515001a1c2c2648bf10e9207742ae852309e6198430e8d03056e0ad416b806300ba014c0308c87190a2fd419c804c810f0b5400680011e0e00dc0238097012a0224031805d00c2))) (q (ReplayFast.packedGroup 6 0x1dc60c3819300411d6e0678e328e9f10f422288d08e8b351c221843b10fd1d0e75089708e0f1c1c1ed473f8dfa26f239ec29515211cee0ca8f2e8e3b292c4b1829515b50fb622a83ec8c5715f42bc857f1b7205e440184be869f18ac1a746cf888a22fa1cac41b063a0e4c19083951bf91abe06b8f26817302e436745e19a961aba198c5151db9021e270808681fb305407e40678662019a0ecc58703b10e1628683848b971c745ee445b813e172a157c56f0bc102ee05d82ae827b116c09e473988ee26b239ac41b121d1b662d386d88a9714342a5472f8a1e357a393c5a318351c4e286890a85970154389407d816201f2065c2cb01951c7e01f90268193096c064471d8fa228422e5c2c30b951c5628e8ea68b6709647aa402598260094617433785c20bac1ed4025804a31c2197c2e91c620df2194c94d136d00be0178d2282db15dc0b642018b66080419b832f06522f1a2d9c5b30e2a0d0c19d8bcc8e2b32bc1a48bc48b6716cc65845e18aea15f42f040db81d6036c719470b9bfe196c5ee470581ce13f2381c22d0732153237ac5191a5d1abe670812e847b40ac357823c8dcb1b944ce46ed836a05fa374c3bf07d11b9e212872a828316947b3825705920502372c99302b610e442646e38a3e34ba36ac2e919d11b3e1c583a08d9b107c1fb46c988d236522d9c5b319791b160c18da28d7b250435e89c5052a287a35ec28f05222a8a157c38b055d1ae623b847b03e51abe1c58ee301720e82354c4e9173112de25b856287ab00c41ea426b849609aa351c515093102de6f982c1016d1a7e15d80b71f110b5e28782d68d2b06047c146938816183a345c2f51ae119ee21d8b788cdf168422886638a82171205bc2dd016e171a330c36b187119766b7831c8cb7089c6ab465789ce3802311c5a10b91188634585c8818b031473f461f881a0c4c7738d2a89e7039c1ec857f07860f1473d8272853713cc30d829a8c3b093c33d8ea48c0b13d40cf84de8bf3030409345e19ade0c822efcff31c5515c64c5898487130e24706857109b613545bd45719c1a15c45c045bf94a2275c14789688ae3120c7068a84896312c426d8f3c8acf007c0f581f1044a38b2231c5290b8d0ece1e083c31ff908d611a857085b303ec12b8e5a847b146411e8562858b126c2be827285330c0c1ed42098e0635a209ec13d0ce2163c2c889f50b16171c2e284530f8e1f1422882cf0acd009e0178027023105461278d2c827b148c2f085df041214b42df813d053216444fe82c114fe0b1411789230da60542162c59113fa0b0453f82b10c410a6610485e10bbe14b42df813d05310ad628f82108533163c59f8591053227f20a8c295131904f62c8813d139a150c2a0813d056a11346b282d10efe1e040a842b5827a163c56041db8582359209ec5410a86163c2c8813d0fd61fa45a18a03089a35941688151814a107c3ec413d8a82150c2c8813d03b635940a8871f0e3a26ec162893b0fd9054620b844d1be61d6c3ac8a6302a2110c43e41db827a163c53885430b1e1f1c3e285410b2227d46f984530fa504f62a08543027a076c6b285f883b7163c2c881db13ea0b2451a41db8b86076c20f846483b70ac429185910aca0e642a486670cde196c31184f303a60b6429183990a92199c322841703b60b24166871f0e3a23cc4f380a5056a37dc058820d0a3a27fa0edc9b10e7a1cfc16882aa827b14b42a085430a46163c2c8858b0aca04f41cc85490cce196c27981dd0c3a170c3028463017236c41d083b3052a1b3c28f81db0de918164fa87c50f8e0b44302461d8b92359422987c50f8e181612e815115de111445b413d827a11342e185f98b22163c4fa858b052a2f7c4c1413d8a82150c2c585c908ca04f40b2858f083e1f143e380a48bb3318c08642098bc2163c2c687e716ae1f8c5a08d65045617642a280910716107c10445d98b1a1644500858f16823594168841716321f8c3f385d91839177e2c7858d0b2200042fc85bf0a5a14d429985de8bf3163426e8acb158e162c26484d70bf2381c3ef45f98a82150c26e80010b1e17e22fdc441156517e60a88ac1082e2acc2f8c443111d17862c7858d0b2214dc29f853d0fce177e5008b570fc62d0420b8d6516320b4405285d98886057c46145d788822bda2dfc65f16b516de2c28d988b67080419f8bce8b3707542b3c16501490d56021835485cf13a4173455987822d9227ec41b1019137e28e849c89730bd480d44b189b612320cec19d01de09ca253cf31001d129667a84431651128e0108cd91d051286288851f025d112e77c8f10885f02c403d442d80ee0c0c1bf441d8afa15d414243e78a3a06542f043a18456359a1c4cad715ba2b6457043718a2217621aac171046d0b8e205841114c10b5e238849c856b02ec15a42818b860a1a063c25b018e0a0415442d58b7e13f42c042b784b23ce47aa42b5843e3512151c2a31b590abe2aa83b4855b36e40f942439ade0c7a11bc6791b55082667d846483a302942188d6d0712157a05ac2430ac602d40e8420184022f241998cb484030c9c1968bd483f7146411d8c7c8207040c0f0c5ab07f107562288d6c81e300c4078400d801a083a099c2ad02860a9a033c333064e2f2a01ec00b061e0b8c1be403788861114574400180ce04cc0ea8067007a13240fd800108de) (q (ReplayFast.packedGroup 6 0x5aa012c0430082004c40f84e509c60f54135802481a3010c02080d1185508161288d1b1b3e085208ac821008900fe0228821022a0114020803f0232056c0738011040a027410ac6bf08861f02102c2930d32071e2218716822b0114020803f1c25011604e80450086010471c816d038e081410a8083022a0fea10ac15b0d2e10e43794205813a38e40088295040a056c35f84390fe1071e04e8e39008a085413c80830e6a071a13cc4250dd610d437942158022027414a8205084a1f0421a87f0840b02740088295008a020c39a844a813b027470882788403011402180410401034613e8c6c813b387467984ed09d6139c06887290e221c9404e808b008a004c0018421084e10a438c830f0e2e0ed470a8de481a3387427384eb09da33cc06882050842109c3de420599e6387427684eb09ce034404e808b008a010c02082051016108421487cd001e0ed413f420599e610a46798e1d09ce0344264800f0aa60e7c2238ec30a4610ec2a486690c82108421387a90f72165c72a42018cee30b208ec043008200fc5d3827d172d034621384290ef5004608e8e1d023a0804008808b0136010c01f81cf048a06543b08181040a1b7402287731d1203443d98fc90ec9047610286dd0e96010c02084c9042a1dcc744828302da0ac413d829b0eaa163c20685af0cfe185c65f8737053a1d6408e869d0dce15aa14dc041008605b4022844d1a9d09ee10286dd1d12011400780830e6a0f9210ac2051bc6085213cc231042b34840414205840a06643b08181042a3eb413c85c1001d09e63a580110ede107c21484250eaa1dcc3a8858f0c0509ae04e808b11fd085607380df042908167c1862d04290346008876f0dba010401f8e2f0c9a192414886110d0a1c34735840102320344135871e8403010c01f81cc807b010c02087bf18e50046102870d07be08043b285ad1d121b742aa8737049a026404d82d3007a010c02080110b8e118c291876b03e611b40fd86cb03ba0a6c13d8279182d15561288d1b1b3e08563a884430d3908161008765007a1d2c1ef8043008200fc144828302da1ecc123857304ae08542e285550ed614342a5872d040a08ec2ab855e8aab011423685550e6a1d642b5c4350ea115562238755081a15542b542158086010401e82890506091c0b683df04021d942c6874b09aa011429185290b861dac1ff846d0eaa0c4c10a8555877e1d62100c03d008a010c100870d0f6614b42634201807a1d2c1ef8045008600fc2c884e5098607340e784c11c0a11dc0c085550ec21dac0d384db0802183a01ec74b07be16b404e8043007e004c2bc85750b1600f43b285a90b4e3a243aa86dd081a139469b8efd039a1d84293818109b6183c3b5403d807a0802230c0990116367c0b54201822a15e46cf875c807b15e43a583df0b5a022c022803f0006243c3aa85ab1d121b74810841f1b3e3eb46d8807b01ce118410081a7102213a401e490f8b4a1d2c18983df081a15e42d6804500861c3474486dd1b3e1a74491890f18f5248e1ef874b06261034022804104fa30fc487c42508861d421efc77307be3ada485c5250a911c7e65f87368d6f11a42658486894f00c47e242db90aa08a6148883c836f06c47d681670836020a0d8c5871b3a09d44858d751a4e15fc2bc857d04aa06042008425084e106c0d88e7b0e3e0e540ac800f094e010c0db84d70b5e0b6c11444d78b1e164438c42db8cfe191479a848c845310fc35b41b78992073c2618241071106c64858427084a36742bf8d2704523a0c0ac82db099206dc0d8890f0e9e135c450490f9216109c2128d9d0afe3a0c1d841b19b3a004c485857d0af235d4120816302a6045c0e781b1066e337405242db9b3a15fc74181591216109c2128f211b3a15fc74181591216106c69382db0b1e16444ed844510b50b6e13a81971b3a15fc74181590026242c2128401030235d411488a10b5e0b6c3f141b789920e240db8241022e073a2cec06717b21674660490b81ce36742bf83d88f07140c28482250f05019e56f806717a10ec60ac8f208453094c6ce421b8a360c0470541b7836e023c051822904360ec2479c2d1143522fe1648462916f052c6fe48a5886e227a43fc66f12ad21362c38957171920763058c58901f2de47348b26901b0c3c18587ff8a36365a3fcc43b1fc91fbe5bc843316d51fb6566843315a91fae401820c8fd3015402d8bea8fcf0e3c177462f8b560fec63a857f0c5d1f863f088b28fc733641ed462f8c5e2a7a3adc129019d1a4e1df8a628cc3163c34943738af61d6a1b5c36b0cc22f841b98c428fc338842228aea88cb172405c846481e338dc078849c8fbf167c69847dd89d638023ecca4f15c21f4e14a89668fa3064413a47cb8f2e19ac142474f8e9e229421f8afc8bbb01842ee47c985760a9a3e2ce6b1b063e7a3bfc77f19f11efe13e8c328f6b1114220888c8f633ac42218eee8f43406416e40af874e158c1be80af0f411eae2bf83c3078a39ec3a047a38af215f425f47a186fa38a41bc4799859e407a32ec65d098d1e565b2857b0bd91e3e20483bf089215aa18fc5a305c20fb418f478d88722b1a3c5c3c109fa106c39a86af05c20f5a3c3c4e50b951e167d9802108fe37e2227c0050f9101f60ca823b1cba0cc403e82108207113c081477f994a31d23bccee91071) (ReplayFast.packedGroup 6 0x29229acdb903e10aa612b81450551026e294850d0136118a27bc2910dd5129e14889648453077427b4201887e224a08ec535146d026e100809a8133047469984a70d4216fc1148439159a10e404c4229845222622dfc5bf03620472350c5bf094e1a8421c87170f020812350c6a10e611cde2d081b68e63081442a41b181ce06c2392c8050b8d1c66449843915911c360b186be8b7f1c3425385be8e1b1c3467984a70e320474253870d052a1c94149872901ce0f6421c8717078a0f0c3c0856b0ff91ca621c895e8e4b1a84279883c8e331c6444c446588ca1712386c70d094e1c9421f878c8e4b2244219888e8e3f039c693471988722b3238bc85508722732388c711088a10fc55447138e2e1c4c68b471782963e3416947138b32170c402809f1ec51c46448843d111516fe43a8439148d0fc61f885be830f061c3f5470d884a0472381c3d9078a3e62331c4530b9111562d184550cc50c361ec83dd078a0f0c644830c894f056425341b78cde06da090c257059204847b144a7823a34cc0ad870d094e056c3f6815b0e06346c08e4703852a1bba36ec7031031129e08e8f5d094d0ce62cc8ec3204a0ce431044a7823a1b743a68793014e0e0a186c4a706190fc61f889b30522251231dc63b09451b7636e815b0dde1fb414a870d949210cc52346f788662b32379ca41087a2922377cf9712c11bae4b0843d12b10ffe0a383fe8dbb04740768fe704e2094c12a8ddf01da3e0c0cb84a30dba023403f8f988dbb03b4251812b1f490ece2bd83b28cbb15ec2bf865c867302842a242ef87760e1208ec2ef067204722e0cdff08a61702365c7b51549000e00187e28bbb000c2ee462f800618ba35fc003201d0dce001837288cb000c23246af80061e2a34fc0030f0900be001802e8d3b000c3d5469980061dc234bc0030d5d036e00180da8173000c05c467780061a7a25bc003096d08f6001823c8cd3000c76444f3800613ca302c0030c090b9e00182e6818b000c0624641800638ca31bc0031d8d189e00186f68c3b000c30e459b8006166a11bc003046d0d6e001835a8743000c1d044a38006128a0e8c00303a118960018fde89eb000c27a4611800624c2301c0030fed17ee0018a9a8be3000c77645ef80063072155c003055501be001806e8bd3000c3774431800610c2091c003024517960018e7483fb000c0fe45c1800635fa2dec0031fa915ce0018fb084bb000c12e456f80063eca2b5c0031cf5155e00187668aab000c6d745538006350a2a5c0030bd113b6001862689d7000c67540a580060292010c0030041139e0018cd887e30a541f843fd8a32172a15ac0031aca19c416681650861079600182510b461c9c6b283ef059a05946d9411d85de290c0f28ab507fa047415a858309cd0ad655f82b51f9a04720f2c2ef03ca378c08e82ef14862afc7e682b489cf17847dc43d588fa3a5a177c2ef02b60f5226bcce11a963bda24ac7d3149d122e221889288c3110c220888a822b34a408a43a9800616941d444298b12366a1fec43f11190fee0c08dd0870b11a42c9848a856710ec56a429b88762b4a10ac2151481047614d811d0bca0aca14dc11d05660a6c1c28abf00061df428b87cf12b60a4449889c8870b0f5414d816105df10d421d8ac685370474159851705362afc1778a4283cb223421c8ab2815733842b6823b002237bc0b980ab03e6200c11185c68157000c670823b015637bc2b7856d0a2e14a4231838503ca157c2f785c485370acc08e803d086a0a6a1f2c47720150a6e566829b148d0f8608a8a4a865b144460742b385660cb455984331bc62ad2196c32d05650f7e2c18ce087ab10d42f8432d886a10ec6f18ac684f709ec6e842b385660cb419ccab3086610e455a8161111902de00180b6865b0acc21a843b08862b1c0b0888e856704741598ab3144e2af455b8abf148610e4446832d15760ce448481dd052a39dc34a895a8673147c177432d8a220bbe3e782b5852a256a159c435159a291c14989cd0886223c14a8d2912bd083e28f8079041d0a6e14a895e84ff0a544b2427d886a2b2213dc81d0c990806111813704021cb204dcd5d0136152a13cc4770e260ff4782426b8522256a11fc0030b4a28dc31385c4842b0a544ac420580062892100c57705de1f9c6b041c78a7a3b0a0dbc003201e08fc3d0412588ee14dc285411d823a2a9c21a8aa4823b10dc2fd4115852a258a06cc0031a99034606a809d800638ea04dc47d0d0d0266148895e811714341f040838a6e37f2022c2fb07ad010e00180e901b100fe236896a804b1894717400f8a221f3a001c025001e00fc021800f0106000c13a8199036d010e007803f001e039c041400f8006056401285bd001d00fe20d8636802703b40098740807b145c3e7402582ce000a009c57f07b5004603c82b48007000c0088025052604540228711007a1c9417a82f900261c5a001c011022a0094149800300261c5c01f84430d3100fe0ad8124802700fc022809901161094230857f1e8605aa001c011004a0a4c08a8045007e1004388803d0e4a0264045801300060c3c212841b02d6135c7c18041830212c201ec1991f061a6431681c6804b004404e8115007e011404d809901161cc43c8820505a61d1c1598201023a0ce41968333007a034401283130faa106c20f84951f06))))) (q (q (q (ReplayFast.packedGroup 6 0x3cb423885850b4a032412d8581018603e43aa828703763e1c67f811907c614f43b3842a8193143c238858504ad00be08a84a9005d02e678c8f78805f04540178149019206e40648115029216942648725017206bc14541b985821fda0a4c1530b4a0004264811d03aa0eb405240b98b4a1c942e381af043e073a05bc2fd1bc100be06481150b5a00a4215802f1006169400080b704c500be2d280010992145401780b50336052427a80f90eaa3fac0dc80b8829302d40cd8515005e14cc2648f2d0b4a16142188731063e0d6c16881490b9110c612d87be86b714cc00084c9086219a4653431f837219b418440b58a2a00bc299811d0b4a000426486a3016a15f4052828185a217fa064c115095204547bf85430a8200040648153047f059405240c9800204542fd84c90b4a06cc702823f08de161406487f105c2378405b8281052a3efc7c842818de613741ad423f822a13242d281b300523bcc100c46f1c0a0b847b7402f800213242ad823f0ab900a608a80290b4a33bc1e085850002132423785b31f3a00ba080c77d1dc22102014c2010052045408084a91005080608a81010a2a23cc10085ef09323e3a080c62519de18940808281089a0c7c36645ef8002132439385ef075b19a41d683088d9b03fc36643c987921e42140c2810c4a1f8a2abc51b0aad0a061008ae2820304542d28001016e1894080826384c60a543ea84d109ba2932080c5a50002132428a88f30e4e386c6d486690afa11cc27a855d1ad604041408e58823b0b3c08e46258b4a04542c28001099211bc7ce8029078216cc017c6251de600bc0d986d88c4b0bfc312480d86023782014c1150b0a11bc7ce8001099206cc36c87f11de6203401481cc9007200c2688f94858b0664162480f878a1fc2405c445160d126e00084c9093615ec23984750d2e0f6a401c9ab09aa259a1adc35b164e10f4575435b88763f0212bc7f106b608dc17282570f051f8e3f184d109ba2b4421d8ab88fef1f5426884dd04fd1f8e3f184d511d62b4a3eccd9302291f562d687d909aa1f523f8c19b031600823f6c10902d90b1600084c909360b143f5c47308ea03723f1cb3508762dca3eaca9d135500be2c28001005d1c4638884dd0e9d189623783070c491f4e20a880e8f9b139c3e0c6972029127e0038307093e13247fd85850002125c2bd8575005d00de23084d5006d179e12085e71dc602e605c8308857f0afc07d42e385c629cc2038a648f7f03e414481bb0186046224cc4c91e5a0004127819919e21264139847301ba0ae23c8c5ab200d1dfe14a8f1e87a70f4c2c0449f8002132424f8499060e13d2398c00109921cc23a8c5850002132427a82371c351cc601084f505fa386a2abc0010992127c17e85568cc7239447c455988361562245c4730efd0e961d583a50149054e2d282d10cc504563a8848b022a054c3c8800109e6158c2d6873109aa1c723a8c79102a6045424584db099a0004279827f84fe2932276c4411145122e276848b0ea234a43e0475189161e440a984ed0ea1122e27687bf09aa122a3e0c4d502a60f823dfc79109da23542218b2a8ac72a5426a8a4a89db136c3c884cd0ac613b469489648ac7136c3c884cd1572110c44a44ed89b61e440a984cd052a293213ec4db1c7908d614a89428403132428b8235000223cc3938669014a0eac2b1411589da1f043df827d09aa13b408a827d09aa13b410047c184fa135456747bf84fa13542768153149509f6276879102a609f438f874684fb13b43c8827c8ed70a544c444ed8f22133426d8ad109b613343c88153149a0a544b28d29087e22520a9c16702a50af658b8439115d09f63b58b6c82a71efc13e84c90482056477184ed057a054c000838b02c60292276c4ed0ac51efe13e84c910360564276c51709d91ef62208b20826f04dc28346258b0e139c312410f821e0a2207dc0fb05051ee616780a489db228426d871081df13b42ad40dd81de03723dac7b307b20f5c17d86968f670f0c273869706060f723d5c47b0f55036e2bd80db07b11eae2bd84790d2e0f623d4c435087628e23d0c5171d9512de00084c9096d1e4613e87a10f2112de28b83a7096e3b32017c02f07b51e860d984c91a5a14b43d1479184fa06cc2d484c90f1b14b46ff878b897e130423c8d128f0b258426d89988c77038431d4781951610fc440477d88863b4a3bdcdf3072e021213ec27d0ee7136c04c473d8e7a267a3b8caf114f51d9e0b283a08e33113423240dd81ba008213ec71904fa235c21c8b5e8e33137413e87188c3b16a40d987550b12082430e4759888610d4460475584b6400a13ec27d0eb11d4654a8d290e6109f63a8827d0eaa058454b475584fa34a43aa46e79cbe269213ec4dd0ea209f42648ab707661b9a13ec4dd04f91d463a887671ec11dbe2a1854101491dae21d8b2a8ecf13742198ac88ecb10f421d8ae68ec339244c3475d9d7621223acc5ad07111d5614a89a48ea32b3c26e8b6e8e9721b422188ca8e8f2a54398c295134518de3988854818b35ec128826f0312065c2c480c501aa18da1e3c3c70c6d1d0621a895e88c3118436544a7894e274a398c445138d13ce21284f28e07271c21e89ce861b0c3403c870284d709ac4e4448b89162ada375c293081d1a862bf8d9e8b7f10d44e6453b8526291229cc5390a76) (q (ReplayFast.packedGroup 6 0x30022a1c0b90a863c040ee87a88a87150c0ee8a2d086628ba2f4cf1b087624e22f3ce731641150e58d8b24859b179c530427d84a20e3468385a1097a049c2a1827c83f30b340fc86228bcf110c43d45c9910a110c53543cd879a169e3498a6089a3169c26845b38b7a16ca2e0c69b087e1c8a2dfc99b087625f22d9c5e9003602720d0c5a30e19033e0738dd4802703b400983db0342033a2d3c4431c95166e43288df106a221c66a887081a303446bd456393f60a4c53d4561832e36da2adc29101b5155e2d086768a6710cc44f452f9086110c75f44118822101c4c244fd89fa234421c8b5a89fb102c21f88ba89ef13dc459843f164d13de21d844311a113b66b28d8d0ce1136e2c7859113f5115e22b8638879f0a4c1e78a8a89a31344518427d859a09f2268c9eb165a246466a8a66899b163427644bf8eca1ef457d414985b60a4c0a4418f831e3c8a253c4a7052239f2253c9c1052a24f224fc2911629126e22089b48933126c4ef844113d1010e24c81970312010a24dc43d08762762145c28b1d391266137827501d216f21fbc14b028e0fda021c5bd008609c20c7c29301b7063c21f80da85b73abc2218ebc854f1d141498227844e27a421f885884fb09441c68d89054d06de2228ac4831f215c21e885e829305244ec844510b10526221844110ad02d6436874b164100de05a8037031e16b41c4848f04fa134401b8499016a063c16d8aad0932063c05a85ad006e0e240db8441029109f605a8499006e12fc13e8037016a063c16dc5ad05b60e2224cc037016a063c2d68389091e137401b84d5016a236c0c785ad0712202c16dc1990932155a01bc037093508a6126822884fb111455540379e12129c05a803709aa136c0148a13160210f413e816105b50b162228f2a806f00dc0c7800109920b1428a8ffb093e16f40cc8f2d099913b62c7859113f1133606e8272858b00dc26a84db031e02d40148a1303620b1201bc4d5016a129c01b84ed1161129e28b87cf031d126612a8d3680fb146403e418f831e02d424c880312ca13344b180290b5a000426485e707e112660c78499005202d40c784a7099a0a440148f0913a1063e05a818f10061354014893d09b6268c00084c90526179c4a944bf912a134444b449b9e12026224cc0b5052200a44e984d113a9063e148818e85b7136c05a82c58526158a0c7c4d509ba136c05a802914263c2450c41499572134455e40cf831e139a05ac149016a02640db82c502b6033a162c0b50992052404c812909ee052406784c9016a00a404c812902b61c0a135c3c509d5033e05a8149013206dc05a84c9029200a404c8129019e0a4416d844512b1033e2648149016a00a404c81290c6d02d60a4802909ba02d413580cf000213cc2d686bc84d7059c067412988de2032067c0b502521374014835b02521324067814908de203405a8001093209ac0cc85730589126626e80b5025216b401486bc84d71374014826b05262974222888684d710f44f041b780020b1440b8d3705fe094c06e4129816a1324067814908de203426e81590e9d033e26d80b509ba00a450a81b7019d02d605a83e7016a09ac2648128807300e431e8bc5067a2f32248c41b0782011434b84fc88c3111421c89dc88631bf4222883a85db111437e417f852a214a05ac17f0169036e22289de816b10c40ad8431036e05240148001099204bc2d0852d1bfe1c2c25f878b098202d417680da886305241358431000213ca218c1b70052136c0dcc1b9063f218421f8a0884d700a426d825f036f05240d8815902ce136c0db8291109210fc3c241b789b600a4430843f02ce28220a4c14904d606647c1826b063e06dc0a484c90332365c28d86ca84d70c7c0db802904d506de0a4831f036e10c40cc8f8309ba13240cc8d970a361f82218c31f036e137401489f1052225fa18fc31f029206642188f83063d10c618f8149033210c40a484c91b2e146c230443188620c7c0a4848f83323e0a218c1b709ba0ff62218435118d0f4e0cc87fe875b16b43758a9286b7283c548431f863e1d0401482910b7d0c7e0db84dd00523bc421a8f7c851710ec2ef42638ef2214a12bc9b9052a24d2113c4431dd506de0a4817f800217ea0a4c0290132136c26e8149142a033c04c84dd09b6052459784dd09b61684000843b036e2dba0a4c1490132168401480010992172c2968bdd1bfe05fc28b878b044e095c38585c1025e136c45042578002132412081fb8a9615820e7c443110106e6149878082ff000426483fc8293026426e84db005200040a48a150b4e0a4c54b84550e19052600084c90b962a2428b8ae2825316240c8901303f618ac137411585222542067c293152d032632084be816b14bc18d84c08053000426481150b0a169401480b508e2143c3978ffb060e15bc2c08f2d09cd030e4a7843d128d02d608a80290002132405a80c90336062c27380c308e60bfc05b8d0b1e86109438840c38336062c27385a50b0a1fc42b780c2819300a42d281150b0a000424d830705fe15bc3ec851d091e160427381ab02fe0a1416487ca816b16942c28001099214547f880b51ff63cb42b7875109ce030e34b80f90b020a1c067849105a20b247a18128809304742d281530b3500be2c2849107a500a601481150b5a0004264802f08e2143c024872f1732) (ReplayFast.packedGroup 6 0x2652057c591018609ac18880af0a6206140cc838d148a019401b85af0d0a10c432a82cd07f6110c1738874898310d443e44319a021f448108cb701c616f417e82da833b022404a8244830b1094073819d07b22ff41ee857f078a0c040c284eb04e50ef60e5818d0f662d92185c29108610bb628d81cb06022d947da87b285cf221c01f8882815f0bb41358311015e066417384c1000a00646e9830a85db14cc057c31104d6030c148883b00fa02bc1764311818614ec18888810886299a188c0370b2214c429d83bd062219fc52285ae862311ac32285cf1ba2091c18843bd877a169a29dc5310a670eb413541859b0e0612298c2910186136e41d848b88722532183c46b18610b9e17381990afa405a135c0c319c9067e180848b094e09ac1ed419d9a02067c0ce8d7d17fa0c1c2de40c382b6030a1fdc4db1a2a1f145344115830213da061c591006e16b406182e30a6216bc33f8645022a0fec21d848f1d3914c601b85ad14ca29cc2ef83bb01be09c413a8065091e091c0c08a8d151611b474c43fb8b5a10ec74e8a6707f609d208ac0df052210ec4a440c3999e038401b85ad01861d7c2ef8fe7002609c468d87d103f236ec17a8a8b048e288c480811b1bea07746c8864281870a4401b859101c216bc33f86850c5204545fe80130dc2030c1808b9d101e3d0a08ac64501c200dc29884a70a660bd46fa8763022914ce7f38f5a822b045406e82708a630a44298853305ea3f9c7f04533806e37d453a811514b201946688a948a63290421b8a468a2f22e421c8b3e89fb0bfc18385bd04dd13de36e80108723214c22289b4815f145427480af0f4202dc1c8836689bf0e7c48544db9442077447d44d5873e2bea260c4e91cb911862308857086e2172009c1990025122e2f681cb0fd62e7218bc533113906766f8831709be15f40ce40dd8afe0372068c25101a101f6274807c858f11bc24542a9858e0aa2119c5a30e31004e11980a7002506c60cc81b08973147439d43ed8b460fb205bc473016d12c602b87e8894f0f0c74144578b56189a1e9c4d50c3d032e04f80ca86b710346b8417d894e05f20f1c49303c50c5e68086048587124c2f8403f8b2600fa094c4e302510ae621c896c84fb138c7794239887629aa119c0a70ae5052627183d280cb019449081488407107c6b2844d0cea051c340414980ca06443168ddf0292059c44d414980ca1b4c0c8862d1bbe052205fc51f00e608e203bc2330391019603284e308de06647e58d970a3612a4247862d0c1a09d415c801905c2399403b81630a821afa03bc4e31b2e146c0a4406580ee093c2d481b300ca1394696878c80ef019405f84e51aea090403b8ee2817f019427280bf1b0e09440688d9f08f2007412885890b4235bc13e40bf817e01920fdc57f078a0f0c2b5827283f31a747418042817f139429685a117ba37fc38588b70f1619d405f40778a5a37fc16181fa806b01dc01a40c59bfe168429684e50e161e2a05fc52d08ae2f74272870b172a0b4c26085cb011e14c428b8a7c80cb019436380651a52031405f865f013207e42a185c9088610e458e41f98366093c69680e70406109429d83dd104a204c097c40d0d1502fe69484f71a5237241014065817e35d439b80bf0362031427b8f830302037c0978d750ac216cc00e809900ca16b43e940bf818a00dc18b84db017e12c41ad85af0cfe191430b84b904a20e346cf81810a8607e404c44b99a2a110c0ad859a86b7158c68a40bf86b602fc279435b9a36136c01b84fd1d0a16bc33f86450c2e0d6c2cd8f8309723f9a1adc43f06b513f6073840107b21a8427e4317818a1c1468a8435062d158e20385628b9300dc459890d11bd07e601b81f8825f04bc27b4543965e110c46b44b186b610ec68a4317940a2a1a0fcc4b11ba20be459c40c58b1200dc04c85a1018a093c0d98285059e0b440fc83170cde34a43aa871f079a08fc00c83cb0b02119c6b481810a86122432486851cce163c09e84390d55150e3ac87b6879b103420988a908722c3218bc0c51a5222ac38f80c48407039c3fe81890412139c30e41f9818a093c0d98d2c818b16840628d750e6e06c42b081630b661afc23c8541062e131c25e81bd1f0622aa062c5a10b1203146c3825103f203446cf838d08f2341c66d858081b710cc21f88c0818b031406d8203075a0f340ad84d189a2110c21a885c89a3279c21c8858879b056c01b85910b5e19fc30b84d110d6093414985c90b5e19fc2358d3b079a173a1d6c0e71f4e4052101c099081a104c10183ac8a7713cc0ad86ab08721f1a1d6c71b09e62792101c53b05261d5c27940db818a026401b820301b60a9c4f781a11f060eb40c0843b0cc2279206dc0990a86039c01b8f450bfe036c67245ff81ce029c7c18fe70d3a010c0c082f51d0612c474689f681b7036c2ff862310de1704117827b030209cc2bf8e8301b9080e2a18625040518ae52c843d151518961498ce51e82181e053804305f63f9a2a1cf49199d1156430843913fd0eb64fb890d13d106864f5843b1411031606283ad1aea11540d040c59b0e03121d6c5a1075a359420f8b950e310eb638283ad04070a9c6cf80df1f0609540c08065806e150c7cc85e9017201942c882030c0e16ba311c82b087e23d206ec25301ba0a642de45ff941a10fc43145ef8526))) (q (ReplayFast.packedGroup 6 0xa412785ad0b121a142e981530b4a07e405380b11f86335c29183990ce228dc2e282cf08a23f6404c84ef1aa2019c02885d9014902c61fe80b0814f0f6c2218439122901060d880a700823e6c1f281d4814f06c401b85890082352c2dd81d501da3f9c05382710e420d22056cd9f015a3e0a020c041075a06c40f540438b4214dc23b8dfd1fa2063c3388453098e0b4c1748223024901060d880370266010406e804309320a4c208404381ea010a0c7c5370b42020c32d85c681bb06c41538041836200dc099804101da36147f380a704e200cc1db4041836200dc099818f008214dc034837103b238b406e4041831e06c401b851101ce1c140fd84a701322ac4266831505ea03740dc804104e5063e0d8818e862b16b40d8831487cb06c4007803686e314442d0853706e20ba41f2409b8a52026c2e243db905e10d441841338b1204cc7cd83da87df11f42d085371ade39c40de84bc87b7352c57141338b12346c1f7409f9e9a17e404f81ed02650d261a4802d1f3107ee80481fb07b507ae0f581f887e328fc0ee892c84db35bc0bb8fd8815b065c0c8825504da02b41a5c34b1f3107562f781d4876f09b40c8834984aa3e641a480ad069701fc046812a86832c2421e8b74861711a42568da109110b5e0cc82d68087010c23e8567068109be10f824483d70a4c26840e3875a15841a58ddd01c616cc0c4847d03d5098e1318b1f087222d20fcc30b03f1038e13a826f01c615fc2bc857d076d07ae2888d6303d6140a1f7cd4b11350f3e36b81dd0e910f1e16b850f03fa1e0a1dbc589069614443c1438b887210fc57a434984a216f42b38348869b027c046824484af095c59843498afa0d042de434785be1f0c40484030fad0d16453843915f10d0e2bc857f02960ffa1a0c35f1ac50cd63228e2e863f0e7c22e42cd863e0b341a68341068e2f1a195c32b1c460cd4156433f91b210e45b0433d8ce20e2c276433b8ca60f1c0104333867e0ccc65141d988ee076218fc2cd063e0d0c19d8bd8863f2f2c1a48cb8859b0c7c166833d067e2f6a166cbd5068a331a0d8c15903610ad665d832b059a2f6a0d8c1b105690ea6470843916d10d2e031835f0b650c9e16b81fd1a8108963dd81eb844a07aa191c5050a0e018c06c431f997632d41a58bc8847b375c11e42ed86460bca166c33f19da331a15ecbdb1ab2303215ccbb9064e2eea15ac167115500e601c859c806700c40198274855b388c70f428b9b4e0c8c7614263888610d44644257888623620d8c1b10c59063622683a881632c7421c88b2805700ac5ce4091887a10dc367402b83960c0428d8bfd0b9a00ac001818d00f602440588367076d089e538843910f5086616684450571083e2188a55087221da106c20d108a10d4420420d888610e44bb41f990f210e453141e58eb20af20cfc439114904be466843916ad03f6008820f04320ab2067c58d0b1e29da057c5a5036637fc29684e50f1500de01b80af202202bc01b8d8b141900de057819f019e00dc057815b025e03f4230412f806e033c0ad8425015e16b41768263088a1cfa067c0af006e04bc067819f89a2056c01b40cf884a033c07383dd05ea056c22a871706b627d421c885a825f097c05785ad025e067c62d41d5938622b20cfc5ad1a3a067a097c037015e16b412b858f041a16b4097819f8916098a097c5ad084a3474070825707ba04bc1f84037815e16b40cf80370bd203f418081cb0342177c0cd818b087e139c7a18262839f217c21c89fc8343072c5ce85ed01ae039427a4037815e16b40f2803703f22a4a01bc1e5015e00dc0e7822703423e0c0c0860f0b1a075421d80651415073e0f2819f015e00dc38280e7039e129c303831f0b82183c06e8faa83f31c144e541e58b5a40120eac06513d9073e03284cc833f02bc7468f6a81fb072c073819e815f0a4c0e780af01fa07544aa8a6a839f02bc5478239015e2a3c0e7843f1109073e05780fd039e039c3b681f8839f02bc52d80fd039e07942208a6a83cb02bc0eac76d09e5073e21e8a8e81fb24fc057c293015e079438281d50516073c07e8745083e0fbc0328443110e20b4434888310ea077420987c481fb0a2c05781e50e0a03f43a241cf839e3f3c0f2428b839e123c0f241cf815e07943828591079e0ad420f83ef0516073a1f7c75304650ad61e780af056a07921e7c15b03ca3e0c0c080370b2202bc38285ad081e183c1e741d583aa24840f2430b8886130215ac7050e890a2e6878098822b0bd408a41e583ca090e14884da83cb056c0578d1d03c9083674e8d0f07e107962d6828a8157168c055872707de17920eac2930615003628c806100ba003207ec1d5012603f20eac5a3089a079431040fd8b4607545448d65089a107c15a80fd0d1a080c12183f6801b0034106430b86163002205c44105ee290a185c40b015e3474067830a8863111421b887c88170a4c7918293081602bc68e8ede88170a4c791840b091e10c2208c41114a610f45324431815e347474384118876110452b440b881618ac7918591006e1a54307440b8b5a3fe2057c293015d094e2be825504a6127417e83050041101e2f38e730a9d0fee5aa843911950c461888413081a25d2188c95d080e256a173c8e7087623b2166c83f086e2112135c3bf0b2906162088975081625e2061c84f0872) (q (ReplayFast.packedGroup 6 0x67a022c3c300890766293827882eb003c0ba41898b062132089c58f07a502ce72b84e3022606cc7bf81cd016609ba041c00f010606240ad81d59e820a547c741bf9df60a5460041999cc625f20cbc411052a2c520c8c77f1e450346667829501a10626041817b801e05461078295043105261648ea3146e0aa47e9414787160c5a09eca790dc904ce276844d0279033e2c7858d0ed6033a092c5ad1c49046616d82950a5d03ae07f841f0231036e17f83d6800f001c0758f988107020c06d82c10b52138c0d9827d1f160802041c1250106036c16085a5010a087c1208804824b06fc06d411389c61fea086c2590dd9042e2d4866b1a1a07c40f785eb0a6a05ec05182b7051a0fd432e40ed82f22e4c2e88fe9083903a607f841f058d036e06d80e902b200da074c10b01d21264076810b8a1e34ba076c00f093e03a604180db02c200da071c52907c5037e41c8439126d036e00780d588c20a4410c40d19d3e10547d1406d80da3562062ca45052a0c42041c50f1b2501a623b832d010601a201ec5530079020e04187e7024902f60468f50813f02641958387059a026204ec47718f101a623b85370e7212cc73840438a7e14f405240398a1a36f2019c435140d004e06d83fa801f003c00982511b0e162480980d11b3e0e346bd801f07de027a009c00f017a004a018c7c3086a1fd2009c031001e06cc0a880128063004c01881b10066367c68e8203089500ce01881eb006600c425287d10026003c0d88a890ce2359433a8b95028e0d340a1803904aa0d0c18c84b5097615ac0e44039801e16241398189032e00e2019c8170fa2004c018841711a6181c7f380690066075201cc3730675004e00780bd0062004c22580e70fa200e43038d9f1fce158412a834b1f4900e60ec801380260eb469481de8027056c01882630026003c4908371029206c4062803109e618b400086d70e921ddc40a8829104e06042dc40138062004c0c880e31b0a1a42009c1b1001e03140188589008600e42dd852100261a4201cc0310362003c02180ed09e61ec2007c00f1a4200e2007c039013a347c04e838d031209448108d7b001e027a056c4231a49027601c80ad01aa380404e810b0071035669380ad801e00e40d88ec1015a1c4c19c40ad9bc600e2020cbbd06660ae201ec25d06f900e601c82511b3e00e41289021001e00e412880d4807300c400780df015a078c01e81fd0b1201041278d27095203a422585a3067a13b404c84ef1aa20fb40898038808300c4056803d001e06c406f81fd0082112a06fc1e31bbe078c69481e301be00c405681e3007a003c0d881fd1d1e06641388275048e06040ad81e5021a19ec21d8b7505de2d32086ca99021a186c09941e594662cdc0f28a6e8333066428d825304e5003e00780ac83fb02b430381e283f7169414041eb81ce098a0f2c91d16622cf459d822f099609ea0f1c03104c600c41d688d283bf00c413141d98062234a056c0e31f9a02b20eac34b1b7506ee582843d16e102b605680e283730e7426a418f86260c2a0bbcb05088a2362085c59f049e0a240858d24827b0fb4366413396fe2e045be8f9f07e22dfa086ca1716fe28fc66a892c81c70434071889a821b038c0188de30f61038e1d68d3301c503de28485030a7e36d2076c8270d861d2436b87a703be1fd2071c0311e4102861a28445086e2322034c3c10e0d019e2678b7480cb17ac33585c6808313b46b2844d01421a32018c1b100621b4c37f8036806301042548041036200dc5ac82d700620bf418285b2806301040cc838d008206640d8803705ae2d6427e8041033206c401b82d715ca3424032827300620c9c0fe822480cb06c401b804103320b5c5728d0908e216242bf857900660f1a020c04100ce0194293850d00d21e1a06cc00501c502760de8d6880cf010401e80670e3e019c02085a5013a2b8c3e7844d083e154204ec0671a5202641e6806701b202740148181113603b42c7858d027a10d458840ed81da079207ac44d083e3b42071c019061e402206cc429008102766b48067808206c421480368083010438f80670082027403281b30b12093c2d68d2d08ee06cc2d485371ce235bc43f831c81ab0e346bd8189013d027602080670802169406a8d29049e02740d8858901b2005c00c8097090216041e584ed1b910366020820901b2007c2d940d98082019c20085a501aa082412780c1005216b42c480210cf235bc07a818f1a5a0a2414280d9028e119422880a509de0264028832a81ab093c06a813304e503062d282cf1a9102762c48041049e00a4033809d1b0e0e346bd8189032e16941648f6701ee0a1c060835503c635bc0c740d98b5a255a04ec0670802010412781b10b1234a41048d690312349c06a80d907aa02740bb8dc9089a3b4206cc04100ce08246b481891a4e0354694824f0b12036416f80e3021903662d2826d080200a4010823701b20bc40c7828519fe142c2e184651155063e20081bb037a0ab404c413381f21d540dd811880cf010438f806681eb35a40204067808234a403340ed8b5e183c33f86451b462d8c21a8b3281bb3c7421a85d680cf0104104824f0b12169403381b300ca14dc23b8069098e35bc2d940b1885e0de2033c067115601040148dfb0b5e04f421c84351161029e20f823280cf22ac0d880410412) (ReplayFast.packedGroup 6 0x99448288fd12021e3c339400d8046002c014808b001a37442448da30aca16bc34285d300da017c0818069150501b62d68e6d0dc90036011800b00520604036800d05ea12140678f430b5e0ee42bb857f0cfe1a1433e85cf0caa174c31a826503e2033c00580290906020404c806906260fac25780f3034a0a22040c0810ee1022e00580290c92191434286670b5e163c3b8808114e610cc5384081852a15c466b88e880db008c00580290302003406785af0cfe1a1432285d3098a09fc03489050306254a034c295133623c47c989aa801b03842c385a9001a06cc18187550946043402f8ef70215017e28880d48047003c011805e807b15a401e405f980206fc14a8f0e807b0a540c1826907a223ea011c00f0046002c2d6848302b601ac21281e507ae0f741e1869702e205cc0b6810900920f5c1e1857f007a13bc04f403d8b0e34bc034852080471c7c0ea400d836616a40708f4307ba15fc087400b801e302c0368023090606cc005823b0392064c01e800d08ad00f603680af001701b42d481b30eaa008c0148483001603fc03986d91f1634b43d18081063600f402f8061000a01740318089076a170c3c480ab06f606a406e836b18ee32442f98c54807b1a6406b400b8016056c036803d03f1002e03685a903661d5401180290b5a0864005851f00f22ac4045842b03123382045c5a907663d0c31d832f035901b6045815b00da33bc0fc406d8116056c067808b004607d4014848302a20da428f810100ba018c06c900906fa109417a8399022a02642068c0d0b5e01b41a8411592f61d5a080c151020207e2081c4951c5e09fa080c02300ee022a04ec3d70fda0f7203bc425008a16940a9846508a208fc0608077032615ba045c08b013a347401181f5005204041b48079024a33845c68b8b022e01b45c341018116027468e8ae281af34b410f81cc80ef06bc03b40ab8d060c3c1728d4e813b022c67781008073008427380388117033c01180290b5a02740c280ab01ae08ec00580110302022c30786e5052a08e4720408b8476022a005c09d030a008c01485ad090610ac00580dd1975035e055809d005204540cb40ab8202027637181d48073096c07c80d703f61d6a011c0230072027411d8519083e05940ad80ab00d6082c67181eb1d9a040c2ee40ab8a3206f43cf8d2c813b120c2d684ef0072008c039c5ab083e03fc66f844d07f100e66058023013a04c4241800f001a08ec28f85ab015623cc08e803903a205041d28073017e061c2af4131804603fc04e851f0b5a120c27781b30f3e3b6a04ec22b013a3474011409d801e0642011c17b02b2120c2d6809d02f6008c00780c502b603f601180fd00f20da40fa842b19c22e240368b8481fb07140e1801080473c4c070814d00f204c425381570b0e169437a84ef0366008c5eb87551e2a1a6407e409d82f6056404e40dd84660be417b8ead01b908ce119829508162902119c9590882256a04ec17b02b6027206ec2f905ee294a04ec22b013a05ec2418f1300eb06cc07d81570b5203843aa8bd70ede0c3406e8075000d037607086411ce20cdc1ca409d801e16b424184ef013a14642dd8029018a033c2d7867f0c8a06fc06e8c01098a0a54499422b801e065a04ec4830b5a1bd427740238a26008c29c809c82f7302c0bd420f836603ec3378799047d05ee0bd800f03f105ee107803d82f6147c01e4225814608ac727421f809e15ba106c1b31ef6241c12c87c0807b06cc0078483013203ec06a820d084a19bc3cc804506ce00f480482f5043e0a54372835b0de1087e3b6835b0ead08666728295108d083e2d6848309de05ec1068dd300910836106800f108d083614a8ce484130bec716835f05d900e6294803908c617140a583a481f70b4407d4115819e06142d7867f0d0a19142e981150b7e08246d184c50876060417a84f7133d045633f86450cfa0a5408a843b151a29cc2348da30776099432c41158d0a174c33f864514d20454536420992fe25f408acda3022a13120fcc20d052a07e2080c745052a04020c2c2e3052a0612101c5110702048c28882fb06be0de20d3c1a7056a1a2415e415d82b2037a0a7c14f02ba14446888d7303fa1afa0f4cfe31f8d04ae745812a824707a4091417f988237ea06fc17f001e037c149824281bf05fc00780de82ff06c40bf829102ce211a0fec511008631120bfc167039d037e4a680df087205fa0f8cfe1129d07ae1d38e9083d307a416141cf839e10fc0f541ef83de10cc21c88d083df2d6c21f88c683d710cc42e41e58d1e1a920efc1ab1a590246294867080d702440358150836f054c2d280430b8a28dc22887b8812335a4048419f949a2514362866281ab169429b81b301390246035809100d616b400781b70e7d02461488295072101ae0b38083114201ac04180d502ce067c0b3809081ab105404c406b80d6302c06a406b81061dcc0b381df00d5078e160852a80d7059c0f1806b0ab6051e0d982c11be61dec15f8f8b08b101ae0b3814700d6078c0b382c50e9e11146fd88330cfe060c19a406b83c6059c035879d0c223cca035c0830132059c17b806b0c22111476b406b80ba1b4435a844f00d5067e0cf8af483bf10fc0ef41e3801e059c78f406b830601ac5f740d5836203520efc091062d007600e83c8821b11ec086419f8866)))) (q (q (ReplayFast.packedGroup 6 0x193c33384af19ae33cc1458ec31a2e06941cc80bd059e01441228040804b02ac00780c30ff200f40f4848301320e7c0128f188117022c26f40ab81560be414d40258306009466b40c18cae01bc003800b1e220be415940b18d3202c2037c00700da026c037865707be348400780c10876032426584d915a1032621a843b0906032432186450c6a199c04c8b5708d203640698745129e29cc09083bb0b2604b451140d399e6100406940d98876110c173891f10660eec2c98121025a23da069c43508763f0c2918ec3088e386459f40c98d6e12342df8183124d0306007843b12522b4c5a58b73133e101426783bb0b2613140c18d3d0c96099c31983d081770ba4197837e816307240e6804f0c8203247b784c301760b8436a406f813601b400380b107be003c05580c3018225e45328b23122e01bc0c1822f0c9a38d430585230a4a333459281d319e63b0c68b85110842052c283835d08b103060618d210181030e26584d915710306060822112fa25d44ad86b706260e7c1a740c1890601bc32586450c7e199c679809908020e7c2a485231d86111c18f406f8d6e01ba058c657013502ae7868b268137001c049c00b0895022e332803e80df16c448d405181f61694027805102220a0c0b686b105120b3c2b780a51f420bca036cae3000f001c03780ab001601b4003406f884a40542bb857f02a611940608451047d01b6118806782b6028202fc0b106fd001e00580070fbe234a01ac5a5117e026a006c03516e9001e00386e30019001e0ac8006806b10cc5b34007800e002c01a80670866017a033c4c91eee347477a806d00ce2b5202fc4c91eee347456684d9099e2dac0368b66806b001c2648f7700163d62003c00b1a66022c2d280e1001a129c0058483006a017c2bf80c1000e3bdc1648f670942048c101806f0859001e24180e1001a1694005803500be15fc060800f1a66024c06983dd0186001a069c00b001e0f142bf81810b0e0bd41aa848d120e190c158861501a610cc51e89a11fee3902069ca3b132e3fdc5b440938af6144407b835d0bc9017e2c3829902e900d607084a7006a017c77b82c90245017e07084a7006a15bc2d2805f07ba030c001405f9a6600d400785a51a3a0bd404983b909ce06ac5a9806500be03642198a3d13422d340698b7481b328ec4cb8b4716ce034e12581830b2634f2049c0e1094e00d42b78587001e1cac2c08467090e190c30a80930c76030e0d5810e812703e4069828702360ac40498433147a0a744d0409394760a744cb408b9e7e24aa003c5f5000e139a01ac0e1009e0c0c01a400d80163d747ac400b8016059c045400b81260034005800f0116120c00280170346025c044806300ba00640ac806b061e0dec0eb83b481270034045809301fe078c6774093812e024c22c8df28117120c005800d000a005c00781a30052030c06c81050116104c06b408b820a0e6c2418005002e068c02e806102b601ac6e98ddd033a07dc20f811501ae163c17c808a81b303640398cee81b30174212800f073601840ad806b1ba606740fb8115081a035e1c1874c8187003400780af0186035621d8104818700347898218815f0dbc37c400d801a059c06180af1155030e241800b004600343bd8cf71be502be0ac800c813f06dc099400d801e0034053800d0906002c011809d813e00f66e28f16807709640ef40238046009e677849104b206d469640238782106c68e858701fe16ac035802702e90036007800d001600a424180c50046033c2d7867f0c8a18c401d8295013200f42d28029019e16bc33e8635033225d423481130a46171422386e912ed00ee0cf803b0186254a01dc09d05f200ea01ec2f9086a13144c84023804600340a987990cde02940af81f8807700ec2464023801a008c0058029007a02ba061c6c9129102be06280cf0b5e19fc322809f033e31bc322809d05f216c47d7409f852a07a204ec1991fba23ea01ec0af00160314014848301322f5c1b8803d013a30dc530409d8b1e3ebc04582f91292299453581830cc1022e2d7867f0c8a34ec2d886e4807b0a54372803d12ea10ec4c2403d852a163c2d78d0f0d0a39444bc8f6911cd00ee01e8486801b003479b8022801b002c00680230b5a120c01d84250f6a06ac03484ef010206040b9808b013e0272055c4250f6a06ac12c85a5020e0a2204fc48301321034113409d808a0c8424185ad09de033c005802904ee16bc6408c9d0cfe05bc3228d3f020612342ea82f5013a069a045c181001a00a414a808b0906026420685e28117030c0bf884b08722642040c1c9039a020402883d9043a241a040c1c9039a0424028821d050501a621287b50356096402285a9041a1eac76d822502ca19bc09d403b84320036011800d02b60344005802904ee01b406785af0cfe1914040803b1b462a0a01dc0d1019e16bc34286550cfe19142d6819f00d2254c4a5829708d20c4c0898613095e085c69f803a80d3060c482846900d102060ad80d1019e16bc33f8645052a022c6d1808081170a540ad80d1019e16bc33e863501160a540ad80d105ea12147a183b90aee1bbc0558433130a027c4cd40ab9306264404fc3e90226111c7dd408b8b5e19fc32284c501033d3c4cd406d81c2129c2d481b309ca0ecc7fe875508f618ea006c15b01a2056c00640698306) (q (ReplayFast.packedGroup 6 0x56c19f40218052009400186a908ea12e428c823b032a084401684730042200427481c90e2a05e406382c91fd500a60128ecf0155009600185b7008200a4118816702b60014012800502ed01060148005008212fa027c0b916610106014800500822dbc21e8b02808300a4001804f075e1f7c00281590e3a01440dc80750081013e002802911410106033871d09de0e2404083131982369c664844900d500a6020815b0082059c118804f000a01a4014875c80d3001412b404f8082083c0018041046213bc03b4041800a000c02781590a3e01e405d80690e3a0144033840901fa01bc21580410b5206cc261875508f202c2020c00500ce014438e84090a3e0e24020831301031d1c5be406f8dc6000a035c0d916c101a61ef800280cf1d845a740519c7e2dc2027c0050025002e00288a08007000c053800a804b1d0c222875c8017002c02480028017000c0ad8025040a002c001804f00d6066c0c58119084a1f3427380da809f0094102800b000607e4017c42501350096012815b00050096002800b040a1d841f0840d0eba00942228742804b001400582050eba0094014c443017100960058029000a08143b0858f0dce16bc34285d300a216b4001842500d21ed4022874709de0c840d58cc3190212ac1898fc31495008e07083011e150076074801d0d5e03fc20f858501e203ac02780210c5e0b8424e81c3092d002e011800b0d761f743484023800602b400584250136019a005c003014e000c0ad800500463b3c46c800b000a3b3c46c8f37005d008e002802304ae08c40014023800a000c05688d9004601a40174023800600140568023084a2e044968a99045e2b6c46c8b4f16fa0e242778313004a00be2228b04804b09dc02287b5064206ac6548c7f01020704103817317a2302464c85fd1ab1008e0b380028017110c5984003801600940018961052a0814524400b804600bc059802509d2000c21e821500160272011c025016a00bc102802300dd02d60018025005e0814219843f087610f424a80d1042a03241bb4023852a10ec001802319de256a037c43b0006008c6778a4280a323bc481402f80060262012c003004a00bc56a402380a2008a017c003004a1bda001c0b50182000c00282051c7e1cf42748515023a037400280b50182081471f80030e7a14542748f2d01a63d9406080b5040a307c0028e3f00061cf4043851509d201bc0688f2d01a604740f68029004a00bc2158cc3193a00e61898038816b02d4061811d01c61c9c4798669014a0cc41d5866c81c7030c05a851509d23cb40698f65016a030c2fd851509d201bc06082051e5a047406981ed082a00a4012802f0856330c64e8039062604f421d8a2b03ba244a01cc235135100be28a84e91e5a16947f88ffb001600e40178082818703040018205016a169421d8e51018606840cd818b005e07ba05ac0c1000a081405a40d995020a544c740b5886602d2005c00b08ea2032060c003004a00140608b7916e2145408e84e901b2037647987270cd20cc4155855c81b30304012800316f200145b8811d125614542748f2d01a607b40028b710bf62dd428a84e91e5a2d34189844b16ba2ddc2fd851500de3fec005814915fe0d9451e83571ffd02de2d48f2909c202da060c02500061fbc0028eab1eb2145406040d38b4a118c07182c919fd02de0d98200816713a408e82411be6152c184409389c64002005c0b70d2e086a001c00b000a02cc001820501a638fa001c0b3040a02742d28005001602cc1028e3f018604a4049851b01360c040d0800308023ed40cd8e6709ce1a147a186550a2e04bc01f88ce8167002c012800516e2112c7ac85a50a360c040d08fb5033600bc469400388e20c040d08fb50336139c00182090d2d024e2c7858d1691008e27180b30366066c22b400b840a10ec00580930046034e04e85ab0ab2030e04181910316066c0174023800a008c05c40938016030c2d28093010606440c5819b032e00be07084e717fa000c1ec856f005d024e061800b082a10fc21980c90126138c23780b71ff9024e20a8029073e033c2d786850ba6024c2a640c98a360c047da81a10336139c0018f430d2e017c05b835306be138c46284f11185030e0058433000a02d205cce4514cd02d67408f4a80170094002843f0876002c05a80c91f7a347479040b591b23474598400b804a169405c80b5087a009405c80c301920d04005808b15e5032628d80c08117134c04540c3804a02e47ac850f0183112c7a98301034203847da819b000502e601280aa816b138c23781b304023f247fe8de105d63ef47a18f2081570014755409b808a1e544078b64812700f411780b880df0abc5c18496804b167c00287dd1a62101a00bc0050169002e7c28b76800f060c267818e800b0014003800b0462056c6e74005800e022404b80171d9e0ed4031805d003200142418025061e0dec1b640258fbe005e003800b1bd500564048019002a001400b8b510e6a2f8a003c025000e002c118815b04c501b60c18d3c804b00940038c1880a306cc15f808502c61dba020c07901fa02ec6614025800e00947678092804b026c690809b00da0f7c0378483004a0be404c4025800e01bc060809b01560bd400780c3004a2ad44bc8a651646245c587831308d2060c11785931c5e0c2c32186450a46) (ReplayFast.packedGroup 6 0xdc7848019001a0e8c4c08b1313e62cf41248039167611b42e78651007e2afa01cc0370ada1eb201bc5990ada006401b8ce10d2100de2cc85a10032003458f85a513e6168c589800f13022cc4234826b0c8624740c18fdb157d00662cc801d003100a6234846d16fd009e15d816302b2059c09c8027005215e43e48d0508b6049c00d8d8103d900a615d84931f12171c0658028804f00e46798027006d00e600e8167076100ae0f38322804f1664679816908be35d40e38602804b15742e380ef0b89005600780148007000c109401f961624440ee8a28800f164c00340059bc600e2001c001004a00140018295003d00960018293000900562d68014803f003c36d4005800a00040ae8002800b001400786de800b000c00082910e1d000e0018005003e1ab421986b2803f001421c843f0fb500160018005003e1ab421a86a6803f10e400f40059bce001200fc4430f5d00160278003800600ec0018005001e1c22002c03d00060a3c3ba4003807a056c0128053003e3e8400189af1d86000400283a08007007c2cc85830006345c27c8001001e3d5c1308cfc8007007c015800302963e8422c802705963e841ba8f75002d009e7d085990b06015c02a879700ca140427f8d1702961cb42aa87e700e211645f28bed07e63a4c7078be88007007c7d085990b06009c0a28dad0256352c0014027935e40940a1800105a5007e023801f0286005c78a8e46803f011c01580450b32014c02b805b00b231340328cff0446002400d801f009a3b0c09b80270a22005c03f869f0179013602d805700b2313401585830099011e015858300ae016c02c8d17008e3134026c4fb0b75011e4d78d391c8e005a022c5990b06016c02a805917f612c40328045135e345c69c84fb19ce1e0a022c05500b601645fd84b100020a92015c58300b6015402c8061004a00ac0228bfb096226bc76190251fda013400d80cd05aa07ca022cfa1005601842c18045059616641ef89af009a000a022c02b004a1f94761402b827e0094030858307be01141c783630d0e1164000802a808b16642c184b11b5a34e42c08045008e1162022c05500b601645fd80a3072e0e4c35c805f053d0096012804480bf301c02f8bf280c301e4022c6010089017e0008cd2808b1e6c21b87da807b00f46f18045009f1b0421c87f2808b058401ec03d007210cc3f9403d8072201a01dc0010e6500b600e800f005a16b4219804a805b003c01e40138026013c4d3402b801e00ea014c13f0051008e1de8023008a00ac180851b01ca00b2017c1cb005d0176000894c80a300047b9404f80023932026c1430545012e0008328808f16d400b4041808200e44d04041908e00040ac8e78807b16b4000815d0bbd00ee13083d48073166468c8037884e005a018c28f00022872016c5cd00f63a5402f4029872e0292013c5991d86355c2e340258b061782010c24b030637440ee827b0c8608b430a8b9b05b90076000815c802f306400b40198002003c74e4017807a005c000828f0bd1005e00781e8801b0034000800f02f900365b3800d08722372006c161001900560008e9c8027000412f40118002004c00a801700220a444e3844502b22152008c01700222abc009843d02ce2b5200bc6bb0131005600980150362056441e4015802606c43944013801e004c0088001002a0a5461e4015800226cc1488a50802700044a2892f052625a4008cf5f0131002e0ae8036800b023c04682d280070bc41b04001801e002c0008005000601cc04b80f4800b000c69080050042004c04380108027000c0028d21004203fc04480110366138c7bf83e719be3e2c13785c3009a045c0f040118006004401380031a420052008c0190f12329439a40018006002c0088231000a008400c80930006001400580110462008400980310002018c02e80c5019e035c08a81050b5e1a1431484410352146c631837f07320bd46658701052a1da2009c0030462001401081cb02b6000c0a88dce8023002c0098003000a3b3c01080b700060014767802116b2018438a84e900222fc41a3809700320c9400080610856330c64e801701ae00e408a4017879e209a008c003000a3b3c00880208027002c0018019002616a40d980250006001432b802080270074001801316b21f7400b802781aa02ba012c46f09c63dba010c6fb0ec60a5440a401d8006004400940179046209c3eb88291012022c3c9400b8016076c00b80030016058400280468017051c0054017801606cc2d484e31c0a012c0014013800600142fb400b82ce000c0098b59012e02540054013800a056400940118396047a005c08505823b8c2a24003801e0044010800b031a000c010800500fa007400b875d08720362010c011001601cc0b2809e803b0044005800300420f9c28e841f00760072010c0110016363c002833e802f059c005c0030b6e0014008800b1a3a005c25f400b8016005e008803b092200842d68005002e05640128e3e802f004401d8491002d008600185b70041009621d804e8043001401081bb002200146928419097d00860088d21000a2dc40138ac28023009402480210006009411d8029032a1aa427487151002020c05f80110aea08f407682d902d500a601080251d9e000c002820500a210ec21e80b90dc61d0a010c0251e1200840128ecf000a))) (q (ReplayFast.packedGroup 5 0xfc1df80010072093400484d9096e012a004c0310026001c016803900ca018c18382f51e16039c01e828f02ce010a001c0650006018c2888d550011002e00780210006017c01e855717ae00a2003c063082e0192001c0690036003403280630022001c0078003082e001421c8047007e00ec01e804b0b260efc1258015003201b4009400780ca002c0328063082e004c008801b001a018c0078003000a10e4023803b009600f41df8183000e0e1429182491dca00e200dc0690dc6019200ac065001700bc0314003805600cc6f18f090026002c0188035000a003c2a3805700b2005420b80550036007c000804504960efc0c1804f08d6016c2cb86470452182430c835903fe176c7f782a1015204d4001401b9bc600d4007805700c2009c029828f0092016a00acde3006a01740ad84430099002e00d850d1a5e00dc286800b004a13240488de300ce00d47848013001e015c02a801500b2016c0c185970492076469e800c80533a6c02140138052004a016c0290059007e014801e801b00a4006406980520282033c02907450196014826280c700a4469406180521e9a02fc0290d8501760148aec80b700a44f140598052244202bc02912e501560148af280a700a452f404f80521e92026c029114d012e01488e2808f00a441b4045805228a2021c029111100fe0148872807b00a4428403b805222f201cc02910cd00c601483a9005200e40188aa08073058401480388063003c01886e4807300745bb40258a52356c0124029800200a2009c013004223640b08eaa8027003c0094035886e001200ac015006900de00a8d4a8067005470b402d90ce165c45e4029805a056c06f40218872001200ec4330009006e00a8d78800b001400d801d001e012a00dc0211eb2003c00d816100950086014802100562daa010c01500423384492402180221aec5b084d9001e265c51d87f50036012c0a7802116d100a600a84d7003700a400d800f1bc6012a015c0151aa500a600d800f005600a453f828f008100a621f8028805700040e740298002006c007884510fa0a3c42e401b8002037c0b3800511a5002621287b508fe006c004851102aa05940fe80430056029200cc4d309ba003200ac0150052056c00c40298b06161c13140158b0e005200cc587002d005600e800f00ba10d400e80148017002c007802912dd002e005856d1a9600cc00e80190b4a0a4414a849a806716643488029801615b46a5400b802e059c2cc85a30b42169400c800b074600dc01c800d0052003c2c5809900260be42678c31049200ca01cc00b001e26fa01bc5990d761a4200cc00f0b3216942d085a30b16) (q (ReplayFast.packedGroup 1 0x6001800500020074028400182b20002001c00f000600160ad800080070074020400180d200140318065084a000c01180130016004400384390076) (ReplayFast.packedGroup 0 0x3002e378c00040039a66))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21377 : (runProg 6 (evenMask 217) (s21377,get4 s21377 0) p21377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h46 h64 h76 h80 h84 h94 h100 h109 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s21377 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4658,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5483 u109 109),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2242,Z6988,Z2242,Z2242⟩,Z3505⟩,⟨⟨(R u7 Z304 7),Z4985,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1384,(R Z5626 u109 109),Z1384,Z1384⟩,⟨Z2556,Z7628,Z2556,Z2556⟩,Z3860⟩,⟨⟨Z535,Z5240,Z535,Z535⟩,⟨Z1755,Z5738,Z1755,Z1755⟩,Z2764,Z4296⟩,⟨⟨Z864,Z5380,Z864,Z864⟩,⟨(R Z1976 u110 110),Z5860,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4484 u100 100) u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4703,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1167 71),Z5511,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2278 76),Z7227,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3617⟩,⟨⟨(R u71 Z331 71),Z5006,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5648,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2613,Z7699,Z2613,Z2613⟩,(R Z4076 u100 100)⟩,⟨⟨Z628,Z5282,Z628,Z628⟩,⟨(R Z1815 u100 100),Z5768,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2821,Z4342⟩,⟨⟨Z910,Z5401,Z910,Z910⟩,⟨Z2053,Z6770,Z2053,Z2053⟩,(R u127 (R u121 Z3055 121) 127),Z4536⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4942,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1226 84),(R Z5587 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7275,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3763⟩,⟨⟨(R u65 Z418 65),(R Z5030 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u127 Z1586 127),(R (R Z5672 u100 100) u109 109),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2662,Z7825,Z2662,Z2662⟩,Z4115⟩,⟨⟨(R u71 Z742 71),Z5324,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1832,(R Z5791 u109 109),Z1832,Z1832⟩,(R u127 Z2868 127),Z4403⟩,⟨⟨(R u84 Z1008 84),Z5438,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2112 121),Z6849,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u127 Z3256 127),Z4582⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4960,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1282,Z5608,Z1282,Z1282⟩,⟨(R u80 Z2489 80),Z7533,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3809⟩,⟨⟨(R u76 Z479 76),Z5052,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u65 Z1689 65),(R Z5705 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2693,Z4264⟩,⟨⟨(R u80 Z800 80),(R Z5356 u100 100),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1919 u109 109),(R Z5826 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R Z2929 u128 128),Z4446⟩,⟨⟨Z1041,Z5461,Z1041,Z1041⟩,⟨Z2198,Z6911,Z2198,Z2198⟩,Z3373,(R Z4628 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4668,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1123 u94 94),Z5488,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2247,Z7020,Z2247,Z2247⟩,Z3530⟩,⟨⟨(R u71 Z318 71),Z4989,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1391 u92 92),(R Z5630 u109 109),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7639,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3866⟩,⟨⟨(R u76 Z574 76),(R Z5248 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1759 u100 100),Z5745,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R Z2770 u125 125),Z4307⟩,⟨⟨(R u84 Z892 84),Z5385,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u71 Z2012 71),Z6086,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4495 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4724,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1174 71),Z5540,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2287 76),Z7247,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3656⟩,⟨⟨(R u7 Z337 7),Z5012,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5656 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2629,Z7716,Z2629,Z2629⟩,Z4084⟩,⟨⟨(R Z649 u109 109),Z5295,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1820,Z5772,Z1820,Z1820⟩,(R u127 Z2853 127),Z4350⟩,⟨⟨(R Z942 u20 20),Z5408,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2071,Z6818,Z2071,Z2071⟩,(R u121 Z3059 121),Z4554⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4946,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u57 Z1239 57),(R Z5591 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2402,Z7334,Z2402,Z2402⟩,Z3780⟩,⟨⟨(R u65 Z428 65),(R Z5034 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u127 Z1592 127),(R (R Z5681 u100 100) u109 109),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2666,Z7846,Z2666,Z2666⟩,Z4196⟩,⟨⟨(R u71 Z749 71),Z5342,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1836,Z5797,Z1836,Z1836⟩,(R (R Z2899 u54 54) u64 64),Z4416⟩,⟨⟨(R (R u84 Z1018 84) u92 92),(R Z5444 u100 100),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u121 Z2125 121),Z6859,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z4594⟩⟩,⟨⟨⟨Z265,Z4966,Z265,Z265⟩,⟨(R u28 Z1302 28),Z5612,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u57 Z2509 57),Z7577,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3828⟩,⟨⟨Z483,Z5199,Z483,Z483⟩,⟨(R u65 Z1698 65),Z5712,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u84 Z2705 84),Z4272⟩,⟨⟨(R u80 Z804 80),(R Z5361 u100 100),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1924,(R Z5833 u109 109),Z1924,Z1924⟩,(R u57 Z2945 57),Z4452⟩,⟨⟨Z1067,Z5466,Z1067,Z1067⟩,⟨Z2210,Z6925,Z2210,Z2210⟩,Z3385,(R Z4634 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4682,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1128 u94 94),Z5492,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2254,Z7111,Z2254,Z2254⟩,Z3570⟩,⟨⟨(R u71 Z322 71),(R Z4995 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1398 28),Z5635,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2596,Z7665,Z2596,Z2596⟩,Z3955⟩,⟨⟨(R u76 Z581 76),Z5266,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1764 u100 100),Z5756,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u126 Z2806 126),(R Z4322 u100 100)⟩,⟨⟨(R u84 Z901 84),(R Z5392 u109 109),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u71 Z2019 71),Z6722,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3022 57),(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4929 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1207 u20 20),Z5545,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2321 u61 61),Z7262,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3708⟩,⟨⟨(R u71 Z364 71),Z5016,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1553,(R Z5663 u100 100),Z1553,Z1553⟩,⟨Z2639,Z7799,Z2639,Z2639⟩,Z4094⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5316,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1824,Z5777,Z1824,Z1824⟩,Z2858,Z4362⟩,⟨⟨(R u84 Z950 84),(R Z5423 u109 109),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2078 u100 100),Z6824,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3105,(R Z4560 u109 109)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4950,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u121 Z1268 121),(R Z5596 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u127 Z2435 127),Z7352,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3786⟩,⟨⟨Z440,Z5039,Z440,Z440⟩,⟨(R u127 Z1598 127),(R Z5688 u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2671,Z4228⟩,⟨⟨(R u80 Z788 80),Z5346,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1844,Z5808,Z1844,Z1844⟩,Z2907,Z4430⟩,⟨⟨(R (R u84 Z1022 84) u92 92),(R Z5448 u100 100),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R Z2160 u58 58),Z6867,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3326,Z4610⟩⟩,⟨⟨⟨Z288,Z4976,Z288,Z288⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5617 u109 109),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u121 Z2538 121),Z7600,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3833⟩,⟨⟨Z491,Z5203,Z491,Z491⟩,⟨(R u65 Z1704 65),Z5722,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2740 u54 54) u61 61),Z4280⟩,⟨⟨(R u65 Z840 65),Z5367,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u46 Z1933 46),Z5841,(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R u121 Z2952 121),Z4460⟩,⟨⟨Z1074,Z5470,Z1074,Z1074⟩,⟨Z2223,Z6955,Z2223,Z2223⟩,Z3422,(R Z4642 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4698,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1158 71),Z5500,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2271,Z7220,Z2271,Z2271⟩,Z3593⟩,⟨⟨(R u71 Z327 71),(R Z5000 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1461,Z5641,Z1461,Z1461⟩,⟨Z2608,Z7671,Z2608,Z2608⟩,Z4062⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5271,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1805,(R Z5763 u109 109),Z1805,Z1805⟩,(R u126 Z2813 126),Z4334⟩,⟨⟨(R u84 Z905 84),Z5397,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2030,Z6756,Z2030,Z2030⟩,(R u127 (R u121 Z3045 121) 127),(R Z4524 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4937,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1220 84),(R Z5559 u109 109),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7266,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3722⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z5022,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1580,(R Z5667 u100 100),Z1580,Z1580⟩,⟨Z2651,Z7810,Z2651,Z2651⟩,Z4100⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5320,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1828,Z5783,Z1828,Z1828⟩,Z2863,Z4372⟩,⟨⟨(R u84 Z997 84),Z5434,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2083,Z6831,Z2083,Z2083⟩,(R (R Z3123 u92 92) u128 128),Z4570⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4956,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1276 121),Z5602,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2449 u109 109),Z7508,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3801⟩,⟨⟨Z472,Z5045,Z472,Z472⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5695 u100 100),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,Z2678,Z4254⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5352 u100 100),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1885,(R Z5819 u109 109),Z1885,Z1885⟩,Z2920,(R Z4438 u109 109)⟩,⟨⟨Z1028,Z5454,Z1028,Z1028⟩,⟨(R Z2185 u110 110),Z6876,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3353,(R Z4622 u109 109)⟩⟩,⟨⟨⟨Z293,Z4981,Z293,Z293⟩,⟨(R u28 Z1346 28),Z5621,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u121 Z2547 121),Z7613,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3840⟩,⟨⟨(R u76 Z522 76),(R Z5235 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1726,(R Z5730 u109 109),Z1726,Z1726⟩,Z2748,Z4288⟩,⟨⟨(R u65 Z849 65),Z5375,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1971 u110 110),Z5850,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2957 121),(R Z4472 u100 100)⟩,⟨⟨Z1079,Z5476,Z1079,Z1079⟩,⟨Z2238,Z6975,Z2238,Z2238⟩,Z3446,Z4652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4662,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5484 u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2243,Z6991,Z2243,Z2243⟩,Z3519⟩,⟨⟨(R u7 Z305 7),Z4986,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1388 u92 92),(R Z5627 u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2560,Z7634,Z2560,Z2560⟩,Z3861⟩,⟨⟨Z538,Z5241,Z538,Z538⟩,⟨Z1756,Z5740,Z1756,Z1756⟩,(R Z2766 u125 125),Z4302⟩,⟨⟨Z882,(R Z5382 u109 109),Z882,Z882⟩,⟨(R u7 Z1990 7),Z5866,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4704,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1169 71),Z5514,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2280,Z7229,Z2280,Z2280⟩,Z3619⟩,⟨⟨(R u71 Z332 71),Z5007,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1485,Z5650,Z1485,Z1485⟩,⟨Z2619,Z7705,Z2619,Z2619⟩,Z4080⟩,⟨⟨Z631,(R Z5285 u109 109),Z631,Z631⟩,⟨(R Z1816 u100 100),Z5769,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2825,Z4344⟩,⟨⟨Z915,Z5403,Z915,Z915⟩,⟨Z2058,Z6772,Z2058,Z2058⟩,(R u127 (R u121 Z3056 121) 127),Z4544⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4943,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1227 84),(R Z5588 u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z7278,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3775⟩,⟨⟨(R u65 Z421 65),(R Z5031 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u127 Z1588 127),(R Z5673 u100 100),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2663,Z7828,Z2663,Z2663⟩,Z4116⟩,⟨⟨(R u71 Z745 71),Z5335,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1833,(R Z5792 u109 109),Z1833,Z1833⟩,(R u127 Z2869 127),Z4408⟩,⟨⟨(R u84 Z1012 84),Z5439,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u121 Z2117 121),Z6850,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u127 Z3257 127),Z4584⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4962,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1288,(R Z5609 u109 109),Z1288,Z1288⟩,⟨(R u80 Z2498 80),Z7569,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3823⟩,⟨⟨(R u76 Z480 76),Z5054,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u65 Z1692 65),(R Z5709 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u84 Z2696 84),(R Z4266 u100 100)⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5357 u100 100),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R Z1921 u109 109),(R Z5828 u109 109),(R Z1921 u109 109),(R Z1921 u109 109)⟩,(R Z2930 u128 128),Z4448⟩,⟨⟨Z1044,Z5462,Z1044,Z1044⟩,⟨Z2202,Z6912,Z2202,Z2202⟩,Z3375,(R Z4630 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4674,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1124 u94 94),Z5489,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2248,Z7026,Z2248,Z2248⟩,Z3534⟩,⟨⟨(R u71 Z319 71),(R Z4991 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1392 u92 92),Z5632,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7642,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3868⟩,⟨⟨(R u76 Z576 76),Z5262,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1760 u100 100),Z5748,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2771 u125 125),Z4308⟩,⟨⟨(R u84 Z894 84),Z5387,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2013 71),Z6094,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3018,(R Z4496 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4922,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1175 71),Z5542,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2289 u100 100),Z7257,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3658⟩,⟨⟨(R u7 Z338 7),(R Z5013 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5658 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2632,Z7717,Z2632,Z2632⟩,Z4088⟩,⟨⟨(R Z651 u109 109),Z5296,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1821,Z5774,Z1821,Z1821⟩,Z2854,Z4351⟩,⟨⟨(R u84 Z945 84),Z5409,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2072,Z6820,Z2072,Z2072⟩,(R u121 Z3060 121),Z4556⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4947,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5592 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2427 u63 63),Z7336,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3782⟩,⟨⟨(R u65 Z430 65),Z5036,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u127 Z1594 127),(R (R Z5682 u100 100) u109 109),(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2667,Z4202⟩,⟨⟨(R u71 Z751 71),Z5343,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1837,Z5799,Z1837,Z1837⟩,(R (R Z2900 u54 54) u64 64),(R Z4422 u100 100)⟩,⟨⟨(R u84 Z1019 84),(R Z5445 u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z2131 u109 109),Z6861,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z4596⟩⟩,⟨⟨⟨Z267,Z4969,Z267,Z267⟩,⟨(R (R Z1313 u30 30) u58 58),Z5613,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2512 57),Z7587,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3829⟩,⟨⟨Z484,(R Z5200 u109 109),Z484,Z484⟩,⟨(R u65 Z1700 65),Z5714,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u84 Z2707 84),Z4274⟩,⟨⟨(R u80 Z808 80),Z5363,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1925,(R Z5835 u109 109),Z1925,Z1925⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4454⟩,⟨⟨Z1070,Z5467,Z1070,Z1070⟩,⟨Z2213,Z6926,Z2213,Z2213⟩,Z3386,(R Z4636 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4684,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1137 7),Z5494,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2256,Z7140,Z2256,Z2256⟩,Z3581⟩,⟨⟨(R u71 Z324 71),(R Z4996 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z1401 28),Z5636,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2598,Z7667,Z2598,Z2598⟩,Z3966⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z5268,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1773,Z5759,Z1773,Z1773⟩,(R u126 Z2807 126),Z4326⟩,⟨⟨(R u84 Z902 84),(R Z5393 u109 109),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u71 Z2021 71),Z6751,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3032 57),(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4930,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1209 84),Z5549,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7263,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3713⟩,⟨⟨(R u71 Z366 71),Z5018,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1554,(R (R Z5664 u100 100) u109 109),Z1554,Z1554⟩,⟨Z2642,Z7801,Z2642,Z2642⟩,Z4095⟩,⟨⟨(R u7 Z716 7),Z5317,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1825,Z5779,Z1825,Z1825⟩,(R u127 Z2859 127),Z4363⟩,⟨⟨(R u84 Z952 84),(R Z5431 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2079 u100 100),Z6826,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R Z3119 u92 92) u128 128),Z4562⟩⟩,⟨⟨⟨Z194,Z4953,Z194,Z194⟩,⟨(R u121 Z1270 121),Z5598,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u127 Z2437 127),Z7364,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3787⟩,⟨⟨(R u76 Z467 76),Z5040,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1600,(R Z5690 u100 100),Z1600,Z1600⟩,Z2672,Z4235⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z5347,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1871,Z5811,Z1871,Z1871⟩,Z2910,Z4432⟩,⟨⟨Z1023,(R Z5449 u100 100),Z1023,Z1023⟩,⟨Z2164,Z6869,Z2164,Z2164⟩,Z3335,Z4612⟩⟩,⟨⟨⟨Z289,Z4977,Z289,Z289⟩,⟨(R Z1339 u94 94),Z5618,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 Z2541 121),Z7603,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3835⟩,⟨⟨Z493,(R Z5214 u109 109),Z493,Z493⟩,⟨Z1706,Z5723,Z1706,Z1706⟩,(R (R Z2741 u54 54) u61 61),(R Z4282 u109 109)⟩,⟨⟨(R u65 Z843 65),Z5371,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,Z5844,Z1937,Z1937⟩,(R u121 Z2953 121),Z4462⟩,⟨⟨Z1075,Z5471,Z1075,Z1075⟩,⟨Z2226,Z6965,Z2226,Z2226⟩,Z3427,(R Z4643 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4699,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1161 71),Z5501,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2272 76),Z7222,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3594⟩,⟨⟨(R u71 Z328 71),Z5002,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5643,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2610,Z7672,Z2610,Z2610⟩,Z4064⟩,⟨⟨Z599,Z5272,Z599,Z599⟩,⟨Z1808,(R Z5764 u109 109),Z1808,Z1808⟩,(R u126 Z2815 126),Z4336⟩,⟨⟨(R u84 Z906 84),Z5398,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2041,Z6757,Z2041,Z2041⟩,(R u121 Z3046 121),Z4527⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4939,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1221 84),(R Z5564 u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7267,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3738⟩,⟨⟨(R u71 Z370 71),Z5026,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u127 Z1583 127),(R Z5668 u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2658,Z7813,Z2658,Z2658⟩,Z4103⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5321,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1829,Z5784,Z1829,Z1829⟩,Z2864,(R Z4376 u100 100)⟩,⟨⟨(R u84 Z999 84),(R Z5435 u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 Z2086 57),Z6832,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z4571⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4957,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),Z5604,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2454,Z7518,Z2454,Z2454⟩,Z3803⟩,⟨⟨Z473,Z5048,Z473,Z473⟩,⟨(R u80 Z1640 80),(R Z5696 u100 100),(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2680,Z4255⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5353 u100 100),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1893,(R Z5820 u109 109),Z1893,Z1893⟩,(R Z2925 u128 128),(R Z4440 u109 109)⟩,⟨⟨Z1030,Z5455,Z1030,Z1030⟩,⟨(R Z2187 u110 110),Z6879,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3355,(R Z4623 u109 109)⟩⟩,⟨⟨⟨Z294,Z4982,Z294,Z294⟩,⟨(R u28 Z1347 28),Z5622,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u121 Z2548 121),Z7614,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3854⟩,⟨⟨(R u76 Z525 76),Z5237,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1743,Z5732,Z1743,Z1743⟩,Z2749,Z4292⟩,⟨⟨(R u65 Z854 65),Z5376,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1972 u110 110),Z5854,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2961 121),(R Z4474 u100 100)⟩,⟨⟨Z1082,Z5478,Z1082,Z1082⟩,⟨Z2239,Z6976,Z2239,Z2239⟩,Z3489,Z4654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4666,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1103,(R Z5485 u109 109),Z1103,Z1103⟩,⟨Z2244,Z7003,Z2244,Z2244⟩,Z3527⟩,⟨⟨(R u7 Z314 7),Z4987,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1389 u92 92),(R Z5628 u109 109),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2570,Z7636,Z2570,Z2570⟩,Z3862⟩,⟨⟨Z545,Z5242,Z545,Z545⟩,⟨Z1757,Z5741,Z1757,Z1757⟩,(R Z2767 u125 125),Z4304⟩,⟨⟨(R Z885 u20 20),Z5383,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u71 Z2007 71),Z6014,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4488 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4712,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1171 71),Z5516,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2281 76),Z7231,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3620⟩,⟨⟨(R u71 Z333 71),Z5009,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1487,(R Z5653 u100 100),Z1487,Z1487⟩,⟨Z2620,Z7707,Z2620,Z2620⟩,Z4082⟩,⟨⟨Z646,(R Z5290 u109 109),Z646,Z646⟩,⟨Z1817,Z5770,Z1817,Z1817⟩,Z2826,Z4346⟩,⟨⟨Z917,Z5405,Z917,Z917⟩,⟨Z2059,Z6806,Z2059,Z2059⟩,(R u127 (R u121 Z3057 121) 127),Z4545⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4944 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1232,(R Z5589 u100 100),Z1232,Z1232⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7291,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3776⟩,⟨⟨(R u65 Z422 65),(R Z5032 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u127 Z1589 127),(R Z5678 u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2664,Z7833,Z2664,Z2664⟩,Z4192⟩,⟨⟨(R u71 Z746 71),(R Z5340 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1834,(R Z5793 u109 109),Z1834,Z1834⟩,Z2874,Z4412⟩,⟨⟨(R u84 Z1015 84),Z5440,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u121 Z2119 121),Z6856,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z4590 u109 109)⟩⟩,⟨⟨⟨Z247,Z4963,Z247,Z247⟩,⟨(R u28 Z1290 28),Z5610,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7571,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3826⟩,⟨⟨(R u76 Z481 76),(R Z5196 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1694 65),Z5710,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u84 Z2699 84),(R Z4268 u100 100)⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5358 u100 100),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R Z1922 u109 109),(R Z5829 u109 109),(R Z1922 u109 109),(R Z1922 u109 109)⟩,(R u57 Z2939 57),Z4450⟩,⟨⟨Z1053,Z5464,Z1053,Z1053⟩,⟨Z2204,Z6919,Z2204,Z2204⟩,Z3382,(R Z4631 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1126 u94 94),Z5490,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2250,Z7032,Z2250,Z2250⟩,Z3550⟩,⟨⟨(R u71 Z320 71),(R Z4992 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1393,Z5633,Z1393,Z1393⟩,⟨(R (R Z2586 u54 54) u58 58),Z7653,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3875⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z5263,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R Z1761 u100 100),(R Z5753 u109 109),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u126 Z2800 126),Z4318⟩,⟨⟨Z897,(R Z5390 u109 109),Z897,Z897⟩,⟨(R u71 Z2016 71),Z6694,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3020 57),(R Z4500 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4924,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,(R Z5543 u109 109),Z1182,Z1182⟩,⟨(R u46 Z2304 46),Z7258,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3670⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5014,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5660 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2634,Z7722,Z2634,Z2634⟩,(R Z4091 u109 109)⟩,⟨⟨Z657,Z5301,Z657,Z657⟩,⟨Z1822,Z5775,Z1822,Z1822⟩,(R u127 Z2856 127),Z4358⟩,⟨⟨(R u84 Z947 84),Z5410,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2076,Z6822,Z2076,Z2076⟩,Z3071,(R Z4558 u109 109)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4948,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1248 57),(R Z5593 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u127 Z2433 127),Z7337,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3783⟩,⟨⟨(R u65 Z431 65),Z5037,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u127 Z1595 127),(R (R Z5685 u100 100) u109 109),(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2668,Z4204⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5344 u109 109),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1838,Z5800,Z1838,Z1838⟩,(R (R Z2904 u54 54) u64 64),(R Z4424 u100 100)⟩,⟨⟨(R (R u84 Z1020 84) u92 92),(R (R Z5446 u100 100) u109 109),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u46 Z2141 46),Z6864,(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u127 (R Z3263 u125 125) 127),Z4598⟩⟩,⟨⟨⟨Z270,(R Z4971 u109 109),Z270,Z270⟩,⟨Z1322,Z5614,Z1322,Z1322⟩,⟨(R u57 Z2518 57),Z7597,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3830⟩,⟨⟨Z485,Z5201,Z485,Z485⟩,⟨(R u65 Z1701 65),Z5715,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u84 Z2710 84),Z4276⟩,⟨⟨(R u1 Z814 1),(R Z5365 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1928,Z5838,Z1928,Z1928⟩,(R u121 Z2949 121),Z4456⟩,⟨⟨Z1072,Z5468,Z1072,Z1072⟩,⟨Z2220,Z6931,Z2220,Z2220⟩,Z3388,(R Z4638 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4688,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1141 7),Z5496,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2259,Z7181,Z2259,Z2259⟩,Z3589⟩,⟨⟨(R u71 Z325 71),(R Z4997 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z1407 28),Z5638,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2602,Z7668,Z2602,Z2602⟩,Z4056⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5269 u109 109),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1788,(R Z5761 u109 109),Z1788,Z1788⟩,(R u126 Z2809 126),Z4328⟩,⟨⟨(R u84 Z903 84),(R Z5394 u109 109),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2022 71),Z6752,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3033 57),Z4516⟩⟩,⟨⟨⟨Z87,Z4934,Z87,Z87⟩,⟨(R u84 Z1215 84),(R Z5551 u109 109),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7264,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3716⟩,⟨⟨(R u71 Z367 71),Z5019,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1555,(R Z5665 u100 100),Z1555,Z1555⟩,⟨Z2645,Z7808,Z2645,Z2645⟩,Z4096⟩,⟨⟨(R u7 Z719 7),Z5318,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1826,Z5780,Z1826,Z1826⟩,(R u127 Z2860 127),Z4364⟩,⟨⟨Z958,Z5432,Z958,Z958⟩,⟨(R Z2081 u100 100),Z6828,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R Z3120 u92 92) u128 128),Z4564⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4954 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1271 121),(R Z5600 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u127 Z2444 127),Z7375,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3789⟩,⟨⟨(R u76 Z469 76),Z5042,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1606,(R Z5691 u100 100),Z1606,Z1606⟩,Z2674,Z4244⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z5348,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1874,(R Z5817 u109 109),Z1874,Z1874⟩,Z2914,Z4434⟩,⟨⟨Z1025,(R Z5451 u100 100),Z1025,Z1025⟩,⟨Z2177,Z6874,Z2177,Z2177⟩,Z3351,Z4614⟩⟩,⟨⟨⟨Z290,(R Z4979 u100 100),Z290,Z290⟩,⟨(R (R Z1340 u92 92) u94 94),Z5619,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u121 Z2542 121),Z7605,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3837⟩,⟨⟨(R Z514 u12 12),Z5215,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1712,(R Z5725 u109 109),Z1712,Z1712⟩,(R (R Z2743 u54 54) u61 61),(R Z4284 u109 109)⟩,⟨⟨(R u65 Z845 65),Z5373,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1957,Z5845,Z1957,Z1957⟩,(R u121 Z2955 121),Z4463⟩,⟨⟨Z1076,(R Z5473 u109 109),Z1076,Z1076⟩,⟨Z2230,Z6971,Z2230,Z2230⟩,Z3428,(R Z4644 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4700,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1163 71),Z5504,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2274,Z7225,Z2274,Z2274⟩,Z3596⟩,⟨⟨(R u71 Z329 71),(R Z5004 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5644,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2611,Z7683,Z2611,Z2611⟩,Z4070⟩,⟨⟨Z609,Z5275,Z609,Z609⟩,⟨(R Z1813 u100 100),(R Z5765 u109 109),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u126 Z2816 126),(R Z4338 u109 109)⟩,⟨⟨Z907,Z5399,Z907,Z907⟩,⟨Z2042,Z6759,Z2042,Z2042⟩,(R u121 Z3047 121),Z4528⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4940 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1223,Z5570,Z1223,Z1223⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7273,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3757⟩,⟨⟨(R u1 Z389 1),Z5027,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1584,(R Z5669 u100 100),Z1584,Z1584⟩,⟨Z2660,Z7823,Z2660,Z2660⟩,Z4112⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5322,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1830,Z5786,Z1830,Z1830⟩,(R u127 Z2865 127),(R Z4390 u109 109)⟩,⟨⟨(R u84 Z1000 84),Z5436,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u57 Z2089 57),Z6834,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u127 Z3254 127),Z4578⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4958 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1279 121),Z5605,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2479 u16 16) u64 64),Z7521,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3805⟩,⟨⟨Z476,Z5049,Z476,Z476⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5699 u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2683,Z4262⟩,⟨⟨(R u80 Z798 80),(R Z5354 u100 100),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1900,(R Z5821 u109 109),Z1900,Z1900⟩,(R Z2926 u128 128),Z4442⟩,⟨⟨Z1032,(R Z5456 u109 109),Z1032,Z1032⟩,⟨(R Z2188 u110 110),Z6909,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3357,(R Z4624 u109 109)⟩⟩,⟨⟨⟨Z295,(R Z4983 u109 109),Z295,Z295⟩,⟨(R u28 Z1349 28),Z5623,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u121 Z2550 121),Z7615,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3858⟩,⟨⟨(R u76 Z526 76),Z5238,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1744,Z5735,Z1744,Z1744⟩,Z2758,Z4294⟩,⟨⟨(R u65 Z856 65),Z5377,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1974 u110 110),Z5855,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z2962 121),(R Z4476 u100 100)⟩,⟨⟨Z1088,(R Z5481 u109 109),Z1088,Z1088⟩,⟨Z2240,Z6978,Z2240,Z2240⟩,Z3498,Z4655⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4667,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R Z5486 u109 109),Z1114,Z1114⟩,⟨Z2245,Z7016,Z2245,Z2245⟩,Z3528⟩,⟨⟨(R u7 Z317 7),Z4988,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1390 u92 92),(R Z5629 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7637,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3863⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z5247 u100 100),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1758,Z5744,Z1758,Z1758⟩,(R Z2769 u125 125),Z4306⟩,⟨⟨(R u84 Z891 84),Z5384,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u71 Z2010 71),Z6022,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4492 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4716,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1172 71),(R Z5522 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2284 76),Z7239,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3642⟩,⟨⟨(R u7 Z335 7),Z5010,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5655 u100 100) u109 109),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2623,Z7713,Z2623,Z2623⟩,Z4083⟩,⟨⟨(R Z647 u109 109),Z5293,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1819,Z5771,Z1819,Z1819⟩,Z2852,Z4348⟩,⟨⟨(R Z938 u20 20),Z5406,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2070,Z6809,Z2070,Z2070⟩,(R u121 Z3058 121),Z4548⟩⟩,⟨⟨⟨Z141,Z4945,Z141,Z141⟩,⟨Z1235,(R (R Z5590 u100 100) u109 109),Z1235,Z1235⟩,⟨Z2401,Z7332,Z2401,Z2401⟩,Z3778⟩,⟨⟨(R u65 Z424 65),(R Z5033 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1591,(R (R Z5680 u100 100) u109 109),Z1591,Z1591⟩,⟨Z2665,Z7844,Z2665,Z2665⟩,Z4194⟩,⟨⟨(R u71 Z748 71),Z5341,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1835,(R Z5794 u109 109),Z1835,Z1835⟩,Z2878,Z4414⟩,⟨⟨(R (R u84 Z1017 84) u92 92),(R Z5443 u100 100),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u121 Z2123 121),Z6858,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z4592 u109 109)⟩⟩,⟨⟨⟨Z263,Z4964,Z263,Z263⟩,⟨(R u28 Z1291 28),Z5611,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2507,Z7572,Z2507,Z2507⟩,Z3827⟩,⟨⟨(R u76 Z482 76),Z5198,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u65 Z1695 65),Z5711,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u84 Z2701 84),Z4270⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5360 u100 100),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R Z1923 u109 109),(R Z5830 u109 109),(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u57 Z2941 57),Z4451⟩,⟨⟨Z1062,(R Z5465 u109 109),Z1062,Z1062⟩,⟨Z2207,Z6920,Z2207,Z2207⟩,Z3384,(R Z4632 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4676,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1127 u94 94),Z5491,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2253,Z7046,Z2253,Z2253⟩,Z3563⟩,⟨⟨(R u71 Z321 71),(R (R Z4994 u100 100) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z1395 28),Z5634,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2592,Z7654,Z2592,Z2592⟩,Z3881⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z5265,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R Z1762 u100 100),Z5754,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u126 Z2803 126),Z4319⟩,⟨⟨Z899,(R Z5391 u109 109),Z899,Z899⟩,⟨(R u71 Z2018 71),Z6719,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3021 57),(R Z4504 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4927,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1197,Z5544,Z1197,Z1197⟩,⟨Z2310,Z7260,Z2310,Z2310⟩,Z3689⟩,⟨⟨(R u71 Z363 71),Z5015,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1499 u125 125),(R Z5661 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2637,Z7798,Z2637,Z2637⟩,(R Z4092 u109 109)⟩,⟨⟨(R u80 Z679 80),(R Z5315 u100 100),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1823,Z5776,Z1823,Z1823⟩,Z2857,Z4360⟩,⟨⟨(R u84 Z948 84),Z5415,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2077 u100 100),Z6823,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R Z3092 u58 58) u64 64),(R Z4559 u109 109)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4949,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u121 Z1265 121),(R Z5595 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2434,Z7344,Z2434,Z2434⟩,Z3784⟩,⟨⟨Z436,Z5038,Z436,Z436⟩,⟨(R u127 Z1597 127),(R Z5687 u100 100),(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2669,(R Z4224 u109 109)⟩,⟨⟨(R u80 Z787 80),Z5345,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1839,Z5805,Z1839,Z1839⟩,Z2905,Z4428⟩,⟨⟨(R (R u84 Z1021 84) u92 92),(R Z5447 u100 100),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u46 Z2154 46),Z6865,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3319,Z4603⟩⟩,⟨⟨⟨Z271,Z4972,Z271,Z271⟩,⟨(R (R Z1336 u92 92) u94 94),Z5615,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u121 Z2535 121),Z7598,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3832⟩,⟨⟨Z486,Z5202,Z486,Z486⟩,⟨(R u65 Z1703 65),(R Z5717 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2713 u100 100),Z4278⟩,⟨⟨(R u1 Z823 1),Z5366,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1931,Z5840,Z1931,Z1931⟩,(R u121 Z2951 121),Z4458⟩,⟨⟨Z1073,Z5469,Z1073,Z1073⟩,⟨Z2222,Z6951,Z2222,Z2222⟩,Z3390,(R Z4640 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4695,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1148 7),Z5497,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2269,Z7215,Z2269,Z2269⟩,Z3591⟩,⟨⟨(R u71 Z326 71),(R Z4999 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),Z5640,(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,⟨Z2607,Z7669,Z2607,Z2607⟩,Z4058⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5270,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1803,(R Z5762 u109 109),Z1803,Z1803⟩,(R u126 Z2812 126),Z4330⟩,⟨⟨(R u84 Z904 84),(R Z5395 u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2023 71),Z6755,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3034 57),(R Z4523 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4935,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1219 84),Z5556,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7265,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3718⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5021 u109 109),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1556,(R Z5666 u100 100),Z1556,Z1556⟩,⟨Z2647,Z7809,Z2647,Z2647⟩,Z4098⟩,⟨⟨(R u7 Z723 7),(R Z5319 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1827,Z5781,Z1827,Z1827⟩,(R u127 Z2862 127),Z4370⟩,⟨⟨Z969,Z5433,Z969,Z969⟩,⟨(R Z2082 u100 100),Z6830,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R Z3121 u92 92),Z4568⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4955,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1274 121),Z5601,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u127 Z2446 127),Z7505,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3800⟩,⟨⟨(R u76 Z470 76),Z5044,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1611 28),(R Z5693 u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2677,Z4248⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z5349,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1879,(R Z5818 u109 109),Z1879,Z1879⟩,Z2916,Z4436⟩,⟨⟨Z1027,(R Z5452 u100 100),Z1027,Z1027⟩,⟨(R Z2183 u110 110),Z6875,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3352,Z4616⟩⟩,⟨⟨⟨Z291,Z4980,Z291,Z291⟩,⟨Z1341,Z5620,Z1341,Z1341⟩,⟨(R u121 Z2544 121),Z7610,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3839⟩,⟨⟨Z519,Z5228,Z519,Z519⟩,⟨Z1724,(R Z5727 u109 109),Z1724,Z1724⟩,(R (R Z2744 u54 54) u61 61),Z4286⟩,⟨⟨(R u65 Z847 65),(R Z5374 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1963,Z5848,Z1963,Z1963⟩,(R u121 Z2956 121),Z4464⟩,⟨⟨Z1077,Z5474,Z1077,Z1077⟩,⟨Z2237,Z6973,Z2237,Z2237⟩,Z3430,Z4650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4702,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1165 71),Z5506,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2275 76),Z7226,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3613⟩,⟨⟨(R u71 Z330 71),Z5005,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5645,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2612,Z7698,Z2612,Z2612⟩,Z4072⟩,⟨⟨Z621,Z5278,Z621,Z621⟩,⟨(R Z1814 u100 100),(R Z5766 u109 109),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u126 Z2818 126),(R Z4340 u109 109)⟩,⟨⟨Z908,Z5400,Z908,Z908⟩,⟨Z2047,Z6767,Z2047,Z2047⟩,(R u121 Z3048 121),Z4535⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4941,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1225 84),Z5575,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7274,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3762⟩,⟨⟨(R u1 Z398 1),(R Z5029 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1585,(R Z5670 u100 100),Z1585,Z1585⟩,⟨Z2661,Z7824,Z2661,Z2661⟩,Z4114⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5323,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1831,(R Z5789 u109 109),Z1831,Z1831⟩,(R u127 Z2866 127),(R Z4392 u109 109)⟩,⟨⟨(R u84 Z1002 84),Z5437,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u57 Z2095 57),Z6838,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 Z3255 127),Z4580⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4959,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1280 121),Z5606,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u80 Z2487 80),Z7532,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3806⟩,⟨⟨(R u76 Z478 76),Z5051,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u1 Z1672 1),(R Z5700 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2692 u20 20),Z4263⟩,⟨⟨(R u80 Z799 80),(R (R Z5355 u100 100) u109 109),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1903,(R Z5825 u109 109),Z1903,Z1903⟩,(R Z2928 u128 128),Z4444⟩,⟨⟨Z1038,Z5457,Z1038,Z1038⟩,⟨Z2196,Z6910,Z2196,Z2196⟩,Z3359,(R Z4626 u109 109)⟩⟩,⟨⟨⟨Z296,Z4984,Z296,Z296⟩,⟨Z1355,(R Z5625 u109 109),Z1355,Z1355⟩,⟨(R u121 Z2551 121),Z7616,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3859⟩,⟨⟨(R u76 Z529 76),(R Z5239 u109 109),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1746,Z5736,Z1746,Z1746⟩,Z2761,Z4295⟩,⟨⟨Z859,Z5379,Z859,Z859⟩,⟨(R Z1975 u110 110),Z5858,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2963 121),(R (R Z4482 u100 100) u109 109)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5482 u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2241,Z6983,Z2241,Z2241⟩,Z3503,Z4656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21377 ok21377)
