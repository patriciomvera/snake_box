import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s37073 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391803) (lf 999906875724562494) (lf 90117)) (node (lf 55528357404707) (lf 7896026204447548293148) (lf 55528357404707) (lf 55528357404707)) (node (lf 46734143692867) (lf 1026937269984591944) (lf 46734143692867) (lf 46734143692867)) (node (lf 1603336999258325028) (lf 7231817308207136849932) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1269899) (lf 3391851) (lf 1269899) (lf 1269899)) (node (lf 102816082665643) (lf 1116987273641525292) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314800843) (lf 9150621008329054142554) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121032777) (lf 81368021467156) (lf 8121032777) (lf 8121032777))) (node (node (lf 10403111059) (lf 1116987274916986924) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 8486529193584326639668) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 1103509465611436106) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 6125057707475405668378) (lf 2023635) (lf 2023635))) (node (node (lf 102814874558611) (lf 981896874993221643) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524816023605) (lf 7896161328929044070458) (lf 66524816023605) (lf 66524816023605)) (node (lf 122610379350219) (lf 7231871349203642138632) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227913) (lf 765703200279183398) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3342663) (lf 8560289158177139441734) (lf 1335431)) (node (lf 1026915284114751620) (lf 85769423749148) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840311429) (lf 125351842578504) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616103) (lf 6493992581253686394892) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112710479093893) (lf 3539315) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131661) (lf 1053936878321745964) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980237) (lf 1103472077786349576) (lf 13758980237) (lf 13758980237)) (node (lf 131407546245291) (lf 7453313349478921994260) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 117108525670547) (lf 864791193073483830) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388643) (lf 8412580088802280210486) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834291348) (lf 8559919828922833928200) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986667575) (lf 8560199061995336056858) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279039888305635348) (lf 1117009263874179083) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 34638576050203) (lf 918839882200711232) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810637) (lf 828737102388068360) (lf 1810637) (lf 1810637)) (node (lf 3195157) (lf 7305793449980110340134) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 9150611967044938924060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768159698950) (lf 9150611993433217990732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526599) (lf 6789194529629104635916) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695889) (lf 136348770959367) (lf 1695889) (lf 1695889)) (node (lf 130304007577765) (lf 9150422829054728552500) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 1103490770289606676) (lf 7449862223) (lf 7449862223)) (node (lf 1067481769849749676) (lf 1044917583901622294) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84023517546408279781031942) (lf 102263910432826) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098979476296319124) (lf 8486466144289054965814) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122609976533143) (lf 7969669054559328321544) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543862660726840) (lf 891813885987192864) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 4228112411) (lf 1053967664244621323) (lf 4228112411) (lf 4228112411)) (node (lf 96111964126363120197550110) (lf 8043735284817523802176) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1827023) (lf 8560181037701221892104) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 8560172049193664806954) (lf 3490077) (lf 3490077)))) (node (node (node (lf 188423) (lf 3162463) (lf 188423) (lf 188423)) (node (lf 7046733833) (lf 9150404810258172526636) (lf 7046733833) (lf 7046733833)) (node (lf 12101532535098123534404) (lf 9150621005030519259220) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 57731273498697) (lf 5682272796012252938260) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288473609) (lf 1116978478823964700) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 98963563282484) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 1103509463061299236) (lf 6107603027) (lf 6107603027)) (node (lf 62129856913457) (lf 1044917583901868054) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14563844233) (lf 116553870278663) (lf 14563844233) (lf 14563844233)) (node (lf 135802102669463) (lf 8633941019886220738618) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384981) (lf 882780298318970888) (lf 14564384981) (lf 14564384981)) (node (lf 16510730462) (lf 8560054952304818077732) (lf 16510730462) (lf 16510730462))) (node (node (lf 6644080675) (lf 1117021359777448042) (lf 6644080675) (lf 6644080675)) (node (lf 1597507) (lf 9150566950839874437184) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 7231790286609372577804) (lf 15504023779) (lf 15504023779)) (node (lf 3309867) (lf 891813885987242040) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286731) (lf 3522875) (lf 7969885260326791331908) (lf 286731)) (node (lf 6778429477) (lf 837755300114546716) (lf 6778429477) (lf 6778429477)) (node (lf 55530505183301) (lf 981902372551442504) (lf 55530505183301) (lf 55530505183301)) (node (lf 125909316706469) (lf 8559982881516640485388) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 42333143965709) (lf 3539307) (lf 42333143965709) (lf 42333143965709)) (node (lf 129205167038635) (lf 9150539918246993887276) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058124478226456714) (lf 1035953266137808996) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15638249700) (lf 999880487445200916) (lf 15638249700) (lf 15638249700))) (node (node (lf 14161240211) (lf 98960878764043) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544912) (lf 9150620987438333214772) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531270608053633044) (lf 5460866824533992112136) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1728691) (lf 6789149501329412243482) (lf 1728691) (lf 1728691))) (node (node (lf 120409073901723) (lf 1053954470104891403) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416639157) (lf 8412679170193105797178) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066907) (lf 8560036922513145774088) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 7969786164642314584102) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3195211) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 7896161312436369653788) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 1117019159478976584) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029808136231) (lf 6789149493632830849036) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046280383705464964) (lf 3424633) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1351106279510458404) (lf 7084369478396991160372) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15906480325) (lf 1103492968507588616) (lf 15906480325) (lf 15906480325)) (node (lf 131407411765419) (lf 8560172037099036901396) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14295474325) (lf 100064618741814) (lf 14295474325) (lf 14295474325)) (node (lf 6863008549520194945170) (lf 9150449851752004452406) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106488855) (lf 6493920521460625080328) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130743) (lf 891802890870751264) (lf 16712130743) (lf 16712130743))) (node (node (lf 86322065875085) (lf 117656804786262) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414162721943142426) (lf 1026926274868215872) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832738461) (lf 8560117987306438590472) (lf 14832738461) (lf 14832738461)) (node (lf 3227927) (lf 7969885243834116915238) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9463472261) (lf 3539285) (lf 9463472261) (lf 9463472261)) (node (lf 7046750245) (lf 9150638988642703196188) (lf 7046750245) (lf 7046750245)) (node (lf 1035945575865442438) (lf 9150639015030982262860) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805726941351) (lf 8560081960708442816524) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302663) (lf 864776894657298443) (lf 1302663) (lf 1302663)) (node (lf 1062946280693907620) (lf 7896071253637961613364) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1958095) (lf 1103489670912180246) (lf 1958095) (lf 1958095)) (node (lf 62129856897071) (lf 8560027923010472411158) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14429708439) (lf 105562444988480) (lf 14429708439) (lf 14429708439)) (node (lf 34638441930791) (lf 9150566945342316298294) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571222) (lf 6051225685288554807304) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1121531563521802424) (lf 972885277557686304) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10671579287) (lf 1117018059967332363) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 954868681635692608) (lf 1581121) (lf 1581121)) (node (lf 14967070879) (lf 8191327221019652587528) (lf 14967070879) (lf 14967070879)) (node (lf 3244321) (lf 7453313364872084783152) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1237127) (lf 3342687) (lf 1237127) (lf 1237127)) (node (lf 7046897673) (lf 7822284272944942678060) (lf 7046897673) (lf 7046897673)) (node (lf 50033081294923) (lf 981902374027870294) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584161895) (lf 6125012668180596998164) (lf 7584161895) (lf 7584161895))) (node (node (lf 1187981) (lf 94567060275244) (lf 1187981) (lf 1187981)) (node (lf 11879702695) (lf 918833287546896436) (lf 11879702695) (lf 11879702695)) (node (lf 6107586627) (lf 1103503965637296166) (lf 6107586627) (lf 6107586627)) (node (lf 974947) (lf 8191246163922941165590) (lf 974947) (lf 974947))) (node (node (lf 118757323341960) (lf 126453166161992) (lf 118757323341960) (lf 118757323341960)) (node (lf 1107986675685277846) (lf 954865381221662778) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16711885013) (lf 6125057697579801018376) (lf 16711885013) (lf 16711885013)) (node (lf 3162371) (lf 7453277329477995986980) (lf 3162371) (lf 3162371))) (node (node (lf 11208532131) (lf 136348770959472) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 9150620994035402981440) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 8191020978444014092300) (lf 15772475619) (lf 15772475619)) (node (lf 3457325) (lf 8560172056890246201400) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 8560199085085080240196) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 7896071240443822080028) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042021381) (lf 117655261069384) (lf 55531042021381) (lf 55531042021381)) (node (lf 130307497435301) (lf 765688905285763084) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81000833945388945089052676) (lf 3408241) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167022243) (lf 9150548925446248644652) (lf 129205167022243) (lf 129205167022243)) (node (lf 42336231399437) (lf 1117018059967430756) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 6494001592850987663380) (lf 1925227) (lf 1925227))) (node (node (lf 29139004465157) (lf 1026919677798285323) (lf 29139004465157) (lf 29139004465157)) (node (lf 3691421747) (lf 7822257256844736544822) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 6124949611188743929864) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007253) (lf 8781397861293667696666) (lf 2007253) (lf 2007253))) (node (node (lf 8043618172539944263818) (lf 1117004867103031372) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711622839) (lf 9150566947541339553850) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253867162) (lf 7305676339897124077576) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326221) (lf 7305739406784581795878) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 9150539909450900865052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 8043735291414593568844) (lf 1630279) (lf 1630279)) (node (lf 128108608643271) (lf 8191102043237306908684) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385041) (lf 3539321) (lf 385041) (lf 385041)) (node (lf 1351106279510409228) (lf 8043600170231632674868) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121509793800333) (lf 1103472078054785036) (lf 121509793800333) (lf 121509793800333)) (node (lf 1062978719843958954) (lf 8191327227616722354196) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 99516339626117) (lf 1116992771199516683) (lf 99516339626117) (lf 99516339626117)) (node (lf 11363446580124630417428) (lf 1053942375476953142) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 103367511405016791359471638) (lf 8559955857719852957704) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781975) (lf 882796790993436704) (lf 16577781975) (lf 16577781975))) (node (node (lf 990878240020267148) (lf 1117010364661170262) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12550750362) (lf 1116998268757803072) (lf 12550750362) (lf 12550750362)) (node (lf 1576312102422429726) (lf 972852292208803848) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3162395) (lf 6789194546121779052586) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000375941) (lf 3277145) (lf 10000375941) (lf 10000375941)) (node (lf 3825524745) (lf 7084360466799689891884) (lf 3825524745) (lf 3825524745)) (node (lf 40136939708425) (lf 9150548947436481200212) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266394278) (lf 999876089398935564) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695903) (lf 963856091224653852) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 8633941016587685855284) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 134703328296992) (lf 14966972615) (lf 14966972615)) (node (lf 131407411994831) (lf 8560036930209727168534) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7896026205551422750854) (lf 105562176880704) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 9150620988537844842550) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 7305604282303086018568) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007261) (lf 6494001601647080685604) (lf 2007261) (lf 2007261))) (node (node (lf 1297054836638056464) (lf 126453166243942) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 4362592289) (lf 8486466149786613104704) (lf 4362592289) (lf 4362592289)) (node (lf 1810649) (lf 5682263784414951669772) (lf 1810649) (lf 1810649)) (node (lf 3309863) (lf 7453367408067613327408) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205138888510980100) (lf 3424613) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10920940896786848186376) (lf 8633941012189639344172) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 99740291179273090748661770) (lf 1035945569556414550) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454227529) (lf 7231817312605183361044) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1204243) (lf 981879282806915083) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 954862084565925940) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1103490772705525816) (lf 14295916739) (lf 14295916739)) (node (lf 811059) (lf 765696601867157530) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 9060614216) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 1035930175722291258) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 7231862342004387381256) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 8560118002699601379364) (lf 3260675) (lf 3260675))) (node (node (lf 11476983971) (lf 774704905331245084) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 954875276826345544) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 7231799293808627335180) (lf 15772442787) (lf 15772442787)) (node (lf 3391797) (lf 8191246182614638837816) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 8560289157077627813956) (lf 1335429)) (node (lf 125905692565637) (lf 954848888547246108) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311491) (lf 119854284357704) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 882782497342226444) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 95118293082253) (lf 3391859) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633913990596238000266) (lf 1026915280557473836) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 182524098150412) (lf 1103458883646619656) (lf 182524098150412) (lf 182524098150412)) (node (lf 1630363545428901930) (lf 8560036929110215540756) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10182981046450943836164) (lf 98965375549492) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550840499) (lf 7527136373262611120182) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834406084) (lf 630578718783406088) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147479) (lf 8560054946807259938842) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888236565) (lf 1053958868151468043) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711688377) (lf 9150620990736868098106) (lf 16711688377) (lf 16711688377)) (node (lf 14832853205) (lf 7305703361494888349704) (lf 14832853205) (lf 14832853205)) (node (lf 3260687) (lf 8560118003799113007142) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 2483101701) (lf 2483101701)) (node (lf 819750800901554310) (lf 981870488190664732) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98530627489893313900199942) (lf 9150548943038434689100) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 6789167508031340363788) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187979) (lf 3383707) (lf 1187979) (lf 1187979)) (node (lf 95119232770189) (lf 7084387492795500675124) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 1103472078591655956) (lf 6375989323) (lf 6375989323)) (node (lf 15906726061) (lf 6051225692985136201750) (lf 15906726061) (lf 15906726061))) (node (node (lf 1237015) (lf 963872584167505978) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 9150503894947532996662) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 6789077433839769534472) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121032793) (lf 891806189405683744) (lf 8121032793) (lf 8121032793))) (node (node (lf 2214846487) (lf 119854284357643) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244527) (lf 8486421113790339317824) (lf 35738356244527) (lf 35738356244527)) (node (lf 1827035) (lf 8191237149027105013768) (lf 1827035) (lf 1827035)) (node (lf 3293467) (lf 7305739408983605051434) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 13221666949) (lf 13221666949)) (node (lf 3288637449) (lf 810742498443296812) (lf 3288637449) (lf 3288637449)) (node (lf 57730333745221) (lf 9150566961834990714964) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870067985174806694) (lf 7969885229540465754124) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1140957193) (lf 85769423388683) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 954862082686779444) (lf 7449485359) (lf 7449485359)) (node (lf 1679505) (lf 1103483074781839396) (lf 1679505) (lf 1679505)) (node (lf 16040911055) (lf 828744798969462806) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416376969) (lf 1116998269764829248) (lf 12416376969) (lf 12416376969)) (node (lf 101717107957927) (lf 864793387868880954) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549287205854937160) (lf 765686706262507528) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16510730462) (lf 8560036937906308562980) (lf 16510730462) (lf 16510730462))) (node (node (lf 1335331) (lf 128650377510923) (lf 1335331) (lf 1335331)) (node (lf 1581240) (lf 8412697187890150195264) (lf 1581240) (lf 1581240)) (node (lf 7181475939) (lf 6272559594774731063308) (lf 7181475939) (lf 7181475939)) (node (lf 3162411) (lf 8560181059691454447664) (lf 3162411) (lf 3162411)))) (node (node (node (lf 221195) (lf 3359079) (lf 221195) (lf 221195)) (node (lf 58827831861283) (lf 963864884029227052) (lf 58827831861283) (lf 58827831861283)) (node (lf 120410282221763) (lf 1117010363386036310) (lf 120410282221763) (lf 120410282221763)) (node (lf 7047258185) (lf 738671705165398036) (lf 7047258185) (lf 7047258185))) (node (node (lf 10134659219) (lf 94567329038380) (lf 10134659219) (lf 10134659219)) (node (lf 4362477613) (lf 963869283820683316) (lf 4362477613) (lf 4362477613)) (node (lf 14430134419) (lf 1103500669115629636) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 891797393312579610) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957989897410068490) (lf 136348502523976) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362543159) (lf 7822338323837052616762) (lf 4362543159) (lf 4362543159)) (node (lf 1558297154224275530) (lf 6272640657369000624136) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3514795) (lf 7969885242734605287460) (lf 3514795) (lf 3514795))) (node (node (lf 15235113123) (lf 9150395794262824747036) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 112157702848584) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 6272586616372495335436) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522869) (lf 8560289150480558047288) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 548869) (lf 3440955) (lf 1044942872669356094) (lf 548869)) (node (lf 3557138469) (lf 819740901605031964) (lf 3557138469) (lf 3557138469)) (node (lf 55530236715075) (lf 1035944469373550664) (lf 55530236715075) (lf 55530236715075)) (node (lf 1603338648727093284) (lf 7305604284502109274124) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1400971) (lf 3441003) (lf 1400971) (lf 1400971)) (node (lf 129204361732267) (lf 918828889500385324) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314768067) (lf 1053962167089184858) (lf 129207314768067) (lf 129207314768067)) (node (lf 136904835916005) (lf 882786895388737556) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12013723795) (lf 864790093561856052) (lf 12013723795) (lf 12013723795)) (node (lf 864788446912544912) (lf 1026919678603984948) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972254741) (lf 1103509466550960216) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 6493992588950267789338) (lf 2023603) (lf 2023603))) (node (node (lf 120407060603027) (lf 981896878281670732) (lf 120407060603027) (lf 120407060603027)) (node (lf 8120639541) (lf 8412670162993851039802) (lf 8120639541) (lf 8120639541)) (node (lf 122610379350171) (lf 7305658325498614562824) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260681) (lf 8560054953404329705510) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3408201) (lf 1597575) (lf 1597575)) (node (lf 1026919682161262724) (lf 1116978477548503068) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377182341) (lf 1117018059967332424) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273252903) (lf 7969732107153134878732) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552966797) (lf 3252619) (lf 112711552966797) (lf 112711552966797)) (node (lf 24741897609229) (lf 9150638997438796218412) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849541) (lf 1103483072902791176) (lf 121509793849541) (lf 121509793849541)) (node (lf 130307900137643) (lf 8560117993903508357140) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 117110136283283) (lf 864791188308672523) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388627) (lf 8486367065097252634678) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 5682263782215928414216) (lf 1761367) (lf 1761367)) (node (lf 2040055) (lf 8560262112390119358490) (lf 2040055) (lf 2040055))) (node (node (lf 1279039888305635340) (lf 1026938369496236043) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 32439015923739) (lf 954868679756546112) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810589) (lf 7305739390291907379208) (lf 1810589) (lf 1810589)) (node (lf 3227925) (lf 7969876236634862157862) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 2483200005) (lf 2483200005)) (node (lf 3288653861) (lf 1035913683719208988) (lf 3288653861) (lf 3288653861)) (node (lf 963883583311200390) (lf 1035940071998275660) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407143526567) (lf 7231916387398939181068) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302667) (lf 774704900767711243) (lf 1302667) (lf 1302667)) (node (lf 130304007577741) (lf 864790089333997620) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695947) (lf 1103500665894404116) (lf 1695947) (lf 1695947)) (node (lf 1957999) (lf 6125057705276382412822) (lf 1957999) (lf 1957999))) (node (node (lf 12282159251) (lf 1116994970222805003) (lf 12282159251) (lf 12282159251)) (node (lf 1098977826827436180) (lf 963870383332311094) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116066455) (lf 8191029983444245594120) (lf 135804116066455) (lf 135804116066455)) (node (lf 136904835801273) (lf 1044936275599491104) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6375596059) (lf 125351842578443) (lf 6375596059) (lf 6375596059)) (node (lf 11732417495893935505438) (lf 8412670166292385923136) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1826975) (lf 8781541966586139164680) (lf 1826975) (lf 1826975)) (node (lf 3522845) (lf 8560199070791429079082) (lf 3522845) (lf 3522845)))) (node (node (node (lf 319495) (lf 3211615) (lf 319495) (lf 319495)) (node (lf 3825606665) (lf 837764096207568940) (lf 3825606665) (lf 3825606665)) (node (lf 12101532535098123534344) (lf 1053958868554301524) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7047274597) (lf 7231799298206673846292) (lf 7047274597) (lf 7047274597))) (node (node (lf 3288604689) (lf 810742494416699403) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 1116991671688036404) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 1103483074916057126) (lf 6107619411) (lf 6107619411)) (node (lf 7584210993) (lf 7969876227838769135638) (lf 7584210993) (lf 7584210993))) (node (node (lf 14564139157) (lf 116557561364552) (lf 14564139157) (lf 14564139157)) (node (lf 100617327796375) (lf 864793390553235514) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885015) (lf 909801896485847048) (lf 16711885015) (lf 16711885015)) (node (lf 991345) (lf 6789194542823244169252) (lf 991345) (lf 991345))) (node (node (lf 2886000675) (lf 136347495825415) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 1026926275673751616) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 7305577262904345001996) (lf 15772459235) (lf 15772459235)) (node (lf 3375405) (lf 1044936275599540280) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548875) (lf 3162431) (lf 8191246189211708604484) (lf 548875)) (node (lf 55528894341157) (lf 9150422815860589019164) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 1026938369496236104) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307766132933) (lf 8781343810401557757964) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 42333143932933) (lf 3260783) (lf 42333143932933) (lf 42333143932933)) (node (lf 102816082649251) (lf 8043744281021662281772) (lf 102816082649251) (lf 102816082649251)) (node (lf 8634058123378647646346) (lf 9150621013826612281444) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136355080093924) (lf 6493992585651732906004) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 7748434236364146507923) (lf 918833285130780683) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995960976) (lf 1053941276368257076) (lf 105564995960976) (lf 105564995960976)) (node (lf 1531272257522401300) (lf 5682227753418909384712) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1108019663920054450) (lf 7231871359099246788634) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120409073868947) (lf 112157702848523) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614297269) (lf 963872582355566650) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245001371) (lf 8781397851398063046664) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 8560081975002093977638) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (node (lf 3691372583) (lf 8043735265026314502172) (lf 3691372583) (lf 3691372583)) (node (lf 1026937276495052932) (lf 128650377510984) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214782563847118798918) (lf 7231871351402665394188) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7527046286980976582794) (lf 3449251) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11068262641749675245580) (lf 819754093060210740) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13758931085) (lf 1103500665089097736) (lf 13758931085) (lf 13758931085)) (node (lf 1071986469458690250) (lf 8191246162823429537812) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 12147925125) (lf 100063074762763) (lf 12147925125) (lf 12147925125)) (node (lf 1482805) (lf 918834384642572342) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 7231790284410349322248) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023655) (lf 1044925280483049504) (lf 2023655) (lf 2023655))) (node (node (lf 86321998758028) (lf 117657073221718) (lf 86321998758028) (lf 86321998758028)) (node (lf 102816351084699) (lf 1035933474257174592) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 882780298319216648) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 8560181054193896308774) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (node (lf 3825606695) (lf 1116978477548830748) (lf 3825606695) (lf 3825606695)) (node (lf 8486466157489704943750) (lf 1117004865827897420) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 7305739392490930634764) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433735) (lf 85771235688476) (lf 1433735) (lf 1433735)) (node (lf 1062946280693907596) (lf 8043645206227906461748) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893198023) (lf 1103509462121775126) (lf 13893198023) (lf 13893198023)) (node (lf 13503521126143398363182) (lf 6494001593950499291158) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14429905047) (lf 954868679756480523) (lf 14429905047) (lf 14429905047)) (node (lf 34638441930775) (lf 1026920778115612726) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076770979996205891734) (lf 6125012661583527231496) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9187586568371679461560) (lf 1044942872669356064) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14966579355) (lf 1117018061242564708) (lf 14966579355) (lf 14966579355)) (node (lf 35738356228129) (lf 9150539929242110165056) (lf 35738356228129) (lf 35738356228129)) (node (lf 14967087321) (lf 8560262102494514708488) (lf 14967087321) (lf 14967087321)) (node (lf 3277089) (lf 7969822198936891752496) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 10920940896786848202788) (lf 7896071249239915102252) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 50032947060803) (lf 9150566962934502342742) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121032807) (lf 6272586620770541846548) (lf 8121032807) (lf 8121032807))) (node (node (lf 11879456905) (lf 918828887084204043) (lf 11879456905) (lf 11879456905)) (node (lf 16040468655) (lf 9150503893848021368884) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 1103509463195516966) (lf 6107586579) (lf 6107586579)) (node (lf 974931) (lf 8560262110191096102934) (lf 974931) (lf 974931))) (node (node (lf 118759605059732) (lf 128651921014856) (lf 118759605059732) (lf 118759605059732)) (node (lf 9076626847213796245654) (lf 963872580610621498) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777877) (lf 6272631650169745866760) (lf 1777877) (lf 1777877)) (node (lf 3187075) (lf 7969786163542802956324) (lf 3187075) (lf 3187075))) (node (node (lf 11476967587) (lf 6641602571436743295004) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 1053947873438023744) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 8559955859918876213260) (lf 15504007363) (lf 15504007363)) (node (lf 3506477) (lf 8781532985775163473976) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 8781560013969997512772) (lf 1106053)) (node (lf 125906229436579) (lf 8412580074508629049372) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926090784102505085681668) (lf 1117010363385823304) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041039229124) (lf 792710503452639244) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6862972516324592599178) (lf 981879284283686956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 182524098199620) (lf 9150639029324633423974) (lf 182524098199620) (lf 182524098199620)) (node (lf 61030076604459) (lf 6789149498030877360148) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46732801187861) (lf 1053941275965161483) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 837769593765707830) (lf 3959857203) (lf 3959857203)) (node (lf 121510599237829) (lf 6272523563778688778248) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007221) (lf 6494019610548032061466) (lf 2007221) (lf 2007221))) (node (node (lf 8043618171440365453450) (lf 981901273039798283) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526453) (lf 8486529196882861523002) (lf 12953526453) (lf 12953526453)) (node (lf 999920078253801626) (lf 6789194527430081380360) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162383) (lf 7453313359374526644262) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3375437) (lf 1089541) (lf 1089541)) (node (lf 127005338427555) (lf 8043744272225569259548) (lf 127005338427555) (lf 127005338427555)) (node (lf 47834058006599) (lf 954875278705459276) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608643239) (lf 8560036924712169029644) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 647185) (lf 3187075) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 8412535051706494795828) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 1103475376589717516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1071985919098699946) (lf 8560262109091584475156) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 117108525670533) (lf 1116992772475125814) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387137825643986964) (lf 100063074910262) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311441748167) (lf 6051207670890045292552) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781943) (lf 891803990382395424) (lf 16577781943) (lf 16577781943))) (node (node (lf 120956816359564) (lf 1026940568519524363) (lf 120956816359564) (lf 120956816359564)) (node (lf 102816283967642) (lf 7822338327135587500096) (lf 102816283967642) (lf 102816283967642)) (node (lf 1576312102153994270) (lf 999873890375680008) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3195163) (lf 7969786166841337839658) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074117765) (lf 3342681) (lf 11074117765) (lf 11074117765)) (node (lf 7046897703) (lf 7527082324569524437036) (lf 7046897703) (lf 7046897703)) (node (lf 57730333745223) (lf 8412697198885266473044) (lf 57730333745223) (lf 57730333745223)) (node (lf 8781695141208057757862) (lf 7305793435686459179020) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695919) (lf 981870486713761803) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 864790092018352180) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 134703462531104) (lf 16040714439) (lf 16040714439)) (node (lf 131407411994799) (lf 7305703369191469744150) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10134659209) (lf 105560632983563) (lf 10134659209) (lf 10134659209)) (node (lf 65425170161703) (lf 1053942375879884854) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426882133) (lf 8559982879317617229832) (lf 66526426882133) (lf 66526426882133)) (node (lf 1941725) (lf 6789149506826970382372) (lf 1941725) (lf 1941725))) (node (node (lf 1297071879269629980) (lf 1117019159478976519) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 35737953509409) (lf 8634040102376557953088) (lf 35737953509409) (lf 35737953509409)) (node (lf 14899970264) (lf 666609712812425228) (lf 14899970264) (lf 14899970264)) (node (lf 3408169) (lf 7969876242132420296752) (lf 3408169) (lf 3408169)))) (node (node (node (lf 79174032212100) (lf 3457381) (lf 79174032212100) (lf 79174032212100)) (node (lf 1400875) (lf 864785693971841068) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 9150621006130030886998) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584161893) (lf 7305604288900155785236) (lf 7584161893) (lf 7584161893))) (node (node (lf 1543675923) (lf 1026915279751708683) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 9150539922645040398388) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 1103500668310323256) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 828746997589868570) (lf 679987) (lf 679987))) (node (node (lf 50031738724379) (lf 7516782603) (lf 50031738724379) (lf 50031738724379)) (node (lf 35737953558581) (lf 1053944574500208698) (lf 35737953558581) (lf 35737953558581)) (node (lf 52232909905995) (lf 7305649318299359805448) (lf 52232909905995) (lf 52232909905995)) (node (lf 3285391) (lf 1044925280483262500) (lf 3285391) (lf 3285391))) (node (node (lf 12013854883) (lf 9150359765465805717532) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 981896874993221704) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 7453160222693544607756) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 8560181064089500958776) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 8781695121958818873412) (lf 1597573)) (node (lf 125906229436549) (lf 963856087936204828) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182403) (lf 1117012562409111624) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074085041038983332) (lf 891789696731185164) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112710479126669) (lf 3424627) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633913991695749628042) (lf 9150611975841031946284) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13758980293) (lf 1103463281693196296) (lf 13758980293) (lf 13758980293)) (node (lf 1630361895557480490) (lf 8781397857995132813332) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10182981059645083369476) (lf 1116991672695062580) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12148170915) (lf 7822284278442500816950) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834406036) (lf 7453115184498247565320) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147447) (lf 828746997992718362) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888236557) (lf 116555749425163) (lf 18143888236557) (lf 18143888236557)) (node (lf 1116998273120780468) (lf 1053944574903140410) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14832853197) (lf 7453277314084833198088) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 8781478932684030279718) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 9150566931048665137180) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217785703672605851654) (lf 981896876469731404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288199) (lf 7453250294686092181516) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1187975) (lf 85770966892555) (lf 1187975) (lf 1187975)) (node (lf 130303739125925) (lf 7527109350565335220276) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731147) (lf 1103475377126588436) (lf 7449731147) (lf 7449731147)) (node (lf 15906676941) (lf 6272586621870053474326) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256632915856606773254) (lf 981886982677020730) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 99517816152213) (lf 8043735279319965663286) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976631495) (lf 675614715057192968) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121032761) (lf 882802288551657504) (lf 8121032761) (lf 8121032761))) (node (node (lf 4228128799) (lf 119856096477274) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244511) (lf 918839884616663104) (lf 35738356244511) (lf 35738356244511)) (node (lf 14967038159) (lf 8560172030501967134728) (lf 14967038159) (lf 14967038159)) (node (lf 3375389) (lf 7453313361573549899818) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221798021) (lf 3473755) (lf 13221798021) (lf 13221798021)) (node (lf 7046832165) (lf 9150395803058917769260) (lf 7046832165) (lf 7046832165)) (node (lf 48933166948361) (lf 1026937270790029396) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 8560181039900245147660) (lf 1908841) (lf 1908841))) (node (node (lf 2214731789) (lf 85771236016156) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 963869282075738164) (lf 3154468903) (lf 3154468903)) (node (lf 13826097296) (lf 1103489671851704356) (lf 13826097296) (lf 13826097296)) (node (lf 16040911023) (lf 7231952421693516349462) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563860617) (lf 1116998268757737483) (lf 14563860617) (lf 14563860617)) (node (lf 101717107957911) (lf 7822284280641524072506) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549304248486510676) (lf 792708304429383688) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2015470) (lf 6494019616045590200356) (lf 2015470) (lf 2015470))) (node (node (lf 2617548835) (lf 128652189499498) (lf 2617548835) (lf 2617548835)) (node (lf 1581232) (lf 8486484164185122619456) (lf 1581232) (lf 1581232)) (node (lf 6778806339) (lf 6493920523659648335884) (lf 6778806339) (lf 6778806339)) (node (lf 3195179) (lf 7969903263730184568880) (lf 3195179) (lf 3195179)))) (node (node (node (lf 352267) (lf 3408231) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 981879282807144492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206375243971) (lf 1026940569324912730) (lf 129206375243971) (lf 129206375243971)) (node (lf 66528037642313) (lf 747678904554356756) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403094675) (lf 1116987273641295879) (lf 10403094675) (lf 10403094675)) (node (lf 7583703085) (lf 9150548929844295155764) (lf 7583703085) (lf 7583703085)) (node (lf 14698569923) (lf 1103509465208782916) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 909811792090497050) (lf 2007251) (lf 2007251))) (node (node (lf 87421711769747) (lf 136347495497739) (lf 87421711769747) (lf 87421711769747)) (node (lf 66524816023607) (lf 8412634134196832010298) (lf 66524816023607) (lf 66524816023607)) (node (lf 1558297154224275482) (lf 6494001586253917896712) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3383707) (lf 8560181053094384680996) (lf 3383707) (lf 3383707))) (node (node (lf 8338730055520019054755) (lf 6863008536317934354460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 1117004865827602504) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603338648727339076) (lf 6493947545257412608012) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3359031) (lf 8781695115361749106744) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155655) (lf 3473723) (lf 972886377069330494) (lf 155655)) (node (lf 6778363941) (lf 9150404801462079504412) (lf 6778363941) (lf 6778363941)) (node (lf 46734412128323) (lf 116555749425224) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108474425541) (lf 7453178237092054122508) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1663115) (lf 3457387) (lf 1663115) (lf 1663115)) (node (lf 102815948431523) (lf 9150503889449974857772) (lf 102815948431523) (lf 102815948431523)) (node (lf 8043708269824413548682) (lf 9150639022727563657306) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355080093924) (lf 891794094777696276) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14161207443) (lf 864790088797028363) (lf 14161207443) (lf 14161207443)) (node (lf 105564995961004) (lf 9150611980239078457396) (lf 105564995961004) (lf 105564995961004)) (node (lf 1531272257522516036) (lf 1103509466953613406) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1859795) (lf 8560027925209495666714) (lf 1859795) (lf 1859795))) (node (node (lf 120409073885339) (lf 1026932871938015243) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120705081) (lf 954865383100809274) (lf 8120705081) (lf 8120705081)) (node (lf 121510733373595) (lf 7453232278088559411208) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326217) (lf 6789194543922755797030) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3457353) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 918820093407363100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276964839618) (lf 1053968763756265544) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61029808365607) (lf 8560027917512914272268) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 6346382602072256233604) (lf 3375481) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 1116987273641852972) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 1103489669972656136) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411962059) (lf 7305793440084505690132) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10537312389) (lf 954863182198259723) (lf 10537312389) (lf 10537312389)) (node (lf 12550824099) (lf 8633941017687197483062) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 666607513789169672) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130791) (lf 747687700647411744) (lf 16712130791) (lf 16712130791))) (node (node (lf 1279038238836817932) (lf 1035945568885194763) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1414164371814629418) (lf 963875879145504832) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832804045) (lf 7969822176946659196936) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 8191237165519779430438) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 4630683653) (lf 4630683653)) (node (lf 3825524773) (lf 9150620974244193681436) (lf 3825524773) (lf 3825524773)) (node (lf 1035941177349128326) (lf 9150621000632472748108) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 127008828350631) (lf 7305703363693911605260) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433739) (lf 810733698323546123) (lf 1433739) (lf 1433739)) (node (lf 130303739076749) (lf 7527136372163099492404) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695943) (lf 1103509461987557396) (lf 1695943) (lf 1695943)) (node (lf 62129856929895) (lf 6493992586751244533782) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14429642899) (lf 1116994971498381370) (lf 14429642899) (lf 14429642899)) (node (lf 1098979476296204436) (lf 9150548930943806783542) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798002144061571270) (lf 8559964864919107715080) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1121531563521933528) (lf 108856349278240) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 4228112407) (lf 125353654616164) (lf 4228112407) (lf 4228112407)) (node (lf 11732417495893667069982) (lf 8486457142587358347328) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245099727) (lf 7969903241739952013320) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178785) (lf 8560262121186212380714) (lf 3178785) (lf 3178785)))) (node (node (node (lf 581639) (lf 3277151) (lf 581639) (lf 581639)) (node (lf 7046897713) (lf 9150422824656682041388) (lf 7046897713) (lf 7046897713)) (node (lf 12101532535098123517960) (lf 9150639019429028773972) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 66528037642343) (lf 8191029990041315360788) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731940489) (lf 864785690750451723) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 8412634130898297126964) (lf 7449600047) (lf 7449600047)) (node (lf 5839151171) (lf 1103489671985922086) (lf 5839151171) (lf 5839151171)) (node (lf 7584161841) (lf 8191237156723686408214) (lf 7584161841) (lf 7584161841))) (node (node (lf 14564139145) (lf 117657073008712) (lf 14564139145) (lf 14564139145)) (node (lf 828762948696850582) (lf 9150449853951027707962) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1777879) (lf 972852292208558088) (lf 1777879) (lf 1777879)) (node (lf 991297) (lf 7231916400593078714404) (lf 991297) (lf 991297))) (node (node (lf 3422871587) (lf 136348502524016) (lf 3422871587) (lf 3422871587)) (node (lf 5033730115) (lf 9150611986836148224064) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 7453151215494289850380) (lf 15369789635) (lf 15369789635)) (node (lf 3391789) (lf 7305793459875714990136) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286739) (lf 3277119) (lf 8560181070686570725444) (lf 286739)) (node (lf 55528357404677) (lf 864776895194464284) (lf 55528357404677) (lf 55528357404677)) (node (lf 55530236715013) (lf 1035945568885194824) (lf 55530236715013) (lf 55530236715013)) (node (lf 130307766132901) (lf 738667307118886924) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 42334217805837) (lf 3285391) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204361715875) (lf 8412679162496524402732) (lf 129204361715875) (lf 129204361715875)) (node (lf 8634058124478159274122) (lf 1053967664647323748) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16644907238) (lf 8191093040436098662420) (lf 16644907238) (lf 16644907238))) (node (node (lf 1220629) (lf 954862082686615563) (lf 1220629) (lf 1220629)) (node (lf 105564995944592) (lf 9150639001836842729524) (lf 105564995944592) (lf 105564995944592)) (node (lf 119311307530437) (lf 630578716770140168) (lf 119311307530437) (lf 119311307530437)) (node (lf 2040053) (lf 7305658335394219212826) (lf 2040053) (lf 2040053))) (node (node (lf 6862900449933387776138) (lf 112159515082828) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526455) (lf 9150548933142830039098) (lf 12953526455) (lf 12953526455)) (node (lf 120410684874907) (lf 6494019600652427411464) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260685) (lf 828753595062485030) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597587) (lf 3260747) (lf 1597587) (lf 1597587)) (node (lf 6912663591) (lf 8412670146501176623132) (lf 6912663591) (lf 6912663591)) (node (lf 8412670172895966150788) (lf 1117021358502264904) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798886) (lf 7305658327697637818380) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7527046286980775231620) (lf 3473785) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1351106279510458380) (lf 7822239241346715402292) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14832738445) (lf 1103509461182251016) (lf 14832738445) (lf 14832738445)) (node (lf 1071986469458690218) (lf 8560181044298291658772) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14295408773) (lf 100064887177270) (lf 14295408773) (lf 14295408773)) (node (lf 1387139475112869924) (lf 954863182198407222) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 52232641372183) (lf 7305577260705321746440) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023639) (lf 792724797103849504) (lf 2023639) (lf 2023639))) (node (node (lf 120956816408724) (lf 1117010364392734806) (lf 120956816408724) (lf 120956816408724)) (node (lf 12550815914) (lf 1053947873035092032) (lf 12550815914) (lf 12550815914)) (node (lf 52232909938767) (lf 891787497708175368) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293463) (lf 7969903258232626429990) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074084997) (lf 3178841) (lf 11074084997) (lf 11074084997)) (node (lf 3288653833) (lf 6715425585324827770924) (lf 3288653833) (lf 3288653833)) (node (lf 48933166964805) (lf 8412679184486756958292) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805189808295) (lf 8560117989505461846028) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695879) (lf 918820095219302428) (lf 1695879) (lf 1695879)) (node (lf 1062944631225090188) (lf 8412580087702768582708) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972619) (lf 1103490770692259866) (lf 14966972619) (lf 14966972619)) (node (lf 13503516619794991923246) (lf 6789149499130388987926) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 100615985488019) (lf 963875882702389312) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772698647) (lf 9150611981338590085174) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061472918) (lf 6493947543058389352456) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121530463204868280) (lf 1044943972181000224) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14966579351) (lf 1053968763756265483) (lf 14966579351) (lf 14966579351)) (node (lf 35738356162593) (lf 8043744292016778559552) (lf 35738356162593) (lf 35738356162593)) (node (lf 1827037) (lf 8560289124092278980616) (lf 1827037) (lf 1827037)) (node (lf 3227943) (lf 8560118009296671146032) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1630343) (lf 3375461) (lf 1630343) (lf 1630343)) (node (lf 10920940896786177097736) (lf 8043645201829859950636) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 58829979623499) (lf 1026938370301657174) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047274569) (lf 6789095454835348815892) (lf 7047274569) (lf 7047274569))) (node (node (lf 1187977) (lf 954857684640038923) (lf 1187977) (lf 1187977)) (node (lf 11745452199) (lf 7896161325630509187124) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 1103489672657010736) (lf 14430150867) (lf 14430150867)) (node (lf 974899) (lf 738675003700281370) (lf 974899) (lf 974899))) (node (node (lf 118759605059720) (lf 128649974579211) (lf 118759605059720) (lf 118759605059720)) (node (lf 1107986675685179542) (lf 981886979388538938) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16711885013) (lf 6493992579054663139336) (lf 16711885013) (lf 16711885013)) (node (lf 3195139) (lf 8560081973902582349860) (lf 3195139) (lf 3195139))) (node (node (lf 12013838499) (lf 7084324429206577840156) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 9150639008433912496192) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 8781316788803793485836) (lf 15504007331) (lf 15504007331)) (node (lf 3522861) (lf 7453376419664914595896) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 8191327254005001420868) (lf 1138821)) (node (lf 99517413499013) (lf 864776897878818844) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 1026940568519524424) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041039229092) (lf 828739301008474124) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 81000834017453136398098442) (lf 3482023) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8633859947400709554314) (lf 9150566939844758159404) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 182524098199564) (lf 1117019159479058534) (lf 182524098199564) (lf 182524098199564)) (node (lf 1630363545429098570) (lf 7305658332095684329492) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 46732801122309) (lf 98963563118599) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959873587) (lf 9150422830154240180278) (lf 3959873587) (lf 3959873587)) (node (lf 119311307415701) (lf 6493884492663606050824) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 6789167515727921758234) (lf 2023543) (lf 2023543))) (node (node (lf 8043618172539877081226) (lf 1026937269984591883) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136902151184565) (lf 1026922977138868282) (lf 136902151184565) (lf 136902151184565)) (node (lf 990912328639266970) (lf 792708305369038856) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211535) (lf 7969822193439333613606) (lf 3211535) (lf 3211535)))) (node (node (node (lf 872488965) (lf 3391821) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 963856089681149980) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687899719) (lf 9150539935839179931724) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726957799) (lf 8781397853597086302220) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 647199) (lf 3219847) (lf 647199) (lf 647199)) (node (lf 97318390292621) (lf 819754095744565300) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 1103490769752735756) (lf 1695823) (lf 1695823)) (node (lf 15906726117) (lf 8560289130689348747284) (lf 15906726117) (lf 15906726117))) (node (node (lf 117110136283269) (lf 918836587893719098) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387139475112755220) (lf 1116992771199664182) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122610110881991) (lf 6124994647185017716744) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577650871) (lf 1044926379994693664) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302559) (lf 1035947767908483083) (lf 1302559) (lf 1302559)) (node (lf 102816283967642) (lf 7896125303430559924288) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967070935) (lf 7305793433487435923464) (lf 14967070935) (lf 14967070935)) (node (lf 3244315) (lf 8560081977201117233194) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (node (lf 7046750217) (lf 7896017206044386557996) (lf 7046750217) (lf 7046750217)) (node (lf 48933166964745) (lf 8634058127770183745620) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076843046387410583718) (lf 7969876222341210996748) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7600842271574581133446) (lf 981870490002604060) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 9150449850652492824628) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 134705744511008) (lf 16040845519) (lf 16040845519)) (node (lf 16040943823) (lf 7969786155846221561878) (lf 16040943823) (lf 16040943823))) (node (node (lf 12416376981) (lf 105562445316160) (lf 12416376981) (lf 12416376981)) (node (lf 93696104730989123407855654) (lf 9150639002936354357302) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882121) (lf 738665108095631368) (lf 66526426882121) (lf 66526426882121)) (node (lf 16376496348) (lf 7305658340891777351716) (lf 16376496348) (lf 16376496348))) (node (node (lf 1297071879269629968) (lf 1117019159478976523) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 4362477601) (lf 963875880890449984) (lf 4362477601) (lf 4362477601)) (node (lf 1859683) (lf 6051198665889813790732) (lf 1859683) (lf 1859683)) (node (lf 3457321) (lf 8560172052492199690288) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1138699) (lf 3506533) (lf 1138699) (lf 1138699)) (node (lf 58827831877675) (lf 9150449846254446313516) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416455883) (lf 1053959968065929302) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500738633) (lf 7969687075554907602964) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812111379) (lf 1053936877918584843) (lf 1812111379) (lf 1812111379)) (node (lf 3288719405) (lf 8043744285419708792884) (lf 3288719405) (lf 3288719405)) (node (lf 14698602707) (lf 1103509464403476536) (lf 14698602707) (lf 14698602707)) (node (lf 1666396739890462770) (lf 84666556350490) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 85231410240267290920763402) (lf 9329049672) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3825655861) (lf 102262098165818) (lf 3825655861) (lf 3825655861)) (node (lf 52232909840411) (lf 7969732104954111623176) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 7305793448880598712356) (lf 3318163) (lf 3318163))) (node (node (lf 15235080355) (lf 8412526031313100505116) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 1026932871938015304) (lf 15235342531) (lf 15235342531)) (node (lf 57731139264581) (lf 6051225687487578062860) (lf 57731139264581) (lf 57731139264581)) (node (lf 3473717) (lf 8560199078488010473528) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 8191327255104513048646) (lf 1138823)) (node (lf 810742502000967812) (lf 981870486714122268) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377247941) (lf 1035953265466703944) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 972854491231813644) (lf 1892455) (lf 1892455))) (node (node (lf 112711552868493) (lf 3473779) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 1035922479812231212) (lf 1417261) (lf 1417261)) (node (lf 14832738507) (lf 1103464381204840456) (lf 14832738507) (lf 14832738507)) (node (lf 13355938164155175485482) (lf 6494019607249497178132) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 12147925139) (lf 1116991671687872523) (lf 12147925139) (lf 12147925139)) (node (lf 12148170899) (lf 7896071254737473241142) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 7969624018563054534664) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986798679) (lf 8560117997202043240474) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944730714125) (lf 116557561593940) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 9150639005135377612858) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 7969786148149640167432) (lf 14832853149) (lf 14832853149)) (node (lf 3326223) (lf 1044926379994890278) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409392645) (lf 3539277) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981061849222) (lf 8634103132980131954716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821732469624815622) (lf 9150566957436944203852) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288167) (lf 7969759128750899150860) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1302673) (lf 112159246352395) (lf 1302673) (lf 1302673)) (node (lf 130303739125901) (lf 8043618184630142189620) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 1103478675661520916) (lf 6375989319) (lf 6375989319)) (node (lf 15906676909) (lf 882787994900365334) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256777031044682629126) (lf 1053944576715079738) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101716973625493) (lf 954863184077553718) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 7231799291609604079624) (lf 118211661586583) (lf 118211661586583)) (node (lf 8120901689) (lf 891809487940616224) (lf 8120901689) (lf 8120901689))) (node (node (lf 6375612447) (lf 1117012562409111563) (lf 6375612447) (lf 6375612447)) (node (lf 34638576148527) (lf 9150503900445091135552) (lf 34638576148527) (lf 34638576148527)) (node (lf 1827031) (lf 7969885227341442498568) (lf 1827031) (lf 1827031)) (node (lf 3440925) (lf 8560118005998136262698) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3490139) (lf 1105927) (lf 1105927)) (node (lf 3825508361) (lf 8043600165833586163756) (lf 3825508361) (lf 3825508361)) (node (lf 57729259970569) (lf 9150611997831264501844) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454243941) (lf 7969903243938975268876) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473613) (lf 1116978478555529244) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 981883680853655604) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 1103490771363348516) (lf 1728595) (lf 1728595)) (node (lf 1076488969238724782) (lf 7305739397988488773654) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14564139159) (lf 1116998270033264704) (lf 14564139159) (lf 14564139159)) (node (lf 101717107859607) (lf 7896071256936496496698) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248486510664) (lf 828737101985218568) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2015454) (lf 6789167521225479897124) (lf 2015454) (lf 2015454))) (node (node (lf 2885984291) (lf 1117021359509012586) (lf 2885984291) (lf 2885984291)) (node (lf 12953518256) (lf 8634058116775067467840) (lf 12953518256) (lf 12953518256)) (node (lf 6778806307) (lf 6789068428839538032652) (lf 6778806307) (lf 6778806307)) (node (lf 3244331) (lf 8560199074089963962416) (lf 3244331) (lf 3244331)))) (node (node (node (lf 614411) (lf 3457383) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 1053936877918814252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314784459) (lf 9150612001129799385178) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121098345) (lf 765693303332274196) (lf 8121098345) (lf 8121098345))) (node (node (lf 12013707411) (lf 1116987274648551468) (lf 12013707411) (lf 12013707411)) (node (lf 7583834161) (lf 981883682330198068) (lf 7583834161) (lf 7583834161)) (node (lf 14698569875) (lf 1103500669249847366) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 972862187813208090) (lf 2007219) (lf 2007219))) (node (node (lf 102815008792731) (lf 136348770959432) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639543) (lf 918836586081779770) (lf 8120639543) (lf 8120639543)) (node (lf 1558297154224209946) (lf 6789149491433807593480) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178761) (lf 8560262117887677497380) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 7084369465202851627036) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 963886874261880904) (lf 1613893) (lf 1613893)) (node (lf 1603338648727339044) (lf 6789095450437302304780) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3408183) (lf 891820483057057854) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155659) (lf 3506491) (lf 1044953867785797694) (lf 155659)) (node (lf 3557072901) (lf 8412553052910864777244) (lf 3557072901) (lf 3557072901)) (node (lf 46734412161093) (lf 1117009263874179144) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474425509) (lf 7969687071156861091852) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1155085) (lf 3506539) (lf 1155085) (lf 1155085)) (node (lf 129204227498147) (lf 954857686519414828) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634004080183119200394) (lf 1117012562409291866) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136355080093924) (lf 972858889278324756) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 12013756563) (lf 864790093830291508) (lf 12013756563) (lf 12013756563)) (node (lf 97318457409680) (lf 1035926877858742324) (lf 97318457409680) (lf 97318457409680)) (node (lf 1531272257522515988) (lf 1103512766159634536) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1859763) (lf 6272640667264605274138) (lf 1859763) (lf 1859763))) (node (node (lf 102815008776339) (lf 1035940071326973963) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115288719541) (lf 9150539925943575281722) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245066955) (lf 7969741112153366380552) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 7305703377987562766374) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3162443) (lf 1335435) (lf 1335435)) (node (lf 1026919682631049348) (lf 9150503880653881835548) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 954875284410613892) (lf 126451354222664) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 65428391780423) (lf 6494001588452941152268) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 7526974222789667537028) (lf 3408249) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11068262641749675245580) (lf 6863008549512073887796) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14832738501) (lf 1103490769484300296) (lf 14832738501) (lf 14832738501)) (node (lf 131407411962027) (lf 8191237155624174780436) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12147990677) (lf 981884780365135883) (lf 12147990677) (lf 12147990677)) (node (lf 12550824083) (lf 864791191529979958) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 6124985639985762959368) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130775) (lf 792723697592205344) (lf 16712130775) (lf 16712130775))) (node (node (lf 1279039888305586188) (lf 1053959967663112203) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1414164371814629402) (lf 981890277923422272) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832803997) (lf 8191183105831576469512) (lf 14832803997) (lf 14832803997)) (node (lf 3211543) (lf 8560172046994641551398) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 4630814725) (lf 4630814725)) (node (lf 2617548809) (lf 1053928082228723740) (lf 2617548809) (lf 2617548809)) (node (lf 1035945575395639430) (lf 1053954470507790412) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805726941383) (lf 7969786150348663422988) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695883) (lf 819740897712504843) (lf 1695883) (lf 1695883)) (node (lf 792728653582860428) (lf 7822284277342989189172) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1827023) (lf 1103472078725873686) (lf 1827023) (lf 1827023)) (node (lf 62129856897103) (lf 7231862349700968775702) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12282224791) (lf 105562176553024) (lf 12282224791) (lf 12282224791)) (node (lf 1499191) (lf 981884781841825846) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 693629111553441800) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1121531563521933496) (lf 891820483057057824) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6375596055) (lf 1117018059967332359) (lf 6375596055) (lf 6375596055)) (node (lf 11732412989545260630046) (lf 8634031095177303195712) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967070935) (lf 8560199052099731406856) (lf 14967070935) (lf 14967070935)) (node (lf 3211553) (lf 7305739412282139934768) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (node (lf 7046832137) (lf 864785691287486508) (lf 7046832137) (lf 7046832137)) (node (lf 1663051) (lf 1117009263874408532) (lf 1663051) (lf 1663051)) (node (lf 62129454243913) (lf 6051225691885624573972) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11879456909) (lf 864785695783780396) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 8486421107193269551156) (lf 11879702699) (lf 11879702699)) (node (lf 5839151123) (lf 1103490771497566246) (lf 5839151123) (lf 5839151123)) (node (lf 1657386792662138928) (lf 8560172038198548529174) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 101165137297544) (lf 125351037042699) (lf 101165137297544) (lf 101165137297544)) (node (lf 1107986675685277862) (lf 918836583665827898) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16711885015) (lf 1044909887320227848) (lf 16711885015) (lf 16711885015)) (node (lf 925761) (lf 7305703376888051138596) (lf 925761) (lf 925761))) (node (node (lf 6644097059) (lf 136347495825419) (lf 6644097059) (lf 6644097059)) (node (lf 5033746499) (lf 1035933474928508992) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 7969660049559096819724) (lf 15369789603) (lf 15369789603)) (node (lf 3440941) (lf 8191237175415384080440) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548883) (lf 3309887) (lf 7969903274725300846660) (lf 548883)) (node (lf 99517413499043) (lf 7527136358968959959068) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042086981) (lf 1053959967663112264) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474179749) (lf 747674506507845644) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 80999653353768227677749252) (lf 3309935) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167055019) (lf 963864885774172204) (lf 129205167055019) (lf 129205167055019)) (node (lf 1679437) (lf 9150639028225121796196) (lf 1679437) (lf 1679437)) (node (lf 16644907236) (lf 8560027921910960783380) (lf 16644907236) (lf 16644907236))) (node (node (lf 29139004465171) (lf 981883680853491723) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466419) (lf 1116991671688364084) (lf 1466419) (lf 1466419)) (node (lf 119311307530389) (lf 6051162634893771505672) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007269) (lf 8560036932408750424090) (lf 2007269) (lf 2007269))) (node (node (lf 8043492070650799079562) (lf 1117004865827602443) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136902151184567) (lf 981886980865081402) (lf 136902151184567) (lf 136902151184567)) (node (lf 999920078253867210) (lf 765686707604766728) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293453) (lf 7231952430489609371686) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597603) (lf 3293515) (lf 1597603) (lf 1597603)) (node (lf 30239724199971) (lf 954848890426392604) (lf 30239724199971) (lf 30239724199971)) (node (lf 1026937276964839556) (lf 136347495825480) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407277777123) (lf 7453232280287582666764) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 253969) (lf 3506553) (lf 253969) (lf 253969)) (node (lf 1351104630041640972) (lf 7896026217641687826484) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15906480269) (lf 1103463281961631756) (lf 15906480269) (lf 15906480269)) (node (lf 1071986469458493610) (lf 8191264177221939052564) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14295670933) (lf 1116992772206690358) (lf 14295670933) (lf 14295670933)) (node (lf 1387139475112869908) (lf 963870381587365942) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 103367511432038939215151174) (lf 8191020976244990836744) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023607) (lf 828753594659684384) (lf 2023607) (lf 2023607))) (node (node (lf 120956816408716) (lf 1117010363385823243) (lf 120956816408716) (lf 120956816408716)) (node (lf 12550815898) (lf 105560633049152) (lf 12550815898) (lf 12550815898)) (node (lf 12913148743045081579550) (lf 909801896486092808) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326231) (lf 8560289140584953397286) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221568645) (lf 3227993) (lf 13221568645) (lf 13221568645)) (node (lf 7046832167) (lf 6862999537914772619308) (lf 7046832167) (lf 7046832167)) (node (lf 57729259987013) (lf 963886876006727764) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394310) (lf 909804095509348364) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433759) (lf 954848891969896476) (lf 1433759) (lf 1433759)) (node (lf 1062946280693858444) (lf 8486367063997741006900) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714443) (lf 134701180551200) (lf 16040714443) (lf 16040714443)) (node (lf 16040943847) (lf 7305658333195195957270) (lf 16040943847) (lf 16040943847))) (node (node (lf 118209782145171) (lf 981890277923356683) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307680295) (lf 1035927977370370102) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 693629113566707720) (lf 1777753) (lf 1777753)) (node (lf 2007277) (lf 1044953867785797664) (lf 2007277) (lf 2007277))) (node (node (lf 10625612834976808796176) (lf 126451354222603) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362592305) (lf 8412679173491640680512) (lf 4362592305) (lf 4362592305)) (node (lf 1827033) (lf 5534689831825006821388) (lf 1827033) (lf 1827033)) (node (lf 3260711) (lf 7305793455477668479024) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122313) (lf 3391845) (lf 1122313) (lf 1122313)) (node (lf 10920940896786848202760) (lf 8412580083304722071596) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 99739700883462732043010058) (lf 9150611998930776129622) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642341) (lf 693635710636474388) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1450129) (lf 963864887586111532) (lf 1450129) (lf 1450129)) (node (lf 16040452267) (lf 8486457135990288580660) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 1103509463866605616) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 747682203089240090) (lf 811091) (lf 811091))) (node (node (lf 118759605043336) (lf 7516782599) (lf 118759605043336) (lf 118759605043336)) (node (lf 1107986125593821334) (lf 1026922976333332538) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2040025) (lf 6789140484234552836104) (lf 2040025) (lf 2040025)) (node (lf 3227907) (lf 8781442902787499622436) (lf 3227907) (lf 3227907))) (node (node (lf 15235063971) (lf 8412490002516081475612) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 1116998268758130752) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 5682272791614206427148) (lf 15772442819) (lf 15772442819)) (node (lf 3375413) (lf 7969885253729721565240) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 8560262135479863541828) (lf 1204357)) (node (lf 125906229502117) (lf 9150449837458353291292) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289283) (lf 1035947767908483144) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003056068993060733092) (lf 76969974956044) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 95117487743109) (lf 3359091) (lf 95117487743109) (lf 95117487743109)) (node (lf 8633913991695816810634) (lf 8486529189186280128556) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495237412451287052) (lf 1117021358502314090) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1630363545429098538) (lf 8191102047635353419796) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10182836931262867980292) (lf 98963563118603) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282405043) (lf 864791188845625398) (lf 12282405043) (lf 12282405043)) (node (lf 121510330671253) (lf 6789032397843495747592) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147495) (lf 7969759136447480545306) (lf 8121147495) (lf 8121147495))) (node (node (lf 1286173) (lf 1035944469373550603) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 9150611983537613340730) (lf 16711622837) (lf 16711622837)) (node (lf 1810651) (lf 7231916385199915925512) (lf 1810651) (lf 1810651)) (node (lf 3244303) (lf 8191183122324250886182) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3440973) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 9150548916650155622428) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687883331) (lf 963882477960216652) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777095) (lf 6494019602851450667020) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81605370723245044590002182) (lf 3416479) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577771) (lf 9150404814656219037748) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302214727) (lf 1103509461450686476) (lf 5302214727) (lf 5302214727)) (node (lf 15906726093) (lf 693636808134836246) (lf 15906726093) (lf 15906726093))) (node (node (lf 7822230220957683957892) (lf 954865381221548043) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973740197) (lf 918834387058524214) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 6493929528659879837704) (lf 135804250415303) (lf 135804250415303)) (node (lf 2039929) (lf 1071947978161569824) (lf 2039929) (lf 2039929))) (node (node (lf 2214846491) (lf 1053962166686400523) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244535) (lf 8412634137495366893632) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070927) (lf 7969876220142187741192) (lf 14967070927) (lf 14967070927)) (node (lf 3277083) (lf 828755794085740586) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 11074183301) (lf 11074183301)) (node (lf 3825606693) (lf 8043591158634331406380) (lf 3825606693) (lf 3825606693)) (node (lf 57729259986953) (lf 981901274516242516) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 8560172032700990390284) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187857) (lf 1035913685531148316) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 918833285130944564) (lf 4228259887) (lf 4228259887)) (node (lf 1695949) (lf 1103478676735262756) (lf 1695949) (lf 1695949)) (node (lf 16040943791) (lf 8560081966206000955414) (lf 16040943791) (lf 16040943791))) (node (node (lf 14563860629) (lf 1116998268757737479) (lf 14563860629) (lf 14563860629)) (node (lf 93696104703966975552176150) (lf 1116992771199991862) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526426865737) (lf 747672307484590088) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577847519) (lf 7969741127546529169444) (lf 16577847519) (lf 16577847519))) (node (node (lf 1297071879269613584) (lf 1117019160754192486) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 12953518256) (lf 9150548936441364922432) (lf 12953518256) (lf 12953518256)) (node (lf 6913040483) (lf 6124985642184786214924) (lf 6913040483) (lf 6913040483)) (node (lf 3522857) (lf 7969885249331675054128) (lf 3522857) (lf 3522857)))) (node (node (node (lf 106507) (lf 3539301) (lf 106507) (lf 106507)) (node (lf 58827831894059) (lf 954857684640268332) (lf 58827831894059) (lf 58827831894059)) (node (lf 129206509478091) (lf 9150639020528540401750) (lf 129206509478091) (lf 129206509478091)) (node (lf 8121032805) (lf 8191048004439824875540) (lf 8121032805) (lf 8121032805))) (node (node (lf 1812127763) (lf 94565516541963) (lf 1812127763) (lf 1812127763)) (node (lf 4362477615) (lf 8486466143189543338036) (lf 4362477615) (lf 4362477615)) (node (lf 14430134467) (lf 1103490773510832196) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 882790193923620890) (lf 2023669) (lf 2023669))) (node (node (lf 85232590831888008332066826) (lf 136347495497735) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 66524279136309) (lf 1116994970222919738) (lf 66524279136309) (lf 66524279136309)) (node (lf 50033349713947) (lf 8560027915313891016712) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 8560172045895129923620) (lf 3482023) (lf 3482023))) (node (node (lf 12013887651) (lf 810733702350274588) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 1035940071326974024) (lf 14161633475) (lf 14161633475)) (node (lf 55531981545509) (lf 6125012663782550487052) (lf 55531981545509) (lf 55531981545509)) (node (lf 3506485) (lf 8560262128882793775160) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 8560262136579375169606) (lf 1204359)) (node (lf 1026919682631049378) (lf 1035913683047874588) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111747289221) (lf 1053967664244621384) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616135) (lf 6125057699778824273932) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 95118293049477) (lf 3506547) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 9150620983040286703660) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906480331) (lf 134699301470216) (lf 15906480331) (lf 15906480331)) (node (lf 131407546245323) (lf 8560081965106489327636) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14295408787) (lf 1116991672963498036) (lf 14295408787) (lf 14295408787)) (node (lf 12550856883) (lf 8043645207327418089526) (lf 12550856883) (lf 12550856883)) (node (lf 9003002017000365523092) (lf 8190984947447971807240) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798647) (lf 8560172040397571784730) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888187405) (lf 1117009263874179079) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576115739) (lf 1116994970223247418) (lf 34638576115739) (lf 34638576115739)) (node (lf 1810645) (lf 8560081958509419560968) (lf 1810645) (lf 1810645)) (node (lf 3178773) (lf 1071947978161766438) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981531652230) (lf 1026906484464451612) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 98531217821735768226848774) (lf 1026932872743518284) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608413863) (lf 8560054939110678544396) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433745) (lf 116557292929035) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 837768494254080052) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 1103489670777962516) (lf 7449731143) (lf 7449731143)) (node (lf 15906480301) (lf 891795194289324054) (lf 15906480301) (lf 15906480301))) (node (node (lf 10256777044239291965446) (lf 102262098051083) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1098979476296319140) (lf 9150539923744552026166) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804653068487) (lf 7305586267904576503816) (lf 135804653068487) (lf 135804653068487)) (node (lf 66527500640313) (lf 1044931877552914464) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2080595991) (lf 1117012563684425818) (lf 2080595991) (lf 2080595991)) (node (lf 34638576148511) (lf 7896161332227578953792) (lf 34638576148511) (lf 34638576148511)) (node (lf 14967038111) (lf 8191246156226359771144) (lf 14967038111) (lf 14967038111)) (node (lf 3473693) (lf 7969876238833885413418) (lf 3473693) (lf 3473693)))) (node (node (node (lf 73735) (lf 3539291) (lf 73735) (lf 73735)) (node (lf 7046897701) (lf 819749697698054188) (lf 7046897701) (lf 7046897701)) (node (lf 57730333745161) (lf 1035944470044786772) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755045) (lf 8560262104693537964044) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731785) (lf 1116978477548142603) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 1035926877187407924) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 1103500666968145956) (lf 5839167571) (lf 5839167571)) (node (lf 7584211049) (lf 8560117995003019984918) (lf 7584211049) (lf 7584211049))) (node (node (lf 12416360585) (lf 112155286896651) (lf 12416360585) (lf 12416360585)) (node (lf 135802102669479) (lf 8412580091001303466042) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384981) (lf 74770951700488) (lf 14564384981) (lf 14564384981)) (node (lf 1949918) (lf 7969759141945038684196) (lf 1949918) (lf 1949918))) (node (node (lf 3422855203) (lf 1117021358502264843) (lf 3422855203) (lf 3422855203)) (node (lf 12953518256) (lf 981890279399964736) (lf 12953518256) (lf 12953518256)) (node (lf 7181492323) (lf 666609714825691148) (lf 7181492323) (lf 7181492323)) (node (lf 3260715) (lf 8560262124484747264048) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1155211) (lf 3359083) (lf 1155211) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 94565516771372) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410416439491) (lf 1035947768579670106) (lf 120410416439491) (lf 120410416439491)) (node (lf 7584161865) (lf 828743699054985236) (lf 7584161865) (lf 7584161865))) (node (node (lf 14161191059) (lf 1116987273641295883) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 9150566944242804670516) (lf 106114751783085) (lf 106114751783085)) (node (lf 8043744303020015894674) (lf 1103509465343000646) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023651) (lf 1044919782924877850) (lf 2023651) (lf 2023651))) (node (node (lf 120407194837147) (lf 954875276826345483) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362543157) (lf 9150503897146556252218) (lf 4362543157) (lf 4362543157)) (node (lf 1558295504352788506) (lf 747672309095251976) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211529) (lf 6789167522324991524902) (lf 3211529) (lf 3211529))) (node (node (lf 3557072931) (lf 7822239228152575868956) (lf 3557072931) (lf 3557072931)) (node (lf 42336097181763) (lf 981901273039798344) (lf 42336097181763) (lf 42336097181763)) (node (lf 13134550210374361710628) (lf 693631312589963276) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3359035) (lf 972885277557686334) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p37073 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dbe3b780108edb1db400847698ed200428a8c3a103820b741e050cb81ee01848654175836e05d2897c4c5225d43f603590fca103020c840507d810641f23a5c70d0e95411e0369046890b021424240ad80fe02b2054c07f01511856387861486871c4c1a1423980d608e2243c085090d122e042848a848301ac120423d80d608f211dc06b047508fe035823e8537020c14d429381060a4a14ac08305290a5e0418296a077020c81d429981060a623a2c70d0e89146e388851a888b01b4222415180d20542053c07f014d029603f80a4815701fc05546138e1e184a30dc70f0c35185e38786168c331c3c30c45218e22148228ec7110a39146638885188a3f1c4428f43418e260d021a2c71306890cfe389833e8e8f1c343a347498e1a1d22815c0812055063e040818e831b02040c641938102064a223c06d088d11260368448888701b422150698e2641a2832c3f120c9415e0269056a29f03b486b502580d640920bac07901ea06640ba514d8bde00c28a5c6b70ea9452615791478fea1fa644a87e8a28b1aec3aa51438092039482a413b8382018c1a8813aa283183c214444b80da112a407c867101d20c640888308f6322cc3d8513f805a10b289ec0810396438281ec1e904411f6e3ed827e8f33020c81e4073809201ca05bc799016d44ee010801900e544e607784c501a9438607790cd898e03523d4d0e101251e5e02f80b700be1e5c45187a9219944de1e681cea26b01ec875513386a21dca898c8170ef944be035863f089144b624784daa257226443d511b87ce446a894c0ef2249449e40c8829916a20a2892c08305ce0352244c085091142d63e281d4903702dc85a813c8f2702dc3c987971166228c3be881b00e2000c21c448d810a1232891c06b05d203521e2c3c907894486060830aa23f00d4049479d8f3a02da88ec14706d1446e3498472a2331e4c05b4899916e226437a511780be00ec22e8070901b223440650c1816e43040ea50c5802202dc862876c8fc3219c3f050c98106432288ac223222707ac165482190222082888d0a721e9438687080b6a21f014c15c910d83d608723cac795016d431e1d080b7218e05d2885c76516bd442602b81e90439441e3c0878a827703dc09d427b874209ea449c06b1125441603d827aa2071f544564801916e2002880c05f01be06e40e7813b219e1f2287fc7e110ce1e3a872c07f01ce0afc87250fd85d208e287dc7f50fab22543ea47798ef2211a449c2e9112543a6189820321d1215e45b8856915322ac454479b8f3602da420c8b7108143e6189832ea1ef0c4c1d350f586260cb23d0c7a1116a1dfa879c4c901a943c619e821ca1df0c4c87447db816e43143ed47d991661f623e6c8a30f9943b63e4878191461e02875c061016e42d40a050e9865a42741d347ff91721ffa3c4c8b50f11439e2fe88818dea220443650e580a60292871c8b50fb543863c988b30f0d437e3cb80b6a1bb228c40d50db87ce14b422050d980c21dca86bc04d20a94356030813aa1a7021426180d4a1a342d405b47738ee602da867c8a30f5142d63d488a30f2d1dce3b987988f4b22cc3d247b7816e42d43be47ab911a1eda3b9c7730f5604ea866c239068e04ea865c1bf02751ece45a87b2a19307ac14d48179166205a863c7b3218b22d43ca50c3839e02dc860d0b50f8906460408190a17f02f4181476b816e1e4c3b590bd8f8a074285dc7ab111a1f3a85cc7a511661df285bc7c720c722d43d048819172225a3e8c08520c51dd63ba87d0844f22dc440421f843e00641134195810204040ca50b591661e4a449c1e904711dde3bb8892a167006c017821ca163013c82550af8102065284ed09d0ffd22be0f981f50e151de63bc88aea15b052c1b550ab82e60682854c32f214f229c3f8c8b70fe1429638983170681428e0f78030a143049c85047fb91721fea850c70d06320e5c1a0509f8e2213b42b085a70252146a84ec8b90fdd426e27085069137226c37a48439156210a42ac85511721eea84cc7230eb51dee3bd88550af1425e2bd83a7212b21744358806a12720fc848c8b910a9423e2d181aea11b15ec845c6f510b222ac44d484b9172212a844c3af07620c9414a50878f7a1fce45587f2a10b0e641ec508389c615ea83fc5a920fd42060fc82ef052941fe04d81aea0fb0bb414a507b8aa241e626f8504a0ef005c0168426a0eb07b40f583b2a0e7150429d810a8a9b0fc42a65071810a132c1f8848c901722cc405506f80da11143988442a0db2074835c88d0f5518ee22286318c6218ec385506986320cfa833c0c7019a00c20f7c1ed03de1c2a832c06d0996110a831c4cd0919418607f84fea0bf1bfc38285488e971c943a548619166218282ec6bf0ea91d36386874ca0b71c343918748a0b31a3c34487250e91415e03380eb00e541560338072a0a71c8c39586848a9b021426584848a8f15343808546a0a317343aa5049810a0fac824504f898a413603683e90889412e03380ed00e5412624d84c30909411e2628442a08b086c1098030a0871afc820c6fb207f16a43aa503d85de0a5a81dc1f1052540e62368698a06f229c437c8b710dd40d637d90338d7e40c62d08754a05f11b42bf502d821206b2815c109031d40a627884f30061409e18a83b7074940960f882ed0481408e116837904d5) (ReplayFast.packedGroup 6 0x152a943c1f703f21c2a942c07b05a61e6a941c1e904754a0625b83e70882449c239527f89760f9c314844089eb121c246859b09e949f603e84b9104d49ee133926b1f3149e606e80e31a1949de028927581ce0ad4054527389a61122938c4c509b549be0f58292a4db0e8c44c526ba4d6367c1288f8aa4d7099412582631b1149a62ec8600a4cf1d8c5f552658eca498e3b38c96a4c31d9c643525f97c249763b18bde9faf3f5c21c525b8d661adc242485390a61e12928c72724a149662ba846ea4a3158c9285155808a455292bd0491bc91e8622d85030f4201c292ac0f301ee37423d0c7a10231494e08390aea4a316f42a4524f8eda1dfa40dc0611035493602d8030a49717ac924c7330e15027618086bf013a0b2a923c0d3018244ee89d823aa48b07240808150a48714d4920c4d1089148962659224a1a306e4868813e861b0b0c07380a8860b0c3405f8304a47f0c7c1d6523d8b52028c0d9523b8bae17f2873c5d721cd48e62b792378b46174a91ac127068148ce0978393068148c62cf8754a45f167c28c44f589ea1642916c0fb031948ae2778518a45315a490c522787321d22912c3f1088947fe2fd886b110510be8ff8496884b109400d842ea44703a4054522180aa129490fc3eb084d48763fc832ca4371c1c30c52198b3213bc28d521786320eca90ac84110de17ec3778504a42713bc28f5211842e0d0a907c7050c2a184c02d83ed084d4836276851aa417107430c5209a13a43e2903c843100548162f186aaa407166c23e858ea40316748f251ff90f220ca8f2c1850b2127562f38030939f04cc28f49cd8bce1794018499789de163a4c3c98723ca273a4c3c99710b621fc41c807d00ee1b0c8f189cd13aa12544c349d5939e168435b89d4a3c701f403d8698936b04a428d4997932e478c4da51fd910e47ee41d849493ab1d8c8ad89d4a3f3044c0d251f78fda0aba8f1c5b9139e478c3ae49a58e021d724cbd1f700f201f48ef857d0afe265c2d584dd09c62694396855f0a8a413c28c51f780f201f42cb859f136a477c4cb51f585121ab28f9c163035947c614483aca3df20e442d51ed86260ea28f5c2ef23d307ac14a51e780fa01ec8f051e58eb6478e391876313a947862ec869aa3bf13842bf51dd8652476e00b821ca3b3166c2ca51d787d2110a895d12b0c5947560e79175011d474e02a80a6878f0e841e351d1867a015c111506d80c214b444a906d0281473e3d28786a39b067c04751cb85ae0f341e051c98e261c3c11151c78bd21aaa8e2c2d7079a1e6c40783c0a387037424880410f5147062d181b2a37f00ec228843b1faf44c40384fcf9fa63f5c22d8fce9fa7114422a8fd2a37b012405351bb85d646e626486dca36f02042e085b901aa007c0c745c58b8a13d42c751b5839204040c651b38d7e12ca8d8c589205546be07591ad809e41528d5c1c506a243528d4c3e90a82459a8b9c6b522e5469e0c681910212163a8d2c307229b034c26d46478be24532320c6410c8e1c2a8d1c5a70ea946861fa83f30e15431e03d82dd218d1f6e03d82dd07421f6a8cfc8650b6546761f78426a3371314222511b8586446a8ccc87110b215e208bc1970656045a8cbc317067d46568a382a8a32703bc185519189a2112a8c7c72d0b7a1d728c6c071220f441c048518b8d6e1ac28c4c6d50eb142f63d290bca30f005482a51858bc6184a8c1c04b20a946061758306a2ff0f8c21c517d8d720b328bdc0f902a145e602d8426a2ef074404891758f121f1a8b5c4d122d545ce2f186b0a2e3023c08b916f8f461e2a8b6c19b03a145ae2a08448a2d30fa429a916789a2110a455c7810f46433c4558070916b00d406c88b4a2cb0cdc1115163827a42ec1184011827a41ac008516187d2109a8afc02f085145760f78220a2b71c343aa51598a5a05028abc8090de945562818118a2a7134482651398b4a1d5288fc7710fdd446e25780a8a233134c06a50ff81d20292878c60f0855436e07484ab015122e61f4842a9167023c459878c916f1ae416548b5811e43fc13e48b38f960742455c1190aa204f21f7c3ef07da1c2a451c2c50ea9228639685bd0eb1227e3fd87ee86db1384203850486cb0d94381836c8f2f01ac3cb47a980ee1ea231dc06d0c7509ee03d827a913701f488d48958972436a039c06700e5223e0369138911b01dc88f488580ae43c2038c05f00e1024e03b809284fb01ec13e417780f205da0bcc07902f110f6032843c8877019421d408f80ee023a238c07d08e110e6032843888830194220443f80ca10fa118c063046105060308140827b018409e413f80c204fa237c07d08dd024603b8090812b01dc04a427f80f609fa239c07d08e521c6455889a90d722ac4384835916e20d23f2c8b70fc91dbe451876e909f228c42747a391461e8a413c8b322311da64598768902722cc4134809902620223fcc8130ff11fb640987ec8faf204c3eb47c390261f0a42ec86b10b9211e4358846907721ac41d47c190d61f0243fc895110921f644a887c9073225441c4825912a2092439c89510e51dc645c877090f322e443f4869917221e2408c81110d1214e408885290cf219c4474865911a2192428c88d10a11f2e44687ca8edb22d43b64815916a205237ac8a10de9227644f86f4912f227437a4771912e1bd2008c7710021)) (q (ReplayFast.packedGroup 6 0x4be626786a507f2121a5a1c55f252926ae81c86eb90fe216a374c8790fdd027638b87190e361c5437586e90ec61d9404e888710ba463c5a189a9135631c497085ab0b72170c2e0875b18d21b6c367857901aa31d423684d9186d02768c78b4317aa26a44d58c7125c216e42e185c10eb631a436186db0d9e035463a86950d2e11b41398c37013a2a3c13a923f171517d63f787f90ee222c42fa8740a5ef01a40338168a5eb01ac11d802701a94bce18a817321194bc63958758a5df13c421452ed8e521a243a252eb8de20cc2974c40b25cf17642fd52e58dd61bb495752e387124292970c72f0eb94b7e20486750bf54b7610483310fea1fdc43988470bfa1bbc28352db8816485296cc47d09654b5e24992d5907621d290fc6150c26016c90f51ff8bb247fc34a52d3863a048c1a152d18bb221b443c8694a5971b142ef8694a5871afc05182caa27f005c89f52b7840a0be415849db8ad648624b4c055015924b6708873d125a1c3406380c5010a020c4b491730d7a1b743aa87230eb2172c3a449d19afa3e3c2288f9092d3384449689690e4624b24c6c72312d31a243a3492d818a009c11c873d1c22031c042808312d21a1c8b98ebb0dba263449689d113d2276c1be822d1efe3e4c3498f9a931b031401382390ec6275c49989e1123e08b436283751f3525a64b480c5004e08e4708898d125a27447c189e8931b1d8c4c64f8386fa08b47cc498d92d203140138239131a020c04089d7126608b47c18f0f07423e724b4d2b712d22744336897492d34adc33f866912d14ade395865b1c221d1c95b89e90d0225d295bc7631c22196c3a392b58cfe25f2949c5d9243b17f478ad21d10ed3c1e08683309d7701fc04186bd042e0b324ddc56d0e911cf639e898d931a39ba49dceb912751cf67088983211e26ec39e8e11251a240447092930b424adc480908f11c203140418027010205cc95a89e104ea3c5475d834d04723c1a95ac5a10d6e2354959c7110ea94a4e94680c5010a01fc041802701022644046929304ea278496389bf02e64acc120929b8bd21b3c359529380fe020c0408df91f7705cc96389be9e2f08143014e618e4a1d1a70bc027047126ee39e8933131b38444c1c723119b15bc3a4473d8e7a1d8c496473d9c223984466908f25361c4491887631d7201fc04089bb02e6260c13a89db0d6e26340468dfd0e7a15ac70349838106020478a873d0ad63c5a466ce61211e233494d8e11251a4ad44c187630106020446a89bb13b605cc13a92ca93071d8c06380c5010a01fc0148083004e02044c689bb011a05cc6fc92b304ea09044ed86cf0bd2496c35748d5810a020c8b9807f0052005435b8e16919b3844730908f010a020c2cb85a1252609d44c188d5119a11b41be8fba930709d404180812586260c965c37d1e294b0e03f8083011a0df471c52939cc2423c2d0859725254ace6fe8def069a37da949c08500fe00a400a808301021d8c46d89db133a26ec4c6917302e6023421689c5081e380275bc89d1cff211c2824e6d9cfe39b40cd8ddc9c234a341cc8eb725864b2c7088e618ec623e270bc42b096538463b180c5004e08e44968e111c2e1af4730870f0eaa168c46d4e61832e4a4c91892b29c2f384403f8083004e27148e88e170599384603f80810356236c6ffce111bfe0e847304e17862a1c6c3a986b913b6385c10483931231385e2ec8e1710da1dc495a918f1376138c4d552cf8bfa4b3643987f4a5970e644a08eb6a5930c4419752c78b2e4ad2906c59f0abe4832962ce790336375274ec46908d64312730c07f010239846ff4e3780fe020c71b819d1d39260e4668173130539f61028e6b8bb217f2708c0831cd638440cd819d1cf93846735807f010637640cc8e10a5870a7405c80c5060e0f6a960c76313894afe2368694a57b19cc2fe52bb8bb209d434b52b988da15e275cc0850102166475c4eb7a51a251475b908f11c205cc4df8597128a4a3475b908f11c205cc95bc9bf256b021404085b90b254ace0128015072604da958c5d904ea11b434d52af8a0e4ab619790e98ff2212275cc4ef0b293ade75b8eb906e20e4c874891e9d6f3ae449980c5004e020495682391d6e080c1c9891ea55b0a7400a8027254f0e4c10e4eb992660c541b880c5010a0054041802712024ab41c98239123e3ae40fe8223065a45cc35e87ef13c24a948488597231e16844df89b11322138c8174eb980fe020c04082cd0d7a272c1048eb79e020d4475c4e61a54e0d447308eb7033e37ba956c37100fe020c1c9891f21de07f410482cd0d7a272a955c5ab0eb94aa6317870aa54f01fc0408eef1cd2067c6fb52a580fe005404180270eaa4a8e8e482cca54309d41d48697253f21fc402529d90e617ea78cc20524753bc613a81731e3139ae03f8083010237e4778819f1cd5385e2ec8e16a5371d8c46d5291818a02e41834e178cee17f26ffc07f0102385c6ff4e818bbe21c270bd2911d02067470b4ef590021ff26ffcdff1de94a6682b83dea52f1c4c3aa52958b7a174a949c025002a1c4c3888136a11f01fc040908e9cdf25144a0c763128137fe737819f1bfd4a460cc819b1bbd38760ce8e1ca51f1c9c2b38748a51b030c012918f02a1445e17681f1047542e688b90b921a94a2e1749282a51301540545153829613b428c854922a6) (q (ReplayFast.packedGroup 6 0x19c6ae41e793521ea46bc81e700da019c0de85131946368c25e85d1102233c464d8d1699e3019c02e807701b61e741708da09023019c0368da300d234e429684bd1021144e3d48d7900da019c28981631a59326e3aa80cd017612bc26d45139af2144c3d485d11936019c8058d2b089e34c42b78e76993735e43d4875500ce058c64d4cc180d2019c64e8d3d089e35142e88743198126a63d48d7900d6019c6be81631a4d1ea66bc806d00d626a43d48f9102c63a52660ce770ea91ea64d48d7900da1ea42e88cc119e21d52660c5d100da058c66087548f533a9422e89a91af21ea4805806d1d5a3b763a18e768f533a9401d89a903ce033406580bb00da01a402e80211dba3a340e384db1fda3d0424786bf0d6e12bc25c80df052a392c7dc82db0f520a841838fc69cef033405d8e769fcb0a940494ea59352144c6bc806d1fca058c7524edb8c3a1a32731c5e10c2526a622881e70a2635e4731852d0aca15bc4d44e6380d23b6c0b18e62935326b43b189a8a01f467c40e500b82c635e2804c275204d3f9e2e88dc91fcd144e75885131b921d527dfc06900ce059a7bcc7af102320442d94d1d813a1d02289cd790046004c2898d1c9ccb129c2cf84269af335e406680bb1b6b168426d47798ef214126d3c45308b236d26bcc22503cd35966b2900908be40326b2c45b08ba407a6a0c45108ae115480b42258b56174a0f3c1e71b4e08946a0845108aa39946b2845108aa39946bc80cd019602ec75384da9ccb39942e690149acb369c1128d651a813d2610583351dc74b343014e55819a02ec26d4d6588a211546b28d799b9233e26b2c45508a2033406580bb00d601a402e80210eaa3ac47718fa31fa63a3407082d51e92136c80781b9091e1afc35b84af096e0a5472a8d791f7d35061128da700da35940f38d4119fa01ac7d48fef0b9a00841238f79110a4d048e84ff1894212127f3c7551d63033405d84a909b53aae1c6830a9b7f1cd48a94d65844a116c0f38da71a82173406680cb017601b426d8d6519ee36fc7e78ea7a0ba0c1a6dfc06d00d609347d04d79806a3a9a6b2c0bb019a136c0f38da7044a3f9c6a0c06d203a116c755900a9a3b168421342259b4e01a4033816d019a02ec11284da995737042268dba844b079c6d38dbf1fe2089403680671956329c2268ca4844b089424785cd019602ec036806900ce017401093311b7a35046b28d751b6e06e402387551d1a1afc35b84af1b8a0c1c14a8d1d096e36746bc80db1d621ea2998c2250b9a4cc4828806700da35cc0358d83019602ec35f830726a3090c6cc5331819602ec0358067089a36046b887550d7e0c1c1218d96844b004c010833d044a47248284ff183ce369c6df8fe7895237248284eb58e461d126bcc06b00ce0b541698d789d630a841528d6a9d5f1b3c3ad4dc98046004c388870f085536fe03680671b9236fc2268db91d57174c732c0230026129c28b84269b4f079c0338e650b9e369a753c2a10f51369e0b18da69d2f06149924e898e5e4cc2732c1e71d123992746c0cd0176127c26d4e8988a201b42e78e889ccb079c2e78e649d13058c7f84e658ba215ac73281631fcd39de26d86bb0d1d399601180130856109c697c70f2289348e387822b8d7640fa0f3c06700da079c9b08eaa83cf34bc22b845503ce3acc2e78eb483cf34bc228845503ce4d44035806900ba3ac474b8e651d4e17447448eaf0952126c1158e771a46163c28690f1048e3a32757c023002615ac213422b81ee06e406f848f093612ac7578de9096e066c11541e780ce4d820f2c1e703ca1dc29b1c7410ee22292697c0671a5e4d86034935f8b9e05a29aec72b0cb14d6e40e90dd20d6437c003813ca6b3178430a53578e0a1bfc2a54d9f9b3e36229aac713207d4d4e347868d0bc2186232bc0cb01761a3c35e83068ca7195c37f8652a6a3008c00987110e1e10ac65f534f88aa3fca878c023002643c2115c077006a02443c58787219e209c11590d4a2df067c8b74ef9a69e3be40ce8e1aa69f067c0cc8e028ddb1bcc376852ea69b0d4417090d09a8f0f9c2374d238192007c81f818e9a1b34346928d090336348a686d34d1a1a06746a3534d833e0664685534b8416180a8b7c09122de04629a4c7230e8d4d1e2eb85faa68b1b3c32c53438e520e3c3a353418d7a1d5299fc39920b546fe39483910e913b0e2948ec29f0f0f8c8df4f559eaa09647c3533da23e0cb299dc243048e367278acf1524754ce618882090bae48ec6d9c71f1101350e03480671a860d446d94d9f8486367a112c01300421aec35f8224a66f16740c281aca66b355c1278d5a9d3f09541338f2c9a533a7c69482551d214cce87490f8a66301ac034831f06dd4cbe12682471ec54cb635e821724360cfa1b5c06b00d20c5c1b5532b8d7a186a994c5e10ca94c9e035806906c912760668023093a161424251cb8376472a992c31f075d4c8e1f1844d08714c8600d8023005200bc814851ca63f419c222531d89a6111298dc63f25054c6679f824d1e694c5e252931587d61212861c1bb0796430a989c72f0eb54c4616c80dd21bd16262c490aea61f22bc11c530d8aea05e2985c1bf01ee0502984c3f90e154c1e05d80b907d6016401853058b161532981c2db04614c0602c8428a5ff07140a052fd835e470497dc0fb215d) (ReplayFast.packedGroup 6 0x79e2d481b283cb067c2314013802607940f3843308a2127401b85d10b9e01a406680bb0eaa14c47588ebd1dca37c406f81bd225a26a224ec0691b923322219c06900ce004c45581e5193a07847588cc0845f169428f411b89c21412009cccd0025045e2c5818e80bb00f406d89a88027004c66e81e703ca046c08b849d086603cc2e7877307c6011472a81b900ce123c250805d016612f44d48d1e80bb01ac033805d095a35ec1178d14895b06e4079806b00ce038c4d48d11095a347a3b9c1b900d6019c6c08d971b720b54071852d097a206a219c067193e3a340f0411783ca3374009849d0236079c079806b00ce01743c784b707ce045c6c08d611b2e36ac16a81b901c644ca08bc0f300d6019c02e80450866355c6ad8d5f05aa07148d583510ee61e9c93c90630eda34940ed8d59022e3552219c04501e601ac033805d037210cc6ca8d7b23560d4417087a70ee6418c3b68d2501b6076c6c68d151ada045e88781171a5510ce0dc80f300d6019c02e80e3117a35fc1e682d7086522f607181b901e6017416a87730cae14b42e78d428f1f01ac033805d1ac636146cd8daf0372038c16a83cd086710cc0ea46578372038c40d44ad838e14b407182d51035127624e807d00ce195c25684a1095e32a43aa465780ce22f42b58531117e101c652449d80f201f403b80671932342c68d849d1d1a1d52219c7c90f8a433c41384330279046e0098cdd1156046c0f241df81b6475208dc0670236077c06680bb09b61e3c2b9c5d120b9077e656844f1949046e3a186570d1e17443878754802733740f280bb002611440ef811b199a33442b98f3b223607822b9c06b199a0934798411b83be0794228806b02363334798411b83be079422b845119ba22ac08d8fe719a23d2c3a1865703c317443aa411b83be07940f381e1049a115c0798e131e7e091c08d8f2683c3077c0f28451049a3cea0efccdd0ba2079422b845103ce33740ef824d0372037c01b80f30196008c00985cf0ad615cc0f08427091e26a44d688dd235639424d6c0df019602ec86787c903aa091c1e4830b1c9243c471041e1837203cc0f090cf0f9207440ea819f0792464c72145738372037c06580bb002633340f090cf0f9207440ea8247032e0f24052830b19da228c7b241e191ba46ac80041df8372037c0f2845708a2079c01b8cdd01e601ac2e7856b0aca15bc0ef81e111ba33a464d8fa483c3037c05d806b0026433c3e481d1032e029c05284af09563e9c67288a326a5077e66e85cf0372079c07981e500d6077c7158fa5033e42f446e41df99ba173c0dc854f03ce03cc0f2806b00ba008c0098427091e126c6968d3921e226a47178e311c3e12dc1f3852d11ba26b43d387af1a3a20a43b68821114e11bc0f081df112a15cc38b88989a7303cc7198faf1a2e473c46e4d2d80ee01f4717411b81b200dc01180130042183c08d842904421e8c247829d0f1622323bcc4e10ef133f627f870a99ef067c0cc8e0699cf14b47bc88dc99bb079c08692f699a71c04384836e845f00f403b80f30372345c06d878b0f0e433c3b78827045e435264dceb1193533367588dc91937033405d84db094e1d5246ec1c70a5a04f2468c49b209222ee90c84268237004c01090f10c1e088c280832b0235118e152808e87ff117467b41e588c6079c03681e51e82234479e83ff0f1e0b0c45d80bb0026029c0368cd3119d22ee3c782c300da334c3eec4ad0ea91e3e06580bb060d0ffe036806b1e6600dc70d80d907fe1e3c3c5808f053a1f741238f288fbb032c05d8013004222ea3c7c06d00d23afc079806b1e66433c8d58f4487ff01b470d80691d7e03cc0358f33006e032c06480bb003e065c77c818d073a3d140e282e106a246ac3d68247101e3ca41e083c906060a741598f3900d601b479981e305b6036403b805d0046004c88287dd0fc21dbc3c78247111a0954794848f07fe3d348a08f4691a3118c0f2806d00d6093479948cf8b461d5245dd2a7060522ae0f3810d1f7d07960f281b900d201b40de8ee903ce019c086935e8803091c7b341e588c6079c69687c903ca333406f803700da01ac03484011d9e339c07988ab0a623ea2200c067021a01a4123840102d214c62e88c9a880301b40098021239233720f2c46303ce00dc3e38789021a01b4035806900ce01748e08cfd117605a42a7856b0aca15bc46788d111ba137c38c86810e8222b44528825109611842988407080203cc68b876d03ca38b2696c46301be074467ec0c9032e007c03681e708c6333477c818f0b2e067c7258cfd1d62394c22d845d1cb23b7472d4cfd80da32d43aa4ccd8332065c03680c90176007c00980a70b4212ac666818f19fa33dc64d4cfd8176004c05384a10b4201b422d8d2d0df633f42e7858e9a5b02ec00980a70b42326a666c06d199a326a68bc19f1a2d34ae05d801305720292692c07b03c61db268bc0db012133c608c8ca38f461ed24d4c19f22ed118e0f3810d08c64bdc2b7806d00ce3704340806d00ce370433f89e488c7079c0338069021a118c0b44811807a036c8b744638cb6019c0368da30196153c3a18463104a22b468e89e510220e348c9895905fa3662408c06700da1d0c0348d3f00d6360c49783511b591ea630985138e0a147a0f3c7a91af2079c289806702c63492289c1e70f52)))) (q (q (ReplayFast.packedGroup 6 0x1c943274eb186fe0dd45934ead89f21c2a752c4e123be424c2824e9f8fe6216242ac85523f13a5637b875499ef33dc0b64e8da3da427487a4e7798c61d9c5e34e5b958e1d9c578462b886a18aa34dc87111061a6a72cc40b20f5395622186589ca70dcc9644e518ff24b22727c4211c97086430c4e3b9496044c6334e3190e2220a717cad10ece2c2a715d05502d1387e03090d09c3b0ddc5924e1b8ce24ba2709c1f105da0a6a705c75f0eba1cac6744e078e461d72701c0fb026d37ce2ec8a129be30bbc3af4dc98cba3c526dfc5a325f936e6037927a9167036c4594da18382431a3edc1c10fb5366e02890fe83cb038c0f24d858e9e4a8a6bfce9f263135e603b93109acb19ac7c14d6381be07426b0c5611b7d357e0e3906c878f0b741e34d5d839646da24ec6b90939350601f8fe49a7b09449974d2d9a82359268bc1c3261927662cd92d8938303bc93849b78aca4a524d9c0ef060d268e01e91cc84f70b7413d489b896e226a44ac065112926562ce8994931f07cc69e41178396045a4c4c03d1a2d23562d088d4930b0e644dd496d8cba48ea4b3c0e92235223606c888c92bf0c641d6493f8d6a48122c4c1cb0b1124ae09392e291e70e6494748f1839646c2475c6a7210110be176903a855723cc47586b513860aac217807700fa01ec35c88f704160abc47887ea91e723ac155807900fa01dc03d896713b2263c49f8e3b1c0a23cc3c78d2d1c9e1d74397872d125649141a88df2927f263c15588eb12ce10bc2478753130a23dc4af87bf100a260449f89a311b225b44c489a7898612224d1c07900ee0694089810d1336130c244848709de0fac28f496d80f201dc3c789a301a6133c2658295052e00bc0fc848b030a16446fb8e0b1c061c044b649a38912121c01783f723ca0a624c7c2ab11d6259c4c780e913b223cc217848f0ea601e403e9289015602a402888f712be201442d8981127e26544dc857f23be137428f899a932b06142c9498f855623ac074842f091e2614054801b1317130c24349898ea606142c88709076526164ec88f391e610ba4c0c07900f647b24b3c8eb13b20aac475896692f7135417780d492db18a432c898692cf10bc2d588f300f201f447b895f10b615f42dc89b892bf01dc03d87e904060aba479c07d00ee1af44e191e7110e23c641d8497081225ca475c2ab11d623c4479807900fa16ac4af857d0b7226da4afc42f00fa01dc42d88f590721252478c8eb0b5601e403e88f10afa216c41c895e91e31ad435c88eb055601dc03d895f107a1fb42dc88f511da23c24afc2ab085e01dc03e849492171c0c1d648eb85561d4c47585d291db082c15748eb91e610bc48588eb11da257c35a896d00fa01dc2038495106e210c83d8565134d257e03e807712ce101c24a8837108641ec2b289a291db153c217807d00ee103c24b883710d6210c28286ef11c523ae217807d00ee01ec4cc86b90d6a23b44ca820b11d60aba485c8f3085e01f403b856912be1ad44c086b9130a25ec2048495106e21ac485497b8ec625ea4c2c6710cde25ea485c6030416242a4c0c7631391257e3b189de91e701f403d88f312bd25fe0f4823891e710bc03e807723f923ae8fd87ea885f01f403d842f0d6a1af435d8989131623ac479895f8d324b2c489c6c3130e2446395875a91e701dc03d88890fda244a217c42f00ee01ec4c286bf0d6e23cc4e189c11222244e17d82ac922301e403e807b0fc6424443c869925961a6c36189870dde4bc42bf88f58b7226ca217c07700f610bc47a898b0d6e276447b91e7041647dc44448f58d7e262a217c42f11ea1ae435f8911131110be217807700f6082c15787e310f2479c4af86b712d923d647586b711ea24468f385d9110621ac471490b8ec623fa484c31f06cd238e10492bc885f10bc47186b90d6e23aa471c42f0ce2242435f88e31311242647a88e3a3ce1764441886b041217f2217c67100f201f403b807b04160abc3f387e30fe621ac84888790bfa180c8f386ef0de2102c2bf83330ec6043421786b713be266491489b6885f26044bf9229131d0aae155891711c6242403e80770d7a1ae435f89111226242c204842f23cd238e17d88e28557245c6ae89130d721ad435b82ab11c6244448587e7040a19cc4358d610c0535766af888310d6357447186bd0d7e244448585d90ce617ec6b0c4091211357e8f389110d7a357447142ab80ee01ec35c86b511c6244410282aa9abb35743b1891c9abb01dc03d8d5d11121fb41564d5d80fa01ec34c92cb0d86261c392875a9ab3198c78c4d4385d208fa3c9c02b002e088a000c7930002002c7eb4d3d86b208f269cc1e9047934ae8d0919a9a4b12148b94d1f8bc61ad430a4d1ba4b61ab2685c319075d33de8bd816e99db03a40554ce9899e0bbc35486dc99cb078c9814cdd80ae04da668ccf71c3a3bf2666c59f0a35332633886670cf6322a660c67d0cd230a2654c67f0cfa308a64fcc61081e31122c4c1090b11327685d813e993703948de49f583d608824f7c4ef0b2126b60e5922c93531c2c1f788bf8bda00c245ec3e9208d22ae31b931c8f1f07c483e47738c1e016c11082bb03c110067aa824d080114c635b85ef08f61aaa256c4ad13d608244f744ad840608144fa449d85120b22231c2e9047510ce03c80f7037e4312009c01319b9) (ReplayFast.packedGroup 6 0x51e65e0876718ad51de2e0875ea8eb0eb41ed82e721c21d72a39c40b17e537c66f883ac9eab3d544ac547189c2138c628546f8026251aa36c8eb0eb5008e0be870109fe008ca359395a72a0eb2a35c4d909ae0352a1cc185075d5076384941c8dd71bac8175269a8720cb2849c20b212649a2a34c6950dd615f2a33c4e3289d5196398870b117f17ac45f54518e365142a31d36d00614e061fe9380a8c3105c28f545f80b610a4a2ec02f04414f6e2d593daa8b71cbc9b5545997c20dcc5a4545786fe2f828cac27307b20f6c1b882f3232a0cb2a2acb0f233e2d5aa29c68f0ca91e1e40987869f073e0ca10523586e248d2a28c31106ee1dc475b85f5114a0cb42fc8740a89f0c441bb933ca89b0dc499e544b8e5e0e349b55449914e509e43788411cd6509c2835447810e4adaa22d0e90a11501ea039268a8874f843f7489d8e420c4444e5441881e102c5fc53d3880e41ec9e98498a87f153ca1ec847023550ee2b68eb4a8734b34934521d8e463ad43a4865b06e24872984c3110bb2137c39086f5112e1fe4439832d261239aaa1bd1ef09251dee3bd886ca86b02dc43285aea6d70c7c9b58908a23f082c18884e30e42447c8d554338ee221b473554318e4250be188911e814302840f3542d88163adaa15c4e310570c4439088708edf1dbc25d882b08dd4b7633992dca853196c9a55427821a07f41a154258252508e2b6851aa843176434b541f8fda21daa0ec9cf082e4e82a0dd1ab259a39aaa0cc20b2525505e2ef871f0d8a18b6116862ca82b426426a8e06a82705540d654118dd61a5288cc06d2231503e01784fea81b4264177895ea817142478c92e6a81311b424952798416473a752c46d081e046c752884502e221fc93c83b2a80f42444365405a342112aa01c11b28033c6430153ff881e4c629fec31927cd4fee17d86e6a55f0c4427092aea78700bc9e153f985e24c3a9fbc61300b608729fac71d09be3ada9f9c12706854fc621a901ea7df1b0c2d591b0a7db1b0c84c53eb85fa299a7e3c4f71f8d4fa60098970a7cf0e4c91a53e589ee1c2a9f1d06310314f86848857aa5ef0c4410192f692d7004c4b553df899a121a9eec40720f54f6e3618758a117422c81753d983d64e629ebc5e10c2d402e2bc900b0afd4f562d58578a7a720e442253d1871a0f629e7c4e1205d4f3600c802f084d492638785e124914f2e20c8618a7930e0458d4aa986fa0e1455453c785f60aa29e2c38327370dd49cd537b81864dea556caf3158e0dec55653c3805613fc9c753c1a7420eb29d9d3b327494efe04083aea77b12249ddc4cd099e46c2805c17120154ee62ef86c50d2d4ede38d8719155d4ed633d866716114ece0658294a7630b9c0738306a75f19f43408ae0a75b19f49d5c66b160d4ea61d783b101064e82805c5ab20154e9e040808307614e969d08031274706041d753a1864a0c9c018539f836603940b4539787620ebc0418703272d4e7606980c1060d402e805875ca7370dfc5944fb99f7212ca9ccc2e705294e5e84483b1272b0bbc3ad5393863e1cbc9b5836e91d70eb4475870aa16f046485b81d0a7231c243808368a71f1c3c19285e70e154e3640587c4a7170c3c19653898d0639829c3c12903654e16101832ca70705c4817538189ba14629bfc6550ca24df62698442a6f7033c844537983de0872245c3eb0915307e9bc866f0cf6307a9bccc8d0cea30aa705ce0b1fc94dde02880a4a6eb4b3491d537386fe2fb29b8ca9517c2467c5a4536f8bbe322a9b6c7330bda1c2a9b5c78f07594da63828701046a19629b3c70707594d863f9886b06664d843005037a06e1d029b2c7310e154d861fe810d0a3d4d7e2cc84ef2663016c02b851e876b0c7c1da5319a6324b9a997c40b25d24c6673f8874a6231384986c4df18d54c261b8865b26914c0e38f908a903f219c40f52f786ea0cb296cc40f24294af60868334a55b03040698302a54f00ac14a52a38dee1be4327527b9bc614b46f4527984e6478292dd2ad0a154816089908124d147f600c90fc831306248fdc9a50b2147de188911f1ca54796188871f0ee147561168f5893ab186c30a842113a9473e188832ca39b4b3419a47278ace1c9c3a250f1830a43c28dec7350296152239dc73b0bf946de33a92e8a3631c8c3ac48f591ea1fd28d5c31106e60cb28cfc31106e645be105832ca2a720e4249514180a602b2899c31106ee0cb2896c4df0a0d446e1fb9308a21f08b40468e28a1e31644868c6fb0ea9431e26780d4a13b014c053489f86aa227c9645093a59a0cca840c87510ee1fe4423907d066538761c08e1ca0fb1bcc284506d81d2029a81dc6c30ebd407627e818b0b214056104923aa0171c0c1d74e5182263942800c40f20f13fb618f924a9fcf1d9448d4fe592161d7242ac85523bd3f5e2d2849b0986146427884ef09193f1e396870a9f7f03042464fb9898612327d2c66f0ce230b24e7c5a5083e273a7c1c88310d64b9a7aac979125e0dcc0094f4da12a0ea27a3cb0d0eca2b427a2c2e705353d0600d82229e7f43a42824f3d821a0cba79dc76517d53ce60be81ae9e6316848ad4f298e56178432c4f19908e21d277ec6c326253ba61b48ee5839204040c74edd914e1fc4420832f1d9f1bcc2834ebd8d06178475e4e638d06398a718c71f1c613afe2ec88e29d7b)) (q (ReplayFast.packedGroup 6 0x51b4a0c8ab109c2174c2d584af035e06cc0b8810d0af6502c42c840b10e22aac3908ada9e7f153c2d1908d139d396e2fa854f0e461d241b88eb50cb629b4011830f2832396a011c0231e7d4cf63988650a61349140b452df8b461c4c3aa84af024e06ca011d43927464efc01183aea4cf3b8c19652358bb24b7a8cad245035919be32f866f160d23a600988e89e771d8c79d516f8ec64fa288fc1850b29423638494249d4b501c8174e2f953e082c58445f59c5e168c2fa87110eaa1b044e78709095214624e7c5a3277e4e4c1d6895105160bbc3ad87010a32273c20b93b292a32544a354e2f8ad617d270ec5d90d2929c63308c9493bb12a42904979802625e22fac9dd14e2387471785f5272e05c40c283d906e23a2418787030eba16ac75284e10af621643f98763161645bc5504ea58ec6320a744c3db272e05f484785a3075a0b9c14a80211d12423ca354e1da7fa17d25f5c8a70e8129c64ee87630bb217d48c79397013a512c0b8818517d60c3c38183190eba16ac70e8a71211a465270eca87167a2bc462b8c4f0416519a5f5c5f507b64e5c0c2817d231e512c4ee8763211e0eb417382950042387488f8a71232a3a9491a8beb28d62cda91ac3ad00420f6c173908f28d62ba28cacafd17d62d1a88fca87167a2bc4188820b232938769f385f494e3138426f8c6892a3008414a45f593ba25443848319063e29c43b28bc728da17d2538c951063e0c6438489dd14e21d943b18b2715a651b45f584e117bd29c652e89dc8beb2b445ee8a71164a082c70e831109c21c6c19687f70bea50f25f5c5d928a12546a1c911f13ba48d43b2809d27262b4c5e48bdf17d629cc4a8820b09c23a942ec944f1776523459352358ec6277288fc9dd28721d9488f9266a44f1d943b18a72a23f1d8c3b2809d14ba2f7c2708677246a51243a04e7789c2137c5e64e2f8ec6318a52ec7630eca2f224f2c40f290527764f28a5d0dfa168ca4789dd15bb168c4db49dd863e0c64381830f0e122b747178e77211e51b49cb875d0b860f6c3ad83d90b560bac1b8911f13ba51aa88fc1710bb2447ca38857b10b2210ca19811aa23f2a546358b490416137c390933c9cef0c7c187870918a22a246328b3f04161764390946d18b20f64a38944c9c5f2bcc5868b0f15f62adc2ec84df0e421dc44368e1b15c52b7618f83190e1251b456e926295eb1d9c5f64adda9122b742ec8af528e250c4a234af598d6137c9b84add98a22a246328b3f179631642719454951715bc3a24a5d94ba29b62de923894bb297418f83190e061c24a368f471cee38bca3d8a6d15421d9c5384a6d841629b46158b5317d6102c8cf90e9023529b63b38bad081619c4a014a5d8e063d1c88f85d9063e0c64187870928da29742708a8b14da1d9c5478a7f15ba297a545c5d91516082c2b7921c951713842ec8a8b15f22b8455a8add8e4250b2545c767244e2b0a52ec5d926122a2c52e8a93283e29ea558c5d915ea2bf45588add283f137c39088811c354c26a0f820b2611507e565876715f9447e18f831928ea447a315c6c50c55447ea3e94790bb2396c88f8bbf17462f2458d84e30ce2507aa3ac70928db16e49005263a4c62fb24f2d18f13c95166552820b161d511e5f08bef288e2ec2536ca6d14e6299ca23c4e1244d3d567aa891aa867102c4bc946aa4d32a5457f8b491836082ca2c8311081649a2a0fc721256d4dee0be937aa633507c15852b78bb2082c1889432a44f102c33893189e8f15bc9134f3f8e1a1c8ca3649e5a7264efc2d189e507b60eb41738295004251ac744d4750dee523a4f2ce890e461cbc4f2947f28e23d1c79f8c51151231945e59455167d3d1e39189e528fe51c439594471e8e4adc5518c491926103c2829481908a21cc6ac52b78e561c8c7528bbd150a311409391c1010e3564a0f92b6a88f1c8ca38872b1512319461a8c61075e05c4a23902ea8ff1cac3919439190a31646358c3d1902137c33193fea8630cac3b39430a6d722044b649e58e4650e49309471290a1cac4f2876726d62fb24f2c9e5272705f41d749e58e461cac64a89e5154a51c49df83af02e24e4c2d5857b288f21644358d58a72737c4a35536b97de2fa432e948b26313a26744947f290251c4a2394851e7e4e4c91f931305de0a549b5801902aa488c8e04f3fa9222a8c5f68c4916aa103c79f919ea92317647528bbd150a30e4a178b38a88f3a24a3f94810b46511c7a38713291f1b043aa548388162fea7a3caeb1d4a3d1aa23d48128e22a246328bcb186a2bcc1d78171205e216c3f48127288e4702a40d439190a316454a8c6b187a176426f840f0a0a211443982050c0151fe2d186c122b551ce32d856f1d693ade20794729d135204a41947128fe1c4ca448eb70ece0ebc0be94311d125232a2ac5d9285d50c664b8aa518f251545ab85d9286150be390942f233d3adea41947128fe1c4ca448bcb12b22fb45eb85d9075e05f4a468eb7165152369df923f26260bbca354eb78e420c4475b948b88162ec2a44cad5290f1d9c587547fa77e4e8ca1c947ea90b2f2c3b38c66a90750e4930d26117c14dc65a4943126e15206a1c93a3277e1c34a3fc3af004651b24a3c94706e2004aa3eca870ece29a288fc767167a447c627547b97ba1d9c6415309a8f61d9c6349309168d51ee58f93091799) (q (ReplayFast.packedGroup 6 0x54c6319870aaa5f1c442cf84c72a560f6aa96c351027d54ae3aa84a92a4d54a62e984c72a4f03bc26d55258a521562959c59f2565548e01a8070aa4342c4a8e551f817a034426d551da41a167c2b5816f0ba605a428d838d039a546e0828150aa2f005ca8b43a7862a0e9aa8cc1cb0319545e0168428aa2b00bc016832907dd544e0268223043a1af430955118d7249a2a87c5e10d061852a86c1f105da08e2a85c0eb05d20c2aa84c4cb07e2112a9efc3eb27bd537635a94dcaa0f130436655058b2e16e42c8550385e208faa80c113259153fe0a5816ca9fb08d410e54fba76600c408e8340a9f30e241ec54f7899a1212a7ac7090e061522a3fc71328fd53ce2d781770f66218a241c4830b1d53c61c390a4a9df016c71e54eda12a15eaa75c5751e1144161d786fd0762020c81f86b70d7e422204ac3e7096e019403e81bf0f3a1e5441890e30f1211bc8828173012953a6457823ca09b18fc826549d806e03d40cc80df02ee52740385405931e112ca02802f06be08f2a73c1c70a4e519aa72c4bd2645538e25b83e70871538607a81b702ed463622d8491231907e614b829303f21aaa6b1c1bd1ac5537e08081168f4300dc3d05159838e4562a6ec5e30d5927be2cc89ee9047210441154db83765352a6cc2091b91535e2f491f4936b169c4da54d581be073c8768070a9a70c4c3b854d1861e1dc2a67c315076e0d52a66c6bd0a261862a65d1f505124d9a8fac6b923e9532632593e6a98f4b8c11141e5807a07921e3c1c1078d447e2ce911e9c9f1afc727520b8d76482a6a0c0dd1a81276635b89d89347036c4d141838b3a060aa4bc6bd292d48ae2cc922a9687167c5a154c58e520e444664e9d80fa3a729a6c063269947160dd91c4a6b701849ad54c38372519aa58c30105fe03522f5c5eb08852d4e39586db0eb52c96a588b250ece2d4aa5fc4e302e615eaa58d4bf073252c2a60d1bb0ebd52fe4c194b0a9531704a5454bd822643e2a5dc059084d52e6855908721f152de3ad82ef272a0ec4a5ac107031d52ce2b58ccca9632d543b18b52a95f1d6ca56c2eb07b552ae2b585d2a95313243ac54a7859e0b3417f829aa94b1ab421786589b7b01fc04284b29b6f34b46db8dbd1b95053e0a7854b288e1522a51c7010e06042a072c0e5015152862f2841b0c25524ea498bca92d725ac556549f8eca25e2a4ec7b30efd1926324870aa9371384284549989de13cc85754978bce084430a5495864642ba9f2c73527c9524e5d8855117ad52461c283831585523e1bf8aeaa91b0e0c562548ba8ae2bfaa41c383159551fe18b924a855309d4154428b851651d62a9855717493ece7b88e4d05463ef27afc05704393d763fc88b10e813ab6562840715853a262da85d29c8f106c278851e8e631cc47564e399f623d741528e389c7b0214a3a4e239c463ecc72382a31ed5388e711829f054a38f2711ce2305423d7a0c1c1831d1151f617382eb0d5951ee13a83a4a7d3178c30a93e928f3016c30950bf819e42fa9fbc1eb0531476e38381ed27ed3f6e18c83409f5b00ac8ed4dc59f5a37141268fdaa8eb0fac018546781e604f2a2ac0df039d501ea038a5aa89f0fdc242544d8252512e2b585209f9736947e5824d1f2951261bf8b08a88f13442224dbd889e36f2a1ec59d09fa060ca1e93df0b2950f62ce8f550b22121c0c19066a61b51c49868c58a87305fc2c84d938e6637043854d3d9b2635bc69e8f52a8672beca18c37f17ad4dce9b98b0ca85b0e141c18ac8a84b0e0c1c28ac6a83f080c135541d840643d2a03cac104ea2c32a01c7351d594fa62f186b1221a18529d9c31b063a00c26e0c3211b81436e02a90da9fb307340b64d93a766364a6e0c323006135166a2852d1b813b5e76b852d1fb14f9e178823aa7934b4c1a1831b00614ece12c82431af94e961cd8ff6a74736a47e6824d1f314dc69b88bcaa15b1cd4856539b824e0d126c9cf851a7a364a9bdc3290e1500060328000a6e30dfc579526ba4d609a413282531af549a62d1915aa40303f407f870aa11b1ae43aa4ab195623e1412a8d929eab16742c747db83c61f6a79fc0d5013236fa744c4fd0b21396e1bf8bee9be30bac1854ab1849e099c6be4aa993ba2aa2555c70f139d2aa69cd8ab706f22b523ecc7d90f8927761c18aa884db08b413649cf8d72233a4a8d201132a13ec24340238046136474483db0e0646043ad48fd95f21554570402380460c7c9df923f26264e4c1778950804717d447e802292d74f2439b8377155923f62a785a311fa1c443aa85a30252277247ec54f0b4623a694a83fb8ec61d945d78bd50aa22f22145cba30aaa2efa011c5f50a9e168c011828b11fa24041fd89cf283a1c2428c43fb95ba2a24548855115010a2e01185f50a9e1c8c3a4837111d22aac75a4023a5be17d4011926315ba153c4b594850b460a2c384830f0dfa51b4a44875524d2082c25794710ba606bc0d985ab02e204342bd8e9f06650a2e7aa85a3277e4e4ca358df1075a0bbc145875b0e021bdc37f872b0eaa4904254849f095e0fec0d98125274925ae2d189cf0e120c3c28d85191eaa04341fe941d13c2424c48f40238bea153c3918eb50e920dc4011896b1557423c9bd946b0d121b6c84c40238bea153c391874906e23ad432d8a6d25be168c8ad85d91e7e396c0118709061e) (ReplayFast.packedGroup 6 0x235e04180811b2257446a848cb91ae19b4465401d8cb65774af0801d12b9578603f8083274e1cf47c0c6bd0595007649993a7128a0edc49983790792007406180c70172031470b95ab13c2020c32d95df13ae08b4aae8f81073609d475d8900abbf02e400e80c3018e031470b85e10e5619522fccdd50bf23782aeeceb502ca4d22aedc08301020ed2aecc5150855575e4ae876713d157561bf895ca42f020c0409216aba751cc6b5c9cb0ce627a2689cd131ad60a946c655918e5617a4ac855d1874236b24eac6bb13a9573e017802d0651573635d86129057138c236882b11061a52289c5a5083a144c90551d9805a13ec8ec95190b1d11d623a85b70b1d56b617f946aab57020c04291729c971af42118e4a893b0a2424e9563859a039c05354318bce0844905541387561c2a99ec76317a94b568a181669603103c973466f8ece2b522ddc5bb15e511de23b86aa8ccb19bc5808665160545d607981c702792ab60f494c890a70e0ca1845bb881e2baa021d5ad0a9e0434387870d0e221c4c021816f02d2214c28185bb155a0e6c1e495cb19aa33ec212848f282645d465b4aad8e1a1c4c0a5838d15f61d9456445bb90a6153c086804302d205bcad6811325aa2ab4ab185bb24892ab6877885302262ab42ab8a1aa5ab04342a7804302de05a40a5838d25aa56ac3b28aaca5ab04342a7804302de0e340b4814b10a6140cad6870f0e1a4b54104933ca8271c3c3869412a5ab1d440d980870e1e1c3496a941389561a3c67d52d58e1e1c3496a933d98de1d945e752d58e1a32845da87651871328624c92d50c0516ee386871307360f6c0a48145251a01a43a8870f0df21bf42e980ef0b7616d487094b1224a448c175933d075a3284857941309595726378832ca1df1d444db4e87841243ba650c70f0e1a1c4ca58821f0d0e3382429c54f021a010c0b487510e1e1c4438985d31d0e57245fe8853208e46a4017801b0446328422d8cda90a7572c4294e878a9e043402181690ea2174c387870d0a821a3c429c0432b5a33546568cff006e037c22a807110a615624b5c0df00e1010e08680432b9a153c1b8816b1d0e25aaae6d5ad2b99010ead680432b9b140cae590b119f5572e387870d0d1d572638787110e2631341048aec99b31c4c387804d044607ac10f874f2286415c1654cc7902e2132021c043198e453c6674cc781da435c8a1905519b232c4019815901b6067c85b8cc6808756b4387870d008657248a1868f19ea32dc0ac80db033e42dc66555c98e1e1c343478cd4ab8f52c41ed5131a262538aae2c4a101d2130c26d55c38ea24a52ae0c5d7110322042fd55bf979656f63b18bc8ab771e244c455b3837a0172628cc050ec6301a4b5c70d0e221c4c4b5814b2b663142adcc4ab23a556de0898aeaab631e240484aad8e1a1c4cad8496b92d62ab459f8373179556d60898a22ab671c4414587132b660e042ab8aecab671c44389828b07022b6aad8cafb0e1a1c446288113146d56be3b38be4ab5b56b433b86790ce61c3461755adab5a1c3c38695af0aae19fc64855af8e1e1c34611867d0e1e3082ad6c70f0e1a1c44ad68c5d0d023002ad6c70d0e2219dc33c8c06ab571c443898bbf1592044c50855a98e660dbaa34c46d28d1569e18995a584ea0ea299ec68f26790a461448291044118b638f862cab473e6476f83511fc543ee87d941eab430eac47888ea90d321a43f7559f8bd2567636786acab3703ec08b51a38e22468aaccc20906ea0c4494955978a6a4192acac6c30eb5564e14283b2ab231b3c327515f8032457aac7c051015956363679312ab171af410b9358ab131b3c49f55878d7a1852ac2c5a5083a1462ac1c6cf2361560626a84cd238d55fe0e583aeaafb1cac3678650aaf708b418a83548c57199c3154d9faaf6367c6bb557baaf609341238f6caaf73d6412c8f8a9a7f017c03080651a7d55e602f80e105a602daabbc753035d00860178027004200649e055758e2216643aa50b781e606e485b55738b2e168c0c755718ea60b2a072c04901c955be02992228ef713842ec840f0bf611b43bd556da41a167c2af80590a31558627192b89de71ae414483b1075a1c1c08381170d6137f6ab08dfd033a3bcaab5c6bb0c3555a607d80ff0b21559e2dc875caacb169c28f55638ea206b2ab0c19f1bf9557e0cf81991bed55767f086231f19556e36e84d50eb9533e177829aa30f1c7c11694ce9def13142244e198b4a1482700ce01033a066470c4e019c02067c77b4e739ce6378a70ace151bad3a1e0ac83d89d0b03b48c34e8381da39ee823801b20a939d66f38e7503363a1a738ce7103363a0a739ce85033639ca70ace69033639ea6fece15033237f2aa7d5532a9d556600b90549dff067c0ce8efeaaaf175c97955558406081458255538cd619dc33e8c88aaa301349bc554faa9e32443348c8aaa9f198c3398c94aa9b19e4648517581b6067c4c4917503ad385e70b80d4aa9709347194039807201c276ac23f04760d7c4574ed39daa34dc22a8ed2aa9300a42145547806a00fc6bb554593e61d8c4f85543aa42145428889b4aa8303dc09e553f8ec6288246dc8db0ec62382a9ed287052554ee2aa87190d020e0c3a090a7270954e62669314a9ab06e4a6a553783e218e411d55358ae2063aa99c7370d1d54be2cf952f2955))))) (q (q (q (ReplayFast.packedGroup 6 0x33c22b852d097a000416b82dd1bb63764a01c2b3060d1e5eb028d092806378c25f96030f2d500e68494032c0707a4b01540381ee5814684879709763794b0183f1036a034406780c9003a3424657897f068e42e46f0805b209e38f46e086452806110a3cbc0f700f206d40678796ac0b0b946ef560384c23752b00c347047157fe269844aabfb03bc6ed55fb85ae0b946ed8ded01de13248914eab81d6415407582e91bd63aac02695f99baa097c6ee55f586ba57d2afbd285048a375a942c371250a57d617483d92325574612f8deaa50b095c6ed46e18c3a0bb46ec82e91bb60bc46f6806105a2034c05f92852bba219c86e86cb0d9a1b843498deb1bca18fc6f1844107c6458eae884da8f9b0e840bc400d838a01841a8800921be43ac3e6800d04610026003800922c557ce16882e91bae377c0f18351261708c485d930aabe30f3441387c50f36203c1a3835d239645446e7839d1ba24364a2a80f1218521860dd8dde8b6721842d955e38a4614b4af155efa1ae3752af6c5231b9e06e4a96d0b11bc203b482a8c9d1bc649ac40e906b2a5a377a64ec04d1baa090c6ed92c51b9e374c0dc82491bd6076c00d88ab1bda0b8c8cd90471bbe18742918351193a08c2af5c63f248e1112af4c06701d60352af2c39d2187065c0c643cb83760b5c41343c1879606ec03d82dd016e430c406819722a20f046e8839d0319577603d82dd21bd0d6e1ad815d1bba54dc68484b5029657946f184bd2bb957966578ef708861ccc8d0836304a2375aa9bc15b06b544a616a82db1bb644a46ec435b86b603bc0768ddb1a1205bc1ae8361849a375a1adc14b028e01a465795371a1205bc1ae836106b6375caf28de32bcf468482355e5896a12dc25f8de51bda021406a82eb049a376aa9bc14b028e01a425a81591bba39ec6f184b7097e37946f6808501aa0bc41758dd70496376a940c25d048e37741ae8dd6a49b0fbc9264e1785a20b4c16a82d91bb2375ca9b8dec8b8b0f4c0ea41f183e207a416686b90d7e1d4c0f983b3058e376411982350c3a00bc015802700d606cc0c7857101de43844c58e171bd237942e284c902a237b46e786930a5a4a02af1c1511b9d50e66ea825b1bb54c8e9919438abc34b146eb51fda3fa4152aefc0bd061557762e78de8aba7090c1268dd5229e3422ae8c49b1bc155760718dd2aa9737440db8dd2a99309646ea5439a1623782a08c4552747173c6f3536582b2057468484551bcd4cd606f8dd2a58b415c6ea92bf82b209146ee52b582b23772954c01b209549ae31483e3097e1102904d20921ed3eee15f90da8c6b18d49544fb18d7a4d4a7c0c09903653d6e28d89b5245939b66fe8e6c915f14ec29f88ae9e672f2c50b811315a93c362a1870a9df31674a1c4eed89c6364273cc4d31cf13a46387871303d2088a73cd4c90c9600bc2254e75803611126c7c07b1b1d39ce02d842c9ccf014409b4e6580b204da679c70d0e260e6c5548cf29cbb445c94582cc9c6f1c34389839b155233d26cfd055003615948234d7f90364d6c007c00f087135be6b78f711f32091c6d44d6f9afe09541248d6e9aff3d4c1308d7c9acf359c7ac82691ad1359e12e825f1b113546a2784852b9e1c2a690cd211aa234541278d109aa309541338e269a433924aa58d20956349ac55893a29a63072c2c181909a5335fc99a8d66910b34a44428d31049a3a62693c107031922166a8824f1a4d16066cf8e37110a16046cf8e37110a35b271bcd9f04b609841248d7a8b03093c6b4452f886a138c29744a389461604a9c4e2d88da023472e4e0f8bbe4afa706c4ed26c9007600e8e0d0cfa25d2706c6810039370e26f85530a0d36f635d8dbc99a3334473a4dbd8b4a10746de4daf802a009c11149558eca1d8c4aa4d9580fe020c45b4d9188da50442bc4d8f85ba43626a8c25504ce3a4200ec01d018e00a432d8d510e4e110a6c6c6bf207d35ae84a857e9aa34ad44f44d4f8e061c1c3274d3b811a126200ed4730039232e03f808311960b2a68cd2c51ccd239e7068eed033a39e2465c07f002a020c01386bd04460b1a442c25504ce09847a8401da11e00749d38944803b238447389e1003a09a4130826704aa0314013865b119608ec11c87331ad617844428d1912020aa43f387f321ea53e448f4d198e1e00a400a86bd0eaa39943094885910a3aec48f90f50fde42447dd918f258e1d744d889bf0b56420a442c0c50172020c01380810606240413a8f5b1f623c4c4428e369a2750748a382a891cf56ac6b548cb91c2232c03f80811c5a3c340cd8f329197007422b897c9183188c6e140dd833a383a00ec01d2ba6232c74295ab0106576c46080dd13c227a44a2890105f609d46c640dd802a009c32d934326920e2c10e809501ba239a465c0c501724f44185401daba6196caef801d2522232c47cd3a71259232eae98ebb1d0a23e4391807f0102196c3a2874702c606ac68688ca91f30e6c9d380c5004e0904499895d123e25144eb8373076e557246bcef91ce5230603f80831f0103763b388f8812b01fc0418d13012a343c14f8d14812b0a841518d6c803b574cad5808500fe01d404180812bc20074a3988c1126627844ae93a7251a251446b83b71a9e363c68c8daf1b2a34ec13b827504f2037425b83e7037e03dc04a80b7218a11b43d5808b02ed) (ReplayFast.packedGroup 6 0x574c1288dd51bb6415c6844003a276375c31480630202374403c86490382437c3c090dd02b24d940018d08a0e3040c08084c1097e12ec6f48de31bca41cca8447df8e5647f23e7c1011ba2070489d8dd700c601e4081864901e200b4015917d1bb2078c1d087cf0fbe0d2413d827f1bba0a7434981591bca342483880b70f56093412381791bb637542b88fad091a0e4c95651fd9bda04046e881c12276375c0318079020a040c32480f1005a00ac657870b0bd245f46ec81e307421f7c13f86931bca41c405b87ab02f215c43e88760a0e3040c080802d098212fc6f48de320e6411a3efc0790c9203c43ef90e30f561e540bc84bf097615c46f190711bc945f61d7829a8f9f33943e7880d078d44ee0a1913a8c8b1914326870aa25303bc07696068c9358146f686490d9e44a4168802b047544ee01582388c931924b028dec8c930b4401586490536376416e8dde8c930094168801f225200b400b802b195e4e8489d823b0c87190c324513b805a009400f8017274204241d75129803e375c85ac2e31bda030c264912889eb133c35284f4a06b0c849b4936ca01f0b8c296862926153aae25f84bb1bc63794042888e9d0b376c17882671bd618e494194c89aff18a421d4c9d81de030c0338e85155a37b482a8d7f1bae3aac64e8de29d57374c1b18de9037a4b146e7852d2a5935fe077914f1baa542c8fe838d2bee3772556c2eb21e51e5e1f184bf089a187421d88210f0a00ec4b58dd28eeb1a4c3664363a7461dd43cb8ddb1bd603b41b14797898e092607680c31bd6007489182491bad1dd607684c7027e378c6e9806701861dd46ed8e8501aa448c1758dd71bbe37b40dd92c51b9e14a4a964775a162453c6ea80ed098e04fc6f18067018637841f1844d0eea379404280d50f2e095c6ee47979c2e374c0718dd502b2373c0dc85290f2e12fc6f682f10486375a3cbd35b08711dd609f8de31bc2113470b8dd301c601f425b87751bba05646e781b90a5235fa3bad14f04ae375209fd2a909a2511c09f8dd70c7e37ac00e80c301da435c8919438849309241278dd520ae376a09fcdd309a2110c2a08dcf0372148ca23861d00ce030c07682311bda22ac6f58ddf003a0d4406a813f05de1eb46ec82d58eea3392118d5ed1ba5000e0388003087504ee0b28ddc8187030c6eb80bd0f2e342409d8deb049257ba09dcdd30186375c65781b51bb60b54071813a836b02f406783072066547a09dc0c31bae04ec6f488af036a01e40038dd10392373c6ef8eab06a208c209dc13b039a373a09dc1cb1ba2377c0618dd706a204ec118d0bb046122be25e88af1bc508c60618dd70f2e34248a78dd503b6033c11882430c3a376c8c990850d1906d63cb8d09229e37540618dd700c606d405b906b201e373c5568de90396377c09d8dd0a01f030c95f8dd6955b1e5c684914f1baa374c0618dd71bbe0914556934c9d571e5c68480c31bae06d486a813d069a2ab62938ddd02ca379a3cbc7971bbd22be26084b91bda403c6f247978f2e37ac0618dd7036a033c17088af1b9e07240e68dd11bd2374c03c80df155a376c75590b50186375c03181b524fa209c6f284c1097a37b46f1900f87e222aa755c3c923252ab60618360915f030c6eb8351036a033c65788af027604fc6e881cb049a37a41238ddb0a4e37544d98de705820782457c0c31bae0d4417081b5019e1eb4407824d1bb60f148c947978186143612a8dd683e7126c26d40c3836a02f406781f31b9e07346f480c30f2e08fc4bf8dd502b2056c6ee8de7115e097c6f68deb098246b431f8de10a1a378a3cbc1f3028e373a0f9c79703e6030a3cbc0cf0472006405e905501851b2e0e5875c83e707cc05e86cb0c7218fc6f68de3068e374c067914f1baa377ca63928501c637746ed838d23251b2e6f58eab1bb60d8e12d95ee83e702f4067913a829b12fc6f640c3819e34240619283047e375494081f31b9d030e3cb8deb1a12017c0da80bd019e187431c863f0c7a37b46f184bf03e6373c0e48ddf1ba2374c172807901be3e1c3ca879b1bc2438c43386cb018608e4a8681d91bb209ec14e82fb060e376a061c0c9018632bc11a928106c605349268dd483e707cc6e947979a12033c13082691baa37744bf835d1b9e1e5c6e948af819e051c0ac897f047e37746ea86392ba11436292900f29c907ce3cb8deb1a12037c6ef81b5017a033c02f8caf115e0d1c4bf82392a1a08fc6ea8019005e07d40f98dd90c3a18fc31e863904b21c2c6f18ded1bb612fcaee8f870f02378401c84551bce14342139035060d22be3cb8deb1a12037c6ef80d1019e32bc5568dd504b209746ed8ddd22fa37b417294c71bc618fc11d9117280a376429188af00f637a42608e1ea2fb034405e80cf0c72460436e911722f9531e0da82e5097e495c2968de90396374492a807921b1495e9ad8e1f00f642e60058dd90882187488b4aad8f2e37ac68480df019e07a44bf931b2506378c30e86391bda12fc7c38de100b6183ca6347979a12037c6ef81b5019e03240618caf0f2e37b4b03826104d237546ee81e912fe4a2c556835f06b20d1c30e86431bc61c2c22b96031bd2072c6e89255219642e43d7906b1bc220843c1924d00e213f4001843b096e495ab03cddb04ce34223cbcd0901be1e5c6e881cb2075580e06f81b5017a)) (q (ReplayFast.packedGroup 6 0xc6e780611bbe071441387c5079a07140ea400b801237a4000c00b0276378c0018dcf003e009406184c71ba603540dc80ed1a12000409fc529274500060048de9020a374409d8de30006373c32480f11036000403e84511bca37842c590488017007c01280c301ae4332004c0091bae00ac6ef813f001655746ed82e904fe187411d400b9bbe051409d8de301e2000c6e7813f22b21ebc41090cf0012375c0e3852d020a374408380610c9200ac87595dd0016376422082ed0c3a09043978368828b04ec6f180f10006373c09f91590f5e208486780091bae071c29680610c92051487595dd217105160828dd1021232bcaae8ddb05d23b5430e827e827f00246eb834f1bb655741a380031b9e071c09d8de30a5a00ac11e86e1047100260018dcf027e574c6ed813b1bc605146f6862902f2000c6e781c70a5a1924078827f001243aa0bcc13b1bc6000c6e780f105ce37646ef8351078e45620a2d5d31bb6000c6e781c70276378c296864901e20bac0a2881b020a3744016802b00f601f46ec8de5099e1aa414d818b0919041608283531bda007c01280c305d605e407780d482f30d4c2648dec820b000c6e781a71bae04fc6ed81052aba069c6eb8577003e009406184b501aa03b44164105aaba0d4c6f681a71bae000c6e781bf0276378c078802d01a60bbc6ef8dd906a20e84082857702f212dc2b88de50dae12321a9c1a71bae000c6e785911bb655741a945918b2204ec6f181a71bae18a40018dcf05ce37646ef81e32be60d448078529274637a22c8c13b1bc6069c6eb86290006373c2c8813f04fd16c6ae98dda8b23000c6e781a71bae0d4e09f813b0b22378a13fc13b1bc6000c6e780f1003e009406180d701aa131c2618de91abe37920d3c02b034e09fcaae84631bb509fe0d3827f005607042bb427f8276378c00f8025018612d425f84bd1bda37a417890e101aa03b47428d08834f09fcaae8ddb193a069a13fc61d1bbe09fc6f586330c720d4c09d8de31bda164625f85778006373c03c81bf01e2192486c43538276378c6f684bf0006373c0df807900c21924078802d00560d1c1a78ddb2aba08e4a8687950f36034c6ec87b310ce0e840bc85711a3612343ba8de484ff05c409d8003003e0094061865b06a60bc413f84b50aed09fe001813b02e2196c1a982f1028a373c0df80791bc6018432480f1003e009406180b720d609fc8ac8de909aa15de89480d486a7528c6a7864f0e0a042a09dc0031b9e0d4c09d8dd7027f0d446ef413b827634242bb8353068e00ac31f90fd1bd6099c6ed413b86a60d1c0018dcf005a005c015813f20aa02fc0608239088641bc6eb84f90a920d3409d44f58006373c01280c309e915de016919a89eb03bc6ef912306a2375a1a9c4c5002e0d4c8258d0886a70d4c6ed802d088a09346eb863f08e7099c6f543538006373c078802d06a60ba41738dd71bbe376422184450a46187497f83c7a17633921a9c0250186223a1a7c2e904ff00acb0041c1868e08f2082c7b9101e1f840f1835104f60be48a84003800604146f682eb1bb60bc46eb824d04964ad468441058382000c0808dd100f204140818649195e0d3c6ed82e91bae09fc1a992c51a1209546f583c70c62378a1e3cdd700c612fc99a879486a709fc001834f1bb60ba46eb8063020237440e080790c9241c43ca92c5034d09fe0808dd100060d3c6ed8ddf05ce37641d082e91bae078c0e080d30c9203c401690e30f6609fc0bc86910d2615c42468de4869f574c6eb834f1a1200ac0818105195e099c1318deb1bba0d7411e863d2a610d3e00180bf2ab10706080954a8007000c6ef41a7a66a3422001d13b1bae018c0808dd100f2040c32480f10056070400181450c821eac0d384b509a61354267879d1bc637a46f288310aea345c1f383a10b6211ca0d3c0032276375c0828103004a32bc0d386351bd6030c12782551bb657a468441a78c821eac0018145020237440e0913b1bae041408180f1005a00ac27a8591034e37943ef917d0fa237642b887cc834f00b40018591028a04046e88649038244ec6eb80630206041427a8641101a1eac078802b195e1a9c8be8dd90eae0e846d083c70e1605e41e18353069e17542bb88710f7a0f440d346a780c632bc34887570e161a9c3ed4591800605140808dd100f219240e0913b1bae018c0168103020a13d43ce88310c821eac078802b195e37a42c88de50aea345c1d08dd922fa1a9c348870b08e60f9c6f185432bfd16466e887df091a121c2cd85908fbf018c34886a90fb71f6c6ec44f5995e1f7c6f484bd0972378c6f295ff09ea3c323efccaf10ca378c3ef84b71bc921962a095fe8c8300b40818105000604046e881c100f2192489d8dd700c6051405b8025003e030c25a80d50c8237a487080ed1bb620b61268d088fbf1b743e7c6a50eae1c2a320ccaf097a378c320931c828b007c01280c301ae43ca001c1011ba2070489d8dd70206192400f80250056030c6f6800301ae035426284c70986378c6f48de50c5215d40a2888b105a541c44d85b18d2245f46ec4145898e37a42618de50aea02cc43285b0800737b43ef81450202374403c8649038244ec6eb806320e21e6c433802d000637a43e78629088e378a3e7c6492a0e1a443e74003a276375c838802d2322378c0018ddd048a) (q (ReplayFast.packedGroup 6 0x93411c8dd68003377c00195fd02f201e46e88007068e00346e781c50282342400080c31ba60f3486a91010f5a065c40781c082f30d1c0068dcf038a000c06b81411a12017c41390df0f8a433c0068dcf038a000c06b81411a12017c00080c301de374c6ed90cb079a47146e895e528a901b60f4924c801b000c07781411a12376c1b0800d0296376c00180bf028234244bf94c8801b05046848001018605440058ddb001a375c1ae8178801b16c4005c0ef00070034005800d02823424239800d0282342465780031bc618fc897919b07ea01b469c93e5131e05e61318ddc80db0504a648d08800705046848179001a000c69c94c880070504684806d05da37646ef80031ba505e603682f11bda0bb46ec807b1bbe0b4406980c500d6003431e823303e237940f98de107c605e20f8cded1bb201ec1f381798c3a12fcaae81411a12017c0008caf04b2098c6ea8ddd020a378422887970876379c86e815d21be07146e7410580b6183c8b2924c80db01ac006955d0282342402f80c321a6379403e806d1bc612dc1f3826704b2098c0828dd51bba37b4941897f06ba0b6430e8ddf1b9e071486f90dd08762254a088de880db01ac06184c501aa00a400e8deb0c7e466a006cddb02f2003426281051bda030c03691251bb20b7c6da89c1091e08c4124849f095237946f084bb0d260f94238882f10ce1b32006c23102f232bc6f1800d020a37b426d8db5034e07c4183848f097e050468482e71bb2092424f84a91bca3784349845108e2449c21d41f187ce0f8c8b18de4834f136c6da905c828b0b9ca01400d9bc6034c0d3919302f205146eb81411a12374c06f84b501a60334063805f0002030c08290e1098642d46f68de91bca06f403e90df0f364374407927f001a578a0a2c1f10ea605e411884b51bd6397431c814504aa093c6e94255aa1a224c166424f8282342406f87530002030c11a8f871bc2129cab9859f264a109430794a683e3034c18341a79bc6034c18384b50282342402f800101860a7412482b7058237646ea807b03ba091c6eb8dd30366377c06f81bb00060b743cd8d4321fa1f840f8827b034d09266578754846308c46eb861d049237c46f686291bc648944e0904f098a0c146da91b2849318740bc8deb0492460484c868c849305e41188dd705fe187406181051bda18a46f184c5111e00a422242318c3a05e46f582e92516445c18382cd0d7a1a220bcc0c3003a08c41248dd700d605e42628de30c3e00246f642498462007406186210c4637b46f182eb223108c60a08d09046201ac2864231803a05046848001018632bc118825504c209a46eb8dd51bba448c44981e906be12d41ac9335249a37841248f871bc50926268876084630074127414186a203b41188ded028237ac00e806701861324124424f81860022124c0d505e2093c6eb423181da05046f582310c3a187c6f186211bae41549238e74846305046f582311bc642c46f0844f0492379c25f83e30876207442880ed21ae17e41b18de90a4a157439f8ddd02b2151c60693d71815092607681411bd6059486b95f8846313140a08deb003a019c0008caf0462376c127825b04ca375c6ea8ddd009a07a401883e907e60fd4a8983370c8a1c2c11e8735280908c60a08248838309fc0c6414186a2070432d81051bda08c407690550036411caf581408383385caae865b020a37b41188dcf1ba60d8c6f484c10372378c825852d0032013c9ad8de124d60f8c6eb84410c3a070492b42318cb604146f6823102b237741b18de909820b542918dd3193a376c1a785b30f890d4664e8dda869f55742e242d59ba606f41b18de8846305646ee8e831bc6000406181512a6e056c6f38dd306c637a40de85250462376caae83d303aa1f2486e9322846357d4af041a7831a37420bcc0c301de448a001c0df068e017c00080c302f2376c0d38ddd00060f020d3c1791bb60ba416e807b10c2037c1a3806b01860d746e780031c3e363c92a8081227a223c93d400381de0ba406184b51d56448c0018dec82f30b7403d886101be0d1c035805f0002030c179826704b205e46f58dd52be207a425a81a7069e01c41188de100b60b521a7c4b500d60004019803b1bc20b5671e904d1bca12dc6f141a7879a1df40d3880b04ff0e748e5423188a2116c4578de31bce37a431f9242834f0004061877d0f06202c3e5915128aa430c6e841799bb637741a3955d00be01bc00080c307820d6c0b3414581de17a406984c3060e471c15b86b2828308c46eb413b8bc61862082c13b01da34240828ddb1d0a0d8209dc1051bb637ac26480c30276002a09fc3e9115504ee178863925e904162648caf01de0bac00fc4db1b6a03bc753400d868e464c1e28dde801303bc55640038002009c00a8029010a00746f28deb096e378c31b931e800332bc016813b1bc604146e881070212000425a84bf097a12dc6f68de91bca162c3e7848c800300246f480030001002eae98dd68007007c0058dd70276378c0018dcf0c92050409f8ded0c5200346ef414181a6007c0058dd70276378c0018dcf01e202bcaae8ddb09ea0bac17381411bda37643d6862905a904fe00f800b1bae000c6e7864901e20bbc6ef8dd9038a0d4489a401f801237a409d8de3000604fc6e7400b9ba6002c1768dd900f619241748ddb2aba) (ReplayFast.packedGroup 6 0x1c2c27dc4fd09f5431e2d181ac89f713ec01850c3a1862d341c28b20a1870df41bc8be4a1772d5c5f783b7173d27f685d89fd06fa285a85dc379070a28121fbc3f728fd42e63b290b58ec62eea855c9f9214b0dfc50b50a39cb62c3a849d48f177942265f1867717dd421e07f8cdca0e7165c74450718a2241824ddc5df0d8a3642394ccdd1cca18621c8c3910e5226ea258c4b123a541b60a084cf23e9417e2dc875ea09f31e421a8c949a8b35146e6504d8d7217c414386ac916f0a2445b497b810625ea807c0bf22993b8688887409d831c4489c4ded9bda417a6e9c1bd038e3b021a6c34d1dc1349e07a819d22e103266938dd30192166c23c93b29a63351c89394e286a30be41028350935b16244d68d310a35208e27181730dc111862a8907b104611827dac2090ce618ca796c72f2acd3c962d886589e2b5614382920a9e1b1a3468f4ef58a9e05aa774c17321f21fbc3fb87ff0f8243dc1e890aa9d5743a484d4ea79bc63bd46d04e8783960642742d47d23253a0e36791c69ceb0054aa44e5d8bc205e2316c5df0c59395626784849c7f153c94a4e3d82e63a1a71cc07f058d387e85894fe9c2f1f243594e0d805a006c09b4deda88e4d5a0d0c173297a421c0d046d38da6471a553c17309c22a9a588cded0f912a9ea7683a693f72a9c4fd8113162137b686789d89bd741dc7324de989da48ba6f3d3332135200640083a89bcb036c0494de3876e0e9a6f0c70706d1377e18982689bbb2e145048113157d376ea8b851e85bb0b8416e8f7e9bb34be42c74dd7a1d20cca6eac5c70e5a1d722d9c5b30b29374e08381929ba3047c096803094e34e9c84446b3836e29c2191c5e90d650ba619182e89b9f06dca4e450d807614326dcc7111c1911e623c91d89b430de48c34d8f80f655e2586c02b1619008e2f980228beb17cc2fa45c9849a17226a3c4b71a8d35be2cf942286c316841b04d67856a4ec2001c0ef0005357e2d2946088eb165c23a4d5b8bd255f26abc0d92a45355629294e49a2f0664a704d09871a0f724cbc599132d339635a9184999313b4ab6419583920652663c0e92b7132be2cf944a8ee707ac3b94c9d8e4a3952219c06108652c3600b943c8b930bcc6dc41898b920622585c32126d92b462ce90f0955b015c8514a7181b645b24ecc1bf2a8107ce26181f29017175c32f85531015270678c9078936b1c7cabd496d8e4a3af4994935905e225fa405c80b20f122be3f482b0913705c42ca41fb846a07ea44ad4c502a1223e4058e589117546c8bd851a90cf15ac4da48659dca0eba430c72f264a0c7c774482f8bc2482a1b6c55706d920b6585882d16161c8c3b38f4715a120b63b18b0c901f15942a3480d8b3e52aa405d29d108919b6336822d1f551f8634193428a17044c28541a1822606823efd0b102d117f62fe92cd0f2d1f6e9b98383070a2b421bdc7db15a62c3c1bd8ab48fb71f6c593838116ad1f6e1b9837717dd1f3e1c494fb025642923e6c203040a2c0a359c6cf238e1acc35c842e8f73040c19447af8b4a14623d6c0592bb11e867d68cdc8f3719a4a0b469394fe4214349479786260cca3bad1cd12d91d2610491cd11c51cfe104866326ea0cd237acf7f07423e32375c33f0e061d22370c46d0dd61a52354c173074d1a9e39189848d271d9c533464f8d6e40fa09dc6b502751926105886f0fe257242fe464587fa043484943638e4e0e6a129c25306c51906a208c05081230ca31fc40f0c6518f60dc81d08c6b175c38e86f48c670c4c93346238bc6030c35d813b13b2014c15c90fe8bff18e4a8145f98e56170436c87588b8b197c78a45b3831a064c0e5858e8b63468422145af805600bc9e689d5085502ce2ac884d109e205c3e48439016a02cc0e84591897a149421c8cc70ab115de395875c8a6312e42d7450d88b6358c876896a89eb03d43d044a789724962246c1af00a206b20d8c05700a606c2239c27527710e9634b929f074911c635c915a88770c5ca3f946287eb273410b817887a703ec0c743c780a241b21e2c051014d071610b8753038a486c1a143c18d620b34267931684a735bc1298d6686bf33241af8c9086c735bc6b38251048a35da1b0c6f720b90d7e2f98cc914e10d76017829305320bbc298427f841209fc19a435b86b60d746ad82471e590d7612c82431aad0d6e7938d55049a3c921a9c02b002e08821a8d3190bf90d3e35c828905990c26ab9875485db21bc3f892eb0bf90ba6992923f0202445c1b742e7a7660d0a16ac6170e0e0d0a14fc40f0bf508be20f822e84ff4b342ff427b862e0e24856426984124a4a132c78f2b5101ae042806b05e2431a12dc4c309421222005c00b1c92389414f8e3e84ab0c7ca4a424f8e1e4d02124c2751c7108ce35f84da846311b4a1b956080db01ac03641f182264ccc28541c58836108c28b93c883830a9c8a3832c82f31af430c414d8aa640020a0c6b905121ac2061c47d2315003610a81350685002e0058fb505463db2005c2a505423d82001c2eb0611000600080031bae0b846ef40038002000c05c80c32bf6377a000c00b1bb60504684824d1bae002c6ed800102823424a6481e9000602fc0a08d090476002c6ed82671bd64c6c31c814d1bc5001e18c83428003000cafe80010282342412c824d000e37540f48dd6800f000c05f81411a12)))) (q (q (ReplayFast.packedGroup 6 0x2fe434493490ece0e645d043a388d60e8c5b48c051802300c344934906e21d9c5d19343143f0e545968ad9062a53621d1c46b14f6103c60a83a31832309c270930a874711ac53d840f0746305c8be8875108e223c2a790790ac630221d1ca7b0ce60e8c2358a7b182a103c21286891d6a3c7c2a7817302362114439917d0b46287a6a8c40f084a1a2475a85cb249930562078b6d16ea2dc497a917c94f74bac23546a38ece3082235c6cd24d60e8c62886852a9e109453d854d1846103c78f92590d4611ac7574a7b8d0a553c2128c23081e3c7c3138c190d472dd40b985a31441189e92b840f1e3e49346bf846b82e60fe63b185a314450e8e235846707461c3439193bb090a0fe4385830f22b6189c5f98bf117ea2fdc27085d70eaa1a7c8d893130b562cac98185788c4f4eec24283f90e461c3435187550d3e28743138ba2943b1d9c60246a388ce1a8c60a8c19182e3adc8be88751076125c043847114f602340d78a1c8d47119c6a886a2a633309c985c29f0a9e046c808c84510e6198c9a34d51881e223c2a7811b22a62112351d3bb090a0fe4391870d18421d9c5d487550d3e189e80893131aa10e8e935846b0a9a0e8c3479590874711ac2a6925918a21a8c342954f084a13843138b75185e309c61086410e2e175c78f8fc107462202313c4e10d461a14aa784251846103c78f900d1f823abc1d18627257f1d8c614462799f6175c44086270eaa1a7c80d4eaf881e2ddc5b88d7f101645f45b588750e5a50fc2a246a38d463144342954f084a4afc611446b88d63abc3918db325ff2fe43b38f47174136ce23887231b664be660c876725db3d1c5d34db3a5364bac6d98b69180a300c53b85d70ece2e8c447856317fa138c38e901115b20c4c105936a9b67138420792f916ea29fc61392ff053f309c2eb8eb525da196c599829f062a36ca97fc54f2902046a97cc7231e8e307660e876717564d1c97ac875108e046c2a7888ea5d71c8c61087671e8e2ea24c6c399131940461ca898c9d5f11ac935929b084a4964aa78685184631442078fc1249a3c7c6bf83a1200535fe2078b7716e2202c2de8b6a88d711ac3868d01a1321a843aa481f8ece2eaa235d26b1a02496423586cd8e563aba235c4252a9e1a146118c51085e1a442079003202249347d3846908d60b8495a86a10eb6406c3969241201a18a46bf881f0d990e7e5ba8c2f184e0e7c38b95c0a58b1d8c5bb52bf881e4ad667d8754a55b306494ec767174d4a2e602876717454a1638e85d722ad4a06610927f8ece2ea2680cd0124d549ee5ba876716b1340635c8425211a1be435586cf0daa553c3428d0119f6124465b80e909b549ae5fd876317f1496660c92578ec6306a92ac7631809493680c90110aea3c7a611cc230ec63082923c5751811490e1449367028148ce056896900a604ea90dcc1114fe30845fc8b33233e43a48005213841637228fecc0713ca308a241c01309f6120c01851d98b2e24ba352c5970b721c1437f858f0d4a45ba8e6c5990ad224ba323c0130c8d472e2cc856b125d4716ada8c06a3671b3ca6b516f8b721d62820c59b22953e762e091889c171b5c3ad4c1d8cd219cc60e44fd8eba1c042cb8e0b0b1d06362cd847d0d6e480c2c9904109fa0632497c5b90ba524a636792f092371d9c5d8888f8d123ad2315c4170f5d104e2ef862a83af0f8c20941d38d6e168494b40cd86220cc2065c39307b102ee7ce8342815f1ae435640699aba0eba033c1d7015e074a00fc40b0bae223a009c06906e2019c4948013019a032c05d9327125e0dd448d8713003e0f7a4bcc08d056124a63b1806906e24c9c1be892880d301a48b7897880d346cc033c06900ce15bc0b651b38732004a8c3c6632671160e2c18fe49d9716649094d29848e3b2a690cd29033e348283ec57109093f9e2b881769f3b1c2428f49478d7a468a481d07d065d238e362882c86d721bc3f895c911c5004e1b583710026251c481497181461afc16749598d7a49a21b5c9031306527c4ac836b12061d944c1890306f224ba4acc90313063f9c1bf8902928f1d9c4b84921849635b2148c29112bd0dae397836a8697103c405434986960d24768434d869a3e72481c95928de24848c3946f12b2251c1b583831205461e397895928de24861be892092b325643918947119a25628c2c6cf26b9460612c8d86a2fb175c32e85faa2e313bc8154d4f8e0e1c0c384865527f2353a8b6c12f24661c24a5951658d561ac4177953ca2c73d8c3a18f6aa2b71b3c84c47a98d7610742d287a8a2b3169c2904fa58bce07a430a4d198a6a05aa473c8e71a31307e60f8c8f1f4a325a473c8e7033e06646fa51518096412a8a6ce4d033e3d0a89ec7ed055132a689e867719521a04610513da27a5534617513d8ce632a2326c64b0c9944ee0468000a26b10ac21386bb26b144be57191298ec62b82893cce50521448e28581131bad446688c8baf0ec62ec288cc7650ece30ba702c07700fa38122c3c587099a513a4aac9552bad44465f287671921077e0cd81dea1ab07a486a510185f20bf455250f38ec62f8a878ce6b10e622b468e50ed8b3e1482875d0290a3d438e871837906fa2f5a871cb45070a2c72326c64d0eb543661788238a1ab4f9c989451d9ba214723e7c4e317810fde04283f70f9d43363b18b7ca197) (q (ReplayFast.packedGroup 6 0x142442487f91ca60e924a8c39713051a8e2f78fc687f3065488c870d0b4649a453686a316e21d9c32090a115c20fe4a8886a114fe486c599919f0a9e1fd475a887328510fe638685a316e22fe461583f912a23062350d23f0d4242624a8c5b9132a4eec4a84bf18d7e4a5a5f5c5b924052dce009946a96e34174327802296df211c6e14b679d0617a4596d0650cb12cae2eb871d26d52b7e3b38ba489af469c2c9419595be2cac0ca8c23165a2d9c2dc92e1166a0c5426c8aa70aee30a42eb84d70eba069c3af870115021b0ca82920302e24a846164b67832a16e43b18b2d18462cac0ca92e116660c5426c8aa70aee309c2eb84d70eba069c380875f14fe541490186c302e24a846154b2d98a2308c0ca85b923b2153c5968bf9185e02745b38ca916db4b645f54b67a5c20df45994b2d832a47642dc92e118462cac3b18bfb23fa2cd418a8ca90a9e165c2dc8b2d25e224a43618c2d23fe4ffc23384dd0b1d2cb62dc92e1166a165c61485d70e3e26dc44084df18252cae7578adf832a2b5e2dc8e06954f1bdcab34a1f82e63a9a39dc20b0226426c422884910e61fe419983350de21cea50ed4cf0eb526362f494a48dcb033c05e83071a1117de35b959c874f158c94a41958bee42140ca429fa40e0e9a0cad28b0bee51cc2fb819524f60a7c3728723143a308453f8ae10626082c2d0856f1d6a487494a86890baa17644c68c2a943b1c8c93f876714ce2b0c2d08313041615bca628a8b0d12487494a8b172b3217545d6898d8d6e3a0c367906529490e96a628b32853f1b9414f92ac873f0e7c735429f89c24a044c68baf14fe53145998315076e0e9461586b726aa28840b98aa71bc616ac4019583184e175c14f43a5876e0c542ec8275204e0e9440186c310e222843908c10931b13844c6876714ce28745068173143e2eb484c8e07231e1b3c2d58ba517561c84aab4a7b8ade174a50fc3150bb209d495083a90d86200c45088710e422e9250ec31526aa29b435b8ba5175a1c842ec827510e2220c9f68696931b1d9c4b1d4c5162d1b9638690328bef31446549119032a308c75785f7183630bc27080cb15c60c4c3728a810ef7082c3bd888f8e2a1cac61485d726d51dee3ad83d906e2082ca0c8dc9185a1b3c61446e5a066004c37b897d0eba170c2e095c68bef065488c8c231d5e1b943b18c1915c217dc9e88b328bef138438d83770b421deca2887411dc2229c2fb92148ef7153c2a9929518211b9675787130ec6306427094f916660c5438d90310d6e1afc6158a7f0bb21dc44368e7c8a8b1afc05182cc873f44f443b4395862a1c6c438429f8e3e21c20cac1950e464bfc0ca872325f21dec14f81950dca1c8c1cf85d907f2258c60287671746223c1ca8a1902e6263426e84e317fa22842b185bd0e4e18dc2a2498da7da1b82447cc0508da300c44792cb0ac6220c4438bfd10ba138c38e956110e216ac18a92e116590fe6236840f09c20fe432d8eb50a9e046c422883f10fe424470e93ef0af10e7e14f81950e4630ac3b38f4717590e5600985f90e461c3493486c1295e0e7c1ca477ba5d60652372cb7316de2da45b68b750ce60fe6207846d0ef64fbc8ff4195a4d6314414f8425032a1cac61183f9183230ac65483a388da103c1d143f9a4ae004c14f8425032a308c20783f9003a307c23685f909121b9436f8fd12026547c00443f9881e0fe4234c46d25ae4b9a1fcc76318590e8e3bd93db23fd0e7e3658f3e872b168c3aa848d2aee0c341ed4195aa9e1a141ca8c23081e065460c8c2b185e309c236880b23fe304436188a0832b495c95f84e1081e45f40ca817102e60fe453d41959e3e0e7c0ca8ee6872b2dcc5b78b6d16ea2dc4236840f0d8a47fa14fc29f074611a44c68bf317f22fc45fa8bf709c20e524c6cad7053e0e8c234898d180a30046018a1d17462b7c9a4934306e2287a50eca1d131b0a7c1d18469032a2cac207898d1832305c8be8875108e223c2a78505200213749288c08931b0a7c1d18469131a1384595840f15ae0a7c1d1846926322cac207829f074611a460e4b2ba5d60e8a56fc29f074611a43444ad7853e0e8c2348c1516cd11a6391870d2b0617a42c481cb24a61c2a1d1c6cd24d6314414f86852a9e06540b884251846103c77383a3081e3064613839f268d0e8e0ca840f1dce4afc207817122fa495c1cfc875108e21b484884e123be046c2bd850908d2149c0e38f7929cd0a7e36683a3073e137414f8bf917ea2fdc1cac68926921d9c5d09343072a2cac8c38ad6853f0e8c1cf84dd053e30046018a1d17461a249a49343072a2cb48c38ad8853f0e8c1cf8d7f1a02305426e92eb081e2b7c613829f0a9e40442824adf881e30546a8888f0a9e1a242829349108a0dc41ca887322fa3ed456f4d51a53a354432e881e9a030e8c1cf8d7f1b661bec68050038056503a60acb6f182a2da21cfc39f1d6f1a3c3134eafa58a2dd2313d5911ab61534191439fa4d60e7c628446b82e602340d2439f8746553c34284dd084a11ac611840f1e3e35fc313839e9aff1c04a278587231111ae1d1954f0d0a11ac26e84251846103c53dcf1f14f60e7e1cf900294f74afc78f917d0ec621d460d884702e61424511810d035911ae2128b6f16d22db45bb8b71081e202c6bf8b6b249a513c36a88a0874711ac8ad846b0746) (ReplayFast.packedGroup 6 0x5c05449ef93de13342cc50eb891a02a40d741f983f21aba2d9c16b22a205b22ccc4ef0b3216cc07d859484cb4c9491f8ee504c9438638884ef0e1504d638884331839048e09a81229817169420f851b0a32105c6d9441f8b4a13c42198db3083e1482329d1ad02d117ae329865109a217aa600cc0b0aa63002869c64b0a8d42263b29088a19703ec0c950a18eca2f52839d2e109aa4c4a822c76515a540a63b28a14974f2e9c87c4123824600c2813c737195111fe3b1876517c511d62db858f08ea11fc240898aa023135460f4f4d8db61b6406a4dd789be044c6eb85069b270e141be8b1689ef13dc6c94de98abe54bc6f44f2789c2511487c4ee78abe37a271ec12f13b52fc62d08bf09b97372c50c4b2d965a471a6edc3151b9309d43494c23a50e0a624f2c31f2afd0dbe772836e925f1cbc97093132b4248fa485d02b031e0f4c6ed489b88ce226a447c8a50e811a9e13a869a872b05cc271902f0bb20e5442c469388da138c0b98f4d0afd17762e185d2832b065434986a718461a4c773819522da44bc4478975185e288404e8b43101a30442d585c30b8216e41ee8c191666138c2ee8b7525e617642eb8c2b0d9a309a2eec3db01de17744ca890b296d223e3b1897d14462d0c4068c130b56170c2e085b91836138c1ee8b3506221c844478b7725e617642eb892e911f25f41ed8c150bba279444794b687bb4c4c1c6800907b92ea687c84e3174f05cca21492f98521b34616491baab61d6a43cc86d10f25082349cee7032a4044497869317522ebc50691190e6e416c75a83710cb6167c5a191cd0ba62e945d385ab09c63724561839112362c5c188959904122eb419691b30fea1fbc5338305043e1fa484882fb1e4e0ac40cd857a9b9340446e491188d27404488c905b072e3ad4344865b06e206541c88723125e1c443b38c2115c22cccacc8209185646ac8d986cf0fea167c5a185f914fe1f5417c941f0d2608a4628492fa0223b9c0ca8e3d1752283488c8eb507222c5c3448b590b3e2d0c49785d3174a2e9c2d584e30e424bcc2ec90990d9e2eb271ed011032a446482d8391072e416c1b88ee7032a24bc3b38b75184228845708b3318320edc71e492f8b3e24ba809c72b117e1c2a808c1950ad2446205dc51f017613cc2788215041e00c2803c97b0eb53f1e1ed93a71f8e06bc800c17d18293f1e16183da9ef3170c7b7c6dd0ebd3d268578f3f8b861d72792c5c318293b9e0ca8ee71e2f04a42d3856b0366436c8ac4ee78252169c38887550ad6174c7c085c104651a4e28d8519021a1a4c1fe8f489d6354542144eaf8d9e1e624f2c9e515c53746ae785b098a31c143848f2493cb082c540458981aa03a48e042df8b4e219c094856b0ba616240d6419585be42140ca8c5085d313f4397932525c20ba42e1818e8ef7063c1e98353000d10463b18b32832b065416f93a7231e374461184110a9e0f641ed8371071a32a43bd85a10ba617042e184d900122654485875a8ef7153c3bd8dcb1d5e279459a8ae32a0208247714eaf8aa63a2e3b18c109b97288c2a98a1a8ef748dc6f185c10e7702fc26d4411984637440ca82df09fa463c2088dcb19520f641ed838d1d5e3a2c39d8c2f166a4c445718a8106221dea39dc763183229fc39d8ae09d5f16841b0905d05fe0c043ae86fd00d123ae478818f064e23aa6e5c5a1274e2dc437e86f727264e545b94411984637440ca82df084a1a3c654841107b20dc41c68dcb185e2cd457191c506224b726e5cc2305be32a41ec83710ec602745b68bf888230f240cb83d907b63abc2fa8eb12382058c0af9017200e3d3c6e5841129b53ac66b380e7075a0c1c3818e0a9d5f0f6c1ec85a3274e0bfc6f1816323e647040be8d67182a17047f24de39bc648da745d53f1445378e2e185dc9ba3032c16f44fd8b7213f2055c0e701550d462eb808d06a137261cb905a8027004c875497b802625ea6e0c013219513ee00984fa87ef004c1fb451d80261472556c013155936ce0098dd0838b004c0e242e780260b9a1fac01307e916be00985ae917f004c45f4d938026519221dc0130875354600990d2820b004c0824d01802653ba004c0130011327600995ac983f004cae34c1d8026364a4e6c0131399305e00993c0982b004ca584c0380264eca5fbc0131b812fd60098f3e97e7004c9d04a6d80264ea24eac01313a926a600989a8932b004c89245dd802643822edc0132089035600980d48063004c0184433802640a21fcc22710f50e96ab791c085bf4a2c00983a512922ebc5d491190e4606544a88ac307f22834089856f298a260c75a8b1706e2196c344959904121d24a8085f9175a1bbc2ed85dd0fea1fbc70591b32b061b3c8ec88730fd24244533821f060a16ac2e18ba71e2e0bec9e38e8b0af603540aa857908223b147b782df01ae12ec21943f98e1a168c5368b71174a2e8426f840f0ade48e475a91d90b56170426d80e90cb62e9c10481af0c0605c49f0886c874b0fe488c870d0ece3084510895115c2044c1d285a120ba0e9c53f8c110416137c2b794c51d6a2ccc7588689043e0c1432d942f28360be432485f90baa30ac74587d30d9e3834135822919390e961fc8767144244644a88ae10226308432083a5182216f42b1928f25c241cc1b88b33183254042709444874b2884570811309be))) (q (ReplayFast.packedGroup 6 0x17ec1458bab159a284c5e18a6902261fdc423931897571d8c2088ad3062209a2534cacd142654045e145fb8e6e2aa420881950ec6167c2b5871b14d217ec0868ccd0a4213741fe8ab917c517ee534859f0e362ecc5d58be30bb217ec9c0877097571c6c43b88730ff222b45d54bb38e361fbc4528baba5921d042aa8ac8957317644404a6986222b4a0e2c41d1d9500360e28ebb042e00349088e470846300a2fac7f1239d0c96192828507590a2e2d1828b06e217d409381b3035a491496a45f593ba0a2e2fa925b0515176e20c8c0285ab49ac2ed89d48517104438d85f51c562ae4093828b0e82229c420873714d22ecc5d585a303664c2c346956f21b60b525d5c5a316b71af494b4ab98bea348c2fa8e2b082229a438d828b0e82229c5ad884117664cdc55c933d0e364c2c5d54bb385161cdc73b87630a0a44642038bba9757210426f88990bbe2eac9ee8bb896b71c6c3a0810d114e1fc442092c91b862b22534ce2b2b7917d638d84110bea14041458741114e21bc0ca91b721e52006a3a87408beb168c38d8411274206b40b892451766194c5e1828b0bea1d045ad8a69114e0c5440046538b4615ac8ac939f0ca540de2aa8194976748f4977828b206e2eca977c5a30366027c91e88670ad64bbc8ac4bb397662f0a9d0c129024e2f0cacc8ac6a6a71aec9a9956a9c57168c094856b035a45649228423273e38aa5d9cbb3246a2e8a55cc31115714dd63b18b4317a94dce02b89f4a6db08248e7536b85f22a3a9b4d3530c354d9617d8a6a9e8b0b347a282cea6b72f245b68bba824304cc09089cca6b354344af4a518412081452853578eca1d8c59352d3976611b45e04a6996b609d45344ab9862a2ae281dc5ab20750fd60468273055d003696983f502f21c1c006518d81b246320c3c025030d37b62f08dec96e316a45b845af804e16ba4ead26b13a94d363819566a0e30fb483844798b3611e2586c02d161949ae2f2926a9c0b01e47024d5f89e2357a1e0c3c10d5910ee389843aa687033ca5b518d808246329a0c1c329e525b6341896c8b5f00642d74531837a14c21e5c0e307953d6ea4c8f5a893b1ae424e53398d6a4fa20e2cebb03890fd675d83f4982f4e9c60b44138e3a104a99ac7650ec62f8c3249226a08b1d8c82250a9862242a43a050218bb2137ca689426a0331aec30a4dcd8e0231424f7d019204211446e645998b32121c068922d13dd4cce1f7932980b210b25bcc70b07de1444a5d422f881610245bc41238e12357c18d8123045e300a993d57f0aed1f3e3e78bbea64713c4091531b8b46470407d81aea05b1d4c385920120594c665e78dc317854c2e3959566a6071cac6e052ff862a569232fcbe30cbe2f9a844c76321114be61c2837d164d4bd62369198a5e7044c6e152eb8aa628d296ed4c107b54b6662d855318d93bbe8b883b294db0c445894187805a005c60b8a6d0502061c06a4e15842a04ac0034d4f8dfa353a06ece152abe037477752b98bbe11b43534b418e2e2d02901c4e1257119ae33b866b172510462088cc08d4f0c543534b418e321c6c5a046938b2e1a4a165c2cb059137662ef8c2a8d271bfc6ec467b825e001a208c411204e196c2f0867b292e007472584330d7a52841b244118cf63c5c32d867b0d0206547f7871108221d8c6158bf914421cac5a192ad2ace30449018b7518320c5434944118d02471c20852d78b324862962d4a10e694afe35f8ec0a55b1cac950d39709fa1d743ad88eb839623aa7f7c5e1243536967f784571b494a76074909ca4ab05ccad3467ba4aa409c33d865b2b164ebc34086bd0e1e471c39c88cf25394a2e38788ce8cf719ec92ac68124a919ee34087372232032c33d525b8e1e496635d9030a253559c7a45079a1b6470233dd1290cf61cdc88c467ba252409c8e387370cb619ec1bd92a120f244a433d9044a0f3155c33d90270bc2471c32d8765164e0c4492d81fd239e1fdc423928b0b4641e44db9258a4b74f5c9ac83fd0d76496c08691c100aa488a950d0450e6e0dec2ab85e10eca2c9c50a83110226496c945c3fd080e57345dd51298e721a04894876325421a043959027238e007432d8c2b166629fc1bb928b0b4607f491c94af239e47a43fa87ef0fd21ffc9568b752166305a956c2752b4e0abc0b88087035d4a8634091c70e6e44bc94ec763166628841bb81132a021fdc423909b1b8630646ea8c10a5171cac38793d726b21aec94583e91a9e0fba945d135297601548e0528782362bf25b7d4bd02262dbc3fb4c4d8aaa155c62652818952109293fc16307b1376638285b91bb245ba8c8d5ff23221d6293dc76516c549ae20c95cca0531d8c8145259974a19ec5ea5253a9ba45cc36a8484a4a31cbc926c38d06cd48e60298057036548762f0932907d24dfa8e3d3d10eca471a33ec7650cfa19ac5f3480f8296203a0a7c4f9029d04d620d8134a4371074ae651c78d02471a90ac2ef24dd46d67aa91b4a40f2ba4416846d15f9480e33e868118562dd413a8a7ea3e742c40b751db819e02f41834cc18d021cdc660866b184d471e33e8bae826b178421181348e6b10cc1b2cdb32965051e0a38364829f1cd40a742cba13a0b2a8e2c4231399469e38391db0c2937b62f28deca313177c6c8517d8e5e3cfa8a8c5d91dd944f62cb8754844300bc00d8220a24b) (q (ReplayFast.packedGroup 6 0x4a7e32d8ce508213de606780d11ef1455e631846d186537de1168173011a37da723ce47044144765ab8c79192e319c354831509be1c842ec91569edf44a40d64d0b8632342c1e980d12afe3dba804cbe520124a7c9d14dff8e5e4472091c31b024609046ff540187de1862969cb650ece2e7a942cc9518f22e7c6338c9116ae1aa426f92848d53292c5cf90bb16ae1aa4643429f832a553c14f876717ca2fa45eb801f17950a7e6338c9108160a7a912d3110a110a7e5258c79173e42ec6338b57190e30bc83d8173053d47f696992d0a3f748948fe4ddb973229146398c8116a231146ed8a9e964f16e42cb8b2723f53c7e0ca92251e3d36de6db8c4a96570c545954f1faa9e1a1472b93f91e3e066c7a553a3991e324464593b92746323a804d00916994ffe6208c8f172e29045a68c7d1536376c6375009991e2e5c8048a9a833b10940ca86852a9e48949fc8ea91e3e067472b53f9948a28dc518801f14814fbe35886ab0dae49ba9f2d3e90ece4f92946d25307d645ca6ffd28d1bfd39c65448c35011a28c26ffc8e1128a37fc4994e019c0239c40005285862a4a129f6ca7516522fa45de8b650f9e2f845f6871f2571382e3b38bb09b8716e40c187090e06382a120cdc304813a962078ea4a7d329d450b8b29177a2f5c5b28be11bb62fb29f3c76717d14f9664b8c4b16ae31e45528a4b190e376c5cf53d98d8a208a9e5ca75142e2ef45f08b6502e6023470453c98f321d6a705d1292a090a4e70582928d971b2c0c853c18ece29d29ddc7671779366e24e8051069d33f66cd8fb887df0fbc67e53b38e121c0c8b2934d2a721d729d8c75729ee1aaa93dcd210329200640085530aae3042405cc4318e2053462f46418ec61d945f38bd50c82202c5e4522d9792154c5ea4beb8eca1d8c9ab8bbb17be2f245f3831509c2103cae04b638ec649ea313c28b0c4e11fa593d51f2459197e23f87650cbe1d8c5b1465f96821d8c5938bdf17ce197c5ea831509c6175c9b146278ec602743b2935b0cb6197c31385b9125126962dc89a517d5120e2dc8597200a120a9d7c6b720614ea635b8ec09fff0ebc1e98ffd819e0a541d64fd981a609026d8c71303c1127e0f085cf093e163a6d6c551146136ae6d58dad1b6136ae7fe8dab08aa3ffa67bcfd919ed36b622d844d1b591b4e2f486d324de1ac29d1cb9704ea2a6a9b7c1b3015202f4857435d8bde0d746dc531daac60b22912d225263a31728c5c6b723163f2c355531d880e102c62052258812102c61a501d920209d44a250058b2e4072601c31918060d749b741f9888a4c7491280d303f136c66d8845120094e86301923b081e310a9b7c7071b72300a9a7ce1d26de1a526dcc47b231536de2078c669b4f1a346724d2d898e136a686c0dd1a1934866db8d2d1b4e32aa442cd21110913de39884f7006110ae2f48db8848f00b421540dd91ce091c06e51a5a34a3fda99dc6b71b0146068329273127d43f6a8685ff29b9362e02d84289b03169425948c19b0611346c0461f9182360c30f8d8aa183419431b893e9f970bbc14946af8d5a1abc04286469f131b3ca6e4f57a1fa0f6a6bacf57267635d41268f6a9eaf3e248c08f569b3b016421548c18c4223026c3c60f269d094606d90c084973f2c6c3824b04a236726c3cd8704c63e227d1cfa31b0d4e7e63b8c8f003e324a9c0c7e912f14d3ea2e842a9f473e8c2288fa8966f1d8c59b533d85664f62833d1a120ce16c27a8c26304ba09447a852d1a5a239aa99bc0df03a932ae6968caaa65b153c22d84551f9e09647ba5319898e174a8d2d34f1b51371e07791a49aa7371c6a28d530aea31aa984c6bb1d814c0e920927323614bbe17586dca5ab102ca008e58a3e7199c20384608a27101c21a84608027144c6de841d0b4a1aec7238fb900a6004ca1890fea3d71cbc8b751b782524bba8cad17d16a62dca879c7170e322f42145c28b26ad3aee26c80a49b870bc43ad411f9b7a144c905811f025a27322edcdc31d76085c996833f0256176a854c5df29a538ce71994cca14f04bc810c56b0b3e177429087df91161f7a73bc6ef0a112db62a98b6c85170a2c79d4e518a261074a188e338432004a716c5a3252938ae041807f0599370e10b86bf0686370c38393ca9b87085c75d834305ce1c1c7274ccd8aca168494a47af8ac213b43d7428ba31e0a2a626c55715c13006728887697672f245d78bbb06da2f7a5d5c22d1c650a2e3b2828a95db168c09391c115da06b2006c12f00192e062f0930296d347ac3af46538b3e04bc8ca865295db0394984496992d2155c2aa8aec92d32b6c2a98ad8915b2da42aa8b809003313c2aa8c048bf7450c8d782ce89173134600428b86fa1c6c14585fb115a122c20887370ec62f245ea8801114e210488c93dd24b62eea245c7370ad638f42cf812f001a148420e896909161d8c9ba9227223228545ef8bbb0aaa38b2456c28b0e36104439b88ad0ec60dec5698bc9142a2004853950094d31cac4eed34d0e1522b638d84110e6e27741cd876326ea44644568ad30aaa0434854441f9b7a50c420f9584915b167c2b591f30a4117ee1be90f3115a17ec38d84110ec62f245ea88010aa6229c81088a48f9f39dc3e748ad8bf60df43b18be30ad604bc38d859f0a420ff420892e710e622b43a081950aaa4dd22fdc7371552) (ReplayFast.packedGroup 6 0x397a173cbed16520a7c05dcbbd17da11b45f0400b85ce1aa40058127017616743898dc32382228c9f946a98016049c05d8dc30c4f4704ab793f286a71b5c36a80d48177032c05d43438ce6312a18ec673190d0c362e086ff07b6359c186801b1a3502ee00580bb0e56189c09387130b4647040d69129063a0d0c45183528c4f002c05d872b0bc2049c38985a3119e3dbc18e902c817702ec173d2df001502ee313800b0fbe553c1738be917c22d945948bbd17ca175c38f831501762f2c27086a881772f945948b65062a2fa438f85d717c22574aa78127213e169c5eb8b2b09c602ec1fe888085cf1f7c313800b024e1c4c2d182df211e06cc0d687fb013e228c17393f3005a1c0c7a447fbaa9e1a1c182842523f63d2c1ea8fd48fbf189c00581270e26168c46782df231e093c35a81ad27da05c43b38b9f16ae3a9c64a46278516002c09387130b46233c16f93af231e06b435a86b903662bb492280e50a9e059c1b886268e3b4ca473983428d53103c440464188da0a7a2e8c2fb14e90e8e36788a0863709cc04bc46722e5002e8c7800b26161904005831b17e21b3404b85d107461aa43ef43a38c821744005831b17e21b3404b872b07461aa638e80cb0d510e8e5ce8b8717222dfc1d18b968fbf2e7c3398b968d531aa488e471d80160c6c3668bf10c82025c2e880cb2221025e395958b0d7a085c5ad8fb1279a2874166931d012e12c2320c00b06362fc4389866b0c811aa63b386a9165119ae277869314d119062e8831b17e2002c366800d0bf21224654872b0d96190438e866b190e2d5c5258c79192e312c0b984e3062a1c842ec908a8e3b174418d8bf100161cac36586cd0bf2122400686410cd61d9c38e80cb16511c76005831b0d9a2fc48b686a9862a4eec50b8bd717da2f8439085d902e6138c845466b81964b4a320cc8f172e290463e8c4102e611b43478f20868b1b3c1a290fd1e51174600580cb0ba10cde19b8a2909c628aa2e8c6cd05150c6e065831a868b4304347431b80164c2c18286cd05161cac9e486cb06360ce65528b9f1496325c5f78c8704ea05cc17c8f1286370a2c9e0828b060a0bec3b38a1716ca2fb45f0827502e63c4a14fd2cb07f21e6a005c0cb214e0c6c0058bf128420a2c00f930d053e0e4c2ef8339168a2c545028b5716724f645a443398bbe4b4c18a834510e219a419c4393a7ce32521a2c22d0bbe44ac43886c50673200c354431b80161c4c35c913d06350cde27084df14650c6e065834506721c4c9d7831b0726553c2e88337003e4c3494286410cbf1d9c5944641862a4eec20788810bae4f9a2e8cda717950e4e969834581960d121abc76316790d161c983450e264ebc18d835716822faa1c9c3392a9d0d5e19c847e86a31d8c5ca4345867219ac389800b0d721d549d7831b221606543458425045e174480b855711590ce600582171e190cde63e8a4119162d3450f8be48637002c38981c58d7248c2091c52706ad002e065800a803f007c5a2871d16a1007e38f872118e5002e00f934d063607141458b2b2822007c18d828b001604bc38181228637074c005c1c5003e4d34005828b27fe4fa4a07829f05f2376c102839f06a1002e00f934d038a0c6c381870905260c14343954f066e0d14595940f00160ce4a08400b8676563c0054345868a071400f934d0fbd0d1619b81c5003e553c343830506361c0c149870906720cecac7800b244d0ce62cf851f068a391c6c54337838a007c9a68371067240841c941c58196496c19b4013838a004a19bc6412282007c19d8337063a4d340c987130e121c0ca7489fd0ec61d9450a92f91cd91906389801f0c824d349d146418e0e1ad49d9813a88f32a440468c3886831ad411e90fd1f490a7e1458b5517da487c524401f81960d0414f91d90ff61904aa78687060a16e40ab8161032a2c9c4d284791dee007c6ce90e313de35141318ed68c8338f414fc3410ff604bc3898641053e4ebc1454641a196563c2128f1f0cbe190486147fb8196496c1a087fb164e4e8a6d3d3e5146127f64fe940f14e927f61828da713fa4b4c1bc8bbd16522fa46fb8be086f31d9c1bc8b569b4f26d45de8a171652443c5f449b585f21d9c7208c4b011a292a3fdc3411e1a084c2f186b527de04746808da686a32e645058b7f06a22d921c9c65f250a1d9c595434187260d023efc65f0ec64be21c9c7df13b60e4c1b8941f201e26940ca801f85164024a42954f0ff62fa400f8bd68ff70a2ca42954f051640249cf92e925a61d9c43690bb192a2d5c3fd89b4a01f553c343830513b647640ca9423201e4fe4676823f1109508e1b891d90a9e189aa0fd41f24b650862cb85b92ace1c04807858f09861b7482f541f8e26505e35a913c9bb7198c6ed521f973a321450f8c9296572f845f28a7516522fa45eb8b6517de138c59547df87261f7c90f9021250a4444a0b8a7516522fa45eb8b650f9e2cae1028b2aa82f0e4c3ef921f204250463b392848fbf0e4c90f83712822197c2d0856b1c3217743ef54118726487c1b8865f0ad6167c290945f0685197e1fd865ea81f298454f8a6513e6287c54a488582ca221290fc39324b6487c9d15405886652ca90fc34324b61c4c2f186b527de48c490f540385f6389e116808d1c4d4f9662c8b3f18c2287c5c3521f8d1a487a9d1c28b27c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cac741916f26291b4645787f48d531c6c7ae92f68cfb167c127867b9b8e0f6c19146278d6a1d522e8c3131625171e964832f1d9e2cf22a4cc4d15e110ee2e3875c87830a241e043f7850e41348b986d109090fbe24e8055069d0e260e580d486470a2c1918d1f21fa0e8c173436f8e6e1d943b191190aae2f2219cc6b50e1e48c2191c28b062f1cdc78642638c6e153449f423b86de0eba10ac7370239083e32d8d1f082107a661a808d151104ae0d681b300a64dba08ec0071256001c3978389023a485c99290691fb6218491f8909031607a4095867b222d0476003823b023a09ec0a58131914216f42b290d2823b001c796811c825f17a42fb8130823b1c4c00383170e5e174419c820f042a4b8c097811d07de419c8a7821717e2098c999927a84c71c4c2e88339042e001c971872f062e04bc5f89333047617e410783f707de189c191914f046e047410a83891bfe06440fe94f90a9e055c0ca8ca920ce464c0f082330b9e02e43ac89ef08761b0c26e854923f6354c7ea82631fd1152623f8f3b0eca4cbc8fe43ef8ba20ce410b868e8673001c18b83891bfe06442e8823b29f21cbc3898627085e1aa42a4812f023a04ac81e8f890cfa0fbc35d958f060a1b548e383390cfe382a36ac30522321b549e5876706711b569138f3b0eca1d8c5b1827517922eec2038fc08d53189c003823b0c724c4a33ec5e107de184a33dc4fb087508ee003862721aa17420fac1f5139a031411d4627800e0e24397831706cd17460038389232d0fbe30483ee8a934b8c00344839a3a229c42083a58eca1d8c5d9433d817203141858d9482630cf4098429385260a621bcc71322b90d16012802909fd0cf6494858725350c96ad583528437173c3ae41b1832a466c6904007a31e001a056d02b1dca1522006c4c928ed001e0658006801710049a88d82800f002c18c9217001a001c9f981850b3a41d40d884fb28d9001e005921704360c9410a800d041e13ec9ac80ad06321c4c2dc913d0b2e401416090130d0e174c1d280ad000e0a2c006821b064a165c2dc800b06321c4c89e820f042a485c80284fb0ba6404caa786871c7a0b044519359067a22149fc81948437001c006800b064a16e45b4895e800f02b4006800b0e260d148208007042a086a003cd9b000d0d160068713208202b4182800b001a0c948a093590b7224a4aa786870d52002c00685b9015a24a4343834526b20c141bc8fdb156205848ec4379968202b4aa7837111590d1671e800c85231c4c89e421b8522002a056c00d0e2602b42cd9144815b0d141458325042e086c056800b242e003418c871304262e049ac913d0c1a0de21d2cab102c23f6a1bcc3050fbd0d160059217001a0c9410d821309050676880819d17dd0c96005800720d200340b191d8833b44042e841318bd21b3c6ad863126b90036006819d02621c4c0058b71275e0a2c888413180161c4c00685a306324fcc09888a3024e4702098c00b001a067418c93f3064a04c44fa83ac864b002c18c8627001906760068d23001a049c0ce42e78bc61ad439586cf16590676005800d06324fcc10b83a4801b067438990330019067619282e700160c640ce867b07590c96006871320660b9c343800b063206741d6950d001a0c140e9837903d641a40af8580833b003438990330016001c0068713033a0b9e92d800c833b257c0f593af06f10036005819d068a1c4c18c872b05ce003419283ad2a1a485c08e812b006222fc8d09452801b1c4c35e82170bc20034900940085cf002c0ce834523660a2c18c9211000e085414e877b0daa1cac33e80070632485c2fc93272686035406b930d03fa0cac65491fb1e963aa494e8e57007a067c69382e68ef7002c1a2831924221a3a38ec8791cd519f618c92170e2644fc38e83ed13510d160ce800b063219f41d683450cf74dcc0058319075a543439592170e2619ec08e812b117e1c2c830802f23424d147ff43458e56002c18c87130bc20d14385867b20e24f0c09d8ffe8cfb0674005800700164d641a2895f03d60de43478d5a86f30c6433e83ae868b002c9ac872b06321c4c2f082130e160de41a28d5a86f30ebc7fe902a833b06741bc800b06320eb414482811a150b9e5208a3b144e28c47528a48833b1dec005831906f24844343954f1c2a1fec145895d05ce26d422484470182034401680a7031e06724dac19523f640343b3904e92bb0c6490884248ff70c6490880071c2a0a423bdc00b06f21b56003820f1c2a485ca02467d9ffa1dea2e5c5cb02d10de60058319060a19f41d6958f2a1a1fec4ae86d5067a0de236ac67d00160c641d6950d060a1b524aeca17177a2fa45f78b29280629d21bcc76706f226d455247fb86320eb4a86812b060a0a2c36a833d0d1a449c8588ab08dab41a40af868d0b0119f6182800b000e34e48a087fb0cfa0a2c36a82e785162fa41738bee8ff71a340058007228234e47ed8371060a553c3548b410ff6553c456c7630eca11fc1fd935a8ff7167c2b5945f0a4119f600587130d6a48c43468007228234e4182867d0fbf1aa436a8be90cd22fba36ac767154a292c6258b57192a0be471346a98d52285c5de8be9165229d40468baa8d531d9c5528b57192a0be41168f8a8cfb001c8a08d391fb619f418287650ec62eec5ea8a15179229cc0468553110a) (ReplayFast.packedGroup 6 0xc542e243c38e6e07d4343811d05c212741e187cd040a20342b58f2b135a33b47828e250ec6066c4fb47cd8ec629621e1c737023a1d8c04e8abf156a2c1c57883150bae16248c78af885c31cdc1ed81f514d21b346a18687273a476c9d3839d093a04741e48a3305d61d8caf487cd04123d646bb8f731e560b840dd83c3271a4cda519ca3314d11f3652c8ab5160e1f348ea449d83ea12745038a73231e3cb4132835106261d8c54c8c8d187e28fc6368dc918f5099618f826505d129ce0fa8a07093a1cdc08e8a6906a21d8c54c8c8d187e28fc5a587cd25ee09d4046914894d313f49cb83db23b6063c354c02b002e00b49cc8c168b13154c26f9362893b07d45038589093a1c4439b86a90cd63ada354c1f50e6e1a1c3b181f5153230fc51f8203011a33b4712449da31e12743b18a3f18da2dbc62d45898d9a0ba40fa8589140e463c3b18b4b15324b643544a338ebe1d6c38183ad075e0a3c6ae80ef07b5281e39b811d0ec62c0a24eca0717062e242a985c682830a2424e83ef1b36006c7659367028241b424241c58e220712514c28924860ec4a6584cf2001265e573840f15dd251e1048a58901f4b349a5477b881206522c4c56b0b111666858815f0a4116262cf83a5aa520f6a19cc12907b25474072815f23810c26ae7911a85cf15942e94249863e4e4492441f583ea092414cc70f052f1af49184249867217840fa817905321af4173870f04920a5c35e85e10daa05e214bd3cd0e663d1402a8297084e4c7416483e901320c2c6f882370cb1092619c85e103ea05e435e907705ce1ccc14c870f063e467402a82cd059e0a0418580bd06124c920fac299042a1c5c0fa829904920e0639b876526ea155488c4249853208541078d1d114e1fc412487630eca489c4a38b6284930ce40fa82e7063e492497093251e2e23c20fbc70f1d7213bc9158b0b026907d614c82150e2e07d419c829905ce153c1c083fa83eb0a641078d1d114e21041d2829905ce0ce439981f50ef61664407870f03ee0c145a9917d0bf2423c8ec84db0b1203a40b192271e7609245b1480f863e3a5c91f939527860a522ccc3390b320b9a3bdc2e706721dec0fa813b20ee203a4a3d41d15a5203e35a8d1f21821ccc2f0870f0d9e263418f8e9728011dee09d83390d6a1dea2ccc565070316f44509295101e46f43a98637241d0ce619c8381128e0e0478b833887030ce445f821505320e0418b82e7132e463c79687630eca166441f8bb2932f0dc4a2d45b78836108c75c8bf7161a273487045998ec63cec3b2809d16c61f3c569852fa1522f9a1c0c3390b46093c78b8380890346e43ac438185ce0a64107918f1e5a0e021b3c5b70902265a19cc52f03ea0a641738215142a15ac19c8a3306ce16642cf87631e761d945144a4387062b3a519c339143a0b9a515c3852919241e1c28383120d14be17383391e5a07d42cf852f0a9e0a6410a8a1d0ec63cec3b2809d14532d8c2e9937517762b4c5f38bdf062616ac27185df25e914be1738f2d03ea0a64107856b1a3a2294425859f0e6e1d8c3b2809d2232174c9ba8be717be16ac2974a1d8e5e0c7c2b0d31312360bbc1d64339867207d228ec4ed0ac2147250ac59f1ac107d610a82990e2e0a6452e8299231e0fec10a8299231e083c50a871909be1d0445388410eca07d250ac7651592171c50847178ec6120e3b2838315a50e061fd848286cf1c6438b90f307022bda0fac5050a0e3ab40898a0d080e283a0a1c6ff0e0e0d9c6f0814303e927f635585870ec1240e089890293eb10040058d7282431c1409095648b334b5c90c922b07d616624f7c763100104ce2d38133036526d62d393868f3344946df43ed8b4643aa190d2010e510a669e882e6852f1ccc9e6842707da0fa47f68e13299e19620fdc32103f507de399878f05320a5c3cc8c2303ee034c81a95a90a7a31424d4c14b0aca37b24cec37107b125a6839917d183d098e2f182632309257e94a880092bb1d8c2a78a870aa64a54547467b8d6a4a2a173c2e7117e19ea495d28715e122fe35e928a915f153c94a8968915b371c1ed488f8b460f6ca94927f2382359c07383ad060e1c0ca5748358ec62bf23bcc76315d119f63b18af085cf0b9c10a88608b8f044c9728edd0e810b9e33e8215041e1d8c1738b3d156a280c2a4c113013a0c8c3a088a70fe221042e34323967a155c59942e78cfa1d8c1738323042a083c387871b0a9226745788c33145e1de435e913d18ae455c4478c5f0bc217e45a981790bf60ff49e68deb047221e43a088a7106a125c04382cf1a1a30540e58576911f0c44631871b045a177c8c78c4f09c622b48f2888e915b138c44c919902471ff40914779945e318c54392f7011a080c3fa87e9055e09cc13a8b85255a4e5c27e83ad1ef252d22a4c71b0cfa1d8c10a820f0ef22ba42a48ae10e82101c453884102364f7457e8dd515f122162b28e888ef319f417387630ef2083c38d95010ff222c43a08879a31e20023bcc215041e291c4fb877913e21aa42ab8a208ef308544fb83110e36083c38786bd227a28e42708779148608b42ef912b23ca1b0c45288a125d634723bcc20f0bc205e451083fd0aae1de43a048618ec61fee1c1837d15691f7e08994452a010b9e39b8d1f0d1a04ec87e86b505ce1dee4948e831baa54e236ac5f90d9e)) (q (ReplayFast.packedGroup 6 0x245c52c8af911fa245455f8d1d21e209d418a88a7041a080444c822709ca139c27186970ede47822c4d3b7149a2abc2aa887486470c8c2a493a712060d841abc9eb0eb90c8e17685890cfa56641ab85c70ec60c8a33ec58905da566452745898a920bb42ec895d0f9a19f438d8763157e162457c495d8ec62ad243ac741114e21bc73e4589862a16223e6c5a1252a153c3e642ed8a92257435f8ec112ba0bb42a486bf0b420d843aa86fd0eba4e541d7957f0b82223c6ae42ed92ba21d417685490b421d8c6318a4717362dbc2e38e3f18e90bb624e918f0ec6200468e82ed114d257648185f312be25745a1819513fe1d8c55049ff8c921d8c4538c750aaa34724afc903105a257638885490b4a452a3bdc5d50ef5242e2d0914b0dee1bf41d793950eba072c5b949038a9221d4481890b0b422572485c763150e171c4f849038a9216843248763114e02743a088af8a9e257a43ac5490f9a168445747cd8be61d8c68e8af1114e4b6c0ca45498be61cdc08e85488ef30c648f84675805a063a2a4c6750ef215243e68875028207f459b83110ec64a4c62347cd8d9a1de42a487cd10eb0ddc59b47cd828207f459b83110b8a1d8c62147798ef215263b290270a92050439b839b0ec60a2c3668d3926ae2f9c3438d648a93218448587cd02821524388859f043e1d5416083da8cd70c4c5364549828207f43b1821f10ea240c2a48311239e4a4c3fa88730c06103c63186cf236619aa2a4c5491679240e62f8b4f18024e8243ac7630b8a48ec188887510ee2cf442387f9081e240a3e6c14103fa1d8c10f87cd038a20b44ee90f08f9b1d8c04e87cc93bb2d0c47e490b921619d633a81949217242c1c1890b13fe05040fe8a4f13ba0c449498763148d293e3b18a0293ff05040fe8a4f06ee27fa527c14103fa27fc8e787f510e62806503860293ff27fc207860310ea463c423814d14012796423814c93bb05040e2821e92171d8c4fb477b88ce09cc3584141949e07d423f8141149e1cdc08e87168d2745f41a993128a13103c28441418282293c85c41418e6e04743bd89dd0282298c39786930b3e4b844f293130d86471c52781f5032a242c20483b504e63e0c79d41418ec61d9453191c7149e05049138ad30c92229c1c08d1c93bb298c52787630eca471c04e836f26b51dee3b2877a8d271c44277869313b917a62f48c1c8ef7298c8e38a4f03ea1d8c569820916c61dec3194a638eca298c52790b494c71d94531867703ea29cc10485ed0fea21cc3bd860294e7293c39b811d0ec62b4a531ca4f26ad297e39b800694a710243194a4f933a0b82519c56b1c3e3b9a1bec38306fa2aca515c0ed09b5281e2f9877a93f71d949ba45ed86ea4db20a7c02d029d032618c80c883f717b40fd45f78bd217da4e2c5ef1b7118ae278862a92a3254408e492fa81a0472447c0b9183d20d63a98fc6901724bc992463fa11e378a186ca2b2125032604080c885c307d481382e10c7e0c3226ac6dd2ab6133c26a87011ea918fe1ed908f2a3e0022186c1f5204e0b84186908f14650c3618683db07874a448ed8008872b00241ed430d83ea409c170830d0d820d463ad86f7119d0c360fa902705c2417c1ed875b0ebe476c37b888f1b7e0c3446742e1a7a207d41a883c3072a1d8c170863f1686202c4538d1d0ba240dc63a45d1841256642e892929017082443787f11cd6271231fc2090e6e047417688a71a3a0c8cacc8c63188e18fc5cd42e185c20d441e183950ec6082439b811d038a0bb44538d1d0cd61b3c8c78835062643d42e287f7108e202a176c2090fe20bb487a936d13f527169b68b24872b0f0c1a882e10e6e04741ca86c30ec6027457489f7157e271441685d90f9a2d0c8e58af910462bf23e6c737023a1f324e2c737023a07143e6caf1231e2db457c439587860d441708737023a22849db876315f22ad457489f7157e2db457881c5239620b41ca8afc8cd724444968a3287870b841ed849d078646ec9d3866a86a30b840fa8a070f9a293c3b18351187e28fc52989c5191929562ab85c6938b27148c78c6d16de316c52a8a578bf221e42bb4a558d8632242ef8823239631ea529c1c518b6463c5b78c6c949f07d41708763138a28ce3af89eb8b8221e62e18c1e8f9b0f6c9d3918f09fa0f0c361849d0ec630fc5a58c6d18f6323441585df191219ae2fc8f250aed12761448ef31fc90f0e9d394cb12221d7c7bc85c118290b8624e82e126261b0c8c78f2d04ca1cbc365866b0e6e04740fa83c30d9a1a1c43c82050f9921e6782876315fa27dc174c173157d0996796931305d21b3c13243c3905a17641e182050e3a4b4413a8abb08da2af21e1ca5313d6295452b8823149d0b8617083c30cd707d439b849d04121d8c04e866b168621e432488a71a3a33b40ca868f0aaa389461b808d146921e65318a8f206e3b82335c49d0ec608243358649114e21e468e48359716154c5c2466b9506298c31f8a8687870f0c39582e10e6e047424e87cd040a28cc388866b106a1b2c3b18abf15d227dc046817319da37d2519c737023a1d8c57489f715e202342078ca087870f0c39b81f50d0e0b8424e83c904123dc43b18f2b231e28cc32488a71a3a153c400859f101a1774676888b135a16647128ec91e0a35dcaa3952f03363ddc512840929a928ce52f8a9d14c6) (q (ReplayFast.packedGroup 6 0x53d485641f7a98a26745398143136204dc30d8371090607dc536855122fa2d4c796824916e60c3420393dd108a212438b876725a620943fc8f3315aa1e5c12f825d08c907ee14281fa83ef04dca62899d0c361784249859f0ad607dc725841f070a1cd4186802f0bce0fdc1fe87db029f08941184143892604dca62899d0c361af41b881430aca052c4d48a15029e1ca40b54143933a53144cb8a6d06f226c45398435026e186c249837109061a34333814307fa11824cbc137298a267430d84930d7a1a3451994972589186e4cb8a2882871af430d86130432050a539d42d286529b6a129370870b0e14a45437986f251245f444838906428a46bce0119a2113446b4a5f8a32106c6d94a338d7a086421193688bcf1af42f382110c3125163828e4b08652486614855118c11b9623f95ae8927124c3728716870b0e14a4147358b3e15ac39a843308361462372c6e507b921963b1894489270c8ca628a6d061a219478b93710b4626dca19819d2146124c8f586c313624f7442287770cfe1b9a249d4c50646219478b937114da0c342d189b72866297c51989b127ba101c42288390926119cac4892094670c8ca6290a310ca3c5c9b88a6d0b4626dca19876714662fa2536c8651a46297a534c5a302521074a2549218fb60c3405d846d06fe2bfa432c72f0646297c1b88305298a2484855819d214629a479682490d96496c186808d0ece4b4c5f0817319da37ea124c31f10ca0922534c32314be531492d90ab12420c3404690a3033a0c144d8868d19da19fc7244a63a2e20f4ca594a5f933a04dca628a28949f13643494a3397622ef421a91f294532c141bf8be493635244571837f1761265e1c28383159925161c18b028f531ea42f3921a8f5349ac6d987a891c313bc47049219452296a48ac87f08e5239e20e935291c31c449af937890a7016c0184121a38a04823a3c6830e8d103620c842117ed04dea62811d298a10342f9837110a6020400a802500fe247c6d78209264a251484788e111ce043409b87971d7220343f789bf146616ac8488173210626c2429d4c5081a214c9e8948890a724542d189b727a2531420685f314be46dc9b894c510a617cc0ca8ca91241245620694c5122a0dc41ec9488922b53142068323214a297c20694c5064617cc0ca8ca9122a4dc4089840b0412293a48ac40d298a0c8c72d8767081a53141918b4310a6472ca2b84e30b3e15ac2e985ab0be632a40ca8209257e0c342048603046221b44cb891494bf1034a62832314bd29361828a4c94bf17cc10f8209060a06745264a4fa102180a526cca90d1e3db2183c19719521a3c9ce83071e562934af480d70136019c2478d771c4a1f1c01a95b0949b47ec2128f769487198c5224a2986fe29d24ffcc61022629124f5ca89022627ca4a3c6cf1319248610492d484af08144a34245848a3d444908d68848b095c122825d1af52716330895c932f05cc9f04971961e1974584495f8aa24fd24aec4df0aa24cba2b0c31f0ca6158248acb650ca62fb2484d065117a12ca33bc72f1211194e18f91f08c8f43fc6c04323a2fa0f72100c56b06460802206c2150819150e35f82c1028111ee2e88140881b4f4438b4379870a290a19ec72f043504ce2d28d60813f027c09941278b4a271420b847b057212ca092c0831c710286474828b0d6e13942d487370be60284051833d122a136434790d7247a06bc91c80fb0c8e3a1496181252a1a2ac2050c0a10a9e1394093812920f23862093c8e9014217cc0ca855714b9028647484e50142049c6798d8c824f139405088e905161adc39b85f312061a3c33b8cf503c1028647484e50e6e17cc4ae80a1213e194c347867727490286474895d09ca0c1414585a9032e1cdc2f988d509b2065434786771fee3f7c7a7839b01c6049c05081ad20f24154601840d02d24fcc92285430a7a0de24aec4e511d20c1414586b7091e065c39b85f30d1e19dc2e793550736087c7a18fcd1ff23dc407181bd03a21f1c3c482591a8236a48a18e4c881b348480b815902be10342058eeb216e3aca48ac54512e20a0c8c9490382c648f21a8c6b70b5243441a848e9819608ba430c6c31a3508be33b8861045d11d6380847491374e4c3ae90110eb5134e26884d30ebd21d62e88aac88fb28a445b4125a58625c40f591d081430494050435188fa447a0bfc5a908fa05fc2c9422f89ca08bc1a887cd86c2086c31f435189ca423c3cc80230e3616e42e085c31b7e026c06a83db05d612bc1a84799a11e16a435b914b0dee1d742e184d90edf0d4c1a8471b8aee4b7233ec5a9014606bc0e5908f09cf32741ed422f8be60b8427285a32472088c0f681eb075a0b7c27285f309ce18fc2a782e10b4648e411181ed03d60eb4117463f87b60bfc31f422f83fa17cc68e90f1114e21bc3f8867d21ea180c11781948cfb20b4301923b0d72567c4cb45d1805e3d022c4c3ed0f3242ba273c21f05c1139652f8861000d11de35b835308ed0c8e23e92d6840315ac7eb92d6800f1cdc003867706460804145854909ca16849d487650ec62f242e3854f11d11396100902886474114100c67704010bb62f9819484031cdc0038200841b226c8f042018a920c8c2d2871120ba0bb43488a690ec60bb42e882ed0d2229a42a482ed06462d0c2f981950ec616249db85d9091e) (ReplayFast.packedGroup 6 0x3e3a1f7c57526810f060cd8e4c870727ac52d4363a4720872176c2ed2aaa082452d4319a3b60f6a176d555153509863b181148427084c065825d04c204c41c1899684c3097410980cb225d09761b8898284831d9c5614213842608ae3b38114842704c46c9837113062ec208ac115223206541098a210e1e08ac46783db0d7a371a10bd51f1b7d084e08a8213023a2b82109c2410b3e0974388821717f2084c08a8c2f032a2d0c03682610fde1fe484888b11a3a153c8ec880d183216acab086271855098608a8213185e065c10b8241028207f4899832d21ea2ccc1878b7522fa3cb453183ae84bb0454617819508221ad49598241980a04546178197042e05040fe821302260cd43fb884725e6463c036421785da308435d870f2272085c1768c21022a30bc60285a10482196c8e3820f19ca2ccc0fe83fd06221ce48914241842604546178c05115e171a10bc213022a30bc2088217180a171c6668800842f0bb49848c2084270454617813106ee2cca061c6bd0bc62aac144813b0782030c1f741ff8bc21a0c392937f12fe034c17884431d7904560ca8723022a2b840ff83970e8d07fe08a8ae101962ebc12e8b75125e0c6439181950e1a25d461381ff20d23f6c9a4905b03fa085c10986072506043432d854f14fe1c2c33b82f909ba4c8c5999023180a141c42087d283ff04541cb8ae0822b04548428bae822b045453f94c50656119208ac3c9298a0cac39181950d7a21f49a48363022a4264a878e630db625fc90e4115a98a1c8c0ca887d292e09046138eb50a9e4d243c78c0516660dcc1e48311065609745ba836300da4c0c0ae816302ca137c08a81ff2356375c3f78a2123ca2aac6ec41ff83fa098468f85810c3e0c349774115845a0c444b9896f0c5a3eac7688e991b123cd4196843701e6045406f807103fe493a43ec25d16ea06543c78c05298a2ccc1b987230cb61a0c613862d2a022564510462d832a1fd443e875b07161b0c3168c2a8f1f531459981950ada3ad432d8683184e08b427d829914fd1b661c5891a89f70dcc97b82f921f50e3e1c783d884bb1c8c12e8f47175d0976a628b3312a22b841ce8723032a0dcc54584650d0629fc61389591b42288412e87fd239a1fc4a5e8c0488cb2ccc5708723032a4bdc10182f915161fd432d86830faa408c613406d80da254456d406d982201b45978763298a304a036cc1108ca29e4541806d06b23032232c4651d16304a232ca33174a505427d84650cab02f4447446592ca119227dca33174a13ec1eb8e8b151d13ee6088a33174a01b417f891b0ec61c8c609438b955612721acc66905f608b487d92f680db0654550806d14521ccc1c5874680db29b456d8aa10e6617843878a730db21b3c036835909f60c7c2d886550f1e48fa27dca7914e61b3c6078c11154204c45b5840d85f629421acca7318222a8439985e10e1e259435e94970c26487409a8e79241e0d641ec8ade80db2b6c550873302621784387896524d63fbcae6840d08424dfc60e8bfd226a0ff40368aa9046a13ec0848c09264a2dac79381132086286a554c7330bc249ac7f795cd08424dfca7e913495432a8453c8c1114da3a2c6098767174a032c56d8203165e4bdc3fa87e9278e09cc730837105f6178453986d90d9e303c5288b6b075a353c9be91d72166185a536ca6d18212a866088aa114db1a0c5364aa18d7a30442f08a730c26525c3b18c130e4a436490e4a9da03207d2547c39918252a0e0988375165d29ce608909914db1d8c6094a518406344a519c767182128a610a8c12943f0824a0d4a0f9ada3d9c22a8f6a936317e48be8b5301a926a66878d15048634424cbcb3506ea2b8a3dcc131155107b60f687b886b30bc476a86430c720d646a7493380ca01f425b90de920f2944566820314dd1d1639286830e8921a63419586904b17fc84c4245848a34f23b7c8e90515186e91d8c9f0c0511f629d85b082ff11f424e40a38b52028c0bf86b7060f3a543ae417f8e36028e05186b7095e05fa051c0a314c2186c2d483c9126620948a581d324b62d3410285c3043e1dbc5ab82fb017e0c1c66b48258b523a54499817f013617042e184e78eb652b406a417f82fe028c2d481af039636fc92d80231699028e2d48933014606bc33e81cb09cd19f61b0875c82ff209435f867d15a205fa412d25b169a269401185b902fd049e10886bb0b4a049c6d98e508fb740bc42d88392811199e08981730f2e3a7c8ef418d9ba2110a0bfc71b02fe063230dc9b50b5212aca26453f8f3621a496444018a7e14ec0f742c5aade0b1482841059cea545c8af8104867f18dc93940c99c06032419f400f8f4a205c29684bd001e237212fd00303dd002e12f84010c36090c00585291a69186e6b985291a6510062008259049a3b0a249c0cf2bbd097e12f85291d8a34a469b44659c0e42642e1835288c3579c690424984924d945ea43f78d9e2d9a1c2d32d04be0de62268d96861b034c89042fdaa1a350c1634247802e091a12fc00b1ecd09765108c2716662dd450f8c1884930bf49b54231aa064262112c767141d07de92092730eb1052e26491b0826f3e4425e8f9682632544098899d298a04da0a1d01d13c104de48395d5123d04c609894c5023904c6a62899d092604c409b88bf0c3504c61b8814303ee15940a585bd0262)))) (q (q (ReplayFast.packedGroup 6 0x3cbc29180ef1f0a0b6402f80e91c5201dc06b80bd1f2e13040de876b286a065c0cd8571015a3c221becfa521b10d7e662875486a304c4117837c840b0bec1028673073d0c9610f83051ed90c6e3b38c7884a314143b18a2e830f061c36290ba841b38ec58741a1864a1b720c3c28b17da2d541db8b9c814706ec413401fa97a1fbc84887ff23be0c6c8f6400d8726028c00f8b99034212744eb84fd1ef20034447818701aa063c14083b08343028c0d081d385fe0f6a0d0c01f1732028c0d080d102fa0ebc1d8870305121b743ad41a18146275c0068c1e803f0834649811d1612074c52280a3003e1af4387925b227a48c46228c8118c227fc23681730342477c84a90f6841b047458480a3003e1af438781d3148a496c89e81c5188a320463089ff02e6068487b8803100e210c3e0885d2936069424891de8343028c00f86bd0e1e44f464084e103a629140b9811d16124f445a883c913a6261c1df83bd231e31cc1ec8371259206845d387f70b5a1f0412881a483a7028c45f801f841a2c240e980a3003e1ae464593d116a2468c1a888770ff217b2106c1d30146007c35c8713119d074e522820d023a2c244ff81d319023184051801f0d724f445a88c8b02e6553c1ba82090bfa199c3bd8e8c841b028c0e2801e83a7028c00f86b903a655d463041d3841a074a1a8cc8b01461f34aa782090c3508362808c8b192a007c9e88b51134a327c1ba8fb4803f322c9e88c93041a318408e8b0906be188c38a801f08764f446458c93041a318408e8b0906a20d7c311801f190211b46668c4486bf13841af8c808c4732542ec94d310da3afa1afc4df1baa31ca1a8cc95041a31846458c9306be32041a88c9311063874361905e86bf324c270835110b215e42d5871a86a321ac70d8c28841b322c64985d927a22d4418a80a3192a047458492bf188a472c6408b4318e6007c41584e30dbe0d4455c420185f64bdc10186d083a7047458440a38146291408e8b0903a6322c71782011926083463088af240908361008c93023a074c6458a9f27a22d4458483110b3e30a43118c7306be320410684fd1731188e90686451dcd0d7e39084e306be4ada1a8c4091851080608e81d3191638bc9e88b5116120c440518201188a0d4431191cb1901188e0518a9f148a047458493d116a20c440e98c8b1c5e08046228351011a188c5cc8173101a15ac67689ad043e37d2100c623173204740e98c8b1c5e4f445a88b090622028c52286a9040232040b988010f1e138c6f48c7290031684522810d185220342b5944b06be331c4d686851dfe3822100c6a90c46028c100478f86661fbc3fb90910f8215fc0d2952f08ce021c99d46a9823a074c6458e2f27a22d445848311014631844ff83330fee211c4d2918f190231cc490909a8c47275c311890b1889188e08e81d3191638bc9e88b5116120c4405183510b3e188c086951d2162512a311c0a3153e291408e8b0927a22d4418881d3191638bc04683330fea1fdc3f487c111da0694139817107610d462478c6113fe327c19990810fee0ce630081f1908e39da0e9c11d1612028c5228a9f0e1e0ce41a88c930bc6074c3aa925b0b3e311491989ff011a0004394832701f60eba0e9c3511926178c19c81d31902463c63984e3014629149e88b51023a2c2454f8b9902e607c46229233011a1aa440685ab0af6188c42c46a9990229145cc817309c62c2463089ff23f200043de87bb21961ca4421909101f2426c2bd85271bdd07c605183511926463c63993d116a20474584837503e1126615191f886a32a7c0518a4503a6320408e8b0927a22d4492d8c45011a11b447a92f68673074c640918f18e64f445a8811d16120c4454f80a3148a1ad435d8c93188a3de46e48b99272e063c35483da83a7165c44291cb18c24f445a8811d16120c4454f80a3148a31cc49082031bad028e05180cb1611028e54f832b0672028c3f787ff06a2074c43e4351953e324c40083511731028e9e88b510622028a19cca9f0f1e22c46458a9f188a4f445a8883715ba31cc19c8c61193e137c1ec8371093249e404387f72382211c0868508916322c419c8c609163311454f878f0a0219ec6498a9f100621641a88b99231e13f49cb930d270632023c7d3d116a2188e3f992f6841b2a7c13a8b09062213bc2ec8e2f26c2200c441820d25fd07c6522862307fa1074630892103e1188e522813b0c4607f464090f502e6138c3f78e8d2122025e13980970afd028e101832d25ee04c40514351ab4e05c43c741d38f9a074c92d8c8b1c5e04341a8835d275231842d1914b18523674205821f19b50d460e98b0924b6322c71793a918c24f441a88b5119020c4419987f7108e526c457c40b185121f658483d906e20f6c17985a3036648f40438a9f24b6322c71782b10fce1fcc8e793d101452006691802319151e3e1ed83d90b4606b408681af01ce021c246837105e61e3c54f80a924b6322c10586d106691e3e1ed85a3035e0afc161824f1916553c343820919c2233a3c3c49b209207cc8af84252a2e4c1c914474781be1daa39cc60f084919de31c82f1250518b65028113167d002e0058d748c3f2bac1018a848c0f162ca7b44a787ca124425385818f0e02421a6c97116090d26ad18349069911965ab822f169510fe4e695cc886f45fc21f8feb0c52) (q (ReplayFast.packedGroup 6 0x331a064c3e901f23b3407d8f09037e03c40238f9509a204f486787c9051d011e01c8ce3008e032407b8f8f00b214541f480c7117252ec07e85a10d7624248cd85e10e6103de07b809302c235f40648e29006a036403b805f008e338c2e784c51e5e3e5c0de81571f2612e41f2849103363c2404081b5266e0784418879103521e720f0c3c91f2600e4237857107a63e341e690bf1f0906d606c803503363c240408491037a017c0498ce30f8e1f143c4927d0353379416882f501aa06d47c2419b8336129a0abc267008d03de049804719c6131411981e08193024c01c8ce326ee15cc1e24091ab2e3e5a023cf91007205846be85cf1e5e3e5c0238f8f0a2a055c2b2856f1d9a14b403680c908ae10946f58f990c1636c2023cf2f0b9e3e5c0b08d7d01be3e44228803b00e208843be403980723e3c0488e291e5e06a478481b7032e024c67180471afa00ec06f81d10f921e04038845b13a23e5426284db095e0782023c0911c5206a47848197012605847ca8047098a054c76684db01ee338c25084af1f2641447cb85750a4e12e49a0404782c23e5401c8f8f012238a40d48f090b46338c7c8844d008e12842578f9320a2054c7cb85930a8e1494923404780723e3c1f181611f2a01940488e291e5e06a478481b700f201440cb809319c602a41228967057e49d48288f531efe3e5c02381dd1aaa2064169876c848b024c7c280e303a21f2486e8d551a5a3e5a01cc0911c523cbc0d48f09036e01440cb8093095649c401c80b5a16235f201ccf9119c6037c0e887c90f961e0405a8f530072096422a8f851f2a259c0f040b5a1b612ac6718fbb05720b147c28f7f026e363a048cf2f054235f405a8f8f19c602447ca851503c212a4212860b0c22094a048c0d9032e024c04892711f2211546ab82450f05024601a80d919c6123c254809120a21e347cb87cb1ac50a8605a81431f1d02d605a80db1e5d02d605a8f9505423b340b0804107fa065c0498d7d1e5e18f43e487c70f021e246ab809113a20f9e247927085430f9c05ac2a11d9a02d421484379e12116c6ab87830f960a3e3598f2e816b0a8476680f907fa065c0498ce303923cbc21c8f91089a10f424784911f2635440a98d7d0a1a355c7cb877d0f0641442c588170f9642bc4d381d1051e1a7c05a923f086e148c8bd443d8082109c21444399e5e01040cb84bf091e02443c682458f9609140e842a18542148c2948f910082065c21e809108721e3221ec49120ca3e4a150c3d90082065c21e881d0f1a0a840488f91091e12fe26284418126136a21ec19708731f2c31e8f2e85430f8c2268041087a10e4a71861d016a12fc7c98f9b1e5e22cc14e80031f0a0a846748f7e884f355c06c910687cf055c7ca43d580de05b219dc3c51c510b5619d8cdc84f71a3c6548f98819335f42558e2909363e4c1ea84571f3212dc1f380c91db61102064cd7d01b200d4247805910321e244468091053a065c0cd8d8701923c220a1c05901264152063c0c700b222e41f484271cca032c16a82150bb6466c341819d060a3e12063c05907d2109c45c802701060094063801d2b564c7c7bf8e6508863e6434180cb0bb6485c13d828b028513462918527088613447cb443b8126460a214c1531af9100622a83d5a262355a1e5cdaf10e90ef66e78f0885a703dc0a98ecc8497066c2b883d31e11035e0cf90bd298502b60ad8ecc8127035c67180ef01d203b47c28e291e5e35f403b803500be02b47cd83bd04b201c47a98245077e172412583cb1f222744049860f0ee61e243478f7f0f0e0b4c7c984b70f290f2e0568f9b01de3e140768d7d01d238a41de85c9006a035c03883bf04960cfc31b85670d190efe22d845f08aa3e3c7cc813f1f210ef6797824501de3e140768d7d0f061f2c79783d5266d0e4e08b8f0884cf1594832424583763e32110c00f02ae3b32056c2211f2a0e7c0778f8505b203b46be805f01d238a403b8f2f01ae13040de8795104e1e243e280ad1d26067c4d182f9039d02b679781bd01d238a403b80ed1afa13040778f8505b208847ca80ad1f1e017c6bc878104ce3e641c989d1048a02e4671805702ae3b341df85230a6614dc32b81ef01e200c41f883bd23410efe67190471dee41941f98631077b3e4c19d91c3053a42ca1c9cd571af908860568f8f01de3e1416c80ed1afa017c0748e29006a01dc79780d708b625ac3be82211f2e13040de88268443035c07780ed01d238a479780ad1f1e35f401a845b12d61e0c3e58f8504423c240cd81b7039e0f347c642218efa03bc7c280ed1afa017c0748e2900ee3cbc1c980bd017e02e425f84bb1f223e4c5b99304815b03bc7c280ed1afa017c0748e29006a01dc79780ad1f2212fc1108f9508aa25ac3be839387963e32110c0ad1f2212fc0778f8505b203b46be805f01d238a403b8f2f01ae0ef43ca8789048a024e02d80350b92183c1c98221053a024c4d1848f1d26145439c43bd9e5e06f41cfc5cf1f2d0e4e21487ad091e262474940ad81de3e1416c80ed01d238a403b8f2f018202e467183e9117a41bc29180ad22d214e42998f971d9a130432b824501e207bc42940ad917a03041f4906f01de3e1416c80ed01d238a403b8f2f19c602b48d48ecd072612ec7c985b520910e4e29183e90172195c12280f10802214a056c0ed1afa) (ReplayFast.packedGroup 6 0x1244add8794810b017c22d80df0f6e02d2024d1a902d5011e8a18d7c807b00f402380490121011e0238e291e5e0074749819f02a63e3c022803d027a123c07f8d7d13a2109a024cf2f037a011c714801d1d26036c01e90650a4614e406b8ecc808f128409e403d803a00f471481b50092011c0428f8f094a06a2042c0c7032e011c1f884cb010a3c240598f970386007474980f5007a38a47ca91550f3e1ec40bb85711fe1031e01e8e29036a012404980c6808f00f471481b50092024c02380c78942029a023c0b31f2e3e547c881b5003a3a4c0428f0901ea065c0238138816700f471484a1003a3a4c0598f8f099a0214784803d1c523e54063801b009212146be857108b6373c79740c781663e3c01e8e290126029c0cb8f2f003a3a4c7ca80851e1203d48aa87a301f6073406340b3807a38a40498ce32512128c84693de815303d40cc8cf102e9021601e8e29094202140cb8c9b0369021607b858d012600f471480a91f2e12847ca80851df2326c6638f2f1afa14347c7408581ee161400e9219012600f471484a109863e547498d51010a029c6768cc7213a006c7c78141090e140c2388a30810b03dc049803d1c5202a47cb84a109863e5404281831e5e06f40598487036a1a44168804901ca00c414e828303b241347bf827d0fb203f2059c01d1d260f841f583f11f1e3e44281844d0a4a02ca07bc093007a38a40548f970942130c7ca801d1d264c5c2a684851f1e3e441f080f18a0611342c840a9894202142c581cb0c0e096c016801b0bde42bc054835323e900f67ca801d1d26021c01e8f2f01b6067c07b8f9701e23c242c590491f1e140c0db90b71d9906de8e094de81e33cbc07b8f97003a3a4c0cf8f9501ea06dc06381cd01f61e8c8aa80f11f1e1f1c82487b31fcd03ee3e480fa8147071c05140f7836a0074749803d1f2a024c06d81bd033e45dc0e8848f01ee1f247c790dd1aaa3e4426584da8443037c06d8d7d03c3450c71441d7803a3a4c0e483bd1e5d06d600e816e83530fac45d854c8337007474985230a7245d47664157803a05aa0a9c09303e5051e248805c826f06e400e8e9301b6035a07fc01d1d26128407f8e290f161e343c4807701b6433c3e586b31e1204dc0ad90651d9a148ca6141378b9e04da0a1d4c31d9904de7c88065003a3a4c0498f97026e06f401d879528ce0b4476681c91aa104f6261844081e30074749819901ea3e5407891551afa04e607b8f8e81ff0074749848f0942262471440fb8126130c00e8e930f6a05d407d8f85132a1bd207dc1b701f503f61758f8501f702b47c640f787d6013c46840f1803a3a4c06380df1ac613d47cb8f8f235241247c8857108aa373a06cc5712091031e00e8ef4815b038c89b40a381e6339a023cd5527c64552020c0f311b900ee292852d015a3e5201cc01d1d2607340e58ecd1e5e3c240cc863c803b01047c880a3008e338c262801d0072167c77385190e021c242d8403981b23b3407c80a31f1e011c7ca81531afa116c063401d80823e4426280d91d9a03e40518f8f008e3e54671878310a200ec221906f0a4614f40a98d7d08b6157401c8f99003a2ab412940398146011c01c80d91d9a01047c884431dce14f42a080f919c618ec16a81410b42174a01dc77f102a01047c884c501260f840788f9909b6028c7c780d91d9a011c0a98d7d00763e5422d8ce3091e10542f9905881e3011c051801b01b23b3401480f90cb61d34078843f04f503c602084bf1f21036609c80d9087635f206cc04707a9031e01c80931aae38a49bb80d9078902d601d896a8083028c7c780471f2a00e422680410a02167c28c80ff016a3b342949525109a205c3d2800f29c627647cb83931f2502d602080a3008e48ac2808f8f1f2a113401c80931dca3cbc78481531afa00ec06f80710efe1e0c40a87cb03ae1acc247833a808300e40498041016a38a49bb80c71d9a03e406ccbf11ccd031e0238f9501463e3c226852900da011c09c8041012600e405a8e2926ee1afc2188ce320a2151a05ac0471f2a028c7c7844d086200e405a8ecd0a5201b42a385b50b7e0f4c79780c91e1102d602080a3010e16840238f951f1e113406384b30d760652020c0471f2a028c7c7844d0072024c1e28e29016a3e4c24880411d9a054c6be918d1aae10043be852510263e5c6a38f2f039a092a020c0b51f2612dc0498039078a38a40518f8f092201041f180471f2a1134294917f1a62206440e8571102a41ac428841513b2157478484e5028e0f4a05ac09300720f147148431008e3e540638ecd0a5202d409b8f2f0192566c78440c996221aca063c0471f2a028c7c7844d0072054c6be8d570efa205c6aa8f9729be10da05ac09300720f1471480471f2a028c7c7844d0a5245fc40e882110a21e142ae8d570282453c6be40a3808e3e5401c8093018e3e440328cc71c5201dc0648f93096e02d40a18d7d1aae0364200877d0f06149429487cb1f2e3b3426381cd1e5e1acc784808101aa0b440518f8c816b031c7c880471f2a115405a40c9818e3e440238f95216235f422a90b11afa0fac24d8039198e38a40638f911aae1e0c3e5885101921404a5d40c9808e3e5401c95250ab23b3429280f901e23e5a063c0c9008e00e445e928f018e144425f958504f503c608b828f1e1103260648e290072))) (q (ReplayFast.packedGroup 6 0x4a32056d045012220b40388085000e3474453884112560ff409d81fd0fca27dc52c870f24b22ba44bc80a585e60f6a048d0450d22104404280710e1e4964903800715e2021457e84e1231e402c57c88590aa622a44ce8d1c810b13f40388597049e2964048882d157e09d405289f7157e0244416808500e207d40fe8ae9000e2bc452c808d055e1f9c04e85b91e5a37542bb8ab515f22c1c18a84df1d01029655f8091105a01c404281f5014a29649fb827501220214208807103ea001c5788ae90e1e233c308860d1f82101c08a40a58b3a093c038409180e21c3ca0b40858b3634bc038cb0300e2463c57c800715e2154c04288a71082396408a40858e321d048e3822f2089001e4ee800723962bf2038c737026208bc1bd4007800e02144fb8b4315f2138c2cf871101222c0c0528859115201c468e80a782621fea038c0070cb6104403893aa814b2ba42b88627105a481c817900b05d102460a081fd0a9204c48e38d1d21e2229c416886f2b1a48ec5834085800e24648228085160608bc098917d20e60b8460f821e810b167c1278f16800f021400386b7234502160428b03000e20b4208876f0e22363452c8b71157e09d498982570d861c72003c0851606169438884e5238e001c416905d10164c4c52c8abf0d8609d412b871c800f021458184e5000e2c1c48c9194800f021458185d709ca04c40038afd1232024457c84e3013a471c57088fd086a1d0445388a51132212c37680938b564b82048c7111dce332427684170bd22852042ca69083a169438887371232021409d8ce50ad6512c09681272b0a44248868709025e1a32042c081083a15ac91540818026107435d85a50ad604b4315841f00e73ee40528fbf0c8d001e9848b031e5a001a038c6b50daa3392032c6b51f122634ac0842f2a7a14ec6e64049946e10d451140478cca0d3201ece632a1e25b402d9160807700ec3b1803b08fe00ec913803b208a1ee401d803d043e19243b288a71a3a153c0229295070248b2022c5a10b46050201ed0890077067410f82ed149900e63478cad19c2096467740379a923c041268f02803b08fc395930e801f0dc41ec87b8800b3cbc01b8f8f000a06f401e8f93003a3a4c00781471c51003e01c800f006e00140de803d1f26007474980471f2208844998045219e00ea023c039001e00f47c98005097206f403e809319c6019429c819b1d9a41ac0308047016d0116007801d1d2600dc7c78045000a06f401e8f93044224cc86e878100e2538c0248d7c80cb411c00d84c500ca1f742628065119e029a032c4af0466488a01dc9d102b600ec0a1404781be011a01ccf95006e3e3c01e8f93003a3a4c00280391e1201f425c81bd001e02146be815700ca15c47729143238101967ca8073109a0074749803d1f26001401b8f8f00723c2425c850307ca024c0ab80810a621564431844d10520192040c1c90b5600f467185230a4a49147c884c5208e11241f9924b1fda46d412a4073807a3e4c01b8f8f000a12e41f28093102e204c6aa806588de0f9c7c8403981ea06642ba91551946345a007c0930072148c0078d7d009239ec7c8404980760012007c06f0072148c01b8f8f001e11744e88f99098a0124224400f806e01bc01c852305a200747c780050126003c7c884c5208e00a406a806502cd003e00e8e93008a02c4038877d05a200f47c984b901263e1c007861d1d9a019403984c903420652039cf9b0d920452032c03d1f260724a7581d680933e3431b82e51f3500e601c8ecd003a3a4c02480f500e63c22024c04905ba3e32024c0391d9a01247c2808300ca00f47c9800509720074749800903923c240cc83ee80930b5c7c64039803a3a4ca6190cf0f9202c41688005037a00e40ea4037803a00dc8588166806f42c46be80491e12017c01b803d1f26001425c81bd00fa1d1c039c1c90102024c16880d5099201967cd82e51f1901266be80df003a3a4c02f8037007a3e4c00284b9037a01f42ba8d170f561ec405b87c505a2073c01cc3c905ee464c7c24037803a3a4c0cb819f198e38a2002cf97073e00f47c98005096e3e4425d8f9b006e3e5400e8e9300923e3c2818157039a15048b59047067e1d2c01693211f32301c8e38150806f3e5400e80491f1e11647cc833f0a8205aa002c0051f360e7c7ca8037077e35f401c90b11f1d00e60028f9b073e3e5401b83bf1afa3e5c22684591f223e648a1833f1c52148c2a081371d9900de0028f9b1f1a06ec7cb803d1f2601f400e8e93012601946be803701be25ac048878305ba1f2c01c897a80cb00147cd8f8d073e3e5c00e80930166019403982dd015a25ea032c39f1f2e01947c880611d9a15047ca801d1d2646a48238f8f2642140c4b040b39f2e0e7c00e80db01c638a47c2807f001202b60e6816a80e700147cd8f8d037600f47c9807d01261e5441387890f8a02b40398e28815b06ec00e8e93033e268c05681cf053a3e141e480028123017c0594005812238a400e8e93033e036c0028f8f1f1a0b940dd839f1f2e00f47c9807d02d646a47c880650ed502ce3db896a812300147c78f970126338c26390db04664142002cf8d05ca06ec1cf8f95007a3e4c03e801d1d26140c0428d7d012200140f084911021024601e8f9300fa0e7c7ca8f8d03760b940428d7d003a3a4c8a18e2901b6) (q (ReplayFast.packedGroup 6 0x201c159894305120c5489e871300ca32cc48e818b1cce044c65d431591be01e403e8077137a477c42f87c323f21de448e42b380ea01e403b807b073a26041d4891d062a1c4c498913d070e465ca7890cb07ae43941598df8852301d446f807900fa01dc3e0885d23f2477c48e8291137901d604f807900fa01ac8c789bd135e138c03a89431ad6260203ac07527a224c203ac9e70656168c03a807704020aac47f8e95119e1bf444d409f92a22472018c4f309de13c4143809f00610e2e10f8e8e83c325440f0437b802a0dea1c0cc170cea0ec21bed113059d0a1e017828686f7009cad58222850f1ae42f8828686b3020c1a44287850e0d221a8c03117e6564a1a6c32d04c5088e3a982231c550d263568e550d610b26a868d4305910cee4079278867340944c783ac86634d0c48d430d8412103c19887f50fee21cc19c4247848e545a17ec55122590bde7d188c108b611547d042f5888e11240178fd8819b0dd406642eb85f625e2162c28b06e2167c39b916d101a0914162821f05c218ac0ca91670d1e54bc69042c58516547408682c503fa0a2c8b6812d08221cdc11dcd1d114e1fc419a876304c504b6096855504c104b617293d113de0b94208854f0b3e1774445806d0b6604b49d38e10825b167c2a785dd111616cc122951d025a07fc8b6823b005e18ac39a847a8477167c2a785dd111616cc122880d0e221cdc8b383db098e153ca94952b24b61a3c11d42e9883e29a403942e5870227ba039c5a50c56004c20e86bb025a48ac0394037806e35341218d4a85bb18dc8b391b085af045417d93ea85ab090c6b8424780560094605824685a70c4444f42cd804e005410e41f3819617843418b530fc200f430b81f30b5e08e213fc5d70bda082433192ce83e3044c104833504fe07c43fb42c59e2a07d215fc5e324350ae61889212855f0dd41ac42a18bfe0df2147cd3905f90a0e5b192d284fb1784434427b86a21c5a13cc5a7289909de6de87a884cf04c49e24263800e2c3a12dc8eb1d0d01460288eba84af1c044fe42558dfe4ec2125c15f253109160b28598847f098c6ad423b8a9e32aa117c5e71c65088608984e125562e9a0ffc5a32a86513201ec68303fe49ac85986bd294200f2107c7230ac107ce3928683243a185a0ddc3992711022e23681732972482487c81bb0fea1fbc3fb887f21221ffc3e0902f0afa47b40d286ef09d213ac13b82790116022434a84c1218907a62f186b50036108c7259253027649bc9f780d309090786ae786a283b326acab041d791e2504a0ead595257507463b18006831304c41ba8b5682eb1af41664167861a549a0abc4090cf2082477185ec82a70dd4116800480d74c2c56b905f02ae01ac06781752a3d01ae963905f0b2e26dc0c4815702a616e40b395670e021cbc2c79505248a01aa0cdca6114b62a243ef89f282cf1bfcab3406b8d1a04741cd8467136e1b0c0b380ed06a601ac26d81f3051657340ca954f0692066a0e6c479146d06d655186c5154906268ec856f023a062482f81cd03a226942cb85b92ad247642b58deb19ba547c09d814109ae1a14aa791fb0d3e4ad20c4c1d120be07344d283c70b2e054c352934d23b24b1c0c48009116e075437d870109de2de44a8856f210e06d20eac1d10d4a4d340ea870d0e461c2a0eac59720be07442dc858f0d3e4a5c0e689a5078e4b1c0c48009116e054c35291d92ad215ac394803a83a347642cb81d12ace1c0437b849e83a30734ab391d90b72165c38087230b1e04744c5856b1c1907368ec85972ace1c0437b8723093e3a540e6905f0b2e16e4380858f09861cec26a41cd823a054c2cb86b5211a00ea0e1ccad036f33fc2288cfa836b04ec01d41a98eca521a0d0c11d0735066e0068b2516ae2d1420983f9269d060e272847e82ef1a34ae641538b721d7c0a983da82eb269436e41538786165c0a98aa72119055e2cb84752951054e2dc871a82870f6c1ec82f306e209aa09ec3350f2e04c458a413991c62c3a09bc577001904be8c38c6e824f482c0fa40ff891e050207ec54729ea18dc69540b5826202d441640fb83d20234adb40f78b3e157c2e940e58622257a071d4790c29035e78e83c11e85031e18f823a816b0dd45aa40b38c5a2ada056c5e50c310246859910d1a49007e0b9801e810b27e45248a412b322812038c2ed1ee1019637e83b2800f41140388091015a02cc03285e30d6a001c578808515fa138405393ad062e02d49f78ab508ce4b842d5857910b222a46268d1c80cb1c3c3678b5312521cac03240b5868e02cc0568071160e4eb41a0822d062e19ec0488abf010a2bf44fb8173014e01c405685e30d6a001c57893ef1f5a1e84233819323be39a478788590c1e22a478585031a3902ce038824f008a029c0fe80ad123225a455a800715e21b348c783db160e4eb457c82f3045a154c13591031a3902b6053882d01222afc0428afd00e2001c57880ad13ee05cc0598859279e496c57440b38822001c57888a91a3a155c08a40ad882220b40488abf010a01c438788cf1a461af40fa920714b24fdc3068275134e3f0a048c0ad00e202441c5882c815b01c4048882d0d6a1c3c4678737015a02c61b8813107b20dea056c00715e231344fb8a59012220b40428071000e2464056820f253e07f41fe892b108a1fa44858ae907ea) (ReplayFast.packedGroup 6 0x4e6c7518fe91ee2050c2a78503089a456456c820314ee4cac0ca40f5a29a3a8a06ec06520aa012c75191ad1fd2435c7b880330036005400c84c701ba3fcc22185410a6a511c28e8edf1fee4f5c326806101e6140c8aa8a2d000a28643cf81db08061da206ed055235a3fa40198017228639341f18f4301b6037478e81cb031e045c2b88ff5096e12442c0846e81bb450c7269055235a3fa40258ea31e86435c07a80dd0287173c7fb40dd8a9e140c226874d102203fc51140afa0aa012c8a181ab01a641540258ea3235a3fa400a91431c9a13147f9828509863fe47fa849100821e2c4c48f42808343748678d551fee056c0208ede815320b41048c8e814701ac0c740698e561c8c0068669045a050c035870312a20ebc8f883ad01461d5cabf83db00d20f4c15a89f902723cdc71a819f1d35028e38183ad05021cbc39683af248a47c40a1806b0e561d7c36e80d1096a134c1e987230e561a347d78ed11f56028c74c4069819e1c0c3af81d307b60c0403486f7019e00743958723001a08b41ed872d00d625440a183010cd2061c05782b70eaa0ad4179875f0b560dd418887150dfe3a1ca6c817501521f4c43d826f0f3603720bac75f0e561cbc47c86ff0d56133479240dda94e2924647802b0bce037428b8728815f1d7c2d5837506221cac391800d0e5a1c5437f8703075a02bc74394d9015221ec3cd8c8f049e05e42588174815308b41ba83110fe2215c11391cf2592081c0c485df0d8a4ee444c8f9f1e6e3c4498883a1015106266428a49173a52fc63b418785e60dd40fe826b0bea1f4a0a1c72f0e56350c1ed40cf803a1cac391800d0cd20dd439786ff0e0625441cd81532a1a540c1d680af0d1a3f8c0c38ffa803b1cac391800d0e5e1cb438a86ff0dee1c0c380895103122d5c63c822d0622050c1cd81532a1a0074a81823d075a02bc06780d30ebe00ac01790bb173e325ca8c815108960d5478d8fb70bbe3b647f087fd0a5649b20a1c7230e5600343978b57045a1cb463c86ff12a201ac64384e3230e324412786bd149606242cf820d18ce4b243ef87f507fa1f5430986190cb6050a0cdc72b0e460034035872f0dee0e541cb84e3073e066c5ab8aa504064ebc97b83db18961fd4179938083371cbc391872b001a254437f825d077e2984334822d230e2a6c35a92b30706066c96483c187fa1fd430c87d5028707f40a143bf8e5e1c8c395800d073e254437b870104ba0ef417d8203275e2ce44bc87e70fe60cd408694b301650ef639183b38e560ea6157800c873f28144f982af14950e5e5a28a91055e31e21cacc8716920abc54a4393a39e02cc09e43898cd60d321c3c68d2b0d09764a8825d001d0dfe004875e860f2544053c763014d0be60988b4906ea2bfa159c131162a0dd456042ab82622bac1ba8b38854f0a9c3b18c58854f0aac59d838f054d0aae5ff870d18a60dd418882090ce64a4c0ab8c55275e30c2153c76717810a16263838882fb033c0be83db035a06bc8829277076108de0ff823705090a461ca875e846f48dc2d18c67046e04348e0856518f204541838087095e4f4c625423798ce48dc2a783d906e208dc5cf8de700d6321a11bcc67246e153c11b8c8705224b845ab429187b20dc49574237830a08da142c0cb04c508de2d181af2b8a164a08dd153108a141408d931112a22bfc2858add147506460c8818f002e0e020e0c17f01330a247f294cb01320ec40e58352831743d437492b0813f198c80a407d84064f1a03dcaeb13f2023452d4075a53e08ea032c0650eca01d203cc285128901de92485e10e1e1cbc06986db046e4d7423e876080eb01dc032807500f2270c9e888e880f31c3c03b806b1372254448b82ab2566233c4cd838711b101de3b1806480eb01943b1895280cb254403a8065120a0ea449182b311ca01dc03d92f70406452203ac07505661d9c47b4075831601d40fe8203013e15bc1cb86ea80eb0be41d4839f00ea01e403b807b054e1f9c3f587f30f8201f48fc837f03820cd4492810d13b60a4203ec39f05f201dc03d82a70fd61f043f1909100ea01e403e895100d6243c8ef81a5072624321d4d4c503150e7e0c58075073e5314463439f80ea0acc46180651192254446281c186e60c4403b807b05f2080c0e0438780f201f403b88548567254415582b303161c3491842b3831601d403c807d00f60e1c3de87bf0f761fcc43f90910ffe0e7c8ef857d0afe0acc2d586ef130246c449b86c3093a1a744cc439f83162544035807500ca234c4a7890f1326044c72994c5124d0e1e4a8838700ea019403c8077119224148fc894a870f01d41c3876711b10e1e1c3895100f201dc8fc809e8727043414843878ece266a18ac7250d062a2a159c95112190a462cf856b195e52cc66390490ba623c4702407580ea062e032895b0ece279a07bc06b277901d64a88074813f1d9c48b4065a10a019203ac2ab24d1019604f89c90e1e01d403c807d227a26f4032885d052215fc2be89a109c616ac07b89ae80cb279c03289df00f6221c8f193b91225027e03a806513be479c44382912566268203ac9510555019604f832b0556019447f818b00ea237c03c807d00ee1d5489e859f137a21544d0418b80ee01ec389874f0e221c3c48e89a113920a443f588ec80cb01d446f807700f6071435c89a10522))))) (q (q (q (ReplayFast.packedGroup 6 0x7840d842a7828207f415342b792a20adc47481950e6e1d8c2328a9912a2001c188918f2a7631b215bc323252234220c8d3d1056e2d4c03589110d9e0b342bb8a710b860642166c06b11d224443678411056e1caca9986cb1d5e1d8c51f8c7b172a32347788a98856f17e45a982b7044725448be865501aa009c00a82231196150c95242c98bf215dc9d38878856f23a49608a56856b022c1ed42a792a20a5e39b8d1d114e1d8c3f88280852b2d4c3958f3f16e50a164a8827a85030e240034257a1fa1a3439583f682bb1cdc03b868c81af035c0ae8cd084870eac2c1423589c6025a103c20717a21d9c6384207a10a081a113c113255d081e006876318e1059eadf94c5044e2f141038ba3046a29745e58227178a2c6c4a88723158e08c4116815315161d0c0b3918f177e4c0c21a8e070b8228ac4fa873905ed08d635d8a5d1e622f2a113d5bf062a25445e186cd178e2b1c5e48ba30ce2566458d42079786097458d8bc912a22b1c18894d883f71f2c05b41e58bbe1b820dec05712a24de209ac0e32219049e99a9044812742cc7d684fe80ef049c3998093037a0a7418f8077247e01ac9e1958d0529049e38781e50d7640fc09a823503a6229c3f881d10262178409381fd066a04340f286bb0e660fdc00941358bc2079435d85a503a206f4093829d0656024c3878733063e1c2c27882cd21c210cc09a80532b1a3ee20f2c0930bc2049c0de829d039d06f6049870f0bc21ccc18f870b03f60794aed81bd128907ee09581e5a7a2489a0e7c31f03ca01dc8f4923e8257496c09541bd842207ea095c7330bc2024c387831f0d7a1c2c90781bd0e6617840ed80932bb61c3c18f81f50422370435e88cf018d024e0958d2303a2074c45387f10262024c0fa81fd21ea4332049c1d10262074c45387f103ea07f487a809310821d8c5c28b8b27ba0452095c09303a20cac0e988a70fe204c492d81f503fa43d419a87631bb9024e0e885e10e66074c45387f10262049c0fe812b01260cb419a830f021a438410381cf0025081e0e988a70fe207f4098833521ea1ccc8a0876316c62824365838d1bf9024e0e8813103a6229c3f885e1024e07f487a80930e1e1ccc108894527161c2a049c1d3114e215cad58dbd127224f449d893501265582095c5a702561784093821103a204c40e988a70fe207f487a8941128a17843878733026204d4103870a825704ac0e7c5e1024e1ccc35a86d320ca251a095c1d10262074c45387f10bc2049c0fe812b257a073a095c1d103a6229c3f885e1024e07f4399812b0b4e04c487085b7040d04ae0e988a70fe207442f08127026207f419592bd0b4e3eb409542078e120c3c783851e83cb1b3c35a85e1063e095c92441d192a207420edc2191c9e07d20e9d3d1238e04c468e918f05c9073e20e8cae8323063c95381908397103450541c18e1e0c82045cf3f18290196032808a816f019405b41bd8c7224420c3cfcf1b3105e6207820904ba0c3437886f30c023c6428440978ffe42440b9809723d905d669c82c882d7251452f851a82b7044c7558332828f080c175406381da42c426d90d726a5012e0e58e0680831d9c031403380824214019804b00c5010684280630ade1d1498181490082018c84294c5028e03742b78723119a5314545874504621d9c5ed822d086a3ea42a88bc10b3e091417b860f13e905268428493028602e4062830a8287002484c4063a98a00cc63d895115fa2d1c0a18bdf07324e240318c7e8287052462b856f12a22bf45a3803318f61c8c75a87450cb631fc11684fb1526050c5c7815b26861b620adc03312b231ea0a1c22d0e3e050c1db82d30226256451c4149968e00cc63d895115fa1c8c38689850ada2f7ca1d87450cb631fc11684fb052e2a4a019d4c50066254457e85f30e462d1c545865b0d1256643668c82828704c41b98b4680671d9c01980dd12a2050c57e8c5717be19e410488f325aa31a20a1c03302861c8c4a88f471595050e06e86710be60a9c104840b0c0621dc3fc85ed210a531458f40338be61c8c06e81430ce200cc1c889850ada3ad434486cd0ece2c7cacc8bdc8067050c3918951130a00ca0a3c767163d050e2b68b4312a22bf475a865b0be61c8c06e8391168e1a240ab95991876320c2fb86b72a1a0fda06ec0dd022902be4a888bf015d04660988377168d045e3b28bde81ff02fc0608bf481eb070424e40f380ba03c63b38be081bb017492b40af8cf60f6c2d1933d00420d8a02ec76700b9018e118815280bb1c8c976404b8ece2f62020c767179900ce3b38aca802303b403291431c9a415486b91ad00963dc47f48ea301ba3fe40088ff3097a01043c587c900663fdc0ad8edf1ba63d0c8a680f30a5a036c0f289a3039e206c7e6829d07920b44181403387c603c2008c0dd1ff241540258033235a435c8a18d9f00ba065c008405d9fd23a8c7fb85031c9a3d0c8a681bd00ba22cc0a3848f01fe0a747fa854d0e9a3b2c738401180ca03747fc905500963a8c8d68fe921ae3dc4019801b22863934057844508861934291800500c6076c07a8ff702b63b7c6e98f4301e6530c00887a70f12418c4c48405023103d67b88e4d000a090c7e68ff90a9e3d0c0b581bd029222cc4ca8fb281bb4154025801b01ba3fcc8b385411a31037686b9143235a415402580f501ba) (ReplayFast.packedGroup 6 0x94145401d8e461cac0068069192e177c391806b0e5a2544131872b001a4c343978b5723ca1fbc00e92f7154900764a8872304c622fc00e4069a4b61c8c0348af50e461cb4034806b00c61cbc5928951105a024c55188bf14921af4986872b001a1bfc05a8669045a1f7c1e0950080d31c8c035872d261a1cac00689510e5e1c540348ab715fe190457540698bbe01a4188889910f61e6a034c06b169201a459c40a38bbe0c4444b887f25961d9c05d409380d61c8c396930d0e5600344a8872f0e2a1c0c0498ab715fe04e441685df24b62bac23686e10d4e05c41d78ac0812701ac391872d261a1cac006872f0e2a0ef45928b4900d2496c59c40698d8a177c707846d1106221c438885d0626402c58a406392a21c8c397872b00c602440068af3167e319c1578a8880c7024404988bf00d61cbc395872d0e461bfc4a8800d261a31645798b3f18ce28c492d8c3504ba018c3208b8718ca025c3f78069239d024e03589510e461cbc395872d012200349868af3167e461c62e4091804a2972038c5d70bbe323a034c1fd070d003e4a8800e80c701a406740538736054a028c28d0d5d011610f8070804b0644028824f008a084492d806b0122024c7ab823f01220644028824f0bc217e4022821904221c3c012805309ee02e46da4053832202442f0872b0e1e00943858051049e01140318b532192496c2fc806b0b3e22fc1a2808b253a55c2012c0510322093c022806301222d4c86480530bf210442cf872b0126084445f89510bc21af40e081fd03da0ca4012808b07be0dc40b4854f052d024e0c88051049e167c8c7812a8123064402887370d1a018c127804503fa496c035918f07b60bfc180814501224a346724091860e33044a8812d12363474397828080c701440c8824f008a086445f806b274e03d416483db1ef20c040a2838080a7450c82b957080a3463c4a881910122348c0498053023e10440b6805100c604b40538d1d114e1fc41308763000e19ac9c280c480c7057454e40518322024c2f0805120e6078498940518322028c2f087070e0a01444a8806b0122348c0498053023e04b40b686cb08221aec39b873d16824da434683fd0842275408580a70e82018c453833710820942031d0ff01ad014604885a103220244691895100d6024c029811f01461aec0e08e0d025a05b49e486cb08221cdc1e48cfd0c0a399407c81611e463f147758f7d037e014472f93191e9e018caa382a303bd05864a8806b032202446918053023e399407c80a30d76070430285e10e0e3834830870f02c605841b494e904a5014e04981910122348c051870f00a6004c0de850f00e5014e4a890b30126064404886bb01461c3c035825f043a108402985a11f7105b604981910122348c051870f2541024e0c8873712a21b34049813103a64c4c45386d71e1a1fc40fe928303624942049c1910d9a024469180a30e1e01ac39b895101261d743ad825b075e1aec34691a68127064404981198d9a0c5a062ca8714aa27c2049c191012601ac38780a3018a463c12f40c58322178c36680910e6e02ba049c09103221b342f18737012602be346921a812706442f180a30e1e01ac04981910bc6024435d80af0d9a4fbc39b84f91a0205da057c1910bc6028c387895123ba1c2a048c0a303221c3c035895103ea02bc04880c50d6a178c9f78d7f061207bc1499252818b03142b580c50b3e2d0c048819103ea174c162914f19ed03160578091032207d40fe80a30e1e01ac4a8918f04be03142d18362818b254404e8118812306448399313231e01dc0f080af231e01ac05181910e1e07d4048825f0526254412a40918322463c03b9073015e07d4051806b12a2031448d81e9012103162cf931312a2031417890b3249a1c249988bf6812725447d6825f01264dea057c19103ea028c3ad875d03221c3c9e8806b12a202bc8c785c304b60ebc9cb90750e120c9c35a8f5f2aa205442e587548147064438182a703ea0b340b683af056e0c6400b80a282db0b340c882a703ea07f4397872d0e2a1c0403589510e7a05b400c801b034e0d94929811882db064415381f50dfe01ac4a8816d0d6a42cc886834882db0b344a8872f03220a9c0fa81fd0e561cb438a870100d63de408c859f0ad648bc44582c5216205b208cc12d0ec6001c335823b052204641bb815b167908ee003812d08221cdc11d8ee11bb90b360c882a703ea1cac035867b0b4602bc91c8f7924464bf20d3c191054e07d403593f703d63f2c35a81a6856f254488683ac854f496c0c84281914e1fc43b1873705010a46003837714050956859925283cf41fc04d92fb03cd069e12a875e8323064484782b70c7e173c14880d1a11e02f406883db01161bdc0d342858b820dfa111d08f16e507869778d0883630c3c3b1834c832301ac0c882b7036212741988361036201ac0c882b7093a0cc438183ad02824cf41ed41b183624c4c47482b703c24afc11188a10915088e4a8827b12a20adc0f092bf03624c4c47481910e6e553c3b18a3f000e171c62d41e183624c4c4748951056e064439b954f11420784111827b054d088e0e2848a83c325440968865054d06c615b94ad0362170c33e951e8363132415b81910dba088c49682b7044623a435c92b303221cdcaa7953301aa2dcc0768285084a0a9c2a7848b2b86)) (q (ReplayFast.packedGroup 6 0x254402e803d022a02ec40f403d81a6028c03681952a1e1a0c393803c80bb01b4842806d032a04543b3806b00ba1c8c4a88ac31292084c30e80a30e1a033c5d080d3162e08c454582af045a19040028a67175a1d0c4ac82872132283406b8167044202845ac40d78b3e05aa069d4c500d9033e03681150ece258c03685a1022a1d9c4a88ac30e1a0abc82e8a668177421403640a18eaa1b6405082ef2686090c1d840a3822a254405d80a3048102ee036822b01461c8c0ca86b5175a1aec5d08753049e299c08a873701ee01ac079846d060a0b5c54582030c1a3da2053c25d06d5028e05d80cf014e01b405181950d6a04545988a7d055e06ec61240a3819e032c051882c819f065403687230d224cfc2b18569295e07cc48d40bb8d7a0652053c38f00d9028e35a819480db098488c8213022a032c57180a31446029c540806d180e0654387806b003a306c1108b771016496c59a8bfb011a0802036c19500d6033c2f180bb16ee032c57180a31446084c60d80d3241607f487a87ef012e138c6f4806c81a702ec5bb80a71502028c51180cb15c6084c08a8bfb283a451c0a340cf81962b8c05d8b77014e2a041098115081a30b205dc711014e028c08a81952612463c03592b317f601b460d86b509c630b49569397001a05c436281e4814f028c4be80a716ee0654035824f01ea0b242cf801d0661029e0518a2301962b8c1098977014e30b40ca806b049e496c60d859f17f601940898c06814f071460380a31446032c5718213032a01ac00f8c1a8147168c1ed8195049e348c6e340a1a72a1b6204ec0250e6e2544329803a81331ad42f18737062e1a3409a409180fe0262031c0630122423c053809d014645f48e381310b46093c0358737003a06544db80a10d1e02ec6c688cf084a033c5a985f913622fd47c0831f02c6057c23040cf813a45f40358a1d01fe08cc06985c1090102ee84785a3136e093c0ca801d1a06240c0b18165084a3e046568cfb136211440fb8cfe814f00940318091014e168c034908d0d9a093c39b86851c6d029e2d180690d9a093caa940a38a9e38b409640a181420cf47fb40a18b46093c347409d8ca645f403580ff0d2502460488add00c5024604e809101461d8c012873712a2001c24190a101421d949139357177649e4874814c8147018c04e806900e319ec038409d83a6229c42b809d231e4b8499285ab02e21d8c051857b2106138462740a380d61d8c0128116813b00944a890450ec60094051809d03a6229c3f8813103ea07f4053409da31e009439b8283014601dc035809d004a074c45280bb0eca3cec3e7852e817756ac52740a3804a024e4a881d3114e471c098812680c7028c0e988a7238e0c1c0498951004a018c92d812681470c1c4a8802500d61cdc88c87630eca41149ab902914ba2f7c0898557255d024e4a880250e6e028c0e8814103fa009404981d3114e1fc419a80bb0226297205dc0252051024e012806b06de29743b1876526ae40a41138bde80c72544031813103a6229c049865301760094822814103fa1fc405340c5a1ea0a0a05dc0630126235452740a7a1ea2d8a049c063238e04c4012895114ba411481485c7231e04b2031c4e500c601c6012847e80c7254401280690d9a0d0439b839b0ec61d948228049a6ae054c5f3401d8092024c4a88723003a2bac3968afb0e560034031826315c64ed42894049804a00744a89044803b007437b80490c9e01c2051c763090501260518049003a018c397872b0e5a1bdc05d89cf028207f405340bb8146012401280630e5e1cac39689510eca241c053c765004a029c05d8b19163a0d2c59140bb8eca0ddc18891330b8a1fdc5dc89e5040d029e012806b176e2f6459091330fee211c1b681948147007437b86b5119e01c6024802500c601ac4a887230e5e1cb481487630eca0fec9ab811309064abc5ef40498e4601ac051801d00e21ad4396930d0e560034031872f0dfe1c0c4a8834123021a346728d1f01c60ff494681fd221a22fc8f8825d07261fdc42392250a0a044c3168dcb009219b2051d25b00e301c4391872b001a018c397872d032a414caa78435012647ec212907b201a211493982f510e6406c7d393470c4a029a049c01d0dee4eba038c7230e5a01ac986872b001a1cbc0978b44803b028c04987230e5e01a4395800d003a01ac396930d00c61c540ca90532a9e01c41b08ef7018a02ec2e792dc818b2d1463b8c6f256e2a4205dc55127e101c63978069003a065405187230e560034038806b0e5a4c34031871523f6035c053cb4d01ca31ba051c7230e5e01a4395800d003a1cb4062806281271cbc034801d00d61c8c396930d0e56018c4a887150dee024c33786e500d20034038806b0cba02ec18891e51102439c3f7840f04164f0405380a31891029e03489511b1a029a05dc0690cbd024e37b80bb20661c8c396872b0e5e018c0358069261a0074067800d00e2024a06bc66111020c44592895d1689033e034800d018b254406240bb8e461cbc034872b001a0074396806312a202ec062cafb160a20b44e28ae281771cbc034872300d61cac006801d00e21cb4986806312a21c5464b8c9116ae31e46438483189636dc188846d1056046c55c88992332188409140a78f7254045208a430109024e6488b5718f22fbca178aa480d3) (q (ReplayFast.packedGroup 6 0x2343fc8a1124f249a43508b1c81870414a8886b91422030c959816680bf042c0b380ff176a2544564810517aa017c5e980f700d6030c0198a11007a11b44ac867f080e29ac182824904063f447ee860f1ed1042e07f8bb512a22b2402f8bd3020a2f542b48745040e1b142b4859f00d6174c01985ab1c1e462444184dd0de61fcc79e8d6e81ff1aec4a88ac9020a2f5402f8bd3021628440618167083a004c731810d040e14fc07f410b8d7649a4082405f822a042c02f8a11129a030c00c81668217348c02fc05f020a284435a926880bf2544564810b0236041435a950f040e2f544a68391163a0abc535806b00bd042e08589510fa6046408b411b8186059a08cc21904222b244a680c30e6a059a08bc10522b6065c5da8a6b2466023410381050e4607f45ea90b3060a092433491911c8209c47248e450e86183c7e9803c8217042c08ac9511591042e35a8105021649a4508410b8fca2f545da894d00d6030c0b3814700be29aa082cbd713f6018c5eb405180a22f5207fc3911639030e089850100c600740358bd7006608845ae80c3066a1fd43fb87d5108e426ca4d854f1d6a196c0278bcf0e8a00f410394c508b609b458e40c383fa01ac019820904062f3c535827d0186016c1078bd5040e2f4c5da8641163903f603580328037006c18440f980363ac2079c01b03ad03c600d80fc81df006c08240eb80360632072c01b0795038e00d89ce81c3006c9d740dd8036452a06bc01b2559034e00d9030819f006c8b240bb80362ab205bc01b20b9029e00d86428147006c46740a18036228a045c01b20a1020e00d870a80fb323c5828a41172e495454d40798036423203ac01b0ea90106021914f00721cdc02086bb083a09dc3d7825700d101ce20f807280db224c7d2950d0472087405f82ca8083006c01c804300ea183c20d86090c2201b418389510e6e00f42b58025051656ac03c873509de0d9c0f78681073641bc0208ff680eb006c036804303fa0c1c4a880390e6e00f42cf8caf0ad63b9c086851924561c04382870909e211843068079025a01d203cd5ab069207ac39a406d808600e42118057195d010e01c811900d10106183803d0a9e010c020403980c600e427289b504f246dc86d4039804a1d945908215159a0c44031803d007229bc5a1953b179d00e600d80250eca2c8401c89cf0515017600d8d8c80870094021873712a21ee41cd801080871a0401e4041a34a3694229845f1b4500ce01980410eca497c0128041808201b463e895104122bfa020c0dd24c2321c00d8043187a01b463e8409008201744df86711942168c4678079010e3ce441a828507b501e60218c3d00da31f42048041190e19c46508087042d01b600d805d0d7a233c020405d808622b493040438086017416f804080bb321c0208add261a31ac02e8b4927a203c202ec01b0082363454a895115fe03743908d23275e31f46428671256d010e00d804116e2348c63e404180860174020926080bf15ac02f40418082010c02e8be10067463c019405f850e035a02ec7650086497202dc01b2065014610480a680874f4406e8051210a016c63e80431692254457f805d152a267433883110572506400686cd19090176028908500b631f402e8b4912a22bfc95f815718790176028908500b631f451d895115fe316418e82f903e2102c06e405ba10a25440288aff169228ec021805b152a0e5497b820105f600343fa87f7010e02342f087e90eee211c61e807d04e600f433f805d18b2044c17e918f18d5017635d85a5083a047c25990b309863ee443086e680b74214028925b187a03744a88aff169228ec17c829918b2101c3ef918f261901463b18042809f102c01e4043a10a009464340198ad6302c2f8802b0032168435b85dd09b211dc1a9805101a900e61a38182804f006c18f872f247e01e438540018382000200dc03900361d3c021802722860b3a021ccd90071009e01c91430072009c0af815902ca00f403687510e1a1c440d9804f00ba016c6678cb119be067c6d6804280bb006c65c8cbd054a0002027c03d00721c3c37b870d0e221c4c37d8a9b15120e0c2058cc3197e154402788b90a962a42013c0270e1e1c34347870d0e1e32a467a405b8e1e1c34388871300b900e6071805b00361c3c386803880b7016c01e95cb0176572c01e801b0e1e1c4c26280e3195a33bc06980cf0ba2111422185230a6a14e46828ccb00be192c1268cea80bf071c00d8cef01c2017c3a886f90dee1d3c683865105b2130405080b706be41aca33405b80b6006c38787110e9e1c4c10f85d1239210b4255837c804f1c4c00d870d07be1ee200dc01b004e1bdc00484c90926022c8ed401b810600f4877870f0e1a1c4c051868b2a9e32b468380eb235e415467d80190036118c2238ceb19fe18a4226800d1a0609ec0b28cf48147572c37c86f70ca219349514083810603bc26284db010643bc77b80270529020e037803d0ea21c3c388874f2b96028c21284ab04ba123c04180e319fe33d422a8d030b9e058c6828cd52b660d7a071c70f0e1a32a2051c06f014606da069c45f08b633ea067ccf908ba340a05dc1c30147028c1ff8ca68147113c22b8ca4810732dc65a8457193101fe03191fa804f0054041802700fe361494840a180ae3a42036c71100c5017603182ec807b) (ReplayFast.packedGroup 6 0x2540a040318172074c453886f238e024c50081fd01860324050806300ce01f40188f3a819302e40e988a710de024c91a803c818701f4170403189de13c438280308173018c05084ef09e21c1403e80670ede1394018c6b906b200c2050c067011e2544031807d0142050409480c30172018c03e80a10282074c453886f238e55941fe92e7041220b2061c06300fa02840a085a700f2019a05cc093238e074c453886f1401028604991c703a6229c437809583fa2802049c7630eca01f40128bba811f1dbc07184e480fb016c033c02500ce3c5c031406789ca17cc0494059885604ca025c67f007900fe203803c806b168c84281ff117e017401a91fb04ba00e41708d09058201d201ac8bf03fe017421290850b460a740cb83c919521a3c7a5806700ea1f1c3c4804b2382395c06d808f007e00d47bb824b1b75012e8a180a1058636ec7bb82591fa9010e2a8803c806f44444e5804b006e010c02c8a4100d6017e2d480dd1e2e1c6c00e85c10b8652bc0f380d480b3010c2d08059136e31ba02cc037172e01ac019817312a22c14189804b1536016462e8113007a154417e815b107e21243ff87c3093247b202cc06b0066138c01b8b9702e6065c021804b12a2272c00c880d00fa16aca764043a7a231040258a9b008629040468c9112a2017c5824043809600dc54d8c9112a22c1403593d1169a08042d18319010e4bf201bc04b153632444a88b0500864f446208b4d0402023401b404b8096254458289c7172e01ac02d805900663104520825d012a0f642cf81c5048a323ca8e810d00c902564a88b0518ba022e00e822080bf08045a64037948200dc02b40598096272c03582df003a52a4a5780d117e9015e36080a2809744444e5806b27a20b2402d8033169a00346208c9101ea1904647404392a22c1464893d1169a2a6c1d480e10aee2d4c06b85c3044500de02180371535010e4a88b05139646cc048865302fe00341478053169900de8888c9127a22d344a88b0507664f445a68951160a1d6c36783a8805f02441a7402d80c6319a014c25d05b20b8c135401583a6010a001c56f0005002e105833480071c8c07f8eb5000600f401b90db237e42c4025802f002a00a48c78951005a015c99f806b0bba4c6444a814302d2016478b8a631816136c05f82391aea27d4005824906b611547698d4d0192345202cce6524d2182c940404ba31e000c8df8eb50e46381c2e1804b112a546c08182470c0a020a025d0991c0e170c0018eb5006e46fc858918f0bfe4cfc00a80570e4605a402c804b00be367492d94ba80bf170c2ff895100be03e4305808a809701ac83884c912a2012c02f84db260202e49c78db280bf42c401e8305083a13643448f4d1aea27d40058455012a23ba025cd9d297618143058d23038100560018eb5027e0fa407991b08007531400a80571d6a4cfc01b803d231e426400185ff067e030a00aceb520b61c8c00a8159009607dc95482dc809716f407888a0802b416c035904b02be03b401e914302b2005400b80e5009606aca62803712a203a498c85dd09b6496c256805e81d317340a58db480bf00dc4a8933f21da00f402b8eb50cb6416c1b8806b0e46174c1d3931900ea401c26d80d50d6e496c9a180e900be1d9c4f6405f860a388c3b3805f02ce102c509404b80d6012cab981b3031d03960cb88d70096063a02fc3051eca3dd476385290491015e01b89511d6a087c306872301161d7201bc03700ae04140504057a132381c2e6824f1c0e17342de85c30b5615bc75a80370cee1b0c02f905b0cb60dc499f806b0e4625446d785d10f26050c45588951a7e00f434486cf1e9a1f4426c80ef1b56042c0c780e509ba1c2427f8cd3075e1484086895100d600cc02b811501ee20b45d3876716c103de07b81170bb21d9c3a48ac4822f2dec5d38ae481ef364407b85d9159a01945af411580d600cc112811512a220b451e8157164904566c880f71be503963c980e502d1015e3c985d11b5e015a085cdbf00ea48e415d8c1680af07f4019818f0216235c02b8351022e04540288be322a22eea08bc82d191a2e6c5298c46822b03dc61f8b7d1bbe2ba207bc46d1b8a0f3c07b410b944a28fc51a9151148d03ce2de916681d328fc4fb866b04d2291a02fd14f006f052439180e9058e017c01b8a7b0b86401a01bc0ed0ade3ad4074805f0ba60e9c391873709b253140858745022a4264163950d007a02f402f862f0c6e045c123842502a214049c380f31aea0d6c4fa800b08aa156c4d48037109e385a08bc2c72a1a030c01e411589b215bc0858745298a1b3407482c72a1a00f402f80c1017e0e9c391895101d60a6c8af80c2821715bc75a80e900be093c34440e981d2041639180ff8b9a1d72074c56f024a1c8c2e985c30b8203a405f900701fe151426d40ff824a01ac39185d30b861704074934301fe00f2074c0e901a903fe66394c5074e254439185d30b8203ac75a88252286030a07bc1871f9e0de2061c2f71aea27d41c2932d089a0b5202fc753059d014612e8bd500be2f3c01e867112a22b240618bb5020a082402887d300b6092410f830504e20c940378f63007a458c3a1845b141e22f47b240c3822a017c5e7803d0ce210240358033018611a45e940c3979e00f42048671020a030c535820b269618cc650887716ba)))) (q (q (ReplayFast.packedGroup 6 0x42141c680b30022049412e807f0202029c02d81150d7a08648e7806d0fea1f543bb801d014a012c0b186e7045a1b0c00688a10bd61d62053c38d00fe04040ce8195019642140598011024a012c09490b324b603ec8a091791cae080472f8503015901fe0ce8195019642141c680b3002204940fe8d1f004e01fc09480a70406496c090c0cb024200fc69d883301fa424427093cf08da402c0b980b480ff347c0138195033a016c12781152b0e060408985e101ba19040064011832a06740659085024a012c12e810d006e1a3c008838d00fe048c1048114802300440b7407f819606540ce9085024a00dc347804b04ba02cc080821f00b6045403f831124cd04060ca819d01964214092804b021a3cac0cc819f1e0a38948a181690392040492295732a6a061c17341a78676180c05689c101cd067608691c1006a028c25788ac814f02b410180a683370074a574195821a548465741938eba203400e411584c6055c07e805b01a2011c05a806302e604542cf80ad003a064c4168f9d01f2007415a401b8bf23a0c00d907c8327098c07c846d279e216c43f92cb001a17e415a4115808e02d40b980d100f2093c4168037022a2d0c07384e3140e1f6a08ac0d1015a045427087da807b19c401e41918ae213fa0c7c571091106362b890ae831315c40c940338b2a00ca0c3c5b5006506160c280328307167401941818b2e00ca020c653008105fe12e874882f709746ef4177806a0c620b6c56b05d105ae12e8a5082cb0974206406b859201aa0b1c25d04d5058612e826e8183030432a415d84ba4e120adc25d283903ee14e80fa82b31cac4a340d7a77e226a035c6cd01ad011e02d815b006e03440ac802704c601ac019846d02ba003402386c5140e47fa0adc15b001a057613182c902ad056e35e8299003a056430e806b01460cc20acc0f904c603d40abc767017105464a880d5013603440a6c20b21ea1fd443f81d481270c4c1888092829720eca0441498dbe04920a2c1670ece00b20a1c0c50ece031a003c007068500de00380368283001c0e54045800e011203dc00700f504fe003819a827b001c11b4139800e0aca09bc007036904d600382aa8267001c18d412f800e0e7a059c007016504b6003813c8257001c0e640fb800e03ea094c007070502160038084824f001c3164125800e0832006c0070019048e00382ec8243001c30f411f800e501a08dc007292504660039458822f001c71d4115800e16ea085c007033904160038f328207001ca3840ff800e264207cc007123d03de00388fa81e7001c4f440f1800e278a077c00712ad03b60038c7881d3001c5c640e7800e2bea072c00716c903860038bee81bb001c61a40db800e2ce206ac007150903460038aea8193001c61c40c7800e2ef2062c0071895030e0038a26817b001c52540b9800e2b5205ac007158102b60038af28153001c59440a7800e2a22050c0071549027e0038a74813b001c480409b800e2dfa04cc00714c902560038b9e8127001c58a408f800e2e1a045c00714c102060038b5680fb001c50b4077800e282a038c007152101a60038a5a80c7001c4fc405f800e28da02cc007140901360038a308093001c4cf4031800e008c6918036804f001c024806b24ca2fb40138951009a093c2cf80b5003a00c402c8b9c809b001c035802712a202d4026801d00622e7406b8330809b001c551926517da012464b806b004e29244a8882d13c2203404085c318920f74046804c80b34d0c164891a8093001c01b8951016a02a4003926517da2544416802700922e749e88b5504fe003416480d68093001c035802712a220b41ce90f500621fd43f78b4310e642440c4809f0b5604da020d31322fa01ac18f872f075e4d0c063902b014e246a018c00700d600cc4a8882d004e29240458c64804f0104691803100d6009c024801d00b20fb42c4817b22510166003806b24ca2fb401380bd1b7e039c1ed404d84022d52024c02705bd01060038027006201ac4f08c970ece2fb4051805f0d8100e62d1806b01464bf404d86c08063001c01a9262804f001c93180070b4601ac0198951105a278401a93d1272e463c1ed83d902fa2a8c5aa817118ee0dfc1b883110b564e143f790912105009635d84190159001e0038027006201c2010d50d004208f2003c0250282018c013800700d208442f181db2b561cd2012c0410e6e1a340138069057e018a00ad14320ae013488a400792a21d8c0038063004e2544012821f02821adc02080310e6e00f4aa7868b0072005454b804906ba07e40998a8d0aaa10d42b5901e809300e404e8026802b2544012821f0282005445387f100721cdc020868b2a9e00c40138307040650749c28335061e02740868d5f007a1adc0fc8b931ef610d402c8b88804b009401386b50bc6010418b895121661cdc031872f015e238404c8348804b0094013876312a2010439b839b06821d94024404180ee010439b8951004a00ea03bc063038a009a020c02700820e8c03b40418082018a013c02700d30094018847e804f01a4031802700fa07f45a1807700d2074c45387f1004a0c1c39b8a1d018a074203ec73711ce0502013c06900c601f418f95db075e060409080271e2d01f616f806280cf1a3413b403180ce00c4098808e806301f404980b9238e074c453886f0062) (q (ReplayFast.packedGroup 6 0x1d200dc0fd0d7225447378283256600744b4801b0089020e35c895101ea0dec03a401f8b42007a036cfad105d005e07e848f021a168c00b802700da11b44da886704f206b404384dd07fa05c424b91ef0afd005e029848f01c604342d181b3035a488c00b951f031901b608680c5005a168c013846d010601b40d9885b010e20e401f849681070314013846d005a13840868951003a2b7413180ed218e05c48948109020e4f3c041885b10ba175443f889d0d2a3bf4040406d80a6009c03681ac815b02b407e931311420044076808109c61c84488800d2572009c33d80bd02e6023404b87bb034902b6488802880cf1b0c03389110019019e36186c5004e5374139893f08ce228407e93130cf604bc247817323da2014403883910ba12542bf84e30255015e07c81a901720a54014402b805616ac025802b0b5605b44948056805700ac00680f9052900ae03480fd04c6019c003802b004e11cc443885d1a4615ec0b98062805703f40568007003a1aec1ce835d0bc602bc233918b019e00ac8c78190815f03f42bc876710b202e4421918f0022039c04ec0430a0d019e30e806680af178c05740538cf6015a00fc951013a06041a38951003a168c3a9831100a600dc00f80d7004e031c082816708da138406e800d0bc217e40e0818f0f720e6c75040dd8bbe38c49654053828606040a284e112a2168c207876700a60414013803d2815035e3b389510b46031405e802d0906098c09281811dd2138414180d7010200fc3ef40d780820992065c01d00a625442d18767017a00b424180a10302088424e828280a7254400f80370b46031c2cf810502f2059a00fc59f003e02fc065875312a2178c2d1801d038201f408280c701ca014c919913b013d014e2f189510ca647d48d982a100a602a2065c0bf003e178c4a8875301960a0c3b3865323ea46cc04082a100a7014c00640d380ee044c04740cb817e1d4c4a885e30b46167c00e81c124661d9c06280bd022e44ec05040bf92a2027200fc951003e02760d480b8803f25443dc81810b3e168c04e801f0ece01f200fc1810b3e007c0a2409d817a007c016409181aa03140688165013500ce246803280af2544051802f000a015c01d807f8d9a00a2019c5a3244606ba018c13300a100be00286b7006100968598024801300140508009002b1d9c04f400980120034014867b004e001405186bb01aa04dc9e8808b0142168c9fe80690622177c38f829f045a19a432084672256061426e8032801300142d1817d013a0f6c0048910800f463c081400580ba001c992818502e21cbc18f80d7117e00dc00285d9002a4b82003c03500ba22fc00391b7017d001e0038273117e00dc00285d912a2011c36186971106221c42e807f02e20614017918f01221b843b384e301d9024606d942b019100be05480c7105600ba03fc8bf006e001400386c312a2011c1d787030eba16ac03f818300ea0af4abb407f8bb209cc34b888710ba01fc8c781430ece3bb4076407f8152031c415920300fd00be9e7807e802b1d6c2d586c328d2050a003c3ad0e060ec40c28171117e00dc00285d912a2011c05186bf0eba1d6c2d586c328d2036c0638007143d00164a888bf053a065c01386b9236600bc32982890122553c0ba86871b5e003c07a81a1000a3ef472682db03c622d400a8da8814b133c0c7407f82ce427c028406d82e201fa030c01d12a2029c07e803501fe030c06e813500da088404d40458052093c2e680290d7a4acc0254029808a016c0144045801a00dc2eb801100520114062895102fe029a022c03700520034022916d04ba004439f80a6808b00dc014800d0bae00440228951014d01160bc817f005900a64a8954f0d0e003400880cb0052004401b800d0bae553c091923b04ba02944378891008a4fec03440458bae1dd405240298246087c00883c91e5600dc091923b10ee1f5c10f85d704ba00a402280a502aa1b1c764815f00c206e46bb933701be07ea052c0a1014a098a065c6872a9e048c1c540bf803a1d6a059d2f10019029e01a8114814b082c967800a810b551404c8ba900e101fe9e7818480f300742e084e680ab170c0c9404b803a1d72008c1950022007410d4011832a06740659085024a097400888db00c60f641c6804b0ea616840c08055003a01e4094812f0282003400d802680f300741ab4055833a42140ca801111b60154036c01d05920f6c07a82ff123501560ce80cb210a00441ec838d00da018a025c19d0196421400883d9071a018c025805500db04bc035800c80ab016c1d2404b832a06740659085024a012c00883d9071a0154127807901090156008819d210a032c031819504ba04941ec838d025204bc0a0800d0d9a009a008c3d9002206540ce80cb210a04341c680b300da1a3403f80a5014e093c72e86bd0bf606049e68f5700d641dc9e681891a1a474c02a9221017e4c74741829a814f06540ce80cb210a049409482fb01f6080405680d1007e34ec366806b107a009c05a87ed02420aa2052d25b002101fe842806d0d1a0e34008860f0c1a034c0fe85e1033a06540659085024a029403f8113022a034403d9141007e371c721407f833a065406580b30096097405680dd239e1fd43ea87e90eee058c0a386e7045204a4361801d0bf20b2445080eb0cb101b60ce81950196) (ReplayFast.packedGroup 6 0x3b427180090142002c05e801b011a05cc6e480ad0022069401386cf0f76025c014400b800a031400b800501da002405080fd12a2098c06280010016003c056867b027a1b0c01385ab04ea0762007c00501da002405080fd0002254413180c5090643e43fa87ef10fe4244007802708da09d4ab0903b0d31003e005800501da0024000839d001e007c000839d00121a34007401f8d6a43040ac400b800a03b400480a101fa138c000895104c60c4c062803704ba0464005818b0ff2009c31a86cd0019002600280fd09c600044a882630626031400484830036038c45f8027006e11b42ec801f21f21fd43f7887f21221dc470e95610e2a4f6a00fc0050012006c00b80c4803700144a8848301c203f427180c50002098c189839d01e202f40b98ee902220434092810f0ad652cc2cf85dd1eb6174c2d585872106425c42c885f07a20eec1dc87f30f8620240d190f523da02240ee8e9d1df5002600280c501fa254413180f10002004401a8045016202f43668065004d00164a88005004e002400f80a700361af4959918f00c200740228035002203f40008033004204c411080c111b626c2019c04d00920974032402181fa0004010825d0441008601a801101fa017c02c825d00864aba00dc00112a2002400f80a7000a009c00d8036803f00240028001004e007c01b89510ece006c05c401f828622fc07e89510002009c00f800d0e561ee408a876712aa03bc03e822100ca059c0868b430b3e08bc2b5803107fa053a00fc00101fa177c362876700fa208c8c78030803719cc0bd4009800a002400a8027000205944a881568013097400480050002254401380fd0022007c13a802101a2006c031807b08d61efc3f4887f055a1b8c81c401b804e000413a80fd073a168c0bb82fb006622243f682ad010e006a019c0fd004e254401080d1000209d4239903900820032010c00104ea004407e839d12a243e43fa887f08e6003448886c32072024200fc01101fa00044a8806901aa03dc03390f908da1fd43f7806510fe4244aa286950b461bbc2bf817100650026000839d12a2001401380370d82097407e80110052028c3958151040a01a407b80652a89001612e800501c6254408a800500121ae414e80ae801300143668044800b00240028001073a03f400890f90fea1fbc3fb87770f821b3400680290cf6007c98992e1231e1b0c2d580850cd24fea00fc67b01fa00048c78021025e007c04b84e300e1008606182350191007e00880fd08d604ba002c07f002203f44a880d100d200041ce867b00c601ec0b981a50f7e20e4002400992a2055c0008313073a00240a1876700ce027c007865b021605743fa87770dcd003e35a85e301fa347c67280d927dd00264a8803a800b34ec24a83fd140e119c2368037004e45cc09d9215127d0006002801f0002050c000895101a2035406293d107b6036c15780830019000603b800f12a20004050826304060024182803b004202f404689790fce1fcc97b83350102043408b92e1296632bc4788ced08460ed48868e208043002407e895100760c1400082630142080c03b800f00a6009c23680210bf2063c023402180a62874006895104c60e6c040802102a500264a8800104c60284101807727a20f6c04092f70fea1fa41588979010e02f44da8053003a066c041891a8003463c4a88767001202e407383db002203f427181930b56020c00680291376009c02986b50bc602ac03d92b3003a0002004c76700ee003c8c78951007e027c038800901fa4f441ec83db0022138caa2806b0156022c0c9800d00520ce496485ab0cd226ec11687f50fde009c3ea90910d6a178c09f816302c2420c95981fd00de05c40e08d0c807f01dc101803e80ef0bcc1ed810a807f00fc006807707b6020e5a989b280ef03f40078951060a00ec48886cf004e029423680479ed23f240e7839a80831b0c488403f81fa1d9c8c782af007e1b0c362802700a6010498980a8808304fc3ad403f855e18743b3800f12a200fc3fa885b02ba0cd43798011007602a497085ab0af226ec23380270d1a4ce201fc8730fd221fc6ac81471c1e00dc013867b025e4f4403e401f800a026c04c8951016a080c04a82fb02720a0c07e8011066a1fd43f48147056201dc04385a302ee006e0d7931b0319001600d80050506006c0028e6f14ae0112002c01f000a01ac022401f800a009c00f803f00822d0c4a88047028600c407e92b309c611b435e80370bb2020c3b380a906221c84415919901ba1b0c2d580b281070204070872123ed00fe00f8b4312a2011c0028027021a00fc0a180fd256611b435e80370bb200c427180c70ece020c04040c781fa138c95986bd006e17640868951008e0014054808386221c8434d82730b3e15aca5985dd0e123bba01fc0050081007e07e8005004e007c35e8037028611b42ec803f0d861a540a28887081e052a01fc5d9003a25444508759018e040c2d588591b2221ac421814516020524284401f800a01044a88047004e01d4041846d028a007c06587f7110e033c36180c710b2210c01f40cf88da254402386950de2003c19740cb92a2011c002804100ea007c0418145108e00fe01f949a803f2544092801f024d031e00e88a10eb2040c9ea4083818a007c06d401b853a254435c801b008e020c057c1c50196))) (q (ReplayFast.packedGroup 4 0x43e43fb884709be0272000c001001b016c0024001801a000408e82628003000400681170142097410183350fee211c000800d022e00b407e80172136010c076400d8ece00044a881670172041407e801709c200c400680150236426a00ac0fd09c2254405c80051092211c3fc889d015204c419a805b005d003637880430a0e21243fc8267065d0006002801f0506007400680010262028c35b86bf0d76009c05f8037029a0052017c203013d0036002801f012a0174006401f805e028a006c0a1023a098c00280e101e600040988313001a43d43fa87ef0fd21ffc527802705520f3ca3d400d823a098c10180a0800300341ce80a3005e0002006c0bf000a0034016801f006e017404080e10142463c8cf80fd00621fdc2708043009e39fa00fcd23000900360a280bf000a0a0c195876700ba2b74054809f023600cc3dc80050d7602a456e80510e4203f4270805d013e024c01a83fd007207f487a87ef29a617543098edb001a007c085816b004d00e630c813b0baa17840138897122a003201ac50510921fe40ad4033865600dc12e820b007a013c0d34021811e034c84d401b84ba43d40698334802f3334002400f8442017a005c05d1a461e64847803900f1002600285a100ea01ac35d8028800b463c00280c501fa00044a882630626) (q (ReplayFast.packedGroup 3 0x5b400380011b7a0062003c00500b6254401d8001000e002c00285a5016e00340088037001e008c00440118b4a02dc3958d2300da20bc00980251b7a02ec2878072801f00440068027000e001400085a5016e048c01b8ca91cd621dc3fc800b0e564f2410f868f1ec2047c066812c801b1b34005c02900024c240024007a2da00064a8800d000e0004002800b016a007c004400b8056015a003c0fd0002002c0048007011e005c0748043004221243fc800d0132080c00d400784ba001c0058001003a005c07e8015001d001e0058001009a004407e8007009616ac5d3400b8002001400f87990e36015400540158022) (ReplayFast.packedGroup 0 0xc00280070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37073 : (runProg 6 (evenMask 217) (s37073,get4 s37073 0) p37073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h94 h95 h100 h104 h112 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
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
  have good : Claims4 f s37073 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R Z7773 u95 95),(R u1 Z4 1)⟩,⟨Z871,Z4957,Z871,Z871⟩,⟨Z1714,(R Z5666 u100 100),Z1714,Z1714⟩,⟨(R (R Z2585 u54 54) u58 58),Z6924,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3803,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,(R Z5256 u100 100),Z1051,Z1051⟩,⟨Z1911,Z5830,Z1911,Z1911⟩,⟨(R u20 Z2686 20),(R (R Z7073 u80 80) u95 95),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u65 Z424 65),Z4248,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,Z5403,Z1222,Z1222⟩,⟨Z2136,Z6666,Z2136,Z2136⟩,⟨(R u121 Z2956 121),Z7307,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z631,Z4523,Z631,Z631⟩,⟨Z1407,Z5542,Z1407,Z1407⟩,⟨Z2323,Z6810,Z2323,Z2323⟩,⟨Z3353,(R Z7569 u95 95),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,Z7830,(R u65 Z26 65)⟩,⟨(R Z913 u84 84),(R (R Z4999 u100 100) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1757,(R (R Z5695 u100 100) u120 120),Z1757,Z1757⟩,⟨Z2620,Z6948,Z2620,Z2620⟩⟩,⟨⟨Z291,Z3841,Z291,Z291⟩,⟨Z1079,(R Z5307 u120 120),Z1079,Z1079⟩,⟨(R u104 Z1954 104),Z5974,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2749,Z7131,Z2749,Z2749⟩⟩,⟨⟨Z473,Z4318,Z473,Z473⟩,⟨(R u121 Z1276 121),Z5437,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2188,Z6729,Z2188,Z2188⟩,⟨(R u57 Z3034 57),Z7386,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4583,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1461,(R Z5587 u100 100),Z1461,Z1461⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z6839 u95 95),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3413,Z7605,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,Z5045,Z969,Z969⟩,⟨Z1791,Z5741,Z1791,Z1791⟩,⟨Z2651,Z6982,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z322 71),Z3966,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1115,Z5338,Z1115,Z1115⟩,⟨(R u7 Z1997 7),Z6142,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2821 u120 120),(R Z7200 u80 80),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z519,(R Z4412 u120 120),Z519,Z519⟩,⟨(R Z1337 u94 94),Z5476,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2233,Z6760,Z2233,Z2233⟩,⟨(R Z3095 u58 58),(R Z7446 u80 80),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u7 Z719 7),Z4679,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1574,Z5609,Z1574,Z1574⟩,⟨(R u127 (R u112 Z2435 112) 127),Z6867,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3456,Z7665,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3750,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z986 20),Z5220,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1839 u40 40),Z5781,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2669,Z7037,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z340 7),Z4116,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R (R Z5360 u100 100) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z6394,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2885,(R Z7263 u95 95),Z2885,Z2885⟩⟩,⟨⟨(R u76 Z587 76),(R Z4473 u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1377,Z5517,Z1377,Z1377⟩,⟨(R u76 Z2272 76),(R Z6785 u80 80),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),Z7510,(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨(R u1 Z821 1),Z4716,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1659,Z5630,Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z6893,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3524,(R Z7734 u95 95),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,Z7799,(R u1 Z13 1)⟩,⟨(R u20 Z879 20),(R Z4976 u120 120),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1724,(R Z5672 u100 100),Z1724,Z1724⟩,⟨Z2596,Z6930,Z2596,Z2596⟩⟩,⟨⟨Z262,Z3809,Z262,Z262⟩,⟨Z1058,Z5275,Z1058,Z1058⟩,⟨Z1921,(R Z5854 u120 120),Z1921,Z1921⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z7079 u80 80),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4267 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1232 u120 120),Z5410,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6713,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z7322,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z641,Z4539,Z641,Z641⟩,⟨(R u76 Z1423 76),Z5553,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2334,Z6816,Z2334,Z2334⟩,⟨Z3373,Z7584,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,Z5012,Z917,Z917⟩,⟨(R Z1761 u100 100),(R Z5700 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2632,Z6961,Z2632,Z2632⟩⟩,⟨⟨Z296,Z3860,Z296,Z296⟩,⟨(R (R Z1098 u30 30) u54 54),Z5314,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z1962 104),Z6006,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2761,Z7150,Z2761,Z2761⟩⟩,⟨⟨(R u76 Z479 76),(R Z4358 u120 120),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1282,Z5441,Z1282,Z1282⟩,⟨Z2198,Z6737,Z2198,Z2198⟩,⟨(R u121 Z3048 121),(R Z7404 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z683,(R Z4610 u120 120),Z683,Z683⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5592 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),Z6846,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3425,Z7614,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z974 20),Z5052,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1816 u100 100),Z5748,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2657,Z6990,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z327 71),Z4071,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1124 u94 94),Z5343,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6202,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2832,Z7213,Z2832,Z2832⟩⟩,⟨⟨(R u76 Z526 76),(R Z4424 u100 100),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1346,Z5486,Z1346,Z1346⟩,⟨Z2238,Z6765,Z2238,Z2238⟩,⟨(R Z3120 u128 128),(R Z7464 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4687,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,(R Z5614 u120 120),Z1606,Z1606⟩,⟨(R u127 Z2443 127),Z6878,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3471,Z7691,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z990 20),Z5237,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1873,(R Z5793 u120 120),Z1873,Z1873⟩,⟨(R u20 Z2673 20),Z7055,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4206 u100 100),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1161 71),(R Z5370 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2100 57),Z6438,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2939 57),Z7275,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4496 u100 100),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1390 u95 95),(R Z5522 u100 100),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u112 Z2280 112),Z6793,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3317,Z7516,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z840 65),(R Z4724 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z5645,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),Z6898,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3531,Z7746,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z7806,(R u1 Z18 1)⟩,⟨Z897,Z4982,Z897,Z897⟩,⟨Z1732,(R (R Z5677 u100 100) u120 120),Z1732,Z1732⟩,⟨Z2605,(R Z6934 u80 80),Z2605,Z2605⟩⟩,⟨⟨Z269,Z3827,Z269,Z269⟩,⟨Z1067,Z5283,Z1067,Z1067⟩,⟨Z1931,(R Z5860 u120 120),Z1931,Z1931⟩,⟨Z2719,Z7096,Z2719,Z2719⟩⟩,⟨⟨Z457,Z4291,Z457,Z457⟩,⟨(R u57 Z1239 57),Z5421,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2171,Z6718,Z2171,Z2171⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7331,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z649,Z4548,Z649,Z649⟩,⟨(R u76 Z1430 76),Z5564,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2344 u125 125),Z6822,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3380,Z7590,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,Z5019,Z943,Z943⟩,⟨Z1765,Z5709,Z1765,Z1765⟩,⟨Z2642,Z6968,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z305 7),Z3864,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5319,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1968,Z6046,Z1968,Z1968⟩,⟨(R Z2770 u125 125),Z7167,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z483,Z4363,Z483,Z483⟩,⟨(R Z1312 u58 58),(R Z5450 u100 100),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2213,Z6746,Z2213,Z2213⟩,⟨(R u121 Z3058 121),(R Z7415 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z703 u94 94),Z4616,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5596 u100 100),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z6852 u95 95),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3441,Z7633,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z978 20),Z5195,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1822,Z5759,Z1822,Z1822⟩,⟨Z2661,(R Z7006 u95 95),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z331 71),Z4086,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,Z5348,Z1129,Z1129⟩,⟨(R u71 Z2021 71),(R Z6318 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2863,Z7225,Z2863,Z2863⟩⟩,⟨⟨Z545,(R Z4458 u120 120),Z545,Z545⟩,⟨Z1358,Z5501,Z1358,Z1358⟩,⟨Z2244,Z6772,Z2244,Z2244⟩,⟨(R u126 Z3205 126),Z7490,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z4700 u120 120),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u64 Z1616 64),Z5620,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6885,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3505,Z7706,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3778,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u20 Z996 20),Z5243,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1894,(R Z5808 u120 120),Z1894,Z1894⟩,⟨Z2678,Z7060,Z2678,Z2678⟩⟩,⟨⟨Z387,Z4223,Z387,Z387⟩,⟨(R u71 Z1174 71),(R Z5379 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z6542,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2946 57),(R Z7295 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z599,(R (R Z4502 u100 100) u120 120),Z599,Z599⟩,⟨Z1394,(R Z5527 u100 100),Z1394,Z1394⟩,⟨Z2295,Z6798,Z2295,Z2295⟩,⟨Z3323,Z7529,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z849 65),(R Z4934 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R Z5653 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),Z6909,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3564,Z7751,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,Z7815,(R u65 Z22 65)⟩,⟨Z909,(R Z4992 u100 100),Z909,Z909⟩,⟨Z1744,(R (R Z5684 u100 100) u120 120),Z1744,Z1744⟩,⟨Z2611,(R Z6938 u80 80),Z2611,Z2611⟩⟩,⟨⟨Z287,Z3835,Z287,Z287⟩,⟨Z1074,(R Z5300 u120 120),Z1074,Z1074⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5954,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7105,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4304 u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1268 121),Z5432,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2183,(R Z6722 u95 95),Z2183,Z2183⟩,⟨(R u57 Z3021 57),Z7341,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z653,Z4575,Z653,Z653⟩,⟨(R u76 Z1439 76),Z5579,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2380 126),Z6832,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3386,Z7595,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),(R Z5033 u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1787,Z5723,Z1787,Z1787⟩,⟨Z2646,Z6972,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z318 71),Z3881,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1108,Z5327,Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z6114,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2807 126),Z7174,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z493,Z4388,Z493,Z493⟩,⟨Z1317,Z5462,Z1317,Z1317⟩,⟨Z2224,Z6754,Z2224,Z2224⟩,⟨(R u64 Z3088 64),(R Z7427 u80 80),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4639 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1555,Z5603,Z1555,Z1555⟩,⟨(R u127 (R u112 Z2430 112) 127),Z6860,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3447,Z7645,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z982 20),(R Z5205 u120 120),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1832,Z5766,Z1832,Z1832⟩,⟨Z2665,Z7018,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z335 7),(R Z4111 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R Z5353 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u112 (R u104 Z2071 104) 112),Z6362,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u127 Z2868 127),(R Z7248 u95 95),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u76 Z580 76),Z4462,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1369,(R Z5509 u100 100),Z1369,Z1369⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6781 u80 80),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7499,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z811,(R Z4711 u120 120),Z811,Z811⟩,⟨(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),Z5626,(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128)⟩,⟨(R u57 Z2512 57),Z6889,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3517,Z7716,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3784,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1041,(R Z5249 u100 100),Z1041,Z1041⟩,⟨Z1902,(R Z5814 u120 120),Z1902,Z1902⟩,⟨(R u20 Z2682 20),(R Z7068 u80 80),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4244 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u20 Z1193 20),(R Z5387 u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2125 121),Z6614,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2951 121),(R Z7300 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z625,(R Z4506 u100 100),Z625,Z625⟩,⟨(R u20 Z1399 20),Z5532,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6806,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3337,Z7548,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z856 65),Z4950,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),(R (R Z5660 u100 100) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,Z6920,Z2576,Z2576⟩,⟨Z3570,Z7766,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3593,(R Z7774 u95 95),(R u1 Z7 1)⟩,⟨(R u20 Z875 20),(R Z4963 u120 120),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1715,(R Z5667 u100 100),Z1715,Z1715⟩,⟨(R (R Z2586 u54 54) u58 58),Z6925,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3805,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1053,(R Z5265 u120 120),Z1053,Z1053⟩,⟨Z1914,(R Z5832 u120 120),Z1914,Z1914⟩,⟨Z2694,(R Z7074 u80 80),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z427 65),Z4262,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1229 u84 84),(R Z5405 u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2151,Z6694,Z2151,Z2151⟩,⟨(R u121 Z2957 121),Z7309,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z632,Z4524,Z632,Z632⟩,⟨(R u20 Z1409 20),Z5545,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2325,Z6811,Z2325,Z2325⟩,⟨Z3355,Z7576,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3653,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z914 u84 84),(R Z5000 u100 100),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1758,(R Z5696 u100 100),Z1758,Z1758⟩,⟨Z2623,Z6955,Z2623,Z2623⟩⟩,⟨⟨Z293,Z3854,Z293,Z293⟩,⟨Z1082,Z5308,Z1082,Z1082⟩,⟨Z1955,Z5990,Z1955,Z1955⟩,⟨Z2755,Z7135,Z2755,Z2755⟩⟩,⟨⟨Z476,Z4319,Z476,Z476⟩,⟨(R u121 Z1277 121),Z5438,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,Z6732,Z2189,Z2189⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7393,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4599,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1464,(R Z5588 u100 100),Z1464,Z1464⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6841,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3415,Z7608,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z971 20),(R Z5048 u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1813 u100 100),(R Z5744 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2652,Z6984,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z324 71),Z4055,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1118,(R Z5340 u100 100),Z1118,Z1118⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6154,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2825,Z7202,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z522 76),Z4415,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1339 u94 94),(R Z5478 u120 120),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2235,Z6761,Z2235,Z2235⟩,⟨Z3117,(R Z7451 u80 80),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z720 7),(R Z4683 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1577 u63 63),Z5611,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z6868,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3458,Z7676,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3752,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z987 20),(R Z5232 u120 120),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R Z1843 u40 40),(R Z5783 u120 120),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u20 Z2670 20),Z7045,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z342 7),Z4191,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R Z5361 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),Z6410,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z2887 64),Z7268,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4476 u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1381,(R Z5518 u120 120),Z1381,Z1381⟩,⟨(R u112 Z2274 112),(R Z6787 u80 80),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7512,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4721 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),(R Z5640 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),Z6894,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3527,(R Z7739 u95 95),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3606,Z7800,(R u1 Z14 1)⟩,⟨Z882,Z4977,Z882,Z882⟩,⟨Z1726,(R Z5674 u100 100),Z1726,Z1726⟩,⟨Z2598,Z6931,Z2598,Z2598⟩⟩,⟨⟨Z265,Z3822,Z265,Z265⟩,⟨Z1060,Z5277,Z1060,Z1060⟩,⟨Z1922,Z5855,Z1922,Z1922⟩,⟨(R (R Z2716 u84 84) u100 100),Z7084,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨Z436,Z4271,Z436,Z436⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5412 u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6715,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7324,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z644,(R Z4543 u120 120),Z644,Z644⟩,⟨Z1424,(R Z5556 u120 120),Z1424,Z1424⟩,⟨Z2336,Z6817,Z2336,Z2336⟩,⟨Z3375,Z7586,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z922 20),Z5013,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1762 u100 100),(R (R Z5702 u100 100) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2634,Z6963,Z2634,Z2634⟩⟩,⟨⟨Z297,Z3861,Z297,Z297⟩,⟨(R Z1099 u54 54),(R Z5315 u100 100),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u104 Z1963 104),Z6014,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2766 u125 125),Z7155,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4359 u120 120),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1288,(R Z5443 u100 100),Z1288,Z1288⟩,⟨Z2204,Z6740,Z2204,Z2204⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7409 u80 80),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4612 u120 120),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1490,(R Z5593 u100 100),Z1490,Z1490⟩,⟨Z2401,(R Z6848 u95 95),Z2401,Z2401⟩,⟨Z3427,Z7616,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z975 20),(R Z5054 u120 120),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1817,(R Z5750 u120 120),Z1817,Z1817⟩,⟨Z2658,Z6994,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z328 71),(R Z4076 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1126 u94 94),Z5344,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2016 71),Z6226,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2850 u63 63),Z7216,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u76 Z529 76),Z4431,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1347,(R Z5496 u120 120),Z1347,Z1347⟩,⟨Z2239,Z6766,Z2239,Z2239⟩,⟨Z3121,(R Z7466 u80 80),Z3121,Z3121⟩⟩,⟨⟨(R u71 Z746 71),Z4688,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1612,Z5615,Z1612,Z1612⟩,⟨(R u112 Z2481 112),Z6879,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3472,Z7693,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z992 20),Z5238,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1876,Z5794,Z1876,Z1876⟩,⟨(R u20 Z2675 20),Z7056,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z366 71),Z4211,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),Z5371,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),Z6442,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2940 57),Z7288,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4498 u100 100),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1391,(R Z5523 u100 100),Z1391,Z1391⟩,⟨(R u112 (R u76 Z2281 76) 112),Z6794,(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,⟨Z3318,Z7518,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z843 65),Z4921,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R Z5647 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6899,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3533,Z7747,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7807,(R u65 Z19 65)⟩,⟨Z899,Z4985,Z899,Z899⟩,⟨Z1734,(R Z5678 u100 100),Z1734,Z1734⟩,⟨Z2607,(R Z6935 u80 80),Z2607,Z2607⟩⟩,⟨⟨Z270,Z3829,Z270,Z270⟩,⟨Z1070,(R Z5289 u120 120),Z1070,Z1070⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5864,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2735,Z7097,Z2735,Z2735⟩⟩,⟨⟨Z459,Z4299,Z459,Z459⟩,⟨(R u57 Z1242 57),(R Z5428 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2173,Z6719,Z2173,Z2173⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7332,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z650,Z4559,Z650,Z650⟩,⟨(R u76 Z1432 76),Z5572,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2345 u125 125),Z6829,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3382,Z7591,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3671,Z35,Z35⟩,⟨Z956,Z5021,Z956,Z956⟩,⟨Z1770,(R Z5714 u120 120),Z1770,Z1770⟩,⟨Z2643,Z6969,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z306 7),Z3866,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,Z5321,Z1103,Z1103⟩,⟨Z1975,Z6054,Z1975,Z1975⟩,⟨(R Z2771 u125 125),Z7168,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z484,Z4364,Z484,Z484⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5451 u100 100) u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2217,Z6750,Z2217,Z2217⟩,⟨(R u121 Z3059 121),(R Z7416 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4627,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5598,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z6853 u95 95),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3443,Z7639,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3732,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z979 20),Z5197,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1826,Z5762,Z1826,Z1826⟩,⟨Z2662,Z7009,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z332 71),Z4091,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R Z5349 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R Z6322 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2864,Z7241,Z2864,Z2864⟩⟩,⟨⟨(R u76 Z574 76),(R Z4459 u120 120),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1359,(R Z5503 u120 120),Z1359,Z1359⟩,⟨Z2245,Z6777,Z2245,Z2245⟩,⟨(R u126 Z3207 126),Z7491,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z781 u12 12) u48 48),Z4701,(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨Z1623,Z5621,Z1623,Z1623⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R Z6886 u80 80),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3509,Z7708,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3780,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1023,(R Z5244 u120 120),Z1023,Z1023⟩,⟨Z1897,Z5809,Z1897,Z1897⟩,⟨(R u20 Z2679 20),Z7061,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u1 Z389 1),Z4231,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z5380,Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z6554,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2947 57),(R Z7297 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z609,(R (R Z4503 u100 100) u120 120),Z609,Z609⟩,⟨Z1395,(R Z5528 u100 100),Z1395,Z1395⟩,⟨Z2306,Z6799,Z2306,Z2306⟩,⟨Z3324,(R Z7537 u95 95),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z851 65),Z4935,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R Z5655 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z6911,Z2560,Z2560⟩,⟨Z3566,Z7752,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,Z7817,(R u65 Z23 65)⟩,⟨Z910,(R Z4993 u100 100),Z910,Z910⟩,⟨Z1746,(R Z5685 u100 100),Z1746,Z1746⟩,⟨Z2612,(R Z6939 u80 80),Z2612,Z2612⟩⟩,⟨⟨Z288,Z3837,Z288,Z288⟩,⟨Z1075,Z5301,Z1075,Z1075⟩,⟨(R u104 Z1951 104),Z5958,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7106,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z464 u12 12),Z4306,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1270 121),Z5433,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2185,Z6725,Z2185,Z2185⟩,⟨(R u57 Z3022 57),(R Z7353 u95 95),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z654,(R Z4579 u120 120),Z654,Z654⟩,⟨(R Z1442 u84 84),(R Z5581 u120 120),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u126 Z2382 126),Z6833,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3388,Z7596,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),Z5034,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1788,(R Z5729 u120 120),Z1788,Z1788⟩,⟨Z2647,Z6976,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z319 71),Z3899,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1109,Z5329,Z1109,Z1109⟩,⟨(R u7 Z1993 7),Z6122,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2815 126),Z7176,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4392,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1322,Z5465,Z1322,Z1322⟩,⟨Z2226,(R Z6755 u95 95),Z2226,Z2226⟩,⟨(R u64 Z3089 64),(R Z7436 u80 80),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4640 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1556,(R Z5605 u120 120),Z1556,Z1556⟩,⟨(R u112 Z2432 112),Z6861,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3451,Z7646,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3738,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z983 20),Z5206,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1833,(R Z5776 u120 120),Z1833,Z1833⟩,⟨Z2666,Z7020,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z336 7),(R Z4112 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R Z5354 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u104 (R Z2079 u100 100) 104) u120 120),Z6370,(R (R u104 (R Z2079 u100 100) 104) u120 120),(R (R u104 (R Z2079 u100 100) 104) u120 120)⟩,⟨(R u127 Z2869 127),Z7249,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u76 Z581 76),Z4463,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1370,Z5511,Z1370,Z1370⟩,⟨(R (R Z2265 u12 12) u48 48),(R Z6782 u80 80),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),Z7501,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4712 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),Z5627,(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128)⟩,⟨(R u57 Z2515 57),Z6890,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3519,Z7719,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3786,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R Z5250 u100 100),Z1044,Z1044⟩,⟨Z1903,(R Z5825 u120 120),Z1903,Z1903⟩,⟨Z2683,(R Z7069 u80 80),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z418 65),Z4245,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u20 Z1195 20),Z5388,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2126 121),Z6622,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2952 121),(R Z7301 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z626,(R Z4507 u100 100),Z626,Z626⟩,⟨Z1401,Z5536,Z1401,Z1401⟩,⟨(R (R Z2318 u46 46) u61 61),Z6807,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3341,Z7550,Z3341,Z3341⟩⟩,⟨⟨Z859,Z4952,Z859,Z859⟩,⟨Z1706,(R Z5661 u100 100),Z1706,Z1706⟩,⟨(R (R Z2581 u54 54) u58 58),Z6921,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3572,Z7768,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3594,(R Z7778 u95 95),(R u1 Z9 1)⟩,⟨(R u20 Z877 20),Z4964,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1717,(R (R Z5669 u100 100) u120 120),Z1717,Z1717⟩,⟨Z2589,Z6926,Z2589,Z2589⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3806,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,Z5266,Z1054,Z1054⟩,⟨Z1919,Z5833,Z1919,Z1919⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7075 u80 80),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4263,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5406,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6702,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z7318,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z635,Z4531,Z635,Z635⟩,⟨(R u20 Z1412 20),(R Z5548 u120 120),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2330,Z6812,Z2330,Z2330⟩,⟨Z3359,Z7578,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3656,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z915,(R Z5009 u120 120),Z915,Z915⟩,⟨(R Z1759 u100 100),(R Z5698 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2626,Z6957,Z2626,Z2626⟩⟩,⟨⟨Z294,Z3858,Z294,Z294⟩,⟨Z1088,(R Z5310 u120 120),Z1088,Z1088⟩,⟨Z1957,Z5998,Z1957,Z1957⟩,⟨Z2757,Z7145,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z477 76),Z4331,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1279 121),Z5439,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,(R Z6733 u80 80),Z2194,Z2194⟩,⟨(R u121 Z3046 121),(R Z7398 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4603,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5589 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z6844,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3422,Z7609,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z972 20),Z5049,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z1814 u100 100),Z5745,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2655,Z6985,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z325 71),Z4059,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1121,Z5341,Z1121,Z1121⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6162,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2826,Z7204,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z523 76),Z4416,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1340 u94 94),Z5479,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2236,Z6762,Z2236,Z2236⟩,⟨(R Z3118 u128 128),(R (R Z7454 u80 80) u95 95),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4684 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1578 u63 63),Z5612,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2438,Z6870,Z2438,Z2438⟩,⟨Z3469,Z7683,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z988 20),Z5233,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R Z1844 u40 40),Z5784,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2671,Z7050,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z361 71),Z4203,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),Z5367,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2097 57),Z6418,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u64 Z2896 64),Z7269,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4480 u100 100),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1388 u95 95),Z5519,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u112 (R u76 Z2275 76) 112),(R Z6789 u80 80),(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7514,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4722 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1666 1),Z5641,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z6895,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3528,Z7741,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3610,Z7801,(R u1 Z15 1)⟩,⟨Z883,(R Z4979 u100 100),Z883,Z883⟩,⟨Z1728,(R Z5675 u100 100),Z1728,Z1728⟩,⟨Z2599,(R Z6932 u80 80),Z2599,Z2599⟩⟩,⟨⟨Z267,Z3823,Z267,Z267⟩,⟨Z1062,Z5279,Z1062,Z1062⟩,⟨Z1923,(R Z5857 u120 120),Z1923,Z1923⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7092,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z440,Z4275,Z440,Z440⟩,⟨(R (R Z1234 u84 84) u120 120),Z5413,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2164,(R Z6716 u80 80),Z2164,Z2164⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7325,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z646,(R Z4544 u120 120),Z646,Z646⟩,⟨(R u76 Z1426 76),Z5557,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2339,Z6818,Z2339,Z2339⟩,⟨Z3376,(R Z7588 u95 95),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z926 20),Z5015,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1763,(R Z5703 u100 100),Z1763,Z1763⟩,⟨Z2635,Z6964,Z2635,Z2635⟩⟩,⟨⟨Z298,Z3862,Z298,Z298⟩,⟨(R (R Z1100 u30 30) u54 54),Z5317,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 Z1965 104),Z6022,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z2767 u125 125),Z7156,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4360 u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5444 u100 100),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2207,Z6741,Z2207,Z2207⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7412 u80 80),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4614,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5594 u100 100),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2412,(R Z6849 u95 95),Z2412,Z2412⟩,⟨Z3428,Z7619,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3725,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z976 20),Z5193,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1820,Z5755,Z1820,Z1820⟩,⟨Z2659,Z6999,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z329 71),Z4080,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1127 u94 94),Z5346,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2018 71),Z6266,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2851 u63 63),Z7217,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z531,Z4436,Z531,Z531⟩,⟨Z1349,Z5497,Z1349,Z1349⟩,⟨Z2240,Z6768,Z2240,Z2240⟩,⟨(R Z3123 u128 128),(R Z7472 u80 80),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u71 Z749 71),Z4695,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1614,Z5617,Z1614,Z1614⟩,⟨(R u112 (R u104 Z2482 104) 112),Z6881,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,⟨Z3501,Z7695,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z994 20),Z5239,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1879,(R Z5804 u120 120),Z1879,Z1879⟩,⟨(R u20 Z2676 20),Z7058,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4215,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1167 71),Z5373,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),Z6502,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2941 57),(R Z7293 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4499 u100 100),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1392 u95 95),(R Z5524 u100 100),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u76 Z2284 76),Z6795,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3319,Z7520,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z845 65),Z4924,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),Z5648,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6900,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3534,Z7748,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z7812,(R u65 Z20 65)⟩,⟨Z907,(R Z4988 u120 120),Z907,Z907⟩,⟨Z1735,(R Z5681 u100 100),Z1735,Z1735⟩,⟨Z2608,(R Z6936 u80 80),Z2608,Z2608⟩⟩,⟨⟨Z271,Z3830,Z271,Z271⟩,⟨Z1072,Z5290,Z1072,Z1072⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5866 u120 120),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7100,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z460,(R Z4301 u120 120),Z460,Z460⟩,⟨(R u57 Z1248 57),Z5429,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2177,Z6720,Z2177,Z2177⟩,⟨Z3018,Z7333,Z3018,Z3018⟩⟩,⟨⟨Z651,Z4567,Z651,Z651⟩,⟨Z1433,(R Z5574 u120 120),Z1433,Z1433⟩,⟨(R Z2346 u125 125),(R Z6830 u95 95),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3384,Z7593,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,(R Z5026 u120 120),Z958,Z958⟩,⟨Z1773,Z5715,Z1773,Z1773⟩,⟨Z2644,Z6970,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z315 7),Z3868,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1105,(R Z5324 u120 120),Z1105,Z1105⟩,⟨Z1977,Z6074,Z1977,Z1977⟩,⟨(R u126 Z2803 126),Z7170,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z486,Z4380,Z486,Z486⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5452 u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2220,Z6751,Z2220,Z2220⟩,⟨(R u121 Z3060 121),(R Z7421 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z705,Z4631,Z705,Z705⟩,⟨(R (R Z1499 u95 95) u125 125),Z5599,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u112 Z2428 112),Z6856,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3445,Z7641,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z980 20),Z5199,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1827,Z5764,Z1827,Z1827⟩,⟨Z2663,Z7012,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z333 71),Z4092,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),Z5350,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),(R Z6342 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2865 127),Z7244,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4460 u120 120),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1363,Z5504,Z1363,Z1363⟩,⟨Z2250,(R Z6779 u80 80),Z2250,Z2250⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7494,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z4703,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u64 Z1626 64),(R Z5622 u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2507,Z6887,Z2507,Z2507⟩,⟨Z3512,Z7710,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z194,Z3782,Z194,Z194⟩,⟨Z1032,Z5245,Z1032,Z1032⟩,⟨Z1899,(R Z5811 u120 120),Z1899,Z1899⟩,⟨Z2680,Z7064,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z392 1),Z4239,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u20 Z1183 20),Z5382,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u121 Z2121 121),Z6562,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7298 u80 80) u95 95),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z620,(R (R Z4504 u100 100) u120 120),Z620,Z620⟩,⟨(R u20 Z1396 20),(R (R Z5529 u100 100) u120 120),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2310,Z6802,Z2310,Z2310⟩,⟨Z3326,Z7539,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z853 65),Z4946,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),(R Z5657 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2563,Z6918,Z2563,Z2563⟩,⟨Z3568,Z7757,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,Z7827,(R u65 Z24 65)⟩,⟨(R Z911 u84 84),(R Z4994 u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1755,(R Z5693 u100 100),Z1755,Z1755⟩,⟨Z2613,(R Z6942 u80 80),Z2613,Z2613⟩⟩,⟨⟨Z289,Z3839,Z289,Z289⟩,⟨Z1076,(R Z5304 u120 120),Z1076,Z1076⟩,⟨(R u104 Z1952 104),Z5962,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z2745 u61 61),Z7107,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u76 Z469 76),Z4307,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1271 121),Z5434,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2186,Z6727,Z2186,Z2186⟩,⟨(R u57 Z3032 57),Z7360,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z657,(R Z4580 u120 120),Z657,Z657⟩,⟨Z1447,Z5582,Z1447,Z1447⟩,⟨(R u126 Z2384 126),Z6835,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3390,(R Z7603 u95 95),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3679,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z967 u84 84),Z5043,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1789,Z5730,Z1789,Z1789⟩,⟨Z2648,Z6978,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z320 71),Z3931,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1112,Z5332,Z1112,Z1112⟩,⟨(R u7 Z1995 7),Z6126,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2816 126),(R Z7194 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4408,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1328,(R Z5470 u120 120),Z1328,Z1328⟩,⟨Z2230,Z6756,Z2230,Z2230⟩,⟨(R u64 Z3090 64),(R Z7437 u80 80),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4643,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1564,Z5606,Z1564,Z1564⟩,⟨(R u127 (R u112 Z2433 112) 127),Z6865,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3454,Z7650,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3739,Z88,Z88⟩,⟨(R u20 Z984 20),Z5214,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1834,Z5777,Z1834,Z1834⟩,⟨Z2667,Z7023,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z337 7),Z4114,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R Z5355 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z6374,Z2083,Z2083⟩,⟨(R Z2874 u120 120),Z7250,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u76 Z582 76),Z4464,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1375,Z5512,Z1375,Z1375⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z6783 u80 80),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),Z7502,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4714,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z5628,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩,⟨(R u57 Z2516 57),Z6891,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3521,Z7721,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3789,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,(R Z5254 u100 100),Z1046,Z1046⟩,⟨Z1905,Z5826,Z1905,Z1905⟩,⟨(R u20 Z2684 20),(R Z7070 u80 80),(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u65 Z421 65),Z4246,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u20 Z1200 20),(R Z5394 u120 120),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u121 Z2128 121),Z6638,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2953 121),(R Z7303 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z628,(R Z4508 u100 100),Z628,Z628⟩,⟨(R u20 Z1403 20),(R Z5539 u120 120),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6808,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3351,Z7562,Z3351,Z3351⟩⟩,⟨⟨Z864,Z4953,Z864,Z864⟩,⟨Z1712,(R Z5663 u100 100),Z1712,Z1712⟩,⟨(R (R Z2582 u54 54) u58 58),Z6922,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3574,(R Z7769 u95 95),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R Z7792 u95 95),(R u1 Z12 1)⟩,⟨(R u20 Z878 20),Z4973,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1723,(R Z5670 u100 100),Z1723,Z1723⟩,⟨Z2590,Z6928,Z2590,Z2590⟩⟩,⟨⟨Z247,Z3808,Z247,Z247⟩,⟨Z1056,(R Z5274 u120 120),Z1056,Z1056⟩,⟨Z1920,(R Z5835 u120 120),Z1920,Z1920⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7078 u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4264,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5409 u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6710,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z7320,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z637,Z4535,Z637,Z637⟩,⟨Z1421,Z5549,Z1421,Z1421⟩,⟨Z2332,Z6814,Z2332,Z2332⟩,⟨Z3372,Z7581,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z916 u84 84),Z5010,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1760 u100 100),(R (R Z5699 u100 100) u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2630,Z6960,Z2630,Z2630⟩⟩,⟨⟨Z295,Z3859,Z295,Z295⟩,⟨(R Z1097 u30 30),Z5313,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u104 Z1961 104),Z6002,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2758,Z7149,Z2758,Z2758⟩⟩,⟨⟨(R u76 Z478 76),Z4339,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1280 121),(R Z5440 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,Z6735,Z2196,Z2196⟩,⟨(R u121 Z3047 121),(R Z7400 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4607,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5590 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),Z6845,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3424,Z7610,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z973 20),(R Z5051 u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1815 u100 100),(R Z5747 u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2656,Z6988,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z326 71),Z4063,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1123 u94 94),Z5342,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6178,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2831,Z7207,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z525 76),(R Z4422 u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1341,(R Z5485 u120 120),Z1341,Z1341⟩,⟨Z2237,(R Z6764 u80 80),Z2237,Z2237⟩,⟨(R Z3119 u128 128),(R Z7461 u80 80),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4685,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1579 u63 63),Z5613,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2439 127),Z6872,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3470,Z7690,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z989 20),(R Z5235 u100 100),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1871,(R Z5786 u120 120),Z1871,Z1871⟩,⟨Z2672,Z7054,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z363 71),Z4204,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),Z5368,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2099 57),Z6422,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2901 u40 40) u54 54),Z7270,(R (R Z2901 u40 40) u54 54),(R (R Z2901 u40 40) u54 54)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4491 u100 100),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R Z1389 u95 95),(R Z5521 u100 100),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u76 Z2278 76),(R Z6791 u80 80),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7515,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u1 Z827 1),(R Z4723 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1672 1),(R Z5644 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z6897,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3530,Z7745,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,Z7804,(R u1 Z16 1)⟩,⟨Z895,Z4980,Z895,Z895⟩,⟨Z1729,(R Z5676 u100 100),Z1729,Z1729⟩,⟨Z2602,(R Z6933 u80 80),Z2602,Z2602⟩⟩,⟨⟨Z268,Z3824,Z268,Z268⟩,⟨Z1064,(R Z5282 u120 120),Z1064,Z1064⟩,⟨Z1924,Z5858,Z1924,Z1924⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7093,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z446,Z4283,Z446,Z446⟩,⟨Z1235,(R Z5415 u120 120),Z1235,Z1235⟩,⟨Z2166,Z6717,Z2166,Z2166⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7330,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z647,Z4547,Z647,Z647⟩,⟨Z1427,(R Z5563 u120 120),Z1427,Z1427⟩,⟨(R Z2342 u125 125),(R Z6820 u95 95),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3378,Z7589,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3668,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,(R Z5018 u120 120),Z928,Z928⟩,⟨(R Z1764 u100 100),(R (R Z5705 u100 100) u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2640,Z6965,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z304 7),Z3863,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5318,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z1966 104),Z6030,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2769 u125 125),Z7160,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u76 Z482 76),Z4362,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5445 u100 100),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2210,Z6745,Z2210,Z2210⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7413 u80 80),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4615,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z5595 u100 100) u120 120),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R Z2423 u48 48),(R Z6850 u95 95),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3430,Z7630,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3727,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z977 20),Z5194,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1821,(R Z5758 u120 120),Z1821,Z1821⟩,⟨Z2660,(R Z7003 u95 95),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z330 71),Z4082,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1128 u94 94),Z5347,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2019 71),(R Z6294 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2862 127),Z7220,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z535,Z4439,Z535,Z535⟩,⟨Z1352,(R Z5500 u120 120),Z1352,Z1352⟩,⟨Z2242,(R Z6770 u95 95),Z2242,Z2242⟩,⟨(R u126 Z3204 126),(R Z7484 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z779 u12 12),(R Z4699 u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u64 Z1615 64),Z5619,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z6884,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3503,Z7705,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z141,Z3776,Z141,Z141⟩,⟨(R u20 Z995 20),Z5241,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1893,Z5805,Z1893,Z1893⟩,⟨Z2677,(R Z7059 u95 95),Z2677,Z2677⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4220,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1171 71),Z5377,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),Z6526,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2945 57),(R Z7294 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z4501 u100 100) u120 120),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1393 u95 95),(R Z5526 u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u112 (R u76 Z2287 76) 112),Z6796,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3321,Z7521,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z847 65),Z4931,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),(R Z5650 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),Z6901,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3563,Z7750,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,Z7813,(R u65 Z21 65)⟩,⟨Z908,Z4989,Z908,Z908⟩,⟨Z1743,(R Z5682 u100 100),Z1743,Z1743⟩,⟨Z2610,(R (R Z6937 u80 80) u95 95),Z2610,Z2610⟩⟩,⟨⟨Z285,Z3833,Z285,Z285⟩,⟨Z1073,Z5298,Z1073,Z1073⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5869 u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7104,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4303 u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1265 121),(R Z5431 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2180,Z6721,Z2180,Z2180⟩,⟨(R u57 Z3020 57),Z7339,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z652,Z4571,Z652,Z652⟩,⟨(R u76 Z1436 76),Z5575,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6831,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3385,Z7594,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3674,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,Z5027,Z961,Z961⟩,⟨Z1779,(R Z5722 u120 120),Z1779,Z1779⟩,⟨Z2645,Z6971,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z317 7),Z3875,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1106,Z5325,Z1106,Z1106⟩,⟨(R u7 Z1990 7),Z6094,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2806 126),(R Z7173 u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z491,Z4383,Z491,Z491⟩,⟨Z1316,(R Z5461 u120 120),Z1316,Z1316⟩,⟨Z2223,Z6753,Z2223,Z2223⟩,⟨Z3071,(R Z7422 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z707 7),Z4635,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1554,Z5602,Z1554,Z1554⟩,⟨(R u112 Z2429 112),Z6859,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3446,(R Z7643 u95 95),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z981 20),Z5200,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1828,(R Z5765 u120 120),Z1828,Z1828⟩,⟨Z2664,Z7014,Z2664,Z2664⟩⟩,⟨⟨Z334,Z4104,Z334,Z334⟩,⟨(R u7 Z1137 7),(R Z5352 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u112 (R u104 Z2058 104) 112),Z6358,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u127 Z2866 127),Z7246,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u76 Z576 76),Z4461,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1365,(R Z5506 u120 120),Z1365,Z1365⟩,⟨Z2256,(R Z6780 u80 80),Z2256,Z2256⟩,⟨(R u127 Z3254 127),Z7497,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z4704,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z5623,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u57 Z2509 57),Z6888,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3515,Z7714,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3783,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1038,(R Z5248 u100 100),Z1038,Z1038⟩,⟨Z1900,Z5812,Z1900,Z1900⟩,⟨(R u20 Z2681 20),Z7065,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4243 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u20 Z1187 20),Z5385,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 Z2123 121),Z6602,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2949 121),(R Z7299 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z621,(R Z4505 u100 100),Z621,Z621⟩,⟨Z1398,(R Z5530 u100 100),Z1398,Z1398⟩,⟨Z2313,Z6804,Z2313,Z2313⟩,⟨Z3335,Z7544,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z854 65),(R Z4949 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R Z5658 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2570,Z6919,Z2570,Z2570⟩,⟨Z3569,Z7764,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,Z7828,(R u65 Z25 65)⟩,⟨(R Z912 u84 84),(R Z4997 u100 100),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1756,(R Z5694 u100 100),Z1756,Z1756⟩,⟨Z2619,Z6946,Z2619,Z2619⟩⟩,⟨⟨Z290,Z3840,Z290,Z290⟩,⟨Z1077,Z5305,Z1077,Z1077⟩,⟨(R u104 Z1953 104),(R Z5970 u80 80),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2748,Z7126,Z2748,Z2748⟩⟩,⟨⟨(R u76 Z470 76),Z4308,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1274 121),Z5435,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2187,Z6728,Z2187,Z2187⟩,⟨(R u57 Z3033 57),Z7375,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z663,Z4581,Z663,Z663⟩,⟨Z1459,(R Z5584 u120 120),Z1459,Z1459⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6837,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3412,(R Z7604 u95 95),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z968 u84 84),(R Z5044 u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1790,(R Z5740 u120 120),Z1790,Z1790⟩,⟨Z2649,Z6980,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z321 71),Z3935,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,(R Z5337 u120 120),Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z6138,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2818 126),(R Z7195 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4411 u120 120),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1336 u94 94),Z5471,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2232,Z6757,Z2232,Z2232⟩,⟨Z3091,(R Z7442 u80 80),Z3091,Z3091⟩⟩,⟨⟨(R u7 Z716 7),Z4644,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1565,Z5608,Z1565,Z1565⟩,⟨(R u112 Z2434 112),Z6866,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3455,Z7663,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3741,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z985 20),(R Z5219 u120 120),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1838,(R Z5780 u120 120),Z1838,Z1838⟩,⟨Z2668,Z7032,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z339 7),Z4115,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R Z5358 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),Z6386,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z2883 64),Z7255,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4471 u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1376,Z5515,Z1376,Z1376⟩,⟨(R u112 Z2269 112),(R (R Z6784 u80 80) u95 95),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),Z7508,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u1 Z819 1),Z4715,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5629 u120 120),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2518 57),(R Z6892 u95 95),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3522,Z7728,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3801,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,(R (R Z5255 u100 100) u120 120),Z1049,Z1049⟩,⟨Z1908,(R Z5829 u120 120),Z1908,Z1908⟩,⟨(R u20 Z2685 20),(R Z7072 u80 80),(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u65 Z422 65),Z4247,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1210,Z5395,Z1210,Z1210⟩,⟨Z2131,Z6646,Z2131,Z2131⟩,⟨(R u121 Z2955 121),(R Z7305 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z629,Z4515,Z629,Z629⟩,⟨(R u20 Z1405 20),Z5540,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6809 u95 95),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3352,Z7568,Z3352,Z3352⟩⟩,⟨⟨(R u20 Z866 20),Z4956,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1713,(R Z5664 u100 100),Z1713,Z1713⟩,⟨(R Z2584 u58 58),(R Z6923 u95 95),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3589,(R Z7772 u95 95),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37073 ok37073)
