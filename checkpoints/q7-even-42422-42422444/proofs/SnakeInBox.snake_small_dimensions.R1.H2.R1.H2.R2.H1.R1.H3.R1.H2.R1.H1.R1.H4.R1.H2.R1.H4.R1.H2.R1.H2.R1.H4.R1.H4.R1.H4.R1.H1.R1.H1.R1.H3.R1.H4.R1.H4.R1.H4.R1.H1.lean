import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1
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
private def s27770 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026906483658555399) (lf 57349) (lf 57349)) (node (lf 12013838499) (lf 819749698234925100) (lf 12013838499) (lf 12013838499)) (node (lf 12819292319) (lf 6125039683181291503624) (lf 12819292319) (lf 12819292319)) (node (lf 132507192107241) (lf 15570763844) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1663115) (lf 100062001020935) (lf 1663115) (lf 1663115)) (node (lf 1400875) (lf 8412697181293080428596) (lf 1400875) (lf 1400875)) (node (lf 15772377291) (lf 5903624713299868942348) (lf 15772377291) (lf 15772377291)) (lf 17248952513)) (node (node (lf 10134659219) (lf 9329115208) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622125) (lf 1080966172667281466) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610245066955) (lf 6272586621870053474326) (lf 122610245066955) (lf 122610245066955)) (lf 3260715)) (node (node (lf 1946378261) (lf 7084369465202851627036) (lf 1946378261) (lf 1946378261)) (node (lf 9076653869361651826838) (lf 8634103167064992415834) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076843046387410583718) (lf 7305766425083811184672) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375461))) (node (node (node (lf 1204359) (lf 837764092583575563) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 94564443144236) (lf 11611185315) (lf 11611185315)) (node (lf 9445602264933595545776) (lf 7010510420318724866056) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9445818464106941382832) (lf 1044946177512521798) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 385041) (lf 102260353220619) (lf 385041) (lf 385041)) (node (lf 8633913990596238000266) (lf 8043618185729653817398) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302214727) (lf 828755799320117260) (lf 5302214727) (lf 5302214727)) (lf 3260681)) (node (node (lf 10537312403) (lf 125353386082400) (lf 10537312403) (lf 10537312403)) (node (lf 132504104607917) (lf 981890278326222912) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967070879) (lf 7305703369191469744150) (lf 14967070879) (lf 14967070879)) (lf 3359031)) (node (node (lf 846764701413179532) (lf 864776896133988380) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1414162721943142426) (lf 1053967665184194660) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 131407546245291) (lf 7305703377987562766374) (lf 131407546245291) (lf 131407546245291)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 1080958476085461003) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 1035922480349102124) (lf 1368103) (lf 1368103)) (node (lf 55530236715075) (lf 7453277314084833198088) (lf 55530236715075) (lf 55530236715075)) (lf 8121147479)) (node (node (lf 1433735) (lf 105557948629003) (lf 1433735) (lf 1433735)) (node (lf 103915460059277) (lf 1053942375477067830) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712209) (lf 6493974571253223391252) (lf 1712209) (lf 1712209)) (lf 3195157)) (node (node (lf 1237141) (lf 125353654681700) (lf 1237141) (lf 1237141)) (node (lf 12550856883) (lf 126450683002952) (lf 12550856883) (lf 12550856883)) (node (lf 15772475619) (lf 720660607338283034) (lf 15772475619) (lf 15772475619)) (lf 3195205)) (node (node (lf 10671579287) (lf 1026906483659030556) (lf 10671579287) (lf 10671579287)) (node (lf 12685107381) (lf 5903624711100845686792) (lf 12685107381) (lf 12685107381)) (node (lf 15906676909) (lf 1044943976341749798) (lf 15906676909) (lf 15906676909)) (lf 3408249))) (node (node (node (lf 1188959098322862084) (lf 98962489376779) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637815463) (lf 864790089333997620) (lf 15637815463) (lf 15637815463)) (node (lf 1035941177349128326) (lf 8781505937789120135176) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 17249001695)) (node (node (lf 5436219409) (lf 9060401224) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 864793389479493690) (lf 4228243499) (lf 4228243499)) (node (lf 1794259) (lf 101165002424340) (lf 1794259) (lf 1794259)) (lf 3244321)) (node (node (lf 120407194837147) (lf 8633850931400998748188) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163456660) (lf 131949449314376) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 61029808136231) (lf 6125057710773940551712) (lf 61029808136231) (lf 61029808136231)) (lf 3342667)) (node (node (lf 10805829789) (lf 1026906485001322524) (lf 10805829789) (lf 10805829789)) (node (lf 96111964126363120197550110) (lf 828744803935240200) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 132507192090799) (lf 891813893100847152) (lf 132507192090799) (lf 132507192090799)) (lf 774704906874748956)))) (node (node (node (node (lf 548871) (lf 1035913685262712860) (lf 548871) (lf 548871)) (node (lf 15235080355) (lf 8412553061706957799468) (lf 15235080355) (lf 15235080355)) (node (lf 175926223028272) (lf 720650711733633032) (lf 175926223028272) (lf 175926223028272)) (node (lf 141303419363537) (lf 127556637884486) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 9887652990688889487364) (lf 1026920777309929483) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90068884532267569981440010) (lf 981883682867068980) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027415693) (lf 7305586270103599759372) (lf 14027415693) (lf 14027415693)) (lf 3260675)) (node (node (lf 10403111059) (lf 119856096346202) (lf 10403111059) (lf 10403111059)) (node (lf 62125695672337) (lf 8855464078357723643962) (lf 62125695672337) (lf 62125695672337)) (node (lf 122060489244826) (lf 7305631311597431685142) (lf 122060489244826) (lf 122060489244826)) (lf 3440941)) (node (node (lf 88521223397525) (lf 819740900531290140) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526455) (lf 8855491117547673960538) (lf 12953526455) (lf 12953526455)) (node (lf 15638257893) (lf 127554086797344) (lf 15638257893) (lf 15638257893)) (lf 3539301))) (node (node (node (lf 1335443) (lf 94567328710700) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 8412697176895033917484) (lf 125905692565667) (lf 125905692565667)) (node (lf 9445602263833815416992) (lf 7674593206973476683784) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 811059)) (node (node (lf 647199) (lf 102263641866298) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 864791188845625398) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 7305703363693911605260) (lf 7449731143) (lf 7449731143)) (lf 3195149)) (node (node (lf 1220741) (lf 126450683084811) (lf 1220741) (lf 1220741)) (node (lf 16174686353) (lf 981890279936835648) (lf 16174686353) (lf 16174686353)) (node (lf 6510223393) (lf 127555698081814) (lf 6510223393) (lf 6510223393)) (lf 3440955)) (node (node (lf 6375612447) (lf 8633941003393546321948) (lf 6375612447) (lf 6375612447)) (node (lf 103916399648939) (lf 5682227753418909384712) (lf 103916399648939) (lf 103916399648939)) (node (lf 1071986469458690218) (lf 909828290939273254) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3408241))) (node (node (node (lf 11074183301) (lf 819754091852234763) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 819754093060210740) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56629748359235) (lf 855785093397463048) (lf 56629748359235) (lf 56629748359235)) (lf 7986667575)) (node (node (lf 1695919) (lf 105562176749632) (lf 1695919) (lf 1695919)) (node (lf 6936768500368374268044) (lf 8634058111277509328950) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843385361) (lf 7305649324896429572116) (lf 62127843385361) (lf 62127843385361)) (lf 3211543)) (node (node (lf 1319061) (lf 126453166309478) (lf 1319061) (lf 1319061)) (node (lf 12550824083) (lf 119853210615880) (lf 12550824083) (lf 12550824083)) (node (lf 15772442787) (lf 828753601236353050) (lf 15772442787) (lf 15772442787)) (lf 3211591)) (node (node (lf 14966579351) (lf 8486484144393913319452) (lf 14966579351) (lf 14966579351)) (node (lf 12953559213) (lf 666607516205088776) (lf 12953559213) (lf 12953559213)) (node (lf 62129856929871) (lf 101166478819370) (lf 62129856929871) (lf 62129856929871)) (lf 3506553))) (node (node (node (lf 1188989885118226438) (lf 1035926877187244043) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 11879620745) (lf 8412580087702768582708) (lf 11879620745) (lf 11879620745)) (node (lf 44535120437257) (lf 127552476184584) (lf 44535120437257) (lf 44535120437257)) (lf 17248805055)) (node (node (lf 14026940557) (lf 119856096297032) (lf 14026940557) (lf 14026940557)) (node (lf 7449600047) (lf 102261024423994) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 7674701299961603538964) (lf 14698569875) (lf 14698569875)) (lf 3195173)) (node (node (lf 120407194820755) (lf 6862999529118679597084) (lf 120407194820755) (lf 120407194820755)) (node (lf 65424633159703) (lf 125351037239382) (lf 65424633159703) (lf 65424633159703)) (node (lf 128108608643271) (lf 828753601639006240) (lf 128108608643271) (lf 128108608643271)) (lf 3260753)) (node (node (lf 12953329821) (lf 810742495758942252) (lf 12953329821) (lf 12953329821)) (node (lf 106115691405471) (lf 7674521149379438624776) (lf 106115691405471) (lf 106115691405471)) (node (lf 16040943847) (lf 7305766433879904206896) (lf 16040943847) (lf 16040943847)) (lf 819740897712504839)))) (node (node (node (node (lf 286739) (lf 85769960259591) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 8043645201829859950636) (lf 1351717) (lf 1351717)) (node (lf 106115691421881) (lf 1044923083607244808) (lf 106115691421881) (lf 106115691421881)) (node (lf 132507057660081) (lf 130857454469230) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 95118293082253) (lf 1053942375476805643) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 1080962874132398132) (lf 129204227498147) (lf 129204227498147)) (node (lf 13960298636) (lf 7305604284502109274124) (lf 13960298636) (lf 13960298636)) (lf 3350935)) (node (node (lf 14161240211) (lf 1026940571136852058) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 1080966173204283450) (lf 11879702701) (lf 11879702701)) (node (lf 745501) (lf 7674584207470803320854) (lf 745501) (lf 745501)) (lf 3211569)) (node (node (lf 103914386186389) (lf 819740902141902876) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526453) (lf 1053967664244621408) (lf 12953526453) (lf 12953526453)) (node (lf 1925227) (lf 7305658340891777351716) (lf 1925227) (lf 1925227)) (lf 3457383))) (node (node (node (lf 872488965) (lf 981879286095626284) (lf 872488965) (lf 872488965)) (node (lf 15369347237) (lf 981879284820557868) (lf 15369347237) (lf 15369347237)) (node (lf 5033746499) (lf 828755799051681800) (lf 5033746499) (lf 5033746499)) (lf 2023635)) (node (node (lf 1187975) (lf 1035930177937129530) (lf 1187975) (lf 1187975)) (node (lf 1351106279510458380) (lf 100061330079798) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966989007) (lf 7305766414088694906892) (lf 14966989007) (lf 14966989007)) (lf 3326221)) (node (node (lf 12147990677) (lf 8053850123) (lf 12147990677) (lf 12147990677)) (node (lf 3691421747) (lf 8634103152771341254720) (lf 3691421747) (lf 3691421747)) (node (lf 7181475939) (lf 936831191234412566) (lf 7181475939) (lf 7181475939)) (lf 3350935)) (node (node (lf 4228112407) (lf 85768350007324) (lf 4228112407) (lf 4228112407)) (node (lf 105015911211163) (lf 6493884492663606050824) (lf 105015911211163) (lf 105015911211163)) (node (lf 16175177963) (lf 1071957877524906022) (lf 16175177963) (lf 16175177963)) (lf 3539313))) (node (node (node (lf 188423) (lf 98965106786356) (lf 188423) (lf 188423)) (node (lf 15503581351) (lf 8412535051706494795828) (lf 15503581351) (lf 15503581351)) (node (lf 56630687948871) (lf 936849886690279432) (lf 56630687948871) (lf 56630687948871)) (lf 25233924214)) (node (node (lf 2214731789) (lf 1053947873035026443) (lf 2214731789) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 1035927976699232310) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553901350691461298454544) (lf 7305658332095684329492) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3326231)) (node (node (lf 1515681) (lf 6641602571436743295004) (lf 1515681) (lf 1515681)) (node (lf 169328347856916) (lf 119854821228616) (lf 169328347856916) (lf 169328347856916)) (node (lf 195719848542276) (lf 828755800259641370) (lf 195719848542276) (lf 195719848542276)) (lf 3342663)) (node (node (lf 53330676293663) (lf 1026906483659112476) (lf 53330676293663) (lf 53330676293663)) (node (lf 12684992669) (lf 1044916486537379848) (lf 12684992669) (lf 12684992669)) (node (lf 61030076833871) (lf 127555698245674) (lf 61030076833871) (lf 61030076833871)) (lf 3416479))) (node (node (node (lf 1138699) (lf 98965375615028) (lf 1138699) (lf 1138699)) (node (lf 15637881009) (lf 98962489540660) (lf 15637881009) (lf 15637881009)) (node (lf 58829174300739) (lf 1044943974328483848) (lf 58829174300739) (lf 58829174300739)) (lf 16040845503)) (node (node (lf 11879587985) (lf 9328918600) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 102262635151418) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 127553281490964) (lf 52232641372183) (lf 52232641372183)) (lf 3211559)) (node (node (lf 8043492070650799079562) (lf 8043591149838238384156) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015777091751) (lf 126451891093590) (lf 105015777091751) (lf 105015777091751)) (node (lf 135805324288199) (lf 1044926383752790048) (lf 135805324288199) (lf 135805324288199)) (lf 3490135)) (node (node (lf 1335331) (lf 8412526040109193527340) (lf 1335331) (lf 1335331)) (node (lf 12953575599) (lf 5903651732698609958920) (lf 12953575599) (lf 12953575599)) (node (lf 16040911055) (lf 127555160539184) (lf 16040911055) (lf 16040911055)) (lf 837755296490422283)))) (node (node (node (node (lf 1138821) (lf 810742494416699403) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 94563771940908) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557171377) (lf 7305649318299359805448) (lf 106115557171377) (lf 106115557171377)) (node (lf 9445818464107210014928) (lf 127556636950596) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10537246853) (lf 100063611633675) (lf 10537246853) (lf 10537246853)) (node (lf 129205167022243) (lf 8634112153373526245428) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465227) (lf 7305631306099873546252) (lf 5436465227) (lf 5436465227)) (lf 3383707)) (node (node (lf 10182836931262867980292) (lf 119855828107354) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460909) (lf 1053947873035092032) (lf 12953460909) (lf 12953460909)) (node (lf 53332690034775) (lf 7674593214670058078230) (lf 53332690034775) (lf 53332690034775)) (lf 3391797)) (node (node (lf 103914386137229) (lf 8412553052910864777244) (lf 103914386137229) (lf 103914386137229)) (node (lf 34638576050203) (lf 128650914381920) (lf 34638576050203) (lf 34638576050203)) (node (lf 1630363545428901930) (lf 828755801064947750) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3457387))) (node (node (node (lf 1409392645) (lf 94567328907308) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 94566053838892) (lf 99517413499013) (lf 99517413499013)) (node (lf 15235342531) (lf 828759097586614280) (lf 15235342531) (lf 15235342531)) (lf 1728691)) (node (node (lf 1302667) (lf 1080966174210916410) (lf 1302667) (lf 1302667)) (node (lf 103915728511147) (lf 981884780365398070) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040714443) (lf 675621312529612820) (lf 16040714443) (lf 16040714443)) (lf 3260687)) (node (node (lf 10256777031044682629126) (lf 1053967664244621323) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959873587) (lf 1053947873974894656) (lf 3959873587) (lf 3959873587)) (node (lf 15504023779) (lf 1044943975268007958) (lf 15504023779) (lf 15504023779)) (lf 3473729)) (node (node (lf 10805829787) (lf 1080949679992668188) (lf 10805829787) (lf 10805829787)) (node (lf 855787295844155546) (lf 7674476113383164837896) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16175177957) (lf 127554489450534) (lf 16175177957) (lf 16175177957)) (lf 3473779))) (node (node (node (lf 1237127) (lf 981883680853491723) (lf 1237127) (lf 1237127)) (node (lf 11879637157) (lf 8043618184630142189620) (lf 11879637157) (lf 11879637157)) (node (lf 127007486173379) (lf 7305766411889671651336) (lf 127007486173379) (lf 127007486173379)) (lf 2105581)) (node (node (lf 3288473609) (lf 105562176946240) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 8855464076158700388406) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 792714902841458708) (lf 1728595) (lf 1728595)) (lf 3277083)) (node (node (lf 50031738740763) (lf 8043555121041219354652) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163571364) (lf 131948912312392) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1062977070778040484) (lf 127555698114586) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3195211)) (node (node (lf 10625612834976808796176) (lf 85769960816668) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35738356244511) (lf 6051207670890045292552) (lf 35738356244511) (lf 35738356244511)) (node (lf 13503521126143398363182) (lf 7674737340853250474026) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 9060286475))) (node (node (node (lf 614411) (lf 100064618414134) (lf 614411) (lf 614411)) (node (lf 1044931881714614408) (lf 1026919677798563892) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14698537163) (lf 1044949471886704648) (lf 14698537163) (lf 14698537163)) (lf 140753462083774)) (node (node (lf 1812111379) (lf 128651921014856) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 981886981401952314) (lf 16040452263) (lf 16040452263)) (node (lf 12618104419007622332438) (lf 1044943975133790228) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3326247)) (node (node (lf 18143888236565) (lf 8633886960198017777692) (lf 18143888236565) (lf 18143888236565)) (node (lf 7010591510958326464662) (lf 1053962166686449754) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135805726941351) (lf 792721499911225376) (lf 135805726941351) (lf 135805726941351)) (lf 3342687)) (node (node (lf 3422871587) (lf 819749695953223724) (lf 3422871587) (lf 3422871587)) (node (lf 12819325111) (lf 7305604282303086018568) (lf 12819325111) (lf 12819325111)) (node (lf 62129856716849) (lf 1044943977012838448) (lf 62129856716849) (lf 62129856716849)) (lf 981870489734168604))))) (node (node (node (node (node (lf 90117) (lf 1026906486007955484) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 837764093523214380) (lf 15235063971) (lf 15235063971)) (node (lf 7084410014100092207262) (lf 6493974564656153624584) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 141303419363561) (lf 130854232637508) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1155085) (lf 100064618610742) (lf 1155085) (lf 1155085)) (node (lf 58827831877675) (lf 8486484157588052852788) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314800843) (lf 6493920523659648335884) (lf 129207314800843) (lf 129207314800843)) (lf 3162371)) (node (node (lf 10403094675) (lf 9060483158) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446959) (lf 102262635233338) (lf 62126769446959) (lf 62126769446959)) (node (lf 122610245066907) (lf 7305604289999667413014) (lf 122610245066907) (lf 122610245066907)) (lf 3309867)) (node (node (lf 18143888187405) (lf 819740898920677404) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653868811560468630) (lf 8855464095949909688410) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076870068535266164902) (lf 891800691847757856) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391845))) (node (node (node (lf 1335431) (lf 837764098019508268) (lf 1335431) (lf 1335431)) (node (lf 12148056227) (lf 1026915279752052780) (lf 12148056227) (lf 12148056227)) (node (lf 9445602264933595545760) (lf 747672309497905160) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9445818463007429755056) (lf 8781560015069509140550) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 647185) (lf 981886979388424203) (lf 647185) (lf 647185)) (node (lf 8633913991695749628042) (lf 837769592691966006) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989323) (lf 7305676342096147333132) (lf 6375989323) (lf 6375989323)) (lf 3293449)) (node (node (lf 12147925139) (lf 125351037239307) (lf 12147925139) (lf 12147925139)) (node (lf 132503030833297) (lf 8412697187890150195264) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610177917086) (lf 7674638250666331865110) (lf 122610177917086) (lf 122610177917086)) (lf 3522871)) (node (node (lf 2214846491) (lf 8043645193033766928412) (lf 2214846491) (lf 2214846491)) (node (lf 11584834533905444192282) (lf 1053968764695822438) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 131407411962027) (lf 855785095410728998) (lf 131407411962027) (lf 131407411962027)) (lf 3309935))) (node (node (node (lf 9463472261) (lf 94566053412871) (lf 9463472261) (lf 9463472261)) (node (lf 30239724199971) (lf 1053936878858616876) (lf 30239724199971) (lf 30239724199971)) (node (lf 1459205866317692932) (lf 7674638242969750470664) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 8121147447)) (node (node (lf 1695879) (lf 105558888153099) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 100063611895862) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 7305631310497920057364) (lf 53331750412361) (lf 53331750412361)) (lf 3227925)) (node (node (lf 1319063) (lf 1053968763756265483) (lf 1319063) (lf 1319063)) (node (lf 12282388643) (lf 128649974693960) (lf 12282388643) (lf 12282388643)) (node (lf 15504007363) (lf 7305631313796454940698) (lf 15504007363) (lf 15504007363)) (lf 3227973)) (node (node (lf 12819095707) (lf 85769960734748) (lf 12819095707) (lf 12819095707)) (node (lf 12685107373) (lf 6124985639985762959368) (lf 12685107373) (lf 12685107373)) (node (lf 1941677) (lf 8781541983078813581350) (lf 1941677) (lf 1941677)) (lf 3424633))) (node (node (node (lf 9740205138888510980100) (lf 98965375418420) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637880999) (lf 864790090273521716) (lf 15637880999) (lf 15637880999)) (node (lf 44535120453701) (lf 891787497708224520) (lf 44535120453701) (lf 44535120453701)) (lf 17249001663)) (node (node (lf 9731940489) (lf 5771952139) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 864793391090106426) (lf 7449468971) (lf 7449468971)) (node (lf 1728707) (lf 891813891221798932) (lf 1728707) (lf 1728707)) (lf 3277089)) (node (node (lf 102814874558611) (lf 8855211860285916020764) (lf 102814874558611) (lf 102814874558611)) (node (lf 1499191) (lf 119853210615894) (lf 1499191) (lf 1499191)) (node (lf 13208400242012121219142) (lf 738678304382681120) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3178833)) (node (node (lf 106113677910173) (lf 1035913684256079900) (lf 106113677910173) (lf 106113677910173)) (node (lf 11732412989545260630046) (lf 675614715459846152) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16175194343) (lf 936849889374634032) (lf 16175194343) (lf 16175194343)) (lf 774704900767711243)))) (node (node (node (node (lf 155659) (lf 1035913683047514123) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 8633913990591875072044) (lf 12013887651) (lf 12013887651)) (node (lf 175926223028256) (lf 7305631303900850290696) (lf 175926223028256) (lf 175926223028256)) (node (lf 141303419363505) (lf 1071965575314260038) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9887652997286160605194) (lf 1026920779927552054) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 102816082665643) (lf 1026919677798645812) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906463885) (lf 7674521151578461880332) (lf 15906463885) (lf 15906463885)) (lf 3293443)) (node (node (lf 12013723795) (lf 1026940568519524359) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132681342992) (lf 1026922977675739194) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122060489179290) (lf 7674566193072293806102) (lf 122060489179290) (lf 122060489179290)) (lf 3457325)) (node (node (lf 88521223397517) (lf 8412535038512355262492) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526455) (lf 1053962167626055770) (lf 12953526455) (lf 12953526455)) (node (lf 16175145191) (lf 1071944679626932256) (lf 16175145191) (lf 16175145191)) (lf 3359079))) (node (node (node (lf 1597587) (lf 94563771711499) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 8486484153190006341676) (lf 125906229436579) (lf 125906229436579)) (node (lf 1597507) (lf 8191102041038283653128) (lf 1597507) (lf 1597507)) (lf 679987)) (node (node (lf 647215) (lf 102263910301754) (lf 647215) (lf 647215)) (node (lf 24741897609229) (lf 8043645207327418089526) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 891813890684928012) (lf 7449862223) (lf 7449862223)) (lf 3244301)) (node (node (lf 1482901) (lf 128649974775819) (lf 1482901) (lf 1482901)) (node (lf 132504104607889) (lf 1026926274868412480) (lf 132504104607889) (lf 132504104607889)) (node (lf 1585320401457250336) (lf 855766397136388118) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3473723)) (node (node (lf 2080595991) (lf 864776898415689756) (lf 2080595991) (lf 2080595991)) (node (lf 103916399583387) (lf 5903588682303826657288) (lf 103916399583387) (lf 103916399583387)) (node (lf 1071986469458493610) (lf 936849888703545382) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3441009))) (node (node (node (lf 738671712145571973) (lf 837768495797583924) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 11745419427) (lf 819754093999734836) (lf 11745419427) (lf 11745419427)) (node (lf 47834058006599) (lf 101164197117960) (lf 47834058006599) (lf 47834058006599)) (lf 2023655)) (node (node (lf 7600842271574581133446) (lf 105559559241739) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709976289488486564) (lf 8855419040162426601526) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632502259728) (lf 7674584206371291693076) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3227927)) (node (node (lf 1220745) (lf 1080992560946429963) (lf 1220745) (lf 1220745)) (node (lf 6863008549520194945170) (lf 1026940568519524424) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8634112179769926238370) (lf 747682205102555162) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227975)) (node (node (lf 14966841503) (lf 8634058096983858167836) (lf 14966841503) (lf 14966841503)) (node (lf 12953559197) (lf 7305577260705321746440) (lf 12953559197) (lf 12953559197)) (node (lf 62129856929839) (lf 891813892698193962) (lf 62129856929839) (lf 62129856929839)) (lf 3539321))) (node (node (node (lf 9731907717) (lf 1053941275965161483) (lf 9731907717) (lf 9731907717)) (node (lf 15637815461) (lf 864790092555223092) (lf 15637815461) (lf 15637815461)) (node (lf 1477220814650114056) (lf 7453376393276635529224) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 16577847519)) (node (node (lf 10805715081) (lf 6443040775) (lf 10805715081) (lf 10805715081)) (node (lf 11879702699) (lf 1080966172667084858) (lf 11879702699) (lf 11879702699)) (node (lf 1728661) (lf 891794094777991188) (lf 1728661) (lf 1728661)) (lf 3227941)) (node (node (lf 120409073901723) (lf 7084360458003596869660) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437512784544503578662) (lf 128649974775894) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 128108608643239) (lf 747685503637438496) (lf 128108608643239) (lf 128108608643239)) (lf 3293521)) (node (node (lf 106113677893777) (lf 810742496698466348) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575611) (lf 8191029983444245594120) (lf 12953575611) (lf 12953575611)) (node (lf 131407411994831) (lf 891809487940780080) (lf 131407411994831) (lf 131407411994831)) (lf 819740897712504843)))) (node (node (node (node (lf 548883) (lf 85770967646236) (lf 548883) (lf 548883)) (node (lf 29140078338083) (lf 864785692898099244) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115691421857) (lf 8781370829800298774536) (lf 106115691421857) (lf 106115691421857)) (node (lf 141303419314385) (lf 7453376422963449479230) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10537279629) (lf 1080963975187660854) (lf 10537279629) (lf 10537279629)) (node (lf 129205167038635) (lf 98964100350004) (lf 129205167038635) (lf 129205167038635)) (node (lf 129756332376204) (lf 6125039685380314759180) (lf 129756332376204) (lf 129756332376204)) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 1035947767908483083) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 105558888218688) (lf 132503030849709) (lf 132503030849709)) (node (lf 794653) (lf 828753600967917590) (lf 794653) (lf 794653)) (lf 3260721)) (node (node (lf 103914386186381) (lf 837755297430192156) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515701) (lf 1080989262411497568) (lf 1515701) (lf 1515701)) (node (lf 61030076604459) (lf 7305703376888051138596) (lf 61030076604459) (lf 61030076604459)) (lf 3359083))) (node (node (node (lf 1409359877) (lf 94564442800135) (lf 1409359877) (lf 1409359877)) (node (lf 12148056197) (lf 1026915279752134700) (lf 12148056197) (lf 12148056197)) (node (lf 97322144410151951708749891) (lf 765686708007419912) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 2023603)) (node (node (lf 1302673) (lf 1035930175722176523) (lf 1302673) (lf 1302673)) (node (lf 1351104630041640972) (lf 100062001168438) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040730831) (lf 127552744620044) (lf 16040730831) (lf 16040730831)) (lf 3162383)) (node (node (lf 12147925125) (lf 9329115232) (lf 12147925125) (lf 12147925125)) (node (lf 3959857203) (lf 8855464081656258527296) (lf 3959857203) (lf 3959857203)) (node (lf 6778806339) (lf 127553415708694) (lf 6778806339) (lf 6778806339)) (lf 3375425)) (node (node (lf 6375596055) (lf 1026906483658915868) (lf 6375596055) (lf 6375596055)) (node (lf 102816351084699) (lf 828739306377019400) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906726117) (lf 891803990382641190) (lf 15906726117) (lf 15906726117)) (lf 3359091))) (node (node (node (lf 319495) (lf 98960878764043) (lf 319495) (lf 319495)) (node (lf 15503646887) (lf 819754096281436212) (lf 15503646887) (lf 15503646887)) (node (lf 98530627489893313900199942) (lf 127555697967112) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 25233924214)) (node (node (lf 3288473613) (lf 1053947875249963072) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 1053942375477149750) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174948559) (lf 7674593213570546450452) (lf 16174948559) (lf 16174948559)) (lf 3162395)) (node (node (lf 828750302433935496) (lf 6715389547731715719196) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1387137825643986964) (lf 125351037239368) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 195719848542244) (lf 7305676349792728727578) (lf 195719848542244) (lf 195719848542244)) (lf 3457353)) (node (node (lf 35736342732817) (lf 1035913683048071196) (lf 35736342732817) (lf 35736342732817)) (node (lf 7084401006900703232156) (lf 8781316786604770230280) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 61030076833839) (lf 7305766430581369323562) (lf 61030076833839) (lf 61030076833839)) (lf 3383707))) (node (node (node (lf 106507) (lf 837769595309211702) (lf 106507) (lf 106507)) (node (lf 15637815433) (lf 1053941275965325364) (lf 15637815433) (lf 15637815433)) (node (lf 12175256455500754599946) (lf 1044946173351772168) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 140753999085790)) (node (node (lf 14027071633) (lf 125353386082376) (lf 14027071633) (lf 14027071633)) (node (lf 12819226795) (lf 981886979791339578) (lf 12819226795) (lf 12819226795)) (node (lf 65427317907479) (lf 1071938082557165588) (lf 65427317907479) (lf 65427317907479)) (lf 3227943)) (node (node (lf 8043618172539944263818) (lf 810733701276532764) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015777091735) (lf 128650914381910) (lf 105015777091735) (lf 105015777091735)) (node (lf 128108608413863) (lf 828755800662294560) (lf 128108608413863) (lf 128108608413863)) (lf 3178845)) (node (node (lf 2617548835) (lf 810742498980167724) (lf 2617548835) (lf 2617548835)) (node (lf 12953575583) (lf 6272586614173472079880) (lf 12953575583) (lf 12953575583)) (node (lf 16040911023) (lf 1071953475719954480) (lf 16040911023) (lf 16040911023)) (lf 864776894657298443)))) (node (node (node (node (lf 1204357) (lf 819749699241558060) (lf 1204357) (lf 1204357)) (node (lf 55528894275589) (lf 981879282807144492) (lf 55528894275589) (lf 55528894275589)) (node (lf 141300197695665) (lf 1044925282630533128) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445818464107210014896) (lf 127556905418820) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 11610988677) (lf 864793387331960843) (lf 11610988677) (lf 11610988677)) (node (lf 6862972516324592599178) (lf 1035926878395613236) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 828753600296828940) (lf 5436465223) (lf 5436465223)) (lf 3178761)) (node (node (lf 1243008891726479364) (lf 119854821228555) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11879686289) (lf 105559559422016) (lf 11879686289) (lf 11879686289)) (node (lf 52232909938767) (lf 765694404588814358) (lf 52232909938767) (lf 52232909938767)) (lf 3424565)) (node (node (lf 846764701413228692) (lf 8633913981795782049820) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1414164371814629418) (lf 131949449314400) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1630361895557480490) (lf 7305676356389798494246) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3539307))) (node (node (node (lf 2483134469) (lf 1026915279751708683) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565637) (lf 8486529189186280128556) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161633475) (lf 7010555456314998652936) (lf 14161633475) (lf 14161633475)) (lf 135255098540210)) (node (node (lf 1433739) (lf 1080966172666970123) (lf 1433739) (lf 1433739)) (node (lf 97318390292621) (lf 100062001283126) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 7305586274501646270484) (lf 14966972615) (lf 14966972615)) (lf 3293455)) (node (node (lf 12282159251) (lf 1080989262411497483) (lf 12282159251) (lf 12282159251)) (node (lf 12282405043) (lf 1080969471739166784) (lf 12282405043) (lf 12282405043)) (node (lf 15772459235) (lf 1044949472826228758) (lf 15772459235) (lf 15772459235)) (lf 3522881)) (node (node (lf 10805829783) (lf 85769960620060) (lf 10805829783) (lf 10805829783)) (node (lf 846779546229620890) (lf 1044912088490803208) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1974509) (lf 1071947978161815590) (lf 1974509) (lf 1974509)) (lf 3506547))) (node (node (node (lf 1368199) (lf 981883684142137396) (lf 1368199) (lf 1368199)) (node (lf 12416508069) (lf 837768493180338228) (lf 12416508069) (lf 12416508069)) (node (lf 113263053914246) (lf 7453340364479616499720) (lf 113263053914246) (lf 113263053914246)) (lf 2105533)) (node (node (lf 5435957257) (lf 105561169854475) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 1026920778652483638) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 7305703368091958116372) (lf 6107619411) (lf 6107619411)) (lf 3490079)) (node (node (lf 85231410240267290920763402) (lf 774704904257503260) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 846777897163571348) (lf 8053850184) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 129757741858980) (lf 891797393312874522) (lf 129757741858980) (lf 129757741858980)) (lf 3244363)) (node (node (lf 10625756950164884652048) (lf 8486529180390187106332) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 35738356211759) (lf 6124994647185017716744) (lf 35738356211759) (lf 35738356211759)) (node (lf 132507192090855) (lf 1044943976610185258) (lf 132507192090855) (lf 132507192090855)) (lf 9060483083))) (node (node (node (lf 1155211) (lf 100064618528822) (lf 1155211) (lf 1155211)) (node (lf 1044936279761125512) (lf 1053941275965440052) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15772278987) (lf 8781587002582412951560) (lf 15772278987) (lf 15772278987)) (lf 135255903944894)) (node (node (lf 3422724115) (lf 131950455947336) (lf 3422724115) (lf 3422724115)) (node (lf 16040583343) (lf 1026922976333529146) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 8781541973183208931348) (lf 1794139) (lf 1794139)) (lf 3162411)) (node (node (lf 18143888236557) (lf 8855247889082935050268) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361651925158) (lf 1080983764853325914) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076870068535266394310) (lf 7305703374689027883040) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490145)) (node (node (lf 6644097059) (lf 8043600165833586163756) (lf 6644097059) (lf 6644097059)) (node (lf 12819325103) (lf 7453178234893030866952) (lf 12819325103) (lf 12819325103)) (node (lf 202317723713616) (lf 127556101013566) (lf 202317723713616) (lf 202317723713616)) (lf 981870490002604060))))) (node (node (node (node (node (lf 155653) (lf 1026906483658555403) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 8043618180232095678508) (lf 11476983971) (lf 11476983971)) (node (lf 1581121) (lf 828750301493461000) (lf 1581121) (lf 1581121)) (node (lf 132507192074449) (lf 909835988728627270) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 80999653353768227677749252) (lf 100064887046198) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 8634058110177997701172) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314768067) (lf 666609715228344332) (lf 129207314768067) (lf 129207314768067)) (lf 3195139)) (node (node (lf 12013707411) (lf 126450683002891) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605713) (lf 8486529196882861523002) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610245001371) (lf 7674539171474529533974) (lf 122610245001371) (lf 122610245001371)) (lf 3375405)) (node (node (lf 2214830101) (lf 819740899860201500) (lf 2214830101) (lf 2214830101)) (node (lf 106115288719541) (lf 1026940569861783642) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076870067985174806694) (lf 909815090625675296) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424613))) (node (node (node (lf 1335435) (lf 864785690750451723) (lf 1335435) (lf 1335435)) (node (lf 15369281699) (lf 94566053756972) (lf 15369281699) (lf 15369281699)) (node (lf 9445602264933595480224) (lf 7305658325498614562824) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 974947) (lf 1044949476047454278) (lf 974947) (lf 974947))) (node (node (lf 385031) (lf 981886982677020730) (lf 385031) (lf 385031)) (node (lf 1417261) (lf 8412553067204515938358) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 1044928581433901068) (lf 7449731147) (lf 7449731147)) (lf 3326217)) (node (node (lf 12147990677) (lf 125353654517856) (lf 12147990677) (lf 12147990677)) (node (lf 12953460881) (lf 8634058116775067467840) (lf 12953460881) (lf 12953460881)) (node (lf 6510338081) (lf 101165136642070) (lf 6510338081) (lf 6510338081)) (lf 3359035)) (node (node (lf 2214846487) (lf 864776896805077020) (lf 2214846487) (lf 2214846487)) (node (lf 105016045559979) (lf 1080990362460094566) (lf 105016045559979) (lf 105016045559979)) (node (lf 131407411765419) (lf 101166210383910) (lf 131407411765419) (lf 131407411765419)) (lf 3342703))) (node (node (node (lf 10000375941) (lf 94566053412875) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 1080958476622889004) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953940559313576148996) (lf 1044931879700398088) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7986798679)) (node (node (lf 1433759) (lf 105562445103168) (lf 1433759) (lf 1433759)) (node (lf 103915728511117) (lf 981884780768084022) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843434569) (lf 7674566191972782178324) (lf 62127843434569) (lf 62127843434569)) (lf 3277077)) (node (node (lf 1237129) (lf 1080990361923141643) (lf 1237129) (lf 1237129)) (node (lf 12282388627) (lf 131948912230472) (lf 12282388627) (lf 12282388627)) (node (lf 15504007331) (lf 7305649328194964455450) (lf 15504007331) (lf 15504007331)) (lf 3342661)) (node (node (lf 14966579355) (lf 981870487116922908) (lf 14966579355) (lf 14966579355)) (node (lf 12685107357) (lf 6493920521460625080328) (lf 12685107357) (lf 12685107357)) (node (lf 1957999) (lf 7305703380186586021930) (lf 1957999) (lf 1957999)) (lf 3449251))) (node (node (node (lf 9740205138888510980100) (lf 1026919677798285323) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637733513) (lf 8043645206227906461748) (lf 15637733513) (lf 15637733513)) (node (lf 40136939708425) (lf 936823494653018120) (lf 40136939708425) (lf 40136939708425)) (lf 17248936159)) (node (node (lf 10805715085) (lf 9328836680) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 102260353335354) (lf 4228243495) (lf 4228243495)) (node (lf 1728659) (lf 936849887495585812) (lf 1728659) (lf 1728659)) (lf 3326241)) (node (node (lf 120407060603027) (lf 774704905868115996) (lf 120407060603027) (lf 120407060603027)) (node (lf 30239992635415) (lf 1026940568519524438) (lf 30239992635415) (lf 30239992635415)) (node (lf 13208400242012121219110) (lf 7305649331493499338784) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3211601)) (node (node (lf 12953329823) (lf 1053928082765594652) (lf 12953329823) (lf 12953329823)) (node (lf 106115691405495) (lf 7305586267904576503816) (lf 106115691405495) (lf 106115691405495)) (node (lf 16175194319) (lf 999900284157935664) (lf 16175194319) (lf 16175194319)) (lf 810733703893778460)))) (node (node (node (node (lf 286731) (lf 1053928083772227612) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 837764096744439852) (lf 15235113123) (lf 15235113123)) (node (lf 1441187619047604256) (lf 7453205256490795139080) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 132507191877809) (lf 127557308973136) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 86321394720901) (lf 1035927978913873974) (lf 86321394720901) (lf 86321394720901)) (node (lf 129204361732267) (lf 1035926877187604532) (lf 129204361732267) (lf 129204361732267)) (node (lf 15906513037) (lf 6272586616372495335436) (lf 15906513037) (lf 15906513037)) (lf 3318163)) (node (node (lf 14161207443) (lf 1026940570868416602) (lf 14161207443) (lf 14161207443)) (node (lf 11216124826914795126800) (lf 1035930176930496570) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 120410617757850) (lf 738672806824542230) (lf 120410617757850) (lf 120410617757850)) (lf 3522861)) (node (node (lf 103914654638235) (lf 8486322014807327686684) (lf 103914654638235) (lf 103914654638235)) (node (lf 1515703) (lf 1080983765390327898) (lf 1515703) (lf 1515703)) (node (lf 16175145189) (lf 1044943975939096608) (lf 16175145189) (lf 16175145189)) (lf 3408231))) (node (node (node (lf 1597603) (lf 981879285827190828) (lf 1597603) (lf 1597603)) (node (lf 12148121765) (lf 8634058105779951190060) (lf 12148121765) (lf 12148121765)) (node (lf 4765294659) (lf 1044926382142177288) (lf 4765294659) (lf 4765294659)) (lf 1666396739890462770)) (node (node (lf 81605370723245044590002182) (lf 1026922978682372154) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 864791190456238134) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 936849886958714892) (lf 14027448523) (lf 14027448523)) (lf 3260685)) (node (node (lf 99516339626117) (lf 131950455947360) (lf 99516339626117) (lf 99516339626117)) (node (lf 8855301943827497320592) (lf 1053947873035288640) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1859683) (lf 7305766419586253045782) (lf 1859683) (lf 1859683)) (lf 3522875)) (node (node (lf 4228112411) (lf 85767678918684) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276715) (lf 6124949611188743929864) (lf 105015911276715) (lf 105015911276715)) (node (lf 1062978719843958954) (lf 999900283486847014) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3457393))) (node (node (node (lf 1105927) (lf 837768490630152203) (lf 1105927) (lf 1105927)) (node (lf 12282290339) (lf 8043600170231632674868) (lf 12282290339) (lf 12282290339)) (node (lf 56630687899719) (lf 891813890416492552) (lf 56630687899719) (lf 56630687899719)) (lf 2023607)) (node (node (lf 1187857) (lf 1026926274868150283) (lf 1187857) (lf 1187857)) (node (lf 8707655931444491223180) (lf 981884782378696758) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716465226540187664) (lf 828753600833699860) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3277079)) (node (node (lf 1515669) (lf 128650914381835) (lf 1515669) (lf 1515669)) (node (lf 1482805) (lf 1035947767908483144) (lf 1482805) (lf 1482805)) (node (lf 1876069) (lf 7305658335394219212826) (lf 1876069) (lf 1876069)) (lf 3260743)) (node (node (lf 1318945) (lf 8855419025868775440412) (lf 1318945) (lf 1318945)) (node (lf 12685058221) (lf 7674512142180183867400) (lf 12685058221) (lf 12685058221)) (node (lf 62129856897103) (lf 936849888971980842) (lf 62129856897103) (lf 62129856897103)) (lf 3187075))) (node (node (node (lf 1122437) (lf 1080962874132037643) (lf 1122437) (lf 1122437)) (node (lf 15637880997) (lf 98961818452020) (lf 15637880997) (lf 15637880997)) (node (lf 1477224663142154248) (lf 7674737322161552801800) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 16577847487)) (node (node (lf 11879456905) (lf 9060483144) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 102261024538682) (lf 12819243183) (lf 12819243183)) (node (lf 1720468) (lf 909808493555908628) (lf 1720468) (lf 1720468)) (lf 3326245)) (node (node (lf 120409073868947) (lf 810733699665920028) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437512784544503578646) (lf 8053850198) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 131407277777095) (lf 7305658338692754096160) (lf 131407277777095) (lf 131407277777095)) (lf 3342673)) (node (node (lf 12953329809) (lf 8043591158634331406380) (lf 12953329809) (lf 12953329809)) (node (lf 106115691372703) (lf 1044917586049024008) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040943823) (lf 909823886718697520) (lf 16040943823) (lf 16040943823)) (lf 819740903416971292)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85769960259595) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 8633941012189639344172) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691323553) (lf 6493992579054663139336) (lf 106115691323553) (lf 106115691323553)) (node (lf 132506789224625) (lf 7674737351848366751806) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11611021453) (lf 1080963973643681803) (lf 11611021453) (lf 11611021453)) (node (lf 102816082649251) (lf 8634103146174271488052) (lf 102816082649251) (lf 102816082649251)) (node (lf 15839346828) (lf 828750301761896460) (lf 15839346828) (lf 15839346828)) (lf 3482023)) (node (node (lf 1220629) (lf 1053962168632688730) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 981890277923422272) (lf 12953460911) (lf 12953460911)) (node (lf 191321466421276) (lf 747680006079299606) (lf 191321466421276) (lf 191321466421276)) (lf 3309873)) (node (node (lf 88521223348365) (lf 8043618171436002656284) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581241) (lf 125352379449440) (lf 1581241) (lf 1581241)) (node (lf 1630363545429098570) (lf 127555698196516) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391851))) (node (node (node (lf 2483101701) (lf 94567060471852) (lf 2483101701) (lf 2483101701)) (node (lf 15369412773) (lf 1035922479141093420) (lf 15369412773) (lf 15369412773)) (node (lf 13624729795) (lf 7305676339897124077576) (lf 13624729795) (lf 13624729795)) (lf 1859795)) (node (node (lf 1433745) (lf 1053944576446644282) (lf 1433745) (lf 1433745)) (node (lf 1351106279510409228) (lf 1026920777310076982) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13893198023) (lf 7674737324360576057356) (lf 13893198023) (lf 13893198023)) (lf 3211535)) (node (node (lf 47832447049751) (lf 1035953265466703883) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187619) (lf 1035933475465379904) (lf 3557187619) (lf 3557187619)) (node (lf 7181492323) (lf 1071939182068793366) (lf 7181492323) (lf 7181492323)) (lf 3408193)) (node (node (lf 6375858207) (lf 1035913683047874588) (lf 6375858207) (lf 6375858207)) (node (lf 855787295844221098) (lf 630578719186059272) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1941739) (lf 909818389160558630) (lf 1941739) (lf 1941739)) (lf 3391859))) (node (node (node (lf 581639) (lf 98965375221812) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 837768491569725492) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217785703672605851654) (lf 1071957875511640072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 25233924214)) (node (node (lf 5435957261) (lf 1080969471201902603) (lf 5435957261) (lf 5435957261)) (node (lf 1433647) (lf 100063611977782) (lf 1433647) (lf 1433647)) (node (lf 16174948497) (lf 8781397857995132813332) (lf 16174948497) (lf 16174948497)) (lf 3195163)) (node (node (lf 1269787) (lf 6862963500321660567580) (lf 1269787) (lf 1269787)) (node (lf 169328347742228) (lf 126450683084872) (lf 169328347742228) (lf 169328347742228)) (node (lf 128108474425509) (lf 7453250302382673575962) (lf 128108474425509) (lf 128108474425509)) (lf 3490121)) (node (node (lf 53330676293661) (lf 1053928081825988636) (lf 53330676293661) (lf 53330676293661)) (node (lf 1564735) (lf 5682272789415183171592) (lf 1564735) (lf 1564735)) (node (lf 110620845065368920025317422) (lf 127554757885994) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 98965106622475))) (node (node (node (lf 221195) (lf 837769590141796363) (lf 221195) (lf 221195)) (node (lf 828759099600830600) (lf 1080962874132201524) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12175328513094792527882) (lf 8781559980984648679432) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 140753999085758)) (node (node (lf 14027202705) (lf 125353654517832) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 8412697184591615311930) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856248672326) (lf 7453376399873705295892) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3260711)) (node (node (lf 8043618172539877081226) (lf 8412526031313100505116) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 135802505339063) (lf 1026940568519573594) (lf 135802505339063) (lf 135802505339063)) (node (lf 131407143526567) (lf 7305676353091263610912) (lf 131407143526567) (lf 131407143526567)) (lf 3342685)) (node (node (lf 2885984291) (lf 6863008545114027376684) (lf 2885984291) (lf 2885984291)) (node (lf 105015911309487) (lf 828747002958528520) (lf 105015911309487) (lf 105015911309487)) (node (lf 8855513644349823500462) (lf 7453376415266868084784) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 85770967253020)))) (node (node (node (node (lf 1335429) (lf 819749693805658123) (lf 1335429) (lf 1335429)) (node (lf 10773132750418740527108) (lf 94564443029548) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 141300197630113) (lf 6494001586253917896712) (lf 141300197630113) (lf 141300197630113)) (node (lf 8892402629997261095088) (lf 127557308121156) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11611119757) (lf 102263641669690) (lf 11611119757) (lf 11611119757)) (node (lf 8633859947400709554314) (lf 1053941276905127988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6376005711) (lf 747674508521160716) (lf 6376005711) (lf 6376005711)) (lf 3211529)) (node (node (lf 1243022085866012676) (lf 119856096542810) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 16174686381) (lf 1026926274868330560) (lf 16174686381) (lf 16174686381)) (node (lf 12913153249393756454942) (lf 7305676347593705472022) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3473717)) (node (node (lf 846764701413228684) (lf 837755300651417628) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1414164371814629402) (lf 1035953266674679908) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 13355938164155175485482) (lf 828759099599880230) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3162479))) (node (node (node (lf 4630618117) (lf 1035922479140667403) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436549) (lf 8634103141776224976940) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235375299) (lf 792708305771692040) (lf 15235375299) (lf 15235375299)) (lf 2023543)) (node (node (lf 1695883) (lf 102262634921995) (lf 1695883) (lf 1695883)) (node (lf 103915460059301) (lf 1026920777310191670) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714439) (lf 7674521155976508391444) (lf 16040714439) (lf 16040714439)) (lf 3326223)) (node (node (lf 12282224791) (lf 125353386246244) (lf 12282224791) (lf 12282224791)) (node (lf 12550840499) (lf 6443155528) (lf 12550840499) (lf 12550840499)) (node (lf 15369789635) (lf 6272613645666841002010) (lf 15369789635) (lf 15369789635)) (lf 3547567)) (node (node (lf 12819112095) (lf 981870486714236956) (lf 12819112095) (lf 12819112095)) (node (lf 855786745484361882) (lf 8781280757807751200776) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16175177901) (lf 7453376409769309945894) (lf 16175177901) (lf 16175177901)) (lf 3252619))) (node (node (node (lf 1630343) (lf 98962489376775) (lf 1630343) (lf 1630343)) (node (lf 15637733541) (lf 8412553066105004310580) (lf 15637733541) (lf 15637733541)) (node (lf 126457193447558) (lf 7674701293364533772296) (lf 126457193447558) (lf 126457193447558)) (lf 1941693)) (node (node (lf 3288604689) (lf 105562445381696) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 1035927977907241014) (lf 7449485359) (lf 7449485359)) (node (lf 5839151171) (lf 7674638249566820237332) (lf 5839151171) (lf 5839151171)) (lf 3178785)) (node (node (lf 85232590831888008332066826) (lf 8412490002516081475612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 828761849185206420) (lf 1080990361923141704) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 129757943210148) (lf 7453376403172240179226) (lf 129757943210148) (lf 129757943210148)) (lf 3260747)) (node (node (lf 87046201075363972919820304) (lf 8634103132980131954716) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356211743) (lf 6272568599774962565128) (lf 35738356211743) (lf 35738356211743)) (node (lf 16175194347) (lf 8781541985277836836906) (lf 16175194347) (lf 16175194347)) (lf 126452897726475))) (node (node (node (lf 1269899) (lf 981884783385329718) (lf 1269899) (lf 1269899)) (node (lf 1044936280432230536) (lf 98964100268084) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14698504387) (lf 1071984263790706696) (lf 14698504387) (lf 14698504387)) (lf 2105585)) (node (node (lf 1812127763) (lf 131950724382792) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 1035930175722487866) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586635) (lf 8191291198819703324692) (lf 6107586635) (lf 6107586635)) (lf 3195179)) (node (node (lf 2214830107) (lf 810733702887145500) (lf 2214830107) (lf 2214830107)) (node (lf 9076653869361651925142) (lf 119854821277786) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076870068535266394278) (lf 101165807730720) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3514795)) (node (node (lf 11208532131) (lf 819749696624312364) (lf 11208532131) (lf 11208532131)) (node (lf 12819325087) (lf 7674539163777948139528) (lf 12819325087) (lf 12819325087)) (node (lf 202317723713584) (lf 108863999754308) (lf 202317723713584) (lf 202317723713584)) (lf 85770967449628))))) (node (node (node (node (node (lf 286725) (lf 1026906486276390940) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 837764095133827116) (lf 12013854883) (lf 12013854883)) (node (lf 35738356162593) (lf 7010483398720960593928) (lf 35738356162593) (lf 35738356162593)) (node (lf 132507192074417) (lf 936857586492899398) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9887580933094851559428) (lf 1026920779659116598) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 90068884478223274941366282) (lf 8855419039062914973748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 7305577262904345001996) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3227907)) (node (node (lf 14161191059) (lf 119853210615815) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446957) (lf 8634103149472806371386) (lf 62126769446957) (lf 62126769446957)) (node (lf 122060489244874) (lf 720658408315027478) (lf 122060489244874) (lf 122060489244874)) (lf 3391789)) (node (node (lf 2214830093) (lf 8043600157037493141532) (lf 2214830093) (lf 2214830093)) (node (lf 12416639157) (lf 1035947769116541018) (lf 12416639157) (lf 12416639157)) (node (lf 132506789404901) (lf 936836688792551456) (lf 132506789404901) (lf 132506789404901)) (lf 3457381))) (node (node (node (lf 1597579) (lf 94567060275244) (lf 1597579) (lf 1597579)) (node (lf 99517413499043) (lf 981879283209945132) (lf 99517413499043) (lf 99517413499043)) (node (lf 9445602264933327044768) (lf 7453232278088559411208) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 974899) (lf 1071984267951456326) (lf 974899) (lf 974899))) (node (node (lf 385055) (lf 102261024309255) (lf 385055) (lf 385055)) (node (lf 26941055131685) (lf 837769594302578742) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 792710504794947596) (lf 6375989319) (lf 6375989319)) (lf 3178765)) (node (node (lf 1286293) (lf 126452897726560) (lf 1286293) (lf 1286293)) (node (lf 16174817457) (lf 8855419045659984740416) (lf 16174817457) (lf 16174817457)) (node (lf 53332689952801) (lf 891813891356016662) (lf 53332689952801) (lf 53332689952801)) (lf 3391803)) (node (node (lf 4228128799) (lf 8412580074508629049372) (lf 4228128799) (lf 4228128799)) (node (lf 105016045559963) (lf 5534653800828964536328) (lf 105016045559963) (lf 105016045559963)) (node (lf 1071986469458690250) (lf 891813892429758502) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3375473))) (node (node (node (lf 11074117765) (lf 94567329103916) (lf 11074117765) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 7084369478396991160372) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47833655337027) (lf 8781442887394336833544) (lf 47833655337027) (lf 47833655337027)) (lf 7986798647)) (node (node (lf 1695903) (lf 981890281211904064) (lf 1695903) (lf 1695903)) (node (lf 103915460010125) (lf 8412697182392592056374) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192777) (lf 738671707312914452) (lf 62128917192777) (lf 62128917192777)) (lf 3162391)) (node (node (lf 1515671) (lf 126451891093515) (lf 1515671) (lf 1515671)) (node (lf 12550824099) (lf 8053768264) (lf 12550824099) (lf 12550824099)) (node (lf 15772442819) (lf 6272640667264605274138) (lf 15772442819) (lf 15772442819)) (lf 3162439)) (node (node (lf 12819095703) (lf 8412697168098940895260) (lf 12819095703) (lf 12819095703)) (node (lf 12953559221) (lf 828743704423596040) (lf 12953559221) (lf 12953559221)) (node (lf 62129856929895) (lf 1044931881982099498) (lf 62129856929895) (lf 62129856929895)) (lf 3473785))) (node (node (node (lf 1188989884648439812) (lf 1026919680415924276) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12416589989) (lf 864790090944610356) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453641) (lf 999873890375729160) (lf 44535120453641) (lf 44535120453641)) (lf 17248936127)) (node (node (lf 11879456909) (lf 119855827861576) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 981886979388538938) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 1071957876316946452) (lf 14698569923) (lf 14698569923)) (lf 3178789)) (node (node (lf 120409073885339) (lf 6715425576528734748700) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307581975) (lf 119854821228630) (lf 34638307581975) (lf 34638307581975)) (node (lf 13208400238163494748198) (lf 6494001599448057430048) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3244369)) (node (node (lf 10805813393) (lf 1080949680529866780) (lf 10805813393) (lf 10805813393)) (node (lf 106115691405487) (lf 7453160220494521352200) (lf 106115691405487) (lf 106115691405487)) (node (lf 16175194287) (lf 127555698294832) (lf 16175194287) (lf 16175194287)) (lf 810733698323546123)))) (node (node (node (node (lf 548875) (lf 1053928081825431563) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 864785692227010604) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926222913568) (lf 7674566185375712411656) (lf 175926222913568) (lf 175926222913568)) (node (lf 132507057856721) (lf 1071971072872398928) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9731940485) (lf 1053942377423388726) (lf 9731940485) (lf 9731940485)) (node (lf 102815948431523) (lf 1053941275965521972) (lf 102815948431523) (lf 102815948431523)) (node (lf 15839396042) (lf 828747003226963980) (lf 15839396042) (lf 15839396042)) (lf 3326211)) (node (node (lf 12013756563) (lf 1026940568519524363) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333678096) (lf 8855491099955487916090) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 794715) (lf 7305649325995941199894) (lf 794715) (lf 794715)) (lf 3178801)) (node (node (lf 86322065875085) (lf 8633895967397272535068) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526453) (lf 1035953265466703968) (lf 12953526453) (lf 12953526453)) (node (lf 131957033582820) (lf 828753601907441700) (lf 131957033582820) (lf 131957033582820)) (lf 3424615))) (node (node (node (lf 7158066364012550996100) (lf 981879282806915083) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 8855419034664868462636) (lf 11611185285) (lf 11611185285)) (node (lf 5033730115) (lf 8781397851398063046664) (lf 5033730115) (lf 5033730115)) (lf 2023651)) (node (node (lf 1187979) (lf 1026922976333217803) (lf 1187979) (lf 1187979)) (node (lf 1351106279510458404) (lf 8412580088802280210486) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448519) (lf 127555697999884) (lf 14027448519) (lf 14027448519)) (lf 3293453)) (node (node (lf 10537312389) (lf 9060679776) (lf 10537312389) (lf 10537312389)) (node (lf 1466419) (lf 105561170116672) (lf 1466419) (lf 1466419)) (node (lf 6913040483) (lf 891795194289618966) (lf 6913040483) (lf 6913040483)) (lf 3309887)) (node (node (lf 6375596059) (lf 981870486714122268) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276699) (lf 6272523563778688778248) (lf 105015911276699) (lf 105015911276699)) (node (lf 1071985919098699946) (lf 127555698212902) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3482023))) (node (node (node (lf 73735) (lf 864790088797028363) (lf 73735) (lf 73735)) (node (lf 12282355879) (lf 819754094670823476) (lf 12282355879) (lf 12282355879)) (node (lf 56630687883331) (lf 909828288926007304) (lf 56630687883331) (lf 56630687883331)) (lf 16577781943)) (node (node (lf 1140957193) (lf 1035933474257109003) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 1026920777310273590) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396716473473078771728) (lf 747678906567671828) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3293463)) (node (node (lf 1319049) (lf 131949449314315) (lf 1319049) (lf 1319049)) (node (lf 169328347856932) (lf 1080983764853276744) (lf 169328347856932) (lf 169328347856932)) (node (lf 55531981545509) (lf 6494019610548032061466) (lf 55531981545509) (lf 55531981545509)) (lf 3293511)) (node (node (lf 35736342749213) (lf 981870488727535644) (lf 35736342749213) (lf 35736342749213)) (node (lf 12685058205) (lf 8191020976244990836744) (lf 12685058205) (lf 12685058205)) (node (lf 62129856897071) (lf 999900283755282474) (lf 62129856897071) (lf 62129856897071)) (lf 3219847))) (node (node (node (lf 1187977) (lf 98964099989515) (lf 1187977) (lf 1187977)) (node (lf 15637717129) (lf 981883680853655604) (lf 15637717129) (lf 15637717129)) (node (lf 1663051) (lf 8191246156226359771144) (lf 1663051) (lf 1663051)) (lf 16577716415)) (node (node (lf 14026940553) (lf 6443040779) (lf 14026940553) (lf 14026940553)) (node (lf 16040468655) (lf 1026922976333447226) (lf 16040468655) (lf 16040468655)) (node (lf 52232641470487) (lf 936830091722784788) (lf 52232641470487) (lf 52232641470487)) (lf 3162407)) (node (node (lf 6862900449933387776138) (lf 810733700605444124) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11437512780695877238806) (lf 1080989262411497558) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 131407277777063) (lf 7674593220167616217120) (lf 131407277777063) (lf 131407277777063)) (lf 3359063)) (node (node (lf 864779649745649808) (lf 810742497369554988) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12953575607) (lf 8781325793804024987656) (lf 12953575607) (lf 12953575607)) (node (lf 16040943791) (lf 936845484885573680) (lf 16040943791) (lf 16040943791)) (lf 837755301658050588)))) (node (node (node (node (lf 1106053) (lf 85771236081692) (lf 1106053) (lf 1106053)) (node (lf 29140078338053) (lf 864785694508711980) (lf 29140078338053) (lf 29140078338053)) (node (lf 141300197744817) (lf 7010501413119470108680) (lf 141300197744817) (lf 141300197744817)) (node (lf 141303419117745) (lf 999907975236206660) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 95118293049477) (lf 100064618807350) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167055019) (lf 8855464075059188760628) (lf 129205167055019) (lf 129205167055019)) (node (lf 15839395980) (lf 720652910756888588) (lf 15839395980) (lf 15839395980)) (lf 3547567)) (node (node (lf 29139004465171) (lf 1080983766665396314) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174686383) (lf 105559559307328) (lf 16174686383) (lf 16174686383)) (node (lf 1826911) (lf 7305658333195195957270) (lf 1826911) (lf 1826911)) (lf 3375413)) (node (node (lf 103914654638221) (lf 837755299040804892) (lf 103914654638221) (lf 103914654638221)) (node (lf 1531963) (lf 126451891093600) (lf 1531963) (lf 1531963)) (node (lf 1630363545429098538) (lf 7674737337554715590692) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3441003))) (node (node (node (lf 4630585349) (lf 94564442800139) (lf 4630585349) (lf 4630585349)) (node (lf 15369281669) (lf 1053936877919010860) (lf 15369281669) (lf 15369281669)) (node (lf 14161600707) (lf 7674611221371986198536) (lf 14161600707) (lf 14161600707)) (lf 1859763)) (node (node (lf 1695889) (lf 1053944574500093963) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 1080963973643829302) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 1044943974596919308) (lf 14966972619) (lf 14966972619)) (lf 3244303)) (node (node (lf 10256632915856606773254) (lf 1053967666190827620) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557187603) (lf 8855491103254022799424) (lf 3557187603) (lf 3557187603)) (node (lf 7181459523) (lf 7674737329858134196246) (lf 7181459523) (lf 7181459523)) (lf 3440961)) (node (node (lf 86441664369572614550798358) (lf 1053928081825792028) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 855787295844221082) (lf 7305541231908302716936) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15906726061) (lf 936839987327434790) (lf 15906726061) (lf 15906726061)) (lf 3424627))) (node (node (node (lf 1122439) (lf 98961818288139) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 837768492509249588) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768159698950) (lf 855758700554993672) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3080313)) (node (node (lf 2214731785) (lf 105561169854471) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 8486529194683838267446) (lf 3288719403) (lf 3288719403)) (node (lf 131955422773392) (lf 765693305077186580) (lf 131955422773392) (lf 131955422773392)) (lf 3244315)) (node (node (lf 50031738724379) (lf 774704902646890524) (lf 50031738724379) (lf 50031738724379)) (node (lf 101716973625493) (lf 128649974775880) (lf 101716973625493) (lf 101716973625493)) (node (lf 129757943210210) (lf 792718201376342042) (lf 129757943210210) (lf 129757943210210)) (lf 3162443)) (node (node (lf 53330676293649) (lf 1080949679992864796) (lf 53330676293649) (lf 53330676293649)) (node (lf 35738356244535) (lf 5903633718300100444168) (lf 35738356244535) (lf 35738356244535)) (node (lf 13503521126143666798638) (lf 7453376411968333201450) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 105562176487435))) (node (node (node (lf 352267) (lf 864791188308672523) (lf 352267) (lf 352267)) (node (lf 1044936280432230564) (lf 98962489655348) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 13893198019) (lf 8191291192222633558024) (lf 13893198019) (lf 13893198019)) (lf 140753998954686)) (node (node (lf 1543675923) (lf 126452897726536) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 8855419042361449857082) (lf 12819226791) (lf 12819226791)) (node (lf 12618104422856248672278) (lf 7674737328758622568468) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3309863)) (node (node (lf 1286173) (lf 8486313007608072929308) (lf 1286173) (lf 1286173)) (node (lf 105015642841239) (lf 1035947767908532314) (lf 105015642841239) (lf 105015642841239)) (node (lf 135805726941383) (lf 828759099197227040) (lf 135805726941383) (lf 135805726941383)) (lf 3318163)) (node (node (lf 2886000675) (lf 819749695013699628) (lf 2886000675) (lf 2886000675)) (node (lf 105015911309471) (lf 693629113969360904) (lf 105015911309471) (lf 105015911309471)) (node (lf 1974385) (lf 7674737344151785357360) (lf 1974385) (lf 1974385)) (lf 85771235688476)))) (node (node (node (node (lf 1597573) (lf 837764097751072812) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 981879282807259180) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7121298999747529801888) (lf 828753600028393480) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9445818464107209818288) (lf 130857453862980) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 6346382602072256233604) (lf 102260353220615) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913991695816810634) (lf 1080962874669400116) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449747535) (lf 7305658327697637818380) (lf 7449747535) (lf 7449747535)) (lf 3227913)) (node (node (lf 1220755) (lf 125351037239303) (lf 1220755) (lf 1220755)) (node (lf 106114751766673) (lf 105561170034752) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967070927) (lf 792716002353086486) (lf 14967070927) (lf 14967070927)) (lf 3522869)) (node (node (lf 846763051944411276) (lf 864776895194464284) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1414164371814563866) (lf 8855491123045232099428) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 131407546245323) (lf 792724798446108710) (lf 131407546245323) (lf 131407546245323)) (lf 3244399))) (node (node (node (lf 2483200005) (lf 1053936877918584843) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 8855464070661142249516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1017928978064261315) (lf 7305703361494888349704) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 8121147495)) (node (node (lf 1302663) (lf 105562176553024) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 1035927976699150390) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 6493947549655459119124) (lf 16040845519) (lf 16040845519)) (lf 3178773)) (node (node (lf 819742003734659206) (lf 125352379449355) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12148170915) (lf 125351037157448) (lf 12148170915) (lf 12148170915)) (node (lf 15369789603) (lf 828750302701420570) (lf 15369789603) (lf 15369789603)) (lf 3457347)) (node (node (lf 14966595743) (lf 85768350122012) (lf 14966595743) (lf 14966595743)) (node (lf 12953559227) (lf 5534689829625983565832) (lf 12953559227) (lf 12953559227)) (node (lf 1941733) (lf 7674737338654227218470) (lf 1941733) (lf 1941733)) (lf 3375481))) (node (node (node (lf 1122313) (lf 98965106982964) (lf 1122313) (lf 1122313)) (node (lf 11879637129) (lf 837768494790950964) (lf 11879637129) (lf 11879637129)) (node (lf 126457663250566) (lf 1044939576281907208) (lf 126457663250566) (lf 126457663250566)) (lf 17181802684)) (node (node (lf 5436088337) (lf 5771952135) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 1080963974181027894) (lf 3154468903) (lf 3154468903)) (node (lf 5839151123) (lf 8781442893991406600212) (lf 5839151123) (lf 5839151123)) (lf 3211553)) (node (node (lf 102815008792731) (lf 8486276978811053899804) (lf 102815008792731) (lf 102815008792731)) (node (lf 846776247694688404) (lf 128650914381896) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1892455) (lf 7674737332057157451802) (lf 1892455) (lf 1892455)) (lf 3293515)) (node (node (lf 10625756967207516225552) (lf 8855464061865049227292) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 34638576148527) (lf 6493929528659879837704) (lf 34638576148527) (lf 34638576148527)) (node (lf 132507192090831) (lf 101166881472560) (lf 132507192090831) (lf 132507192090831)) (lf 774704900767711239))) (node (node (node (lf 1400971) (lf 981884783653765174) (lf 1400971) (lf 1400971)) (node (lf 1044936280432214152) (lf 981883681256456244) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15772246211) (lf 5534689831825006821388) (lf 15772246211) (lf 15772246211)) (lf 2105537)) (node (node (lf 5570224147) (lf 9060679752) (lf 5570224147) (lf 5570224147)) (node (lf 1450033) (lf 1053944574500405306) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 8781587009179482718228) (lf 52232909840411) (lf 52232909840411)) (lf 3244331)) (node (node (lf 15944730714125) (lf 6863008536317934354460) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076626847213796245654) (lf 8486529214475047567450) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8781695141208057757862) (lf 891813892027105312) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539297)) (node (node (lf 11476967587) (lf 8412535047308448284716) (lf 11476967587) (lf 11476967587)) (node (lf 12819292335) (lf 6051252706886319079432) (lf 12819292335) (lf 12819292335)) (node (lf 202317723467824) (lf 114361557975108) (lf 202317723467824) (lf 202317723467824)) (lf 85771235885084))))))
set_option maxRecDepth 524288 in
private def p27770 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a2400a46878d0e0052342c68500291a0e34180149e47035c0278f229d83014c7604ed781fa014476b4f6783463d9a74bc3c11d2d3a0603f8e809cf701fc73d4e7d80fe39f2738c07f1ce1393602e8e4c84af016c12b42a380fe0a8a14dc07f05350a7603f829c853f01fc14f4e4380fe390a150c07f054104fe02c813e813f01ec04f4e3780fa38da0b8c07d02e105be03e816e88bb017422e445f80ba117a72fc4351cbd38ae02d8e2a9ed70bec7854ef981ba03e40bc80331df13da62df865e9e473c8c0304f6780ea03e40bc815a9ecb151c0174f6380663d8606c8ef99df23d7e34e86c18f9e1b0408d4f5d85663c7638e870b8f5e1c2a78dc0d91df11bf62e182ca8d970f2471e46b58b86123a28dc1ad00a60d9c78e40ad8dfe1bf43de87cf0d961ad4056813888c3017423040ad8a3602b23b0c3c307711cbe33e86788db33c6c36c44278eee1cba20fc4270cb6107a37bc7310ec11b4e3e686d28d17005434586f69eb703dc09b4f598b16186a7abc13b0225391603f8e448493014c12446b98d7202b2778c0d11de13d5607a8f538962032a18ac31501953d4618b80ca8d8b1e843624f4f88ce3cf27a6c7470d351ec63d8873d0e76103a7a5c38d06f53d262b18f478f6a1e327a2c07b0102124a760c2df1d811d663e787589e870c8c0654edb815a3b6c09c44878102121a7a0c76309953cfe23484ca9e7b17e42664f3b86ce001a79cc03101111af634f86fe8d671af40564065815a1acc3e6869b00c93cde02781389ca3149c7284f358d3e1d9a799c6b301593b1676282489e6304c427647b58fa21ed431646af8d5e1bda796c04f1e593cbe06b8069809e01a2796c03500c13cae06b82d9000d3ca60278ebc9dcb101c1874ecf8a4e1342003c04f1dca1ddc37b82470022001c7674ee5809e1a8c3678ee48deb02b437a81de9da700540568ed30d091c0e3bb87028e871ef43a147518e621d42777ceef01593c9e35a80ac9ca302b42688e510d653c9678c840e9e473c1c0ec4f21809e033c04280631e3f1a7c3554f1d81fa04da142c07705091c9e3e887269e371e843804ef78eda1cc435846af8eee1aba161c07b01ce0b0c77b4f198f861cda348c6910ed91a2e3bb868a8f871f143e146bb8d7602b278bc33306a13c561c484208e671024392c7330e493c4e12c837a9e233ab41a74f0f86660d3a0cac0e503293c361998699873a1a643924f0b8966032a776c0e31dd91eb605980b90f593c0e1998f029e130a1c0568ed30df91bee3e686fa8de71ef43794f078dc21a7e3de869e9e0b05e40ec4ef980a63be2387c70f061d3c0e1a78e9d07393c063e987249dff01cc15680889dfb0d3c77dcead0ca53b8e37e8ee306193be601980608d531f3c3544ebf9d7e0c3277bc047013d3b9e03b805303ee3b9c14386f11deb1f3c37e4ef380a63b9a778c1a302f602b40438eef8d661f343534eed80f6010c04f495f92be25dc10c89da8d2302b434886bc8d6f1adc0564eeb815a115435b874b8f7a1d2a774c6f70eee1d3a773c1f704913b960308005026d3b8e3e787109dc3020476fc4ad01951c5638a80ac9dbb1ef43654edb8d961ef435b47158d72398c09b468d8d1a1c520cac07b032a1eb2363c7cd0d8d3b66028803501ae3af603080ad1d7a1a6a765c7a10db11bbe76586ee9daf06ac09b4ed58f9a1bba36ac7cf0da91d1e3e687469da71f3c35a4ed18dba076a37acebd0db905ce03e81728d9b1b343d086f49d9f04dc0308ecd8d8e3b2e3e6869a9d931f3c3604ec380fe3b0a72ec0811cb93b1e34686f68f2b1f443ca4ec58dee02b434686ba9d870bcc14f417580fa05d2760c1f7048d05d608481749d7f02b43878ebd8f9a1aca3d6c045013d1a5634a87ac9d7713042474eb980fa05d2391c67d0bc619d234bc6970e453a7674e87249d6f081c104863a9cff0f2c73f4eb58126125a759c63f0ca13a3674687249d630ccc757c65506a23ab63e087198fa21c62349c7c30d261cdc204476f8ede1a6634c87bf0ca93aae17f84089d530f3c32f4ea78c8a113427a4ea586760d6a751c11506a13a86730802e8e671a643994e9f88160db439987218fa61c8274dc3c11d351c6e38d840b0d261cda74ec7d30e2d3a6e1c98e969d330cc41a84e97867a04ac1ad4e958a262572749c50f14511ede3db862c9d23135430f4e8f821e18ea746c7d30f7d3a2e3e9876e9d130edc1dc834705393a1e741863a9d0b1f1438d46018c02197a741c0290056152a740c20d05ea0a7273fc1eb0126067273ec2f3053539ee178829c9cf316fc2474e778b6a39d6240848e9ce70edc1dd807f03fe0bcc14e4e7183fe0af414d4e6f87d60eda736c081096a10d42434e6b87860eea734c4bb0392148a733c67f1ccb0f2432f445b80ba116a731c7a10d9915a62b485710c75398610082030c75397e02e84b508b5397625b84869cb7186431182ef097e032a72cc4b11caf06fc2914e55816202fc0f74e538962135a728c7cd0ec5393e25784d69c9b12bc22d4e4b8b8639261e8865e9c8f0f2c32f4e4585ea0a7a721c2050535390632985531c7f1f043c1c7d10f0538f62e1865e9c7718e4318838d04a60dfa71cc6410ca938de08881709c6b190c32a4e3389c613940174e318caa189c1a74e2f860e17fa716c33907ae0e6a715c20505e2095a714c307055d) (q (ReplayFast.packedGroup 6 0x40d627f8472a0673b2c3568086a06306ac07e815aa05f3b343554ee79dce1aaa816c5bf0aad40ae03f82f3019540a62da85a8a04f043c75c50258d0a1a72811c06120431a74354879c9db7014476d46bd8d7a0a1280fc2a9203b07dc142501b8a864066327863aa02f10bc2168df4a02b16fc2ad50138382042409f4ffb896a3fea808c1c307620bcc201500f87aa0a041da500d9d0a1cda805c3e506820ed2804c09d0341401e2978552a00b0c642145003824a0d6a1acc22d06b10e46095839106b54006081816e9fff14b42cd4ffd8b62197a7fdc43508c11e163c287969ff316e43114ff78e3e0d3a7fac09d02ce067a7f8c4e109d93fae112802e9e630cec1ae47058ef21c124a3c1671287120428649358e523a1478b4929852639aa489c4810a0d24160b385089167197432d861890d31a041938428907b1f0432a480b9252143c48984e1107a144c40587290f863a144a384ed022a04c44348fed06a120f603a8077120a1f0438c883d126a3fc431c832f074222cc276833d022a0d44434483d907a24a448287c10a26202c3ca8f311fd6244c3328fd1128620f432c87dd00e21204270850d0b4e05942a38549005e3fce09784ec9fe320f4494851310163fac4898f310cc21f7403884e109da18ec09781211fdf14fc29e802e920b251c71c89049e633cc47f589129fdb189c32a4feb8a1e24a27f4c4e10a0d3cc6494807500ee144c40584e10a12059c45983a106663cc4434483d907a24a27f3c07900ee16627a1c3131e853f962f380ca9fc719547f0cf1908153f7e3e186549fbb04c41af4fdb860e0ac27ecc5c31f9f0f0c32f4ec78e1a0aca4a2c3a70cbd233e14985a8907b3f3c03a807300ee144c405865f07960f3c1e883c5119e21a441e88b306660e84395870b0f220acc158821905fe0c1c49a89450b1a3b1c30d4fd785260ed27eac33307413f4e0ff829c9fa301e403b8fc49f9f197403c807300ee144c40585bb0b8616d42df8945107a250c49a85310b361e6c38682b30562084410c830710d2233c098838f871e0d827e6c6511f971f0c3cb4fc9863210827e3c66f076d3b1e03c80770b8a17747634fc58a62166a763c59912851d3e029874f0e963b1c7e1c6b71f8300341244fbf80f212943be4fbd80f603940654fbb8cba123a7a3cf470ac93d4e0df80f31ea53ee636386a687c30b6c20383e09f6f15042d34fb5806e119422a8f4d00c53ece0e0810902dd3b662e184949d83140c71b41b183620d9c09b411d9db20b7c0fb80331e3603dc34d869d1daa1bec7648ec105120d9c781811c9ef316cc7bc4fb182de05cc08885069f5f1aa40444ee3854e07d47714fad813a06727b2c5491ec93eae270850c9f53152c31d4439887210dc31d4fa78bca19ca7d2c51903b51bbe0f98f2d0dde091a7d1c33b06b13e8678e82ae9f3f12ec2304f9d82f607627cdc49d0ef93e6602c81c70195106620c865e9f2f00c4234838100c5182e2dd860b0cbd3e562da85ac9f2714ec2ab4f918b623e3e2ee85aa9f1b1a9c0434f7180623dc27c5c6170c22197a7c4c0cf006201827c3c1cb08053e162dd8f838cfa197a1f4c3e901953d5617681cb1ea93e062dd865e8dd707d414386eb043d3dfe2a085ac9efb10b42294f6b8bbe032a080c101027d1cfe0e380591ed510ce219873e9ef712ec22f4f798a7616b27bbc5b10b593dd678381da9ee71b4c0ae4f71870201827b7c33307353db61b184029ebf1afc36e811903b23d6e1a787190e6a10227a7c1391cc61a2279fc60f01ca135a307c6130c1e197a79cc69b1e353b463be8ed09e6f3b3435b45d78ee6175a166c2cd08053cce1cb84029e570e5c0ad4f239cc208fa790c69f00c53b6606c82d7054e3b62786c6db0e2d0b3617d867285930b3432e82c89dc70b5c77182869dd316d432f47718b7e391a316c7710c593b9e34f80609dcb068c0bc80331e453b660fa8035050e1af40304ed780663d7c0304ecf8b6e0b3a766c6c302353b160d7877c8fa701847668ed68fa30dac39087168dd71bac37f43818d3a1aa4043437986f218cc1c047cf9dd21152056c1b301591f360298ec48f8b190c78647bd81c23d3a3ddc1a51db11ee606d8f3e8f6f127476747b385b63b923d7c0731e411e960d28f5a8f47069479b47a1834a3caa3cec0731e711e6616f8ee680c3013c0304067809e019a031c04f00c5056e03a815a848f014c123408980e60222143c077050d057603a815c88ab015422a408580e6021223ac07908e9114e02a845288af015422b413980a204e209bc051026d11ce03c8472810f01cc043408b80e6022a144c07705111e4e3e287b68f1f1f143c747858f8a1e12383c7d10e0d1a1e3de86868dd71ef437546c38f7a1b0a3bec7cd1e651a0e3e686828eaf1f343ce473d8f9a1d5a39dc73d0e751cb639e872c8e3f1cf438f470d8e7a1c320dbc77d036d1dee3be877a8ee31df43b847558efa1d52219c7af08651e463d787988f171ebc3c847538f5e1d4a3c3c7af0f0d1b6e3e986da8ef31f4c3c947318fa61e2a347c7310d1d1dde39887a48eeb1cc43bc476d8e621db23a2c7310e891dce3bb87a28dc71e8437146858f9e1a123a0c7cf0e811ba63e786e88c5b1eec316473f8f7218b236dc7b30c5914563b985148d1f1dd428a44338e7e10ca0dbc6db036d005634780148d13) (ReplayFast.packedGroup 6 0x2f2c026861510fe2f145e98cd501ba12a42b0800b08ae003c0098eda80171d343a58e630d6e002c09c49198bb2017402b8919197b0534626491998ce176406180b100b6015c0a68c51183e135c629887f18aa15842c589188eab1d543e448d99026075446c4cbb80ea3bc2643c58b09ad1e7e340909c8bb31e7c0a685d89233049c28988088f3f1e7c48c846519e1320e38c835492331e7c2c1c05d19f115fe2c1862f0afd1e7e2ec8c67018602c402e879f19ee135c43f8cfb1906017467b861519b6036464384ed0a1e138448c4c87806a016c02e8cd105ce016465d8cf7009a195c3e4877b0a5606942898f2d0d361a747df86a919ea021c642c489190d320e02e8cc88f3f176463384650d5e1e7c640c26d19951e7e3cf8cfd18ff016c66982d901b207cc02c8cbd02a233140d28f2d1e761a6c6748ed50ce209242b08cfe8f3f09c466e46af818602c426b86150c2617dc43f90cb00b6333c6798cd909521abc63f8ced0912183c84e8c85078a01cc72a879f055a09b46634c7f80b6333c2b082e70952030c05884d70bee432c060802308621d7c2c8859319ae3f3c14e46af80b6333c679856105ce12a42fb80c100461abc67684310ebe16442c982a319ad1abe02d8ccf0c2a336406c8cf305ce17dc06080230912183c642807318fe0a6c66b82a91de61abc3ce4c7f817e02c40268021054a0f441e4816f03de1e7c6608c8319be32fc01882e71de11e7e02c804d01b20b6475f830d0e221aa43ce8c81034a31fa2ecc05d0bb2338c2328ce08bb3052402e85d90eef38042328e088bb3015c02e8c6721e621fc70180c30162135c30a85f700b601640268e051bfa36946928d7d0952158417380d7034a17643cf87770de63f043594e0580ba016c02c804d08ca00dc6d38d271afe378417380d7034a018434d869d0d463efc354868d1c0a0c3c24481d5010e32aa879ce0721db11946ff474f8e9e003c22b50e58332027a633c05d00ae319c87290d8999309b466450e598ce43b4234805d21ca385a5fac18317e943c606180bf21d1350e8788d4302fe3262878c18302f23242877c4810b4d43b6633805700ba31bc872c0c3017e4392875c5c3013a125a874c4ed09c2148a873c1f30f99430e32590c298cf118c23380c3017e015c6258c6721cb148c27090e3829a13b2870c43108e5437e2b085d8a1bb1c641a750858a5e1542817d0850cad30161b38714975730145d5817f17e130160c1817917512fd68178086831b015c02c8be1035606945fa8c05031a395286dc2e705b231543038c38a1b3433c62650d78b72155a86ac03700c611143a0869ca1a70f241908428979301745e4846708d233aa5e4c05d00ae2f2c2318bc8a1a3143c47350cf88ce11a46fe4f5b86623d6a7dac42d1f6943367fb9006a06740cc0ae50cb818602c42dd84d6a193183c26b4ea98b763aa2804c3d12011431e1e281670335431638c8350a17f1a0c85f877ca187017402d85e30b0543061e0865ea17f0f6c1b5462d8c8a18b4753487f818602c443f4e9f80b601641f7837887c3069c1f0474f85b21d3a3e6c2d90f9906b60d581ad1d3d42f631a8639041d42ee1e183b6a17307cc85bc2e704913c862658f210ecd42d624c8473088642ce3a1875aa16312f42304fa78cfa3e9a857c5eb0a8215ea856c64d0ce942ae2818eb88ebf11d42ea87730ebd42a604f90a7878a197a852c07700ea30dc1d88bfc8c4310f431d461d8c3a196431046f9831e4002184c56100f2164c0fb87cd04921e6437c83090eee175283bd0770ba9428e024855a9fc33f8432b50a1833a06840818eb8a13f1e442ca500b877e402a84ec3bf0cbd426e2f190998c9619ca84bc5310aa141a632683ef20d13fb67f687870aa6189431486531d5a0d4a7f6c71d0f8e3fb41a9509589021252849c5c70a6a1652848c3d10b8602741674f7f810201fc7bf4e039c0631542328e0aa11f307c6d284651b4d42366cc8da90b2636c2835c5310aa63fde7fb8788915714b472047ff8ffe2296455850f20da22926f3cdd1195e0aa46f347ff8ffe41aa845c3d50e47192c391508987aa19d2839c08100fa142a43fc60509ad1ffe43f90730ffe144443f906d12113e3e2d88f8ea0e741cc44250878b72197a839c643079601ec03e819f022a04c4758886290ff144c43f906d20e6143c3fd5073a0da01ec03e83cb033e0454098850f20e6216a841d06d210620c2842c7c10e323c5a841c50f107142062a9907f8f0e1c72833c3c900f601fc1909066a0fb01ec03e819ea0f7221443fd06d0a1e21fa83cc4a50bb241de3b986ba8e1f3efc38750759d0a3c3a839cf170e3e1f2c71a50718f821c64787506f8a62154a836c08100fa3eaa835c08100fa24cc2878fab123941a633f8676a0cf16f416750658f221caa7c7c08100fe3e3a831c6430d2f0db432a86970f95418626b8492a04300c48108062a00b0f24802505f8bba187a82ec20b041a18ea82dc65b068e416631d820d0775415e03b82d70d751a0e02981f30d05415603c84a30ef9414e06980dd175541460e183b102dd413e2c8829ca09b03c4825c1bd019541260789047837e032a822c4bd08bd410e0ff829aa0831f0c718503f9c7e194a815d02b019601f41dd4fcb9f96165a81ec5fd20771a543e350399fc238d281bc6f70029335616c82dd19a9))) (q (q (ReplayFast.packedGroup 6 0x1a8c36386d30d521a342778c8919521e943d982d9061e0d8c658840508060e9c1cb82c68d130464005800501ae00cc02e8cb71dce13ba163cf671921046632d80c30162135c865800b000a035c019805d0182016400b802309120464030869b0d3a1a843518ec90dc61a340ec8689058e027c85483cf053608fc2c686ef1a5e03dc08d46ef8066017402d8059009a370469c8e211bb603dc3aa46898cb6035c02e80c10162013400b80230d120c74306861521520a6c44b86ef1c4e3efc71046ef85ce0b7c6ee46898bee035c019805d00b6015c02682790c0a1a243778dbd1b860b747df46ef8cb6035c06080b1002e008c16c830d054a027c854819305361bba344c05d1bea01e434446ef880a035c02e840705b20c343778ef91a891bbe16c80c1017e017415386ef1eda374a44bc05d00b6016468b8dbd1b3636446e1807905c612943dd468980ba016c02c8da11a4237ac6c980f7202e1a0a08cc0b102ee005c04f817901ae00cc05f805d00b60164026802105820b1c1e1816f1aba35146a98d5b1a9a340c2178f2d01ee1d3c34e400b80ae017402c8be5000a313400581511816069407b81391dba1b84367868d1cc61b2408c8c6d01be1f340ed817703061a245db47cd8a4e319a344c0df00ae017402c8be5034a03dc09c86cf0d1a398c02d8c250162013400b809f054a1f3461a86890576131c2628c3f0fb60b6435c47cd81be015c02e805917ca069407b81391dba1b843648ef500b6309405f802100ee0b7c0fb8edb050a130c1cb81db02de05e45fc411980ae017460580c30162432c26b85f702321f340208c628f9b1aa402b805d00b22f9407b805b184a01342778bb718c612243448c6b186a1d56217874e8d1302c400b809f054a016c02e8057184a0aec61f82d901ba0c32277c18309dd046676486a900ae017402c8be5181603dc02d8c25022a03040268017004605dc80484f3176e12246318c6b008210bc08c874f00f21a241a68c3503e60a6c14e8c19078a08fc3078f928e9f01dc0fb868489e700e4277c0d1010d133e2dd855888d71b0c36b44578b86027a0fcc03901a22fd2005c05700ba313406180b102a2302c00584c109ae07e422b846d0ea61f1c3078657071a016c02e8057184a01645f280c1017e225c1b38c5908221d3c46c445780ae017463843098aae07ee31a84ec83f3002c260846d125e1d4c32087c70ca1002e02b805d18da0014626805917ca054460581fb0a4e1f6c24e84ef09e6037c0d280f700b6309408a892f0016010465c86510f7e07e418484ed0c6a33042c7855f04e21f3461f43098fb601342fb83090b1a2482184c441099e1db400a41fb80ba015c0028115018602fc8748c6e801719443aa846a800b017402b81fb000a2f24184800b029a2f2a005c00b00ae05345e8400b80b2015c0a8814d177e2f04278800a8613030c0588bc909ae00140fd805d00b6016402b804d178e313460f8be11896129c62981b309e210b443f861521b6380c61c856108ae1d446428bb30912183c627890306120b046184bc9800a017402b8bc9189a32f6625846318a12f26002814d1791303e02e80571812303c2318c0a9973017402b8c7118d2118c63c4c2988c630a25dccbb908c62ed2621cc3d08c6310a642c07305b2034c3594be98cb2125a5e6c05900ae2f8c2318be89793015c5e48bcc800b017402d8005190a369c0a68cd0990b00146428cb900ba05440a68cc29973001402e8ce3029235fa642c0c3199202c426b85f7197200dc00281fb00ba01340e680d7035232143bb887f0c2a01847058e050d3612ac17387db0ef932160d480d700ba01340a68cf9197a21fc67d84ab00c21a6c82a877d19ea01cc6424cc9997211a4002805d1c0e053467b4cc79eea018265cc00500ba37f40a68cea8e9f0f1420146af8f8e195a002c46708ca07ec25380c30162017402d8057009a32e40d984f10d5e43cc3bb8da509ae21fc30a8e031bbe158406c874f00091abe2328467029a1aba662c2711bdd1abe67786af19e132e602c8d25029a32e2660c26d202932fe02c8057035206cc5eb441b8d3a0ab47d7441988361062348c691099d32f602d805d19a20b641388cda99030a0c7164c7f817e008475c8bd3878a05c2002c0d905b21df476d869b000a01825e7c2df1de52f162f48fb6806b036402e805b1b22327c01a8bc3855a408a493c3c302dd240e058801721c91d363218efb1d3117660b38341076d160e6c184671b0d07ee2ec858303f6249c226890283f707ec2c18bc30e9a030c0588057178a312c2318c8718a12f160a681fa97871d3402b814d18a51d3602e874d029a1dda3a6c467018602c402e858b09ae053487945838e9a07ec2ec892f018602c402e805b00b205340a4812b219e43cc3bb8da71a4e35fc481885f09ae18543208de10ca2160c3d0474d83f6017402b8cbc8b071f0438c8e9883f707ec02e8583179233da2c1c5d903f6160c06180b109ae162c493892f0c7e19443df8e8b09da1364753890283f71d342328cf10e9a119423385d9178607ec67e4bc3818602c402d84d710fe1abc6738ccd0ac2162c49341fb88ce3394640827118fe33720fcc1fb03f21b6a48cc6510db61efa3a6c05721e22f3a2ecc0c3017e015c2ec891921d22f3a005c05900ae2efc0d280c30162135c02d8bc300ba) (ReplayFast.packedGroup 6 0x1df2219c0c30162135c0d280d7006603dc02d804d091236e46da887f04e2183c03c84a11b76367c16382dd1a963c9c0bc86c0861f001c002800b02a20c3c219846708ca016c6db443388ca119c0268369198a119c209c4651c390da60d280d701ee3c6c16c869b0d3e1b1c76a87a3089a112c7e140a780e6029a187c46500ba160a053c1f3014e3cb42239024814f07cc03980cf1e5a1a6c3638ed50d0604e422480a7049106362448bb48017001c02b800b031a32f20cbc46318950636005818d0d9e1dcc003805718a6016c60f80c30162017426b887f0bee436c70184a921bd0636003805700ba002c62986ef10fe380c25480c30162135c30a8c3900b6307c86d805917c2001407b81b11892312c02080bf009a065c5d9807301a6183c209818d03de1df40bb8f8c832f030c79f819708263952121c03900e603dc0d284ef01a21aac3538edd0d0e1df41218136801701743bb800b01b2001c2328ddf018602c4187861509ad0c3e02e800708ce43ca005c0050066018402e800b0eed04760d984f10271002e003846500b636942338dff0d461a3434d87571daa030c06080b100ba015c01184d710fe17dc30a8e031bbe12a42b082dd061a3bcc2ea82a5209e3722003c005018602fc058805d00b6002c0198007023a369c86787771c0e135c43f85f70c2a382c6f082dd01b23c6c34e86a30d521a34187840503de05dc3078087032e32aa161cf190cad02161568084843f06cc09b411d82a2001a07dc307081d00d670c84691c4900461338558800f01740038d7f002235ec02e82711b190046002805d00b2001c68480f700b635b400580bf00423c6c16c869b0df61b1c0d88d81002205dc01a8c991a8641440b78d75072e407a01ac0050016001c02e8d7f002205dc02d8d6d1e361a6c351868d0d3a1ba476a82d901b200cc0588017013e0a941868d8d00b601746b6803504da359201ac5f7054a07cc10f82490a9a157c2c7401180ba016468480f700b63d8c6b64007800a002c019805d00b6016401a8007023a0b0c05381a5034e345c69b8d210f9a3c6c34d869d1daa3b2408d801101f6091c831892e8587002c002803300ba016c02c82c31b7e34dc6fb80f71ec10b0e005800501ae00cc3e68cc6823b001c00580d7000a00cc02e8059023a1f34161851b1a4d0b0e08e87cd0016001c00280d70066146c02e805904e234e208ec007006a002c002805900ba34dc07b80d71dad001e01a800b000a035c05f80b100ba016c02c8021002e05dc0c18179000e36fc69b8cb51abe069404f816f054a0e5c08e82c30576365c6ec8f2d03e60b7c35e411d804202fc0b7839700b2017469b805b1b7e37dc3e98f1b1e761a6c70a86fb20a240746ec40078016017402c84691a5e002c234805d00b636cc0d2800501ee05dc010800b08d218240bc818301ae00cc02e804d000e32ac65b827119521f4c78d87a11e761a6c34e836906ca32c436390510f46328c03b811d0e9e1df426e84710a6e10ca003c0070016001426186ef08d201741388e188987069401080bf02de035c02e87d30fb61ff4261876f093238823edc7d3017e00840b8846900ba141470b8527093a1f6c3b744c38fa602c400b809f0b8602fc01081a502de035c02e865f0ffa1dbc261849f09321314711860312591ff603b80791bae0ec479d8e128fa7017401082d905ca0b7c6f490511b891dbe0d280d70066013475e460982f201746ad451b834a331a155c64102b71dbc27a4007806a002c00280d70066030405f805d00b61bbc003815b0106060c15586090f9a36fc6af8395071a01843e9869b06ce1b4c70a8f332061056e01a86ef000e002c00280d70066030405f805d00b6016402680610d361a8436386d30dc61ff40ad8dbf1a6e357c3d2817920623b9428d8363072e10142018e1482b7002c00280d70066018434d86d300ba01643e6839507260e34464885f110624bc19888351a06418c0d180f902f20f5c0ad483581ae00cc030869b0d8e02c402e805b002e03dc0d28cc702ee05e404f8d4d078606c43e288a88ffb00d437780070016001406b805d0556350c65a81a50f9a076a003c00b01ae017402d82c7055606940038c9f196e09c465487a106c60e543aa82d91e7632c23aac0c1017e0e9c20146ef800a0454344c05900ae054a003c00503060b1c15581a50016035c01980bf00ba016c01086090f9a36fc003816f07560e9c6ec8e1505be3cea003c05b00ba36fc0d280d7018202fc01183c507a20f2c14d8dd905be3cec0038f6d1c2918260d280d7198d0aae002805d00b2349c69b8c890f9a0aaa163c0bf0162008400b8193124e027a155c0c100ba016401181830ffa0f141e8829b106a347415482ab1a42099c68740358016001406180bf0162017402d8059004200d40d281a3034e345c6818d2d0c120e9c0b7819309ae0b1c69c4609806a069402c805d018602c426b860f1a7100d60058005018602c426b80350d12182402e860f1f1600cc65b8df909de3c7c78d4609818602c426b90cb0912017432f860f1f16182471382e701ae01740268e211bf23efc79c4689818602c426b805d00b6183c6e0411981ee035c0198bf4806b030c05884d70016001402e805b02321a2430a82c71b4e36841368034858f18542fb80d70066030405f805d00b20134030869b0d3a)) (q (ReplayFast.packedGroup 6 0x1400b80070016119402c80c30162046426b860f1a65002e00b8007000a046402b8059018602c426b860f17d9001600b800b000e001406180b100b6016402b804d02a202142328041179a2f6c5eb81b117da135c138887f0bee2f7c5f780dd05b212a42b0818d058e12245ea8be7034641e20c6c05700b2016c5ed827117be0b645eb80dd036219740268ba7092a060c778824317aa32fc63f850517d50216005805900ae005c003800517c6054402c803308ce0c3c69d826d1a22342c06b8f2d0d361a74354818d1daa016402d8d1903e60b641248449010a322c1638d0500ea03e4341408583060212187c0c30162135c2fb805902a2030402d8d071a2a34cc06b827110fe347c69a82d91e36158434d86a31daa1a3477990b90f66346c68683a51a55090e02b805900b62f6c026827117be0b6479386a9010a09b45ec41b18182016402b802300ee01cc03a8bdd174e2f5416083ab053506361388d22823301645e6846508ce34c2055c6f1049102a63498656814f13ec291401184e20042051c50502e1005e053800b02a2001407b800700b6015c0268119061e111c00b80a90362069424480a3184630f45da82d901ba060c27986a906c9028e24481a501ee015c026842d0082063405580a309520d9435484ef177621fc5de418d8912069407b805b00ae01341218bad17622eec16c80dd031a1c54261841106c61d545d54243834a016c02b804d0306034412184c3185a307416e851a836302a402b8c090082015c608818d0822196c43f8489182612a429b8c7f0eaa14141ba8672831b030c05890c8815303dc02b804d031a10b40d880ab0152028c254844b06d204e4367842708e2160c1f08c1110fe304a2c1c057188a21fc62343e180b6015c1f08c2d0a3721fc617447180ae317c43f8c6087c302fc02b8021080e0d9c1f081d9072e05dc0c1817902de12245d4418d81ee016c02b804d1846302461e8c5705b2069406e840706d207640c1818c802f001c053830f088e04640058151000a03dc02d8057009a005c23884a1086206c46118c09187a315c16c81a501ba30120d8c0f700b6015c02680410a3630046088c0703621b2434281f304da2ffa28dc04101ee016c02b804d0a3630ec60e8c4503621b2434281f304da305228dc04101ee045406180bf00b6015c28d8c2105b6160c27890e91855146e06e81a501ee015c02682d90d6e1c54343836703e6317c1368c1688e3016c02b804d181a309c6208c5b034a037416c836718e61c54254887f18e90e961d28e70802f002c06080bf08e210442c9851b0cb619740588017078642a22c9c65d0929160e0d280dd1db511c6238830e8a6f015c5d5805b009a30046018bf120a60b640d584c288e3030c05890cb1f06135a223c471088e01e406180b100ae1224246865f09ae184c6394471888e01cc06180b100ae43245dd444780ea01cc03b80c1017e015c0108023088e2ea45d783ab05360f440b7444780ea01e402b82c709122fea219c67d0ce50d9636483651e4d0c3e00380a7061e015c08c8c4305b2002c0a88c0f01ba069400280f7009a10cc22387cd03be0da41ca87d6888f0c3c16c8151181e03740d280f7017e015c010844703620d9c3678edd084e1b841f081d9072e05dc0bc816f17f9111e02b8c65008210b40a88c0f061e31741ca81a501ee015c02687d706d207642c18447186e1d3c793443380ae029c08c80071886002c0a88c0f080e11c4254849b094e31ec2198c5c88e3015c0538119000e310c0058151181e101c202847117720c3c16c80dd034a001405f80b1009a008400b853708c61f3462b859303b605dc0bc809f17ee0a940b79051072e30cc0fb82850e06415a2c9c1a501ee015c02686e106d23b7403b80750f4a30cc5fb8363202114de0a88c0f080e0c3c16c80dd034a03dc02b804d18ca317421680410a6e3c9c3a78c370986160e02b802102ee05e48288bfc8a6f101406080bf00ae429428dc38d0805130e07b8f3688e3001c053830f00ae046462182d90016054460780dd034a001407b804d00e6060c1b481db03b21f342038c6518ba10b4121844780ae12a42538c7b086719c463b43698dc21b7476e877d06cb112c09c4119814e002c0038005023209c465c430f80b6015c6148c228233015c13881190c1a31f402d805d0afe015c07b805b009a099c6168c6918361584216804103e61f7434590b88233030c05884d6814f002c0a88007000a11941878119014e36241b282711af10d9602d8d6b018602c402680d91e360b6434d84d710fe12243078d8b1b0a0b1c7df81ab1a81029e08c80050066002c0a8805b014e35c4649826d019e35841388bc31acd029e08c800708ca0014019800b02a203dc0268d89192e033c053826d1ac5046606b830f000e1194002803301860304058804d004610cc1b490cb09ae17dc08c848906ca185430686171c36387c32f84a108621584173875f058a16442c9829d1ba90d9606180b10912135c0d2800501ee001c0268df11bda21fc3078079094210c46f982c705ce355c38a8f270efa05e41b383650d0a07cc7af4119818602c426b804d06d211942238119194d111e06b86151966060c7b84433861e001c23280050016069406b80330866030c05884d700b601346dc8c9d10fe185403984ef1b76367c35384a905ba) (ReplayFast.packedGroup 6 0x13844b282190a622f442ca851b0f2d2f462dd8bd0925f1e942798537100620cc2898a39043216ec29884e108de146c3cb8bd4906714dc3efc9e10a262e5228dce85187513ce3d2892f0a6e13cc28d839708de20cc621853109c21e0c38c8795187a3f142ca82150432086c17187df12ae0a1437f9097088213b43438115066e0d42419c53718823acc4194c418a6e16ec23787c10f2a2f5429a88338d7a276a279c5130f4a24bc1cb846f188213cc4198219188f30f4621c7c10cad30f62708c3c906714c42708833143a195c3e087830e321e542a985511f8a165410a821b08820b8c2768285022a1bfc1a883370d0d310628985bb188214d46214c45871a2fba620c46f1881310e35e8b8e9883195c61fc7c10f2a2f5261ec719187724841aa4c3984a60e0a497c5370b7624bc4ba896d0a6230d635e8c1312ee171431f8c1912dd24be289892f15152f562ca8bd18b8a304a497c5bb0a6229c435e8c13151a171431f8c1914ed248608a84ec8f4b1384284816b17c214dc04085bd078611f423c87a51242144c4098bd0924311e423e85bd078605ac040892f17a1200e549851312f91e96270850917c214dc23c847d0b7a0f0c0b584e10102248428987bd0f4a3d0c5ea8803059614c461a492188f211f42de83c302d6138404089210a6223b43d28f4317aa0b2c61ac2111cc218f4720492188f211f42de816b010224843d28c34986f25ac2898a6697a31e945e848038b7a0f0c040880317a130d62de83c3010224845e84c3381ba439a618c4e1009213b221ec5b9087930be7428bf48d271a4c3294c2d86820ef2615d03f212d300617f8c0097e316e45f84c298a1e272a48cc33112312fbe1298bee984f0a041684bf1887a2fc42434c2381ca027a610c3eb0ba930662268c18983b05ac1fe85090c6219da60ccc190ca9306e39887be98331f1c3c58562982f14bc31f8e40982b0cc432386da97f32fe474c4c138cfa1cbc3398631128a1422608c3d51d55303e1938420981b16343114c0b8c9e0dfa604cad517ee28e2603c21917af2f5c71a4c058432300e1988efc83fb0c9c0fe4c01839a103a5ffc3291ea12ff61298f4a97f708643238e4097f3427c38e4bf784322fd6198834e8c4310ec3104bf1895a12e42c6861897df193c2614bed8c6214225f5c33104220d3a21ec43d17cf16342ab4be58a72161c2ac4be3895a12e430f4be189d205b42844bdf8c661b025eec3f90c9a19da5edc31d0c452f661a0901a8bab175433b48ed800a23b25ebc3311e212f567a1802f01360b3a5e8cf4305960b3c04d8221005d2f3625684d697973c5c1a8833115492f264358654978f18a42cd4bc3824200ba5e0cead0cad2efe24384ad092d2ef608f8f5697770e241bc4bb987ae40e247cc00511fd22fe00288be90b3001447c47a582da0a3c1e184e10f4a00bc04a849709da03d442c4bb782aa3f525dac33106a52ece79286548ef31de43d34bb183c2032a5d7c43d090d2ea61fc8ba8975b19fc3394bab8a6a18fc48c4ba98c9a19ea5d3c64b0b09111e2e28446925b18fc7e6909291b314e446c4927838204240b8490381e6135a46cc5890af52326788865686cb0fac1b248a98f2e225e3e1865691071e5c742835490ff378c6bb85271bc90b0e161840e90d7320c3e0485fa01a103a1b2c67f06c9216602482d290a73f5474e8f0e906b11342b147fd818200ba3eec5890ab11f6e11d855a8faf06e406547d58b1a15623e9c00510a11f3617a861c8f7b00143fa47b78b1a15723d9c2f50c350d9633c86770c960d923d7c31b05a51e96145816b01951e8e06d8f208f3b10bc85a4777893e1ef201ac4c10069005e2db80168ee700ec77f474f80a61d3a3b7c0d5010d1d7e176904c8eaf0f147fa475581aa3e5a396c0df0f6d1c5606e87b28e0b00c43d741b1893206c237dc1c501451bc61e7900289df00e427746ef8d02434a1c8c3c707211ba602887a48d9f033c3ce46c1877e39ba224c67f08910c3e0e2830e874b0bcc1d246bd8cfa426a351c1c51d81168e2d18e808d170bc472144f38d1601cc03b8837124613cc495451b80e601dc40787e30a362012345c8370432248a342c613115d185e0b3850a8c2701d403b8fd48c1312fc17a80ca8bab18cc1da459984320aca2c9c593107616cc41f45938b8216dc49c4583822a0d5229bc1670491146e7e882191d8e1e6a279c2b30e0a3f42261c34106f5094643088530b7621b4128865900ea01dc26385bf0b8616d4432881910d60c1c7e8884f0f361e5439687a90bf617142e3880b0c9619d41ea83eb073e2132208c50f10b10946039807704a221b42de85b10b72206443588651fa21e6c38682b084a31f5432c807100f201cc03b85b510d6104440584c30b323f442cd85c510ca14b432590990b8216242be857b0cea09440c684bb0396032c6e380e71949130e3cd870d00e601dc15885c3103110462da886b00f2171c208909288e30fac33a444987de42b2223c3d5215910463ca87a90bf90f8629d85b30ab10dd62ff903b0cad0da631c837e86cb12e417a85a50be900d62338034861f044485542c783e60b94123424989c21422121c1c5200108162a2802e83fb1a0430f41b1885e11ca0c6c2051cf504662da854708fe169a042c1fd04ad005e14982ca801707a41e5867f0845001e2b090b6800b)))) (q (q (ReplayFast.packedGroup 6 0x303a68bcc431a2e10346928ab91a3e28b44fd85310662246475784d91241347e55c82191a1e2ae4602cc051591345e20686f11a4a27b45328a4d1c6a1f1c3e58d0b0d2a1cec67fca8719eb0c1c7178529081d1036287840d0de2349451883c51a560864360867f07d6341c1da8acd066207a468f440d881a310e1e28c9896cf0fe43268c42881b049c3788d2b19ea059c5188b8b16522b345b382190a6233fc2068d1699eb0f141dd819f19ea0a040418a31159a33061988cc09a572a24692c16719eb0f141db84e119e92ae632086431571348e71984ec9a43088c119802e90d30e544344d1f85020ec421282ff1f420d3a68ec5bb092d346e77b84ca9a3319f42f186bd0c363d5430c46af8f0e1aba68bcd0b1719317e3e18c5e9a1b343432b4d158b76125248cc6431231341e1f583c50c9a0e2c6214c0995aa341c6044d118bca148a687c6511a1b38fc8374d0b8cfa33de2dd90a699eb33dc337890499d7059c2708ceb0a1a3fcc67a4d09878a059c6314c438682310c2614d078c920cc47864d0581320682681c19f0292067267fc3310f2613644414c2f843230ba3c9c3310c921e4a67ec52f0f69330610c8cc099f714c42cb4cf7a0b230f267ac47d193933ce28789ec99e3086483547b18f6217fa671cce3081133be2878a6499db14d451d4ceb878a30f41dd84e120b933a628f84790a15339e25b852299cb12e4310848699c71a5439c4ce181920bd466d4cdf82be337625f852299b719fc291867899b3001447d4cd788de3aea66ac33d0de30e4c3784cd388de123a668c3070bf91e9e39887a698c70fac631428583ea1a1c37f828497cb16e45f24ccf8b721572665c3950015332629c9018998f163411b855c998b0c1c3494cc39f96194a660cf5d069d32fe2df801f01322efa65ec3310c860daa05ec07b010202bc05e9060997332741da4cb78046083c14a80ca996b14fc112855a96bf048427646618cc22d7a659c5350b8e165a658c6430c82292a5afcb5f1957049c2764b5f8b7e0f1431a86390ab62d7c7394ca98a1e29ba0dec1bd0335329e1db83b900fe3272652c07d00fe0ee2651c0b70a45327e1838c5e993b0d1c1a4802e99330d040a3c3f90c9a051a631c3b9076e01fc3198c6297bf2f7c63d4c9787d6108a649c4c71c5d2efe5df849498eb12b42434b5f8b7e138c1e28c7316be121c73c849501d2135a5afc07d0c6a16fc2ad80c318ea125404c8b5e99230c1c2044c8b85d60a72644c4db15751986270906d0a6e059c276850d024204bc3304c638cfe0fac74483b905ea19d23fec6410c862aea330c167078a318c23e86610cd2416c3fe8e88990b10fc0174c7f8cb219d263ec0c90a45051e1da818d0706051c26145a3876a168c31d4c7b8cfe0fac33b4c7787f20df263ac07d0b7e049c27686350ab613942718487095a31047f54c738b723e0a637c47d005d31b61a3853f0c7531ae32782530a7216242be4c6789b218ac6304c65865e0d3a5fec64f17f912f62c0857d097a116a631c5bf214d318675184ec98bf0f1438487370812103c1ea81cd076a068414080830561103618383c50e121cdc71482b50502020c1da81a107aa07342064c5b86820fe41db4c29850230861a083f90769304e1838bc9898e0dd21b2c3bf06ca19fc6104b7397820d525afc2251c652ce672087c10c52437254cc6271fed29ee2df867f213913ce022809e832b13cc0ca85bb0cfa429c4eac9d514e7144c61449d596f214444ea486b8a262a3a419c5bd1f9d0656270850902d614dc27980810b7611e45e88859106619f435e8c1310d6197c7e785c50bce18f41d580cb18be065454a8a9d14e62a6453d852f183106562708ffb0329263e10c8bf520fe401a43fc513131d065606685bb0bee13b424b8115032a039c0a68c5b10fe279459c8b5f17462dcc0ea844d1afd21fe5e4887f1dc637346b985271b9d316e5c88a370432316a62fc62f17cf16ec5f34c5d8a26279262dcb9917922a3a419c4f309c2142442c84790b7605ac04084d50196179c60944f389e620cc2dd867d214e312a62cc64f18af151431d4c4f970a143c5ca4c4b98922df428889d89893143c28989ce906720cc27985bb0cfa429c5fc4c43831a0ed2620c099092d30fe0c784ec987b0eec1db82f3053930d6540850f15152fe65fc89730a2229fa5fcc50f17e3144c4b84bd5959e143c563483397aa13cc2dd8bf10a6219f435e90a71f9e2fe42878959106627225fcc95b1066274a5f8c4f30b762f5433e90a717e22fe24d2c9a30a1e26925fdc65509da1f0408a90c497f3271c28789d097ab16ec5ea853109e619f435e8bdd1f9e14442898a27158a2fec5bb4bd589e61444289867d17e22dd25e8c5bb0f3d220e742892106a520ce31f82191c8113ce4198537100620cc44184f2925f2cbc28989aa9107138427681150a6e11bc44187a50a26278c29a85b90cfa304c5ee85c517f22642441c5b909c213b408a87a508de1edc4418b970a6a2f523dbc5b90f6d20ce279892f0b72138427681150a1220cc43547b784221eda497c7a50a6e16e4237892f0a2625b44bb8535186924be546892f0a6a30fa3f2c5130fc9251629f82250ab124be7598a8c90d719f44a28676906718bc31e855b0caa084443547a58b7214e42c3855689e714dc3d284f3100620cc497853708de) (q (ReplayFast.packedGroup 6 0x113c27a8c2509ba1a0a227c451089e42fa245c2450ac907ce01088be800f12a40f9800686cb144c3fa40c38e4e36fa060c1e90047049c0a940218fa623e447680c3017e19fc1b28523091600846db86330d8218f432586550f821e54318850d08de120473385130fde20244068d330fc100861b2866f11f21f4c325864d017e030c291848b0cba18f43198631018202fc01080230b7616d42e1829d076a05bc286846f0ff20cc45fd47f9911a224c496888e891718f4325864d0caa1f043c1867f0796197c245888d0b86206c2df88870b3f0864803448b879619fc32f866b0c7a192c32a87c10e3218cc318848b0a1a2ae40aa859f0b86207c60385bf1159167e393862f1faa0a042d785c3000a16fc4138c07050624da245c3cb08de14142dd86c10b3e3c5c08a848b033d167e41688b086cb18f447c88ed0fa6192c32686550f821c9c33f863106ca1fe428385091b6e11bc2dd81550b3e19e41ea8dbf116221cc416c8b9125a22d42db85b3103e301c45647f9905a0f2c28785130ff120b6326867f0a1e197c43e83310b6a16fc2e18915121a33c441643658cfe192c05f802117be0efc1f585d50cf20d940b880c3018242742d085f51066051a1b2c67f0c62141c84e85bb06c936fe199839c9b7b0014470459f818603042cf85f491cf00144734dbb81ae076478380629b730c6413a4db7817e008484e865f079605ba6dad03b0ca536ce19986da9b4319341bf4d9f8e320ccc6cdcc670db51e7660f8561189913f627e879c9b2f19f4856436b86720f5c1b54d9399f6084414082ca9b2316f434083210c35362e1e18fd69b1317040fd855a919f16dc4674c978cfe325a1adc67d06b5361e04e8ed8824b0f3c09247db8b861f6a00bc3c3002d1dce06987728f9f16d484a41ad834606b2056c0510159001e2b087cf000d36160d28d249b0711a401b806290bf217c78b431f87d6109418f8c629b03150c22d4359879a0d626bec64b0be619d26bdc6bd0bc61c8c2c38f550c3535e60798f0a8fab16e43ea4d778bca3f926bac4790a0d35ce17790489ae30fcc1f880ca992f0efc64b468b8b521a2c2c24d6d80f6020424a4d6b80fa02042864d678cb6188a12dc37d04b60e0a6b2cb510a1e2d6a6b1c13b06fd358632782530979331e29e85568ab316e4663425986f209642ac86370c5e0df26afc24d041d1b5636a869c9abb15e431d4113993a044a6adc4e109ca3ae26abc12720f9044e7198113005d354e083819e9a9b06e475c4d4b868a3ae26a2c02f02c6329a6a1c2d105a60c4c15142af85060aba0c8c4e10a1a06442764d41854e102269dcf0f054e3dba69cc07d00fe0eea69bc65b034134d632d861a9a6714d4141859a9a630bac17785a89a5f0bac14d4d2d85060e6a3b7c03d0edd34ae0ff82a09a4b03dc09c4c8999122b1254eca9d13e51c6e38d834e9a3f11f42474d0982c21422089c121078a058c08981430335341e3278cdf0c7533ae1bf810d0c752a7652f82831539337e1a18345005d07860d0819f03c23ae2632c71918c9327e04e8492824b04941b04c99869618ea62fc67103920de2621c105020e18ea5d8c1e717612e86199833115452e5627485088cdb16dc14983d1013a08c416843e98cda18ea1f3c3e707d12b06809819a953f0a0454f4ab982ce1432348c5f90d212a7e237859a952b290410c8a9a927b09341bf48358a6216523e1c5c7106919865228219153d10361e283fd02be0eda1adc3fb0bce19d20a3c40d0cc224f45ca81470c720cbc19e8341151632645674147927a198420683c506b6051c567435b881a24f43308d2516ea2da426d8b950c82342c5c9835b15162e4451983311d5e19545d581150f862e3c3258c43193e2caa49ec40d0cc224f42878b810cc2103449e8ba109c213b40988a951582349249ec50f19be0d0419e832f0c72317c49e840d0cc2342461a8ab917f5337e62f840d1a4a19842878cdf1a0e2b1a66fc93d081a198462f8d250c86143c5e88b830caa1f043ca840d0cc20f141f58c43076a192c1408cb316fd317e49e840d0cc2302462f8341067a0cbc31c8c3517aa32663218bfa98bf0f140a38661081a30247498c99127a19842068c0917aa143c685864306622c8c5c183071d5e38d408a8c5e99333024206866106b630d2604c4e1195524f6330840d189e1984206893d128230246924ac186820cbc31c84ed022a3abc32086431581310e33f83c507d6318c63d8cdf0ce930263198cea881b10345b5c6391955103664c840d181228dc10c8b9918862dac3208c0315a52a6654c85529813302464c840d0a6234941e28d1f1442289c695814713f934ae26d89189a3f326410c8c090a62103462187fd1c8108162a18204981310346928b7d193214c45b684db1886302268bc4e309d9326664c8ce187d6332a64ccce1081a0f141ad81271932299c4f78a4f1c6a342c3e18c9f152133862068a9306b70f14098839306b51036287840c8d5f1abc2a94c058712303a206c6f1081a345c6928d2b078a1b041f58d0702be0ed455c8ce1053a347c6028a2c9a3f0a0433f85311a5a27ec48c865509b21f0482e87950c9633ec51585c71a3e28ba696c2191a1d34ae54283c50d8219fc1f58d07076a29341408e350f821e5467d85c50cea18c43258a830b8e2a1c68fc32709da06242124c0f8d02) (ReplayFast.packedGroup 6 0x2d8a1cccdfb1ba20e646ac4ce399c617f2789c3c70676221c1c28f13084108e611c890c9faf197424b4bd397a60ed27eac081096e411a7e5c6590cba1082673c1c519cd352e1a08d4a9f93098420f4fc7889a372a7e1c32108413f0650e850f14353efe19982191bc60a0c2cc817f06a53c7678e834e9f73171c2fd4faf8b8a1f721e7c3cf1fb91b6636c815c95832b040a94fa58b6e0a4c2d64fa389023e527d0c09f016a03a473b829c9f3716d42e181469f2f19647c6c48f092a3de6074809e9eeb026424a4c9f8b86327a1b7c5c104620dba7b8c49d036a1df27b6c2fb20953d7e06e8f5e9ecf037c7cd4f63878e22327b0c47b1ab9243619e890c861b0b5c1864f5f85ba1ada7aec53b0ab53d5e25984d69e1703d47854df3896e37ca7a8d0110cfe42626bcc5a51af13d3625885229e7f19ac31d4d5d8b6a3eda2bac5751ab93cf685d818d077939460d48e509e7700dc3d14f39893e0ba435b4f0b85de3c2a79bc4631ef93cce30684d69e5b41741514f2581b60192280d0290a013c860e3813e9e3f126421784749ca312747284f1b80ae03b40654f19834e0b6c3be4f1180ee0b8435b4f0d886a3932419c67d10650c36153830c9e0f12dc2804eff854e1e6277dc3c503413be61e8809103413bd609390009de719f40658d771f4e12c430f4ef187863bc2771c0dd1dc5239e06790208033006416845db8356398c76586e302723e940ae44538bb6239a009c01308a53bc673581c307693b9e52789fd04322b3a772c10f02dd31a6233846318d13b7e4928513100d0e1e1c38f309daf020403f8f769d8f16fc6b64ebf9c6a3a3471648e99d7e41b44744ebf8a1e23c2756c21106dd006600c80251d593aee1e7813120f93ab618e823e9d5701ec03f86590cb60b42751c3bf1a713a4e26d8c149d030d0469c4e7d80fe01f41a08e6a8f3f16e43cf40bb817602e43ff84029cf7020403d8490985b01fc03e83f9185939ce0bd81da8b03193c2c04e7180fe01f4737458184a6160431b837a8ec301fc03e87609cdf0efc1dc457b8c9615042bd4e558b76124a637c4e109da04a40938243023e31ba721c253063a162c71fc38d04ed389e11681249c470f2c63941fb83f64052710c02b09ce2ce62868b390a0d387e04a83c30b861eba70dce1b15e6387628989949c3714442878996934b26942898511164138660939008994f0f0c653828f1971329e017816d194d385e23e8ed89c2b01fc0408f789c2714fc11490149c0743ac6c384ad1c062ebc702c2312029380e04e83c302ce340a6ffc337022e0d426fecf1f0d9d37e623d85a69bef16142c74df58972141a6f9c5051cad37c6314834e9bdf3d344044ded8d3a37ae35484ee9bd314bc60a4d8381b6360a6f2c5e70c35378e1998de185060e82694cdaf1a520d9c6fd4cc38a6a171c6614ddf8e621c5a6eec5410bd216a26edc5311bb2194a43ec2ff10f9140621d8501090d37663e08d9f0f7d375e08a902e9bab19fc1e483ef1f91374e1f584208487143412185069b9f10246e6c5c52111372610c89369b8f0a3c735457b8bd215ea6bdc5890a7240b22c3c67d0bc6161c2dc8d7b0c3135ce25f8d728c2f120430b4dc5897e12dc7db41dd8a4e077235cc04f01b20b5c35c4bbd89c20d040b68bbc916b22d41f790ad083e07b46bb4dc1885e11d485984449a6716dc14983b9076a18dc08786fb0b59323e6e08d33191d203624f880c8abb16fc2ae41078206041c2844dc38bb63eda6e0c183191d36f623e843e9b6f033c0314db5834e037c3594d938bea12fc33b4d7985ea0a8a69fc4af08bd0f862c683e08e6738b41eb8732992b19fc6b88676991f32540bc8c8e9a6705fc69f49419b6a17fa423c941108e086443847138dc61c4a646c0fd02b9309682e829a9807070c1d88fb08dcb1b945fdc76d09952f8e82e8e7c8deb0b6c37a4bdf8c861904558410d821a04fa1cec33907392ce60e2816e915b01dc03a8c8c81570b7c05547ef8b7222b23eec5b30fdd0dbe29c87dc80a70144029836e8e9f17ec0d8883481571d3c0554a999dba1a1c26e8d2486c304ac1b04937926e18963128a98926f2ce4329486983d20f2c434491589321332486c3c106bd239e2a0857c9173135c23d84948bbf2f8c2ef85a6916b0794458c3ed083d221e1e38886915b1a04193858d0c35224e1df83b9084a06e46bc488f842e3c3a446c3851d49221e1c28fa290fb14c43c387911b26154a416c4ff1a91207e14b828b028d206e0dc807d01e63b7a406c0e11e79019602780648dab00cc07c817901ae057436a80629013128421884528ff303e40d1815c8feb0a7c14d820d0b4d1ba62778fb90dd11fbe29d85a88fc30e2c74f47c98bba186a061c0c30e691dee2ee85a88183016402b80c083e7190c0f98c028d8b16f47334683822a3fc2227c541119d06de319863102ce24141e28fc6804323e401088bf11da143c47388ed036e149422780050c9a21e2227c1b711da144c31e86550f961cec20580050a2e18c41eb87f5120a22720f9c21104f106de326864b11da18f432a87c903e6144c6de87bf1d161c843e08719000a1f4c43c88f70fb20cc45fa8eaf09ee06dc22787cb0e761f243bd81d70a56038420741b783a204d41ee81ad036d13de07b84df09ed113e01f800500ba016c02b804d02361afc36286a100c6))) (q (q (ReplayFast.packedGroup 6 0xe441ca805700b63a7c00287d311f221e44798bd7180e08446dc882690f71904321887a87230e44209c63909d900d601a8c79082638926fbc25d1bed31c62d385ad05ea3092634c2f31e4100d601a8c6918e13b3e19c8333149d0c262df83089d8b172426285fa9d7b0fe47134d4b8d6a3bb23ebc07d0fad2f4e08185051a962f4c75c4dc587860ed26b9c49909963bdc0444d5f885a01542548eea89cf13a4273802e89a3127c2fc84d099d3194c3e08795207a0a9c2cb4cc38c7e330a637c53b1c0931260fb82df050d30e62db8549052216a25f9c3c305263b3a5e9cbd30779182603f860893cb01d476249e183860ebc77249ab8166031c26b499da0e219424bec1951fd1205e33a8d730ced018601980d700c1204e03b82d70d6d204607a84d68f93086477e479ba0d20fbc1c290308eff19f43e4471b85261f721e7c63909c6139469083ce8c5b196c32e831d1eb114ae6e285228a4b084478742c9852215246af42c580de09d2125d0230b0907461e881d11026205c6378c4a83a30f4462583d1079226ac1e1899d05921e6c3bf89e10cb613840e883d507ae264432690ad0cee1714290903513ca20d4237850d1f663b9461c8bf283a30f441e181d1079226ac4ce83cd12fa092c061c1550185092e1e883c309c207441e489ab079a25f44ce83330a1233a428b85210a4a0f441e18e2109c207444ec8813102e1974276852b0982125c0a6904f02960b1404a82750496032a292c2110e350dbe26d85190c590b2638f83d113b20f344be83c3133a0b2478b41d187a22764292836f204a0f441e6897d078626740e88f17022a143c7f889ce85930f4408a8ff1189107461e683d112fa27841e1899d079226ac4f390bf043608440eb81d11022205438e87170d2a3c04624852909c217fc2fd82ff0606101c6df8f6f02aa0a044a1850d0592279424485c909da3af40a6814b18a142fe199834f0e3a312429487870d2a41ac2a985fb13ca14b42e28ff4a04b0f4440b865d1d0d31be1e18c6e8a4b0f444f190bf18960f341e8897d0786267478b89bb07a2276429485250e2e3a2c38e83c91356075c40888151026205c1e6897d13860f0c2268ea709ba137c81289e118df384c63750258ea61e1c803846d042a086c8128060a17f0f4408a8ff1189542e60e28172a16f27442888b74a16b0dbc4bb4e878b163462061c0c30815353e2898a5a9a8f01ec1644713844208bc017430b81ba0c2c38981de9a7b2c0c289899c9a030f5c1ce4bf39dca3a1c0b747a19a9e34f46a38d010f422fca172ca8b12ea075453442e185ca0b846cc4ccf8b1a08c46674f218c6618e4796410b82163c82859c5e92051056e32084db0a32056a22bce5f1c9a116c05b8456a09f047c094802e88af18e42768129024e124422b848e9d1332947444e73834639ca7b6c0f31ed91b0682786c08dab068c36a4c0d8b723032710c47d1c4134ce1e18d328d7301dc35c40d981b201a22efc5b10bbd346668c87229ed712848704f3381ea3cca79bc49b1e6d389e33e8f6a9bab0e4c7134db7871237523fcc0311b6d1dee0bc87f8837316c43bd4189831206e27c9c5b31f25370e2d88dc2915b01cc4564175838205d265bc347196d35161e28d4499d70d146754d438b7a350a60cc641183134668618d1898c70efc6314c1d8a42307262cc34318b1339e2828ce69d4301247504e7381a239ca0f2c1e5083d34be1e283d11a5d42ae2828e5c9c0f0bd42d28fd286d318c41b44c6ba1b2381a547c12f02420812542c3030b9e17f24bcc5c518d521ae4358979151e143c6048a84a1530bfc26085fe998f16f472446c18d82051a5e1c5bf198e435c31a853f09da3fcc5e146c18b86429a281c6390c6231ec28186c0a14b0e24829431f8cfe0efc18f509f8f821c9c1ce50538cfe414a84dc5e30891425628f8fa6a1270554286425584aa083a844c24f04a617d283fc37b06fa41e64938f3ca07b40f432950758a724052830c46320c12eee1298bbaa0cb0f5c1ce817920713db62598f6ca0c314bc2b14fc387921a047e1505b8c7e37666ec8eb286a7154c83f8352a0b316fc23e84949e6712cc7995057890219642d685ab0c6a199428350118a42142c28381c30c6219ea7d8c0cb0a3e17b428585071f6218c431a8c7b175219ec80885ae9e1301dc78450558532083a1a9c33306a50bde17b8256815707dc0555053a06219da827c5b5214d41361f5903118f53d762d98f5c9ba719fc1df8dd2a0970ce43da50478d2a1c726f8c2190f061c646f88552a07f3e8c31a89429eef33ec83a87968af33d947bb457584a615e42ba8eb7069532160978c84a07706940ed503589c21204819c24309d93e8629d8fa30b7e3d743e781ff008e0afc7d04efd8c7e3bf2818c67f084610846b98674a04710e422d50218bba112280fc64b0ced0b361668676a03b128c81a50198092011c0cf5017815e02e40f7500d850632ca1cdc59720ca0e6a801c10302e106e608181b902e13fde21c845c9feb16d487742a1805a0a6c15082f502313fae2408f909fcb15247d1403d807a03440bd9032824b0e4c0924fdd83961c8a11cc5b705260f0c168412d825a08e27b5c5dd0ce937ee1c4837c9bcb138c6b04dd18cfa0c5c6f243218d0216f419086229ab317847b5438f878e0e3a446c3c7110e01244464b638c82) (ReplayFast.packedGroup 6 0x4b637881270eae2d2c0968d650cae1f2c39d8ca9126e0844600412d878a41f4096890d044e348a480d0a921d523d65fa8e9904220454600485598ce2462414c7cb0422045439d8c008ef30a0c2e38cb30ef23342378c6f1120223d46ab8ebb10aa0f444144b4f8a1e2d3a378c6f11ea632ac2708d6509c213940938efd1e8521e624088789eab29c46e48a1c9ea732ac2708b4a9e87195c3e08ca91be23f02600d009180202fa654cca914e12d365aa850f16993ce67228ec30cf53c8649b8d0d10d53c2e19990cc9dfb0f4404e81e09c33054470c482787a2209a378c6f1067e04c409282331a45379631a8de4849718d431c824a9053372441441bd838606f25a5cb530a1e2d2a18ac32506291a8e35181710692168a779c46f21253b9633e8ffc8c13144c4dd4005800a1822273c00509cd31e60028c789d43001475043cf800a0f3a40bc005102d1c4e00287129dc700148274a8f800a2a3a770c0051ed93b660029052978700145e14bff800a2ffa2bcc0050af132160028c849d3f00147ea4205800a08126acc0051ab13a760028ee09cb700147854d23800a348a719c0051de5329e0028ca69a0f00146834d9b800a3fba18ac005062922d600288b4992b001464a4587800a161a65cc005197135c60028d709037001440d4d77800a35da449c005112535160028d44976300145d84113800a044a1f3c00507cd337e0028cde9a4300146904c9d800a32726a9c00520913536002902a8ebf00143af4d43800a3d0a6a0c0051f7934460028f5299b300147aa4c97800a396a065c005019500be002802e98ff00147194c458cfa19341fc8bdd09fa344433a435984d6187a19ec33d07260d62467c43b119d301e149905698073a745fb441d800a16ec33e85dd1f1e12047f5841d176a40441468f431d223ec25dac5bb0bba12047f58ff50fea18bc5d3c2f31c4d251e72f8584883b001406480b7018e107247fc51312d923ee6f887a887370a0c1cd48f98b86399a47bc005013a40248758d871036067a479c40905020bfc84848738c9a21ca28ac3391a020f5c83181ad081603f40be815d0da61452476cb5521362aca470c67d1c951a2e2a0868a90fb0f5c7ad487b9cbe1a2a43cc5b5178921ce00283ef2149212e38587871c52154c140852d0b51209e2e1809d05a11f9634a887d0bf91f861418e288f370014326879a8b5f15042f485ae8fb3192c2f48c7f1789124e1e18ee4811f023c24947d7a14613b23e1c7c30762250a3e1c5b5090219c42d546179226185c31a87c28fa713844a347c389023e8c601850a8eff25b410c89b289d316dc14990571f9d120e1fc8c44889f18ec21dc0051ec910b62f4844e883b120c7d844158b6a4272209c2811f5d0e3e2d8877e86cb19d43178ff4864712042da89130a16391c274816e86270fbc0054173851e02740b9843b1db105ce00283c51a8a00bc1d88d52818315042f485a90cb2426202dc5bf092d01661d8817280af00142de809d05a202fc18983232012067c3eb84d3193e11ec25b847900ae350c486819480af00a41478d4c809b14d43e14021885a110a002c8f9000a0d9417f804d00b6016402b8271064e09ac060841302a60e3c20a841d00420de433a887b0b8a40f466c4413822a1f4c3e0871911da013409587e110f61f9420987d88fcb3ac43f247d990e63a6442540c186ca001413880c100991f4e02687e10fb1001647c80050256209a002c8e1009a016c02b80050fa61f8443c902504f523861ca804c917f1a047fc489d86d213b242cc5bb0b1d0d96026839506c9214633f8e4a86cb23e41b2804d00b6015c0028275104e08444284827809a0e3c11a8c0686cb23e4002811511da016c02b82750422209c43c8e350f821c645da87d302620d92428c8511d3e2f5c43c48279d3e0132209c149192d0d7e209835e8fb321ec32846c39ffa051a1a9c11506a517662e38cd089fb0f142ec44f780621e8a133c5c11c9102c61eb8d411c590136058838d009907ce1e882ca80bb18fc27b404d800a23fc058805d009a001443c826709fa163402b805b03e5099e058800510f2099c36187c11c691b0e0028879009a13f438c87bd1d3113f619885f70c86001402d805711e6194c5eb8dc90f8208444138719063a09e42c588f70d8613f442c46c38c8622fc32987c10e4e2f5c10880050b22005c44e83d71c5a1a4c771903889fb319c5d544f78b8e40f2026c0b1009a01761c987d2809b001443c864311f63efc47986530f8e1a5402d8057066224dc7578211007e013417f82790b1e13dc2fd85c50ca61f0438c87bf00ba016c5d3852d1b3513de32186530f7e1f043ca80050bf23bf442c8531185620d427e86da809b001443c8643066222fc7578937007e194c3e5873b0f7e3a2c3ec804d1e421a4c4a0840f07ba037c79c86c311c223b4289852709ee046a7dfc0b1000a21e41c987d31f7e40961088bd69f7f02c4002887907261f4c19886431f673abc3dec11503f51a2617f80bf87a202742e182d2816302c44768689024e144c3de40b1800a23b405884e121a102c605f80b1195607ba790c64320793bf602e805b1def15042f48ba69dd73fd431a89129dcb16dc1498929077218dc32f8667119d1c363c087891e021c3438f8fbe9b73138471b4c258c760ecc6124c79877e0fac652904c980f)) (q (ReplayFast.packedGroup 6 0x34d60958ebb079f0f3c2764d19946e144c4b04d118f961cec3e38695060e373c668479b8f362662672c6430ca21f1c34a8bcf1c5e131c57d4cd992a6144c4fe433f95f6143c57a4123867e048c276487f90fe2b4a442c3fd07f635323f6c7ed0a2622124c1c98316d1331e4cc851315f52b061e5839503d22b0211ec3391bc104c60988125045713b411e822a99530ce41d04c7d92ea144c5454c77818a148a603c50f0a26271c4ba8c051315275e4eb851116f530167f881150e992fae32086431579071e0e481c70ced295e321863f15ad292e0b5850c93d721ac5318a5713d63204525496d8c7e25b25afc63516be366a5cfcbd714cd2afe024802e92db19043218abe8d871b0c4b64b3397d602fa584cdd104ad08ae1158c7e947f2e7c56c8a3f16122f3c59946a3838a1a8a5f7cbef21c609fa5f7c14b09d92f7e2898b2a9723262c2898ace93bb2e4428989dc91570bfc2e288aa979f0a0c75f4b5b829205342114b57818a31f25aac4db05552d4e29e902c969b344420f4b3da1623e7c3394b17808e01240d04a559762068213cc27f06e209e250ec3ff0bce365a501c513152126de27189b589ca26ce11b8225005d26c629e853f02451f3614e82eb0f990fb61c583ed027b04f41bc43219b220c847708fc2935b135426980ca933f17146cb4993896218624c1c5131381255e2898974928f0efc1f28c04924304a411f48ff8b76188a3fac7f50b5523c6270824291df138431d48ed8cba359a475cc7f1a0d23a61ff80ca9157197469a43f587ea0fdc065413399b21862091c133024515fe2bf857d097636023bac4e10ee921ee5958513134d1fde0e580ca8fcb41a425f844886270e2c1894123824600ba3e4c51116fd0c961c48325083d1e6e2888af4868b0d146b144fd87f213f22f9c5f30be2032a3bfcff3024200ba3bacc311e451bce0908d228c5b0f941c48bee8c17144c5c9460984221a222e5c6f3179d146e24285a6896b05f481c43c78bd642bc25a8fb68737251c7db4383868207240e28f3d07050e46493838283a70f5c1cd41cf86563a42096c1cf025a33920e7c1d307222f440e743919e86074c0e7867d07220d8c326902107de36dc789860b078e144c5748a1d11da29c45ab852f04321c342a943c7839e19f40e9864d1b6e0fbc7898723204226dc4ab89b50efe18fc68743918c5a3d0c0e981cf078e05dc2e583911aca144c50e8b491d9e2acc538879b043213840aa851b0eea14343cb860908de355c5ab43c7839e074c7a183910d8a21a41e3460b839e11241f7867d0796182c78a462d8a2218b23cdc339143a29c410c877521163c0a316c12d0c591dd650e8b550f9229c2316c50f136118262d885dd0c96150443d8dc28b971b140e741d383a614765ad8609024e143c7f88b5083a7172c0e9862d039e20cc28e85131ea914760e7867d106614741e3c3c712d91b0e2898a708c5b3a6c2e541d38b96073c33e8b530c5a14740e9462d9066073a295c6bd1fba14aa2e5cf430722073c2e5867d0c5a05dc3cd462d8cfa1b0c3ba862d0f370f4c7c0462d8d6623a40938ff1169a162c316477592da302465446c394aa3724501462d8b7634622e5cf430722073c33e8cc70b7a18b42898d650a22197c5388b49083a2cf45ab86410a6237642e58b548c5b19f466385bd12da264c32f862d0d6714bc82d462d936a172e2f1862c87230e4409585130a223fc45a4439182562c5c1c881ce8b93177430c451d878a1b0a27ac28319f50e4633e8ea8839f3d0c0e7812d072213d428e851316b623e47aa451d937625b432183310ca637243e089570e32399c2db89b70a62319c3da44f58676073a1c8cf43039e04b41c888f909ea144c7aa8b5a89eb39bc1c889bb12da36dc1e3cdc912ad0e461e383910a2639bc478879a87230f1c3fb879b13050cf66c98674867704ac1c841d38a2626ca0e7c12d133e22ac5ac88ab1e860cec289851116b62cf40e78e9b1ea9073e71c87bf1d161f043ca87190f061f1c5a484e10c8223bc47583c30b863f6419e81cf03a6301c5ab90970fca17242e385cb1abe13b4359812b0eea29c428e8c6709e90cf62e183c3169223bc47588f11fc22ecc1ea82ff067a29c449b8dff042a086c10882d3002e0b2c04d8b570502329c29887e50b3610ac2e4903708e522ae19d812d1376195c3e087191362143c4d78ff1022a04ac0a0814d12da3a641a88983065e193463b433b825a267c0968e8f11563bf40968e8f115623fc326812d11563594288851316922cf4270864106760e1c53848ff9aca2f7c32887c10f96144c2888e6f0e4e1cec28a48ab9aca26ec4d889ad0c82143c4d784e111fe193419d896d070f2484817433b82560e1c19d863b042222aa47fc9b113063a0c08a812b1d6223fa7a1c12d1d1d2d662898b589dfb144c5ad4e8f9366144c5a94e838cae1f0439383d71a023f840be8b179362143c7f889ae933f267c2898b169cdf260c2898ab29acb264c2898ae88af717a42bd4d5785063f12672c60916b53386188831b019515ee08c845b0af53356672848e969f08bc1108d228de3192c2f4867a83d707ac0f18e57000a059c737412d825a33843784b4b9d063a3a05dc3ef017635c248cc3cb10e5089e5a78b58825b04b437881470fa62d2c6b28cd51e8504b63788127025a2c5c3ab850f1629) (ReplayFast.packedGroup 6 0xf3a116c12500ae28546e4886a80af08b402b435f9d5e36445eb4057824a015c321886b06623abc08a8ff113a9015e092864300ae194c3e087cb0e321cec47a8dd510d5015e092805716590c160fd8e13059f08ec6914057824a015c59b86430ca21f0438c8dd5163221ac263894105fe2cca02bc125024e375402b902510d50a16289897a84ff01b402541e783ce3be200cc5bd00fe01ec00c82ce845719f433b41d79fa220d47e282e3050904960eb812b024a26c4763822a824b04940eb812b04fe0c14116835f1d36331a1afcbcf1d2a28ca182c6430ca61f04298830507823fc42768e1b09b2412a182c6431a1e08441af427f9a6a075e13f81d70c86049432987c70d2a1e2c1828ec7079a36d45fc8ff10d86047c0948d9b205a114453b804d0b122a32228c513098e38bc7dc90b512a10f36763830d824e32ac0fd8d1713690c1613f81d71d8e2f0c5fc8ff1023e04a46cd8be684ff284c0ebc1d70c86049432987cb0e760c1413f830d079a2a5c4f882e501f50f3632186530f961cec3e087191d32301c4e88b931b2628ca186c27f024a075c18286430ca61efc39087c70d2a1e2c3e08727028e28fc583812d1d8a3394026883b146627c450484c706622f5c5dc836b06ea04d4619427f824a075c18286430ca61f2c39d87c70d2a1e2c3e087271856343c1e68211061a36d45fc84fb20da3fc4096811f0252052c0a688b504fe2a344f785150c9608146888a5b11de3e5c23e8c9c861b051c35f430583ae0494182830d1516255c093850f150240243ab81cd17722972186c12503ae0c1477e86430ca61f0438c8e99022a301c4e885111fe22dd209ac3dd026a0db2182c6430ca61f0438c8c2b0a9e35946da8d0f04221f2c39d87c70d2a1e2c3938bf90b8613ec83684e11fe204b408f81290296053445a827f0a2a2a3452d82050c960f0c31d87af193a11f468f8e530a0d09fe270906d0c86144c26388551282081432582ff0c7609d413f82070ae636f401741d783ae0494186845113063a3c63e85bb190a190c32987bf1d161c843e3878b0f821c641988bd71d32014c01f8c071246274451985111bfe06145e7821316ea3f845d98cc707ba0f6c182897d1d0e145c5c78ea91d4d11b65ff861e88a3190c32987c10f2a343c7e883cd17f23fc42dd814d0282052c0a485d10d862fe483684fb0c86194c3e5873b0f8e1e2c3e0872708da145452d897d1d0e1144546446da0da190c32987c70f16144c4a88bcf1d0e25a44af897d08a3113424584511ef631346bf87bb1a4d0c360eb812508da31f42fb86430ca61f2c39d87c10e4e1c645eb8e99007e20cc66383d71a022ee475f8409030203e406e830d02363b24388446d863a16f432186530f7e1c8468783cd04222fe47f8814d029609fc13a858b048238ac1b582cb0786353c4b441d7824a190c47086530f821c9c0a3812d024e27ac35f81d70b7611b46428e8688db11b45e789f117ae190c32987c10e323a6401f87bf0e420cc402987c70f161c9c3098bcf07ae34045dc8ebf06d628ec83181ad03ee14d460c8bab08a203fc7af446d9fe20cfa0ebc6430ca61f2c39d87c70f161d4c5d98409034e0f541ed83d70e46297457d8a09115e2c145eb81d70a52113422882171e5211b235fc1270c86194c3e08531079a32ac7f884d92096296c2878a58824b1afc092812b1fe2269235fc1250d7e284c61b46bf824a1afa509c6430ca21f0438c8dce8d7f30dc1e6887a8ba7084448041319ee61afa092c125024e174c0fd813104222e7a2e9c12703f604c47f8821117ae33ba092c6430ca21f043ca87190f06174c595853120de084409285331425174e09385d30a1e3fc459145d38c860f3468782110a1e04942e94efd8c86194c3e5873b0f821c6447a4db5940625ea5fdcbfb1b693b8672e81949da704bc0908d9a9d7707ec80a812f02423b1c6cd4ea989ba11447694901920202fa748cb9119b237246f04e838a2628da4cdc99b0a262bfa733c4c71f712fde2c4902c978716345e14a1394ce2fdc5094e398a2625526b2c6431ac911962328c529bc3259c2898a4e9acb359432849eb960e34d44f54b07944632045774a3d960e28f22e9cff114c917464b7851314ed114629a85d108a2158a245c5350ba6122a6ecc531153d27ae0a383cd13d5373e5fa8d911d31370e2c6855c9b27061407d4d9184221ef211ac2351363405476389b103f521564bb83cd13b5153e5eb854f10a922d62e390611f7113461c588b4824718e409141cf8b76073a1c1c3f7070502ee1f580ba80af0f4402b40e181c21342280c4b70a0132162dd8d6c83bb037c0ee41319d7604c202cc1c300b131a61d68c6882170ddc0854a9989d6321207fc0ff1531224e73888928bb703f42ed48b58d0222d265bc025196d360606e8f189acf06a47b34cb98c7e159a0eec1a903b92f0e7638bc2994f1d846534ca5994a32e2026c645009927d66e4853113f227d43208d9e960f02c45834d658f821e543c18b4f8a6241bc54fc2110a6515ae5a78c008a67209c54f8d86888311042998550879b195c3e087190a6221521b0c27f0ad609d2125c631049508b61e6822d07260d823d7c5c3012a1eba151c2d305a20c44151457f8b16178c2bf86bc9a4318e427284e31a420d726b1c09900950d5e1ab84ec9abf143c6a6c513138d))))) (q (q (q (ReplayFast.packedGroup 6 0x30525d5cff115e515e632e8578974f152482a451789c2145a47bc3d111ed2e7e3368e0284ab151412a4b958a8242ca0e7c681039d140631a850096e323bc66a41eb897e07aa54cc121153115d6095857494ab41f452a4b5f82563c8a3e1c0df1ca114ae2d8852a82e701fc0b946178f86185a59bc1c517a500f60d1803c96670e540f245af83da107a2d0cbc50b4216ba598cbed17592cb61e48e7d10e52c661498d330ba92c1e1418a5a960b33cc4f7469185ba1a42569c3c51841035606a8d72959319341a083f9185a130c1be9079068213844778c6d0a7a2b0e7718ff09577093482a4aad89b636ca214c1e908512a8631a8ed309d92a7e00d812f03c109561a18254952f0fbc3268ed8949b19fc7234a478532044a51fc5dd0fb928f63df8e8b0f8e1e2c2268cb906ce13e2375cdfd1f110c2e16d840706150b7e16f86ea947707140654391872242ea50ac035025928361ea8d96941726b447649f58c9a0314200833c93e338542f748e9880223a24f5c0b31945279e32d90ac93af12cc2588678873715041cd49b188f6032a4d4c29701951bc67308fa88183030437885e91ea117be2f785ed0195262633f83f11af91a5e32183390d2d260e24089430a1618d43328ff49303136c67e495f92be2b0c3228adc92bf191c3248b7085f33fc417c492d92b6143c4ac490d9abe42da469c9d70a26143c4e648b99452143c51948b3935a188a447c9650a2628e2236c093092904ae69a812a844716ec33e85dd1f1e26b423641698a4205a45ca412b82563fc411147e98cfa1fa45d3868e9103007404f4487890e04b2347c67d0bba1a3c71345ad8b5a169c2f790428447088c62546bf8d7e279a092c25705ee049242ac3d714191fa67228ec30ce91e662ee867d0c3e12242d345a18b421e623ddc5211a111a3e7c386728c032efc0228f79013e123c05b8bae872726b4247422382560e4c11185bb0c0116a66ac85a88af3196c30f82611165146e3f48ed6890b00bc242857887b30f6403f843b0a3600ba162c2c501950dee32683ff049e0dea119c0870d1e1ac2111c8550466088c3dd839302563a9432e887f817a348a42ac7bb072604ac79847fd9f72335c49647ed8a5e15923f5c4c11ced1fa631a8d6a8e2334043888e2c8f770cec02b85b5072604ac300479997c619d2345c5b50c9617a46ae8e5f0d151d4e19c83d720c51c461408155207d1bbe1dd86af20051b6e062829d0d5d016e260805a8d7f144c5cd432d81ea0cb2357c3b503860eea343c0c904ad18066b686008c0718c4276432d9a620cb2300cd2109d9174632e8497092a26ac0778e9c8b972f3424a45158cba22e424b42a18a8e0a8428a457f8c0618021acc3590c3115ce02b8c4a8a2f00ac28b456b8a2228ba2a7c5470a29145e2428b388a2b11fc7ca447788ee10fa245c50f170d121e2c7836c88a316d424a432186421bba032cf2500ca033c65643d98b5216ac040843a8643419c19043cfa08a10fa1e6c57120450f0606b81de832f31ac0cb90ed18a10db66298e0d08ce38220cbd0cf032d0d767638b5e86af306c32942f983f63b1c2df8d17177e011c6918e13013e02dc07484871cf10bae3ca8cd310690b3e1a08e2119bd0aae80d82051a0d08d605f882705d63cb2115c64d0455048e32682530afd015e02b812310fe015c0918ad30a1e049c7f88ac8845b0844159412585f219d2091c123046a04920d6c9890a222b12092c125024504c60d38ed0824b015c32b87c10e320494098817d042206b4527898916e6144408a8ff1158906b6289850f12ce311c4c3417d9d8e07ec80a811f0252366a098c127028e07ec7f882110262143c5278f0f154504c65268f0f1541049676387c10e32384c07f81251dc6045429e901504220d546f0412380ae04c40958d171a6a2e443f685310d5e048c108839306b904c60be80570cae1f043df8e91028e08b40bb8127026206b2116c4fb0a1e2f547738d0c82631c9c38c822d14a227fc5528bcb1bc6223c14180f91ede046c1ec8130845b27d47f88a4c835b2abc4fa8a4682fb015c15286570f821efc3c187190f2a05f45c88de10a621abc7e8822d042a086c440898918ce14446ff8abb0ffa36cc73784410d0e075c3ad8f6b08e6128c155417d82fa195c3e5873b035908b6289817d0cae1f2c39d822d0c8226143208127180232c455e8287842224da116c50f0a2605f432b87cb0e761f043ca87190f061efc15281ad172237843f487eb130e14c43578215043639bc6338d9f0882261436d833703ae1a1c237875b1fd23dac28b82aa835b049c1e8907d0ad505f632b87c10f2a2ab455785130a621abc54f8980824b0b3c6c440ff824e361c8758d171fe231d202bc057046a049443586430ca61f0438c8bf504220cc4757811503f6015e07f822d00ae049414389dd0c86194c3e5873b0f7e1c843e0872706ae275427d899b06720f5c6808e2d06d6102c1b681ad02fa03f44b0815d01621b5c60b85ca86af27540958e9709c20d5c48642879a6a03fe0928057045a21ac07f814713ba372468c40ff97ae190c32987cb0e761f043938a3d0c86194c3e087270f7e1c841988eaf17ae00fc0298dc9042a20fc50583d71a0238b41b5869306da06b416b82870f321bfc29780ff1b6508b60928b2d045a144c4d4422d824a2cc4116812b11a6) (q (ReplayFast.packedGroup 6 0x1f5e29d8ff48a2f13842d9853b11de145c3eb8cde909726b468e45a98786316a1e4c3c9152d0fde4258cd084730d0418e85bd17e6362c494829301220fdc2d4854702c610ec389809704712c660ab8dbe960f41a43f283ef0892395c583852286871f94291906885930d0c1644b079f92317a2d0c2530c9a2f8c77b85e90b6e397c12585a0960b11fc6c341139fe6044a579c219185517ce12983ed08920fbc19285f288a7193c129845285d71e343c782eb0f5613047dc47a78f4e399a1a9c21106a52b4672f84948f4f1e9c02644c38c9a130a4d8c34107f2362a164c22105910a5e2dd85a91ab20a5c4d885a689e713cc24a4abb84f605141bc4a9f84a6302a192c1ed0649212e2e2884a94ef0d0455d49fd89c227f47f88bd918b23b8a229c58b08a50f1e1e3857a94ab193450e8e2707b228f620089ac9407025c54f49d380da274a0f3c12703cd27f62708e2118b23b8c27649d3813604a402543cf823211fc1e749a98a9e11fc15f8494931b19f42ee8be71c4e19cc0e589ac827b100409e44c387f2130a4bfc07f1a8d030625a897f11c203024c1c12714a925fe06084b50cfa33dc060842300ae12d436cccab0ad718c431a856a8ccb0f142da8c410db217262da847f091d0f6633e85c880d33cd403442918522209a060c12b0181059624085b51c923dd47f4898320ae19940b2829107b11bae110822f0de61c4a333d06d13090bc638886670db1030621180570b6a12d42a6812705e20f4404e86eb033e2f1467380c085e312d421180570b6a02f40938d17130a25fc32585e91bba2f14345839b148e0bc423d83c5176234124c2c5b509c21f4c2408ff31286244c0b2843b1fea19ac638497f8a9a04b421186570f961cec3e3869512fe37244c28a7f19fe29924c2c96d0846143c5338a91149e2a3453b8cc50a5e136c51e497f960a1f0438c87bf13fa143c4fd8a2b0a5e2eb2375c58f0dd6053c0a590088dd702741528e1918a61bac657497b8b6a29320dec4e10fd5002e1e5812703d2002c0de87e892c716d423d84b3091d25867308ea1069618824a9c12f1a09113e63f844e884712d40f484b50cfe0f2c4a983950845254e25a867f0d820fcc3f447eb8a3e35d23f4c3cb024e066c6ad84ec8be3147c2f890988e2304648148299005d10a61e5839508511b665838d448c2f0fcc1f886811ae238cc31785de8ad71fa40dc452b8b6a17bc6fc44b58256258402b8617096a1b6432186531b922f5c10889670a56256c3e386950e2114ae4b080570db212d430b8bd70422259c3a681151b9214ac3f58ff10ad51fae32186531b922f5c3e382110d2a259c4b1871112b51b6625a86170c86258402b85910ca62f5c3e087bf0e4e1c8481a86d91c360f5c1b58e2d0d663bfc34946d992c2269225ac6170c862584295865300ae12d436c8bf90f8e1a545018711890216d473b87cf1ada130407485fb0b8a3bac80885ab0a3e26a236cc4b50c2e190c4b0852b0ca61f1c34a805712d62fe44bd84e912a21fac71744b592c2185c02b86d90c86194c3e087270e22144452c8a6507ae12d468047118c86194c3e087270a26296c3888a668db3185c321896100ae25ac4b486530f821c9c3888bf88c2f25846f08dc900ae185c36c89370422254c4b3851113f5259e2da83c3052608e404d80950a9e01ec64e8ca50d5e22142f7847b0b55254e6e4896100ae13a466c46d992c2015c4a984e90359185e0d689611bc2185c02b85b509022f142898aa30d662b4230bc97f035a258402b85b509022f14359898c8a57258402b86170cfa14ac1e1829316323e441fe83fb08f6088a295c96100ae107430b82a50b2214ac4b6896713a6194c3e0871915e626141988e990a26194c3df87210f821c9c2878995137a38b4680836b026a312407c86d8930b258402b841d0a5625b44e986530f7e144c4bf8985130e263426d8bcc95e7258402b841d1349274e4b68961174226943298eaf0f821efc3938c1913a641945798aed175e2bf24e9c9c513a62ebc4df4c1995462b446448bcd8a5e36ca4b3c96100ae1074295896d179a194c3e0851312cd2f3653f8a4f12e6299c52d864302ae194c7468d0096b708e45e6809b193924b626d8f488c4b14bc60c461792c2015c20e852b0c2e24b43128652925b2d6c3df896100ae10744fe851312592d6e4a8851313dd185e4b08057083a37245fc441d8bba10747fa86350c5e185c71346258c4a32c2583c299194925c62a6812c92c304ac47c897112c237244c0895a92c325c46e489610c8633624b0c96112e237246ed8e39140d25c64b88bf913030fac1df867f16b63fc24b8c9710c8637824b8c96112e226024fccef31f8926063298bf90f8213843ca84ed1f8a11bc121497192e2144c58389ee92e325a414189508c4b1904321862513f1258647c89711302372474189609303372433f85b5213a40d44ad497190d616d433f909d12df40d45fc496792d2259c4b8897712de0ce44c049fd946a27f45108baf144d189610c862492c321ac6e48960835b06b42898c3292b730dc287851112b530de513851312b130ce287898698571c348374c1b8cfa2f9a5d3c347174d301e1ea80a897db11bc0eb4be78b62417a5f1c64d0bd2094c1cd4bd39d1a3aca5e7c64d1d792f366c58c11002d2ece2a08d06975f14bc7494bad98ce) (ReplayFast.packedGroup 6 0x67e0cf8281176d122e0b3849287cb24dc30482c287770ccc32b902f10522322161c3750a520b0a18ccf170e2e3c0419983d1104e02fc14082ff0742217c0aa81cd1f59030e1eb80c2861f1f4c0a3430596a626cc2ae429197fe282a0cec1851b19061e118817c82cb27c42fa40ff81fe05940908b050a761f6c70a823b052200ba0b2c0ff1c2a0c12089c30f02ca2c340898187028d044e5cb816502262c320c3cb9702ca2c3428787d3170d044e1e28949013a143c5c3816709c22dac70b83bb051e044a0b2c187061e0f9459a816515ba0f5c09580c3153505961878187072e02740b2864d12922e5c2878b8709d2385c2708ff3046a337c37840c38186045478b87170e323c0439a88f31edd030e04e83d12012067c0e680c282cb0c3c0c38b9702ca122a0c3c12b15360f9459a8a410fd22e7454a8f0f0e3a1c6438586950e6a0c645d283071c5203ec15782b510fa102414081cd030e2e8c0418add07aa278c0ce85c519a1067632690ad0cf6196432d8d370b562cdc0ce431982562a6c3f48b9d152a3c3c38b8f01148219f4296881117460a0c18c84471edd20462968a1d0c9a19f41cb85dd0b62389c3fbc7f50ce6100425b82228a5b04ac54d87e9173a2a5478787171e021c743c38a4107ca2cd456e8e2d19020a045d181b90a5a154a3f4c39702560f943f48ba518e62f0c1e947e994820c3c1f28b35060e04ac54d8949154240541088f0f0e3a016e3858695056a38bc041805a8be73c5c6c88f0e890b05b424243e591f20f941874417877e3da21f2cb971292143c5c3898506762e5c2878b8707ca2b745d18147161a105c3b88b9c882f29041418a9b0662138454a88830e521e5c4fc823c87cb0c3c4a48918863329041418a9b152a3dda187c9e30a262e5a12fc4b10fed07ce2de81f28203299c548830713dd008e095832706320e54408802304e6097c13481450aba040455d8e0d1a5217cc6ca410183d204041e5814b0342105c1878f9b0cbd0c3e1878c3e820307a41e5814b0335008e0f48ccb00460f940e587e880470e540f48ccb0396040401144679c1e31542338e0a902312c4408400791fa09cc12f82691b2a36bc0038e1091fb31542b08c5304c2307a472c59108e904060808ac08be73b9c2f984c714922ad22f9cadf08462b622c4ce150be616cc70a8588858b0c5416248e3805e337c49e48df877e0d047518872844f2d840958a75044e2bac19988df0422232246fcb61025a04ac53a822715d60ccc83a8b5d0c7e3eca113c8df025a2d644dc8b6111fa089c4718f5d00ad238e1e28c5b09fa058c1afc89306bd089e5ac89b9025629d45b0821117ae2adc27e822691bf04b45ac89b90ee319fc3b848bf973e051a449cf5d197d0d7e2df8d9b0ab50ac64db863a84b329b44728971167e0ac4589835f15620e2412c47ef871222fa1afcb47151e2d04323833112e20d7c59f47bd8b720fac33f83270fde30344a28dd1071e0a7444942b1856225c459f88e50b1a14fa158c2b116862a3c5a08b450f7a2864183805d168d1ef65478b410f7a1c7c3e58eb3168d1ef61588b43080a2a3c5a087bd15ca0f0c5a387dd80ae30a466147bd92e22cfc11887bd1e2d0ac66198b45151e2d045a382b10c7e194c3e3869519a230dc50c42b192e22cfc5478b4111c6237c2e287dd050230cc5a285cf0b9a30dc50c8b47060e18fc329869312821f043e387cb0e0e1a5439d82b119ea03ec0688bfa986f25c46378b3e986725c459f8c2b8b1a3e4a536c12b14d92a3e0968539168e2ac40959075204a29b2524ca49043227da11dc23b045200ba10fc0f7043d177e64e83bc8afb177c5d9864f0af90a7e0a3829e8afb177c5d985bb0afa18d46b68a8f09d915f62c582530bc615f25d9c42300ad177e22980c08aab3fcc5d943a5986616c460c81ff0aaa1dfc0238c410f9e12543028c2b074a177a615c0470092006c58b901903c2207c40d45df89a61f3c1e28c2a8aab30cc60c81ff18e6155433e8d0b0bba16b469783a50bbe30ae14d8c770e5d30660ff8c330b6230646e8829a983330cc40f83c503fe01fc60c89ad1856057c80c877e9867051c6954c2b98e634bc1c74c198b7607fc1ec87cc8eff07fc095823e8b5b1f4c2408d870b591c6e49486371f4913a604e905909c20c14709877e87d30f0c274853b0e360a4c3ed854f194a32744948ef11c6e0fa25fbc2190256294a5f3cf8b10211ee62b69044893312643dc4747875e409a253c73d0361004e363874709e2129c009811c967b00dc0318d8301ae35ba21cc43916790e6e2f4839a97b304bc6b14bcd808a3e325d8c029003608fa23bcda7094e36b217dc2fb0c35116622c8476975f18d43ed8c7e969b3dec7fd845d086e141a583cffb1a7e123a2d6c5bf0a763d7424085ac952f287454b83ef20d20c9c5a688ec959319443e386950ff915662dc858d128a15645a9802e8a7f2b2429f902c917f163450e832707de41a45a688be95932d4c7718308916314ec5fb85888a2f0f2c54b4259952e197412c864d18f2246428b42598fca41a41f78343160e09622c4c53b02fa32d411b8c7f1a460f3c77145178a2e2b2212cce570392096445845398b1214e45a98d60959316fc2708cb519562b0c5648e208b43094c5f185e91dee196484c84bb0b412eb615089b31eb92e863ca900d10d5))) (q (q (ReplayFast.packedGroup 6 0x92c6a480a30ede36ec0ae8c9a814727ac0518c9b009200246d281d901aa20a40778c1f167a1a6c39e8dab09f606c46d4843508ad092e6d2882901de01240ec8c1f167a1a6c39e826f001236ac059810f02e21bec12540a39b4a20a4077804903b2307c59e869b0e7a09bc6b480091b5602cc0bd80a31a9236a4087817109f606c20ecc0491ad2038c64d81d90306052c666415d81ce367420389eb1b4613ec085815d01fa344a137c1771b4a03bc6d5826f183e1d540498c9a84df05dc0eccda5001201246b48105105203bc6d580cd01da038c6ce8c9b0ede1ab435886e30eda20346d886711b46101c0ec4105834e06946d1810b1a25028e0c180a2815f1b546a440499b4a02bc05b80b51aa636740598d41193603ac60f80090c6618e441480ef1b5603341378d490eaa239c0bf82a5055a33346c7810500923a845af842b0a9a4352137c0b3016a02dc6a08c9b01de36ac0578d531b3a03ac60f81070d9e1a9c39e89eb19ce092e27d824a820f002431b86330c7202d415282a9020d092e0d88da8820f30946cc40e1983e20a479740a38146333202cd0031a91002600480591b4e038464d810701de36ac0768d9d1052092c6d885f9101a089c3b2861d0d5209ba125c05501de36ac24d860901d635a40768d9d00e63604353826f1b5d05d64b88444820f038464d80591b4e307c0778dab093620a406687f900621a7435286a90eda021c28984ca81c320a407180e5183e35a479780ef1b5601646d3849b1052033434d86a50eda1334004805901ca35a40738d9d01de36ac6d3849b00aa20a42fc8db10c1203661ea84071b02107c46040d581ca35a40738d9d01c6307c0778dab1b4e126c02a8829019a02dc05a80371f6a018c2af869b0d4a1a7c39e876d01aa17dc2fc8db10ce217d46d18591034e3c4478f8d990b4a36a206ac0ef1b5603946b480e71b3a126c02a8829019a24546d48ce71a9201d40d18d811ebe368c3388db080b302dc0048daf079a3dea004c0b7001201646d38daf0f72117c125856880b336b402c8da9016602d405b80ef1b56149c6b48d41193603ac60f80f11b3a127406a82a5055a0aa46c78d991c0e3f4c6d8859105ba17e43bb85d70ed5035605980b5016e03bc6d585271ad2350464d80eb183e20a4473405981de36ac2938d6901e2367405980b5016e350464d80eb183e1274414843100b21b3c35586a70e961cf4404851908e5016641480b5054a0ab41548d8f1b323f4c2c884750fd21d6a004cdad0012369c02c8c9b01aa35a407587a281ab01cc02a80ef1b56127441480cd020e03840778dab093a20a406a8c1f01da367416d82d71b46366442f87670eca1d2c3ac86a901b236a42188809203a11cc2788d4909f6344c1d8817481b3033405a85a50ee6363c0ff8fd31af20a941d880d9011503866d880e11b3a03b43d1410990521fa2083cd671e810386039805501de36ac24e8829019a0b742fc80e10f861d943b18d690d521df47b889e501d606cc6d18d49183e344c018810880b3038c60f80ef1b5636b44148da5093a3cea004c0ef1b5636b424e80091936038c60f885f0ece1a7c27b40099b5a03bc6d5849d00121ac43b6885e801336b400480591b5210d405780d5183e03b40758d9d1ad20b7416b8db11b321694736877309de363c666810703fe2afa3f4c69f0ff103660bd8d4880b303bc6d5849d1052217c3b387650d3e1d6435480591b3a039c07687e9193501660778dab05b60b5c6d18d9901b2326c6d281b10ede13ec27f817700b2352206cc82901c6036460f44f79b063692004c0ef1b5636b424e80091936038c072885f183e35a40778dab1052033427b485f905203bc6d580cd099513de02787670ec61a7c6b3800300c500260778dab1b5a127441480091ad203ac27b8c1e8f47307c06ac03101de36ac24e88290f45002603980ef1b5636b424e8829016a217c39e8d67009e00040048c1f01da367472f8da901aa11d415282ad055216446c78fd31b31217e41480ef1b5603347a048299b5e20a43dc8db101de36ac24f8829019a397c6d28da908d201e460f814f01da038c0a28d691b3a326c689826f05ba01440d28eee905303bc6d58da71023118c6d244ab9e4e12960d2827d828a344a137c77304de363a077c0e901de326c60f8f89094a36c4077827d211e1ee46d740a382ee05ec6a48103014509f62528db101de03cc6b480e9193603d44088ded199a12ac3dc827c902306a40d38dad0c1319c46d144ab9b4e1a8437184a51b6203bc60f804f01e635a40748c9b01ea367406684ab094211dc6d4867119ce368c6a484071f3912ae34d80731b02368c3388dad0026050468944a581de307c0748c9b00620334252908f00c612946d384a9095636b407a8d9d05ba03bc60f804f01d2326c03980f31ad2033434d86090efa068c6a444a5895636b407a8d9d05ba03bc60f804f01d2326c01880f31ad2397c6d484a5197635243048f88895703d46ce82dd01de307c0748c9b006201cc0798d69019a12ac0d48f288fd31fe460f46098d3a1aa434d80f51b3a0b740778c1f009e03a464d803100e603cc6b480cd0c1236043be8da3034a344c084c1090112021c154817720a23662304c4a51b5214144f541d386720a0c29a87331156074a296c2191e1513a633e8d971822186a249c21107c1) (ReplayFast.packedGroup 6 0x20446d54043800e36b40048da9006e369c21884a100aa01e40108ccd000212c426b85f7211e12946d786150c0a36746d880dd05ba3c9c35d87590d521a3423a84ef0b22423464d80430c1e0b0438a809f028e3b0c6d14007800e36b201ec021199a060c0434007801236a401b8da7086212846d2804f08aa02dc01e80d701ba36747998006807b02dc25880091b5200dc6d384a10862369401e86df0d921a740108ccd0082015403c800100c6307c2528f2705aa051468980f7026e033403d80cb04be07146d18d4907b63c12066c001016e12c40048d1509ad02de0048da9006e369c25084311b4a00f43b2869d009e115402a81cd00f236ac59e80df122a307c25585f70abe00846668041001236a416a85cf1b6212fc2fa8591025a15346e0404f801236a401b8da708621d2401ec741004233340208174806f12ec018c45b086e008427640099cbe00c464d80091ad200846668183010e3694020803d006e307a018c0cd001235a42448dab004233340278d4900ea068c0bc80cf01aa00c405b808100020b5406581cb1b460ba417082db1b6236742d282bb11020a7206ac021199a00246b4804f1a9205e40d18075006202dc2448dab01020004875819b078a033c16a80cb0396368c17482e11b62169472240cf8936015406f85291da1013e6738031891236ac6d28463093600246b480df1b5a149c265876700621d2c0278c1e816f12246d58da508c6126c0048d6901be008466684b708f236b405b81a90a4e076c265817702f21d8c6a48013124e344a05bc0cd1b4a1b8434f8d83183e1d2c6d6804f80ca3cda004c0b7193612246d580cd0012126c0678da5029e307c6c1869b0d8e1a7c06d804f000204746d68ce71d3e352416a807503561ada067c021199a03dc0044037a11e00da05bc14f016e397c84740b78042333405b8d4902fe053c60f8da5008200da05bc073004233340a18d1301ee37cc6d681b3016e206c16a8e5f1b4e11dc2788edb019e034c068cc1f1b3a09cc6d740b78286344c6f98dad0042333407b8da51b5602dc066ce5f1b4d02de231849b015f047427886d10ea23df2051c021199a06ec0e080af1ad1022e6f78062810f022c0108ccd029e35a40a28086811736ac60f87551b49021e0c180391a2603dc7668021199a1aac2774069804233346c28deb0d9100f624480691b4a326c35586ad0d5201cc0688edd0dc600f46a48f0d010d00f60108ccd01f239cc287803c810f021c0e285051e9902266c28d12810f369c02a8021199a00046d68477035201947938d2505aa344c0e08e9c80c300840308ccc80d30084666848909de326a032c4f104f901660bb8d4a8093360c79a8498807736c416e8d9c806f1fe406783808063037c0344021806236ac6d2803b0296307c01b8d830d3a1d0401084431b4e10bc72f8da8807711a40a58c1e806336940a58c1f000205246b48031211e36bc2578c871a7d00c606b803700c61a743a080210886369c2158e4c8013050c68940018002326c0718c1f009e039c6ce80491b5a01946b481a901de36ac29380a3093a002441480cd016600ec6cc8031054a3cbc185869b0d421a946d186e30eda1d1c0ef872d1a920c0c4f2403b809e06a424e88130d3e3cba018c0011936038c60f804f01ce36740248dad00ca35a40d480ef1b56149c24e80090c6e18cc31c80cd016a082c14d8c25075a35246d18075080e1bd2000c0491b5a01946b480ef1b56149c24e8829019a01cc26587650ec61da435486e300b207740438001007600c46b38d8f183e09a46ce8301011501660448ccd00ca35a405180b302ee05ec02c408981de36ac0248dad00ca35a4293849d1052033401c81831a36021a032c0491b5a002405b80b3016a35040788c9b1b3a019466680d50dae022415282a9020e36646a481af04160a6c0bf80f91e55022606a86ab016602d405b8d41193603ac60f8031019a022206ac0b3016a02dc6a08c9b01d6042460f4065814601246d681891a9206bc00480d5040202cc05a80b71a82326c03980eb183e00c40788d9d01de36ac0248dad093a20a43fc80650d3a0b6c16b86a91b4636641d6829b054a1b3a06ac0b3016a02dc6a08c9b01d6307c01880f11b3a20a40668d8f08361fe2051c049001218e427d8509014605dc0778dab009236b424e80090166043c4f0816f1b460ecc0da8d9901aa326c07180e701ca307c6ce8d690d72149c20386e30781035600480a302ee27846d1810f016605bc1d98d99009236b40da80ef1b56127406680d51b3a03b460f804f02123c4206ac009014605dc08780b302de0ecc6cc807713c2368c17080491b5a06d40778dab019a036460f80eb1ad2149c06a840703bd03660778dab009236b424e882900623c92051c8290146326c06c8d6901d6307c07081431a26057464681051a9105763f486d6820b03c46ce80eb183e20a4083870481c301246d68009035e06cc0da8d491a26368c1bb901281b301246d681a901de36ac29380cd03b603560248dad01de36ac293849d1052033437240a381de36ac0248dad093a002441480e301ce039460f8d9d1ad2013c051810b1b46101c0ee80d90db9028e0778dab009236b40728d690a4e038c0668d1320761b8434f80e08093002441480ef1b5601246b481051b4a076460f8b3d006e1a6c34e86d30d52)) (q (ReplayFast.packedGroup 6 0x21ac54889ef01d20404533864f01460a0c32b83750f82344426087071fb6020c5f440e99af6218c31683890a2e03965fc8a8b10d614c44f780a30506138444b87970b3611bc81940e19af62a3206dc5e9023103662c4886a81ab028c6db863f13de035454886530f8216245d040d590c61fba068c0a3151a18fc22485c51b6e27bc068902110d63f3427a40d193de14bc31f8a91019a305c674886a819b03345498087019f13847f887cf206a063c4a140cd92f62fe205bc5b51cea03a43e740af87f20d042d18ec118b5029627a8dcd1a59028e58180a30256296c0528a13154502960518d7b01462bf40528b010b1a2c0c31f86510f821c642ae82110256296c1aa8115061102965768b030c7e19443e5873b0f7e3a2c3e3878b0f821c6438383630256296c0518ae9089a013457f853b0b124054570821104620d3c1aa8a070c560c1c07d84f90dd20ad2051c0a502562bec52d8b0301822ba40518997114e195c7f68dc90f82086c70d87830e321e5427084411bfe13b481a88f117da2bfa052cafb160604ac0608a5b0146265c08a85111755028e051811506262b846e48657140e1f043e590090f061cec0e68c01081e084417f906f21222bfc14688f68147028c1898ae081472dcc6e486570422281c3e5873b024e3002050ca0110aa285a047ca430b8e2912045c5ef119d01a60348a008113017c770408791be108a033c3e707ea015a032c3410721018e02f83d280c312a42b0907680bf19f42dd90a70063107402c85bb218220cc031803100ce01848558f0700be162c04386f100ca30c43bf40878c661dd202fc06700c2016441985bb2182018c01890ab00be01943ba405f83fe017a030c06720da16ec044808709a6018432f408980ce20cc031906d00b216ec860826b04ba197c2708c310eea292c286877f074e022430282fd135902262dd866b06b1019e2dd90c112f9018e031907317c21562031c5bb10660164112858d00be13842c68b5300b208dc84385bb1ad632742ac816d0a1a0ef423c81cb17fe0bec14840599b86016403185bb0902146c81f8fe50b5612140b585e11ab226b404740638b76018c0338dd1183a021c83689ac810f16ec247406797a216ec0318067091d01a65fb8ada80cf018c02c85bb1066135430a8605061e30740f7906d09c201044d6850d07f6404c17e826504c613cc0a9406380b216ec860808108f211f40ca850500c600742ef867103962ffc30f83fb135901960ca86330cde0ef2031c47d01022b0a030c5bb0a42374414840598b760164240847d00c601847838f810752162c032863b20ba152a032c83300b2120423c85bb00c201940c6847d00fe18bc290866b0c3e135465b8ac280cb01fc2908bfe80c716ec41980590902017c14a820d041601fc0308f070b7614844d68f3f0c310186860819480bf0a7464587b280b316ec32f83ab1f55013e2d68fa080932a441428a910a1e30245434041943a19f42dd861f147a42b201eca1d1b2e16ec20083928077270c22689ba806f0f4404e819f104d00ce31f83570ac900c6016801f047d009e3ce8c548043084486640098b1a1ef2003c2cd07fe19da000c001006236940108c1f000200246d484af097636ac6d684691b06012412c869b0a32129a000c0011ad2050c00380218002053c6b440078042333460f80331a2603dc0048da91b4e12840008d691b4a423c0578dad000e36ac72c84fb1ed61d6c34f8066800f00046b481bf001236a42508d8301b61a6c3528fb50e7a1db478f81b1122a171c27d8cdd1b6100066d28001007a326c0038dab0a4e037c0048da9094606a403c8049183e009c2318daf1b4e05141398d131b3a014434887b91b61009e06f84cb0ed21b8c02c81da800300846668da50082001c0048da90002352407c817909fe004e013811a8003004c0048da91b4a10bc0108ccd0082001c25181a900f2000401b84d7095e369c02a803b0d6e3b743a18443211e051403280888077035c06e80d0806f0084666803b0382344c07b81f9193600dc06b80dd183e36747c5831d03263bb201bc021199a03dc00980091b52001c25181a900f23b6c2788036807700ec01080439b7213b201dc02109da342c6ad402788d61dea009c013183e00ec00080431b4e393416a84af004e032c0278d490386368c16d82e900c23672027c013183e001c0a28d13014200246d48da5085e008466681790bb61d7480e404380ca001a009c05f0012004c8478daf095e117c2b685711b62357481182e905c6368c6348d98802700846d28007002600de6d38d171c99004e0108ccd00820284031869b05aa00246d484a300023ed4009855f1a26010c6ce804f006e12cc3068165025900de6d885cf1b5e00dc113404f801236a40e0882d014500ee0508021199a369402080091b5200ec689804f183e01a46d3908f011501a616a8001095e393422f80271f3236bc6d1856d05d236c2030cf331b61013e01d827c8087000416d82d705ba368c6cc8db100fe1cfa01dc0a505aa00246d48da5085e00846668041000e128c0d4807901ee36147a786c90eb200ec60f80691936013c6ce82d70086366401b8277057e3064776404f83e200246d482691b1e07d46cc82bb11ca0a72021c00105ba3d5c6d8403b9cc61a8403040378c2a181401d40079b5a00dc6d380070086) (ReplayFast.packedGroup 6 0x1402b807300ee076c41281cb119a14ec0b5870902ba0aca0edc34d10ee001402b807103b6233407f816b0e520fa40db41db818200120e9c00503de07c424988cd018200f4412812b03b61fcc00280710472114c0e941f191a207d43e087270f2a3f440fc88cc83df07bc46881f1119a07d43e0872703f307e409581b683f3076c45f87f283eb195c00241f1a0de1e147e841ef800a01d403b81ef119a0304095884f10a62f3c44d41ef83ba076c3f9807500ee214c44d81eb878a31ca0edc5131195074e4058bd3036d072e0398077198106de4278613113506c646585130fe504be40785131255001600288150a2624c2002c93103b604bc44c800509fa22f2002c00511b604ac43781b1108a01d403b86130396214c393811504221cd460041b19262076c00288db00ea01e40398077025621bc0d888bd0c26214c395821104321c2c3c8893f1fb6253c1f087d51ffe25320d8c2a5061d04be0db893100e2074c42281eb117a143c48d809d0eae385c0b3812f024206c20f5c0050186236a0e9c00511b601d403b81eb117a1ccc4298307042208644a7893f17ca0f842c6880b129a074c63941eb854a24c40a3850f0fa6246a071c07101960d8c03a8077115a35446a080e301ce0dcc1b887a083bf24a4149834907720ff404541dd8256213a002c931000a076e287891a839724d430941c18a261fc20dbc12b10dd001649880050a262052002c12b10de001445e86130e561c2c03980770ee224fc2cc88f91089001633f83bf07d6140c289881502ce2ae40db89050f760ee433a800503d6169418f419384a2391c0dd403d9b92070409586570f821f1c3e587830f2a1a5439d81930a1e072c67a80490cfa33dc060864d143a00f47c780b6807b0304095886b02f600f42378fc5106a0a9c2e28a0d081100f62dd8d6d1f0a04ac01e81910b8a13d452c41cb8382143c0e5812b181229920c9c1c10cae1f2c39d87c70d2a072c095819312d62fe4152812b19ea012402f81d987a63e120e5c6570846112409585c5038237240e580490f8e1a542a685fb098e04b20e5c4231b9211242e2812b0326408443586570f821e5467d84f50502402c4348968838304ac6e48058832737242898192837f18147a2407f86420c9c1f7807f152d06ee28987e6833f067c02c41b5813a172c87541b38b7a3e0a0d8c02f193a371a03fc07b00fe01f41cc8de7104506be1f783890b0106ae22e845f005a1a1a0d4c75f102d00d601a8271032d068e0958048833f3c5c0514193825601620c6c8851b8905fe78780a282f336fc0bc8f1682f741bc435417586621f4474c416d9be21cd43d48cf482d7190c7ef41658a1e028a0aec211202904de17980b6826b1d5c18740e981d215ea08ec54308b1046e2e189a8821f152453b410d80be2ed2084c1ab1919041e763853e820b16c41ec410192da257a075c1c9021903a62f58f6081cb1a8c85c40e180fe291a06dc5b10f310356324813481a331fc61d4059819a23e402c40cd9526034406a8a91019a2a2c02e8a8d00b2218c06d8bf910f213847908c5904223fc40708e211dc503860de83c30b5230840b5828b1c3e032a06dc6570f8e1a5406d886b0ba6343206dc87907a217a406d842d0aaa30e45018c7e81ab033454580c11525034602c85bd00ba2a344318e86819b01740704063889a363202eca9300ba2a4433e8a6700b2218c4708063151614bc25a8eb30c9a28743e087cb0f2a1cec7c083c3016e21ac5fc81bd1fe223c423785950b8a01046cb84011a8502de7138c111319018e667805880bb016402e8a8b0b822a4c31f8ac918de21aa02ec0b700ba29c4842900704220164549863f1d661f1c3c58695116a24044b7886a80bb01641e1805d1516018c02c89670422401c05bc7870f8e3acc549405d80b20f0c431805d00c721ac3ee8a9280bb03fc1f44059952600264f780e9151a03440048a8b00c621ac072805d0cfa305c108805917f101765488cc300ba0a9c60b406381a2002454584b50c9a27bc0748a8d0c7e018c54880cd0ca6299c0808d1112822fe432c84c11ce9018e0688009151612d432688630cfa17742d88bcf143a365c3fa8673080212dc06580b717f1002600480d1009e2fe2004c0d101d22a3431f89ef10d60024533865317f21f1c34a85d91522018c63940098b7e03540048a9081ab19fc4f7886b01d22a346618283213a028a004c86b01a225cc0748a8d0c7e27bc004883d0f2a1c9c29a863f01460354767828307421ed42cd815502ae1364237850d14fd03460748a8d13de218c0758a8b01a23acc53387c10f8e1e5434a810510d62ecc0a385d901462a4414184f51f8a1714237803c820b03a454680eb15163acc3e5873b0f821c9c60b80d114ce27bc082867d0bba16c467b80a30162293c50e8d970c9a1fda082ca8d1d661f2c39d87c70d2a05dc31f885d10c22a446628a8519a238bc07d85cd034e037c76840eb81d22a3431f89ef01d614ec2d99015149a084453380ef152203e632987c10f8e1c1c34a80f19c52104c66840ef874a28fa075c0e9151a18fc4f7886b028e14d432980a30f821f2c14187950e76330c2cb8a910b8a388c2dc8a6700ae163427440d181d2108c46f80d081d335ec54580c11af62a2c07580e90e460fe42be80e481d7094c2d08ef707f2397c3ec40e98906)))) (q (q (q (ReplayFast.packedGroup 6 0x1c640028e311031003e393871900ea01dc31383a1069e2132004c003000a03640078005001200f43d281a2801f003c0018727025e00ac0b583c51dc900ae0028eb30afa202a007c12f0a7603bc80a400d800a03040e94009906e144c3f1400382560034001802b0e0e021c039807710323f6c4368819000a002401e81bb03d62192006c003005604bc0438405025603340dd848b0821000e095803300561c9c097808700e201d403b884d1a020e84424832f0c9a000c0b5853b202a1f6c31d822918fd000e03a80770e4e021c1cf8d010742189c314802b109200140978e410f06154442b85b7054a1f1c3c5800f001a000c5f1821d10161b9c3768ed50e8a0b1c2b3844d088500ce01587270e0e04bc043807500e601dc0958819109a3f6c680839f10da21241ea864d1c4d00ae015812f0e4e184c0678165114500ae38c802b04220d5408a8d1717ea01c40c9818f09da3fc42728045136600ca022c4ed09ca18d43188d17025e16d403883c5214e011463982f1008e31044a980f30b9501160978079008a06da03cc5b508f6258c2d34045808a1dfc5694045878a04bc2da80711882254c079814307ea096a015c12f031e00ac7ae8045090200cc1e28953029e2f62019c70700e601dc0194045825e16d4383807300ee3dd422880451fe200ce0198599105e14443f14033921e1444402402b80e21c640c9812f0b6a00cc016802b09c6046423f8547087e113c2bb8b06806701c438c8193031e04bc0d880330532348c0c9803300e204bc14c8ee280670cc4314812f00e2070403c80b5115a040c21d802f202a00cc0db4079825e01c403a807900ee35547ca8103087502d6097807108f63d740db8033005e0484081809f0f5a0ef405a80e2836f06dc00241c1866218a4002807103f6348c01981b781822222019c005025e01c40148ba70a92095438882411016171401941b1831e1c64383812f00e20d4408a81fb036218d463f8299021e04bc043800500e601dc060883b1fb606e449d41b18e3231820d1c8050a26248a0c9c639065e31820c7c0870f961cec38c812f00e20a4c2a78b5b025e0f0c043829304220d541a78115065e24a46c586af07aa102c0e69009008505ae09581a2825f04bc002816b11523f420b5c12f000a05ac4a5803d125620fc28988e1101d05ae4958005025e04ac4358dc9107e05ac289880e82d7001409783e5010d04be0028087080a015c03c8077025607d43e087270f2a05ac405812f07f2063a097c16b101607d43e087950e4e04ac03c8077025e063e0c981b0825f063c0b5880b03ea1f043ca8707000a021c0398077025e3f6c661883f1256144c07f880e825f04bc03c80771296064e29a859a825f0014043840500ae19341158d9707061714622812f00f201dc0e0418f82d6202c0fa87c10f2a1c9c0958005010e101402b807900ee24e40d18cc30a6a0fe449d899f0b3905ae0fa87c10f2a1c9c383812b000a021c202805700e2063c1fc81a30362161c0b58cc902fa139427182110476064c0db884083270014043807900e601dc7ed8819107e2f1c464418f800a021c202805717fa05ae00281f50f821c9c0958087080a015c03a8077065e0d040d1817d042223241d0884c810f0014043865681b33acc405408782d61f0439380d90326021c09587270d8a076c3938005084600f40c741db97a2068a0e9c88917ea21920d1c68510c9021e002893b010e22ec30981a2832704ac0c987c10f2a1c6438381d30f3e076a0eec43d0111076e4368dcf1129074e2c48947129606dc5968840836f01e403980770b360acc29a821120ea202a0c9c7c1036e064c45d80710fdd064e09587c10e4e184c0c98048838314d42ce41938f821c9c30980590d02064a0dbc7270e3201d403b812b036e184c6548848836f04ac45d884d10ea1edc5fa40d98f8205ac00280d9084606dc0e0867f054a164c732415d82ba2fd20e0c79500f201dc2cd8cb31fce18a440585c5000a108c393807500ee19fc325867507aa0fac1d188af04ce070405141b7800a108c3e087950e4e01d403b81b719663f9c40585c503a6222441d823d0cfe192c23888ae83a71e5403b8cb3101616fc19d8ead0e321c1c0e581d31039072e0398077056506de00284230f821c64383807300ee06dc4488939107e04ac4358e991b220aca0dbc005084606dc41d853b202a072c417850f106d074e5fa8818839714ec3eb8fa305ea410c33f8414836f072c09581b68397001421187c10e0e01cc03b82b30422072c0e987c10e0e01dc03982b30422001421187191eba22243418e9883a73d7448741cb8a1e3d7449141b7800a108c3e0870700e601dc432822d1eb90366002816b01b200f40b5838902d61f0439380d9031e01c41e441b190d6184c45b418f8a9a001403a807300ee021c4108613103222341c288871ec61dfc6508d510df2063c3d640d982561f040d881b701b21f040d887270c26072c2c488b6839701c41df8872836f1e54002807719863f9c4bc880a83631c9c09588650c26237c457416b83ba074c46a816b104a001403980771b9223340e587c10e0e0acc10890751016330c7ae88d082d706c40e587c10f2a1c9c1e8816b03a623540028071025606dc1a089b115a623443ee828f1fa2202c4668baf1991072e00286530c82230a0b5c1dd10ee) (ReplayFast.packedGroup 6 0x4ac80a82f9044a310c2758c9880ff0114002800f0cfe05ac4fa834280df011400287710036003c33f83bf07d631ec63180e50ce901160028589000a19fc20b80050a76405400282250542001470a89b5000a14ec00d812b0c760d2c62184ec8047031c295401b8c5e0014007812b0c06405408a821116e61dc45fc4005801e19fc09580050796006c2118023018a031c1f981e3008a192c7748f850bea01bc33c8115038a066a022c12b0036108c002802303c6003c1e580c7016602e464a81c5033604540374023800a07a40078005004601140a383cb214201fc0cd8eb9022230fa03fc1150256006c211800f00df2f543a68c34808b25ec002402b8cee12fc33a402390a2001200dc6570f8e1a5422485c5000a0fbc1e5800f0cfe36dc1c48873181e10840dd82ff0bfa143c48b40058cfe1b2c007801b008a01bc00283ef0fca0e2c268812e800b01bc1f780230cfe00ac00f807f086a0014248402b804600ac3f2806f08c201fe1f7812d071202ec20f406f808a00ac01188df00de01fc3f2801f08c211241778f3307de193433f833d0b6a03ac77680ed0a2a21ca075c419090d01be22482ef008a41a41f7864d0056008c007867f00fe0cf41508cdf068607246fd4045801e02e41a1402b801e006c011800f20d20fbc5dd8e69035d008e0118423001e2432011c023001e11242b783ed0685008e2c7832710b2008c22481bf09a1008e0078327072a374c211833f0256003c19383951ba6108c52b867f0ffe00cc1ea8023038200ac5638ad71d661efc7808b19131500ae1ca83270cfe003c01983f307aa19444ce87bf04221c8465e89ad048207f42f282c480472944540897514ba0ce40ab86988037108c486400f80361484007906d004619c46bb83950055008e083844908462fac4c0812b0046016405186831d61008e0838449084604ac0118b910a2630144ba400fa0da19fc3658045022a008c00d8981020e003c710813f0a3e148418a839500de07b4085841f01d6054a09fc3ef0649003e00d8521001e147c6b8898100460c540838395083e38847cf812d09ae163c05dc14f06d90116836801b0a42147c4c08315072a042c022842307de112484480bb083d042e1ca851f0a420c5433f84810b6a042c0f68d710bde0d92085c67f200a107c1f886710fe903ae337812b01d604fc0858029176218ec1b0854a808b0e5400d851f0a420c540118981020e04ac02283ef083e07b4065824f0177050c1bc404597d619543e08719033e2f2c4ab4023803619fc0118428803719fc00d8981008a19dc1f98322808b006c3188912803723e400d9069130213843f587ff008a058433f83150851011633f85091662142c31884b90cee39fc6b8401b8cfe006c12480450b8a19e433981cf0c621fac05d404580361af483489810846041c0aa8a570ca21f043ca872709c2141c5c889dd198e11bc0b7401b930241a4211810709c214240aa850708de01142e2801b131225b432887c11722277466387270f2a05be11e8ced0b2901168348423020e260433f867917d60f543288b91213e331a00dc4e10cfe01144c083f320d21424800816f0052006c4c087ff1a45011680f86770bea18c4022420b8c960e6a083d06d09c204ac0be8c091302041c7f8814d0292047c121820b07e60fbc77a82490cde2582105c26b083d080600681c5192d04ce33e861b0cea04cc339417f82fe01620ffc6150c0a01020fcc521045507d602c85130a1e25dc6048a8283e3045405a835483df076c33e80cb1aee186c176867483d707141de41e5a0da2b0a0edc67d0bca264c7d341d39ae2107a0e5c2f9179a12520e0c0c501920fc42f38cda81bf069c24f80df07c6063e213818e837720e401e8924836f188424a41b1854a193429d85b31c2a155c136825d098633ac5d640619d0a4102001c00300c1068e0018ed0815b000c0564015800600520c7c0030d75060e70084651c1105ae2c6810682630f0c639412f9206107a090c8f11fe1040e10c908117e903be7ee86bc81c716ec459407580ea038a03fc38900fd038e09682271786038a073ca87145e37245c1407580ea04b407f80e39692144c4d740d98a62367a01bc0370e4a300203ac07516a1021e78e8e2880eb01d40438a1a8153000c32183071b92242c1cb8bd70d261d34329903d1282084c17483dd022a1f043e5849f0e0e1cec07d81cd01be1aec38182891fb6020c0c18efb138d021e58a830705862d2203bc0f905862d8a03ac07516a204b403b8ae7010e02a405ac21102f902a619989af069e1c7c28987cb16c6194a043c771025901de53d812c80eb04ac53740738b6622c2038c003060e324c71780fb150a02a406f84c50261011e449835d2029011628f8df50cf100ce0158fcb03ca35dc66d89d70c3d00ae19585ae801f19fc4c485f1019500362588a3a8013045401b400598463de404f8fbb01ce1092001c0030f8207d2001c12b001a0844004800312ce04ba001c0030e4e0014329864110ae184c450400d801a003c01580090e3204bc002807107d212d40e9400d801e00ac09780090e3219b4006402b801226c4097400f800600140078652801304ac019800900061c1c002802b008a194c320882a808b021c03980771fb621b410c893a80571c1c01540338e0e04bc29d9015042204ac015c1cb0006)) (q (ReplayFast.packedGroup 6 0x8451880530f5217fc17f80bf212208bc02ec1731955014e0008041004228c407f8b850f061e540408b4f1715008603a80010082342c5c6802116fa131c33f8b2902561964544891d060e014c5c28aa119261ec42ad87a9039a084438387190b06020a029c8fb0bfd01060958a8900022be41998041171a19f45e188e10b762e145188a4d04322ca4787871d0e2e1c643c387911e021cd480381130c9603ac0528b8a808304ac5448af9066600040208b8500a628c42e188f91652030c566803704224334835811317c62e2a01bc0370631014e0208b8516fa04ac5448af9066600040b68cf1165225ec5c5404196fa2be40958a8900ea247400080ff0b7e1dc45508a310ab62ca41088c93208e3c3a010c6c10001005e089858f00c5000602989a5002e2df4010800102d6014c32b87bf0f822de45b1812b00b200045ba80270a62367c0514021802e2df45b189c50256016402980011856177402e80270cae365c05187c107aa1c6439380c6802f312c00b80210082386a025cb65007a287a010c0011856005c0958001004216e470e813103ba072a020c053004e000200bc12b17e2005c1088c4b17823c3a00bcc4b002e0086289805d00021fec4e3803d12b20c744de8075024601044e485c50c49005e6eb81fa800304ac5fc80170002144c4ca8333139e195c81788c90f821efc08a821103f6271c25a86b3137a272432085a101b2272a000c017025601644e280a3066600845ba804b16fa195c5b189370d661f04757821b16ee1e0c3938075022e06041c6825308820e840558000809700845ba84b516f90086029801701462c845bd890900422ddc0c38a270ef201cc5bc40218abe04ac02c8021158a153403f402194262df200bc01700a601942b9401780a603b4032801715962e3448b80730005005e029812b002e29945948aab1426000a00bc1ad00ea014c0258331020e000c5c28b7d03aa131c3d882ff060e28c421680170042044a083c07514262df408384c718de1ce451886951c5d041e5be81d518de03ec51840ed80ca014c4d18987138a27344e780570006190c7ef87ab18de2564649807481b70d0483f40659896036c1e189b111a603b402980db1362234c1fc864d00ca0f0c5bc87dd04a62dda076c05307f20d0453985130fba2ff44e440db872e036a06bc0750cae1f2c39d87c70d2a0d8c06b40db80ea195c3e5873b0f8e1a541b18053134a234c4ad80d79c5e334407d8c911926127c26482e9034e0f8c483818e80ff2ddc29c8b7480e327b401e8a8080bb12d46a68b7480a70014625404b82562fe2013c0270c9a2f3c1fc822b0706365c2f2803f80be148a013c00300ae12d402f8ac70b62222c7438abd15ae02d4226815b159d000e1b184b510f60d8c25a804b0256000c4ba851300b9000e1b1805700e23e3c2ee85b50e9a045400186030265000e1b180570b6a012c2af80710e9a045458380b517ae00fc1088643096a194c3df87210662014c7c287cb0e761f0439385910006185403f8cc71f1e009c317835b016d009e7c781b901b60a6413f8d2280073e3c2ee85f70256164460d857905fe09cc1388317063a0ca40008409081e009c23380b707a609141ea83dd06ce035c001862f052e1cbc0e48d2680e3012c2af858f06c6012c0958071096a29e402b85b50abe02d4583844d1c1205441728d8c80e3190c1b184b500ae194c3e087270b222f5c3a68211022a01c45b789c120ca2bbc4b38ff114461444054407186c6012c25a80ed13be0d8c02b804b0e9a2f5c01f82110c8612d432987bf0e420cc402987cb0e761f1c34a87c10e4e164405a807100fe25744b3899881db1d3408a8d170abe02d422e844d1c1205440ce40c782f23f8a025c363096a031c3a681150096276c7f887c880970d8c02b8bd704221d3408a8643096a194c3e087270e322e5443c82811c5a1e6c5ca864b0b6a3dfc2a08193053218ec63f85b5178a192c05a8e5f078e082c1328263009612240cb40eb972a192c2da8f7f026e1c8a063c363025612d463e4037822a00da05ac12d01d604ac05a80ff0d8502d609680eb01fe1474063812d05f2045405a8b7281d7031c096851d0cae1f0438c80eb01da07c417c40ed828e3b1c0768aa10a1e405429280a281db3b1c550901504223c3c6238ae681d704ac02c86c30a1e302453740c7818e04b2072c6570f8e1a5448040c7818e039429d81b120290396063853b1c2a039428e86570f821c64326901504220d3c19782b081cb04ac29d8e0513d1031e61580c70a3a089c0728ab318de27dc18382c281cb031c28e82270256190c29d9015042208c45eb80f913d1031e28e812b0a76031c07287c10e3200140ae8a6081cb147471a80c7800a2aa2041c3c50342066c863808302c60ad4108835e8177405411b82250de626ca058c67d0bba389c347867305e63e442408b56812f08dc2ad40918b6a17bc2d2846c81170114040c293078a16dc04882d117e60c6c117808b0e3602040ef408b85260f142db809105a208bc5f9831b00fa022a048c3c500f6024404b81df0117058c0af808a810f062c0c4827e80ff3afc05882df06d501be1988086808b001402b401b9616086452f400f88c22852002c005030e01140028771001e01bc00d853d0b7e180417c406f800a14e403f401b800a01bc02287710036) (ReplayFast.packedGroup 6 0x3fc41c68129023e050416788e306fa0fe4710408b943a19344c640878a1e033201ec0050256030401e80cd0a1e033c000403d9362009e002803d004d02063208aac804f020401380838146143c00084e10a2632ac4aa408182560204041800109c2144c7f88115205e32ac4a840838a1e020606086570f821efc095802700b21acc51a85a1146e14c46cf8641144101fe7c284e11fe21eec0cc884a80ef1a0c0cf402780fe01dc2da84b50682153405a80270c9a0fe4241838d160e163c1be8145030501fe03b807f007a256a03fc077096a0d04836805f13fa0e340de83f916ce0dec2fa89e680ef1534060814700db02d41a083c5024e41f43268c2118b6103462284830532058c1c6858f1fee113c036818280eb009c0ec4073989e30243ef40718fa6000201ac2730069019603289a10a262c6a032c0650f8204ac53188c5061a2c746f88a0f03ce23842e181b480cb195c58f40639a2e02ea030c50f00b1015e32f86630c7501160008c35121a143c78b86c10145000e00185bf1d8e22c402240399d8e2a8405d85c90232153c4d58090800703040028039155e2cac0018053824e012e2878ff1000100e6095803914a2001405a8acf009627fc6098ad90cfa014c5528cf7004d014e05a800500ae04ac01c8a5100960e5c56789ff18262b642b5838680972e4404583bb154900e600280570b2202d4001864302ee00e402583d70caa3afc3a98bb90f821efc3e58051034a1c9c390873b073a0dac20480fd05b207dc62480dd0dfe1c047848edd1d96042409c80ad08962d52025c039000a000c09581270c8619543e5873b0f821c64001804b141223d452e404b811604d445c4039800a000c02b82a5007219f467b86d8808f143c4c28000807300140958057016a000c0bb86430caa1f1c34a87bf0e421f2c39d82a50072143c333800080732da402c891f17260cc46488e2f01f603541ed84c50992068a010c5dd0865004e28780018042004c01c80011786012c56386570f961cec3e087950e4e193450e807316462384514891102562a04023867d0b76429c05b8af517020a0c29a8f6f088e165a025c021000200e4470812b00e6012c5088dc914c9012e0108001007223845e1812b00e2011c010863f0ca61f2c39d8013000200e44708bc31b9220c44fd804b143a193405b4047800200e401088e10256011c2be8a2b1b922a0a023c013000200e401088e1178604ac0398a8116462b1c5148b7f0cae1c8c3e087cb07aa0fe438c87270e76102469d8af4802700841b180c1000200e4010807306c6015c77283c50c8623845e1812b02ee2a045918a2915ea0ccc5eb83d70d2e3abc10b87c51fc603dc0094039800200e407f80470072008403086570f821e543c18001025621ac03f8dd91501011e01c802100e6018432b87c10f2a1e0c000804716462d3c59240478042018c000803900c2195c3e3869500a6008403180610072000403a807300ae195c3e3878b008e2d940268b7f0776120c57a4047804200e400086570f8e1a5402340638042018401c80010cae1f043ca8b891706376468640539702011e2e9893680133c3c78b8211001100e6030806500ee00e4023804b945a008432b87c1145214c438c87bf0002319c0a38a051b6619040254047804201cc32b87cb0e761f1c34a8dc9164633d45ba403980ee019401080730cae1f0438c800100a601d40238039046e020418388c700c502060008047046e20c403140398002008432b87c10f8e1a540bb85ff1792132451387190e0e0ad41aa80390465014e029800080ef000403b8211008e0084095807080ff05ec540407780ee0194010807300c2195c3e087070256299443589ed0fc2296203bc065004201cc03080570cae1f2c39d87c10e0e00041e283410256299403f89ec80cb01940958a8680cb018401086570f821c64000834d01ce051c57b8525008d0186010812b00ca0184073812b00c22a1c0398b270042000403b865713621f0457b871906660d3c108803680ef01840328b8301820082030c06100420194095807500ee01c4039812b000200840668689179101de01080771b92000403080e5106202041e280c10682043c3268c5b02c6113c04389528103008450286b314561684060407780c20084032812b00e600045918a8100ea01dc57a803714520c1c5e48b7480ef04ac5408073164616440108001072e020451480a901ae2b1a030c21100420194039807700c224dc5914061804201940008bd7126e2b1c32b80610f821c2439b87191e1e0d3c57a832f078a26c4514807f9c52403c648407784220084032812b00e62a04532885b182e2a0c2a085b500ee195c3e3807f044208bc08d88ea80ff1a5454083f713d901de01080c1158e2f5c5404065825601cc010800101fe01945328a11015608440d88bd7155501960008047004201dc32b87c10e3204ac54385b30a76025c70a806480ef01fc01085b30a76025c70a800101fe020c0558211044a31fc03b89fb0cae19343e08c650c7501de010830700ed02ae02380008107000407f812b13da195c3e087c70e0e1a5402980f080ff008400080ff0256190c023821100fe03e45eb89ec80ff0004010804704222f5c5434073800a0082032c21100c7089406840538422011a020c2a10175008600080750082342c5c68b7d098e))) (q (q (ReplayFast.packedGroup 6 0x2a9a017c0031401008e0018a248043000c4f940138006270a004c0031321001e0018b990006317400180531731001660480008007000c0048dc3000e00140018013025601d2004c009004208440018013000e04ac32b87c10e32243402f877502fe331c31e8513133a25d2010c16b0007008c0be80230006193401083f90b7e32d41a0823704b605040454023800600140048021072e004c0038023134e20044ae805113bd008e0028009005e2f7c00480230c1500be00980090a2628ca011c003016a00841cb80091826247c0284021800e008476385bf196a008c7108ac28047000428780210cae1f0438c812b014617cc02c4021800e002448680b500aa004c00380050012144c4d3895d1826277a009c0450006008c1a08021071a004c11882110cae1f0438c80b50256002402c8b6906aa0d3c32081150c5218ac19a8d17005e1c4c5c7813b153d011628980230042004c11882110006195c3e08719000e04ac004897513a20d5428781150002345c5de87128047001c00982310422195c3e087190256002401189751e1e2662011c12b0cae1f0438c851302fd0086001838d002608c410886570f821c6400380050256002403e807b100e219c1aa9017191d004e2e18d6d13a6170c00180231fb20084126808b0cae1f0438c800702560454771819f1c42004a010c003071a012466f802104ea05146d040218b8601145838187063a0082024c003071a170c0228b07030e02d468b814b030609d418e858e808b061c00186570f821c64002812b0012094c0248045065e274c66f8d17071a04540a0814b04ea0d441bc82ff180e29a2022c9d30089012600480071dbd011600180231c86094c32785c3071a302c1a280bd028205141028d1704ea23ac10782b91c79008e32d8f85030e3aac01185c3160e00862c780208047000c01185c317c5008e32d87af0006008c12980451cbe1ad40438e4e808b008c32d87af0b860114024800318b213b41298eab071a3b8c09e8275023a3382024c00304a6193c31a86391bca16142c58f5716e10116001814b09da051471d40239d56196c0c38003016a170c58380210b1e183c1c6819704ca052c0484021800602d41c689d30306052c0a284ed1a4609341b4400780ce000c655863109c2000403b80071cf600846208c7f049a42f473d848f000632ac6208c7f049a138c27086390c6a18c401181471cba3ce2011ceb51cf6000c03c88e91e95008600280490012195c32c85bb0a1e28cc5958d111725001e65584e109ca012400480670cae1f0438c812b000e196432e848d1f36078408a8044800f32ac27184e10c62000c0118081177e001c2008e271355001e01183c5000632ac27084e301022efc24a85a1095a196c03b86350c6201240028523004219dc003832d0ba2163c13c4081878a35b403b86390c62000c04c8093091231fc126838d1e9642f41bf82f31d861cfc3fa40239ada01dc65586350006020404c809318fe093485e808709ae0324011829e810f183c7c58e3e810332ac32f84e309c212545df84ad0cfa000c4d589032142254c0708ad280ef0f442e1809d017e43ac3d7831d0b9501b6270800080cf01b42da85c304223024033406d9ada01b437584e3195501b602482110006195c3e087190256302400080670a1e01b40bf40678cae1f0438c812b028e004c0bf40498cae1f1c34a812b1d7616fc6bd8211044a08dc5e1808b022a00e45b9804910d61ff40fa40558cae1f0438c812b00ed01461b186570f8e1f2c34a873b19a238bc07d8c9105d2037a021c5b114a900f647481f9019500be32b87bf1d161f1c3c58363089a3a9c2b1856709f20b9c12386cd043d009e02880be801303040048341004e0f0c73e802f016a00f42e1854d126e08440218055017e0b4c37e809b051e31fc045814b00ce406c4ea814d169a017c2c7818280cf009c2e183c305a6026c37e828f011639f477140558182009c00485c30786015415d8c2080ab125424b84ad17cd01462e183c321d603d47c581b48087030432b87c10f2a14c4013803d126e084429985c300120d041e18e7d005e02d42a6804300a2125404d8c21051e31fc691814b023e05341558d3f0306183c2c740518b8611bc2448c271f89010e01383c30b86123c24b846f013602547e2806705021bbc73586af0085002605a803d0cae1efc74587c10f2a1c643c18027054a020422089370422086c00485310a66021c7f8812118ce045423783510c4e0cdc0eb805100aa13e444f40878cae1f0401e80810e321a0c78b40098cae1f0438c803d00123c5c08a8ff10101002601386570f821c6439387c70d2a00f40178937133600240434081807a195c3e08719012e1c9c0138009000200bc3df850f0a2202a404086570f8200f43938719004e00244df40a98a62275204bc03d004e195c3e0802f1c36170c04e80971a2e2efa04bc09d07a2170c08a8c8304220a8c0168bbe8123051444e408b9ada348a017c03d050e00f406080270116195c3e087190b860b244e98091022a047c1a8832f1ada00bc21d8c7f05560f3a048c9d30592170c43f408b8182009c18e897f0115021e10880bf063a240458740678b86347c653847900cd00f601385c31ada001401e80010256021a01ec0c10cae1f043c1812b007a05ec108879510d6009c29885330c9a) (ReplayFast.packedGroup 6 0x2f3c81083d31dc9006600c883300110066061906d001e07fc00c80951a39003e00f8001001e059433e800f00121934012800702d6000c014802b003e0004010802f8a1e019a015c01f005e0002014c01f11c2030a012c00f00123e3c021401f801e0024326909520da00640598bff0cfa003c004906d003202cc50e80e28033193484a8a1d0079004609580070006420c45280210181003e007867d003216f45ed400f8b7600640828147001e04ac33e86190cd625f4061400f80560064082814700be19f4095835b008a18dc1a387cd0b76076c311800f1dda09a42678029007e3c6a007c67d003204140a385bb03b6188c0258025065201141a4805f002201ec04f8305003e003a012d0170351004633e80190b76188c194805f0056011431c8025068e0414095801104f601ac0a981c7006607ba035c12b02d62482008c019020a04ac2dd867d0c460ca430c8045068e1f3431b802b00be00440148d77007f3f5c01f404b8cfa0064311835b020a0fac6318c7b065639c410040458032041403a87cd00be19f41ad8147025605ac025865d1a7230f436d83b5008a42545ff80cb0c3a19c40ca850709ce10e40358a148097006408280750f9a19f40ed86231e8a0ca45ff804b07fa07aa03ac0190cfa23fc194801d003204140a3809f025600b40448e54809719f4339867707fa35da015c019020a051c33e864d185a0fe45ee90ad00560e0c0578bff11d90066419801900960e3c0a3867d183a030a025c01907fa02e4308860d02661cbc3198521081a030a01fc3fd018a3a240e285d48033006406485e707f600fc3974019803226b2022c1711c6e2d2a00cc045025604c41e18018808b30b47c7805f025600ce0b5802981be001c0019083018200cc83d40259d6e0492004c009000e00940868009000e3e3c2ee85b100520c9c0fe81c1039e134c1118617166500a60128009000e16c433e812b0cbe0f4c01280090db2001a012c009000e009433e86c5063a02c4318862f037238f415e8028805f04ac0304009825600bc022807700ea0ce42c880dd00b20024193805f01be14d40128097016a0dbc226800109c22d340258d2b0051012e1ca8dca808b02d4017804500960024012808300be037c29a806702d6000c193805f01be008c1b7800109c23fc41a98028808b05ac001804b19e1008610c8f0f0e3a1c5c3c88f0106660292004c02100a2144c287800500110086022802102d600bc2fb80a100ce144c02980808143000c05080ad000602dc0008c2f0142086414183330e121ca43cb8599055e08f46968cfb1aae034c0ac83df0e1d02de10c833309c2220c3948797047a3bcc6ab40a198063202010c12b02d6000c022802f0b22016403a802101ba01e4716872b0f22035c2878d571f0a00042378190808b00bc095805f01be01dc041804502d6000a022c045006714d4081402f8366333c01283d1019a00cc06a802f0a260142017c3d10256035c02f80df0a6a0ce406686c5005e30543c987170e520d4428980910d060f5c58c8000805f000c18e802e810b35ac014806984422b0a017c4d9067241ac108802989da052c0a68274804b04ac02f80df0cfa090471580b7000614bc012826104ba02d42dd802903e60b2c066810101ae00bc0928eb709b200cc22685670f1a1ed4025c33306620112017c12b016a18c4017844d0067144c04c402f8a5e159c3c6871909da0454289819e805301a401280b504c6017c06f812b1c5600a406e809703563f1a014c0b700d2001c2dd802504c60984001805f1c56090406f867d00961ffc4348033003a00a40428eb709b200bc10c90070f0237a40228af3001100be26c852f010600bc19986471e8e171433985011f19021605a805f01be14bc318863d010a020c033802306660dbc22680010ace06f459c878d08de1e5441a85c509da073c0a481d2810b02d42978219200e1e043988567089a00ec38680a88067009413188690ffe098402f867d05ee00cc71081e480d3017c715867d037218bc2a48124809704ac05b80030482017c06f804b0432401c3c4871f02fe04ac2878f85000230241e9404b80ce00bc050864702ea045402540258b76017c6e88257004a19f40958f8100d218c4655808501ce0f4c19380e281cf01a4318867d1f0204ac04283d3064e0fcc599408580be3744042831d17dd01a605b800300be037c6e882570412081c080867d1f0238ac0dc8007004a14bc095824111de3adc099800109b217147a387ed0f1a1e0c3ca900719f601a428880cc80d301a419880dc816f017c2dc858d128a2c2202fc72301de039c1768327016e017c0918402816f16ec74380010a1e02da073c5bb0bc619f47ac40e580be030a039c5370001000e0018072802f000c00b401b8006006a047c003011d01a600180688143000c05040e180061afa01dc0030075037e001811281bb000c54e40d98006198206bc003100503560018d3c81a3000c44740cf800624ba066c00303a1031e00188468187000c62540c1800621c205ec003108502de0018932815b000c46b40ab80062372054c00315e102660018b6c812f000c53e409380062b8a048c003165d022e0018b3a810f000c4ec40818006259203cc00314d501de0018a5e80eb000c5294067800628e202ac003173501460018ad48093000c58840458006)) (q (ReplayFast.packedGroup 5 0x3a008c12b0021007610c8010802f003c006cf9b003a00340a380090256293400b8ddd0c962f142f480211cbe2362010c00d028e01c4030800d00060a040a38071004208642878055012201bc0284021801a051c0178070802f00340a38071005e00340a380170012007401080390005008606f800d028e01c4287898f00a1005e0958059214e005c334850f00e5005e1e2812b00b2005c5b583b6802f143c00b401d801a0f14569881f1d02051c14c8c5b02c619341a0844f002e10341fc80211752007433240218bda17bc0468982801b00342e1809d1c96198c012807d02c60ec41d78020804b0f1404e8d02801b003401282b7004d00960068029004a43aa014c0bf078a2c5c02e40258b86002407981b4801b42441e283b50c660ee40af87610622338418d800d0cf612e472d8c9e801b003425b8c9e8043209c0db8712803f143c036401d8962029a00cc44d0169000623e8000802f059c000400d80fa0032009c047001d004602c8053001f0024070812b01ae02d406184e1001e037c008800309da04540278007002605f404c8211009a377c1aa4013801e037c00480e101860044001804f000e02d428987a70025004600780df0012038409580d7018613843f580b50a9a163c00c85c3160e004406a8f0b0422005c04380cd0076131c3d784d71c49005e583854d0b1e037c07080b5018613842898099089a382400e80070902090c0a88cf9030a005a00ec04d0b8e0baa008c0090022170c27087eb0786079400e8347051e329c0c680570406387a00cc00f01be04ac06b80c301a2086400c9006801f35ec001800f01a2030c43c80070256035c29882190aa600663c4871f0d060d52007c0c30c9613843f5800920da23e42e180cf0022116c00c80d5001e197c066851300aa2b0c28980d5018613842a28c591d6e161402885c507ae338c17f808480330024008864b09c207941a38c568023170c23e8e171fd202547298d1e801f41b4034865b09c21fac22d864b10f20e5c2e1906d016a1ebc00784d7018a14840b48f2d04921bf416881c3013619ec10280350aea12f2007d06d09c21fac670865b0c96170c165905d1585002600c8011001204ac0608059143a007c0074019801e00440048019025605ac01080c7000608640338a1d003d0086095805f01be0044004816b0006003c50e90070f121c7c787817f114a007e287807f00010066470800e8023342c007c00f01ca0022007c019001e007c01086070afe00941df816b0c9a19f400884d0804b003c010857f003204ac1e9838d0c9a007c33e83f90062036a010c0190cfa04ac856844907f2076200fc0190256) (ReplayFast.packedGroup 4 0x818700050006095800300160014055806500f20024045800f001a2a8404983330022001c6bd80df0176191400c85c70a6a24b40004011801600140558003001e2a840084005800a000c763800f154202ec000c0031d8e2a8403684ed0b7e00b40008d7b160e2a62008c00d0081001600b8003001e0014452808300ee002475d804915420844008871d06aa04540314011860e016c00140058a1e003c001800900223aec1088f0f0e3a1c2c34a806700aa000c18380f1055e001a001c00501be000c00c801c80070014004858f0006170c5838e091c32003a001c003000a037c004812b002e00440098083003600842cf40138022002400280df0256000c00980d91e15004e00b80110666001406f80030012007c32280190a5e14b405e90cd042a086c0098007011e3d242b184db09be13743c6878f002a1e0c3ca87ab0dee1d3c84240138006001406f80110a5a420c0098066803f02a42968022803b003c0298098800b192c004800f003a170c04e8ad1000a001c07485410bd2082c6fb8261017d0016095801700060014287805901461644005833320d6084401b8235003e024200ec00f002e000c3458011000e00740298066803b04ac004801d20de00863c487830e761c7c3d4800b1e1e05fc0498cf50091002e00b83950016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27770 : (runProg 6 (evenMask 217) (s27770,get4 s27770 0) p27770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h76 h84 h98 h102 h106 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u76 Z2272 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u100 := (R u108 (R u106 (R u76 Z2283 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27770 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4097,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z845 65),(R Z5220 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u127 Z1598 127),Z6780,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2905,(R (R (R Z7746 u28 28) u52 52) u98 98),Z2905,Z2905⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4341 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,Z5391,Z1023,Z1023⟩,⟨(R u102 Z1905 102),Z6886,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u65 Z415 65),(R (R Z4508 u100 100) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1184,(R Z5569 u112 112),Z1184,Z1184⟩,⟨Z2332,Z7176,Z2332,Z2332⟩,Z3522⟩,⟨⟨(R u46 Z659 46),Z4953,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1392,Z5824,Z1392,Z1392⟩,⟨Z2663,Z7454,Z2663,Z2663⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4199,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z891 84),(R (R Z5278 u107 107) u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1654,Z6809,Z1654,Z1654⟩,⟨Z2929,(R Z7821 u52 52),Z2929,Z2929⟩⟩,⟨⟨(R u7 Z305 7),(R Z4387 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1074,Z5423,Z1074,Z1074⟩,⟨(R u7 Z1990 7),(R Z6972 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3355⟩,⟨⟨(R u106 Z473 106),(R Z4650 u112 112),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1223,(R Z5625 u112 112),Z1223,Z1223⟩,⟨(R u127 Z2443 127),Z7241,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3572⟩,⟨⟨(R Z704 u110 110),(R Z4982 u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5858 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2749,Z7581,Z2749,Z2749⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4243,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,(R Z5305 u124 124),Z917,Z917⟩,⟨Z1715,Z6833,Z1715,Z1715⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z328 71),(R Z4423 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1110,(R Z5477 u107 107),Z1110,Z1110⟩,⟨Z2030,Z7071,Z2030,Z2030⟩,Z3413⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4688 u124 124),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u121 Z1274 121),(R (R Z5675 u100 100) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2544 121),(R Z7299 u98 98),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3633⟩,⟨⟨(R u71 Z742 71),(R Z5023 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1533 126),Z6733,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2816 126),(R Z7616 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4287 u112 112),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1003 84),(R Z5340 u100 100),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1817 u107 107),Z6855,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u127 Z3243 127)⟩,⟨⟨(R u7 Z344 7),(R (R Z4478 u100 100) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),(R Z5514 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z7129 u28 28) u98 98),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3471⟩,⟨⟨Z629,Z4933,Z629,Z629⟩,⟨(R Z1340 u122 122),(R (R Z5705 u100 100) u124 124),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2632,Z7398,Z2632,Z2632⟩,Z3670⟩,⟨⟨(R u76 Z785 76),(R Z5045 u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1574,(R Z6754 u28 28),Z1574,Z1574⟩,⟨Z2855,(R Z7690 u28 28),Z2855,Z2855⟩,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4102,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z853 65),Z5229,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6785 u98 98),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2912,(R (R Z7752 u28 28) u52 52),Z2912,Z2912⟩⟩,⟨⟨(R Z270 u38 38),Z4347,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1049,(R Z5395 u124 124),Z1049,Z1049⟩,⟨(R u102 Z1954 102),Z6910,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3323⟩,⟨⟨(R u65 Z424 65),(R Z4624 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1198,Z5574,Z1198,Z1198⟩,⟨(R (R Z2344 u110 110) u125 125),Z7195,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3530⟩,⟨⟨Z679,(R Z4959 u112 112),Z679,Z679⟩,⟨(R u84 Z1425 84),Z5832,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u84 Z2696 84),(R (R Z7466 u52 52) u98 98),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4208 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,Z5286,Z897,Z897⟩,⟨Z1658,Z6813,Z1658,Z1658⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z315 7),(R Z4394 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,(R Z5431 u100 100),Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z6985,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3373⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z4655 u112 112),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u84 Z1227 84),(R Z5630 u124 124),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u46 Z2469 46),(R (R Z7255 u28 28) u52 52),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3593⟩,⟨⟨(R u7 Z714 7),Z4987,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1478,Z6715,Z1478,Z1478⟩,⟨(R Z2767 u125 125),(R Z7591 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4255,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),(R Z5315 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1768,(R Z6839 u28 28),Z1768,Z1768⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z332 71),(R Z4442 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1123,Z5484,Z1123,Z1123⟩,⟨Z2049,Z7088,Z2049,Z2049⟩,Z3424⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4704 u124 124),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u121 Z1280 121),(R (R Z5680 u100 100) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2551 121),(R Z7322 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3644⟩,⟨⟨(R u71 Z749 71),Z5031,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1541 126),(R Z6740 u98 98),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2828,(R (R Z7644 u28 28) u98 98),Z2828,Z2828⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4295,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1008 84),Z5346,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1831,(R (R Z6861 u52 52) u98 98),Z1831,Z1831⟩,(R u127 Z3247 127)⟩,⟨⟨(R u71 Z364 71),(R Z4484 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),(R (R Z5525 u100 100) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),Z7140,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3489⟩,⟨⟨Z638,Z4938,Z638,Z638⟩,⟨Z1361,(R (R Z5796 u107 107) u112 112),Z1361,Z1361⟩,⟨Z2642,(R Z7413 u28 28),Z2642,Z2642⟩,Z3692⟩,⟨⟨(R u76 Z796 76),(R Z5196 u100 100),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1582,Z6759,Z1582,Z1582⟩,⟨(R u127 Z2862 127),Z7698,(R u127 Z2862 127),(R u127 Z2862 127)⟩,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4113 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,Z5239,Z864,Z864⟩,⟨Z1633,(R Z6791 u52 52),Z1633,Z1633⟩,⟨Z2920,(R (R Z7768 u28 28) u52 52),Z2920,Z2920⟩⟩,⟨⟨Z287,Z4355,Z287,Z287⟩,⟨Z1056,(R Z5400 u112 112),Z1056,Z1056⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u110 110),Z6925,(R (R u102 (R Z1972 u98 98) 102) u110 110),(R (R u102 (R Z1972 u98 98) 102) u110 110)⟩,Z3328⟩,⟨⟨(R u65 Z431 65),Z4628,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1209 84),(R Z5584 u124 124),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7210,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3546⟩,⟨⟨Z684,(R Z4964 u124 124),Z684,Z684⟩,⟨(R u76 Z1432 76),(R Z5839 u112 112),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2719,Z7494,Z2719,Z2719⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4224,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z903 84),(R Z5290 u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1672 1),(R Z6819 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z319 71),Z4402,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5445 u100 100) u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z7002,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3380⟩,⟨⟨(R u106 Z485 106),(R (R Z4667 u112 112) u124 124),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u57 Z1239 57),Z5639,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2512 57),(R Z7267 u98 98),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3613⟩,⟨⟨(R u7 Z722 7),(R (R Z4995 u100 100) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1487,Z6720,Z1487,Z1487⟩,⟨(R u126 Z2800 126),(R Z7596 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3832⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4266 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z950 84),Z5321,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1782,(R Z6843 u28 28),Z1782,Z1782⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z336 7),Z4455,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1127,(R Z5489 u112 112),Z1127,Z1127⟩,⟨Z2055,Z7100,Z2055,Z2055⟩,Z3430⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4921,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5685 u100 100) u124 124),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7333 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3651⟩,⟨⟨Z768,(R Z5036 u112 112),Z768,Z768⟩,⟨(R u126 Z1546 126),(R Z6746 u52 52),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2837,(R (R Z7650 u28 28) u52 52),Z2837,Z2837⟩,Z3875⟩⟩,⟨⟨⟨Z194,(R Z4308 u124 124),Z194,Z194⟩,⟨(R u84 Z1014 84),(R (R Z5356 u100 100) u112 112),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1883,(R Z6867 u52 52),Z1883,Z1883⟩,(R u127 Z3257 127)⟩,⟨⟨(R u71 Z368 71),(R (R Z4488 u100 100) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R (R Z5557 u107 107) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,(R (R Z7150 u52 52) u98 98),Z2207,Z2207⟩,Z3500⟩,⟨⟨Z647,Z4944,Z647,Z647⟩,⟨Z1372,(R (R Z5809 u107 107) u124 124),Z1372,Z1372⟩,⟨Z2647,(R Z7421 u52 52),Z2647,Z2647⟩,Z3722⟩,⟨⟨Z811,Z5202,Z811,Z811⟩,⟨(R u127 Z1588 127),Z6764,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2868 127),(R (R Z7710 u52 52) u98 98),(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4191,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z882,(R (R Z5249 u100 100) u107 107),Z882,Z882⟩,⟨Z1643,Z6799,Z1643,Z1643⟩,⟨Z2925,(R (R Z7801 u52 52) u98 98),Z2925,Z2925⟩⟩,⟨⟨(R u102 Z291 102),(R Z4363 u124 124),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1067,Z5408,Z1067,Z1067⟩,⟨(R u7 Z1981 7),Z6939,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3341⟩,⟨⟨(R Z461 u12 12),(R Z4642 u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1219 84),(R Z5594 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2402,Z7222,Z2402,Z2402⟩,Z3564⟩,⟨⟨Z695,Z4973,Z695,Z695⟩,⟨Z1461,(R (R Z5848 u112 112) u124 124),Z1461,Z1461⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7568 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4228 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z907,(R (R Z5296 u112 112) u124 124),Z907,Z907⟩,⟨(R u65 Z1701 65),(R Z6829 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z324 71),Z4410,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1104,(R Z5473 u107 107),Z1104,Z1104⟩,⟨(R u71 Z2019 71),(R Z7045 u98 98),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3386⟩,⟨⟨(R Z515 u12 12),Z4679,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u57 Z1248 57),(R Z5648 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2535 121),(R Z7276 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3617⟩,⟨⟨(R u71 Z733 71),(R Z4999 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1497 u125 125),Z6726,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2809 126),(R (R Z7610 u52 52) u98 98),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4283,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z997 84),Z5332,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1803,Z6849,Z1803,Z1803⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z340 7),(R Z4462 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),Z5496,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R Z7120 u98 98),Z2083,Z2083⟩,Z3446⟩,⟨⟨Z615,Z4929,Z615,Z615⟩,⟨(R Z1336 u122 122),(R (R Z5690 u100 100) u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2608 u122 122),(R (R Z7360 u28 28) u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3663⟩,⟨⟨(R Z779 u12 12),(R (R Z5040 u112 112) u124 124),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1556,Z6750,Z1556,Z1556⟩,⟨(R Z2850 u63 63),Z7668,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1019 84),(R Z5384 u107 107),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u102 Z1899 102),(R Z6876 u52 52),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u1 Z392 1),(R Z4498 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),(R Z5564 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2213 u44 44),(R Z7156 u52 52),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3506⟩,⟨⟨Z653,Z4948,Z653,Z653⟩,⟨Z1388,(R Z5819 u112 112),Z1388,Z1388⟩,⟨Z2657,(R Z7436 u98 98),Z2657,Z2657⟩,Z3757⟩,⟨⟨(R u1 Z825 1),(R Z5213 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u127 Z1592 127),Z6772,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2888,(R Z7716 u52 52),Z2888,Z2888⟩,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4098,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R Z5223 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1600,Z6782,Z1600,Z1600⟩,⟨Z2909,(R (R Z7747 u28 28) u98 98),Z2909,Z2909⟩⟩,⟨⟨Z247,(R Z4342 u112 112),Z247,Z247⟩,⟨Z1032,Z5392,Z1032,Z1032⟩,⟨Z1911,Z6890,Z1911,Z1911⟩,Z3317⟩,⟨⟨(R u65 Z418 65),(R (R Z4594 u107 107) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1191,(R (R Z5570 u112 112) u124 124),Z1191,Z1191⟩,⟨Z2334,Z7181,Z2334,Z2334⟩,Z3524⟩,⟨⟨Z663,(R Z4954 u100 100),Z663,Z663⟩,⟨Z1393,Z5825,Z1393,Z1393⟩,⟨Z2664,(R Z7461 u98 98),Z2664,Z2664⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4200,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z892 84),(R Z5279 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1655,(R Z6810 u98 98),Z1655,Z1655⟩,⟨Z2930,Z7822,Z2930,Z2930⟩⟩,⟨⟨(R u7 Z306 7),Z4391,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1075,(R Z5424 u112 112),Z1075,Z1075⟩,⟨(R u7 Z1992 7),Z6975,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3357⟩,⟨⟨(R u106 Z476 106),(R Z4651 u112 112),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1224,Z5626,Z1224,Z1224⟩,⟨(R (R Z2449 u107 107) u112 112),Z7243,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3579⟩,⟨⟨(R u7 Z707 7),Z4983,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1473 u61 61),(R Z5864 u124 124),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2758,(R Z7588 u28 28),Z2758,Z2758⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4245 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z928,(R Z5308 u124 124),Z928,Z928⟩,⟨(R (R Z1734 u38 38) u42 42),Z6834,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z329 71),(R Z4435 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,(R (R Z5479 u107 107) u124 124),Z1114,Z1114⟩,⟨Z2035,Z7075,Z2035,Z2035⟩,Z3415⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4695,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u121 Z1276 121),(R (R Z5676 u100 100) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2547 121),Z7300,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3635⟩,⟨⟨(R u71 Z745 71),(R (R Z5027 u107 107) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1535 126),Z6735,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7617,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3860⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4288 u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1005 84),(R Z5343 u107 107),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1819,(R Z6856 u98 98),Z1819,Z1819⟩,(R u127 Z3244 127)⟩,⟨⟨(R u71 Z361 71),(R (R Z4479 u100 100) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R Z5519 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7130 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3472⟩,⟨⟨Z631,Z4934,Z631,Z631⟩,⟨Z1341,(R (R Z5789 u107 107) u112 112),Z1341,Z1341⟩,⟨(R Z2634 u52 52),(R Z7403 u98 98),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3689⟩,⟨⟨Z787,(R Z5049 u124 124),Z787,Z787⟩,⟨(R Z1579 u63 63),(R Z6756 u98 98),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2856 127),(R Z7692 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4103,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z5231,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6786,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2913,(R Z7753 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R Z271 u38 38),Z4348,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1051,(R Z5397 u112 112),Z1051,Z1051⟩,⟨(R u102 Z1960 102),Z6912,(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3325⟩,⟨⟨(R u65 Z427 65),Z4625,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1203 u20 20),(R Z5575 u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7197,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3531⟩,⟨⟨Z680,Z4960,Z680,Z680⟩,⟨(R u76 Z1426 76),(R Z5833 u124 124),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u84 Z2699 84),(R Z7467 u98 98),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4219 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z899,Z5287,Z899,Z899⟩,⟨Z1659,Z6815,Z1659,Z1659⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z316 7),(R Z4396 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1082,Z5435,Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z6994 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3375⟩,⟨⟨(R u106 (R u76 Z482 76) 106),(R Z4659 u112 112),(R u106 (R u76 Z482 76) 106),(R u106 (R u76 Z482 76) 106)⟩,⟨Z1228,(R Z5632 u112 112),Z1228,Z1228⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7257 u98 98),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3594⟩,⟨⟨(R u7 Z716 7),(R Z4989 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1481,Z6716,Z1481,Z1481⟩,⟨(R Z2769 u125 125),(R Z7592 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3828⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4258,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u84 Z944 84),(R Z5318 u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1770,(R (R Z6840 u28 28) u98 98),Z1770,Z1770⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u71 Z333 71),(R Z4443 u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1124,Z5485,Z1124,Z1124⟩,⟨(R Z2052 u38 38),Z7090,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3425⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4711,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1282,(R Z5681 u100 100),Z1282,Z1282⟩,⟨Z2556,(R Z7324 u98 98),Z2556,Z2556⟩,Z3645⟩,⟨⟨(R u71 Z751 71),Z5032,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1542 126),Z6741,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2829,(R Z7645 u28 28),Z2829,Z2829⟩,Z3864⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4299,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1009 84),(R Z5350 u124 124),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6863,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u71 Z365 71),(R (R Z4485 u100 100) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),(R Z5529 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z7145 u98 98),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3491⟩,⟨⟨Z641,Z4939,Z641,Z641⟩,⟨(R Z1363 u28 28),(R (R Z5798 u107 107) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2643,(R Z7415 u98 98),Z2643,Z2643⟩,Z3694⟩,⟨⟨Z798,(R Z5199 u107 107),Z798,Z798⟩,⟨(R u127 Z1583 127),Z6761,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2863,(R Z7705 u98 98),Z2863,Z2863⟩,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4114 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z869,(R Z5240 u112 112),Z869,Z869⟩,⟨Z1635,Z6792,Z1635,Z1635⟩,⟨Z2921,Z7776,Z2921,Z2921⟩⟩,⟨⟨(R u102 Z288 102),Z4358,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1058,(R (R Z5401 u112 112) u124 124),Z1058,Z1058⟩,⟨(R (R u102 Z1974 102) u110 110),Z6933,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,Z3333⟩,⟨⟨Z436,Z4631,Z436,Z436⟩,⟨Z1212,(R (R Z5589 u100 100) u107 107),Z1212,Z1212⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7217 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3548⟩,⟨⟨Z686,(R Z4967 u100 100),Z686,Z686⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5840 u112 112),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2735,Z7515,Z2735,Z2735⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4225 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z904 84),(R Z5292 u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1680,(R Z6821 u98 98),Z1680,Z1680⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z320 71),Z4403,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5447 u100 100) u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),(R (R Z7014 u52 52) u98 98),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3382⟩,⟨⟨(R u106 Z486 106),(R (R Z4668 u112 112) u124 124),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u57 Z1242 57),Z5640,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2515 57),(R (R Z7270 u52 52) u98 98),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3614⟩,⟨⟨(R u7 Z723 7),(R Z4996 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1490,(R Z6721 u28 28),Z1490,Z1490⟩,⟨(R u126 Z2803 126),(R Z7605 u98 98),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4267 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z952 84),(R Z5325 u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1787,(R (R Z6846 u28 28) u52 52),Z1787,Z1787⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z337 7),Z4456,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1128,(R Z5490 u112 112),Z1128,Z1128⟩,⟨(R u102 Z2059 102),Z7102,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3441⟩,⟨⟨(R u76 Z593 76),Z4922,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5687 u100 100) u112 112),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7336,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3656⟩,⟨⟨Z772,(R Z5037 u112 112),Z772,Z772⟩,⟨Z1547,Z6747,Z1547,Z1547⟩,⟨Z2838,Z7653,Z2838,Z2838⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4314,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1015 84),(R Z5359 u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1893 u38 38),(R Z6872 u52 52),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u71 Z369 71),(R Z4490 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),(R Z5559 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2208,(R Z7151 u98 98),Z2208,Z2208⟩,Z3501⟩,⟨⟨Z649,(R Z4945 u112 112),Z649,Z649⟩,⟨Z1373,(R (R Z5812 u107 107) u124 124),Z1373,Z1373⟩,⟨Z2649,(R Z7424 u28 28),Z2649,Z2649⟩,Z3742⟩,⟨⟨(R u1 Z814 1),(R Z5206 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1589 127),Z6767,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2869 127),(R Z7711 u98 98),(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4194,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,(R Z5250 u100 100),Z884,Z884⟩,⟨Z1650,(R Z6804 u52 52),Z1650,Z1650⟩,⟨Z2926,(R (R Z7806 u52 52) u98 98),Z2926,Z2926⟩⟩,⟨⟨(R u102 Z292 102),Z4371,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1070,(R Z5410 u124 124),Z1070,Z1070⟩,⟨(R u7 Z1984 7),(R Z6961 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3351⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4643 u124 124),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u84 Z1220 84),(R (R Z5618 u107 107) u112 112),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2412,(R Z7230 u98 98),Z2412,Z2412⟩,Z3566⟩,⟨⟨(R Z701 u110 110),Z4975,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5850 u112 112) u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7571,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4231,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z909,Z5298,Z909,Z909⟩,⟨(R u65 Z1703 65),Z6830,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z325 71),Z4411,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1105,(R (R Z5474 u107 107) u112 112),Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z7046,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3388⟩,⟨⟨(R u76 Z522 76),Z4683,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1265 121),(R Z5650 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2538 121),(R Z7285 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3619⟩,⟨⟨(R u71 Z736 71),(R (R Z5000 u100 100) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1498 u125 125),(R Z6729 u52 52),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7611 u98 98),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4284,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z998 84),(R Z5333 u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6850,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z341 7),(R Z4463 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),(R Z5497 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),Z7121,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3465⟩,⟨⟨Z620,(R Z4930 u112 112),Z620,Z620⟩,⟨(R Z1337 u122 122),(R (R (R Z5691 u100 100) u112 112) u124 124),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R Z2611 u98 98) u122 122),(R Z7370 u98 98),(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,Z3665⟩,⟨⟨(R Z780 u12 12),Z5042,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1558,Z6751,Z1558,Z1558⟩,⟨Z2852,(R Z7671 u52 52),Z2852,Z2852⟩,(R Z3947 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4334 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1020 84),(R Z5386 u107 107),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u102 Z1900 102),Z6877,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u1 Z395 1),(R Z4502 u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1175 71),(R Z5566 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,Z7157,Z2295,Z2295⟩,Z3517⟩,⟨⟨Z654,Z4949,Z654,Z654⟩,⟨Z1389,(R Z5820 u112 112),Z1389,Z1389⟩,⟨Z2660,Z7437,Z2660,Z2660⟩,Z3762⟩,⟨⟨(R u1 Z827 1),Z5214,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u127 Z1594 127),Z6773,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7739 u28 28) u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4099,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z5227,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1606,(R Z6783 u28 28),Z1606,Z1606⟩,⟨Z2910,(R Z7748 u28 28),Z2910,Z2910⟩⟩,⟨⟨Z268,(R Z4344 u112 112),Z268,Z268⟩,⟨Z1044,Z5393,Z1044,Z1044⟩,⟨Z1914,(R Z6893 u98 98),Z1914,Z1914⟩,Z3319⟩,⟨⟨(R u65 Z421 65),(R Z4603 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1196,Z5572,Z1196,Z1196⟩,⟨Z2336,Z7183,Z2336,Z2336⟩,Z3527⟩,⟨⟨(R u46 Z665 46),(R Z4957 u107 107),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1421,(R Z5826 u124 124),Z1421,Z1421⟩,⟨Z2665,(R Z7462 u98 98),Z2665,Z2665⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4203,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z894 84),(R (R Z5283 u107 107) u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1656,Z6811,Z1656,Z1656⟩,⟨(R u57 Z2939 57),(R Z7825 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4392,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1076,Z5425,Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R Z6980 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3359⟩,⟨⟨(R u76 Z478 76),(R Z4652 u112 112),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 Z1225 84),Z5628,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u46 Z2458 46),(R (R Z7249 u28 28) u98 98),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3589⟩,⟨⟨(R u7 Z710 7),(R Z4984 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1475,(R Z5866 u124 124),Z1475,Z1475⟩,⟨Z2761,(R (R Z7589 u28 28) u98 98),Z2761,Z2761⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4247 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z935,(R Z5310 u124 124),Z935,Z935⟩,⟨(R Z1735 u38 38),(R Z6837 u52 52),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z330 71),(R Z4436 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1116,(R Z5481 u112 112),Z1116,Z1116⟩,⟨Z2036,Z7077,Z2036,Z2036⟩,Z3417⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4699,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u121 Z1277 121),(R (R Z5677 u100 100) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2548 121),Z7313,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3641⟩,⟨⟨(R u71 Z746 71),(R Z5029 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1536 126),Z6737,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2825,Z7636,Z2825,Z2825⟩,Z3861⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4291,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1006 84),Z5344,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1822,(R Z6858 u98 98),Z1822,Z1822⟩,(R u127 Z3245 127)⟩,⟨⟨(R u71 Z362 71),(R (R Z4480 u100 100) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),(R (R Z5523 u100 100) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7132 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3475⟩,⟨⟨Z632,(R Z4935 u124 124),Z632,Z632⟩,⟨Z1355,(R Z5790 u107 107),Z1355,Z1355⟩,⟨(R Z2635 u52 52),Z7404,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3690⟩,⟨⟨(R u76 Z790 76),(R Z5052 u124 124),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1580,Z6757,Z1580,Z1580⟩,⟨(R u127 Z2859 127),(R Z7694 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4106,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z5233 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6787,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2914,(R (R Z7761 u28 28) u52 52),Z2914,Z2914⟩⟩,⟨⟨Z284,Z4350,Z284,Z284⟩,⟨Z1053,(R Z5398 u112 112),Z1053,Z1053⟩,⟨(R u102 Z1966 102),Z6920,(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z3326⟩,⟨⟨(R u65 Z428 65),Z4626,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1205 u20 20),(R Z5579 u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7207 u98 98),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3534⟩,⟨⟨Z681,Z4961,Z681,Z681⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5835 u124 124),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u84 Z2705 84),(R Z7472 u52 52),(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4222,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z901 84),Z5288,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1663 1),(R Z6816 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z317 7),Z4398,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,(R Z5436 u112 112),Z1088,Z1088⟩,⟨(R u71 Z2007 71),(R Z6996 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3376⟩,⟨⟨Z483,(R Z4662 u112 112),Z483,Z483⟩,⟨Z1232,(R Z5634 u112 112),Z1232,Z1232⟩,⟨Z2507,Z7258,Z2507,Z2507⟩,Z3596⟩,⟨⟨(R u7 Z719 7),(R (R Z4993 u100 100) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1484,Z6718,Z1484,Z1484⟩,⟨(R Z2770 u125 125),(R Z7594 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3829⟩⟩,⟨⟨⟨Z88,Z4259,Z88,Z88⟩,⟨(R u84 Z945 84),Z5319,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1773,(R Z6841 u28 28),Z1773,Z1773⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z334,Z4447,Z334,Z334⟩,⟨Z1125,(R Z5486 u124 124),Z1125,Z1125⟩,⟨(R Z2053 u38 38),(R Z7097 u28 28),(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3427⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4715 u124 124),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1288,(R Z5682 u100 100),Z1288,Z1288⟩,⟨Z2560,Z7325,Z2560,Z2560⟩,Z3647⟩,⟨⟨Z758,Z5033,Z758,Z758⟩,⟨(R u126 Z1544 126),Z6743,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2831,(R Z7647 u28 28),Z2831,Z2831⟩,Z3866⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4303,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1011 84),(R (R Z5354 u100 100) u107 107),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6864,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u71 Z366 71),(R (R Z4486 u100 100) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),(R (R Z5552 u107 107) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R Z7146 u98 98),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,Z3496⟩,⟨⟨Z644,(R Z4940 u100 100),Z644,Z644⟩,⟨(R Z1364 u28 28),(R (R (R Z5800 u107 107) u112 112) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2645,Z7416,Z2645,Z2645⟩,Z3696⟩,⟨⟨(R u76 Z801 76),Z5200,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1585,(R Z6762 u52 52),Z1585,Z1585⟩,⟨(R u127 Z2865 127),(R Z7706 u98 98),(R u127 Z2865 127),(R u127 Z2865 127)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4115 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z873,Z5243,Z873,Z873⟩,⟨Z1640,Z6795,Z1640,Z1640⟩,⟨Z2923,Z7777,Z2923,Z2923⟩⟩,⟨⟨(R u102 Z289 102),Z4359,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1060,Z5404,Z1060,Z1060⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),(R Z6936 u28 28),(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,Z3335⟩,⟨⟨Z440,Z4634,Z440,Z440⟩,⟨(R u84 Z1213 84),(R Z5590 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z7219 u98 98),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3550⟩,⟨⟨Z689,Z4971,Z689,Z689⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5841 u112 112) u124 124),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7529 u28 28) u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4226 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z905 84),(R Z5293 u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1698 65),Z6822,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z321 71),Z4406,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5448 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),Z7017,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3384⟩,⟨⟨Z512,Z4675,Z512,Z512⟩,⟨(R u57 Z1244 57),(R Z5645 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2518 57),(R Z7271 u98 98),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3615⟩,⟨⟨(R u7 Z725 7),(R Z4997 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1495 u125 125),(R Z6723 u98 98),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7606 u98 98),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4268 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,(R Z5328 u100 100),Z958,Z958⟩,⟨Z1788,(R Z6847 u28 28),Z1788,Z1788⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z338 7),Z4459,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1129,(R (R Z5492 u112 112) u124 124),Z1129,Z1129⟩,⟨(R u102 Z2072 102),Z7106,(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3443⟩,⟨⟨Z599,Z4923,Z599,Z599⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5688 u100 100) u112 112),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2590,Z7337,Z2590,Z2590⟩,Z3658⟩,⟨⟨Z774,(R Z5038 u112 112),Z774,Z774⟩,⟨Z1553,Z6748,Z1553,Z1553⟩,⟨Z2848,(R (R Z7665 u52 52) u98 98),Z2848,Z2848⟩,Z3911⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4315,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5360 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1894 u38 38),Z6873,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u71 Z370 71),(R Z4492 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),Z5560,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2210 u44 44),Z7152,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3503⟩,⟨⟨Z651,Z4946,Z651,Z651⟩,⟨Z1374,(R Z5817 u112 112),Z1374,Z1374⟩,⟨Z2652,Z7427,Z2652,Z2652⟩,Z3749⟩,⟨⟨(R u1 Z817 1),Z5208,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1590,(R Z6769 u28 28),Z1590,Z1590⟩,⟨Z2874,Z7712,Z2874,Z2874⟩,(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4195,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z885 u20 20),(R (R Z5251 u100 100) u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1652,Z6807,Z1652,Z1652⟩,⟨Z2927,(R (R Z7810 u52 52) u98 98),Z2927,Z2927⟩⟩,⟨⟨(R u102 Z293 102),(R Z4374 u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1072,(R Z5413 u124 124),Z1072,Z1072⟩,⟨(R u7 Z1986 7),(R Z6963 u98 98),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3352⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R Z4644 u124 124),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R u84 Z1221 84),(R Z5619 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2425 u63 63),Z7231,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3568⟩,⟨⟨(R Z702 u110 110),(R Z4977 u124 124),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5855 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2745 u61 61),(R Z7578 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4235,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z910,Z5299,Z910,Z910⟩,⟨(R u65 Z1704 65),(R Z6831 u98 98),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3018⟩,⟨⟨(R u71 Z326 71),(R Z4415 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1107,(R Z5475 u107 107),Z1107,Z1107⟩,⟨(R u71 Z2022 71),Z7048,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3390⟩,⟨⟨(R u76 Z525 76),(R Z4686 u124 124),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1268 121),(R (R (R Z5673 u100 100) u107 107) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2541 121),Z7295,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3620⟩,⟨⟨(R u71 Z739 71),(R Z5021 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1499 u125 125),Z6730,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2813 126),Z7612,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4285 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1000 84),Z5334,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6851,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z342 7),(R Z4464 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R Z5501 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2097 57),Z7123,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3469⟩,⟨⟨Z621,Z4931,Z621,Z621⟩,⟨(R Z1338 u122 122),(R Z5699 u100 100),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2612 u98 98) u122 122),Z7377,(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,Z3666⟩,⟨⟨Z782,Z5043,Z782,Z782⟩,⟨Z1559,Z6752,Z1559,Z1559⟩,⟨(R u127 Z2853 127),Z7672,(R u127 Z2853 127),(R u127 Z2853 127)⟩,Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4338,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1021 84),(R (R Z5388 u107 107) u124 124),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u102 Z1902 102),(R Z6883 u52 52),(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u1 Z398 1),(R Z4504 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1177,(R Z5567 u112 112),Z1177,Z1177⟩,⟨(R u46 Z2300 46),Z7164,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3519⟩,⟨⟨(R u46 Z656 46),(R Z4950 u124 124),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1390,(R (R Z5821 u112 112) u124 124),Z1390,Z1390⟩,⟨Z2661,(R (R Z7445 u28 28) u98 98),Z2661,Z2661⟩,Z3763⟩,⟨⟨(R u65 Z840 65),(R Z5215 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u127 Z1595 127),Z6774,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7741 u28 28) u98 98),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4094 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4100,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z5228 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1614,Z6784,Z1614,Z1614⟩,⟨Z2911,(R Z7749 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R Z269 u38 38),Z4346,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1046,Z5394,Z1046,Z1046⟩,⟨Z1923,Z6894,Z1923,Z1923⟩,Z3321⟩,⟨⟨(R u65 Z422 65),(R Z4621 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1197,Z5573,Z1197,Z1197⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7194 u98 98),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3528⟩,⟨⟨(R u46 Z667 46),Z4958,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u76 Z1423 76),(R Z5830 u124 124),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2693,(R Z7463 u98 98),Z2693,Z2693⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4206 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z895,(R Z5285 u112 112),Z895,Z895⟩,⟨Z1657,Z6812,Z1657,Z1657⟩,⟨(R u57 Z2941 57),(R Z7832 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4393 u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1077,(R Z5429 u124 124),Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R Z6984 u98 98),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3372⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z4654 u112 112),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u84 Z1226 84),Z5629,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2463,(R Z7250 u28 28),Z2463,Z2463⟩,Z3591⟩,⟨⟨(R u7 Z713 7),Z4985,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1476,Z6714,Z1476,Z1476⟩,⟨(R Z2766 u125 125),(R Z7590 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4248 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z938 u20 20),Z5314,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1767,Z6838,Z1767,Z1767⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z331 71),Z4440,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1119,Z5482,Z1119,Z1119⟩,⟨Z2047,(R Z7087 u98 98),Z2047,Z2047⟩,Z3422⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4703 u124 124),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u121 Z1279 121),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2550 121),Z7320,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3642⟩,⟨⟨(R u71 Z748 71),Z5030,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1539 126),(R Z6738 u28 28),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2826,(R Z7641 u52 52),Z2826,Z2826⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4292,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1007 84),(R Z5345 u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1825,(R Z6860 u98 98),Z1825,Z1825⟩,(R u127 Z3246 127)⟩,⟨⟨(R u71 Z363 71),(R Z4482 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R Z5524 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R Z7136 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3488⟩,⟨⟨Z635,Z4937,Z635,Z635⟩,⟨Z1358,(R (R Z5794 u107 107) u124 124),Z1358,Z1358⟩,⟨(R Z2637 u52 52),Z7412,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3691⟩,⟨⟨(R u76 Z795 76),(R Z5054 u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1581,Z6758,Z1581,Z1581⟩,⟨(R u127 Z2860 127),(R (R Z7695 u28 28) u52 52),(R u127 Z2860 127),(R u127 Z2860 127)⟩,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4107,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,(R Z5238 u107 107),Z859,Z859⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6788,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2916,(R Z7762 u28 28),Z2916,Z2916⟩⟩,⟨⟨(R u102 Z286 102),Z4354,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1054,(R Z5399 u112 112),Z1054,Z1054⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u110 110),(R Z6922 u28 28),(R (R u102 (R Z1971 u98 98) 102) u110 110),(R (R u102 (R Z1971 u98 98) 102) u110 110)⟩,Z3327⟩,⟨⟨(R u65 Z430 65),Z4627,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1207 u20 20),Z5581,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7208,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3545⟩,⟨⟨Z683,Z4962,Z683,Z683⟩,⟨(R u84 Z1431 84),(R Z5838 u112 112),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2713 u100 100) u124 124),(R Z7491 u28 28),(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4223,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z902 84),Z5289,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1666 1),Z6817,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z318 71),Z4399,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5437,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R (R Z6999 u28 28) u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3378⟩,⟨⟨(R u106 Z484 106),(R (R Z4666 u112 112) u124 124),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1235,(R (R Z5636 u112 112) u124 124),Z1235,Z1235⟩,⟨(R u57 Z2509 57),(R Z7265 u98 98),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3611⟩,⟨⟨(R u7 Z720 7),(R Z4994 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1485,Z6719,Z1485,Z1485⟩,⟨(R Z2771 u125 125),(R (R Z7595 u28 28) u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4263,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z948 84),(R Z5320 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1779,(R Z6842 u28 28),Z1779,Z1779⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z335 7),Z4451,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1126,(R Z5488 u112 112),Z1126,Z1126⟩,⟨(R Z2054 u38 38),(R Z7099 u98 98),(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3428⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4723 u124 124),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5684 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2570,Z7332,Z2570,Z2570⟩,Z3649⟩,⟨⟨Z761,(R Z5034 u124 124),Z761,Z761⟩,⟨(R u126 Z1545 126),Z6745,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2832,(R Z7649 u28 28),Z2832,Z2832⟩,Z3868⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4307 u124 124),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1012 84),(R Z5355 u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1871,Z6866,Z1871,Z1871⟩,(R u127 Z3256 127)⟩,⟨⟨(R u71 Z367 71),(R (R Z4487 u100 100) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1165 71),(R Z5553 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2202,(R Z7147 u98 98),Z2202,Z2202⟩,Z3498⟩,⟨⟨Z646,(R Z4943 u107 107),Z646,Z646⟩,⟨(R Z1365 u28 28),(R Z5804 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2646,Z7418,Z2646,Z2646⟩,Z3716⟩,⟨⟨(R Z808 u112 112),(R Z5201 u112 112),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u127 Z1586 127),Z6763,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2866 127),(R Z7707 u98 98),(R u127 Z2866 127),(R u127 Z2866 127)⟩,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4116 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z881,(R Z5245 u124 124),Z881,Z881⟩,⟨Z1641,Z6797,Z1641,Z1641⟩,⟨Z2924,(R Z7800 u98 98),Z2924,Z2924⟩⟩,⟨⟨Z290,(R Z4362 u124 124),Z290,Z290⟩,⟨Z1064,Z5405,Z1064,Z1064⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u110 110),(R Z6938 u98 98),(R (R u102 (R Z1976 u98 98) 102) u110 110),(R (R u102 (R Z1976 u98 98) 102) u110 110)⟩,Z3339⟩,⟨⟨Z446,Z4640,Z446,Z446⟩,⟨(R u84 Z1215 84),(R (R Z5591 u100 100) u112 112),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2401,Z7220,Z2401,Z2401⟩,Z3563⟩,⟨⟨Z692,(R Z4972 u112 112),Z692,Z692⟩,⟨Z1447,(R (R Z5845 u112 112) u124 124),Z1447,Z1447⟩,⟨(R (R Z2741 u54 54) u61 61),Z7547,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4227 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z906 84),(R Z5294 u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1700 65),Z6824,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z322 71),Z4407,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1103,(R Z5451 u100 100),Z1103,Z1103⟩,⟨(R u71 Z2018 71),(R Z7020 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3385⟩,⟨⟨(R Z514 u12 12),Z4678,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1245 57),Z5647,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2524 57),Z7273,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3616⟩,⟨⟨Z728,(R Z4998 u100 100),Z728,Z728⟩,⟨(R Z1496 u125 125),Z6724,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2807 126),(R Z7607 u98 98),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4279 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,(R Z5331 u107 107),Z969,Z969⟩,⟨Z1791,(R Z6848 u98 98),Z1791,Z1791⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z339 7),(R Z4461 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),Z5494,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z7110 u98 98),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3445⟩,⟨⟨Z609,(R Z4925 u100 100),Z609,Z609⟩,⟨Z1328,(R (R Z5689 u100 100) u112 112),Z1328,Z1328⟩,⟨(R (R Z2607 u98 98) u122 122),(R Z7345 u98 98),(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,Z3661⟩,⟨⟨Z778,(R Z5039 u112 112),Z778,Z778⟩,⟨Z1554,Z6749,Z1554,Z1554⟩,⟨(R Z2849 u63 63),Z7667,(R Z2849 u63 63),(R Z2849 u63 63)⟩,Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4319,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1018 84),(R (R Z5383 u107 107) u112 112),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u102 Z1898 102),Z6875,(R u102 Z1898 102),(R u102 Z1898 102)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u1 Z389 1),(R Z4494 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),Z5563,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2212 u44 44),Z7153,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3505⟩,⟨⟨Z652,Z4947,Z652,Z652⟩,⟨Z1379,(R Z5818 u112 112),Z1379,Z1379⟩,⟨Z2656,(R Z7434 u28 28),Z2656,Z2656⟩,Z3756⟩,⟨⟨(R u1 Z823 1),(R Z5210 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1591,(R Z6771 u98 98),Z1591,Z1591⟩,⟨Z2878,Z7713,Z2878,Z2878⟩,(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4198,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),(R Z5277 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1653,(R Z6808 u28 28),Z1653,Z1653⟩,⟨Z2928,(R (R Z7817 u52 52) u98 98),Z2928,Z2928⟩⟩,⟨⟨Z294,(R Z4385 u107 107),Z294,Z294⟩,⟨Z1073,(R Z5415 u124 124),Z1073,Z1073⟩,⟨(R u7 Z1987 7),Z6964,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3353⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z4649 u112 112),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1222,(R (R Z5623 u107 107) u124 124),Z1222,Z1222⟩,⟨(R u127 Z2441 127),(R Z7240 u98 98),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3570⟩,⟨⟨(R Z703 u110 110),(R Z4979 u100 100),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5857,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2748,(R Z7580 u98 98),Z2748,Z2748⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4239,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z915,Z5300,Z915,Z915⟩,⟨(R Z1706 u98 98),Z6832,(R Z1706 u98 98),(R Z1706 u98 98)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z327 71),(R Z4422 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,(R Z5476 u107 107),Z1108,Z1108⟩,⟨(R u71 Z2023 71),Z7057,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3412⟩,⟨⟨(R Z545 u107 107),(R Z4687 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 Z1270 121),(R (R Z5674 u100 100) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2542 121),(R Z7297 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3627⟩,⟨⟨(R u71 Z740 71),(R (R Z5022 u107 107) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1530 126),Z6731,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7613,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3858⟩⟩,⟨⟨⟨Z141,(R Z4286 u112 112),Z141,Z141⟩,⟨(R u84 Z1002 84),(R Z5338 u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6854 u52 52),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u7 Z343 7),(R (R Z4477 u100 100) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),(R Z5506 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2099 57),Z7127,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3470⟩,⟨⟨Z628,Z4932,Z628,Z628⟩,⟨(R Z1339 u122 122),(R (R Z5703 u100 100) u124 124),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2613,Z7378,Z2613,Z2613⟩,Z3668⟩,⟨⟨(R Z783 u12 12),Z5044,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1564,Z6753,Z1564,Z1564⟩,⟨Z2854,(R (R Z7689 u28 28) u98 98),Z2854,Z2854⟩,Z4053⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4340,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1022 84),(R Z5390 u112 112),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u102 Z1903 102),Z6884,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u1 Z402 1),(R (R Z4506 u100 100) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1182,(R Z5568 u112 112),Z1182,Z1182⟩,⟨Z2310,Z7166,Z2310,Z2310⟩,Z3521⟩,⟨⟨Z657,Z4952,Z657,Z657⟩,⟨Z1391,Z5823,Z1391,Z1391⟩,⟨Z2662,(R Z7446 u28 28),Z2662,Z2662⟩,Z3764⟩,⟨⟨(R u65 Z843 65),Z5216,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u127 Z1597 127),Z6779,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7743 u28 28) u98 98),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4096 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27770 ok27770)
