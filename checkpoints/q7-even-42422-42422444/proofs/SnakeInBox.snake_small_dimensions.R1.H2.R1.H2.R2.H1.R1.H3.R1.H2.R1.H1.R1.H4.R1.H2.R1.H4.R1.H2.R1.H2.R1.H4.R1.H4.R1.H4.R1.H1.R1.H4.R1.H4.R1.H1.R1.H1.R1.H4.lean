import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s39277 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424633) (lf 6272586614173472079880) (lf 90117)) (node (lf 15369347237) (lf 1053967666459263076) (lf 765696601867157530) (lf 15369347237)) (node (lf 5033730115) (lf 9371999926323713490988) (lf 5033730115) (lf 5033730115)) (node (lf 811059) (lf 1035947767908483148) (lf 811059) (lf 811059))) (node (node (lf 1138699) (lf 981870490002604060) (lf 882780300064096264) (lf 1138699)) (node (lf 26941055131661) (lf 981884780365135896) (lf 7010591501604692099110) (lf 26941055131661)) (node (lf 128657491845258) (lf 9150620987438333214772) (lf 128657491845258) (lf 128657491845258)) (node (lf 8523735103) (lf 137997836353544) (lf 8523735103) (lf 8523735103))) (node (node (lf 46732801155093) (lf 100064886882358) (lf 7010528436916257636364) (lf 46732801155093)) (node (lf 12550856883) (lf 6641602571436743295004) (lf 1071961172301643838) (lf 12550856883)) (node (lf 1558297154224275530) (lf 9372062982216054931510) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244321) (lf 1130511268944838682) (lf 3244321) (lf 3244321))) (node (node (lf 1286173) (lf 119856096297032) (lf 7453250299084138692628) (lf 1286173)) (node (lf 66524816023577) (lf 8634112140179386712092) (lf 66524816023577) (lf 66524816023577)) (node (lf 131407143297191) (lf 981902372551442496) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342667) (lf 138001460822078) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1138823) (lf 94567060045848) (lf 74773770272776) (lf 1138823)) (node (lf 10847144912193109417990) (lf 1144050653854679160) (lf 891806189405683744) (lf 10847144912193109417990)) (node (lf 55530236715075) (lf 9371783757939645825076) (lf 55530236715075) (lf 55530236715075)) (node (lf 1859763) (lf 9150548947436481200212) (lf 1859763) (lf 1859763))) (node (node (lf 81000833945388945089052676) (lf 94567328645164) (lf 6272559594774731063308) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 117653516058648) (lf 909818391173873702) (lf 130303739076749)) (node (lf 6107603027) (lf 100060390490166) (lf 6107603027) (lf 6107603027)) (node (lf 3252619) (lf 1130484879725854732) (lf 3252619) (lf 3252619))) (node (node (lf 954862087519248516) (lf 102263910105146) (lf 7453340366678639755276) (lf 954862087519248516)) (node (lf 103915996995749) (lf 9371756723147742019612) (lf 103915996995749) (lf 103915996995749)) (node (lf 1859683) (lf 1035930175722291258) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 16442523680) (lf 3457325) (lf 3457325))) (node (node (lf 103364630364300) (lf 125353386082380) (lf 909808495569223700) (lf 103364630364300)) (node (lf 105016045559963) (lf 8412535047308448284716) (lf 105016045559963) (lf 105016045559963)) (node (lf 1925227) (lf 1117019159478976576) (lf 1925227) (lf 1925227)) (node (lf 3490135) (lf 16442523742) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409392645) (lf 116557292929048) (lf 747672311242735624) (lf 1409392645)) (node (lf 12416589989) (lf 1144000075715018776) (lf 909835981346619424) (lf 12416589989)) (node (lf 47834058006599) (lf 1035926877187407924) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798647) (lf 8486484176279750525014) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 98965106720820) (lf 6789077436038792790028) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 116553870311448) (lf 7453376411968333201450) (lf 7449468967)) (node (lf 46734814781461) (lf 1053942375476953142) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195149) (lf 1130496974890811412) (lf 3195149) (lf 3195149))) (node (node (lf 18143619768341) (lf 5100797963) (lf 6272568606372032331796) (lf 18143619768341)) (node (lf 31339772698647) (lf 963856087936139292) (lf 31339772698647) (lf 31339772698647)) (node (lf 1876069) (lf 9150611983537613340730) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 137999850127398) (lf 3424567) (lf 3424567))) (node (node (lf 87045020344130017658339344) (lf 1035944469373550603) (lf 6789140491931134230550) (lf 87045020344130017658339344)) (node (lf 12684992669) (lf 1053936877918748716) (lf 12684992669) (lf 12684992669)) (node (lf 15906726061) (lf 1035944469373550664) (lf 15906726061) (lf 15906726061)) (node (lf 3506533) (lf 7453115184498247565320) (lf 3506533) (lf 3506533)))) (node (node (node (lf 73735) (lf 139647037456408) (lf 792708308187611144) (lf 73735)) (node (lf 90068884478223274941366282) (lf 98960878764056) (lf 7231952429390097743908) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 9150539922645040398388) (lf 57729259970569) (lf 57729259970569)) (node (lf 1693419988264484920) (lf 9150639022727563657306) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 82814444134824463330082835) (lf 981883684142137396) (lf 882782497342226444) (lf 82814444134824463330082835)) (node (lf 1369129474381430800) (lf 1053959967663112216) (lf 7453376419664914595896) (lf 1369129474381430800)) (node (lf 12618104422856248672278) (lf 8486466144289054965814) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293463) (lf 1130496975025029142) (lf 3293463) (lf 3293463))) (node (node (lf 50031738724379) (lf 126453166161984) (lf 765693303332274196) (lf 50031738724379)) (node (lf 7010591510958326464662) (lf 1144000075715411996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 61029942616163) (lf 139646433034304) (lf 61029942616163) (lf 61029942616163)) (node (lf 3359043) (lf 138000521297968) (lf 3359043) (lf 3359043))) (node (node (lf 15235113123) (lf 1026940568519524363) (lf 828744801788035094) (lf 15235113123)) (node (lf 105015844192430) (lf 8634031084182186917932) (lf 105015844192430) (lf 105015844192430)) (node (lf 16040943791) (lf 1053968763756265544) (lf 16040943791) (lf 16040943791)) (node (lf 3539307) (lf 5682272789415183171592) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 155659) (lf 3539321) (lf 7231817306008113594376) (lf 155659)) (node (lf 125906229502117) (lf 1144039659006836836) (lf 909811792090497050) (lf 125906229502117)) (node (lf 13624713411) (lf 819754093328646196) (lf 13624713411) (lf 13624713411)) (node (lf 2056437) (lf 1053967664244621388) (lf 2056437) (lf 2056437))) (node (node (lf 614411) (lf 1053928084040663068) (lf 891787499318853640) (lf 614411)) (node (lf 1351106279510458380) (lf 1116992771199516696) (lf 828753597209968678) (lf 1351106279510458380)) (node (lf 1495237412451287052) (lf 9372062981116543303732) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140204310388927) (lf 1130504670667014152) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 99516339626131) (lf 1026920779659116598) (lf 765688908775505932) (lf 99516339626131)) (node (lf 12550824083) (lf 8633850931400998748188) (lf 909834883848290372) (lf 12550824083)) (node (lf 12765570287405265141786) (lf 963872580610555962) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211559) (lf 137999044902938) (lf 3211559) (lf 3211559))) (node (node (lf 18143888187405) (lf 126450682888203) (lf 7453313349478921994260) (lf 18143888187405)) (node (lf 16711622839) (lf 9372062967922403770396) (lf 16711622839) (lf 16711622839)) (node (lf 1071983720075411622) (lf 1117010363385823296) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457357) (lf 1130514570298343492) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1204363) (lf 98965375057944) (lf 6493992579054663139336) (lf 1204363)) (node (lf 15503515811) (lf 810733698323546136) (lf 855785088431357984) (lf 15503515811)) (node (lf 55531042086981) (lf 963869282075672628) (lf 55531042086981) (lf 55531042086981)) (node (lf 2007269) (lf 9150566961834990714964) (lf 2007269) (lf 2007269))) (node (node (lf 774704907278172292) (lf 963864887586111532) (lf 7231790286609372577804) (lf 774704907278172292)) (node (lf 8707709976289488486540) (lf 128649974513688) (lf 6789194546121779052586) (lf 8707709976289488486540)) (node (lf 5839151123) (lf 981884780365217846) (lf 5839151123) (lf 5839151123)) (node (lf 3326211) (lf 1130496974353940492) (lf 3326211) (lf 3326211))) (node (node (lf 30238650343447) (lf 981886982677020730) (lf 882782499087351820) (lf 30238650343447)) (node (lf 103916265447573) (lf 7822239228152575868956) (lf 103916265447573) (lf 103916265447573)) (node (lf 7181492323) (lf 1026922976333365306) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 1103483074781839396) (lf 3211569) (lf 3211569))) (node (node (lf 2214846487) (lf 126450682920971) (lf 7010456384819777716246) (lf 2214846487)) (node (lf 105015911211163) (lf 837764092986343468) (lf 105015911211163) (lf 105015911211163)) (node (lf 1630363545428901930) (lf 1144050653250650176) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3473755) (lf 5460866824533992112136) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630814725) (lf 117653515730955) (lf 6789167505832317108232) (lf 4630814725)) (node (lf 828759099600830600) (lf 94563100622872) (lf 111057654333472) (lf 828759099600830600)) (node (lf 98530627489893313900199942) (lf 954862082686812212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712130775) (lf 9150611998930776129622) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140957193) (lf 98960878764043) (lf 7453160222693544607756) (lf 1140957193)) (node (lf 12819243183) (lf 126450682920984) (lf 828759095439196208) (lf 12819243183)) (node (lf 1531270608053633044) (lf 963870381587398710) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211535) (lf 1130507970007253012) (lf 3211535) (lf 3211535))) (node (node (lf 31338296188951) (lf 116557561364544) (lf 7231799298206673846292) (lf 31338296188951)) (node (lf 93696104730989123407855654) (lf 1053928081825726492) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1603338648727339044) (lf 9371981919621785370682) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3391803) (lf 1130507971483648042) (lf 3391803) (lf 3391803))) (node (node (lf 2617548835) (lf 1117009263874179083) (lf 7305658333195195957270) (lf 2617548835)) (node (lf 69823350956091) (lf 963864884029227052) (lf 69823350956091) (lf 69823350956091)) (node (lf 1957999) (lf 981902372551442504) (lf 1957999) (lf 1957999)) (node (lf 3424615) (lf 5682263782215928414216) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1122439) (lf 810733698323546123) (lf 7453313342881852227592) (lf 1122439)) (node (lf 102815948431523) (lf 981883680853491736) (lf 7231979450987862016036) (lf 102815948431523)) (node (lf 1663051) (lf 8634040095779488186420) (lf 1663051) (lf 1663051)) (node (lf 2056427) (lf 9371981942711529554020) (lf 2056427) (lf 2056427))) (node (node (lf 14161191059) (lf 1053941275965161483) (lf 76972793528332) (lf 14161191059)) (node (lf 1450157) (lf 1117012562409111576) (lf 909828286778523704) (lf 1450157)) (node (lf 14430134423) (lf 8412697182392592056374) (lf 14430134423) (lf 14430134423)) (node (lf 3195163) (lf 1130512368188047382) (lf 3195163) (lf 3195163))) (node (node (lf 85232590831888008332066826) (lf 128652189450304) (lf 882786895388737556) (lf 85232590831888008332066826)) (node (lf 9076653869361651826838) (lf 8486457122796149047324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 57731273252903) (lf 125351037075520) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227975) (lf 1103489673193881656) (lf 3227975) (lf 3227975))) (node (node (lf 55528357404707) (lf 1053962168632688730) (lf 855766398881218582) (lf 55528357404707)) (node (lf 1144019321196298414) (lf 8486466138791496826924) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 140203773485287) (lf 1144050653250650184) (lf 140203773485287) (lf 140203773485287)) (node (lf 3309935) (lf 6272568599774962565128) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548883) (lf 3359103) (lf 747672307484590088) (lf 548883)) (node (lf 1368103) (lf 1117019160754192486) (lf 7453250302382673575962) (lf 1368103)) (node (lf 14161600707) (lf 8412535051706494795828) (lf 14161600707) (lf 14161600707)) (node (lf 2056439) (lf 1117019159478976588) (lf 2056439) (lf 2056439))) (node (node (lf 1663115) (lf 1144000075715018763) (lf 909801898499457032) (lf 1663115)) (node (lf 103915728511147) (lf 981886979388424216) (lf 7305766428382346068006) (lf 103915728511147)) (node (lf 5302214727) (lf 7822257256844736544822) (lf 5302214727) (lf 5302214727)) (node (lf 140204511707326) (lf 1103490769484300296) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 117108525670533) (lf 1053942377423388726) (lf 7305703363693911605260) (lf 117108525670533)) (node (lf 31339638579221) (lf 810733699129049116) (lf 108858631241798) (lf 31339638579221)) (node (lf 1126020317460381850) (lf 1053944574500143162) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326247) (lf 138000118136864) (lf 3326247) (lf 3326247))) (node (node (lf 1279038238836817932) (lf 128652189450312) (lf 855765300040679444) (lf 1279038238836817932)) (node (lf 34638576050203) (lf 8633886968994110799916) (lf 34638576050203) (lf 34638576050203)) (node (lf 66527500755045) (lf 1053962166686400576) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391829) (lf 1103512763743715396) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597587) (lf 102263909990424) (lf 738665112659066888) (lf 1597587)) (node (lf 127005875364007) (lf 85767007469592) (lf 101161378447392) (lf 127005875364007)) (node (lf 125358554259650) (lf 1053941275965259828) (lf 125358554259650) (lf 125358554259650)) (node (lf 8523817079) (lf 9150611997831264501844) (lf 8523817079) (lf 8523817079))) (node (node (lf 139275) (lf 1035922481624170540) (lf 666609717644263436) (lf 139275)) (node (lf 3288719403) (lf 116553870278680) (lf 7453313361573549899818) (lf 3288719403)) (node (lf 14295916691) (lf 1116992771199598646) (lf 14295916691) (lf 14295916691)) (node (lf 3547567) (lf 1130514566540247052) (lf 3547567) (lf 3547567))) (node (node (lf 84022336846697872777953286) (lf 1053944576715079738) (lf 891789699013197836) (lf 84022336846697872777953286)) (node (lf 9002857885867424759956) (lf 9371765730346996776988) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15369789635) (lf 8043744288718243676218) (lf 15369789635) (lf 15369789635)) (node (lf 3375413) (lf 1130534359360454692) (lf 3375413) (lf 3375413))) (node (node (lf 4228112411) (lf 136347495530503) (lf 855766396733489174) (lf 4228112411)) (node (lf 9224227824150619963546) (lf 9371783753541599313964) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 131407411765419) (lf 125351037075528) (lf 131407411765419) (lf 131407411765419)) (node (lf 3277151) (lf 6051162634893771505672) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221568645) (lf 125353654517784) (lf 7453250292487068925960) (lf 13221568645)) (node (lf 101166882275464) (lf 1026915279751708696) (lf 7231871364596804927524) (lf 101166882275464)) (node (lf 127008023044291) (lf 1053941275965358132) (lf 127008023044291) (lf 127008023044291)) (node (lf 17114783927) (lf 9371981935014948159574) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288473609) (lf 954862086109429812) (lf 6272586616372495335436) (lf 3288473609)) (node (lf 16040452267) (lf 1026937269984591896) (lf 7453340390867895566392) (lf 16040452267)) (node (lf 117112149942421) (lf 1144014369366573110) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326223) (lf 137998642167828) (lf 3326223) (lf 3326223))) (node (node (lf 31337759285257) (lf 119855827861568) (lf 693635708623208468) (lf 31337759285257)) (node (lf 105015777091763) (lf 954848888547246108) (lf 105015777091763) (lf 105015777091763)) (node (lf 125909316706469) (lf 5100863552) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522875) (lf 138000118644778) (lf 3522875) (lf 3522875))) (node (node (lf 11208532131) (lf 1026938371845161046) (lf 7010528442413815775254) (lf 11208532131)) (node (lf 69823216705591) (lf 954857684640301100) (lf 69823216705591) (lf 69823216705591)) (node (lf 69826438324303) (lf 1117010363385823304) (lf 69826438324303) (lf 69826438324303)) (node (lf 3228009) (lf 6789068426640514777096) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1122313) (lf 837755296490422283) (lf 7231979435594699227144) (lf 1122313)) (node (lf 129204361715875) (lf 1116991671687872536) (lf 891802893152731172) (lf 129204361715875)) (node (lf 58829174300739) (lf 8486484157588052852788) (lf 58829174300739) (lf 58829174300739)) (node (lf 2056381) (lf 9150639029324633423974) (lf 2056381) (lf 2056381))) (node (node (lf 12013756563) (lf 1116991672963498036) (lf 7305649320498383061004) (lf 12013756563)) (node (lf 3557187619) (lf 1117018059967332376) (lf 7453367415764194721854) (lf 3557187619)) (node (lf 1108003719927611542) (lf 9371927874227233570870) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326235) (lf 1130534358420930582) (lf 3326235) (lf 3326235))) (node (node (lf 120407060603027) (lf 139646432968711) (lf 81370840039444) (lf 120407060603027)) (node (lf 31339772813337) (lf 8043744272225569259548) (lf 31339772813337) (lf 31339772813337)) (node (lf 108203214782563847118798918) (lf 139646433067072) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408201) (lf 134702523285560) (lf 3408201) (lf 3408201))) (node (node (lf 55528894275589) (lf 1117012562409111563) (lf 882787997316579350) (lf 55528894275589)) (node (lf 4362592305) (lf 8634058105779951190060) (lf 4362592305) (lf 4362592305)) (node (lf 16040960177) (lf 1035944469373550668) (lf 16040960177) (lf 16040960177)) (node (lf 3391859) (lf 7231799291609604079624) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138821) (lf 136348770959367) (lf 882780298318970888) (lf 1138821)) (node (lf 56628540203047) (lf 1117021359509012586) (lf 882790196339834906) (lf 56628540203047)) (node (lf 8338874188302428700867) (lf 9371765743541136310324) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056419) (lf 8043744303011894837332) (lf 2056419) (lf 2056419))) (node (node (lf 42334217707533) (lf 837764098019508268) (lf 5682263784414951669772) (lf 42334217707533)) (node (lf 130303739125925) (lf 1144016568389681176) (lf 882796793409601574) (lf 130303739125925)) (node (lf 7449731143) (lf 8486340043499488362550) (lf 7449731143) (lf 7449731143)) (node (lf 3162371) (lf 134699302060040) (lf 3162371) (lf 3162371))) (node (node (lf 954848892909928580) (lf 1144014370239397942) (lf 7453313345080875483148) (lf 954848892909928580)) (node (lf 11363446580124630417428) (lf 8412526031313100505116) (lf 130849266532446) (lf 11363446580124630417428)) (node (lf 69825364418591) (lf 954865381221662778) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260715) (lf 134703328296992) (lf 3260715) (lf 3260715))) (node (node (lf 103914386186381) (lf 139647037456456) (lf 882786897804951572) (lf 103914386186381)) (node (lf 1414164371814563866) (lf 819749694476828716) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1621361843598311524) (lf 1053967664244621376) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3539285) (lf 1130534361642156102) (lf 3539285) (lf 3539285)))) (node (node (node (lf 872488965) (lf 9060286488) (lf 7010510420318724866056) (lf 872488965)) (node (lf 11208532105) (lf 1026906483658555416) (lf 891820483057057824) (lf 11208532105)) (node (lf 1026937276495052932) (lf 954862082686779444) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8523800679) (lf 9150639019429028773972) (lf 8523800679) (lf 8523800679))) (node (node (lf 253963) (lf 1116987274916986924) (lf 6051207673089068548108) (lf 253963)) (node (lf 3154468903) (lf 126450682888216) (lf 7453340383171314171946) (lf 3154468903)) (node (lf 14698569923) (lf 963870381587365942) (lf 14698569923) (lf 14698569923)) (node (lf 3260681) (lf 137998641659924) (lf 3260681) (lf 3260681))) (node (node (lf 100065692762246) (lf 1144016568389681163) (lf 76972794036236) (lf 100065692762246)) (node (lf 1499191) (lf 9150422815860589019164) (lf 1499191) (lf 1499191)) (node (lf 15504007331) (lf 8486484160886587736122) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 1130504672680280102) (lf 3506485) (lf 3506485))) (node (node (lf 6375858207) (lf 963886874261880843) (lf 82469680578582) (lf 6375858207)) (node (lf 12685107373) (lf 963864884029161516) (lf 12685107373) (lf 12685107373)) (node (lf 9224435015574619766954) (lf 139646433067080) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3375461) (lf 6789032397843495747592) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074183301) (lf 136348502523928) (lf 6789194527430081380360) (lf 11074183301)) (node (lf 58827831877675) (lf 1144008871808172056) (lf 765702103586127908) (lf 58827831877675)) (node (lf 1035945575395639430) (lf 8043735278220454035508) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9372063017957162926262) (lf 9150612001129799385178) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1812111379) (lf 963869282075574283) (lf 7453178237092054122508) (lf 1812111379)) (node (lf 1450033) (lf 1144030862041055256) (lf 7453367412465659838520) (lf 1450033)) (node (lf 52232641470535) (lf 8634031089679745056822) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162391) (lf 1130488178931875862) (lf 3162391) (lf 3162391))) (node (node (lf 10330428900450345582600) (lf 125351036977163) (lf 7305604288900155785236) (lf 10330428900450345582600)) (node (lf 105015777091735) (lf 1116978477548503068) (lf 105015777091735) (lf 105015777091735)) (node (lf 1099004218327990436) (lf 125351037042752) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3350935) (lf 1103489672657010736) (lf 3350935) (lf 3350935))) (node (node (lf 11476983971) (lf 1053959967663112203) (lf 7231952421693516349462) (lf 11476983971)) (node (lf 105015911309487) (lf 1116987273641558060) (lf 105015911309487) (lf 105015911309487)) (node (lf 13503584176538449985582) (lf 1144034160575987784) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3391851) (lf 7453151213295266594824) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79791760533807327459983364) (lf 85771235721244) (lf 855758702970912776) (lf 79791760533807327459983364)) (node (lf 8633913990596238000266) (lf 100060390408216) (lf 7305676356389798494246) (lf 8633913990596238000266)) (node (lf 99740291233317385788735498) (lf 8634103146174271488052) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 137455329968316) (lf 1130484879457419272) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 15944596496403) (lf 100064618348598) (lf 7010510422517748121612) (lf 15944596496403)) (node (lf 12282405043) (lf 1144040757645852696) (lf 891817186803892286) (lf 12282405043)) (node (lf 2040021) (lf 9150620988537844842550) (lf 2040021) (lf 2040021)) (node (lf 3490077) (lf 1130496975293464602) (lf 3490077) (lf 3490077))) (node (node (lf 981870491076804746) (lf 9060319304) (lf 738671709057744916) (lf 981870491076804746)) (node (lf 66524279136281) (lf 9150566931048665137180) (lf 66524279136281) (lf 66524279136281)) (node (lf 131407143526567) (lf 1035944469373550656) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195211) (lf 1130512370872401982) (lf 3195211) (lf 3195211))) (node (node (lf 15369281699) (lf 1144034161448697946) (lf 909809594409762838) (lf 15369281699)) (node (lf 4362477601) (lf 9150611975841031946284) (lf 4362477601) (lf 4362477601)) (node (lf 974947) (lf 1035945568885194828) (lf 974947) (lf 974947)) (node (lf 3539315) (lf 675614717875765256) (lf 3539315) (lf 3539315)))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 6493947543058389352456) (lf 155653)) (node (lf 12148056197) (lf 1117018059967332363) (lf 855768595756744730) (lf 12148056197)) (node (lf 5033746499) (lf 9372062976718496792620) (lf 5033746499) (lf 5033746499)) (node (lf 679987) (lf 1117012562409111628) (lf 679987) (lf 679987))) (node (node (lf 106507) (lf 1026906483658555403) (lf 882780300735184904) (lf 106507)) (node (lf 24741897609229) (lf 1026920777309929496) (lf 7231952430489609371686) (lf 24741897609229)) (node (lf 1053962173196812426) (lf 9371981916323250487348) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8523604031) (lf 1130496974085505032) (lf 8523604031) (lf 8523604031))) (node (node (lf 46732801187861) (lf 954863182198259723) (lf 7231889365801174908940) (lf 46732801187861)) (node (lf 12282388643) (lf 774704902110019612) (lf 7453376426261984362564) (lf 12282388643)) (node (lf 1558297154224275482) (lf 102259413745722) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277089) (lf 1130512368456482842) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236565) (lf 125353386082376) (lf 7010591491709087449108) (lf 18143888236565)) (node (lf 11511056563710617616408) (lf 9150620974244193681436) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 135805189808295) (lf 1026938369496236096) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375437) (lf 1130534361105285182) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1204359) (lf 94560952975371) (lf 1071931485487104008) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 1144050653250650123) (lf 909820588183601184) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 98960878862388) (lf 46734412161093) (lf 46734412161093)) (node (lf 1728691) (lf 9371909876321398472788) (lf 1728691) (lf 1728691))) (node (node (lf 81000834017446539126980612) (lf 94563100622859) (lf 6493920523659648335884) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 119852807749656) (lf 8781559997477323096102) (lf 6936768500368374268044)) (node (lf 5704933443) (lf 100060658925622) (lf 5704933443) (lf 5704933443)) (node (lf 3260675) (lf 1130488178260787212) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 102263910137914) (lf 855760901994168332) (lf 1237015)) (node (lf 103915996995733) (lf 819740898383806492) (lf 103915996995733) (lf 103915996995733)) (node (lf 6913040483) (lf 1053944574500208698) (lf 6913040483) (lf 6913040483)) (node (lf 3506477) (lf 138004682096672) (lf 3506477) (lf 3506477))) (node (node (lf 846763051944411276) (lf 125351037075467) (lf 81370840547348) (lf 846763051944411276)) (node (lf 103916399648923) (lf 8633895976193365557292) (lf 103916399648923) (lf 103916399648923)) (node (lf 61030076604459) (lf 1144040757645852736) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359067) (lf 16845176926) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630618117) (lf 116553869885451) (lf 747672311913824264) (lf 4630618117)) (node (lf 11879620745) (lf 810742494416699416) (lf 108857959956512) (lf 11879620745)) (node (lf 56630151028807) (lf 1053941275965325364) (lf 56630151028807) (lf 56630151028807)) (node (lf 7986667575) (lf 9150566962934502342742) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433739) (lf 98960341893131) (lf 7010438364923710062604) (lf 1433739)) (node (lf 7449600047) (lf 117653516156952) (lf 891806191687614506) (lf 7449600047)) (node (lf 186922681647172) (lf 1116992771199664182) (lf 186922681647172) (lf 186922681647172)) (node (lf 3244301) (lf 1103478675661520916) (lf 3244301) (lf 3244301))) (node (node (lf 13745439023113) (lf 9328754752) (lf 6493929535256949604372) (lf 13745439023113)) (node (lf 65424767508503) (lf 981870486714056732) (lf 65424767508503) (lf 65424767508503)) (node (lf 57731139264581) (lf 9371972912422530613306) (lf 57731139264581) (lf 57731139264581)) (node (lf 3522871) (lf 1130534359494672422) (lf 3522871) (lf 3522871))) (node (node (lf 10625473221738958618640) (lf 1053958870097805396) (lf 738672809240461334) (lf 10625473221738958618640)) (node (lf 851282596235411612) (lf 1116987273641459756) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1941733) (lf 1053958868151468104) (lf 1941733) (lf 1941733)) (node (lf 3539301) (lf 630578720930889736) (lf 3539301) (lf 3539301)))) (node (node (node (lf 188423) (lf 139646432641035) (lf 7010591485112017682440) (lf 188423)) (node (lf 90068884532267569981440010) (lf 98961147199512) (lf 7305739405685070168100) (lf 90068884532267569981440010)) (node (lf 1477237857281687620) (lf 9371900851529957670964) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16712130745) (lf 9371999951612480929882) (lf 16712130745) (lf 16712130745))) (node (node (lf 10134659219) (lf 1026919677798285323) (lf 891789696731185164) (lf 10134659219)) (node (lf 11879702701) (lf 1117010363385823256) (lf 891813887597920312) (lf 11879702701)) (node (lf 12618104419007622332438) (lf 8634040096878999814198) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3326231) (lf 1130500273559961622) (lf 3326231) (lf 3326231))) (node (node (lf 50031738740763) (lf 128649974513671) (lf 792714901499150356) (lf 50031738740763)) (node (lf 9076653869361651925158) (lf 7896161312436369653788) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 57731273482279) (lf 116553870311488) (lf 57731273482279) (lf 57731273482279)) (node (lf 3195205) (lf 1130534360165761072) (lf 3195205) (lf 3195205))) (node (node (lf 8338730055520019054755) (lf 1026940571136852058) (lf 7231979443291280621590) (lf 8338730055520019054755)) (node (lf 139650796044470) (lf 9150539918246993887276) (lf 139650796044470) (lf 139650796044470)) (node (lf 17114718439) (lf 1117019159478976584) (lf 17114718439) (lf 17114718439)) (node (lf 3162479) (lf 675614713043927048) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 286731) (lf 3187075) (lf 7305604282303086018568) (lf 286731)) (node (lf 125905692565637) (lf 1053968765970890854) (lf 84669374922778) (lf 125905692565637)) (node (lf 14161584323) (lf 7822239241346715402292) (lf 14161584323) (lf 14161584323)) (node (lf 2007267) (lf 1117018059967332428) (lf 2007267) (lf 2007267))) (node (node (lf 1155211) (lf 1116978478555529244) (lf 891787499989942280) (lf 1155211)) (node (lf 1351104630041640972) (lf 1144014369366392856) (lf 828753597881057318) (lf 1351104630041640972)) (node (lf 182524098199564) (lf 837769590544482358) (lf 182524098199564) (lf 182524098199564)) (node (lf 140204511772910) (lf 1130507969201946632) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 117108525670547) (lf 1026920777309929483) (lf 765688909446594572) (lf 117108525670547)) (node (lf 6863008549520194945170) (lf 9150359765465805717532) (lf 107759119614020) (lf 6863008549520194945170)) (node (lf 137453652033738) (lf 981886979388473402) (lf 137453652033738) (lf 137453652033738)) (node (lf 3227943) (lf 1130534358689366042) (lf 3227943) (lf 3227943))) (node (node (lf 10477894764999764770828) (lf 126453166161992) (lf 828743701605318676) (lf 10477894764999764770828)) (node (lf 16711622837) (lf 810742495222071340) (lf 16711622837) (lf 16711622837)) (node (lf 1108012517094375590) (lf 1144031961552699456) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490125) (lf 134703328510020) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335435) (lf 100064618266648) (lf 7305649318299359805448) (lf 1335435)) (node (lf 12282355879) (lf 819740897712504856) (lf 882806686598234144) (lf 12282355879)) (node (lf 97926681115941660810297348) (lf 981883680853590068) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2007253) (lf 9371927890719907987540) (lf 2007253) (lf 2007253))) (node (node (lf 85771370446980) (lf 981879285827190828) (lf 7305577262904345001996) (lf 85771370446980)) (node (lf 8707709974640019669132) (lf 136347495432216) (lf 792726999885283370) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 1026920777310011446) (lf 14430150867) (lf 14430150867)) (node (lf 3416479) (lf 1130500272888872972) (lf 3416479) (lf 3416479))) (node (node (lf 47830836387863) (lf 1026922978950807610) (lf 882782499758440460) (lf 47830836387863)) (node (lf 101716973625493) (lf 8043600157037493141532) (lf 101716973625493) (lf 101716973625493)) (node (lf 7181459523) (lf 1116994970222952506) (lf 7181459523) (lf 7181459523)) (node (lf 3244337) (lf 1130504672546062372) (lf 3244337) (lf 3244337))) (node (node (lf 4228128799) (lf 126453166161996) (lf 693636812295585814) (lf 4228128799)) (node (lf 102816351084699) (lf 8043618180232095678508) (lf 102816351084699) (lf 102816351084699)) (node (lf 1630361895557480490) (lf 116553870311496) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3490139) (lf 5534653800828964536328) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9463472261) (lf 119856096296984) (lf 7010528434717234380808) (lf 9463472261)) (node (lf 101166882275492) (lf 954857684640038936) (lf 6980091936) (lf 101166882275492)) (node (lf 98531217785703672605851654) (lf 981883680853688372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712130743) (lf 9371972927815693402198) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731789) (lf 98965375221812) (lf 675616916899020812) (lf 2214731789)) (node (lf 16040468655) (lf 136347495530520) (lf 882802290967740464) (lf 16040468655)) (node (lf 186922681532436) (lf 1026920777310109750) (lf 186922681532436) (lf 186922681532436)) (node (lf 3244303) (lf 1103489670777962516) (lf 3244303) (lf 3244303))) (node (node (lf 31337759301641) (lf 117656804573248) (lf 7305586274501646270484) (lf 31337759301641)) (node (lf 93696104730989123407855638) (lf 1116978477548437532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 13134550210374361710628) (lf 9150639005135377612858) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3440955) (lf 1130512369530224682) (lf 3440955) (lf 3440955))) (node (node (lf 2885984291) (lf 1117009265149542484) (lf 7453232285785140805654) (lf 2885984291)) (node (lf 69823350956087) (lf 1026915279751938092) (lf 69823350956087) (lf 69823350956087)) (node (lf 69826438324327) (lf 1026938369496236104) (lf 69826438324327) (lf 69826438324327)) (node (lf 3457383) (lf 666607513789169672) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1237127) (lf 810733704162213916) (lf 828737104535552008) (lf 1237127)) (node (lf 129204227498147) (lf 1026919677798285336) (lf 855774096133701668) (lf 129204227498147)) (node (lf 50033081294923) (lf 9150548929844295155764) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056411) (lf 9150639028225121796196) (lf 2056411) (lf 2056411))) (node (node (lf 10403111059) (lf 1053941278180196404) (lf 6789140486433576091660) (lf 10403111059)) (node (lf 1466419) (lf 1144034160575987736) (lf 101162049847352) (lf 1466419)) (node (lf 14430036119) (lf 8486484158687564480566) (lf 14430036119) (lf 14430036119)) (node (lf 3244315) (lf 1130514567211335702) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897477251082) (lf 136348502523968) (lf 891794094777696276) (lf 85232590957989897477251082)) (node (lf 9076653868811560468630) (lf 8634031075386093895708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 56631493189671) (lf 126450682921024) (lf 56631493189671) (lf 56631493189671)) (node (lf 3260743) (lf 1130511270958104632) (lf 3260743) (lf 3260743))) (node (node (lf 55528894275619) (lf 1053962166686400523) (lf 855766399552307222) (lf 55528894275619)) (node (lf 35738356228145) (lf 9150548925446248644652) (lf 35738356228145) (lf 35738356228145)) (node (lf 140203773452463) (lf 963886874261880908) (lf 140203773452463) (lf 140203773452463)) (node (lf 3342703) (lf 6493929528659879837704) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 792708304429383688) (lf 548899)) (node (lf 30239724199971) (lf 1144040758250029158) (lf 7305739400187512029210) (lf 30239724199971)) (node (lf 15235342531) (lf 8486322028001467220020) (lf 15235342531) (lf 15235342531)) (node (lf 2023651) (lf 1117021358502264908) (lf 2023651) (lf 2023651))) (node (node (lf 1155085) (lf 810742494416699403) (lf 74773770780680) (lf 1155085)) (node (lf 97318390292621) (lf 1026922976333217816) (lf 7453340380972290916390) (lf 97318390292621)) (node (lf 6375989323) (lf 7896044233139708969014) (lf 6375989323) (lf 6375989323)) (node (lf 1040505) (lf 1130512367248523272) (lf 1040505) (lf 1040505))) (node (node (lf 117110136348821) (lf 1116992772206690358) (lf 792710507210866700) (lf 117110136348821)) (node (lf 31339638464533) (lf 810733699665920028) (lf 1071965570348073030) (lf 31339638464533)) (node (lf 69825364451415) (lf 1116994970222854202) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162411) (lf 138000520839200) (lf 3162411) (lf 3162411))) (node (node (lf 1279039888305586188) (lf 136348502523976) (lf 7305793440084505690132) (lf 1279039888305586188)) (node (lf 32439015923739) (lf 9150395803058917769260) (lf 32439015923739) (lf 32439015923739)) (node (lf 57731273498697) (lf 1117012562409111616) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424597) (lf 1130514570432561222) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597603) (lf 9060220952) (lf 6272640657369000624136) (lf 1597603)) (node (lf 8486322024707295297670) (lf 954848888546885656) (lf 101162049536032) (lf 8486322024707295297670)) (node (lf 116561454579844) (lf 1116991671687970868) (lf 116561454579844) (lf 116561454579844)) (node (lf 8121147495) (lf 9371972926716181774420) (lf 8121147495) (lf 8121147495))) (node (node (lf 253969) (lf 1053936877918584843) (lf 8781316788803793485836) (lf 253969)) (node (lf 3288719399) (lf 117653516124184) (lf 828755796904312874) (lf 3288719399)) (node (lf 14698602707) (lf 1144014369366474806) (lf 14698602707) (lf 14698602707)) (node (lf 3178761) (lf 137998105296908) (lf 3178761) (lf 3178761))) (node (node (lf 84023517438318590189256710) (lf 1116994970222805003) (lf 909804096851623948) (lf 84023517438318590189256710)) (node (lf 9002839869819446395028) (lf 837755296893321244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15369789603) (lf 8486466146488078221370) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 1130496976098770982) (lf 3391797) (lf 3391797))) (node (node (lf 6375596059) (lf 136348502523980) (lf 882787994900365334) (lf 6375596059)) (node (lf 9224218816401005428890) (lf 94562832351276) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224444023324234498250) (lf 126450682921032) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3318163) (lf 6124949611188743929864) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 126452897726488) (lf 765686709752250376) (lf 10000375941)) (node (lf 101166882259080) (lf 1035922479140667416) (lf 7305658340891777351716) (lf 101166882259080)) (node (lf 117661100425350) (lf 1116991671688069172) (lf 117661100425350) (lf 117661100425350)) (node (lf 16577781975) (lf 9150639020528540401750) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288604689) (lf 954862082686615563) (lf 7010456379322219577356) (lf 3288604689)) (node (lf 12819226791) (lf 1035944469373550616) (lf 855785090578890808) (lf 12819226791)) (node (lf 14295802005) (lf 7896161326730020814902) (lf 14295802005) (lf 14295802005)) (node (lf 3391763) (lf 134700107366420) (lf 3391763) (lf 3391763))) (node (node (lf 31338296188937) (lf 119852807749643) (lf 6272586620770541846548) (lf 31338296188937)) (node (lf 101717107957927) (lf 963856087936204828) (lf 101717107957927) (lf 101717107957927)) (node (lf 130307497435301) (lf 116553870278720) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244351) (lf 1130534359763107882) (lf 3244351) (lf 3244351))) (node (node (lf 11476967587) (lf 1035945571099918422) (lf 7453250300183650320406) (lf 11476967587)) (node (lf 96114251527134608856825886) (lf 1026915279751970860) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69826438291535) (lf 1144031961552699464) (lf 69826438291535) (lf 69826438291535)) (node (lf 3309929) (lf 7010429355525432049672) (lf 3309929) (lf 3309929)))) (node (node (node (lf 40133852209157) (lf 837755301926486044) (lf 7305766411889671651336) (lf 40133852209157)) (node (lf 6862972516324592599178) (lf 1144013269854748696) (lf 90166933569572) (lf 6862972516324592599178)) (node (lf 58829979639883) (lf 9150566944242804670516) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007277) (lf 9372063008604333998182) (lf 2007277) (lf 2007277))) (node (node (lf 14161240211) (lf 1144013269854748683) (lf 738667311011233804) (lf 14161240211)) (node (lf 3959873587) (lf 1144039658134208536) (lf 882809986878046270) (lf 3959873587)) (node (lf 1761493) (lf 9150611981338590085174) (lf 1761493) (lf 1761493)) (node (lf 3375389) (lf 137999044313114) (lf 3375389) (lf 3375389))) (node (node (lf 120409073885339) (lf 139647037456448) (lf 7010501419716539875348) (lf 120409073885339)) (node (lf 66524279136309) (lf 8486466129995403804700) (lf 66524279136309) (lf 66524279136309)) (node (lf 108203214782563847118798886) (lf 963886874261880896) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457353) (lf 138001058168888) (lf 3457353) (lf 3457353))) (node (node (lf 10773348927598900822020) (lf 1117012563684425818) (lf 7453376400973216923670) (lf 10773348927598900822020)) (node (lf 4362592289) (lf 9150566939844758159404) (lf 4362592289) (lf 4362592289)) (node (lf 1958065) (lf 1053958868151468108) (lf 1958065) (lf 1958065)) (node (lf 3424627) (lf 7305586267904576503816) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1204357) (lf 85770966892568) (lf 891787497707929608) (lf 1204357)) (node (lf 10846928735012479320070) (lf 1117021358502264843) (lf 891802890870751264) (lf 10846928735012479320070)) (node (lf 1613893) (lf 837768491032854580) (lf 1613893) (lf 1613893)) (node (lf 2056403) (lf 8412679184486756958292) (lf 2056403) (lf 2056403))) (node (node (lf 42333143932933) (lf 94562295316487) (lf 666609712812425228) (lf 42333143932933)) (node (lf 97318390243469) (lf 4832362520) (lf 7453376409769309945894) (lf 97318390243469)) (node (lf 7449862223) (lf 8633913996089433210934) (lf 7449862223) (lf 7449862223)) (node (lf 3187075) (lf 137997836943368) (lf 3187075) (lf 3187075))) (node (node (lf 954862087519248530) (lf 102263641604154) (lf 828739304229896204) (lf 954862087519248530)) (node (lf 1387137825643986964) (lf 8486313007608072929308) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12913288357382577569822) (lf 963872580610621498) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3309867) (lf 134703462531104) (lf 3309867) (lf 3309867))) (node (node (lf 103914386137229) (lf 116557292929100) (lf 7453376399873705295892) (lf 103914386137229)) (node (lf 1414162721943142426) (lf 819749695013699628) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1621353597059760200) (lf 1117018059967332416) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3359063) (lf 138002266046538) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409359877) (lf 9328721944) (lf 7231871349203642138632) (lf 1409359877)) (node (lf 12416589991) (lf 1035913683047514136) (lf 909834881834975264) (lf 12416589991)) (node (lf 125358554259588) (lf 963869282075738164) (lf 125358554259588) (lf 125358554259588)) (node (lf 8523800663) (lf 9371999948313946046548) (lf 8523800663) (lf 8523800663))) (node (node (lf 385031) (lf 1144008871808172043) (lf 6124994649384040972300) (lf 385031)) (node (lf 4228243499) (lf 128649974579224) (lf 855777394668585002) (lf 4228243499)) (node (lf 14698569875) (lf 981884780365283382) (lf 14698569875) (lf 14698569875)) (node (lf 3293449) (lf 1103472078591655956) (lf 3293449) (lf 3293449))) (node (node (lf 117657878806662) (lf 1144016569262653498) (lf 5682272796012252938260) (lf 117657878806662)) (node (lf 31339772796967) (lf 85766739329052) (lf 31339772796967) (lf 31339772796967)) (node (lf 15772442819) (lf 8634058113476532584506) (lf 15772442819) (lf 15772442819)) (node (lf 3522869) (lf 1130507971215212582) (lf 3522869) (lf 3522869))) (node (node (lf 35736342749209) (lf 981901273039798283) (lf 82470351667222) (lf 35736342749209)) (node (lf 12685107357) (lf 981879282807078956) (lf 12685107357) (lf 12685107357)) (node (lf 9224444022773874507946) (lf 963886874261880904) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3391845) (lf 7010393326728413020168) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221666949) (lf 136347495104523) (lf 7010555456314998652936) (lf 13221666949)) (node (lf 58827831894059) (lf 819754091852234776) (lf 6789194542823244169252) (lf 58827831894059)) (node (lf 57729259987013) (lf 8412670159695316156468) (lf 57729259987013) (lf 57729259987013)) (node (lf 2039929) (lf 8634112174264247173210) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 963869285632622644) (lf 765688905285763084) (lf 1812127763)) (node (lf 35737416622125) (lf 981902372551442456) (lf 882806688343162936) (lf 35737416622125)) (node (lf 65427317907527) (lf 9150539923744552026166) (lf 65427317907527) (lf 65427317907527)) (node (lf 3211543) (lf 137998775877654) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 125353654517824) (lf 7453178241490100633620) (lf 1269787)) (node (lf 135802505339063) (lf 1026906483658948636) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003074083391570215076) (lf 126450682888256) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 1130512369932877872) (lf 3408193) (lf 3408193))) (node (node (lf 12013854883) (lf 1117010363385823243) (lf 7305739397988488773654) (lf 12013854883)) (node (lf 140200551866551) (lf 1144008871808434220) (lf 140200551866551) (lf 140200551866551)) (node (lf 13503584176538181550126) (lf 1053967664244621384) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3441003) (lf 666607517949919240) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9740205138888510980100) (lf 954848888546885643) (lf 8781505937789120135176) (lf 9740205138888510980100)) (node (lf 8633913991695749628042) (lf 100060658843672) (lf 7453250308979743342630) (lf 8633913991695749628042)) (node (lf 129207314768067) (lf 9150611980239078457396) (lf 129207314768067) (lf 129207314768067)) (node (lf 2089087) (lf 1103464381204840456) (lf 2089087) (lf 2089087))) (node (node (lf 29138736029715) (lf 100059853537291) (lf 7305658327697637818380) (lf 29138736029715)) (node (lf 12550840499) (lf 1117021358502264856) (lf 8781541996272953114686) (lf 12550840499)) (node (lf 16644751572) (lf 9371981917422762115126) (lf 16644751572) (lf 16644751572)) (node (lf 3522845) (lf 1130500273828397082) (lf 3522845) (lf 3522845))) (node (node (lf 981886983818403978) (lf 9328754760) (lf 6789149498030877360148) (lf 981886983818403978)) (node (lf 35737953542169) (lf 8634103132980131954716) (lf 35737953542169) (lf 35737953542169)) (node (lf 127008828350631) (lf 1053958868151468096) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244363) (lf 1130514569895690302) (lf 3244363) (lf 3244363))) (node (node (lf 125905692565667) (lf 1035953267681312868) (lf 909809595080851478) (lf 125905692565667)) (node (lf 11806208975238511067168) (lf 9371972904725949218860) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 974931) (lf 1117010363385823308) (lf 974931) (lf 974931)) (node (lf 3252619) (lf 8781325793804024987656) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 6789095448238279049224) (lf 286725)) (node (lf 15369412773) (lf 1117018061242564708) (lf 882790193923620890) (lf 15369412773)) (node (lf 97322144410151951708749891) (lf 819754092523339828) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1666396739890462770) (lf 1144034160575987788) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 221195) (lf 1035913685531148316) (lf 8781532959386884407304) (lf 221195)) (node (lf 26941055082509) (lf 1035927976698888216) (lf 7305739406784581795878) (lf 26941055082509)) (node (lf 42336231399437) (lf 9150639001836842729524) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438225983) (lf 1130500272620437512) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 83417800140907063963435012) (lf 963870384875814966) (lf 7305676342096147333132) (lf 83417800140907063963435012)) (node (lf 12282388627) (lf 774704902915325980) (lf 891820484667686980) (lf 12282388627)) (node (lf 1558297154224209946) (lf 102259682181178) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195173) (lf 1130514567479771162) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236557) (lf 125353654517832) (lf 7231952420594004721684) (lf 18143888236557)) (node (lf 12416639157) (lf 9150638988642703196188) (lf 12416639157) (lf 12416639157)) (node (lf 1108016365720846534) (lf 1035945568885194816) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391821) (lf 1103490773510832196) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335431) (lf 94567328481304) (lf 6125057697579801018376) (lf 1335431)) (node (lf 11745419427) (lf 1144050654123114616) (lf 882802288551657504) (lf 11745419427)) (node (lf 55530505183301) (lf 98961147297844) (lf 55530505183301) (lf 55530505183301)) (node (lf 9224480056518695862450) (lf 8412697198885266473044) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81000834017453136398098442) (lf 954857688062918700) (lf 6789068428839538032652) (lf 81000834017453136398098442)) (node (lf 8707709976289488486564) (lf 125351036977176) (lf 91266445197350) (lf 8707709976289488486564)) (node (lf 6107619411) (lf 954863182198341686) (lf 6107619411) (lf 6107619411)) (node (lf 3293443) (lf 137998104789004) (lf 3293443) (lf 3293443))) (node (node (lf 30238247673875) (lf 954865381221548043) (lf 7305793435686459179020) (lf 30238247673875)) (node (lf 99517816152213) (lf 819740898920677404) (lf 99517816152213) (lf 99517816152213)) (node (lf 7181475939) (lf 1116994970222919738) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 1130494776941264932) (lf 3522861) (lf 3522861))) (node (node (lf 103364630315148) (lf 125353654517836) (lf 693636808134836246) (lf 103364630315148)) (node (lf 103916399583387) (lf 9150404810258172526636) (lf 103916399583387) (lf 103916399583387)) (node (lf 1630363545429098570) (lf 1117021358502264896) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3391835) (lf 138004682096734) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483200005) (lf 116557561364504) (lf 8781397851398063046664) (lf 2483200005)) (node (lf 12416491657) (lf 94562295316504) (lf 108858631045152) (lf 12416491657)) (node (lf 56630687899719) (lf 1116991671688036404) (lf 56630687899719) (lf 56630687899719)) (node (lf 17114800375) (lf 9371927891819419615318) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433735) (lf 98965375156276) (lf 7231799293808627335180) (lf 1433735)) (node (lf 11879702699) (lf 119852807847960) (lf 8781541985277836836906) (lf 11879702699)) (node (lf 186922681647124) (lf 1144014369366540342) (lf 186922681647124) (lf 186922681647124)) (node (lf 3293453) (lf 1130500273425743892) (lf 3293453) (lf 3293453))) (node (node (lf 31337759301653) (lf 116557292929088) (lf 6789077440436839301140) (lf 31337759301653)) (node (lf 34638307581975) (lf 1026906483658850332) (lf 34638307581975) (lf 34638307581975)) (node (lf 57731139018789) (lf 8634112156672061128762) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178809) (lf 1130500274902138922) (lf 3178809) (lf 3178809))) (node (node (lf 10625612834976808796176) (lf 1053958868151468043) (lf 6789149499130388987926) (lf 10625612834976808796176)) (node (lf 1564735) (lf 1144008871808335916) (lf 1564735) (lf 1564735)) (node (lf 1941677) (lf 1117009263874179144) (lf 1941677) (lf 1941677)) (node (lf 3359079) (lf 630578721601978376) (lf 3359079) (lf 3359079)))) (node (node (node (lf 319495) (lf 774704900767711243) (lf 7231952413996934955016) (lf 319495)) (node (lf 102816082665643) (lf 954862082686615576) (lf 7453313358275015016484) (lf 102816082665643)) (node (lf 12101532526851584983048) (lf 8043744285419708792884) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 136905708437688) (lf 9372063002007264231514) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10403094675) (lf 1026919680415924276) (lf 909804095509102604) (lf 10403094675)) (node (lf 11879702701) (lf 1026940568519524376) (lf 891813888269008952) (lf 11879702701)) (node (lf 12618104422856248573974) (lf 9150548930943806783542) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3408153) (lf 1130504671606538262) (lf 3408153) (lf 3408153))) (node (node (lf 50031738707987) (lf 128651921014848) (lf 828743699054985236) (lf 50031738707987)) (node (lf 9076653869361651925142) (lf 8043735265026314502172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 61029942616135) (lf 117653516156992) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162439) (lf 1103486374658949176) (lf 3162439) (lf 3162439))) (node (node (lf 1351717) (lf 1035947770123173978) (lf 7305766419586253045782) (lf 1351717)) (node (lf 139650796044462) (lf 9371900847131911159852) (lf 139650796044462) (lf 139650796044462)) (node (lf 16040911023) (lf 1144040757645852744) (lf 16040911023) (lf 16040911023)) (node (lf 3244399) (lf 6051207670890045292552) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 548875) (lf 3219847) (lf 7453178234893030866952) (lf 548875)) (node (lf 125906229436549) (lf 1117019160485757030) (lf 6789149501329412243482) (lf 125906229436549)) (node (lf 15235326147) (lf 7896026217641687826484) (lf 15235326147) (lf 15235326147)) (node (lf 2007251) (lf 1144039658134208588) (lf 2007251) (lf 2007251))) (node (node (lf 1269899) (lf 1116978477548142603) (lf 8781541966586139164680) (lf 1269899)) (node (lf 1351106279510409228) (lf 102258876825624) (lf 8781478932684030279718) (lf 1351106279510409228)) (node (lf 1495237412451287052) (lf 837769591081353270) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1148555360443678910) (lf 1103489669972656136) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 117110136283283) (lf 1035927978913873974) (lf 8781415867995595816972) (lf 117110136283283)) (node (lf 1482805) (lf 9371720694350722990108) (lf 909835983359918150) (lf 1482805)) (node (lf 137453652033690) (lf 1026922976333267002) (lf 137453652033690) (lf 137453652033690)) (node (lf 3260711) (lf 137999715434528) (lf 3260711) (lf 3260711))) (node (node (lf 1279039888305635348) (lf 128651921014856) (lf 828743702276407316) (lf 1279039888305635348)) (node (lf 136351858475188) (lf 7822230229749414133804) (lf 136351858475188) (lf 136351858475188)) (node (lf 1108016365720617126) (lf 1026940568519524416) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539277) (lf 138001863393348) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1597579) (lf 100059182202891) (lf 7453223270889304653832) (lf 1597579)) (node (lf 15503581351) (lf 85766202163224) (lf 891813885987192864) (lf 15503581351)) (node (lf 125908377182403) (lf 1026919677798383668) (lf 125908377182403) (lf 125908377182403)) (node (lf 2007221) (lf 8486529211176512684116) (lf 2007221) (lf 2007221))) (node (node (lf 94567463469188) (lf 981879286095626284) (lf 7453151215494289850380) (lf 94567463469188)) (node (lf 8707709976289488437388) (lf 139646432968728) (lf 7010591503803715354666) (lf 8707709976289488437388)) (node (lf 14698586323) (lf 1035927976698970166) (lf 14698586323) (lf 14698586323)) (node (lf 3449251) (lf 1130507969470382092) (lf 3449251) (lf 3449251))) (node (node (lf 47832447000599) (lf 1035930178205564986) (lf 8781532961585907662860) (lf 47832447000599)) (node (lf 103915996881045) (lf 8633895967397272535068) (lf 103915996881045) (lf 103915996881045)) (node (lf 15504023779) (lf 9150539925943575281722) (lf 15504023779) (lf 15504023779)) (node (lf 3260721) (lf 1130507971080994852) (lf 3260721) (lf 3260721))) (node (node (lf 6375612447) (lf 128649974611979) (lf 792716001010778134) (lf 6375612447)) (node (lf 9224227824150620029098) (lf 8633913990591875072044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13355938164155175485482) (lf 117653516157000) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3539291) (lf 5682227753418909384712) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10000343173) (lf 125353386082328) (lf 7231889363602151653384) (lf 10000343173)) (node (lf 96768164659336) (lf 963864884028997656) (lf 6789149506826970382372) (lf 96768164659336)) (node (lf 98531217821735768226848774) (lf 1026919677798481972) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17114783975) (lf 8634112172065223917654) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288473613) (lf 98961147199499) (lf 8781325796003048243212) (lf 3288473613)) (node (lf 11745452199) (lf 139646433067032) (lf 7231979461982978293816) (lf 11745452199)) (node (lf 14295916741) (lf 1053942375476985910) (lf 14295916741) (lf 14295916741)) (node (lf 3260687) (lf 1130512368053829652) (lf 3260687) (lf 3260687))) (node (node (lf 18143619751945) (lf 117653516058635) (lf 7453160227091591118868) (lf 18143619751945)) (node (lf 93696104703966975552176150) (lf 1144000075715313692) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1603336999258325028) (lf 9371999934020294885434) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473723) (lf 1130514568553513002) (lf 3473723) (lf 3473723))) (node (node (lf 2886000675) (lf 1144030862041055243) (lf 747680008495218710) (lf 2886000675)) (node (lf 69823350956063) (lf 1035922479140896812) (lf 69823350956063) (lf 69823350956063)) (node (lf 61030076833871) (lf 1035945568885194824) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539303) (lf 6124985639985762959368) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1368199) (lf 819740897712504843) (lf 828737105206640648) (lf 1368199)) (node (lf 129205167038635) (lf 1035926877187244056) (lf 882795693226885156) (lf 129205167038635)) (node (lf 50032947060803) (lf 9371909858729212428340) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056379) (lf 9371999957110039068772) (lf 2056379) (lf 2056379))) (node (node (lf 12013723795) (lf 1116991672695062580) (lf 7010501415318493364236) (lf 12013723795)) (node (lf 3691421747) (lf 1035953265466703896) (lf 1071957873766760504) (lf 3691421747)) (node (lf 16577650839) (lf 8634058111277509328950) (lf 16577650839) (lf 16577650839)) (node (lf 3277083) (lf 137998776385558) (lf 3277083) (lf 3277083))) (node (node (lf 85232590957989897410068490) (lf 136347495432203) (lf 909808493555613716) (lf 85232590957989897410068490)) (node (lf 1515577) (lf 9150539909450900865052) (lf 1515577) (lf 1515577)) (node (lf 61029808136231) (lf 128649974612032) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293511) (lf 1103490772705525816) (lf 3293511) (lf 3293511))) (node (node (lf 29140078338053) (lf 1053962168901124186) (lf 7305793441184017317910) (lf 29140078338053)) (node (lf 35738356228129) (lf 9371909854331165917228) (lf 35738356228129) (lf 35738356228129)) (node (lf 1144045712696983726) (lf 981901273039798348) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3482023) (lf 6789077433839769534472) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9059893259) (lf 828737101985218568) (lf 77978150488493595035746308)) (node (lf 56628003266595) (lf 1144040757645852683) (lf 7305766421785276301338) (lf 56628003266595)) (node (lf 14161633475) (lf 8633895980591412068404) (lf 14161633475) (lf 14161633475)) (node (lf 2023635) (lf 1144042956669141068) (lf 2023635) (lf 2023635))) (node (node (lf 24740957921293) (lf 819749693805658123) (lf 1071931485487693832) (lf 24740957921293)) (node (lf 103915460059301) (lf 1053944574500093976) (lf 855775194974240806) (lf 103915460059301)) (node (lf 7449731147) (lf 8043618185729653817398) (lf 7449731147) (lf 7449731147)) (node (lf 1040449) (lf 1130514566271811592) (lf 1040449) (lf 1040449))) (node (node (lf 117110136283269) (lf 1116992772475125814) (lf 7010591487311040937996) (lf 117110136283269)) (node (lf 1387139475112869924) (lf 7822230220953321111580) (lf 111057654497354) (lf 1387139475112869924)) (node (lf 69825364451407) (lf 1144016568389730362) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195179) (lf 138001057775648) (lf 3195179) (lf 3195179))) (node (node (lf 86322065875085) (lf 136347495497739) (lf 7453367392674450538516) (lf 86322065875085)) (node (lf 1414164371814629418) (lf 9371756731943835041836) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66527500755017) (lf 1144034160575987776) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473749) (lf 138001997611078) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7158066364012550996100) (lf 4295163915) (lf 6494001586253917896712) (lf 7158066364012550996100)) (node (lf 11879637157) (lf 963856087935844376) (lf 882809985133166624) (lf 11879637157)) (node (lf 125357547602052) (lf 1144013269854847028) (lf 125357547602052) (lf 125357547602052)) (node (lf 8121147479) (lf 9150621005030519259220) (lf 8121147479) (lf 8121147479))) (node (node (lf 385041) (lf 1053936880133685292) (lf 5682272791614206427148) (lf 385041)) (node (lf 4228259887) (lf 119852807815192) (lf 7231979454286396899370) (lf 4228259887)) (node (lf 14430134467) (lf 100060658991158) (lf 14430134467) (lf 14430134467)) (node (lf 3211529) (lf 1130534357749841932) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546408279781031942) (lf 1116994971498381370) (lf 909804097522712588) (lf 84023517546408279781031942)) (node (lf 9002857884217955877012) (lf 7822257242551085383708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15772475619) (lf 9150548933142830039098) (lf 15772475619) (lf 15772475619)) (node (lf 3424565) (lf 1130500274633703462) (lf 3424565) (lf 3424565))) (node (node (lf 4228112407) (lf 136347495530507) (lf 891795194289324054) (lf 4228112407)) (node (lf 9224227823600260169882) (lf 94563100786732) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224444023324234498218) (lf 128649974612040) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3342687) (lf 6272523563778688778248) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074117765) (lf 126453166161944) (lf 765686710423339016) (lf 11074117765)) (node (lf 1400875) (lf 1053936877918584856) (lf 747687705076613156) (lf 1400875)) (node (lf 126457193447558) (lf 1144013269854945332) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577781943) (lf 9371999949413457674326) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 954862086377865268) (lf 7231817308207136849932) (lf 1204243)) (node (lf 16040452263) (lf 1053958868151468056) (lf 855785091249979448) (lf 16040452263)) (node (lf 1098995421161226388) (lf 8043735279319965663286) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178773) (lf 137998642249748) (lf 3178773) (lf 3178773))) (node (node (lf 10330428900450345598996) (lf 119856096297024) (lf 7010456383720266088468) (lf 10330428900450345598996)) (node (lf 101717107957911) (lf 1026906483658915868) (lf 101717107957911) (lf 101717107957911)) (node (lf 1099008066820260036) (lf 117653516124224) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3277119) (lf 1130504673351368752) (lf 3277119) (lf 3277119))) (node (node (lf 12013838499) (lf 1035945568885194763) (lf 765694407004733462) (lf 12013838499)) (node (lf 96114251527134608588390430) (lf 1035922479140929580) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69826438291503) (lf 1035947767908483144) (lf 69826438291503) (lf 69826438291503)) (node (lf 3342697) (lf 7231790284410349322248) (lf 3342697) (lf 3342697)))) (node (node (node (lf 40133852274697) (lf 85766202163211) (lf 7453340364479616499720) (lf 40133852274697)) (node (lf 8633859947400709554314) (lf 837769590141796376) (lf 6789167522324991524902) (lf 8633859947400709554314)) (node (lf 58829979607107) (lf 9371927873127721943092) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007229) (lf 9372063010803357253738) (lf 2007229) (lf 2007229))) (node (node (lf 7748434236364146507923) (lf 837769595577647158) (lf 738667311682322444) (lf 7748434236364146507923)) (node (lf 3691405347) (lf 1053968763756265496) (lf 882809987549134910) (lf 3691405347)) (node (lf 16711868629) (lf 9371972910223507357750) (lf 16711868629) (lf 16711868629)) (node (lf 3440925) (lf 1130493676758532122) (lf 3440925) (lf 3440925))) (node (node (lf 120409073868947) (lf 139646432968715) (lf 7231862348601457147924) (lf 120409073868947)) (node (lf 35737953558553) (lf 9150548916650155622428) (lf 35737953558553) (lf 35737953558553)) (node (lf 108203214755541699262988326) (lf 981901273039798336) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490121) (lf 1103489673596534846) (lf 3490121) (lf 3490121))) (node (node (lf 11611185315) (lf 1144034161180262490) (lf 891795195900248086) (lf 11611185315)) (node (lf 35737953509409) (lf 9371927868729675431980) (lf 35737953509409) (lf 35737953509409)) (node (lf 1941681) (lf 1117009263874179148) (lf 1941681) (lf 1941681)) (node (lf 3473779) (lf 7453160220494521352200) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1335429) (lf 85763786211339) (lf 909801896485847048) (lf 1335429)) (node (lf 10847144907794593103878) (lf 1117021359777448042) (lf 828753594659684384) (lf 10847144907794593103878)) (node (lf 42336097181763) (lf 8043618184630142189620) (lf 42336097181763) (lf 42336097181763)) (node (lf 2056371) (lf 8486466160781729382484) (lf 2056371) (lf 2056371))) (node (node (lf 42334217805837) (lf 94567060209708) (lf 6051198665889813790732) (lf 42334217805837)) (node (lf 130304007577741) (lf 5100797976) (lf 891803991993270310) (lf 130304007577741)) (node (lf 1728595) (lf 9150422830154240180278) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 1130534357481406472) (lf 3195139) (lf 3195139))) (node (node (lf 954862087049461892) (lf 102258876825611) (lf 7231979437793722482700) (lf 954862087049461892)) (node (lf 1387139475112755220) (lf 8633886960198017777692) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 12913288357382309134366) (lf 981886979388538938) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3375405) (lf 138002265882656) (lf 3375405) (lf 3375405))) (node (node (lf 86321998758028) (lf 117657073008716) (lf 891794096388620308) (lf 86321998758028)) (node (lf 105016045559987) (lf 7822239236948668891180) (lf 105016045559987) (lf 105016045559987)) (node (lf 13282196222757368004680) (lf 1144039658134208576) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3408215) (lf 138002266128458) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2483101701) (lf 9060319256) (lf 7305658325498614562824) (lf 2483101701)) (node (lf 11879637129) (lf 1053928081825431576) (lf 107758448312352) (lf 11879637129)) (node (lf 1630279) (lf 981883680853655604) (lf 1630279) (lf 1630279)) (node (lf 8523800631) (lf 9372062998708729348180) (lf 8523800631) (lf 8523800631))) (node (node (lf 647199) (lf 819754097288069172) (lf 6272568601973985820684) (lf 647199)) (node (lf 7449468971) (lf 136347495497752) (lf 7305793452179133595690) (lf 7449468971)) (node (lf 8043744303020015894674) (lf 1026920777310076982) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3326217) (lf 1130493676355878932) (lf 3326217) (lf 3326217))) (node (node (lf 963870385950048390) (lf 9060286528) (lf 675621310113693716) (lf 963870385950048390)) (node (lf 34638441930791) (lf 85767007764508) (lf 34638441930791) (lf 34638441930791)) (node (lf 15772442787) (lf 9150566947541339553850) (lf 15772442787) (lf 15772442787)) (node (lf 3359031) (lf 1130512369261789222) (lf 3359031) (lf 3359031))) (node (node (lf 35736342732825) (lf 1026937272333533268) (lf 6272631657866327261206) (lf 35736342732825)) (node (lf 12685058221) (lf 1026915279751872556) (lf 12685058221) (lf 12685058221)) (node (lf 1941739) (lf 981901273039798344) (lf 1941739) (lf 1941739)) (node (lf 3424613) (lf 7231754255613330292744) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221798021) (lf 136348770959384) (lf 7305703361494888349704) (lf 13221798021)) (node (lf 58827831861283) (lf 837768490630152216) (lf 792723701350400036) (lf 58827831861283)) (node (lf 40136939708425) (lf 8486457135990288580660) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147449) (lf 9150621008329054142554) (lf 8121147449) (lf 8121147449))) (node (node (lf 3422740499) (lf 981883683873701940) (lf 792710503452639244) (lf 3422740499)) (node (lf 11215908654132681342992) (lf 1026938369496236056) (lf 882806689014251576) (lf 11215908654132681342992)) (node (lf 52232641372183) (lf 9371900852629469298742) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 1130493676490096662) (lf 3227927) (lf 3227927))) (node (node (lf 32437539397651) (lf 126452897726528) (lf 738671705165398036) (lf 32437539397651)) (node (lf 135802102669463) (lf 1053928081825824796) (lf 135802102669463) (lf 135802102669463)) (node (lf 1099008066820014244) (lf 128649974579264) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3522881) (lf 1130514568956166192) (lf 3522881) (lf 3522881))) (node (node (lf 15235080355) (lf 1117010364661170262) (lf 7453313350578433622038) (lf 15235080355)) (node (lf 140200551866543) (lf 7896161321232462676012) (lf 140200551866543) (lf 140200551866543)) (node (lf 16040943847) (lf 1117018059967332424) (lf 16040943847) (lf 16040943847)) (node (lf 3457387) (lf 666607518621007880) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9740205143287027277830) (lf 954848892238331932) (lf 7305793433487435923464) (lf 9740205143287027277830)) (node (lf 1417261) (lf 954863182198259736) (lf 8781415882289246978086) (lf 1417261)) (node (lf 119860392116362) (lf 9371972909123995729972) (lf 119860392116362) (lf 119860392116362)) (node (lf 8523800639) (lf 1130485978969063432) (lf 8523800639) (lf 8523800639))) (node (node (lf 29139004497941) (lf 100064886784054) (lf 7453232280287582666764) (lf 29139004497941)) (node (lf 12148170915) (lf 1144042956669141016) (lf 909831585313407038) (lf 12148170915)) (node (lf 1794139) (lf 9150639002936354357302) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 1130504671874973722) (lf 3178785) (lf 3178785))) (node (node (lf 8043618171440365453450) (lf 116557292929096) (lf 7305658332095684329492) (lf 8043618171440365453450)) (node (lf 66524816023605) (lf 9150611967044938924060) (lf 66524816023605) (lf 66524816023605)) (node (lf 135805726941383) (lf 1117009263874179136) (lf 135805726941383) (lf 135805726941383)) (node (lf 3260747) (lf 138001460740158) (lf 3260747) (lf 3260747))) (node (node (lf 125906229436579) (lf 1035953267949748324) (lf 8781559988681230073878) (lf 125906229436579)) (node (lf 1597507) (lf 9150620983040286703660) (lf 1597507) (lf 1597507)) (node (lf 974899) (lf 1144031961552699468) (lf 974899) (lf 974899)) (node (lf 3375481) (lf 693629111553441800) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 7010456377123196321800) (lf 548869)) (node (lf 15369281669) (lf 1144039658134208523) (lf 891797393312579610) (lf 15369281669)) (node (lf 13356277955) (lf 819754093060210740) (lf 13356277955) (lf 13356277955)) (node (lf 2023669) (lf 1035953265466703948) (lf 2023669) (lf 2023669))) (node (node (lf 352267) (lf 1053928081825431563) (lf 7453376393276635529224) (lf 352267)) (node (lf 1351106279510458404) (lf 1053942375476805656) (lf 7453313359374526644262) (lf 1351106279510458404)) (node (lf 182524098199620) (lf 9371999930721760002100) (lf 182524098199620) (lf 182524098199620)) (node (lf 14093884494345342271550) (lf 1103483072902791176) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 83418980732527781374738436) (lf 981884780365135883) (lf 7453250294686092181516) (lf 83418980732527781374738436)) (node (lf 12550824099) (lf 7822194192156302082076) (lf 891820485338775620) (lf 12550824099)) (node (lf 1558295504352788506) (lf 954865381221597242) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162407) (lf 137999044821018) (lf 3162407) (lf 3162407))) (node (node (lf 15944730714125) (lf 126452897726536) (lf 7305739396888977145876) (lf 15944730714125)) (node (lf 136901614297269) (lf 9371999917527620468764) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108016365720846502) (lf 1053959967663112256) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440973) (lf 1103492972534120516) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597575) (lf 98959536357387) (lf 6272631650169745866760) (lf 1597575)) (node (lf 12282290339) (lf 774704900767711256) (lf 891809487940616224) (lf 12282290339)) (node (lf 55531042054213) (lf 954862082686713908) (lf 55531042054213) (lf 55531042054213)) (node (lf 2040053) (lf 8634058127770183745620) (lf 2040053) (lf 2040053))) (node (node (lf 95118293049477) (lf 963864887317676076) (lf 7010429357724455305228) (lf 95118293049477)) (node (lf 8707655931444491223180) (lf 126450682822680) (lf 1071947978162028582) (lf 8707655931444491223180)) (node (lf 5839151171) (lf 963870381587300406) (lf 5839151171) (lf 5839151171)) (node (lf 3318163) (lf 1130494775330652172) (lf 3318163) (lf 3318163))) (node (node (lf 47830433718291) (lf 981886979388424203) (lf 7453367388276404027404) (lf 47830433718291)) (node (lf 103916265447589) (lf 819740899189112860) (lf 103916265447589) (lf 103916265447589)) (node (lf 6778806339) (lf 1144016568389795898) (lf 6778806339) (lf 6778806339)) (node (lf 3178801) (lf 1130500274499485732) (lf 3178801) (lf 3178801))) (node (node (lf 2214846491) (lf 126452897726540) (lf 6789095455934860443670) (lf 2214846491)) (node (lf 105015911276699) (lf 9371765739143089799212) (lf 105015911276699) (lf 105015911276699)) (node (lf 1630363545429098538) (lf 1144042956669141056) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3440987) (lf 138004682096744) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630683653) (lf 117656804573208) (lf 6494019600652427411464) (lf 4630683653)) (node (lf 12416589961) (lf 94562832187416) (lf 111056983244832) (lf 12416589961)) (node (lf 56630687948871) (lf 1144013269854912564) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712130791) (lf 8486529212276024311894) (lf 16712130791) (lf 16712130791))) (node (node (lf 11678072966) (lf 98965106786356) (lf 7305586270103599759372) (lf 11678072966)) (node (lf 11879702695) (lf 125351037075480) (lf 7010591507102250238000) (lf 11879702695)) (node (lf 1531270608053633044) (lf 954863182198439990) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162383) (lf 1103486372243030036) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768329) (lf 116553870213131) (lf 7010438369321756573716) (lf 18143619768329)) (node (lf 93694038668630720082395158) (lf 1035913683047809052) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1603338648727339076) (lf 9150620990736868098106) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3359035) (lf 1130504672948715562) (lf 3359035) (lf 3359035))) (node (node (lf 1335331) (lf 1117009264881107028) (lf 7010510428015306260502) (lf 1335331)) (node (lf 35738356244535) (lf 94563100852268) (lf 35738356244535) (lf 35738356244535)) (node (lf 15906676909) (lf 1144030862041055304) (lf 15906676909) (lf 15906676909)) (node (lf 3408231) (lf 5534689829625983565832) (lf 3408231) (lf 3408231)))) (node (node (node (lf 581639) (lf 774704907143184412) (lf 7305739390291907379208) (lf 581639)) (node (lf 129204361732267) (lf 963869282075574296) (lf 8781478931584518651940) (lf 129204361732267)) (node (lf 1477237857281687560) (lf 8486466143189543338036) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 2089211) (lf 9150621013826612281444) (lf 2089211) (lf 2089211))) (node (node (lf 12013707411) (lf 1035926879670681652) (lf 76972122439692) (lf 12013707411)) (node (lf 1450159) (lf 1035947767908483096) (lf 8781541992974418231352) (lf 1450159)) (node (lf 103367511432038389123694614) (lf 9371909859828724056118) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3522841) (lf 1130507970141470742) (lf 3522841) (lf 3522841))) (node (node (lf 85231410240267290920763402) (lf 128649974513675) (lf 855765297221861396) (lf 85231410240267290920763402)) (node (lf 9076626847213796245654) (lf 8412670146501176623132) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 61029942616103) (lf 119852807848000) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211591) (lf 1130507972423172152) (lf 3211591) (lf 3211591))) (node (node (lf 29140078338083) (lf 1035947770391609434) (lf 7453340372176197894166) (lf 29140078338083)) (node (lf 139650796011694) (lf 8043744281021662281772) (lf 139650796011694) (lf 139650796011694)) (node (lf 17114718383) (lf 1117021358502264904) (lf 17114718383) (lf 17114718383)) (node (lf 3285391) (lf 6124994647185017716744) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 693629115714191368) (lf 286739)) (node (lf 8412526040113556504708) (lf 1117019159478976523) (lf 7010510430214329516058) (lf 8412526040113556504708)) (node (lf 13624729795) (lf 8043600170231632674868) (lf 13624729795) (lf 13624729795)) (node (lf 2007219) (lf 1053968763756265548) (lf 2007219) (lf 2007219))) (node (node (lf 1400971) (lf 1116978478823964700) (lf 909801897828368392) (lf 1400971)) (node (lf 97318390292645) (lf 954865381221548056) (lf 7231979452087373643814) (lf 97318390292645)) (node (lf 182524098150412) (lf 837769591349788726) (lf 182524098150412) (lf 182524098150412)) (node (lf 140204511772862) (lf 1130511267736879112) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 99516339626117) (lf 1035927979182309430) (lf 6789194529629104635916) (lf 99516339626117)) (node (lf 31339638579237) (lf 6715425576528734748700) (lf 8781560015069509140550) (lf 31339638579237)) (node (lf 137453651968154) (lf 1035930175722225722) (lf 137453651968154) (lf 137453651968154)) (node (lf 3309863) (lf 137999849668640) (lf 3309863) (lf 3309863))) (node (node (lf 1279039888305635340) (lf 128649974579211) (lf 7231979442191768993812) (lf 1279039888305635340)) (node (lf 1531963) (lf 8043591158634331406380) (lf 1531963) (lf 1531963)) (node (lf 9076870067985174806694) (lf 1035947767908483136) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375445) (lf 134703328591940) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335443) (lf 102258473893899) (lf 738665111987978248) (lf 1335443)) (node (lf 15503646887) (lf 85766739034136) (lf 909828284765110304) (lf 15503646887)) (node (lf 125908377182341) (lf 1035926877187342388) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023543) (lf 8634103163766457532500) (lf 2023543) (lf 2023543))) (node (node (lf 94568470126730) (lf 1026915282100977708) (lf 666609716973174796) (lf 94568470126730)) (node (lf 1433647) (lf 5100863512) (lf 7305739408983605051434) (lf 1433647)) (node (lf 14295916739) (lf 1053942375476887606) (lf 14295916739) (lf 14295916739)) (node (lf 3514795) (lf 1103490769752735756) (lf 3514795) (lf 3514795))) (node (node (lf 47832446984211) (lf 1053944576446644282) (lf 7453376395475658784780) (lf 47832446984211)) (node (lf 9002857885867424759972) (lf 9150404801462079504412) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15772459235) (lf 9371900854828492554298) (lf 15772459235) (lf 15772459235)) (node (lf 3309873) (lf 1130514568150859812) (lf 3309873) (lf 3309873))) (node (node (lf 2080595991) (lf 128652189450316) (lf 828744798566613014) (lf 2080595991)) (node (lf 9224227824150620029082) (lf 9150422824656682041388) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131407411962059) (lf 119852807848008) (lf 131407411962059) (lf 131407411962059)) (node (lf 3244383) (lf 630578716770140168) (lf 3244383) (lf 3244383)))) (node (node (node (lf 11074084997) (lf 125351036649483) (lf 7305676339897124077576) (lf 11074084997)) (node (lf 101166211170440) (lf 981879282806915096) (lf 7010510435711887654948) (lf 101166211170440)) (node (lf 98531217821735768159698950) (lf 1035926877187440692) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17114783959) (lf 9150621006130030886998) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214731785) (lf 98965375254580) (lf 693631310576697356) (lf 2214731785)) (node (lf 12819226795) (lf 981901273039798296) (lf 7305766438277950718008) (lf 12819226795)) (node (lf 14295916693) (lf 1116992771199696950) (lf 14295916693) (lf 14295916693)) (node (lf 3293455) (lf 1130514567077117972) (lf 3293455) (lf 3293455))) (node (node (lf 31338296188949) (lf 117657073008704) (lf 675621314945531924) (lf 31338296188949)) (node (lf 93696104730989123407757334) (lf 85767007830044) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1603338648727093284) (lf 9372062984415078187066) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3506491) (lf 138000118562858) (lf 3506491) (lf 3506491))) (node (node (lf 6644097059) (lf 981902375571374166) (lf 6494019608349008805910) (lf 6644097059)) (node (lf 34638576148527) (lf 1116987273641525292) (lf 34638576148527) (lf 34638576148527)) (node (lf 61030076833839) (lf 1053959967663112264) (lf 61030076833839) (lf 61030076833839)) (node (lf 3178857) (lf 6493920521460625080328) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1630343) (lf 819740903416971292) (lf 8781478916191355863048) (lf 1630343)) (node (lf 102816082649251) (lf 1053941275965161496) (lf 891802892481642532) (lf 102816082649251)) (node (lf 58829979623499) (lf 8412697181293080428596) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056429) (lf 9372063007504822370404) (lf 2056429) (lf 2056429))) (node (node (lf 14161207443) (lf 1116991671687872523) (lf 7231862344203410636812) (lf 14161207443)) (node (lf 3959857203) (lf 1053967664244621336) (lf 7305793463174249873470) (lf 3959857203)) (node (lf 135804116066455) (lf 9150566945342316298294) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293467) (lf 134700241584150) (lf 3293467) (lf 3293467))) (node (node (lf 102814874558611) (lf 136348770959424) (lf 81370168950804) (lf 102814874558611)) (node (lf 35737953558581) (lf 9371900838335818137628) (lf 35737953558581) (lf 35737953558581)) (node (lf 65427854647335) (lf 136347495530560) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342663) (lf 1130514569493037112) (lf 3342663) (lf 3342663))) (node (node (lf 55528894341157) (lf 1117012563415990362) (lf 882787996645490710) (lf 55528894341157)) (node (lf 35738356162593) (lf 8486484153190006341676) (lf 35738356162593) (lf 35738356162593)) (node (lf 1958125) (lf 1026937269984591948) (lf 1958125) (lf 1958125)) (node (lf 3359091) (lf 7010438362724686807048) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1106053) (lf 126452897726475) (lf 855758700152094728) (lf 1106053)) (node (lf 56628540137507) (lf 1144040758518464614) (lf 855768597904474138) (lf 56628540137507)) (node (lf 15235375299) (lf 9150404814656219037748) (lf 15235375299) (lf 15235375299)) (node (lf 2023603) (lf 1144050653250650188) (lf 2023603) (lf 2023603))) (node (node (lf 42333143965709) (lf 819749699509993516) (lf 5534689831825006821388) (lf 42333143965709)) (node (lf 95119232770189) (lf 1116994970222805016) (lf 855775195645329446) (lf 95119232770189)) (node (lf 6375989319) (lf 8412553067204515938358) (lf 6375989319) (lf 6375989319)) (node (lf 991297) (lf 137997836861448) (lf 991297) (lf 991297))) (node (node (lf 810733704834072708) (lf 1144014369970962486) (lf 7305739392490930634764) (lf 810733704834072708)) (node (lf 1387139475112869908) (lf 8043591149838238384156) (lf 1071967769371410506) (lf 1387139475112869908)) (node (lf 69825364418639) (lf 102259682246714) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244331) (lf 138001460477984) (lf 3244331) (lf 3244331))) (node (node (lf 103914386186389) (lf 136348770959432) (lf 882786897133862932) (lf 103914386186389)) (node (lf 1414164371814629402) (lf 6863008545114027376684) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66527500738633) (lf 1035953265466703936) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490133) (lf 134703462809670) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1089541) (lf 9328656408) (lf 6789149491433807593480) (lf 1089541)) (node (lf 12416508069) (lf 981870486713761816) (lf 891817184522125344) (lf 12416508069)) (node (lf 1026937276495052932) (lf 98961147363380) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121147447) (lf 9371981933915436531796) (lf 8121147447) (lf 8121147447))) (node (node (lf 647185) (lf 1116987273641295883) (lf 675616912067182604) (lf 647185)) (node (lf 7449485359) (lf 125351037042712) (lf 7305766430581369323562) (lf 7449485359)) (node (lf 14430134419) (lf 954863182198407222) (lf 14430134419) (lf 14430134419)) (node (lf 3227913) (lf 1130485979774369812) (lf 3227913) (lf 3227913))) (node (node (lf 118209782145171) (lf 1144016568994218042) (lf 8781559983183671934988) (lf 118209782145171)) (node (lf 9002857885867424645268) (lf 8043618171436002656284) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15504007363) (lf 9371909862027747311674) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 1103483074916057126) (lf 3473717) (lf 3473717))) (node (node (lf 6375596055) (lf 136348770959436) (lf 909809593067241494) (lf 6375596055)) (node (lf 12685107381) (lf 954857684640202796) (lf 12685107381) (lf 12685107381)) (node (lf 9224444023324234301610) (lf 136347495530568) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3514795) (lf 6493884492663606050824) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 128652189450264) (lf 8781415865796572561416) (lf 13221601413)) (node (lf 32438747504683) (lf 1116987273641295896) (lf 6789167521225479897124) (lf 32438747504683)) (node (lf 126458200121478) (lf 7896161325630509187124) (lf 126458200121478) (lf 126458200121478)) (node (lf 16577650871) (lf 9372062999808240975958) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 963869285364187188) (lf 7305604284502109274124) (lf 1543675923)) (node (lf 16040583343) (lf 1117009263874179096) (lf 7305793459875714990136) (lf 16040583343)) (node (lf 1761367) (lf 8412670160794827784246) (lf 1761367) (lf 1761367)) (node (lf 3195157) (lf 1130534358286712852) (lf 3195157) (lf 3195157))) (node (node (lf 10330428896601853558792) (lf 125351036977159) (lf 7231817312605183361044) (lf 10330428896601853558792)) (node (lf 105015777091751) (lf 1035913683047874588) (lf 105015777091751) (lf 105015777091751)) (node (lf 1099008066820260004) (lf 119852807815232) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326271) (lf 1130507971886301232) (lf 3326271) (lf 3326271))) (node (node (lf 15235063971) (lf 1035945571368353878) (lf 7010591492808599076886) (lf 15235063971)) (node (lf 96114251522628260181950494) (lf 1053936877918847020) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13503516619794991923246) (lf 1117012562409111624) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3359083) (lf 7305577260705321746440) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9739988966106397196292) (lf 85771235622940) (lf 855758702299824136) (lf 9739988966106397196292)) (node (lf 8633913991695816810634) (lf 100059853537304) (lf 7010528451209908797478) (lf 8633913991695816810634)) (node (lf 99739700883462732043010058) (lf 8486529193584326639668) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941693) (lf 1103463281693196296) (lf 1941693) (lf 1941693))) (node (node (lf 1220629) (lf 100059853537287) (lf 6789149493632830849036) (lf 1220629)) (node (lf 3959840787) (lf 1117019159478976536) (lf 891817186132803646) (lf 3959840787)) (node (lf 2040023) (lf 8634112154473037873206) (lf 2040023) (lf 2040023)) (node (lf 3473693) (lf 1130494776270176282) (lf 3473693) (lf 3473693))) (node (node (lf 837755303000948874) (lf 139647305891904) (lf 7305649324896429572116) (lf 837755303000948874)) (node (lf 66524816023607) (lf 9371909845535072895004) (lf 66524816023607) (lf 66524816023607)) (node (lf 131407143526599) (lf 1026937269984591936) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162443) (lf 1130511271360757822) (lf 3162443) (lf 3162443))) (node (node (lf 12148056227) (lf 1144034160575987723) (lf 891795196571336726) (lf 12148056227)) (node (lf 4362543137) (lf 8486529189186280128556) (lf 4362543137) (lf 4362543137)) (node (lf 15973843120) (lf 1144030862041055308) (lf 15973843120) (lf 15973843120)) (node (lf 3506547) (lf 675614717204676616) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1597573) (lf 85771235328024) (lf 74773099184136) (lf 1597573)) (node (lf 10847144912192639614982) (lf 1144050653250650119) (lf 891803990382395424) (lf 10847144912192639614982)) (node (lf 46734143692867) (lf 9150422829054728552500) (lf 46734143692867) (lf 46734143692867)) (node (lf 1859795) (lf 8634040113371674230868) (lf 1859795) (lf 1859795))) (node (node (lf 80999653353768227677749252) (lf 94562295316491) (lf 6124985642184786214924) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 116553870213144) (lf 891803992664358950) (lf 103915460010125)) (node (lf 5839167571) (lf 9371783759039157452854) (lf 5839167571) (lf 5839167571)) (node (lf 3227907) (lf 1103463281961631756) (lf 3227907) (lf 3227907))) (node (node (lf 7822230220957683957892) (lf 102263910039610) (lf 7305766414088694906892) (lf 7822230220957683957892)) (node (lf 101716973740181) (lf 9150395794262824747036) (lf 101716973740181) (lf 101716973740181)) (node (lf 105785658223678075989245982) (lf 1026922976333332538) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440941) (lf 16845094944) (lf 3440941) (lf 3440941))) (node (node (lf 103364630364308) (lf 119856096297036) (lf 891794097059708948) (lf 103364630364308)) (node (lf 105016045559979) (lf 8043600165833586163756) (lf 105016045559979) (lf 105016045559979)) (node (lf 1621361843598295112) (lf 1053968763756265536) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3424599) (lf 1130534361910591562) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630585349) (lf 9328754712) (lf 7453232278088559411208) (lf 4630585349)) (node (lf 12416508041) (lf 1116978477548142616) (lf 107759119400992) (lf 12416508041)) (node (lf 47833655337027) (lf 1026919677798449204) (lf 47833655337027) (lf 47833655337027)) (node (lf 7986798679) (lf 8412697199984778100822) (lf 7986798679) (lf 7986798679))) (node (node (lf 647215) (lf 837768490630152203) (lf 6493929530858903093260) (lf 647215)) (node (lf 4228243495) (lf 139646433034264) (lf 7453367404769078444074) (lf 4228243495)) (node (lf 1744981) (lf 1035927976699035702) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 1130494775867523092) (lf 3178765) (lf 3178765))) (node (node (lf 117659959222406) (lf 9328721984) (lf 6124994653782087483412) (lf 117659959222406)) (node (lf 34638441930775) (lf 954848888547180572) (lf 34638441930775) (lf 34638441930775)) (node (lf 8634112179769926238370) (lf 9371927876426256826426) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408183) (lf 1130514568285077542) (lf 3408183) (lf 3408183))) (node (node (lf 35736342700049) (lf 1026937269984591883) (lf 6493992586751244533782) (lf 35736342700049)) (node (lf 12685058205) (lf 1035922479140831276) (lf 12685058205) (lf 12685058205)) (node (lf 15906726117) (lf 1026937269984591944) (lf 15906726117) (lf 15906726117)) (node (lf 3457381) (lf 7305541231908302716936) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1105927) (lf 139646432641031) (lf 7453277314084833198088) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 98960341893144) (lf 7010591500505180471332) (lf 90067113590792198824411146)) (node (lf 57729259986953) (lf 8634031088580233429044) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032761) (lf 9371981937213971415130) (lf 8121032761) (lf 8121032761))) (node (node (lf 5570224147) (lf 981883680853491723) (lf 855760899175350284) (lf 5570224147)) (node (lf 1369121227842879504) (lf 1035945568885194776) (lf 8781532985775163473976) (lf 1369121227842879504)) (node (lf 12618104422856248672326) (lf 8043744286519220420662) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3277079) (lf 1130494776001740822) (lf 3277079) (lf 3277079))) (node (node (lf 50029725442067) (lf 126450682822667) (lf 747678904554356756) (lf 50029725442067)) (node (lf 105015642742935) (lf 1116978477548535836) (lf 105015642742935) (lf 105015642742935)) (node (lf 1892455) (lf 136347495497792) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 138000521216048) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 1144031961552699403) (lf 828744801116946454) (lf 12013887651)) (node (lf 140200551833775) (lf 8043735273822407524396) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114718443) (lf 1144039658134208584) (lf 17114718443) (lf 17114718443)) (node (lf 3506539) (lf 8781316786604770230280) (lf 3506539) (lf 3506539)))) (node (node (node (lf 9195012228) (lf 981870486713761803) (lf 7453367386077380771848) (lf 9195012228)) (node (lf 26941055131685) (lf 963870381587218456) (lf 6789194543922755797030) (lf 26941055131685)) (node (lf 128656485138570) (lf 8634112153373526245428) (lf 128656485138570) (lf 128656485138570)) (node (lf 8523735135) (lf 1130488177992351752) (lf 8523735135) (lf 8523735135))) (node (node (lf 46731190542357) (lf 100064618414134) (lf 6789167508031340363788) (lf 46731190542357)) (node (lf 12148170899) (lf 1144050653250650136) (lf 1071961172301561918) (lf 12148170899)) (node (lf 52232909840411) (lf 9371999931821271629878) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 1130507970409906202) (lf 3211553) (lf 3211553))) (node (node (lf 981886983751221386) (lf 117656804573256) (lf 7305676346494193844244) (lf 981886983751221386)) (node (lf 66524279119897) (lf 9371972895929856196636) (lf 66524279119897) (lf 66524279119897)) (node (lf 135805726941351) (lf 1144030862041055296) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293515) (lf 134702925938750) (lf 3293515) (lf 3293515))) (node (node (lf 12148121765) (lf 1053967664244621323) (lf 82470352175126) (lf 12148121765)) (node (lf 4765294659) (lf 9150638997438796218412) (lf 4765294659) (lf 4765294659)) (node (lf 811091) (lf 1026940568519524428) (lf 811091) (lf 811091)) (node (lf 3408249) (lf 6125012661583527231496) (lf 3408249) (lf 3408249)))))))
set_option maxRecDepth 524288 in
private def p39277 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52162c88da4a8ff19c4304861d0c32184433786691dea5204197948306c608bc3328f090aae51fc63c8c7f0b223212a3fc66928fd520e3348caea903182430c866f0cd2155c6578385186251fe0f78d98a8fb182430c86670cde19a467f947d1dea52041c2947ea90319c4304861d0c32199c3378669065e51fe643855703de39b2a3ec3c50c3a1844333866928fa0d8c77e82351df60fac6d3547d8cce19a41208efb1b4e0fbc779547b8cce19a4a3c54738cce19a4a39947987a20f1c6d35473a7320f14a3883c928e551de9cc861d0c2219a4a3a5473a7321874308866928e651d61b28caea8e74e64a388669195e19a41c486931b4951c630e86110cce19a467f83650712369ca37c6971ce91b561cb839905ee0bcc177825702f705eca3286d4a8db091c1228efb28d709fc77a46d59dfe3a2c9cc8ee728d63ab4a338ec91e2e05049cc8ee71e2e06a4a338ec900c604c436c86df10161f9c36a870d020a4e6c0228f3b04723cb2a35c28305023cb41218f5682f7519477f8f1727323b9c067814728d2018403b86b30d6a202c40687070dae4e6c79d81051d5a0a0c1408f2d046a3d5a082c08d0cd619b4a338ec9020a06040bd5467811a19ac3369466a8d30234335866d007200ec7568ec928cf03940ca817ca8cb4edca31c2d705924f12a30c6d7101a1ad2a2fcef90b463c12999d3331cfd51765f9851317d5516e30c86110cce19a4a2cc58b0bd9515e9c093c4a8ab125c9fc4f3d892e124c79e54538cce19b41ac83e8a87703949c7543182c250c275ecebd02823b72a18c2ef28754f86a1893e11db151464058712a89f1a5c5e2544d8cd619a47a6934d1e95512e3fd870aa893050c09854478ff61adaa22c66b0cd23a549a68e92a85b0194a164f3d9e7e4d3479e544380c603049f48134a88313747a0543f8d8e1a6e34d872705c150f615b82e0a8770c540ee83968fcb204c3a346a18e161a843f285d6a87319ac334943781221202a1ac0d301a23a02a19cda50d26369aa18c1a9035e3bcaa17c2610e2a4fc416f542d807601daa15cc010d2a2f02a14cf3f0ada3e4a360c80d0d81509e33586691dee3c142b6934d1e054e9e30293a70f71509633f8e62a8470154054542184c21c24a0fc80d0e294f9e9f3870aa83b0194a04541b81820284a0cc6c710161afaa0bc08b009602a2a0ac06b00fe504e338804b009a068a9efc49509323e4a353c7070e1e1a6c35386b30eda4f7aa08c6cb0181503e06086c70d961a6c35086b30ed24f7e9ef807aa81b1fec3b4540b8e1e1ecc3b65409839a0872a03c08b0cd619a424054058806137422754038ace3d82a00c02f04f54ffe275813ea7fb18643088586a7f73d749a68f5aa73302349cc53f981821b1c34d872705bd4fde9a68f94a7eb3c0c9a68f04a7e701dc0018130a7e3203439453ef8122031a9f2d3e501814fb63fd86dca7d7034c1fa9396a7d31b749f3c7fb0d954f96366934102611cbe353872ea7c706bc9f0c1b31dd94f7e003844a8e8b02140438ef88707018c1898145070604c43a293dd90161b629edc063007a033c0a3939580ee03049ca86b28ddb1f9c37653d98cda19a40ec827aa6934d2416e53aba7561c1a9ebc80b0e0d4f5640686e8a7a7202c3b253d181824f3e37493cd901a1b229e5d3c5279319b433393c785920f929e2c66f0bed4f0e37e81c2a7830d9c16983e4a77f19b433593bd811a05ea9ddc66d0cce0f8a9dcc69b0d6601da9dbc66d276b199c1f253b384364ec636f87e70e194ebe0988077275b1b649d5c80b0d654ea640686d6a74f204c3f7539f811e4e7a9d2c6e1039a086c9d1c6a70e1d1f6640787d8a7431c3c06086a70d9d4e66336866b27314e7e1678276a73b02349cc539b839a086a9ccc0eb02fd4e5e16e80c10e4e4e5640586c6a72719ac334849709264e467cc934d1f3d4e3e336866b271b02340bf53818cda199c16b83e48e87178c34646b18d621d0a0eed3810e8d076e0ed81dd0c494e2e0b0818ca7130c5c9c3c7ff0e67203c39953858c5a0be4198538383aa00d239ec8130e794e064098730a6ff1284262537d825a0d2a3f9c7f30c094dee37a879390061e4a3d1c7a310261bca9bcc6670c8a1a323d2c12d0d57140c3d286ab0f3a13829bbc64526eb189c33253738f561edc3a753718f1e4dbe40987a2a6db137c23786ad8f3e140435687a6a6d7137c9b4c78f0f37204c3cd5367862e1abe39c86af0f2e13129b2cbfb0d2a2ef29b1d35f0c494d8637a873590061cd29afc02f006214fa9aec1e105a209d29adc12d09c14d661678272a6af0b3413a5355893e130a9a9c01b006210ca9a8c3af268a023c0e982cf04e94d3e207847ca69b02442078482a6970b7c9a4c707268f202c39343b38cda0ee41d953458cda0eca229c06f08aa194c22953438ed64d063f386de83af0edc17d832e83ab07540eb8624a67f01bc229533d8656045a99dc0e909794ce60718118a66f2f0c1dc8d12a66b199c334866d1a9911f6048847ca6673a5427f8e96a66318b4102855ca65f0244204847ca65b01bc2038454a65701a422a532980d201fa993c2d104ed4c960ec82728b5311bc2d453238ffe1eee40787baa64311bc28348119026204298fc0f302f14bfe25784b100694bde17983c707294a5697f92f70ada4a5298ec1d9059a08ca98dc44508c5) (ReplayFast.packedGroup 6 0x3d32a5dc5a30d023532a49c6670cd2524aa5cc2bb07220044009816d08ea098aa07c45f00c2503aa5bd34d1f35398e34a8e62a8c3051ca3053dfa7be3e642488f9ea96b1b1c06054b3a80e3deaa58c3ef07222ea2a57d495056a3d22a56c0c127f21b1c405872729163d2413f8f2ca95707349d053f58cd619a4249849727e950fe06083ef287d52a633586690926125c7bd934d1ef1529ea5382c105863ceaa53cf43057e3e0aa4ed48729394fde9fb8f9aa94b09f416f54a38b0e115aa50c5a31a754e869d0821ca84b168ca12549f8b463d223f8c80f0fe218129ddc7fb2775521e33586670cda521c1e383cb1a7d527633586670cda32a46ca83d11a154cf602c933ca8eb018401e80769e633d4ca3a8f30a937021c041808929333aa4a4bd4071e994ee603093b8a92b0aec1588f56a92716042f654918b463e6aa33c03900763a9ca338ebea91f018401f846100f13cf633586691e7952361618f529e8f3d2419f8f46a9170fbc17053f39ef60cfc7b753af80c24f9c3d9870f0436003c00293aea7cf018435d86e127e54e4e24d939284434f9c11054878cd6199c3368cf107923252a42c7e70ea94ee69dc86c6a9073d5c1a28ee28db31b6440593c28dab1b5468853cd802a03049e6869c8e371ecc38d547583a651d2a40c2c51e651dbe3ac876ea8ff022c334866d052609da377c7b30ddd4e1e9c3817aa8335064060547d8d9203029e7c39101824f3c0b3547b9e8a0e447ab5479811e4f6aa3bc6971a1951d6334866d011e0a3c13c54738722097aa38c08704bd51b634a8c30a7b719a433693da8e93203c3a4546180c2033c0d481c102624fb4380538985de4e22362c71b0f661b12a10cb490d2e2e129edc1d9059a09ea9ecd34714de317c07f8b1ca68f4d1c07e810116d54d1e56a810314793bf63d986a49003006c02581a502f91e4640188008e8f1b3c06047299dfe4e64773469b901e1e42332c2ef062d14561778396820b041434d94650a2a4e643328ee71e2e06a40318f5727b619ac336817f005e008c01887470e52031a5d6c4831ef51ca67ab8f490562021c06993db0cd619a42418f7b0e520b5479d81cd285d1ca67ab8f490562021c06987291f051d1e9cc8ee70352034c031866b0cd219b413d82af05a212047c18f7b01121ca624a93f88ccb4e6439487470cc92e8e16885f68e8f4f6c338861d0c2219bc1b5836504564f6411b82a50e8d1ca69ed86710c3a184433787470daa0dac1b2822b27b22e8a36ac6690cda1b5228ad4650cd219b477f8515175a1b5639486d526692eb6a328eff0a2a1992389c713268e0b72332c6690cda518228ac5150d363beca328eff056a04143338669067208ac77b866505a23c2c77983ef1b4e1a1478347478cce19a43368bac8ccb019477c8745039a50849cd4515a8ca1a6c08285151dfe4f6c33386690cda4f643a3822f0cca2eb65d68c0107922f02332cefb1dfe19c430486110cde19a4152823704023bf43328f0907d63664a428d9e8e8f3bec77f86710cde19a43368747054a08dc77e83eb28c31ca468847478cce19a4336874717594f6e338866f0cd2023c04582a91169145677994651dee019434d8efb1dfe0ad4082866b0cce19a40d583ef01a6259c6c88da7272e145478353bb8e16086a5d1c23705491a6e082869a8e8f30041e88ba28e53199c33494790cce19a467f83c9195d1a6e34d86670cd21a541748c008d3719a41748bc0820b041434d46d58796326a34dd3350cd219b434a8d108687098c38b87150ff62034385872906274e6c1e582e0820b5194082417b85de0c52082c1050d363bfc9cc947102f63d5c18982411e5a1a54a4043138d36041477f939928e21a54a3b417b820a1a6c77f93991dce09f436b8f4904ae1b543a388130e6209fc1408ead28ce3b2406b817b05de0c541b6947707ea3c5a082c69b0daa1d2c40187410e8e204c398827d06720bcca39939927763b9c36b8f4904ae041479d93db1ece0d0c18953db846e08ec796827f1ead041619c93bb04fa1b5c7a4808727323b9c1a08f67020a09fc7ab82471d164e64773808d0cd619a4336817f004600c478b81a927b6031c24182cb1ef612547c146d7811a19a4336946c820b3d9c046827d0cd219b47968315048a09047458f57020a3ab41408f4903a609e2082c0d128d24e6477394671d92035c0a1942d28c20412189d39906724eec7738063011a09f430486110cd219b479d834906da0c4c796823903a208d474582790cca3d5ca34814b1e92034414080771d5a1ad4a33880d1d921b5c06b810506de0dcc6d24313a71e1874338860906da079419783392776184433480e51d920c4c61883770cca3212a39c3390d36199c33683e31dfd1a6e333866928f21a6aa36c2791deb00bc9c7469b8d360f1430e86110cd251cc1e4946d1dea4e64a3a54738d360f14a3893991de951b6333866929060e24a1946d58c3a184433486d5078a1a6c1cd82f305de3bd49cc9471079251b4a3b823706d632baa36c6710c1218743348c31195e0e141974ef584fa19a43368ef9011e09e413b801d03a60b1477a8efb050a02b4751469b878a095ca39947b28fa0f24a3f948728da08dc1208e7f1dee3bec03080d127361a6c383548988c200fc03d54878c1218743088669195e0d8c1178d9f0cca3c246d285951ab9)) (q (ReplayFast.packedGroup 6 0x27d47be89f502be19ac33386690be60f5c4f38f7900de4d347bd8eb5018e0b149ff4eb58cd619a4047949f13d9279e1eb8f3b0cd6186430886690cda10f42b6858f13ca279c72d8d39018e0b147a482e504b22fba4fac15f13ea19ac33485f327263e9424c8495296e50924fac15f0cd6199c33685f31d6a3d047a186851a7e27d44fc80c70722520275ac1b1010a01842f994a701821b343f387b102be19ac33386690cda525c21e934d1d6a4e441c88d3b292234fa9c8c06f295601bc0d885f302be186430893e909ae528a75ac1b1010a018406086c9101a1de438a86e902be19ac336893727220e440e694b908ee24a40b5825f013a060413e80af1d69525e0af866b0c321844333866d0b1e5094a4b856d13ca34e472f8391297b1a14a55d4191e9d525e0af866b0cce19b47d289370722524e3418d3ea8ff1d9ca2cc80d0ef1514e275813aa84b19ac333866d1f2a3e643428d3f13ea0e447a59419858a50629ffd4251e914fa6342851e88db3ccc2368ea6a7c712047a153e19d5a11b47a453cb81824fa409953bb8c3218443338669055e516299ac15b0cce19b40d393e11e2e0d7c1f44fa78cd619a47d1c09109053e760368d449f1b3d4c2368eb49f070b54a494f3180c2537a003c061000e01ea758d429295524de36587fb0e163d4c04793db1e860f14a5380610cd219b479882c5039209ec10d8025005e0ce41a281391de124be1a293ae87a70ad415f8f3482c70b44a73415fa872058c1e98fa5010a19a43368f9b02be03440648f5f1d664f240458f7d08da3d3c2d18391125e24dc6a2c2c7018d24de0688f5f01923acc2368f4f016a3e947a081cd04c61c5c3fd870b126e159c7d14937816a0184a0447559e823e9430c86110cd219b47ca858f0ea715b46a2446d858a51fa0afc16307a63e6c0af93cb1ef9057e0b183d31f4a057ca3c94bb1e9d057e0b183d31f4a125404281b100c20b0c06086c9101a1c547a0815f1e9e168c1c881cd04c5057e1e981631f4a125404281b100c20b0c060815f1ebe0b0ca6b415f811e1b24406869d0d8e202c35f83d3010a0184334866d058a51fc13b827b1d6609f40e380390146027c236815f00291b3e334866b012253a424144818ad23e9a1ebd3cb1f050f4ea1c83d2814700e405143d389fe24dc9f184ff0d9e3d3449b82af02c63e7c9c981b3010a01841c8868507ae0b1c7ae80d101821b343f3875507e20f4a1ebc16309fe3e7c34286cf1e9a0e4449b82af018a06cc79f8f8d039a0f5c19c834509010f5e03083d727761d4a367c163272602140d98937055e018427f82c51eba034406193db1e7e3e7c1678f7b0d0a176c2b38f9c8bb7030436787b30fd2176a49bc16309fe3e7c75893351e9a199c33683910d0a24ec49b80c6a66b4f2c7bd4f8d9f3e186430886670cda4cd2758c16309fe3e7c9c981b3010a3e3406880c91eba51fc75853e3a8c63dea99ac58f285235227c6c0610cd219b404793db04f63cfc0128033038e0b049d0855f08aa50a2240d3ff29a1058e3358669286e058a1a1d4470e2d058e2408163010a01847cd93e3055e0b2c16a82d705a23d7c7a08f7d1e9e03440e681b128a63e547c6847306864cd27c6c06101824e84363855f10164cb43598f8d29123e8aa29c491274215a47d153e389023e6c0b1808500e2199c33685f31ebe539c7d18f4f292e06c49f18f7d28a60fa41af8250a92f0ac406886670cd217b42af80610d6e3e54a498f41039a50249d0870b08e61fec38b82628d6f0344248940e890302140d99497055e0b2c16a82d70902533c7ab8f3b29ba3e02240d497018613fc0d980850cd619a424086b69f1303440648eaa8d6f0b5416582af00c23d7479f80d10bca3e74a6e8f93265a3e2401f846100f61adc3fd872b2979537606884970ad2503aa6bc0c10d8e202c39394bd87e20b82a4bc4ff0cce19b4a4b943929b9525e27f81630cce19a42f6855f29ce525ca1c85f329ce52f4063806d00de516aa5ecf5d0ce219bc33694bca92f13fc0d98085289a525ca6b8f51092e032415a940ea9cf19a4336808f29c709ec0129418a97b022c75882a905022262a59ceb1055252c614094b0a833023c063416382c6506406282d729c63df2a0cc6670cda50641f28f7ca83319a4336839129c63d3c012802104f5058e0b08163010a0184a5e94e7055e0b2c16b82d129663d24a548f57019200e41409419013d539e3358669286e539aa74c027018d539e33394bd09fe19b4a6ec3e51ef552f627f866b0cd219b41c894dd004a008401380c504f652f2a71c39129c63d3aa72c6190c22199c334866d05ae0fa42f6835f0b1553761c894dd299a538e04782d1018d5386336808f0cd20b4413d80330cd6120aa6fc55f274153761c8843d09fe19ac33494db286e3d32a6dc6190c22199c334808f27b60b44a2c4f5ba92617cc7ad54d99f4a137477854b39efa3ab427f94b2a92f3d3c75484ff292d535e2f98f44a9ab50947bd54d38d0a146aa48c68529211b4636880c0a9770e4433386690cda52eaa68ceed09fe3baaa65d48d29954e4633586692721533e33586691ef23df49a684ff1ef55336a2684ff1e9d532e7a482bd1f05532634283d6a98f0304363880b0d6601eaa62c1430265530e030814702655306082945f1e1552fe2d18478a91b0aeca4654bd8906) (q (ReplayFast.packedGroup 6 0x1844509939913ea0dac1894f0180c23bc47a98f43036a0d149d28f2486270b14336939900fa0414333815f1d461b7ca2683131e7e3bac3428345193e09641728ba68dbf19ac336808d02fe039406a939900fa04140308089092a168c7998ec11dc2050c1a281310dbe1f9c36680c1019e3c42751c07d02be19ac336808d02fe039406a939900c23d4c7d28f25010e4e4c36f87e70d9a3c8c0604a1380fa3c0c7ad806f28311da630885f30c3210f42c794a700fa018433586670cd2057c50984690122120c01883fd08124e3c7808f0b1e0e509c22e84990d0a112c50a87690ff61b2c06080c9280e3a8a509c6110be6186421e858f294e01f4082861d0cce186c9ef8a13273227d41b584f1058a34fc0438f610b4650a47cd8eeb0d0a3d427b0c66b0cda02340bf80d5273201f40af8ef129b23d0c1a294431e47033c7914a138c22186421e858f00fa199c7858ef71e0e3d6c342856d011e0b1450980c693eb19ac33689f49eb701f4a6046cf80fa041478586cf28bd3d4626e8e509a7f184430c843d0b1e3d3c72f8d3e9e4b01847788ed71d4e3d0a75ac1b51de23bac756c5a31dc13a9e1a294489cbf3d4c2b68f329a7f199c7a98f331dc21a141a28cfa9a631374a6249f9857e3cca4fac08d02fe008c06347798076050c03b446da7a61aca1f4c07d0cd619a43368eff1e920234a00817e82bf06d40dc8eed27323c1a03ec07d28ae4f2403ec07d01a2057c1f4846d0ef227d47af477982be0fa43bc806d058e3ad40af877908da19ac336839112523e723bcc46d02be01f406483e90cd6199c33487791d5a0f5c7be940729a91de6236825502be0fa43bc843d13f224dc7ca49f980fa033c1f48f228ef319b4335815f08da0e441f486671a7e19a469d86190c22163c69c85cb09033d0c2408f9888db057c03e80d107d219ac333846d1f123d5c7b18f4501163d7c9ed86851e6a1de4a018e5e8ef301f4068846d07d23e240458f4527b64ff2236c15f00fa03241f493e108da01b4a3c82c727fe3d3a236c07d019211b41f48f8d02be19ac3338779284a01bca55868513f2279617380c68ef319ac30c86110cce10f42b6858f13ca52f472f46e9a7aa1d9a1f4c5f300fa0b8606880cf1e2501f63bc93c5270201f40af866b0cce19a433682e107d24e4c37483911a7634fc2e88fa48ecb0fbc68546e980fa0fa49c98f7c87d30b8403e83e900da3e0c16a94390dd23de42488f7a87d301f41f494a91ef90fa63b282e107d20e44336815f0cd6342c1f78f1e8ecb1d94a1c82e1072219b40af866b0cce34fc03e85171a62124c7c9949d0c3a1844275836a8ecb0fa4170807d092e3df403e849709221de40af839104aa19c4335866f0cda3e6ca0382a91d660a045d543e98ef201f41f493fb09263d7a1f4c07d0ef2125c7af42e180fa0b849c98fa509321254189c66b0cd24fda170c07d02c60b84a2684931e9d0b8624b8f4e80fb1de49e2938100fa0c4a12fc3eb05c101f69f4808500fa1de412f9479295e199c33482d507d21d942f68f830abe3de4a078f808ecb0b5403686e982be52021f4c2d528f2199c33485ed1f06157c7a5940f1ea1097e12f83138ef24f120e3c1c704f209f49fc425fa7d21de4042806107d21d94a4a80c10d8e202c359825f1ef23cec0e68f31265a3ddca448f8084bf021403080c10d92203438a86e900fa057c33586670cda0e4469f892902da05ac007818104be09f4140827f1d4e018406086cb0ff61c2c363880b0e4e0c4a3b2c76502c63d223b2d3e900fa021403082b501821b1c405872702c6522c78843e987d21de4a4a807d02be0214030866b0cda0304364880d0dd21c543b28f3b072224a40b6816b001e060412f827d050209fc753cea728463c923b2c6cb0ff61c2c363880b0e4e01849cd9409067215a417094871f010fa621e807d29b64eec7a481b12922117c7a8407d8ef24f14a3d8779010a018433386690cda0b5ca7383e90bda3d1419c855f00fa3d6c79a82b91ebe06cc110407d85ae50e47ae86670cd217b42af866d07d23d8403086190c2210f422f840329ca162c2258ee306ae1d947aa880b029601f2a3dc779278a1de47ab815f0cd6199c336816328f6524c7af53fb8cd619a49fd54978ae21fc43e35491810a018406086cb0ff61c2c364880d0dd21b1c40587270d66057c7998f4900f6000c002816d04360f1c17053359ebe137477149f59eae24dc7b1477982be19ac333866905b227d40369479058e1de499a8f5b29220f5c06389f90ba227b2a48d39329214cd6163843d0d9e17cc9ef477993ea0b1c3bc81b126691de64fa82c70cce19b41f2877913ea0b1ca3c806d05b2057c7ad8eb5292e52049ff4eb587ae1b3c75a80c6a90319ac336949ea7ff19ac3338f531e921a144fc80c6926f19ac333866d07221a1469f477993ea0b1c9db89f5058e51e40af808500c217cca6580c10d9220343bc93ff2902021403089f528f20b1c2f994cb018201b40af866b0cda24dca4fc3911252031a9ffcf4907ae1b3c9ff8f7a926f1b343f387b102be534c49b4eb59d6a3deaa4bd4792923057c7cac66b0cd219b47ca8f4f1f4a4d341c894a11f355206364880d0ef227d4a3c815f010a3e947a794391f364ffe20194be80fb1acc03e53e9836206cc7be49f5a79227d2110c22101814e4615c939a93eb) (ReplayFast.packedGroup 6 0xa0475243138cd619b47898eab1ebe061427f8b3685c319ac7a28ea91e223d3c0c283ef09fe2d0a0e3c07d0cd619b47418e851d024ccc1c8876482bf19ac334866d193632542378c8e80ff19b403f8669011e0b14a71407f80fe4fa40af8efe80ff01f430e861100fe0dac2f994c105c20c4c1f48e8b1ef63cec1eb8ee70b46071c21e866b0cd2533c67643e98c3a18441b586670cda0e441f48f3f1dd63e7c1a28c9f0d0a3e6a1f4c61d0c220dac24083e9068a52ec7784481872219ac334866d192a326c27f85a31f490c4e17085f30c3a184403f836b00fa1864334858f06263a2c7bd8f3b1ef20f5c773856d0b46071c67b43138c2217cc30c858f05c2530430e807f06d619b41c883131e7e3bac7cf9429068a3262189c2e10be6530430e861100fe0dac1c883130c2218642c786690cda12047a185a30da91206334866d068a3ba477886cf0ea50fa6a5d8f428627184430c858f0cd219b464d8c990b461202170c5f329821874308807f06d63d247998ee11ea60d14170843d0cd6199c7a794cd0d0a33c2170cf530c3218443338f4b0b1e397c3408cfa838f0d041238f6680ff01fc2f994c105c20c4c27581c686270c4c7bd8f7913ce13fc7be43138c2218642c7806b0cda0e441898f3f1f263e7c2b6892d13c90c4e1c886670cd219b418985a31a9a1a143aa43138c2218642c78f991f4a13fc335866d072224dc9f18d3885c301f433586690cda3a2c74a8e9d0722168c9998d3a838f01ac30e8611027e091c1b1407f9e9a01fc7a984951e66019403e8e831df201ac0e387451e220b8406080cb1d52022c063941505c6505a170c6cd0fce1ec47a984951e923d3c34284ff0a3501fe03e8e8300d60b2c063801900fd071e0e382bb05723cea0e3c9f91e9101f603e94630cda4ed403ec07d0cd619a433681c71dfe02340bf8031175a01f40e387291dfe19ac336808d02fe0394764814306260b84a34810501120fa479d94791e92120c2d183d70dbe1adc385c06127291b7e2488f831ef10fa603e81c70e520fa435bc1b71ef90fa618981c71eae01f43948eff0cd619b4046817f01ca3b240a182e1285a1acc40586c70566022403080c109263df20e3d43900fa041435b81c728f23d6c9cc8eb50d6e071ca3c8f5b0cd619b4046817f01ca0c4c1709399291a01841f48eeb1d9e3d3401d8143010e4ee406093931f350fa635b81c728f23d6c335866d011a05fc072831305c24e64a46806101120fa44fa80c087d301f408294790d9e0184363880b0d660fa42d187791d810fa6363880b0d6601843bc8ed6838f01f40af83130d6e0fa4a5381c70cd619b4046817f01ca0b849cc8eb70d6e529c18983e9038e1b7c38589f5892612547d2470b8dae0224335866d011a05fc07280d505c24e6403080c10d961fec36e870b011234fa385c0611dc63b147538f348dbf19ac336808d02fe039406a93990dbe3c020e3c07d1e163d6c77d8f051e063bdc044849502be0344047807d00c219a433680c10d8e1b2c40587fb0e4e1c2c4fa8ed9068a071c10d49f581a2023c334866d0d9200bca5282788d9301bca2943e98d6e0c4c03e810507d251e47ad939905c23ad4a468f5b0cd619b4046817f01ca03549cc843d27be01f408280610d92022406086cb0ff61b7436789f50b465364a628ed693eb01847608d311e9d1b3e7568ef08d9301847a68eeb1d9e3e6c043814309ba4f2a1f4c6c90d6e529c18986cf011a4e64170866b0cda05fc06a80e5087a4f7c0308ea301821b2c3fd86dd13ea1adc18994a70d9e4e64751866b0cda02340bf80d50c3a18441b582e1087a4f7c1f48a130dae34fe13e8d3e9d47186c308843d09e218642c780891f3e3bac7cd942909ba275269fc06127f1284e7ae94831dc64cd4044944287d31b3c9cc82e1087a4f7c03083e91a7e3a8c0438eb08d9f10f49ef807d1e163c1477b815f0ada022403e8efb01a2503c78446b780fa1adc367806d05aa3e0c7818769811a031a367c6c906261b3c046939905c219ac336817f0046039406382d107a601843b48f3328ce3b7c75f8f41010e050c79e93948ed30c4c35b86cf011a4e64170866b0cda05fc01180e5018e0b4401883d31e461da422a8a13039a021c030855f1e625024249870f1dda3b443d9834502864f9a3b4cee90ed23b32791cec10ed23b82367c3d300fa3c1403e80891df60344030815f1e0e4fd4a6b46b78cd619b435b808d02fe008c36782d5018d1b3e35b93990d920c4c170866b0cda02340bf80e507a61b3c16883e91d6f3cfc509ceeb1d9e1da61a28143275d1b2603e815e87d3100c248808907a619ac336808d02fe039406a939900c2030436386c90d96202c40687fb0d661a7436e870b07d21da44facedf1d7e5104a6247698cd619b4046817f01ca03549cc8061039a005401d8eb7068a4e6a1f4c66b0cda02340bf80e527323b0477083e91e651ade189807d0cce19a477d8f05056a02243b482d50bda157c784815f0d6d1da6189807d1df601f477b8089056a057c78394dd1e111b3e21e945a89075254a578f4487d3050ca16431380fa041433586690cda17cc1898eff07ae02340bf803107d2168c5d643e986260fa41628f48862717cc1899479058e27d4367431380fa19ac334866d0ed20c4c048934d09063c0c018817e86271da42f994a70c3a)))) (q (q (ReplayFast.packedGroup 6 0x1fd430246a98fde1812202c7610809038636980e0802b1aa400a46a58d4a0052351c6a300291a7e34f80148d3b1a7400a46998d3200524f3c065272119be0d3866e8e87199c3a14963811e4d7249bc08f26ad1e0604793588aaf18a42ab43338c5a0cca19ac62d066911fe048847e8b6b19a42da423380da08ca13dc08f04f509ce047827284eb023c13a4277811e09da3b2c08f264909e604782788d23199c348468d8cce1a321d7c66d075d1a2e333868a8d1f199c347450d8cd614322dcc6690b71143e335850e8a1719ac285445580de115209fc06b027d02ae04580aa8153022c05440af811602ba09ec06b027904ee035813a8aab18a42aa455d8c5215722acc6290ab1156e314855a89ab18ac26a45b78cd216da2ddc6690b7516ce33485b2866318b419843378c5a0cda197c62d065d0ed633683b4876319b41d843ad8cda0eb23aac08d263d05e6046817882ef02340bb417d811a05f2288c66b0a21115e03784568e8b01f4a2241d78c5a075a394c40f267d1c86036931c8e2b01f474b471380fa3a4a387c07d1d1d1c1e03e8e888dfb01f473e46ef80fa39e236fc07d1d151b7603e8e9a8d9f0a7c33c46cd85ae031a365c087285d1b1e38982608cdf021406c818302cd174629d80348907038c09c4481851611d639b84718fda1c8222cc0d128590f5e1eb8185030642b21ebd0e5030e45b209cc06b02710f4e9f88714870701bc22c42e18bbe1a4210ec6ef0e1d05fe1a093ae82c7058c8e5833f250d058e1a2833d23b9057e3ac8780820b4f2403f40c19cc6364203fc07d0ce21874308866f0cda01fc0ad939905c205fc1b2810501823a547bd8f5d1ede3bac9f983eb1916058ca3c8f4d04b21d940af416381823c7406082e11eba05fc79f861d0c2201fc9cc83650cce3bac9f98f7b1ede0fac659866d191623ec0da8063056a056c08280d303823d3436b827d27d617440b18f9e83834e6c12c934882bf199c3368b99172e0f245d340c1811201fc0ad861d0c224e640bf8365020a0b8436680c10e523c5c7b38f5700c606a40af8f3b28f208e42418f491e5a168c13f83d70dbe4faa0afc3f502b61ca40d4806301120414335866d06820acc6548c8b08e64fac13e82590dae3d22060c07f05c205fc366808902b61874308939906ca0414a4e847302be51e411c848303824e3c0da848302b61874308939906ca041406a80e5043a030478a8f0d1d720fac19f8382818306d403180d307de03049cb833f09023d1a10ec1b51e263d547938ec5067e1d520e0c08927323b6c771893707de1b3a0afc07f0c3a18449cc817f06ca057a060c66d01a60fbc9cb80c119161b2c12c87fb1d821b74400415fa732056c0af810482ff01fc170817f00fa3a5411f8f3f048a3cbc0e48f7b07a64e647758063068a086c383880b0e4e1874308836b1eba056c082866d1e3a034c1f78c8b05ba096413e86d71e9905fe366823f048a4e643a286cd02b605fc3948f3b1e2e3d5c7c08f2d0352034c9c781c9056602240ad8105006203540728ec9008a07049d0821d08e21b1a0e0c55f0ad24cac7bc417fa7321874308836b0112056c082949d08e611d49cc874507a624dc046866b0cda05fc06a80e503823c3c7868eb9068a0724022821b0d8f005477e870e838319ac336808d02fe03949df8181036a0f4c9cc874512c6034c1f780c1272e1b1c13e880b0dae1bf40e081411d7a09fc76049638e8a3cd47628f27290607249d98800926f4e6476d8ee31dba06ac06983ef272e09f413f86d71dc11b3603e8e8b1d0a0ad436646cfa8f219a403389631dd23e0c36746cda73201f474294351cfa3a040da83ef287639e40a0807d273239f40318089277e06040e087030fce1b3406084931d2d200606b81410261057e0af949c85c301fc17093290ef3013404686710cd619b4400475587da0e0a0afc46f0eaa057c19f83451e71057e0af8ca28eab3b7c76d8ee507da0cf4651474580c6019476f42e182b60414046807d0cd219b474a85f31d3a168c74182c51dea09ea03fc07f28f20b8478294c11f063c0c24887551df63e0c78180671dfe51e477c82bb00fa39fc3a28ef30356034c1f7823928d64e5a3aac2e100fe01f411e8e7e890309fc79542e180fe51e43a2875505c23dec9e28f571e2e034c0d3807d1d1651e42418f830dbe3de4033823929590b863aa807f28f201f41708e951e3a120402594790ce219bc056876584720a92170c755278a01fc3aa82e0815b022c05642e185aa51e403682e10116031a3aac07f00fa1d9403f807d0eaa17cc03f823d28f201f474e94bb1d051d9611e8e8a8eab08f474a41c7811e4c9a03fc07f038e3bec77980d31dfe06ac77b80651e0a02241e98f0727ea50fa36ac0512651071e0e3807f1ef64f147ab8f1701a6069c79d82b300ca1b547b383f51efa021433586690cda124c27f939712aa342c6c8827d04b24c9c7a446d58daa3cea3a9c2d10bd91b5678b81a7010a3df4249816300fa3a2c7ab80d300ca0acc12294ac82bf199c0af83c919a1071e03f81c727891ade032821c838f058c03f81c700fa3a5478e8481009601f49948e9489033d347ae86710cde19b4a5943e98d9a03020e3c07f038e0b84189c04b26510b86338866f0cda0aa40d082e107220c4c1f484ff1e3e52c475943e98cd619b46858bab07de) (q (ReplayFast.packedGroup 6 0xf0405544798922100c227947f08f11a6603281c90d314d2e06d8fa4a6930afc0dc9410a68703340698fae85270a4c0565335875205da147c2c5051e4cce0e98272809f013c994532b8d264c9e34b8da2a64b38f434a8d7ca63f12cc798531d8a4a1532968d1cb018e02349a249a1a5a225e421389a0a5a310a42118982a42f1e4c3ed434f88fa16ea1a3c3470bfa0d3a8f4c4ff08ed027e140809e8d8b016408e409f813e1b14a384167835e036c0b351e78b4617628e5c08f059e031a8d5c69d0d6946a67fd85a31fe93e9603193ca9f3f0a040e694709f37017401a4f9983960a0ca3843d38a6e195431242dd85620b741e9947084c30ac40e5827f04c13e5624c856508953e4e075813c9f1b0be41df83309f130ea416783e09e1f02742478f0f03213e0e27984329f0319dc0cf4f7d8a4615227bdc49f09893de63e287b89edf192c9ba4a1589661432090c0e502ed046e090801b023512262448a149ec74dec0c84f61859e0f9a7afc40f08a93cce2a387bd0fb510ee799848c886310c400f843a9ebb10242194f5b8c26155a7abc73b06293d563d4878909193d4e17d93449ea31a6c3dd85471e9f17fc26145098a2614227a6c4ad09a90e661e483989e97195c2784f498cae0d927a3c79309953d163c984c29e87187c2ab855500ba102c2194f4185f20cca79fc7d70e393cf60ee86649e771e4c3a54f358a5e16ca799c7d70f053cc60b9850c93ab02140448f1109421e9c3c984c4938314cc2988034935312b4285498985ca031a4afc3b90cf1205e69f86908913257c4e088170102022404189891352108c24487870f264d544ea8f2f8c9e3cb669f868a92bf13e44af4f2b82260cd2793c10303213c963c68f238e4a0a2a78fc7e50de53c7613683ac9e2f1e243d44f1585de0e6a76fc1d304e93b6e04480871e25283e3c887da82c73b7c0b18edb2525257e507869712bd3c4e29285aa942b285434a895e9e2312842834f0f8f121bda786c0650eda50349d1941100161ada784c089092a1eda783c407267d3c0602b80aa9dfb3c040d78efc9e033c048d481b7242d3c060da81b1037246aa77ec1b3036247a277dc6c10ecd3bce201845f1de3112c776c46d00f53bae03184dd0fe64d0c09a4ee9807e0344230807a9dcf14d42d94ee5807e1174225846d00f13b8e771901d01924392771c0cf01963f02770c04b01553b7e0b191e69dbb03ac09c4edb868a0d049684ed981d605da76bc64f0d193a0e04f8e8303853b4631281d5006a14c41074ecf836a0d140984e7d8966142a2e8c5bf1cf903ce0bb93bd01e6142a1aec4eb027a0d7499f453d8a7a17422bbc5770afa18923d0c7a109c53b36328868a86bb0d541ae8ec9882610443124ec5810e0aec9e74ec1877e0cba370c3450dc13afe3678432853b0a740564ebd8fc61e9c2804eb985f20cba75bc64f0d1d3ad659b94749d6716f433c4eb18a5e1552756c5bd1d47177c2db49e787ca0f9c1dd8ea28dc3035c09886e12746279a744d44b1d113aae03580c69d5317d433c4ea78a461532752c0c9007201da751c30126893a7629a85b89d370ffc2244e9781c6135c09d4e95966e01da749c0e302791a86350941c9d1f01ac3664e8b89d604ec018933e9d130ce44f34e8583860284741c6c10dfd3a063c484869cff0acc2b385d69cfb14bc2dc4e798b7a16e2731c2ef0729397e24f89f89a9b04cc9a086a2966f2cdc35c4d3f8bce031a69dc407086534e601984349a63189c33c4cf78566159c9a586b69937137409a4bad8f6e4f0a5d5c7510c092cde38181c2854f0a9c1f04a138c5a189c1c649f98d521cc2153c2d70d150a8e1538677054527d601780ed0662083a3d0c7a10ec1204ea23807686870d0c03b46c7810e09fc0e586c6901f4eb403b46cf881a102c31242a185421b3a406c3e107c60b5c405c64f0d151b2e158827f03961b2a396c72d0275200e071933c8e5b195c1b143698e5a1c0c0e2436186c2185c1b44801a816112a0e0c06503811b1e15886c68ff701949d0422180ca08823fcc04d26511a9e03386a68fef021ca3947f5856a522a3f9c49328091fbe33693508fdb06a440047eb80de031a3f4c1a92985028e04180a28fcf01f4999407b80c201ea03bc06100ed01e6030807882cf02140b3421b80ca086a130c08704c105a6042816882db02140b6444b80ce112a04fc083013d11260338448889f019c227444d80ce11320b5c08502d5087e032821e84470194111413580c604d2099c063026504c6031813088ef022423b40a181060282052c0830149098e043826288f3022423c42e18cce0b823f1c8030fe51f2640187c88f3f200c3cf474190061d023dec8030f79038640780e08f0b203c3c2469f8ff61a7a3e8c7fb0fa11ede40594b48d33202c34c477790161f8a3afc80b0eed1d763af875c8ea31d7c3a8473b8ebe1cea392c75f0e491bee3af86fa8dcf1d7c37347ab8f6e1eaa3d0c7b70f411e5e3db87968f171edc3c547758f6e1dd237cc7b70df11f763f687dc8f971fb43e547898fda1e223b9c7ed0ee51efe3f687be8d53204c3544405902610123ebc8130fad1f1640987c48eb31d643f547d58eb21f523dac7590f691ece3d987e88fa71ecc3e947b18fce1ec2381c7e70e051a76406869c8ec720343b14705901a1c12302c7f90c091d863fb86048da7) (ReplayFast.packedGroup 6 0x206e03780690e2647bca85867900d6009c01180171fae452c8b581b7028e4d4421990ab09f2467441e8e89103605dc04e83b910413a26034806f1fae01ac8a58147019e01b48be80c5004a06041dd83c1077e070c139838d0e023a248bf553780464e341dd8178aa6b051c8b55531804e005ca988432aa671e6439d831caa6301a403784d31fa2461c22f918c8a3b1b8c3da851c8007034415987b71f4a1acc0018076aa5f01a43898678a76f03140138fa7276e01faa96c023002e0ef41e08116aa5707343fd552985723e62a93c1ef063a5496a02854ea83b0ae4a0e5523877205daa90c0172a3f4d44056951b8b8a19e2903c017240d4c161f09072a3df009c00b862b0c5210da506ca0d00de01a4013801723de4224849845b2a364202971c0c500d2008c00b80250652451408b84d307820eec139904c937b26844cd8425137947be8f7845d08c201bc98851efa3de2832937c859247b1a5c41951ef804e005c8f7951b247947be8f7806f00d6008c00b80cf2a3e4c1497191f509a606a408e81190656060475a926eaa3f117ca8f84d32615547e985951d804e005c21951ef804e005c8f7951b89a610ca8f7c06b23de051c91e5519a0da116c832519d80de45648b5819d2a3242aa506ca0d00de4672506ca0d08be468aa8cc185103528360348fda93f727ec50655178a5a155a4fdc5950b2e27ea2b7c775100d0376159805f28fa1d1ca64869d274615bc2b580dd01be086c35481250ffa198442c492f857e24ba430c69310c11636399831c8b1316343098588a72b00e49ca522ba3b2051c9155515aa2a118422e92e4aa2b4b5c22f92dcaa2700342275207833602a286bd0d7240e061c87150d78312060c86b55118c0617f426f54258c525092a87c06f00d646d40a1916aaa1b0724a64550b804e005c2e18434a9bb1934a6e5509804e53f29a5c1af2695541e194838caa0b3ff4a81cfcb1f5206147e44ffdaa063ebc0c38ffcaa0706240c18facaa031eeca7fc1ef0a9d53f62de847ea9f70e247b74ef18026001477854f98b861552a76c5230a8d04a6035806929d904960948125279953de2e38678843351d435982190f6d3b961ff8ee4a9eb27e418a54f19eae3df2a76d13d29da53c4a79cfd102923f1aa78c06b00d2053ca77c1411fd953b6035913d00d23f8c7e5814520294516011801702320efc08e513da27a054c0a3814d228944f6a769165029644f2a76c14302a246baa75c223276204d2a73c1472461539603580691fee407c0a08fdaa9c717cc128531987160472953d319254a4a742b292a6a6334c64988856726254c662b4856d2631537e3998316a9bb01bc03685e30b19536ea678436a9b30edc33c54d78202532ca6ad3cf0cc9534e4298839088a211aa68c06d00d60be41b354cf80de01b4a66c52d0b154fae07e93eaa99704047bd54c985661fea0bfc14b02fd1a9e35386b6a98b187c31181e2a98709ec13a94c1860252fe1dc83aea97b0724a5dc2c10d6d52e629a85baa96f28fc516837d145152d6328868ca96713fc0b654b183720b0ca64409f8562027aa57c1af01b604d2a56c4170c4952ae15c8222a95306d409a46a18b461a82a53c1970241528e2d794a1882e11faa4fc7dd0b4952763ee87a8a92b1f5c398549382760daaa48c15b072d150e398873b0d5220242a18660a91b5234a488a3902022d9aa48c0fd02062b42a46ca6b163203fc62d548b950a164454154898a4a14a470347a38f46063aa24c09d2891521e2f194838c9a1a2aa40c4ab28ff195c3124319884e132c3ca87990f7e1cec2a68601063151ee21394738a4a151aa35c5fb0bfa4d9aa34c4b30a163d7c2785467884a165c2a354638a5a1552a2fc5930a46151c243945b8f161f027aec5570aaa01747ae4f338a4a3ccc2d2545785fe043419a54538f7251363eb85a4a893064c9bd84c8a5bf015c0544e9d8122023c74e506fa5be41bc22e92e6a88b40dc941845d2509510629285491eaf3d5c3e142098116023c2e38209055513863c7879b09c150fe048808f0c2639e2a1dc0ff1ef51d0e3268742a873191c9ba5435825a477c8dc81531fed50be2e486909d4716f4751542d88de4ac2a14c4290ec31d84a13c797098550962e18678a84707bc0bd54158bba17daa04c549280b1efc39b540384020a8aa00c2ed01fa0c5a9ffc2ed062d176e24a85daa7fb448c141926aa7f71ccc0bd53f78a4a15229fac25922a54fce048808d0a1d454e047915327e606140c39160a7e7454c045808f2142060c86d53f188de14029e4c091011a4f2246ad3f111aa20a4081884491ab03fc07e88d4a7e3207c435810110f94fae89d9097030a44f29f4c64326f94f9e9b484c4a7c7149412c93e188de16aa9efc4a102024d9a9edc317279f1cec3cc53cb811602340d053c38116023c9e153c9895a14429e1c5c505514eee12c839b0b4e4ee63ee874ca76b1efc2a351538116023c04690d1240206248a953b384b248029d7c3d112ed4e4e01c8ef389223bca751c091011e3a8a869d0d321bf4e4c8b3818721bd480e3a4873ea1a7434c90153ad8d6220229d2c8130e014e8634b8876a73702440469399896614429cbc0290271434e8aa818921a54e4e0c18185214d4e4634b891ea6bb015c05641df83be078431253598c4a07849a25357810e0ac43a35351815a))) (q (ReplayFast.packedGroup 6 0x3ed41d28273078205da3f6c01726a11fa6a38871b26ad1b0e0d480d70d864fb438081c3031244aa370c0cf00fa116440786c38d6a4c2a22cd1ef0dc1084e041808921f904a600180f70252041c03487e908b25462098c0410106035c0d4881b01961b0c35f93ed0d3e1edc10981308fd3009c00b843309e601a403584591fda041c42384dd20d51b86a85801726a219e222cc10708be1164067923288b3000c01d807700de54548f7950b0d721c0c0348707000601ac33c8459235e477c0d681c30312060c8608821234d116600188150d664f7408380d708b248c435ac1b709ba04ca22cc00301ae1acc9ee86b50076041c036805f0fd21fb40d4843f09ba110434e928904261eda20ec1b702610d0e1208556853f11847c24107853e000c03786e1245a1164913810700de3c6c03487132a41041e037806b236a035c036921f01ee543c01d805f004e005c871808301920d0c40986c30142090490d947503921ad434e93a9083a041c91c84bf0865204e03790e3019203dca878812868701bc87180c900d646d4036921f01ee543c01d818121ae0d0c91b81b5125d0d0e0118177071e01bc99a922106860a0c120921a868701b4037921f039a0ae4064834328e11166001806f00d61b848da80d700da487c07b829f2a1e008c22c82b30d6651449ee8ecf246e21040c0884d21c6435c99a817724420e3c7cf484d80060a7c370806f1082060407b950f00da487c22c86bb0e5e0acc0688017294a02a2420c06f00d646d406b80f72a1e01b490f84590d6a4ea401d8107097e547491c8461248907ce0d480cf007607ca41ec1a9019e07ca410c023002e0664a9180a88dc31b840d4806b00de06b48fa48138076204a370c29f00060534067803b274a0a7c001814d019e01bc036806b0046070c0c08189104243ec86b90c702ee20f41d083a5223e1b84882483d80de000c14f8821031220f4a85912508c244c241ec06f1d5e54ba410c181002e02aa40dc18901960282350c1891d090a7e034806f00d63fcc001901b02820a7c42c84f9108201bc0348027002e20f4219842320f90a7e03780692116165442994dd10c1086e330856f08c903762b482b301a63c34227800d00265322001c003103601bc03480dd203604be034901900d2116c81040dd8006206c037806901ba546483340dd825e000c40d8a0d00de01a442680dd20fa3f5c845806f00d21c4c10d95211f7d086e034806f00d63fcc38980c500be009404180cb00860a7c33c8329228a54b4a9f84f903020eec0cb950704e6402c19c904f01b60ae40e6821b0e121b0434e841d01410a7e062806f00d200942fa85bd0b8a17bca84905d04ea423484382b3209e126c2b386a081bb206c0018a0d025e01bc036829f104213cc06e87050ad213744e9861b8bde162206ec003109a283430d9521000601a406e8fc49043206c001829f00d220844528fd4904304bc40d8023002e047419588a70ad20e2c27d88210ab227ec037806d0ca6162a453c81b000601a4841829f114b170c4de429f941a186c40d8003025e0a7c42686788c3701bc0358069004e008c30d86110cd61bf47d3938f09e213743f389ce909b01a401180170c5a18ac08e8e7681bb000c0348023002e037427c838b023a3f7206ec81b000601a484180cb0106283440d8003025e06b438284dd092e01a402f83ff00862134120906105661b4406e876f22fd213614f806d00d23a6436e8ea904991c1603580691fe2116c7fc429f892e06b403580690e0a0a7c7fc470580d215a422d8fd5065254fc8a292e3033613e404382b91f7a0e340659298853f13740628069004a1c14193829f1fba3f14a9f9145048254b41dd84f320c209cc453828120a90a7e034829f240e3f72382c4dd0cee01a47ee90832062157419491452a5a13cc38288d703de2742382c8a7104213cc2ad88a5084e22ba097c003103601bc0368069207a40ec22d9042800701bc0368003109a118494f884d007e1184001807d141a01bc035812f0e0a033c0d6953b230e476c7b68679263254fc19681d7077a529c90381f32426061488b553f8046005c08b531980d601bc8ed80cf263154ee067807d00de01ac01180171f2e467c8fb86790652045c98cc18103e51c16037924483e7051c74a412f909a118400181f30e0a04bc0e681c9018a01bc00b8025258649c414c832b04ea16fc107470580de467a0f9c81b00de5452097c84d007e11840018a0d00de01ac02f8023002e47dc0db9245019e051c40a80770d6a1ae438287030386060408c811709e60c341958385108e49c4415812f03e6108434e484d80de206c00192d7232601ac8f68023002e48e40a3953b109a216427c9318909b16542cb8853109a54f62e19462aa77206c001806f260d54c60a391f0a5971ed4371529986720882001c45f08ba283424b807d103601b4035805f23323e3c8f89299036e137491f8147102a211c00184f325964514754481b941a01ac01380172a62206c21984d32a76117c8a784dd1f06211c0a39170aa7701a401380170866134c21a806d00d63f1c7e68fdd09ba15a4a858f8309f2274ca67852d0caa155c102838caa7301ac03481ad036e3f8a8cecfc708be453a8bfc44f001e085ca21517d8392086a744c25925ed2086037806b0c3e184c278481baa62283440d84d32a39) (q (ReplayFast.packedGroup 6 0x14340ad93491e8e52cca5594bb97121a545a554ab820652eca558d9aa977040c34a8e6f1e2610a43ed87e10e6a1e4c37d84c9031a180c1fb8316a96735bc34a8e169e8f1a4c34b93491ae22d346ce842902063d1c78954ab9e2610a47a3cf470fb5529e2b38348a94b17241e28690a907094ca40cee1055951e625d81750a1951be1ed946d8ca21a3aa2fc42926a95146336830107a550d6207847e9e6b05cc79a54338d2e23b24afc66d12bd4f9e333864f0c4914062898500937b024401a811713794ede4c9891306de000a9d4c96b11f23b3c49e5373a6e64e9634a86931b254dce6ca86971cc94dc69b9839a9def4dc434a8ef6a6e335fc34b8e3ca6af50cc34a946ea6934d0c757c6971d5d4d0e644869518654ce664293358d2e30c298cc0311f454b8e018801f02394a663ee8f12a4df0df41b98caaa47b12d401a41dd83ba398a91bc7970f8148c620b84090aa9489e168869097470b145d1522186ca484e0758178a40f1ffc399869b062e180c26251f182b652fa8f7c52d234d46be100855ca34f191c2c2517f848e0ab2837c5cb20dd45160818101148144de25b8624a26712847889371098544363498b4ca21312dc09b8f4aa1fb040c0808a2ca1f7144ca1a50618d1e40c630386789fdb1a5434b8d4e9e2b3c540ee817a9fcb35cc7eac6951c453f1671d86951af53ef66318695184d16b629485cb0b593e7e294863f0d513e163f187db0b553db621393549e8b031401a4f3fa8da321a79ac50d0c1a19ac4af4f2386de4ffa78dc37327fd082e105855a9e1f1d441cd4f0b86e632ba782c10309963c0e9bd818c9df354cc2654ef78d2635f2778c6931b3907660ec82cd04f53bae322868e9d9f0dcc0014ec5893e3d143ed4eaf8d2630d2741c0cb1d053a560d88ec493eb038c4fa44db8c6a136a350c0cb0d41097e15a825e813f033404f4e7b884a517a73bc065269129760db8eea90c3188443040dd8b820372503c1b3296526b631594808a13129428447f785761fda3fac0d30fe91fce03387f29037010440d48af81d61b22452c0d12685028e06480a291470214334866b01123c149a68f03010e3be4a3c8ef729c23c2c30c861113591d9617d88a48e4716fc79a4209877a0822109c2cd0ec902c62e285bd13f500062de80010162020c0438089220e171409782130b8644cc4578723114617bc2459137226a1e0c2b387d709123b6c33f9487140d27fea1b847f095a26f620484d4817350dc23f8033082a3cc413c40b18b8600044578723114602240418087016244242f7848b221a442c23f8783081e1f5c8828edb0cfe15945039483091102c645785c5025e1c8c05c82cf05a211fc348840f016102e613a803308fd02c62e18089010e162424480b90161268e34586910c2a22ee1d4850c81731f8439288bb0d2a268a058c5290b5500064ff85c5015a014c02580af030202c400080b90112021c4de90512302488c0a68e94937b02b402a804b003a04bc4de4a0d82e6143a4ffc5c513f702b44e9c01f08fd274633b898f82e622ce286862326891c8e45180890106021c45985c313fe07bc14587230f161234212898e939f02140438f14937b09d4162824c935b15b42c784889167171445949a38106021c44f896312b122ee04180871176281c4b1c1ef051524de0b981ce9147170c45189a291d33b6c0f78f230fc1228e2e28083010e228c2de81ef135a0a2c79f8eda91af0c041b148cd81fe3c3a457c5bd11d2170c4718edb0fbe1e2c0448083119a12342e28893010e1f8439288af0a8a0a2a457c5c311c616f44748edb0fb61ef429288cd0a8e109446448a7878a52d2452c3b7075921861d783b50772258a426c6210b15211e29785bf0aad210631183668fdb0bec1db83ae8d4f3bc43534705839a52aa26dc49f27ce136a370c38106fa2972361c4292639136e24f84e289b318fc31a863b1ce5116622c8c2306fe2a6a22cc37d070229821d2cc3f1b7e040c5aa43279c6a10a470842f5809a4ce20e7c4ad0a19071629c8034825f076449b41298782546a083c1d10465037613682a480bf15b4a5d4003825e041c001805f08be01ac06e8129035a47fa094c06b2375037622f806b2376117c22e806b01ba47c403580690dfa116486540dd829a033c01d81891d29017e0358069025e1bf40838e7b064e19e43f683a51f5601ac034812f1fee54e47f18003019606247fc8069025e01ac0368fe7020e15a424b805f1fca0724a8687fb1fd60b042f98ffa80bf01a4097806b00da3f9c0838569092e04a402f82411fd6037415994c909b613641f4822105ea073c30287030d6207141f7834a864f542c382412f800604bc0a1810708be117401d832701ae48fc06786e10d852086306860709e104be0018107064e20840a0812e90430c9c0838069247a216427b884709ba420422d9092902b128426143278252041c00180f700da01a440a882102862104a8e8327202215a427989d309ba5392193d50b2a3a13e49db91ef004e005c33c84350a5a533c1938556908301a48104821a4de13e4094926f0cc6041c0138017086e533c27b94d2902b000c0a08129020e009c00b88150cc613dc27c94db29a52056001814124dd0c9e32a832707191a8602086a090274e8c35b480f8352034c7d243a5810a020c04380c500d2008c01287ed1f5a) (ReplayFast.packedGroup 6 0x14a45c087370f7e1f742a485a50b2217245b68b098c8a1a2a369c2e51176543c1d0946f08d21b4c5848be11be633647178d7b164f07bc04e8b8116f61cda584d46f08d22c246bb8bb71ac632940f7809d05da2dec39b831506da0dcc9bb8d7c961351bc33684690d2e2c245938b5d03de02745bd8737170254ec66d4b8185da0dbc18a4b7b8f12122a5aec66d2a762f8a596c2ed06de07bc18a4b278a4a2f44663950b1be92c26336953b1c611b4e45d950f074219b461386972a7631821d0c2e511762e84a37948707422fec3698b5d16122e045968b7b169210a40f7852305da0dbc582cf570a991b4e5d0946f08d2516c3698b4516962c0c59e85250c8a07bc34586c30b92514a369c46928de2e84a2d8b270a4a2c14a44842902023a0451381ef0d861ee43eb85a50b921a2c31786450c9e2cbc5ba82ed093e1b4a593cba10cda54ec5be4b058a4a2c145938b5f2a1707bc176836f0c8a547418a545b8d2e2d145818e0f967a542c5914bfb974219b458886972a762c7a5d0c0b917f50e8645d948705ca11a4a9f8ba1074235b45e08d991b3e10a40f7809d0a463336246945b0a990e8623495470206553c1d084292a9619b4a9d8bfe874351bca43866d199a383c70982ed1e4619042918eeb0e761814698849d0741553e336953b1cd5551eaa386971ada2f04aa6c4292a970274a9755478d2e36625d0c2e5117654fc081946f08d2551c5d094892a96527e2928d6f19462ed432282ed03de1a2c18d85c9293e1cdaa44c4692912552e214952d9d021e5426554898a4a51bca43866d08d252240f795150c4e191423f868b082a105c2e486250b4a0bac3ed8735063554566678e1105da0dbc32083150e6e1cc43ee86a90b4a127c2e4880b1bf55226336953b17b10e861d0850c974311a445d948728de0b94a9f81032a8e332c5d0809d01222fdc775847f07ba53a25fbc1032a2a399c67985290c820bb4a9693fe97432fe45fb8ba10c8a14a4a8e4ccba912382c66586452a3b547439b554986da4dda5d0cba11e462ef2665cccb1e4635a2aa3c103290e1a5caa185252a8a10a4a97809d177e2e642c88f1b280a51caaa2cd6b19462ed42c88f1b03de5022aa1c10319562ef46b48d9705da18dc78d809d0a5254b639887390d521be4a96553fa90e11a4a9f954198a22e4463c8c7f08520274291848d0f0e1ef42a38593188554fea43809108d2534ca9f85252a8210a4aa1809d091a1e0c3eb85a50b921a4434583dd0c8a23b406355438cda54ec5c955418cda54ec629553f8cda31eca9dc6270c8a3bac23f8415082e34c41ce8624aa3b1f7434585c90b49534e34b8c25185a2e2c617809d08521644876c48d28b651ca45dd4d317f622ec87690ef96de1a5459f50edaa1e22ec7de90ed21dd43ce02a80a8a1db1a54a698bfb05ca19b477b8bb71ac635dc23f809d03de34c4019801f082a02a4107850d21e60e8434190eca1df22ec17294d31f7a2fec6fb8be51c6602740f78e331bee11fc019801f081202a410790ef24db10946e34b778cb63bda45dd4d317f622ec5bb8b87970e1a545a44b77aa1e0b94a698bfb117645cca8e8b0d08d22d845bb8695168a14940f784290d8611fc3dc8033003e10243eb820f24da19fc2d24b7796c22e245bf81ef08521b0c3e084f70f2e4d545bb4b6196c21a5459e4b0d961a1a54581551d97f64432a85c1ef05da52b61b98f570d8545e61768373062945ce590869516212fee1dd898e9177543c17288bb1e7e040c0c0846917f645cca15809d295a1a548bc8d98a95b39b48bcc4292a5d45ce17295211c1245cc70a5175882a52b25fdc65b26ad22eea8782e52a1645d434a8bfb08d25474081818122f2027445d952f084635628bcc6951ad245ce0f7947905ca19b4a598d3108fe00cc00f8415023e083c286917907421a0c8b9517597f611a4172950b02060604a3c9175013a22eca9784231bbd45d670681ef08fe00cc00f8409023e083c8ba8f05884e36e25fdc2e52a1611a4a8e9521020606045fd8695177a10a47825539aa320c5a782c69528f20b943368bc31a6211fc00f84150812047c286919707421a0c8c74bfba8f20b94a908103030219b46018bfb1a6210a45e2847f003e1054204811f0a1a056c1d0918f07e63c12a97c103091a1e1c3c687930df61324a96cf27093a548e0ad850caa432f6c34a8bb4aa3b1a5c349951b1ae202746ce88bb83de10a445d551b8d26513aa8cd0610e715456679836f1b35542ea85950fa46211faa86c5290b961692a85c2e5030250d423493491e6a1494a7284292a0e027424687870f061ef43eb85470b4a1724057847f0862105c8929129234e159433f8c82aa0f2e5434a8b8aa9cb315434a8c249e6b30b434a8c7c93f7027424649d39e6a274c4fd83bb02e604740d154e1972631ec629809d085210ec78954d385ca11fc0198ba3974609d279ac03108fd183602a80aa85cb0ee479a860d05ca534aa5dd4bb221b1a5c88654db8f821f0c39d8797295752ac18d4f0b86fa3c2aa69c09129d211faa67c22f0b150b96172847f0552007c05554ab8c061322830c79709953d1e31a8d8a91771b0ca2d848c8c1b22ec7a3860d1ded22ee45d8f478c4e257a29fc4170a7d22ee45d862912bd22ee7a3860d877219b44af90610c1a22ea7a3d35704aa3cd4234895f0c1a))))) (q (q (q (ReplayFast.packedGroup 6 0x1572ab7c6a90fc61cc43c187db062a123414185aaaadb1ffc330556b89424c82ab4c01d006610caab3c2070ab955961be8ca4aac711646228abd06f6357a52dd54514b6297c1bb8a70aac3318461383771815557e0018838aaaf000c4635551811a0084aa85555aaae5552aa5c08d0056529aaa2d5432a965512aaec6310c6e18cc67d426f818a09bcaaa555b990a314c2378c72aab318dc31a8c0caaaf031413a5551875e0ec40479550aaab0eecaa880352aa705bca534ecf877654b40b783bb02763b3aaa8c307061200d2aa7c08d0116068aaa6c6370c6a329a9a6d34d1165552e1be836f06f62a22aa2d5451961551e570846f158555161b88aaaaa870dcc1bf837d14ed3b3e18083db0ca252ac1b54917922e3b3c4cc5541881211faa9fc655045e14b42c3552fa67e162a280c4a50a01524e1dd83ad075e04bc0b79492aa5b0c041ed83ae9cdb0c041ed83ac9c2b39b42148e14aa4310247d15501aa021ffaa8cc5c90bed54562e2895eaa130b9c1244027804e50daa83cbf31b262cb467754e58a52399aa70c031003e045aa69c053015152ae09783aca94f4d141d782cf04e9470609681ef2381527e1768371062950ae3f087df0df61e2ca155323a6461982a44c53303f2155a058cd71013a2f12013c0b1126e12b4a3c8026a89b522498e402788fe00cc013801f137950ae04e848d0322106c07b84d4a84f0c041ec83ac8f931f6c3e48572a84312b402e805909a948c62e19230a68f1a5c6bd51738c2e162a894c4a517b944463fe8660a1df0f9c1d64f0586020ed272fc69718c138be17694289c1f3824a394e0d884e51ec704d4270f8137ce250849f1c85332e08194488f1b170c3c64c7986f6295a5fbc429226504c6032813097c32ca4a594b91a89e300a3d9c7b30ed902c60589436970f10a42138db496d704042624b278942109c2614b1d9cde274e34a8d9a93a3056c12a9344917710a47a8478da4623e8a172c09d032502e607f8a72816311a417286730b8a170c3c680b1290e51bc5c380b911762c544d18b6c9177521c45d89a319b637d45f18e31164e35f24d1c697176e35dc6bc8ca503de1644176837329e122ee6308697184d02c63c682e50b8602c42e289d31176268c5f08df316d638bc04e84311b86046c9a384252151268e17285c513a61e3487788bb05ca1e3423489a30a4a27440f78b1d013a33342128dc70d2a354a58ecdf70d2a358a4e8c5c517ca1a545db49a38b8638cc34a8d7691770b942e289d30f1a170c0588469171a312462f8b1518c6316c04e8525086230e4212848d22521e0c33f944c8f1b0b942e185c50ce611a445d9487170e02e43c689a32842551c7098e6b2a9a2ffa4d1d54116391e3617285c5117602e43398b8728de170c3c68b91134627445be8b5f165e2d2c0f786c3280a2e024e8c6971c1e2d1205cc0b913a1268ea8485c501222fdc4d18b0a97ef171434b89a316052e463398b872a1202444d18b1f0d2e2c424d1c9d11a7e268a3c6c8bb05ca31e41e28673170e51bca43943528f2170c05885c508d21e340818b911c122fdc29281ef2a9a5454a4f4bf78206332c04e8bf69c13040c34b95430a4a5534aa24b9182062e445fc8bd9174a2ff45e1852508520bb4791864106de1cdc39887bf0fba1cf4a3994a70b492e4634b8e5f0966193c459c13909e11e36a4385c30b8a19dc5c894d318a631ec6198c8129c20274214852504aa123445987870f061e340ad87bd0fae1bec0c794730b4a0fe42b285f5222131e6a848091102d2e46a698b92970f19b43228eeb0d1611fca5184150a1a0e9c3124b0d84aa3c4a45dc2e50162171423489d311762e1c5868b9118f2553470a8ddb8d2a35b263cc5c31c120274a9784231bb52e462e2942a961b170c2e28c5118f22e4404e84290862046c53780ff215122ee17285c513a622ec5868e0d1e0a07bc21486c322e61f043e187970e7652ac08091450d2a28b2a6dd10d17113c1617285c513a6170c7828b7f0d2a2d12782ce0d11762c3417285c308d20274a9784231e0a1a546ac54a18fa61db2782c2e511762c347068469013a54bc21185c31bbd383617285c513a62d8445d8b0d05ca170c7068f0503de45cc9b2c4270d2a3542782c6951ad138362e18e0d03de3c148b9c10329b64c72594c6971ae12c3617285c513a62ca4586506182022c6263bd51927fd2ca663b8469165210a445d81032a5931de17285c52a412ca617285c50b864d9258cd0610f8122ee17285c513a645cc23482e50b8a170c4e9950711763cd4a7284290a4a027424687830fae16942e49435269252848d348bb91762c648b98429013a12343c387830f7a1f5c594950d189f1a5461748bb96323154627950d0fb61ef445d8c369633170c6268c7d18ee2c64a86809d0fbe1e2ca9f550785ca1714a83553f891a108c61f4f1b8d2a320a72fc10317862efc5cc8bb91e3618dc29482ed1cbd54ee17689f91e45547617686410d51542e63d8593190125f6001897ca99f0bb418a5489a80a0c723e8c7d128210d0e1a19374a8b70c04a29c65506cd4f6e32a94ce9eaf04045174e8186f62bfa5fdd3db29952f460968b5d8f321b9c0aa4b299906311c45dc59328f51b4e2cb947a87430e249ba42e585ca11a445d948728de2e84a8783a10da62c1c5b58b6916522cfc5b38b1503de) (ReplayFast.packedGroup 6 0x20542148dda913b38546008c87102a07bc3ca87990f7e1cec2a686010636040457e46c38986266c0b9815b2aa604ec218838701821b0c5c388150f1e4dbc44e8e55131b1a546c3489d894a140c2898da715fa33fc096837511391b0e4c68e3a8987266c0b983bb09861aac3618fe5161a27a46fe46c39336056c1dd84a50d86144c4558b0d0a061e9c3c99365102922aea7d84a50d2a268461346c3894a14944cd815b07761b0c5868d7117b63154a8394fb19a11aae35589b31c891aae29286ab115653ec24f863b0d2a359c6548e2f18551aae7028bf51c5631d4214849f03de3822261c99b02e6056c1dd83870986269c35589c3161a27a634a8d6493871a546b946ab8776144c25286ab161a27a2355c5130d2a12943558ca493671a546c049a7877622ac34a8d6707160cc419780f703ca1d7a455c6951ae9130e1dd9553133604ec1c38173098622ac7118b0d1bf922ae4cd815b077612943618b0d1ae22b346688375025a10c46dc8427113b0e2c8ec43878c960e1c9ba46c397ca37dc45593210f4e1ef4936931c898738147228e2b0852127c26187950f7e1b0c0f2889c93370eec3f794a72b9656041c3832e931b387c66c891115a91e9628987a49223144c25287a4915707940f78c63113b0e2c1974689913a191445595fd0c9a1a244888e131ce210a429184c30f2a1efc2a385931bcd24461dd8b0d0c8a26cc1dd954b11a3489c06346898c8a57f43289553027a193431783bb1c4238e46be8df519b638d4292846f2bc21a240ad93210f4e1ea43a0879f0fba3c4c2d28255075a2b5c1e2812d11a2138a344c64d0c8a38d43288cdb1c7218bc5d083bb075e529c9a283c50d1200cc12a8fa31e262b5c3ed812d0e821e7c27191fd11a315b41a348ab8c9a19145d08e611c52390c7018e5d093e563c2c98dd6913b227445583bb2a96234448883bb161a2864796491193663cb246ec4271b6d23461dd954b138e3cb2455cba10776552c4f78f2c913b2e841dd954b0c4e51bcac9815b1156234444e88dd0c06128425291291bd6387c6dd8cd303de10941b795d891bb23441dd8ba10c4e564c0ad946f2a9623744cd8b8709861e6439d8f2d2b4626341b8891093370eec4bc48dd9386266c3d3873511ba2f745968cd293374c844cd8f2c91bb14943de95c3173a331cadd8cb6913b23744d0889d1e5926866b18d7b194a35cc99085252bc9234646884a1094a566462b48d18776552c46889a11e5a55244c649a18776552c4bccb0d290e3cb44d38979134258024f4c5030f4e1e4c40a8427196a1e9455748d1ab32234479648dd894212946b948ab87762e84a37954b11ba57345ef95c9115617fc301849f160a337c5f3836f03de5762455c4c30f2a1efc79689e9115607bc98e4bdf9c4e2f7c66a8ded1b7a07bc1b782ed084a5762ae6cd911aea2eec0f795cc91bb0eec5d0954b2b32237479655c9885257faae3c3dd0bce1a32a83c6432b8e2cb2677ccef2b92541a44ec89d12ca23e4ae9894aac03164c70755cd995257346c049c393863cb2355c6430d5604b454f55ff884e36ba913c3dd244e0eb29dbd3b712d544a62509128abfb12842528e20abf7000c49e4ba197422832a4ed49d26415766aec8314abf3194c31281c58a6e0712af3c6372bcd3a067408da8ab6f1ef439a831d062a03dc30095b709a957de1ed8651295557d66c9836f19dd1d960fb8203070a1d92282d31d08de1ee49b78504abe707dc1018034abe30f9c16b82d30b1157be176863d0fc557b65868e168ebf10a458c86c287a712d41e946bf8ebe1afaaf5c5f90a911fa615887e8abd30ddc1bc8a9eabcf0bb41b986a90ec2150c3fe83150a8a1982a7ac2ed06e653d2af2d5c30f4d578e3218760ab731eec34d93f72b7213123d2c6430f4957861bb837515ad577e9e784c8ab2f565c98e55dd85da0dc45fd55db83de10a436195d50f815766a02931cabaf10a40f78b810e7257563cb8814aba707bcae6c2ed0a4a127c32186050e765732ae8d2372639573e78b848693f3328c6b28c250c86129417689f92b3d382670486c2ab9b552418a431982020c62a55c3012956235aaa9c3bb005e554aae5c3bb1ec1572632195c785da27e2ae2c101062d570e17686430fc557060ad819eab7f3e4c09e802f0612529aadec5230fe156ee0f78425263956e607b81e5066956de20d854cab6b18ec31e8c0cab6714942d355b183de0a2c23a831ca6b319b49ac94a6ab5f1c943e155ad970250149fb55ab83de51029bcc2d126f156a639986e4ab4f0074017811c897b00cc25e55a5899248dca394ced8b263df2582cced17e20dbc0f78b04ab4729545968a86ab4311bc243559f953a2ed465183712b3b07bca6740158f6a0052acdc427186d56661c59376961b11bc214881522661e540ad87dd161a4d12ac9c66d294e4d140179592ab2f4dbc3dc55959d920e0aac9c033097a077aac8d2370a9d563e2148e0eab0300740179580a6cf0bb42509366ab1b067c0d080530239562e31f849f0ec15626077813cab0f12d49f35585896a1892aaac15b2ad51d961dd82fb2a9600d4aaa80c507ce1d92ac1c10f041a0cd2ac0c11d033d55fe3c98814aafb1694abdc5c916112636001898caaf3185c9ba4f61a68a3d841d74bfb82022feaabbc42326a955d62e4868aaae7170ca8b55718b86)) (q (ReplayFast.packedGroup 6 0x16442cb9487188109be61a838114e5068e32d8a5b07020de46024043917a555c1bb88c0804b010c30d80c109e613e40129349102e068c2f8817326ae056c28241a3818200942f884f90c36010c279817326ae4d2440b815b04de135420d95d90c06068a137d3572692205c24e81a3a6e60eac6f48e17084a565c990402583460c04aa983bb2a96030402184f90c3613cc08884cf09a604ec9ab85252692205c01283ad2926095409786130caa0d841b685432b6e1f6c2d5846908ae031c20c826e804b0eec30d8043018213cc27c81a3060200940b993572692205c0ad83d9060e14161d58e80875f18e472743aba6e61a5428243078a864b42012c3bb06020ebca5383d9004a4b420d1c66d018218ac1dd8679008613e430d84f30d86266c31182eb060e135420d83ab2686068c0ad89112bb24d5a488c1ef17d62fcc6018ba51222295a0d1c3bb26ba068a1d5c1731f010c1e4cd83070c36030427c86c3071a0eec27995bf0cda18ac33c80430222083c4a28937268627bc1d5894903de4ca44d98bf29293009c2f789489337186c06084f9071a0eec50683ad025e286240bc81703de266a50cc0c10c560eec3368ea90ec92836060861b09f20e3402183e705920b4c3b249ef877602b40d049b397d6300c5d290fb14ad264e5fe81ef1901205e61981ef178517c61dd819e8087205c30b868f102e0eec1d3819f102e0c1c30b95c704ea0304315861b09f213cc76786c3071a130c1dd866d0cf20e3c08884d3041e0604a438f2d0d1608cc04588b911e217c40f78042902f030430d84f909e63b3c26183bb2a96205c1dd80c10c3613e42798ecf09860f749684949a4ae499c2d19264813f101c1c14043a49a496c875925724c20734021809e928b2ffc6428cfd1ca6470457d46c3aa8a1b0a468c5250b491d96128804f04951b0e52d8c3306ea305a30dc3bb05f6030408983310eca186c1dd82fb02260cc41b6954b0d8623423b2c3bb05f603040898331128a186e1c2861a8a0b36246b78da91abe144c282461b8cda18ac1dd867905f6044c19a83312aa613cc1c582370eca12bc26a86cf080e186c32c4945ab320eec17d811306620db4aa5854311a11b0e001869712791aae2378dfa8a87000c4c9435b8a261aaa060c0c106b6188c17d83010d861a5c6bd8f310a851b0e1ad830105f60bac06085250d861a5c4d98945129212844f78b992bb6328a4a4cbbb1952359c0f794ac928b30ac6028c25094218dca1446c38a4a0d6c17d86230182196c34b8ef712923cc44a2435b8182196c1ad935701821a5c1ad80c1141a286436183bb15a9286634b83bb14322b5632d869326e62c346b84a19877605cc3f7832f070a572a506c35b16ee03024bcc2c907cd0d6e0608ba106b6271c4bc8a0d0d2e150e6188d91178232bc0f78f0b05da128431b83150e72150caea4a0d86b61a5c4e38ba1141a2e2c5dd8b99094227ba506c9c717420eec4e184a1161a309465189ef8a4a579a4e1cc2b1952270c1b989e985da56aa4bcc0c112f24d1a4e3c65107b63adca49497981820eecaa58ba106b6149434b8945984e35d45db894503de3cbc6b98635094a53d47678ca486b71a5c1ad8ba112f2271c6c88d6d195e10a431b88150f2e201c4e586610b2e35724e5c3791551271e1dd835b1742552c4e384a1161a328c31b89cb2b721ffc33083791539272e2cb8d50938f25446b384291386383c79788dc9387165c6ab49799af6358c65286372bd225e43ff86610b2e354a4bcc5250f76519c6a948dd8942127c6c046ab894a4d6a1adc3db1d6e3b3a060c35b01821aaa455c42911b91aae336860f077619e418082fb0c2e0bac31186ab13664c949a4897926e626840f786890f4b10a4a5946ab9e621e9445589790d56269e2f7880a92f32ffc7098e6119fa575c6d246ab8a4a1aac250897917d62f644e18ba492f3128429281ef0d1210a46678d6f2a0e37ea455cc53190a305c63984290a4a12843b08641290e32023d2c9c713963cb2355ce43093e33ba060c4f712f2269c30b82eb136622ac35580c1170e20543cc873b26ea0db418a831703de040452a46ab8776269c4bc88ab1366185c18082fb06120bac35584a12b1a27a40ad93750f4a0db434a8bed17f629623d2cbc517722e643d28a4493d314940f786890852109c4fc86951b7122ae7e282fb06120eec455815b2b1922ae2928301136627a417d8fe5115612945f28d7f2a0e33724f4cbdf1ae9269e17d89791e7e25e44d982fb06020bac29289a70d5612844f495b50ec210a4acd49e998aa31b460c89c38852578a4d9c6231e61269e4bc82fb1f7925e617d83bb061256341d38eea913b006408e954e86b70eecaa5835b09ee227450c8f2f26ad22764d3835b09ee4c7c1dd889d263e0eecaa5880b0c9e26cc2508978936727bc69f489d913a4dcc58686951add269e1ad84f70776552c77b89c71e5d26865e1899b8d2a300a4c6cde911db1a546af4689aba22052261d3b711d90d6e34484c306b52276af68e6486b70eec77b835b26e64d5c58694b286b74d5c1dd81731ec21b0c1ad8ef68d870eec0b99581294d0d6e1dd8173075e4d143f7862d065e0d6c9ac849d077605cc0cf80f704aa13143ca87dd1e2611a45064505884a1412261c99b02b605cc26186c301823f1444e898d0942144c28187a70f26) (q (ReplayFast.packedGroup 6 0x58c082853303f2089c18181e2820b170cacb82e702c61c1c5fa84d302091e3634a896e875f1a4cae541058b86565c17381630e0e4d745fa842f085a245c2798383020a3aa41828e1f0f1a170c173870708364d6c1f283af046a09041b1862f2b7e563cae486971ce614a473a55c99b4614a46d355bf8d261a54ab7cda51b4214a4ab743afa6b6155c29083af2b1f563c6f48e731c2e39d47328e571bb611bc22292c0ab1f27e4a2786972a9736546c58d151b4e35c4aa58c34875f148434983af0d2a55be6d28d931b1230cc5e18d131ade552e25282ef08de55ba754d343122306744d4808d2a6e00d2082c5c30c5219e4335878d02091c1e2ae8555046a0904ac74163ab2e245c1738bf50b8618a41f195bf040e07e4121823504821c1c33c95c90aaa187c29884d509e6042c1c1813d268617b4aa589110a86058c01a8ea913ba26dc4f9891501822872488c693122200d4ae5c69712ed5726adf8bf50486090410381e52b2e245c26980ad1c8556fe1738bf50b8615742ab842f0a6608cc1c693dfa652093a48bc2e717ea565c2e1852f0aae47041208ed12aae57ec2a18a5b0d2a245a768d3c9018d2fd6acb85c30c523d0ca1493df2ace54f42ae85550c3218843098bf52b7e17dc2f68e6101860314115836b1da204dc27d55bf8bee17b416a838d0ec92fd62e193df0aaa184c310855d2b2e0b9c11a824117ea170c9ef85552b2e3d0ca1495672a7a15740f28531015a090412186131c860474addc0e309f611542784e43833a3b7472153dfa6a65604acb942926ba4d4c9ef4bc19bb62f02adcc57f0c4956d625084c8a7bf06749ef938cab471da40ce54e98a52368287dc02d29d1390e0ce901502b643ec3498a9915fa29647218a7294eb0f2453a54298b8614bc7ae9428ab3f170ca8b852d045e566c1038d3aab3719542c555978c52170c7044beb885e2faaac9c53303f6155a0ecc1d92b1a161aac7c6210c262fd2ac6c5dd0bca09eaac2c1a503420394362558180b60472ab2c6190cf1395672a8da8aab314cc92b55538cae56124fcc4d913f151fe1df81a503420424a3f440b80b6065c219840b0a2153be12c8286a02b44f480a94ef1fa1552e2568511032e1352aa4d4950b4d5496a1b807eaa03111472b54f58e7652b64048660a92717742da51378ca644daa3fc08d006938be29785c32a2e177471785b528af084c50c54299c5e211a954c08d011e4d1292bc5c30aad43fe9549257050a43fa837c09120dd4f7e2e18f432686142a9dbc3cb07922e5a9b2c3c7183128662c4861b0e5105c60b88a18a6b70b1413b5347896651fa9a1d23108fd4c9616282cb0b694b1e1628272a4db09641ca52658a52172c9dd5261a58e4454142925ea44f01742aa51fd83a609e28e0cfbd1c5d44a617d8330a1f72a5c57d8a7114ae390e12c8f148d57390c3558e52a0df102401a4fe59f4614c4204855a8eaf0bbc9ef45d98bb21d643ab4fc581ae04ca7ded23108f93e06167827a9e173e9c03f4415882a11f2767c13b06cd3aa655e8af720de2bea740cd6f1b26357c6198d131b4235f421182ef0c7212843b043af89b20eba730c2d70bd9376e6ed8c029cab353c1e38d009c5f14bc2e187230b72074c67f4e2785f251fa396c72d06c1387e25d8e1588fe142a704c66d077619e20eec25903b9300632a8c870c492c365868c0082c7340473a8e171cca11bc0b14c8d87923232702c7d70b4d37b668a82591b4d37ae1b380ef0c49376e73a82591a9d36e632b913699ff16e42f0827299df155c31085310a660cd4669c109006933461778760993b0bf417f803497d70efc2168bea990f0c0c6434a5b80da031452d4c938d2a2f0a643c3050069315e7fc84dd211530c633c85f7182f4e0403f4beb82262faa600cd1307a232c25fac3e506c52faea2b833505fa00d25efccaf0b9632b25eec113066d2f6e32b84b7060a18925e0cd4f1e2a3222137cbc104de3a046444bc1955a36a41bf8c3484df0df41374ba187920f2c6494b9d878e2a625c3c05b0866047417c86ce96ef341c1e88ca4961b0f2c1e48c9c81cf039c0748624938717044e14b058c8e162a56ac30506c507760bd83c903b9296e03583e506c1286625d850c941b30ac2898c2893f318cc72849ef980a0f4460d498f878209b44c7852f0b8209b42dc847d081208042ad49c78b820f044e1c6690cf1266e25c847e9223245c021489daaca196c1b99560902f1a5c6aa46ad8052227230dc6530b0d17c6a928314860f04b45d240c18c86129423785130d5a0d6a012c3070602009430d80c1077613ccadf89371336550c34b954d0be235745e08d6d0b2e1094a8086608be31a5caa683bb2b7e196c1c68525004e24442f889f923ba205c4d9cd55194204b454d499b8346196c1c68697267230ac6028a5f185217c40138949825a47724a2ccaf155204b46c345f18a4a11bc4fc4307860e0304012865b09e617c4349869726ae2ab46c58d711ac214941bf8635102f165c99194668be303042798307004a271caa185f10d2e553433087ff0f761cccacf88171aba2f0421294fe902f1494a3388169223270c5dd4817976627a465045f1804a16442cb86970a0b521c6ad43078182009432d861b2692271c27995590cb6068c18386610ffe1eec34b9339184a308c1d5c52528cd055e22e8156860f) (ReplayFast.packedGroup 6 0x598634a8aaaaac34e9c2a3489d913a558466d836f1af9597e5b68101163d597607b86750c5618b4aa788d4acb7179c2fb56598d2a395ab2bc6270c5a2bdc0808c80acab0bbc12c839aaca74a2c8f0834525a9594631583c10cf1593e31583671bd626b409d564d8bd2161269cc01d1a71592e10085c70aad2fd65fa8034ac9319342f48586882b12cc20a5647977e367c12c8d0eac8b018403180671fe5590e03080d105620fa2b20c677034158fe315963d8cd619e2b1dc04b01592f5e242828317ad58e602a80aca6d74d5424f936aac6f0f441798394a7e312949f854938a6a524a75cc3851d7158d62ee8ee6ac6728b451f8377145558c69678569250158be31683310ce21892b16c6931559502ea05941cac57368c68783d119594c5e064807aa61f0b4413d52a3884a151a950c60309c54a6e90292a1261a15b498b5205a40a4a6c2b292a2a40b15a42b3930ea1ab43540c3818321c1435686a8189240958a6855916b030a4562b13ca05117207bc478562585424d72b11d08909fe421a8d1d1a309ba467ab10c5c5179e587e04e8db6ac37027452b54f382ee450e00d961aa2770bcc1cb4fcf829e53ca768d1431da23f3a7e4d13b028e3f22a79d13d29e50b760e5827f05b91b1e851909d0d8e4282b0ecdfb025a333ab0dc03108695866019803106161b3ab0bd617250a0d14967561786820cfc948561587821704698561381d604eab08c04d0239583e2078382ac1b003400987fa8f67159422787b30bad574e2df95d2ac17018c032834ca9bf0404a6f5609ac12328c1be8c08ac130ddc1b98c24ac0f040c9ff55edabda2f62abcc5e30b092f5602e820e97a757b45ec8f5b17a60e2c9ba864717aa164c5e34f5b87160814abc832f0cee3d6ab02c3b70669580e1029572ac03081429695ff865e19dc2ab45378a6e11442c555fd82263e32af6c697176957a630f850cabcf14d42c355e584aa398a7adcf5b26e9578e23d850aabc3017483755db8ada159c972547d99f236841b78c80814b100c2488067011206bc368947d02be507c360847728e2058405254c780c2531aaebc08f059a031aaeac4910806112264dc1b71935450e0a681472285574e29785b4aba3177c2fb55cd8bbe16d2ae5c69b0ee156feadf837106f623e2adfc82b06de20caad1c1e50499539e1e2868ea6c34d840c64f318c2a3cc28efd1df29ce41aa400c49903922002acbc4690b65564e2d8847eab1f127c26f558382860504810556f8c42184c1b3556785de1aa28d5d1ab00f5559605582acaaa318ac31284cf0669552e037806d00d61954acd862106d53c761dc8f1c960b14b4037806d16093f160a08fc4a92716f4a495545877e560aa9bc667284953a62e391ae81bb0ee406e544f8b8e564a894c3b7225150a6071813a8433019410c412580c604922edc0890bb54f9603193e48383096c0e04eb5819e3ad212fc2b50e8e1cbc12f48018ada200402f4fc583523f12002c70d0d7201dc00286b6a69702149a553a985d207fc129539380b64d4c08c4ea9837a3aa29bdc6450d160b5c775534381fa1992918c3bd03fe0cba2f5c64d0bd61a328e0c1030cc93ef61de86789f4f016c2194f45a7164d843324ea9894203fc262937b27153a0602b805b0339005e31485c3002e0efc10280429c5f023404885109b730d9411b836a97eb321c6dc4911922232cc1b98c3494b7296c61583731951296e1be8377181d279e30a861701e904161dd808d011e030c4f39550802f170c314801707820804021d5650aad005e2e194890c52041400b8163081638240218a5b279205c401a4a5b820a170c00b840b0c523824261826f14b64d0c5fa8e2f0a5a1c1a717c6290b863824a448a5b04f2558c1c186930d2a364c6c48bc31b4a36846b78d1308de111412c92c097eb13cc00b4a5b8b8614bc8e08556922f21744b7837b11e11c1e32a822f2a5d19766808da906de3222021c36d14b6010a205c531085a155200bc105002e54f4acf84c2802f18a42e18e09020a0db448b8a5b2852005c32e8bf50b8618a433586791c12522417380ad0e0e568c9a9906f0815197648b86290b863824a14810506da19745fac5f70bda08ac3b2465d8c52170c7049429020a19741378bf526ad197631485c3020a3824a14891705ce1c1c20d865c99a31a4c137465da6e64d2477b86930cba1a5c2508d152b9233426a2c377180d2fd634a94e91d01245e26181048d8715742ab85310865130e36195450345010e261804306fa4ea2488c37706fa306244ec89d2ac1005e2e1810506da006400b82072ace01441278d4504a504162e1959717ea04140b189112a7a38bc21685f70bca02b448b4bc181924e4a48bc4cd09a638540d2819d011a54dc063491197ea058c08285c3291217dc48885550c3e14c429784d50bda042c0618f44922304142e18bf5085a106c31489170ce2058cacb80ad265217dca4484cd09a613cc0ce815b1d5217b49a18e1505aa244412680f103ca1544312862f1f4e55bc34a8bc09f4f1a4c34b944f2b92552a768c14d02823faa754cbf5020a170c2fb9597291214bc67f85e11f7a3b44afd8e438d2e150a48bc5c30c5230c433c92311f4d058e2e1842f2acd04162e181052a2e090411a824303ca54f49ae8bf5085a14b448b959709a613cca9786551c850416acb891726b6)))) (q (q (ReplayFast.packedGroup 6 0xf9a3d8c61710991ebe2c4808f011a0ed443091728f1b0064994477f803200a408b813901160234480899d10f220fc467812d27d51df6048808d0c2a14423b5c69514491c6eb3f8a108dd3024404792c10ad249ea23cc08f011a0f6c782409588f2025437494fb2cfd147e33d83390122023c828904b09220d7c7f4905301b606bc26e84ff0a3e4b2c64d46e9a9f6284223cc095115211e43688569142e1a544b046d1818600ac119808f011a40cc7ff86d10bda05ac31083e720720ed41c8891f11ea0f2c49d46d1818600ac1198091207e12440458fb3011a3ffc047903300ce0e848228565141616dc2e088b113560f9c368809d01323a5481c4479818600ac1198091011e11e4374903f074241142b28ead14151ba601485691422243c37484d7027a02440478ea310aa282c09691a91fd11ba62b48091005a006404789d709ea262c21b845b209a41fc84282b90922100c2d187b288f30244040802d00520064047808d08f215a44fe8a110dd2275c27a898b086e04e422d904d20fe40247f882b9039a12442f981af114a1fea374c569121e030c0158233012200a404784d7027a1ba442a812d1fd23fd424884032816112a374d37706da116c1c58ea311ce282c17695d90be6568a368c08d1ffe00a406d86d088f3030c0158233005211e4368c1391fcd11e6061802b046619ec820808d1ffe06bc048903f08061244016801909ba13fc28f87af281a112422d8435207505ae048808f1cf1025e9cb80c3005608cc04785a10bda025c0b583a10ad2243c50b83d112590e8681985a3208905ae82585a320f5025e061802b0466024483a8ff5207e48141a2890e812b030ca438095012e19541f340978742025c0918095290e22a4061816b0c3e13c41f394fb0a6a02444f98a1d13ba1374847846f136d05ae2c58095290e030c0b543a1812a521c0618091011a144430a861f0b1605ae11783e682bf06140e14097812a521c048808f011a025c80090511fd2414c27f83a0812f0254a4380910116023404b83a102be3f047d684ff1f85057e04a88a9012200a4046815f201a423c24b81b30272157c048808106720d7c2c4903f0572088406685f320bd057ea438095074222a4014815f08de05ac09e865506b20d7cacd853526ea28720b5c16b0743030c1f38091011a19541ac835f2b36187c288937513e5057e454840309220254a43855f0052059c0af84770ef65034a25844f0896135c22d813d06720d7c382903a82bf100c248855f005202340b5813d02be1c443b7844b08b6402427f908082d7100c248855f011a135c227876d2746057caf84167805a006421a415f86720d7c3828fff09fe410204bc8a91fee025c15e82b11ff617cc7f5412589a610da04bc0911fea100c0468fe1092e13fc0458fab0102049404b8476824b06cc24b806702be1b440658fe2812f02447fa808b1f5600b400c8166812b22a40338091011602040168019011e02343c683a1272e049477e80971fc23eac7f48ff71fea13fc24b8403012a11dc0b3c485086a3fc204ac2bb09fe0e443bf877d02be1c6c37686d1140e05ac04a800f0fed025e1d09439272e04942af808b0052023c04680971f86403c8298391057611e43b3941f27aa3e640b3902f0302061c99e8fda88f302448478403092200b400c844b08b61ba48404097836a157c048802d0032023c046849709ba025c806905107220aec23c844f07fe41fc374c4f9086d11e6048808f20a2022c7e0849700ce02043b3940d283e50447cc80cd205a090482f40978abe022c04687f30ece4f5423c80971f5a0e4406d8a0688f31fcc3b587b12682137424b81b5011e023480080db09fe52bc37483d10a3d025e2af87f3281a125c0da80670102023415d809728220334801823b0be61622092c55f0122022c040808f011a3eec83a900720963fbc83b8097835e036c201849109ba13fc52e87f308f21d9c3b593d528b24d04503816908ee04cc12d825d012e026c09243a18c8e0e823c6d4870f1a2892b26c3cb06de418ab11c08f011a0ee41d855298fca14527a9c08f011a0edc7a946e9811e02348008fe920a61fcc3748a06914b022ca9488a51f6d54a606680cb2025409e7da9027050a411a982c64d0a6a593283ec39120e522a683e88a9011a402c04893f32c4522a632393750c8e023c827808b07160e24982823b046e22a482e82a3205609fc41253058abe0234805808f209e030c00c802b207a162c0e6941d0c421c24a0f95292056083c13e83b30fee4c12a94c08f209e0734046900b01163efc06182832a521fdc1c79304915300a41c481391fe6023c827808b047608dc82e82a3205609fc44b812d09ee22a283ec02d003259e421a809101163efc843907d090a26942c9897aacff2814b3ec593132d588eb1189f2acf742342b3903cacf3284401494fb121e215409c8ff3025a13dc4eb51ef8ba2023c8278091210e42342d18a1d23de282aaffc6130c2e57fa185c03300620c2aac6c22f05d217141268313054617dcac6801d265159de2e28d30aceb199c33c45d1811e02442e8420b8b8e10bc1055673877a07fc15255af885251ca146c28d2b5e1532b38c69515fd59be34b8a5eacdb0e04616566b89fe31cab34c0d7036e04cab33c6931b15087e0e4821eaccb180418a56638d262902236c46d2ba9) (q (ReplayFast.packedGroup 6 0x22c040808d0a3e42648ad915522b245440648039057606ac22f8491298d1ebe014808b003202343d747e99f9245423e8c3c9079623d23d9d2150ad2483a1a3c08b0052006404683470f5f067427c811c8e331294a8e4347868e1b4627c88d4868f006401481170122022c046834704b60f5c22f883b08be232c22f893f0186022c015837b037a426c8b280c900720e24779855f0ad208cc8af4347803200a408b886b10ee1b4443994fb103e0dec014808f011a04e4437851f05da0c5c39887390e7a1e5c1a383c5076a188c71784f911024dfc43e434780e2024438c87af019e051c1a3914d2296467415c84910d4d1ebe048808b22d6426c5e0916c8e3319041a4834b0ad254d2368c38f018600a4a7d813907c2147c1c886d08a3f023c8a991610a3e4502368c08b21be459c8a3851f828e207a201c1bd01fa457206dc08f011a06f407e915122c20e448b3409780c202440458081011e023493b920f21f24a4c8e39291249e072c064803901b6117c20191aa812b025ca7d8094874324a412c89ec814b0c04954409b8da2159c2b29278812b02541d088610136025c2e8808f143a284445c852912de029438c893504b21ebc2e185f70b92169c3f087250ea21ecc4788e630a3e097412583eb03ca53ba28fc2450a3d1ece102838504951c6604d80950ba20e8404b808f011a0c049a286770dd9029604a83a110c222e44b785d1143a026c50880970b861bb449a8259014a08e428fc6d50ab9029605282370a3d1bb6047808d1e0a11e473085f68a3f030c047808d2002413c82390490aca0fac82b851f0bd91b46962856924f90e8604d8097012a1744047808d29f6287450885c305d222e41d085570da2188475c9345126a0964376823d048e245c12e46ed811e413c2b285f320ad0e8604a809729f6026c17488b91422174450e8091011e023411a82430f5e096449a8f0508f2398451292050b960e84374c56921191b4604a809729f6026c17488b90ba228742e18a110c52155c30f8e2f13e626dc23786d104b224d47a9858b9c12162a368c091011e414411e86e88b1725bc1e183b388f21daa1d8c3c127950d0e047808d06020eca12ed2750ad24aba04dc097012a14b49ed4097812a026c04b825d048655ca12ec3432ae608d412e4343aae61d0c12082050b162454478896f2c9a289204bc09b012a1744061808b011e00ac11983b10dda0d0c3fb89ab1eb6025c38c82410da21ecc3d787d10506225c44c898b11411f46815856920491ebe827856920651b463fb808f125a243c4b08a0b116209641e3904a812f0d0c3fb809501360ec42e880c30bda1b4404b91ee8687025404d85c30762023c04687af13560ed430b862106851ebe04a862901861bb404d85c31c123d4c1d8802b0466022c0148019011a0f9c38c8241022e1ebc4b0888510aa3ff40de8fca8f5f022c047808d0f661f442b4904f20561ebc7eb47d18116023c0469033204a3f343d7c2831ffa219a38cc09501360ec4061802b04664ddc48a8a1111e225bc1b790370ad2419a376c2e901350ec6047808d07620824b2582470c42184c1d986ec8763030c01582330ba2023c121824707623d6c7a98915143a22e449a8a11272e1fdc12c896f078e58c48e8834124ed0ec62e185570c3e188430983b10ddb4dd406183e1005608cc48a896f11e224d4508836f078e58c21d8c5c30ba218a406180910116023c04683b51c120f9c9bb8e2f122a28744b788f11172223c4f9836f136e027416dc46f2231026e3c6809a84b7435cb14409b812a218404d825b0fee0ec41c780c3005608cc2e88091010200a4047808d0272229438c88b10f5e0b6c82e905f208e400c81a8feb09220ae40e681af0ff50b6eb2280950ba215040488081011e023416d82810dda40048288fe90b3206bc24887d08f5f02440458081011e02347da8fc11f7e3eb47db8fb31f56073424881af29911c6604587af0e321ece7df85691f651ebe82e856920691c66b2280910102023c04686ed0ad240cc81f8fff1fce0a041588491035e4fe2376d6450122023c0469087209e402c81e8ff30572073414081af01b622d4a3887e90e3211cc376816c8763030c015825b0466026c1e280950116023c7a983b112de23f4462896126ee0bb4320836d10c2093445081e5062a1cc439e83490ad2413c7df828120b90ec63d9809a84bb030ca66864d07cd096e04a852d0136030c1f3864d2af10296045808f204e02947d8827f1f6d029614082832051026e04a85d10122022c040808f011a1e3449d8819122a28744b789ab07624e5c49a88a9078e401c8258fbb20ea416c7f7825b04b209740668491080606bc06d80a507d24f3423786ed013605a21d8c96f122a1744045808f011a3d4c1d896230f5e23c433b88b906de545c11b90491f720a0482c49ab812a174450e896f122a030c047802b011a284411986d10a52262c49a8f53076a0ec447886230c4219dc717855713e607945c087312a3a12944ceceb713b9262e45483c70ad240e249dceeb012a1744061858b0bda24062e185f68da3030c04a85d10bda00ac11986d12cf5162e2e1858a812f02542e880970da2282a454c08f011a413c83e900a8da315a4368458b8a5a191c2c59517046e4dd2430c08b011e500a04ac78d01292136a4383e68fef030c1f047b38186) (ReplayFast.packedGroup 6 0x25c15548519ab220fe34b8ddc90770af48f348378c8e20c62ee95e680230044224482994762da40808b1a904b29d453b481988be1f5205cd14501722c82401d0d522d11fee0f78c2a8fd308ec2fb47e1a9f608ca3e8c0f102ed1ece0f78bc48efb1a54520476b8796323238dccdd1a5e0f1c6bf46d19a6e339c1e38d8a8d5f311c2c5c695184510de2de93250bc217da1d0cabf0d2a2a6a1a3d13d202a3f3c7e581451fc50d0e00e8033086d08262ef8b0882cb1a5c4b040a582260292082c6af063502961df954e8103027408181928057128407f84c48043029400c808b00560084016947f02ca0d1c04040a582ca02041a380810686029434b887722a63d4c48f81050ba208244b48259114104167a9891f011e041436888a1292609644b4434381020e841a18f530b161a5c08286ed914221dc4b4895512860ec448f41058116023c08243b184b20ec2368c08112b616444b0458b81020244047876a86870e840b2808100520064047811711ca0d0c2c8949311cd0e860b28029003217441d0811706850e862e8820907421df47a98091011a162c5e988b5104a22642378161241206f4450458b9ea60244045858b0da202743768831126211bc87281bd123d1bb6045808d02c209648678857037a25a2368c92304b226ba2c5cf53011e02341d88923107e058490081bd12850ec6048808b011e023404e910721a211bc0b0893087433d4c045808f109622044cf88ad013a0e8486d81bd12a90d0e470886b119e23ac237834282cb0c3401480190dda4f240b28181022e0d0c1d886ed003200a418681650302045c1a1808b005a023407e84f3267e4ca412d86d10b16117ca81458b8b1611bc4bd46d181020f5e34b83af1d4625a21d8c081011e212c41f846f10ae174438d43438122022c04683d70da248240c490d882cb0204045808d02ca06749d041658dda1ecc2e185d1279218ac1868081012200a400c808f011a045c1d88e0906861a5c450883712aa247c4b4846f04b213cc9119211265204ec4a7816520a2474c09694608f67020414485970d2e24fa3bed3a101011bb61868081011600a400c808d023a067437693a08e372144a49859110a91bb637680810122023c38d876b9d5a524c3498081142e1644504471b8dda0c3400c8029023a022c046819d11aa1b4438d80810cb602344c884fb12f6285423789808e37020432d808d0b2e13ec5008a15134a11bc4f146ed81020c34045808d003200a408e819d27421744376869712d11bb6186801900520474045808d033a2354368869727e6250c23789548da30244045808d07ae456a2c5d3c91301100e201882908060e04462440386fa0dfc41b43478d2e231204bc0190056025a1a1c69712850a2634b895a81b713cc38340a5a7920084045802d00520064015811928fe047204bc2e9041d0206040802d012e13dc99f409b942a4cfa04bc097010225bc3b5802d0bc6202c99f4097810202560168454810302047a98095014a025ca7d8935070a0be491888b9142201c404d85d1040a28741298ec104b20b644478289013a26da04dc0a50e35025e05280811ea6025c49a892d1eb624ac2c98920812f0204052809500e2025c4b7809b12c1025e05280c3005608cc0408f53272e025403883e101b6026c48a83c710ba0d0c04b86950ad228941a391e486870204102967e8137030c7a983e1005608cc048808f011a0e2c9bb824f068607fc3d99375287e1df42f6929b01364a5427f83a11159036e06180811ea60f84052802b046602540388a11121e0e2c1e3824f01b607fc4588259141650fc9ba40a5810202941d9c38b28710d0e1a193af11f90d0e3e883c71231036e045808f076502962af80811ea60254038808b011e24d4052891501b616240ee834311721fdc4b783c70806287412c83b387664402201c091011e52e21d9c0390192024404792b91de64ada1a1c08b011e07fc918823b0545077630b86210b0904160ff82e90545036e4b785e30ed502967a98935070a0be411792310b12566c128824f11721724290853505b2079450e94ef04b2381438e4081812a02044b786d1012a020447880710116023c052834305d217149e1886105460f0450285f701b659f450840db911e24d40618655045e178c3d8825107ca36e440180db10b902963688095010223c4038802d00520064047802b1172029432a822f29261624a668a1d0bc6589c1078a25049e0db40ee885d126a041444781170805029604a808111721b440478a110b16174437680a5143a0ecc49a82590be6026a2c5c095010259fa052c0950102284445c86d10a8218a42e885c3143a1bb416c823b0fc2096449a858b01491f8604a8081011e0a243ea845f122e4aba3eac0390b3e4c5c3d7c7d50d790a26294808b011e0a24882871d0aca3812376c095010228442e88a1d0a52170c36888f101861bb449a82590bee17242f685a70ca21f843a894e71cc51b4604a808111e22454038885d06e21b4400c8029022e04e41c690148da3025404088f1122a21741b880290272030c4b7838d27960eec49a83e1078e147e914814723ad0d1e096899c81030d1ca7d80810a3e0eec9e5451f805204e40458019011a045c28f881f04b6117c41d451f80e21fa40a1814d2349020601494fb02720d1c061801907c21ebc08b86d10122))) (q (ReplayFast.packedGroup 6 0x3ae02f800521560354009909719361b8c3b78023213e06dc26e89af047603ac8518449121e0034a21405f8046427c0099097036e001485584dd135e0ce402f833f21464294487823f046e03ac7d4909d007a01ec35e8135298e1dbc2af951281d708fc858845f1f51008e07690a3000a42ac01190b30ada26ac00290ab0026425c06a82c505924284853834501d6326a099c0bd213200c401780870112428409990ac804703b401190a281db243c0099097036e001485584dd135e248407641338b6209ec0ba8fa281db3c34b06844e817b03b405e90b30047008c014899081db428c4d5890f017a42cc076909f0026425c00290ab05ae429c1a2859b026502f6076909f0026425c0d78005215626bc2b6849913560734851890f04460d1405e90a6839b26ac00290ab01da427c0099097058a0b2485090a7039a0d1416090ae8447001485584990026425c0d789af010a03b484f856d044103b601480ed121e088a076c3910026425c0d78085000a42ac4d784b7216603b416990a702660cfc852823f21623ea42b2940e81db02140099097035e26bc03180ed07220fa49a0800521560354017844c896f02140099097035e26bc03180ed07220fa49a080052156035401782d5089b08cc19c89e2872300142cd90aa84c70b4c4d5421d889a42ba099c0052156004c84b8085035e03544d7944309ba42ba076c013000a056c07682d5135503b64f381dd0b0a187c07a4005843a001484f822d135500160099097000a06dc85740058052004c84b80ed068a429c4d7821d0abe00143f580bd85920b3c85190a1121e2462002c0051f5202de00d9328800b004c84b8263016e02f410e855f0026425c4d780d500624cfc26b81332682001484f858112f508760188454826b26bc39090a1010e531a076c01b01da4ca47d440ed81da428c018933f096e135c22a8013212e035485781b7026a4d0410e8263828e426a10ec90f0abe004c84b89af1d423a7c002909f0af6160407890b32132126c9a540ed8026425c06a803113560b1c16482c5213e429c850933f08aa135c2af94a901d74ec4382405f8026175c84b4013935e03540188ea11d3e03ac07680ef213202144d589ed002642cc16582d705a20b5485190a72142427c487839100ca087402f90ab215e13bc8568a0709264f4202fc9ab002642cc16a909f00be0b4485081cd135e248435b405f9356004c85982d5213e0194075909905ae429c16890a10722073416590a3121e27b404289af01aa00c4384944b283e4f54a08826302da12442d0805e843b26ac00990b305aa427c16890a1039a0b2c851890f05ae429c075909901de03b44d78ea11d3e157c2bb90ab0b06087435b40139356004c85182c5058e428484f87470e1223d42af941c91eb1d1c38489ab0026428c163909f058a42840e688f51356004c85182c7213e03ac84c82c9214e0b14850839101da0ed42e4803107063b5c85790b10d0a159c6a4474781d642644d5801321460b2485382c521420e44163909f039a27b44d780d50062507c9ea826302da16842d1805f89fa3e8c856401380be42ac009909f135600c411684eb0705017e009909f00be3ea403080eb213226ac16990a7121e27b404289af09321d1c39789fd07de426a4fec90f2879017e07590991356004c84f82d3214e0b348508391214e426c1f7890f05ba08e484e4013921e42bc24d89ed00ca03ac84c8085135e5044a06874727463a2c855856d00be08840098339089e135c09f49ed81d642640d990ae9303002c8584583836226bc06a8031039a0e4448c941d02da124438484fd215a507c7d185a104c513be1c1898109dd15ee2bd85830c49278e64d90ae935f0abc4d5c0230052031a4d2c5792b71267ea5f812f0769267634586130b6526062d7847e85830b0426e856d1301264616580c68eb31a5428d471183be09ea068c0d128e9113626e844c8baf0cfc11d90a4801701bc01080c723960abc16982c92142427c85181cd00161adc38887591cfe168c2eb90ac931700847ce42239f3a428a007c455080e42a2005c0210ace1b348594009836a018c1a280092822510ca25800f04450026004800b29d5260611193b1295d25ee8598961893642ba16fc2b105bd24ee9d5807a9263051c496c139212d24ae03480c68f6f06ac15a87b68577021c15d941092531b3c7cd4923835a42ba490c5692161166e24b90ae8897166c22542df84fe0b7a2cdd4a10b352466043952a921f034c84d45d780de159c15991cb2142507438887590bae1684a1a40078eda1aec0038f9491eb017c85548f19e7a14521b4c3ef03560da2475c29b26b9239e32883db076e1a342ef94aa91cb2b1c5ad8dff1bde35a47548d2890c32184472837f06f635ba472cc250702314a470c5c505d259ca467d62b1a920f1c67d48b599ea36741e38d42916322c465583d11a1922c61e583c9192d22b6b1583cb07923262454c8a917322ea41e88bc491534edc5d383c7176122964128b9d155922660838252904b20945454897961a3952442c885050609fc85f4885a1720a048df487d9afa2d2c0818c3290e702e456c44ef89de1892437c86f10e62c1c0808b0090e703f407f8b8c90df292c5138103148521ae242922490cf48ac0a9814b236521865658a6306fa2a7242ac3ff1f290aae02d811e812f) (q (ReplayFast.packedGroup 6 0x550c0d14411880e104426a49e394b657d463949af80b24e0a0afc0cb02bd262e1dd83c1258d026e9a7840f0135215622d88549083185442049818c26188430c9594838b044408581c4910b148c2c8888492f7101c21a49618b8a594249dc37512630f1c491492f878a4fa2496c647299a08dca8b4885910a4d52495c3c12ced248e17993e8924322147b649198ca254b418083db2441244607b95c091eb244447a8c5e922329bc79f948718fe31446219335190a13dc634849f2aee18fc222878f0f36138c09694fb1829243e9b484e291eb13e499c48a5ab3e54f244dc5910a4610a4a2f8885a76a1e52426c5230b2615c21b4c0d306d120ee2c98445260d20a638287210759209608184ca8f93040c0c6465d9222197228fc51f20c51ec6041806101924e523bbcd7f02062d323b7c5e91dce16ec2e082128e8f1944767472f855a0a8c1dc930e824b016c09245838b06221485e472b825a0d3216fc12d05bd1c3602d84d326a604720b9c3bb02e6529a383d21d238a051c81b470585a608ca371c161037a0f1c9c58f1f22751b2e237949d0b4902f62df80bc8d8f0bcc3f846bd83de1eec39986a7acca15221b4c3690fe917c679d85148bb706a40e145d781fa040459f45c782f60c7407e8101166916c6291863f0c09166e17785f08b0b1644a784583812622148de8285239d0a06049828121fd15de764933e8a970074017811889df0b4c1f044b7987e126661b84291871113e19586c4889b20a422680ff020629b2226cad301fa3172206c1031df10a9e153868e87eb0f1c1e88d6087df124c8f440e981d248f21f6c5a727720e521ead0e9090a48fa1e6c0e502f10e4602980aa85bf03f41b881552b524ffa16eca0f0cc10b5e5d08ca685a3357c661836f18890b3e20b8fa2859b177c34642c9895612bc38342c58cd23aca160c2e72cb50aee2f080c6856710a42a342218566088431a880b0d2e360215cd4050a95088611082b38cb64dca110c5e30441098e1de81ff1d71088e12c92b2844318cc10fc6971b1d08760e88b6501fa31620e8c0ff02022c5a004c009222643d413f910a839b477c0e691b90296407a0e6c15302923fda0e0c62929ed06d6a8685290f9106be23795cf27e106ae15c8918826b040ca6a84ca826718b47de40ed8b8e156a075c3bf1e55035612c9636817f0ba42fb4095822a50840034023877619b4009c62b0cf1003e2e382012a2d003608d90148017209445283cb07a22a32004c00925560a0c92e4009850a0a0492c400785f65812002c00d000e42ac0378023000a427c15980eb1f52243c03080092162008406382d12142021c06a94111232511c2af8ee9001d00268588009215a02248598007215600340118005213e0acc0758fa9121e01842b3800b214e004c2ed8f0904420f2c393943c8027429c0d5909a8013001c8558f5f0abe001400390ab004642cc00990a7001a427c159890f0e52135c00480948027001c8558981001b001c855806f12c242cc8578493215a4fbc2f28f5e800f166c002909f124203ac7d480230566243c09990b0800b02fc16690a105aa42cc011890f01d63ea48588005213a1b2c16f85a10b461cac85694472a823ba48544005804602fc858800501d63ea416990a705aa42cc487822d046e3d7c85290ab0026117c3978006800b074401180eb1f5202fc16690a105aa42cc15780c300da001485685a3001a3ba4854805d006a101c20690ab0b76117c2b2822d1bc102fe03690b10042031a011d0a3004642c204ac4eb212d017e0378095018d008e0108135004600842b38569216642ac16587ea804703ac7d4805f00d601b403790970046427c855845f01da06bc4868341214a090484e81c9007a01ec35993d327ae1adc05f821c835f017c0758fa900de42ac22f80ed00da427c0358023212e0ce40d7909d048242940a5885281db03ac7d4805f00de42ac22f806d213e01ac01187b101da0ce432a8367048242740d7c21f007a24ea076c05f01da031442640ed81d63ea4036909f00d6008c84b8005214e552c0da892f1262426a02fc0ed21660084075898b213e506406390a100be0b24043941d214e512c4b08e77215d04d67ce909e8267117c35340ed80422642075c0eb2146090c84e823d213e42c4010806901da26448598567297a1c34a4280b3016a091c852909b12560b24853833d07da0f5434290ae81db42c4010892b01d6428c11e909f2162426c15782cb05920b1485990a72142159c0d58961123103ae02790b101d642cc0108069018e0abc48782d921364274076909f047e575c11690a521420a8c1fa80d5010e09fc365889b27f217345df40eda1620abc487909b0ace072435b8cf7289609fc39590a10fea0b3c85340eba162008403480c7121e0b6484d800505aa0b4416b909f2142429c1f7804f213a1b1c16e81c106720d1449640d59246426a05ec52f0ab5017e7d48023819e426a009c3eb2879003603695d721421aec39786b30eee018401080c71f3a0b5416990a32166429c48784951e1250f41e6883a800b0014855859b215e008c84f82630046427c006890f21460b1c4d5400da14e03ac00290ab01aa004c84b805f19361b8c3b793ed0046427c0db84dd017a42640788063135e00bca2182bb001a428422782cd0abe04cc11990b306ca3d24328868513bd) (ReplayFast.packedGroup 6 0x3dc5c686650e6e1efc5ac8b5f1696163c64282910d2a282c5c44c8587822d7c1de8b1f07722ce407b826b171a199439b87bf16b219dc6428b83137a46bc5be4c858cee5052634c9bd0a464e9a439c47d141116e6252936f27e2144c5c494871f3e2e0a182c305190909ae1e08b5f18d209ac27e932f0b721ee45048b8316b2163c64345b98782028c5ba826b094a31a41de8b1f07722ce417787e50b72148429a86a90c7e2e0a2dcc3c104d613f49978c69077a2c7c1dc8b3905de2d2c33b85b904aa0e541e48873171109ae1dc83c116722d2c1358305878e3234597426b877a0f045bc8b8d147e12b458f83b916720bbc5a580a316ea32141358b2f27d21cfc3a4952317a509ae1e08b5f16f212b45ac87b918d2163c6438b83077219d433886550c4a09ac1828a7484d70f045af8b79095a2d643dc8c690b1e321c5c1822f1116223c33a86710812300400d826a990f26f4b258b7c8b1f14bc29a8b7d137a2e0a135c0a307822de4256872908120ef45c68b1f07722ce41778731062a07943dc8b5918d22d7c445888f04d610bc5be89bd170619542c785e9297526f62c98523254509ae1e083bd190e09ac4de4c8d878a0f24a368b88990b1f946464c7faa461452634c3c1077a2c7c1dc8b3905de2d2c0518b75170a31a463f8b2f06de0f1c6428b7905de28fc9f4873f0e92323628a815b039d321632184a50d8e1cfc9f48a3e98ff0f045c283b918fe00c4257840914ea321263fc3c1170a31fc642cb7929760f045af8c6908de0ef45c680a316ea129464285a50b923b32642c3bd07822c7c1dc8b3905de028c5ba87db0e6a1f8c18a863f03ca56345c14c7f899a3852634c5250a522df40078b8284d709ac0f145eb87be17aa62fc5930f821dd498d4c5d82c2199439887390fca1be428a83f3271531469b086648dcf0ba410088470dce17da621cc2b1622058460d4b9d8c821d82373c3c10cee08048d7944f0dcd2c36a7a866494d31dac6934a2d8e96109cabf4a21967603f454d48738cee177c3add32f0b651d5e10082e92ae217dca2788470dcf3c0439746e18d2a1a5c51046db81160a8a360cee1054517c605c887316de03f463145c789e6046a2d4c6210c3e04dc07a457b8dc22c341bd8a9685570954a494221878252ea10ed353055504d610e8acf020629a2051c2210d2a088427984f70af60ef41dc8757145a2e7408186971886193c345868f078a028c5748a9726fe05842f840a382061a5c2bd84d707720dec0de80a31bae34f409a8665084e1cc439c87331cb21f9437c875b1cc6064c1fd825501260b64a0140a3837a0dec2e481030d2e0f041dc827d0d064dfc3ca87990fba1d7437386fb0e760fec0ac81550f92064c2e38f2305b252bc04981e50db60a8c2ef86c104aa352c2d480a298872bfc6a78ea91cc92e765ce869715ad2e761bd81bd01fa1a5c6968f451c5128b65168e5e961b1b8460f4a2d945a1a5c60f4a2d8d2e31cc7548a708eaf088427b83c1077a1d5c34b8b1e8eaf0ef427b83c1171a0884279857b07721d5c34b8b6c8eaf1d5c478c69716f11d5e3ab869716711d5e341869718411a0ea6a937e844313cc27b857b07820ef41dc827d0d0608845a18b8d167e2ccc58887571459088627984f704424d246158c271836297c327868b09420584015878f0bbe4dbc47a850708de3092110c4f309ee2c341108d751dee2a7c683864f0d1e0dfc07e8161078a23c2110c4f702062e746ab8d0b15464dcc110837f290e19946c7873b0b2a52b25cec10309e613dc9bf878f0f321e5c3f2873b100e310c68a8d03151a0dfca43946b0cc216545ce4c4385de0584332839704de0f1475b4b0d89e613dc6c98d7d184236a499b937f0c9e1a3c0b0878f078a54a2341c3c1077a09f433d8b0d1dee4d249b986930206128499b937f02c21e3c9b787e50a061a0c28a4b0d8cf652ea2bdc3c1077a0ee413e84f71636310ca5d857b09e6285458d8ef726922c3468a8d61026a108c6b84b0d96364d2477b8ed90d264cdc6af8b0d026a195c20d842728d254f46cd457b86da285476c84b30af5310e1e083b9142a3b6427b84b3077a310c1b6857b8986195c7a594690fa215ea621c697077213cc50a815b07822c6c27b83bd18424d24a5d86951a9e2bfc33281bd26c13086621965f01fe03f46304b0d82360f8c1c68b0d23063084621cad7147e040c5384c219db22da260ad365184115ee33a86710af52f4e1e3913a978345c4ac191ba974f1f449b18176973b343c6bc91c1168d2e36a5b8b8d163e0e045884b8da96e0dfc1bd8b4a970f19dcaf4855a963712cc33a880b166a2c6a2bdc57b06cd2da68c192290282475a5add14309a92cd6a51850a86374f3c18d4b1b896628543e893e6960f51a445aced9142922c645888b49603177c4054abf86fa0dfc55241d98c42185c30e862303be076253ac1770a2129be078817c94bb129428984de94b718dc3188ce694871294289936c82bf069c0af476f8a6a1dba4c0c0872c8500962a080248c17182c4c04a278a6a592250bc6692c29283e01c93168a6f194c29b4a0b8b7a57324f3c65b13cd16fe2df8eb0941316f4b1a4a07a6a62e1a500c3bf19dd27f61828dea93f316f467f4131828204c21adc63b06b527d600d89f493db18b471349178cd64d1a201c403122d279e31889f88347)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc6c5b54bc78c2e188417e82cd0f02282a5ceceb709f52d3e01580ff1ec52c7e6f386971ab9252e4a58b58960b3114513c697184525ae4b58d24933305840158f3b2275261e29293ba92e70bcc1ca83ed0e9617243f1880b1c0922161178a2687270e4c4428daf1a2e36ac6d88d51041236d429284a10c4e199c5848eeb290e17241e28db312e62616a7d8cb492e70bcc320860507da1d4412c8bd3178e04a40b08b4e910b0e4c4428dbd1b7e08246e18d1912e6129427b8dba92e725cca438dc092e71494237897329f632da4b9c2f30c821f8c3ed957c910b0e4c3c58209110a26144b994871ba925ce1048885130a25cc24f84f71b9125ce214897329f632ea4c2c42912ca2614a438de0930b12844b994fb198125ce29182f31739221668e89651a451e2e5848003130a34fa1c9c3931aa21a5c6db43938726375c34b8d5687272214428897312fe521c25084290726357c6ae8b1f1ab50e4e34b8de71bc61e2c4058dd10c7e149423784a1085234dca2f87610f2a0e4c94c478b88de10a42e488d10fbe1e2c243498388de3cca4bfcdc512fb1a5c6a94973921a257423e8033082e282c21b82e904e525762de85df1339221668f8d191a3a3494214897d1a4625cc21488850b22346c327895c92fb34642ef880b1a3622144b9d4871a4125ae34b8d0292cb11bc21488150f2a1f74abd88d092bb11bc21495751e6512f601784bc8edf4c14513934f0edd16ee29a85e90b752546985930909fe48624a5c697167524f66e288ab1bb9248600184b92bc600d22d7c61f0c26142c2d7868a873f177c2de869114161a2c1cf86072ce914f6001853c923710a46a94913800607dcaf9853b19ed24362de95d0921313ec3278a151dba51a2482c645054d23fe001810f19a523e647c8abd06ea330a47cc377070229e2463cd45188922f67fc8153237521660a58149204120061ff880090a701a419a40eb822601a4075484181fe09aa41cc4270a4624822a1c7bd0de901be08984d480d3188c26a400380d20db4001806f2abe150ca7d838b11fe555c17684f912fa2fec27b897e9067067c9a8819c90570f0415242b38f7e0aca370c1ad03850cfe0808f22818b044c1df806d89aa188c1984069906601a4721883300d20314419806900da534432886e0818b03141bb838110550316489837510b101be34b883280db20cc0349433106601a41bd837d10b101ae47c926280d33dbc062937707ce20cc037806d00d6214c0018839067e2104034845f10e7585c8f2406980da01ac034903906823fba19fc00300de01b4035806910e60cfc19e8fe708be472241cc833018a4ddc1f38853000620e44848f5b2b7e22f2429c83926ee01bc03688ff1332260c1e58b051082261cb18836f1eb6231a41cd37700de01b442988ff13320f2c42093750c8e261cb1883751071214e00193750c8e1924482890d06ea214a482c00300de01ac0348593123621cc482844523ee422c0a5882a923701bc42092f9088a241247cc56d24cd23062e2813290e70f14036806b2ca60cfc19e91cc908301b4035965310e64a5a419c96b2bf620cc47c8e07018a01b4035836706c20c041f2868b00da01ac70388f906ce0c0448d80c506c20f94a6888c1078a0bac420896b12e62574319893d0b2a01bc2e485df12ca13c4294894b088a15c4a4b87c7094a1d2463f895092e725aca6e897291f325ac47c895d0c9a25ca47cd5fb12d6383c4a58657106723e41bc88329c1f25ac707865112e71a4c4b94e0f927a11144b5859500de01b447c929f2bf625ac49e84450b2a01bc035834123ed25ae70380c500de01b4035896b2bf624f427b894b1c1e1914323864b07ce257447c84452c2e479419e91c89c1f381c9ba896a9c0f0db4afd4e058c8637426ffd30125fa168c95d4df185de1ccc0bd87f103ca148492b4c4da47e48640c19198896f12dc62d84231899105620a872884ff09fc8754def8d26374a6f5c083011243626a4cb8916f2144c5ba4d439ea60f9269bc46f17ed296e31a8a5a97eb03fc3af4767a5fe13523b1d55317e910ae3b38763085534a669491f3092647d2694c497092247e2693c5c50bed33fe2528d7499ef19ac31284b9897612e401a4cef89a6046a673c6cb1937366c578837b18f5315e62b9092992f325c83181451fa5325e0a1814b2305283e8a391d702a23fba03dc07b141e00ec0024c8d84264e7c1b147d182ea12ec07a43a7874e1f42643cdb31be2109c7034c85a70e198258fc5911c1d2afe01389a8911706b40db91ba90e70d048f546e7a5da576c94546cb957e59b453545b98076033c0a680768b1f0ef40ff833688c7033c06490e2860b0e147c642918c4612bc25895f301d509ae2148b190565088625281610d9502fe33b80be81db0f040768b5e84174d54ae5846281db0f040768b7d03f719dc37340ed8782028c5ba81fb170618fc0768b6d093e0ef458f83b916720bbc6348b5883f7521c11040ed877a0f0458f83b916720bbc445888f01462dd433b8b5f04d62d6414884d5093a187c25684af171a0c144398b830c7e31a45be80ed041607ec97f430596be2de45ac8b75170a16e423787310f060c540f2855b16fa1094243429187822d7c1de8b1f07722ce41778b4b01462dd407b8b8d0cca1cc41488b850b720c145bc4291877a0f0458f83b91672) (ReplayFast.packedGroup 6 0x2024498866085bb0254ab1874305660b746af8c451a4a06f407e8e0718a10b7604a956310a20acc27987430d2e35546818c230c6a03f44988b0c812b214415984f30e8618ac33388c105ba0edc00982c5012a357c6db9621037a0e6c256850d02b626a40c7846916f61bda1cdcde71b6e37441db8dd7094a11bc22c815b2a5a0e6c0968cc288b31e8c283439b85f60edca53813f00663e8c8db4095830202541c08458812b13cc33388c10302348431583b7058a1a5c6a8809d073612b42868095290e51bcb0980a91ab626cc2c890ca873735746ab8d511aaa141423786350b2219843ff878509150b763a1818110a20acc279862b0cce0b746af8bcf1a4a3744703839b11f219441d2893f1bce375c252894a87370acc3a18d251c0e13cc6e88bcf030218ac333860505c212b4286839b290e330c32884ba8c0b0acc3a18d251c0e13cc6e88bcf1bae12943028de71297205c6db4605856613cc6e88dd7094a34946af83a50ede19446f18bab19850b76428874303020acc279862b0cce348416e83791c2a0e043288d551a060e94302893f895a1434a4384ba8c0b35746ab8161094a24fa16ec2b309e6214469086971aaa340c31a860505c23574a4389a90a4a09646ad84690b220b742d54605856613cc3a188510d2e355431a8d031a42355c0b084a50c0a357449fc8171aa124c62c88504902f52749f14605856613cc6aa8d57094a340c2ef85bd074a1dbc30986511ab616d4650852304aa0bcc78786048e8724fc5e9894b056613cc31588510cce04a47078d3712d6205c5828d212b3a07bc398873d1262248c6af83c50e8639525e9c93f12960acc33388c11c1e18ac08983bf1a3a21440cf815b1a6e2f4a707c37906ea357a5e9c2b309e6205c4b588511a420e6e5e982f31aba149412c93bb073617243a587410d220f14491493f9c1e252c159862b10a224fc3338d36927f24fc42882b30c56199c0948651074a390c3a1896b1c4e558c6908b0503de05ec39b84711caa357c6f383f129dd395617786970b0a356a721c3c51c4f25acab18d21160a0bbc0f7817b0e621f941ca8259163d385647c8ca09c1f252c15980a51a4624fe49f8ca09c0f056c0b081cf1bad301e603837f14f138163dc87d72b6524fe34b8cc2895712ac6d7445986da24fc3158a9b08b20de41db82fb03ae44a46508059021a19441ed891904c6244ca554db59b6a301c1ba8a60918f450c49442d1918e0b4240bc8171ba1372602b829c9b87044c1824dbf822644a26dec1ef0b3536d61b7837b14f12f4e1e38bd32406248a463c8c719420dcc61148c786fa231a65bccb7188936c636a824e8aef0c2c2bb42c98c3e0b2265bc1ef179d25fe18981a48ecf2c1c7ab43938a960cd2159c7670c4e0acc6a98dbf0726199c69b8b512b3230e4a7d8cb709ee2ac46dd82df837a0b7a3b3c2b312fd000e00187668ed3000c3b444b9800612e23b1c0030ec526be00189ae8523000c14841c5800607124f2c00313c903a600180e89b5f000cafc42bb80060aea6d5c00327dd24a600189289a8b000caf0499180062642366c0030d9930060018c009383000c4e04d3f80063cba500c003140132f6001906e993b000c64e4beb80062faa63fc0032be530fe00194189797000c8e54b5580064b424c4c003131126160018d3e818f000c0634035800600d23c5c00325fd0e962ef868a85670acc27b83a51536199c1c98d590566189c69b8b3b01fe35542188d510852566408d948728de115c61f43a5856613dc5aa8bcb07260acc3c5811b074a10c463f8aaf186e36b41bd8bfb05da261263fc42929f62c1c26587990e76521c22b8c3f18763c8c65c4c3f827e464c8cb84dd22912f2e5aa839305661e2c27b8b53162628bc1bd8bfb05da53ec5924b55ab320aca1d2c39305661e2cacc83a52b3230fc3c58b55156e0dec0de84f71b9636c47bd8bfb0f320bac17686fb197a02040c683db23e22f2a3c5c6270cce34dc3c5483f80063cb2159c393107e35646af82b316762a6c6a8842901fe132c3ca87bf290e356c2c894ec856724fc63f8c231a8a355c2508d511abe2a6ca438b6b1ab61e542918591056534de1dd8129058a009241fcd37107e046c34b8c212ac60e4c218893d230a13ec1c68b9d87b63ada41fcd37107e0e4c1dd86ad290e351434b8abd188a378c6eb893d0202148c25084c90f1e547466183db173935160018f311e5934de41f839318fe1a5c55e8db7127a2d6407f84fb1016521ca3785c90bbe24246f38dd708de12844688d1fa42e132263fc62d0cce04a468e8024974f532c1bd9532960f040c07f8a60933714ecac3497388522aba482d61306c90e4e4828392897705dc25d8ba68a1f14344cd850e8c0f127c31f85230ec10e4e4bf86070726521c27d889b8c9e2c1a303cd1f18fe0e4c33393f3290e2144303812912e6226c691c0030ca23cb24b9c00327e63cba303c00327e6181c796489b9a4225cc6a88d5f1aaa226c6ad49738d2e37446618de7093e0f1c4b9480d901a3ada690cbb30d2e2f3a68fc2e10725347631683bf05890b862ef868b0b5e0b8430a865114163e242864d19a346453a68bc359027d03ce079850e99ef07947a04cd3893a180ca48850c92e7149412c8972917722ecab64c7f92d62416a7d89049757148c179864117562f4a18dc4a10202)) (q (ReplayFast.packedGroup 6 0x7fc17487211f3e0ab21cdc6830b2a097420680db004239542e1840b040a522492b8905000e13cc75086930d2e32b45a38d9f1dae343cb238d85166a0bcc1cd8d8e8e8718d431b8ce08d07165412e840d1caa170c10293310d864b7c02d8ea10d2e35e45a38bbf154e0b6e04e8f8885a30ddc1bc8aa684bb097458f8a2684bb2c7c16d8e95163e196c06d82db0d061d0c00b82d10c56170c704840b081a13cc1c683830d2e2ecc6ae8d5b1a065224160825904f208cc12e476b881a0acc3b542db85b61d5c3a1cb1f11f10b6e58f86971aba2c7c34b874305b62eca3a1c697163e2cea16dc97d0e861a0c58f8b250d2e170c5d580a906e6102c06d865b013a2d5c7d1838d05b6355a5abc0210b862eaca44840b006a3e6c1e1963e964b1a5c58f8d508e872c7c341897d0b86102c06d865b004233045cd8b25196a058ca44809d015200d43a18a7901fa001407281cf19763e8c237838d223125f64be8591163e3eca4becb1f081a2d5c5e68db3013a036c6f08ddf197e1a4c34b897d1bc9377e1598e06963f103458f85951f752c7e2cb86830c56103432d8b1f1c3e17141e08fb92cea377a70fc683163e18ac06d865b1caa170c2058bab1c12068c1c685c30b2a1034010948904f200d470f8fa30d2e367c6b59647285a363a750c6971ad52c7e58f87571ca92c7e2068e551f6e165458f86971b3d2c7e2068b1f0d2e2d1a58fc40d0d2e4cac6b5897d013a2efa4bec6830b8618acb3a8bab06e602a420680db0cb60f0c1c682dd004e3ab488c468392fa1a0c58f8e958782196c7dc88f8963f25f434188f90eaf17143ab4abf9de60a924bec683081a196c4be83c11f7239524bec5c50eae3aa2341cabf144e2afc341866d081a25f41dd8025284a3ec24becabf12fa103455f8e950cb63f0c1b9869716762c7c42896070a521cc4a8e849f1d4235527d9c40d1f630acc6ef4abf8b2a10347dd85950b2e1a0c336840d1f620eeca128abe9f633ecc2ca8fb09f67165420680db1f660dcc1768697168e040ca9c84231ad5321e2118c868d073ed45138fc901b6196c7da82d112fa196c06d88f9002e3ef417686971a061a0c0808a9a8d0754e4341841b1aae53e459ac61316693f267da88f9078654dc4284fc381b63ef634b8ca09f6b3ed42ca840d1f771a5c6174fb59f6a16547d882ed06e6165420686971ad6108ca9c8101154d39562cb840d1ca93ee6a9b80169f6b16542068fb49f6f16547dac0db1f671a5c6564fb1881a1a5c6bc4fad858208ca0fec1fd0f151036206948710a13eae1d3868e9f533cc41c6872f0452092a255c62b09553e7e189824c9e630e341898252881b103479885c32a7a55cc2798f850bca3e7601080c69f3705d40e74f9986ee0de45524f31a90e3cc27cac69718593e2607f800497a7046c002440d8cb6521c77b8bd32c06103232fc6951ba5103632d8bd3290e005cab981e52a7a106c32f9349081a52ea3bbc77726913e162fb82351e0e16227b1c22d0ec93cc62cb8e8a982349bc60883771859036e79880da9b73584c6dc4b358c3e2cd434541c1878207027abd48104993d2e31a86331e7f1a5c6c24f3b815a5902798c0211a453cbe32d84fa81cf039c08c4f2d80aa01640d24f2b8a5a5334203952e9e3f0f7c2f394b49e1f081475c4f09840e07e401a40b9817235fa773c3bf0cf1301e34b80b122192eae00d842f180e3bc206dcbab1e12170c2058ee70a5a036a603c40b0c5200842aa861f0c32184c6034f0d86aa3afa784cbab114a3b9a118c6550bca08c42c3411781c6045c02c8ef09de718341544ef1804215742ab842f13813ba63148021138224a4a7c4ee78d261a5c76bcda30b2a3582759c6511cda04bc1b54eb1a6be039a756c46f1b1d2eae5d58bd305663aa62cb8e549d43008469f4c3185d204a42e283c10cd219aca1b8c309d3f19b469b4e958d2e356a745c6971de139fe51c8ac7013a294273bcac90ebe2bd272fc6931b45395634b8d970b2a3562721c5c92969389e2ef8ecc97b74d7c5ed4e1593ca093206ec2e901b9383e91b854c9bbf1a4c6ef476b9c1e1daa6efcddf0b2a39a2707c5910b2e381e3498de49b5f00cc1394d259e9a53cc0e74d21895a330e53a80e50a2132de315866b095a1892628c6770bed2c161ec80c68fdb584c3f6499f85f20d6409d80e30661241608a8b0491af0c0446b8905133d2eae34b8baa980f26bc26a4bd38d2e521c5d5c69317552b5656a813b06c12eae6b085971b392dee072817c960b043401a436b86020f6c1b5961302760ed401794c2957f1a5c6cb4a6986020eeca9683db2c260daa4fec9fd1d9d041624f810302091d0e3a18c06896b12d46d7496b81ca04624a5c4a12bbe199249fc2b311f22632428c69310a124c69d6866091f31a4c15988518d2e35823b5c6931bbd0fd63b583f5194100f601e883c87eb1dac1fa8d028ed729a41e3876b1989205e17982590735077e0ef82789013450c00142b3856613e404a47a78c5634da3d1c7a726411d0e1bc837314c11816a8e91108a0b09647c244bb82c2129440b448b85da16121cdc46f094a05849b88506812b025455e80950d2e2a6a16ec2e1157d025615984f30e8618ac42880952ac60b74a8a839b1abe2f3c65b8c45037a03f418e87390df2587c0c9439b8d2e35545d98c230c6a07bc07e831d0e76) (q (ReplayFast.packedGroup 6 0x54797415785da571207cc5c3266103ae0ab84c681c3170c032d545140101263168ee6802b097432d82950e861a5c00a9357195e25146cf8aa91b0e0de433088050ffa1f2c39e879b1aba111429584e3078a17fca178570802b1a5c14a825d002a0db40d180650a0a16bc02480eb195501266568ca71942111453b874304ba012420d809f28e61f043ba846502a2052c269813f229501260d1836d04ba03145d880490f8e1eec070947280932e6407c8ca7194211142948a7706da15d42b885cf01c20124a3987710f82119437c815102a6064a07cc09d1945038665084251945012647d88f70f764fdca39842103ca01240f4917d03ae1c24645869d095203e4093815d05ee0382032c1a306da1a4c34b874306f20b44556806501d708146d940658a521a5c1bc8aa103460db47cc88f9088a019420d94730f721f943e28575067a0cecab084a51546334c2699129151901961bc80eb00ca1f1a075c379154211142948575068201943ce84e3093a129426a8aa31d2626a43948e0723d901963dd83ab1539005634b82950e86097432d8661100a1dcc00a8065195a329c2e1840b0706328498d844508364b94998838c80cb005412e82950e86198440287730d2e170ca448065083606e407582050d064b7c92b861900260edc13c822303924c6c6b58bbf168e591c04e910a83932ee46b28b4103923422111cbb31aa22cec68181c9813a096488541b984ba0a5400a80650e8619843ff87330cb61a5c3fe85c308160e0ca44862b071a4b947b984d3002646340fd81b9044611142448c2f154e0724a674223977217347048d0904f2088a0dcc65b071a1a5c4288c230582533c1198dea80cb1d0c34b86610b864cc43ff87330cb60e34ab894f903ca182c8bc92e5184630bc2228c28802b097414a87430cc21ffc3dd8697002a32ac65083ab1945005612e82950e8623e400a86610ffa1e6c39e88050f961a5c7458aa51b06365c22285290ae25294295401584ba0a543a186610ffa1e6c39e88050f961ffc3ec87bb0d261a5c9fb9473075610840248d6b1db614946b28447088a15d40328217153a04b429584e309ca12a425281b9002a146a037c29100dd17365508c290eee2d02223c5290b9a111c2b84deb83ca36c26d9d2570b86058c2998fad27bd03ae10280ea97d7199c4b04bb18cb62c94b194a5d888a4b0a2d7c5c503fe0ba41de82ad0c56004ca8a967507c6501c03f439f8b5e0e7a3dbc63b14b9076630781d881d72fac07547798c2e36ca075c0a501d51dde1b89400852302941484581810a37aa16cc779282506d62e581b485030b64140452781a61eda1bec37d28f90a5614a94870a090a5614a899f0346097434b954d0cc21ffc3bb87330cb60e347b98e95299e0794ab9899f0346097434b954d0cc21ffc399865b1d2a0bb418b94cf0ffa1cf4349862b052a157c2c085271a6e1af4a438bb08eef267c32d838d034609747b989608a4f25645528d830393011439e82ed2c160722210c4210a4e151a3b5c6930eed0a56797899f052a196c1c681a304ba1dacab981632a7a170c0548f852236178c510c693180d1dae2c0899f052a068c12e8ea10d2e553433087ff0e66288418e831705da1daa510c69714423aa4a438e8a9d531eec35e83ab17693a864cf865b1d2b521c9a445818cb6521c9ab429584fa18ac4cf865b071a068c12e85c505d217dc7b992c90cf23ea414a923325d6013c3b292b301a606b48368581010e0ac4030945525c9395634b8c249c3f0ee48774e07884a2a725f5c0a517d537b62e280129bcb0e441564de1a5f241e422e92f49bbf11fc6904db38c463eac286443980b610e252dc427084a2b024cfd60314b60be432a8385045e0d8c1b39465290e030c4cf84b187ca4f1c7b144af8c4612c42578c7f0665296e52d948704ba350e32d86970d263bdc7458505155a35c431b83791175296e279948714b533fe1bc932294b7296c12e865b11f21a5c3498e8b26ae1414556852506f219843ff87bb254635c25eec3bf17b9030e0618d42933f0edc0eb899f17db0be432a8385045e0d9c316813707a631fa5d8cbc51762296449d8bec8d6f0f44491452b825a4a849f4420d99fe35ca0fecd831ef635da0e4c0fb0e7a04b49f4834d03920afc35b87090d3a14ac25386a881d7044c07584d5041a07f214dc29b015908a6114878a9ab7056c0c7422984d208a26abc2d5054608cc00e93509a4f0ba46934d0f946e11bc51e4cc18b2222b265dc2e90b8a0ef4470872103fe3d5a0fac01d03ea5592132c265018d32d62e280211312233e4c285f6915b22b44674b9b88de4a6a44cc3cd26b11f4644c82508703036c5cd87d1291616441c08caa8e8718cc3a14bcd804208145004b9b8fa216447cc47d181b60b44a45838119590df61be837306ee30ba1beccad06fa304a184c3090fa10e9e1d3812106612d5e6598d8b1a2a248c55648ff9bda2f12087c10f040607dc47f422984525312459c4b302e222ca087c3bf1d820cdc0878c9c91ff0efc47f8c9d06612c961bc838116452c7e1f3897d85f60edc0eb8edf07590e4e17e83928ed72e640f78caa8a0b1a5c1cdc6931965097612e839b0b8621441608f9c881b0bcc282439b8ed60976206825d12fa00841cd8e55144f170c1028a0124ae1884aa2497d81b61a0e1de85c511c2) (ReplayFast.packedGroup 6 0x316062841910b2043c01092f48da314ec4fc42d78da20b5c1e88ba11a1139fea7185889cef368434a8e729c7b16542cb8e2c91db214447649f58d2623b242cc85913ea38c2703c5970b26216488e8e1117fa02745c14dc5802a2c726d9c6951cdd32466ed8b77a9761a545e1809d1add1c6e38d8b7707920f2c648415d84a605741274cc18c2627e256ec85919da4c7473849f58846109c7054859884a109c6fa478b9172096449a448393ea04f20b5c61f02d61e2a19bc8b11982225a128c2e90b8a520a01acb4f006a0bec0eb81f7246218b41628b1f05ce01b61288f63105100d61f18035003200a46e2806d023100d69d4803482a7109c344403582a60cc430b937502a60cc417f833703ee080c01a806d09f604e419886170c460cdc1f183470016120c53790f321a62162241ce7d081e13c20a9c06d09063d6c2ff8483076613dc7498f5b01ee01b41f1862d26ea185c19781e5040643cc08c80310706054c1f18db31bc2052c1628ad315da39fc56e8445223d2b4e2c98e7715a5120e1f184831c5200547034e298c5a0b12036c5af00d9147e28f8b5e9c43005425d406d89e613e4710833100da0bfc96f813d02ee0f8c1a3800b21a652ea710c4f909e618b4162801507c63a4c703c897029637aeb388aaa99a7115c6694dc5a72e022c04683470016434c40f4db3801635b45d8451f9a56333c70186e31add054e1fa83a10297147c0a5815302923fba0a5d1b10296405a6b6c8ad0b2622c26aed4930a6a28242ee94569a072bc47cc8a8293f316f44fc85b299b700c423dc47b14e92db60bc8f60964b2c945978375169512ee57d8a3f15c62ba454b8af1159612ec52b475596da34b45f18df51c521d5404e81612169334ea1b8418993b11ec6904c479cca340471e8b891332353a5e7c8d129ca16925e0c16b0ec52ece17982590b960fb25d8c7c520da48cc0a391e0969f013c994804d066d12d625a810e92d33a744b4486790ce1f14836475f95622adc3af8aae967750d4a498f5e96274c649a64b07813a2d3a513c4d327250b6e5ac8db71b8a2af416d8bce94032f040a68147229d272e335952492d319a429a8968928b096ca82845d21aa00144a2818522ad25a689b84b5006925168b4845d22d5246e91f95312105242613b81e291fb270492b48f7ab063fe22c1c12d0b0523766fd8e170a26380a45ed45d18051dae64e876a913322642b3856925cd2266942856525191ba6374903d0aca4112433c86708ba11843e292e48fdb345c3f645b58b6a16dc048853c90b3598c51f46e98ace1ba23e2c85911791dd6018801f02311dce88191270b4644b23b5c90506611d9e0968cf28eab38840968cda8e13109c58c947a8da709645f1469d884e56447b645ff80b604960928031023117f6a3780f381e611fc287803102ed175e5a281611b19173e31986351b0917361598c468a570b5434643eb87d653ba04bc5c5011e022c04b82a889cb109448d420d91ba08321cdc5252ac1086e222821a86ef0c542fe8660868343f42eb8a9e852b04f41a3410b8222042c4e041e98cd62302058c6971955005634b80b1002a23f469f839a81631a5c0584157840a495c29885c326623e9c00340b182ae097431b80b103d219843ff869b15520d045a482951af603fc265841b06ee03e46cc4377884e35721a0c157016225a400a84f31af6289c12e863703d2366445d8d6c82af097431b80b103d219843ff8733002a1a5c47a81e91552055c2798d7a84473ac408c40b18d2e0d041bb8223040a55c492b899f0d0618dc14a85310b86522400a825d0d2613946bf910d155a02c407f92df000a016c7c144e58836202c75b85c90e0a13943ff866106da36c2272c5210d361f642d28b35088e132c40a8b4301fe2a8a223cd6308de35d21bbc69704ba18dc0d186610ffe1ccc111865b06ee55cc0f294cf1d290dde32d838d034609741118341002a0ddc279811b0ed646321bbc5c30cb60e340d186370cc220143e5864f058213cc08d918d11aa1134294880b1e8617242b8843d1d5613c21a0c65b002a088c2e186291c12203400b42f79a0e09645db422386823a2c111837706820bdc4cf825d0c6e3e6433087ff0d361a5c25f865b154a2d1401589091b190bde12e86371f3219843ff873305ed0d06111801504ba1a5c31b83410b9a0de645d82d0868318dc1a083791016172415984271c1a3ccc25084691cfa2a8a1bbc015088e14ac74580150446111c29584e506ee17361bc962c8a57199c28dc80b0bde0122223c2230346111c74584e584ba18dc33087ff0f761b4c47c444784ba18dc0d186610ffe1ccc111844705ef1a5c17b444784ba18dc1a0c6610ffe1eec36982b2867b35642118d6885ef2a940ab8c2c85a31a4c6b84223802a088c14a82f70d2e18dc12e865b1aee2edc54f83790cc21ffc3dd87d927ee079477b880b0b9256cc468825504b211a46838e7d076e0bec0128007268a1d54168433b8cce230217bc223133e1a0a168c64f0c5a0bec44c42238c6e09740d186610ffe1ccc11182950d2e35dc5db959d184d0a56279801484471a5c11142918ff2117483642238346097431b86610ffe1ccc3dd822303ca4fdca678c2c8447005432d80a305d2171479882ac83d30ddc4e540eb81d6138a0e4cb070ece2c4a0dcc2b31b8d05761638232802b)))) (q (q (ReplayFast.packedGroup 6 0x39e6238afe81c30384073862d0cda04a2073c0e103fe001c1db85c505d23792070c2fb1ea6039c0f0820501c1078607382690c5a19b401a838b1a6e3712073c0e705f60edc7a98035045a078410285c3291215e20f0c035045a039c1db82fb12e63d4c336838b0c5a09a40f081e5065607dc10187ef21e6056c11284f3000619644634225802a0b6c42c84fb044a39f42348ef7297639dc500857f1cf6164c1c08aca8aff382c4668af0844b005450741e181ce0bec1db8f530cda00d41c585790726089412684f305ce196487781e12aa1089639082248af320a470a4269876e38a2116c2450ff2001a114c3cd294d055e1e6934481cf19b431680e70252261c07380350716580c00a80251639039e4c382fb1ea619b43168157045a07fc17485c504d21cbc003831300a609342bf89a50af208a4073422d876e0bec0ab85e521de261c3368edf04ea0e4c2f7801282af349c4c382fb076e3d4c336822d0b12055c00985c31ec226a45b683cd005e006e00d880882af00d41c584fb006a0e2c4c3801502ae0bec1db822d0b1218b4329861b1cfa187c9ac815b079a2db4003801b015a079416d8859141f3bdc9ab93730d1244cc2378e0a94032ffc52b8bf916162fd45ec45898b1250d44c3c5350bba28242de80350fd22862171cde71b6e11bc6eb426984d207fc00382fb076e387c9a282e3054606541c8497f8d2a3682112c22521dd25ce76e8f608d83091c36048f7802a36946588bc301aa344a116c22d025e43ba455c14720e11b4e8c79071029a48d2324ce5715fe04b46804381940223dc7ee43218ebe37820ecd35b18a105462c994ec82973d7c22a80330da102a610292570c420cca01ac14b01521b5401a84312ad208140ae403589f2052c01a8677015205440b386d51a720574316867122860c8449484f30cb10546102816303b1053e31689290665052e07c814b015200d41db814f26ea192430a861709aa0ccc22b8381009e0f8c369875f11564b348c7907102a20e82455c4c7027e283a3afc75f20e2117c977475f88c2116c83946d3a5ea464496a8de120f20544263cab112e62ada1c0c6d307e9053e01a83b7077e0ef4054814b098e24fc45583e30702505c3af814f1167216471e8595190d1d7e49f88ab07c61d7c97a4381927e22ac1f188b3015e381c1c092cd231e41c40a88d0287032164230838120c522ce49f88ab07c61d7c057814e8ebf24fc6a18858829f4474966918f246a053c3af48ab9ada1c6c45884270999131e0a58035076e0f8c1df816b098e0054046808b112e434c4474623a7fa4aea2ffc4d30bfd13364568897001622c4a76955d19fe14120ecd489265205720a5c7f9006a0cb41df814b0a9602a40ae414b806a0cb405486710c5a045427c84f30cb24f7c994815d099e076a054c0350cee02a40a581d9040a10c20ecd5170861052e01a83b7077e0ef41d98d5d0152005444b83e301f224fc0a584cd282e013c00a889707c621648c792cd0666076477b88ab01fe2c92266c0f9076621646f59071259a05448c7414b81f20ef41db8d5d07660efc196854b04f2534c42c92b51c5e324c6ed40a9806a0ecc1db83bd1aba005444b83e30152134c36a84f3077a0edc1d983bf0ce219dc0a583211f0a13cc31684cd1e0e269473f414b89e63574a8b806d0666188c17f813d14ea283c71040a9806a0ecc1db83bd1aba005444b83e301f213cc49f80a9098e01a40168021267e013c6f040a9876e0ecc07c893f09e60ef46ae8015077e0cb408a8e9327be4ca40548213029622ae52b8af115961094717414596d205140a78149228d05168b38145236105ae03484d503ee080c0b5476b802a300c00a8e751a9e36a47448d008ebf0624b1946d3916222b46b6871b10720b5a30ecedd039d01a60348332898f12bc26a44b59162109c38d4483840a211a20ccccf03bb1a5c65140c59a8209645fc40a582d61352036cd252a4100d631682c5006a545458f82fb03ae0b9c0fb8b4f00d900d601a862d058a031410281ff096a120c0f283e3014a07749ba84f90c2a184430b8679066203dc20c861d098e03dc21885ef0ff2052c3698de11a5a2b4c5768aef0b962bca369c75f1575187601a862d058a031410281ff040612d424180a503ba4dd430b83310212184433c938d1e7507761f18015112e13ec0898331033e25fc175815b141e2a5c57d8aff14ae499457b40a5818a08140ff8035096a120c31682c5040607dc1f180150766225c27d8113014a1dac2088331033e25fc0ee82eb02b6283c2e48a9715f62bc44c38a56896b13dc0628205127e00d431682c5002a225c27981ff23fa080c0f283e30862216495a86d30c3a0cc407b8109096a21646e28b1915b912d67bb862d25ea008425a461d8c46185c17f8325116611469c6819e818b00d41978bdd0c2e4dd427d8035065e1874a128bdd0c2e4dd431682c5002a225c31183e311662c4c6e28ef7065e188c30b937505fa18845ee8015086224fc4558e0f018a4bd42288021021d131e263850a941f325c50744198e3622c41fa8427083138be95a926905064472707cb4f02b922ce7178e7d021e103c4594d2da6024bec22f907a9743148c2b88f790a911b4e71c86d31a5927e62b38565252102f610280bc898f0244207810e883322c438d88ad05ae127c2918e0f098d) (q (ReplayFast.packedGroup 6 0x642135c0a503fa05dc0ab912901ee239c135435faa1224220bbc35f014a07f40ab81772bfa036c32d8e8b0d261a5c9ab8c0711fe57246b88bc51ac24a8c21287c321da1c9423485730516348467b435f82ee13cc0fe862d02ae0be40528589044e194478f866702ee57f421c84cd06bd10e60fe815705f2029478f81772bfa3d04086843906bf1a5c37680c6860b1a5c3764177814a07f40bb835f060a03dc135c0db04d5146e48b853f1cf90d7e0fe80a502ee036c32d94bb1d161a4c34b8ef72b9235c44208aac84d7196c74586930d2e3bdcae4826b1ae1088e33b822b0bda16ba0bbc6671e5e146c333862d014a07f47978bdb0446080c0ab90f302ee10c4159811910163adc02794e3009e3c7c1af8347018e017c4a2881e8b131944333874726be27f2111c0a503fa036c0ab8f4101ee088c428865b1d163bdc38493568ae7196c349869726e64d5c2378d70844707f475c867102ae3d0417c8ec1014a18b43288f1f018e006411140a58b7a19a42b9861b0b1207dc10185730b7a19a42da80a50baf0cb4009457382ae07f42b985890bae3cbc1b3c20303ee19a417c862d0cae2f041b383630a7604dc0618c7e8c370edc00945e98b7a19a400945d783fa08ac2d083d7018d16de1f28f488b6b10d48a18cbd0da116be11a85f68b1307f40ab8f4105f219a42d085890b5e045408689ad07ae14f22d7c1fd0b12195c17c81571d82075c7a085730a961dd412482f50b5e09c613885bd08fa16da17ac2f91d820bd22d7c22b07ca22d47a4458983fa055c0eb8f411e5e084e08a810d04261fe412742138b7a084c2da82718ff20d820f1cf41021a045429e82f91d82075c2568cdb120a089c0f1827107ca1cb21b0c5f304a509261098781258e09241b045739c4e07f63168065002a199c2de94d9002a07f40fb857300c915e62de82c1266507f603280151d4616f42ef815703ae2f1c1998ec10af2045408685b50a7a16cc0fe857f8b7a177c7518115021a16d40eb8c9d120a09c406345798eea152c00a82e109dd15ce2ef83a50c26282c3c0869089df0e9423e8cc085eb0be41b18f4103ae4f1c17a44db8ca20f7c115836288f707dc25c847b18fd0bd61b3824985ea0922257c2f912fa08ac396414f895e000cb17935f029d13362568cb7099a14fc66144cda79232dc7a6935f125110e6328889b196e34843a382270a7d0e7e32895f72a5a0f6c4cd8db8866f148c2b942db8c9a17a429a85870bd21934277868c82af0e1400a815704d316f41c280650bbe18b417082c506520e9430a86130eb61352116c5bd0bbe0e9430981ff941616cc0fec90d258e00cc23e4157870a005403285bd290e177c0ab866706da0b84024880b03fa2394a3b86971aee36345a28aa5177a175c58341fd844a1d0c33087ff0d3607f434b8b33151a341ca1d8d0883fb1a6c3a18697041a07f429186c719522c8c652802b14ed07f66c78d79154e00ac5a3415786da01941db82fb0cce177c1cf85bd0092521c073880b000e0e4c3f680f70eea534c0ab88290872095434b8743041a07f40ff84c50f2e201c33082258b2e23e20ffcd79167e2a7c6528bb71ae6358c2c8812d013a432a0fecb451b0607f46cb8d77154a2ef46558d69025a1e5404e84db08e20a2c86690c52176111440041e1a8f22482073c241121903860de818c80cb019407396030d05019601a838b01c2039c1028847002a225c92b86210a42170ca4496032ae20f8c13c806525be078434a8c031712376c70b809d2201078600a8897178636846d28cb11b522ecc6894065840a0194aa28bcd0116188c45c41df84b22bea073c1df01ce038401a838b112e22c42d7893f0b2e350a0efc0e701c200d41c588970d2e00d407080e70716225c45880151aba0cdc3498d71127e109426640e781c20f8c01a838b03be07840ff85c503d216bc112869501cd07fe0f081df01c200d41c5836d03fe353c57f8e6f1a02300c1168d1d1bb61dac73a8e170e961d343a087dd12463c4c9f18e5708d239f4732422d806a0e2c6808aff01c2353c1b68b8904d2376c3b58e750e961d343a087dd12463c4c72b8469045a39f49b94269806a0e2c57f8b89037a300c68080e11a9e0f8c1b6862d0b7a385c04e822d26e658f4194916701fe3bdc2798f4d0c924b7c30e90c2845b1b8c0b080ff22763bdc3a584f30e82248c72b42258c5a0efc16280492c7a54920ffc69503bd078634b81df81c200d41c581ff1b3632c468982f303be23840f485af04aa364c6be893f145a0e520efc1df0cd216f402481e083bf00d41c581ff1b362f0c65880e11a260bcc6d4863d15560f8c1b6862d1b4a23dc29282590e961d341f687410fc61f742e58923093a3c4c6d08d8908d2194c03f84f303be35bc21884e5256907860ff803507162d2c6cd80e11a2636a46588aab06da35746d0852303c24dcc112874b0e9e1d0437c89231b1213cc50a8d7d02b62ddc07f8190844b344c6588d9b155644ec0ad8a151b1235bc491873f0f7626f449f41e185e636a431e836d02c244ec3a587410fc6248c25081e11b1107fe070803507160db400a86690b7a01243498aad1b3a34546598b4d03fe07a42d78d95133235fa0ffccb30c6e2d3468a80151aba368c2c881ff0e9644ec0ad816126e628544988b5683ff164465986370f2219820f0c4f31ded) (ReplayFast.packedGroup 6 0xd4a7d8167000e01a401a82631e820814052800303ff47f4879843102fa50dc0b5417d90b224f20b5d35726e652cc237912719224afa001c00700d200d40b38f41270a088c05282630152080c0fb80032a42115c3b285f31cee4d5c9b98b9b2965059e0038069006a53ec27d80690cd2055c2de85d7000e01a401a82630426055e003803504c6120c7a081f7040616d40b5406980d2055c131880c82af01a43278667000e2c040ab84b316361a3c1d3939908fe105c4f682a682af01a40528b012b3202a469f414f8cee2e1c2ad808d1381039e1f082cc818b031473540bd9cd635045fc8e491cce096422292bc80df377c8ba8d2080d35664037827700d101beacc800700d201bc3bc8333040a17b427d40a9943a223c49a88b9136e0ec44f94069ab3213ec054806f000e029427c833b09760acc03480bd05f2136ca6980a5018e1bb444788b9136e281421280e6817b029403480f7015213e4037833b061101a605482b3014a001c27c806f067612ec333862d00d20be47a086510b1207dc101814f2b2a08e4014802102ce04ec433406980d2080c0fb80a9014a001c27c806f067612ec02780bd00064e5c1a340bd800e013c05284bb22860a52034c007066601a430b82fd01ea36c2054c007040a02f405493932ae102f610280070152134cab8406f80de001c05e8325064609445e3806e817b01bc003858f178d01beacc84fb00de001c2568cdb279202f40868c7f0afd02f605e806f095a336c00383331e9a080c21a40bd800e08140ab80bc80df001c918817d00de152c3ba84ee80df389c27c8007246201bc0be810d022a029407b84d10a7a001c918832f0cee177c0ff417d800e0ccc918806f874a15e40be400780de3d4c00383851a7e0192037c38500ca203400340099a6e38c47058e491cd6399c72c846f1ef614a43ca878f0fba4dbc2d589d12ad5001e004800702260e2c27d400780120efc1c2806500de001c116833480df00240378171077e553c1c581f7040612e42858d451e9a13ea116c617054d05be2a6931d0a4639c2037c38b09f600241df954f045a001c0cf816f18fe08143f6838500ca199c1c580a500de1044159840904d21e9c7058e4915e239ac7338e590c92111423791f2845b00241df954f071608b40fb82050406067c9c6880909f508b600483bf066a0bfc228400980120e1465d40f584661c142954009870a0194004832b06520c7c1168f5301ea0c1c1c9882905c2529c4b5804d1c290c1e07a822d00120c7c194832b070a18b4162963f13521fe42fa847f049a00cc41440f5845a002418f832906560e1403280f507261dd4114847d12b903d60048329063e08b41c28e93014a0e2c07a80af00ca09a411480331f460acc1c18d39060e295c5658af715e228fc04e8593084a44aa183c61b060e382c5af8e112c3a06f42c991ba860f0d942128307170620ec5ba4307837a48ec87091b30d560274183436596fa2fe43248364845b00241c5822d04ef13ec25681210a1908b61c280091d2603dc07a80af00ca0e2c0528b7b045a388413b86230872147c2c187551be610a4264878f0e7a18740de94488b0702941c2838b01ea002403280f7045a0c26710851f0872188c13b80af056610940738b2f170a2e0c5ba8b3916f21904292859305e61294ab040e7837a027426990e0801303d41c2838b00ca002400380e709f60edc17d80070fde07dc1018f530b061fb47a98f4d061210244d44583901205e2004c38b001213ea0bec613141500261c580f5070a002413485ed1c4103be0028faf028642da004c0f5070a002409e80ef16b500260528385071603d413480650bda09dc057800903ee080c12282b3070200840018457228605f42c1427797862d2c6588d6f1b12344c6c988171b49002607a8269070a0194057838b014a002419a885314de115c15982770b07196412d845f0daa541213bc6d5070100260578677058209dc15984570012160c32ccb830b262df22c1c2b3037a160c9de825b08b6200a2c1c6d5228605f40b1c25b08be5412004c0af0702091c36a80090b062f645fe8bf9037a0f5473d40f5870a019407a83292a6d03d61c2820500ca04fc1c580a5000e13ec92b86210c3e55c42e181630daa2cd49de80f513823bc41c0885c8c931d9c724462396fa366c6798e590dc6350230ecb2f16ea24ec59c45ed8bda3d32184c007061231fa30dcbc3169632c46d28d6f1b12364c04e812d08de43222f6c06d1351160e5978b0b0b062dd22a1c1c7273e1a32268c88f10ba24d448a896f0dc627ca21ccbc3175e295c5d28b0b0dc62fca1b2c09d037a42da052c0a504c60cec032430587c21a3208cced122c6404c0a191ac814b029408c80f880b7016c3614119814a081421c83851e82016c18282f91d82075c268811901c657fc9e0836489a302941028439070a3d0402d8305021a495c1d789c0860b029407c843905f2029478786710c5a19443678205070a3d0402d854303ae3b04219862d0d9e016c08684d11bbe189418289c08a87120c05244cd8c9e13ea21cc0a5040a09ae423801482af134c19940a582ae02944cf9487006a07f632a822f106105de1db865729560f6417c8b54814b055c0fe817711ce029417c83b703ae44a43f7815b01ee079406d826b2bfa196ca5d8e8b0d264d5c60393f70a86))) (q (ReplayFast.packedGroup 6 0x2e9a101cb9d1d6507fe5ce836a822f045c08d41f78ca229a209ac181026906d631c81b483c707bc24541b98372166a0f0c1032a4d075ea0294fe837310a421281b883a310a42a741759642027462a416b861645d20a1c3bb1cd90426ab980438212010c13580030cb6100c69180168213010c0a1826b0ca205d431485c31c12000c0e884f3021205dc3ff883f02d61a5c4a78955123e23142528df083a309ac0a185c31a46006436141779e9619820bad3f3107d050e021865b002d04de0a191b48087000c135813728de010a09bc003026e05ce32d8cd08087170c3ab83c3008505ae31a863313ad04de001826b026e170c314967528de1d5c1e141378d2605ac0018109026e279c330816f8ffe1ccc34b8d15186a2ab49a18b4c826f1a4cab88b29108e18a4a8a810902d6279c33087ff0f0a106c09b85731442123209bc137085e4f247cd88fc82d713cc09b4157899620540e88135146d04de3ab865b09f6000c32d8137080634fc66841378b86211c314800302ae3f94aac826b0212046c34b81671e3e2e7413a816b068204dc6bd844705ee46020b5ca5f184e2c445c58c251856310c58341678cb64d2477b81392219055eb1e8e7d004e0f0a085c61f021613520a7c5c3008718a40214139820604dea3592070cc1049608195df2c0d04862ef95d2822b53846ef411385ae0fd422288ac821f19843199326821b21042fc88ba8213211c12e40f99bea02745f140e9897a076a061c3df0d1d02f6574846f159502a67058e5908de39aa052ce0527ed02466b78da508de364a02ac055053501be04e846f199901b60368b63094a2d92036c4a1093e2dc2032c06519ca18fc67c40658c82190c727401b813a380a001c003003619b47a983b705f601941c28655045e514c9c28eb901c62fb4767401b80060ecc00d806500da02449cd806e8123000c03282f90c5a006c3298385045e0d8ca3283d30122043ca4380c2812301941c282f9000608bca29939d00da006c329836304c60294037808f0122030c44788b9126a25bc42e89f30b7606f40b093b3143901be00182f90ca60e14117836328a6519409b8bed00de521c17a406f822a12aa036c0030036194c03282f9070a08bc1b1946504c602943168f8d270a3d0433b81f704062fb44b4888f117224d49fa8a1c8037000c1d9801a80d3584caf4401b89f60194001865505f201a4117836328a65194b00862d13fa3b3ca1485390052006a032c065290e000a034c003070a521c032405baa0237a201ad2e505224b72004c6d50499001e3ce84e28007001c001805b2b32000e001800700da075c10181f705f648c47a9810f0cda18b4034803500121d8c29d817680d3000c003806d225204240eb820303ee0bec9188f53021e19b41df862d073e04e4004864f01d23b242784009814a001c03682fb2462075c102912901ee07dc0018dbf0cda0efc316806902e60022036c00700da00d4a7d8069000e01b401a826300060efc75c81f703ca3c3c6e182f9014a18b40be84fb0a3605bc58e406dab32000c1df862d2cea01b46e1806e80db18b400183bf2cea001c036811300df269c27d406d877e08b419840699a3a000e03780070006075c17d923100d20edc3f7817500da00d425783d916a901be03480070006075c10181f71ea60782036c00700060bec91881d7040607dc7a9806903c201b41ee80c680db25f42f3869080d3001c316800305f6075c0fb923122520edc162822880b753ec01a4003800e01a401a94fb000e01a4001805b00da048450a406d8c5a00d417c8917096619ac7a081f7040a01b45ed853f14e901b601a939b1e82080c32b82f90c5a0d9c489822b026e16da02dc4fb000619ac0038069006a0be4052862d00b6043408a806d015201bc31780f90422348423480bc81f31cb49e38764817b02f473b94b301f223b434a8e7b1b3503e673785931bd102f673b9357296606d47378e7b1bd102a69e4803508f6078a036c115021a000c0038069006a08142418f0f1bbe10b40a7405b800612b40038069006a3d040ab84d5040a01b48a18a748007001c034803529f6029403480a900b610c40be8125000e00d413180030cae0be464680bd01f1049607c8125065a38a2092c069000e00d4131805b01f21dd42a5824904e103e60038069006a53ec0038069006a098c7a0820303ee000c9c293bd0ce2016c054843105f20294316817d03fe2f042d4853d0042313444740a9800e01a401a80030cae016c10282f906663c3c338862d140e03e202dc4f30007001c034803529f6000c0b38069000e00d413180a50152016c102820323fa2c7409280bd0f4a3bda05ed4d302d61dd47d1405b814a02a40b3800700d200d4131800301ee016c58e82391dee02f46f98d1e80b7001c03480351d7219dc054800300b603e2054c0a500d2059c0548205163a001c01a826303ca08e40b7c16f0f721f5c05ece7726ae4dcca59846f2a1a376c78940a9814a01a4003803504c6059c0548003021a045447e82390426534c994822308ae50dc1b080bc84732c74a598425131902f609780bd1cee4d5c9b994b30ee611bc73d8b771bd102f605e8ddc8447000c2678115000e01a401a81672652043417c82631d9e184c1af8cd31209084e0038069006a02940b382630152000c086811511fa17fa001c00700d2) (q (ReplayFast.packedGroup 6 0x108c002821d22490c8e6f18e4f1c6a55dc70843118caa0c44a9e431f8ca20b3409083db0f010c461178f2a861f4da49bf430b8c16027c2aa41df83be295a184c7e5060f17244538e628607579450542ff970a040c71c41df83be2a5a17dc69514bd045608a89fe85f34184a764277a9c21042026c003009a09aea7d840284d32e74124404da9f60132127c1010e11078e2138c4883c3354c558837b187101a661b8aaf06f63542026cd2300d2093c001804d04d609bc0f0827503c60a442e5826904ee558c250826f0c7214942c984272b4a5584188934884d339f423495630b26109c79941e3849e000c0f08275009a09ac034822f0a6e078c13b956300060db421393490d1207940f7824b05d20bda0f1c47f1cf90786127804d03fa000c148826f04d6558c2c9842726921a54a769061155501a6691800304de093c14d8069052218fc291804d04d6127c9a486951556532c3c786a9061e09a2034d487049e000c0fe8275045e0134135829b093e0db4137863b00d209dc28981e105ea516c09193490d2a2aac27094ca83c3000c13785130c76149424f82fb10c101a6117865515aa01a42f28b0507c901a632a858700d255ba026c4f305f2093c0f18003060219b4315854106da1954117945b03c2593ca14861f09aa54545ea804c85f3093c17c81e380060a6c001829110c2000c0f1956285f30be417ec5eb018d0be61b682f885f711bc75e82ef26910be6117865509622b5211ac42704690bde5e18c7917250bd62bd8d12853731ac571837b1b110a4657b8da106f6320213bcc7315d20dec6c9427591ea2bec1bd8da484d72b5c6be837b18c109a673b827104d609a44fa4271acb23622135cde91cae39cc134c5930d3908d6222863f26aa1e543e582350d15098e1808f1c80b7016c739424f849e196c001840284a30164107424f8006196c3498d2304dd092632883db11ad08d62e4884c845318c47a3404d9b62093c9ef804d09a9089e21384251ac5086e04786da83c300bc18182271d9d068e3998749034507760658e848373184481841a38cca244428a41678cb6000c32e4139a5f215b494b40958a82000c04a9609002a059c03e81e503ba0bb434b8585027235aa0b3c0951ca9043e31b8660812b1a5c04a859700fa0acc2c88e5f0272097204ac1a30d26043c03e8167002a196c2ef85bd290e092404a4167802a079428282ed0b0a368c09cc16f1412177429a82351431043e60286370d2630d432d948704a2025203ec10900fa043c34b8d68821f000c34b807d021230b409c86cb01b6043c084807d1b062d143498d9d154a098ca378d0c8273042403e80150d26367409c81b9177904e6084807d021e2d14608827d013a196c5a280af195630b46c18aa5071a03f409680051d264302087c69709e6000c084807d168a30b4087825d0d9604e46bb410f821201f45808e8a812b02546b0407d8d2601f432d800304de043c2018d2280fb000c0b3862b00fa043c06d8697167a30942798a9d1aca08a407e8635176a2c34a8a8d0482cf01f408780db0d2e2cf46b180030272309203ec00300f902e61ed8651059901f603e810f28de043c03e80db02121a4c05c862b1d5e1a5c8869515178a09d4a9380fd155902e608780db02cd01f634b821b00fa078405c810f04d2036c08484f30bfa09ac177827104ea51cc3e187bf0e76201433280fd0cc218d45504275884a23e2138c65b16862d0431a84a5012a10941cd426b89e6036c32d8d090c6a19843ff87bb07560252134c0db169234442798aa91b0e098e07e86351619086e34b807d03c202e408780db0436098c27294730f861cec1a0866484c735ec5a485fd0852040c4a58d9084372ccc09c8d0680fb1a5c08780b903c209a408480db0d2634546d382ef2b562f142e2826311f25634279807d084a368c6c589e7043509a606d86970d2634545a68d7f1b4e56bca0291c083c31a5c08788c50d26348c61a40b98d2e19a40878109017217040f081b904c71a4c00980a32b1a23e46c58da303c7109462f89bc83c3043c06d8e2702cd02e61e185e9017104360f78c848173043c06d8693017204346838c27176e0bbc0f78585290e35e2086c10f01b610a40f081e3021a297c06d81032a4e29120f1cb111b7a2c0a0f0cc1b1752078459940b9986a2f146bf80b90852549a0dcc2e91219043e32d80030986043c2cb810911f1043e08781e30d2606e4a438b28837300540018e551652177c170880b0371078e00a80dd0d26078c29a8a090bba28640b780af290e08ec603911a83c71a4c00a80dd0006005408481e30bbe0acc405874304a21a5c33087ff0f761af44de8bbe84a31a5c61793231379078e32d86970a0a4d246d181e31789043e00a80030d26043c59485df05c2202c3b78e5503731a5c3a18ca31ad606e429186048373359c2528d64821f00542de810903720ba447c816f021e177c124c80b04921ffc0bb4249884a1eec3c29467090e1484acb416f8b7a5052087c00302de043a0dcc0150b7a000c33481091aba0f0c00981b90bbe202c3a186971176268c61341b9802a16f433480030786004c084822d049206e434b87b28493196c11ccfed1a2908b60018eae845702742379134845307bc1bf80fd0d7a0c743ff87370cc21efcaf54223958e2b442118ab68427296c26342058202) (ReplayFast.packedGroup 6 0xb340974115802625fc739800319020aa408a8e67132605ec39887e517fa04840928e7104b20c1c1b5412592fe39cc713812192fe39cc0018c8105520454733899302f61cc43f28bfd071e368467c92f71d1209547388a0b0b7a184c16080e6822b170c4bf8e7317fa000c640838f055236845088d2319f20b04a448273024239c412c8e890e961d3439a87dd02f6079492b85210c26169c2e48304802739dc08a83c51d6e393c0018c8102c233e417685c5024a19b41dc80131c6a0aa45fd8af682c304541e2946c824b04541e28da11a8e0f1c1e48cf928da39ca08ac1151c6a058413282e91a8e000c64093c506fa2e0c09481c10249058650889851ced049673382e91c6a0aa4b2b86650e621f94731825504220794193837e822b04942e282a90c56257c6a38003190204549c0812904c62e0a08ac00319021714315895f1a8e0ba470893c50252004c5c180a31c9e058472e8323022a26a2191c5c50c56257c6a3800319020ba470893c502522e0c00980a31c9e058472e82e11ced05860b084a50a2a1d3c3d593210a06141c738851308d2267473941258b8a0c8c5c181251c6a18ac4af8d47070a32040f488c1065239721c2cd4717060aa4131c2630e620bcc33242638fca14540ad8161039e3972092cde306462e0c25f80031902040c1be8d47024a046c76341258772040c2e282a92c7a397470884a108460494ada8cf90f1e098ca60936f2aaa39c21bec1030552470439887390fca1e5c28a815b02c2397450a8f7b1c9d0ca69df832886470f047dc8de3186218ac7bf843111663dd2154c04d00060df2132ca111312171433683b9002638d45088de31c22108c4bf8e7310160c8c3ca8789091e024c13282a885e703f457b40d585e603541e8874b0e824fa21bfc7370e721efc3cb8f4f0a990dae5fe82591902264cad9949502f50d9e0678bac86cb013444e40a1880212141f786bf01410d5e2699580866f0ce40968457027e47da108c5c51055076e3908d270b8a355c55f40438086000c9a484f90086000c0ed8211189e320a108c0030422164c79a42118006162c2e641db846e55c41c4956904660b5411d8900808708dc021802124ae184c2998d2301e9010e021800303b653eca858c4483b708ec108870505220b4c48686670c4e13dc32284f903b612f43b4850e84233bac1484043847608b4021890d04b9010e116865b046e08441b68003071a0d5c0218f951c860d9431983370f96201475b817686cb000c7dd436380064d221b0c2c3093652c434285d886bf144c1174325abde1e8a164c4a50a263af2118c7330d360d7a117c22f000630ea117cd55045e01341b78cb8845f08bc5e482311b961d5c1178bc90d2a374c33382310382372a117c2311b96170c1178dcd0592373c29486951ba618a418686971ba22c242e484f91b762acc080833b1a36382408d832486bf0c5c3018b6a864b2d4c13e83251b590cee12c95490cc90b2616486950412374a199c7ff03ca4fea164c6971ba108c62a082b3046108be11885e3045d08c61648dd2845f08bc50481d5066608c219ac53514121ca48d3422f866637441178dcb2a7e0052117c541045d0cce6aa8b090cbd0b2634a8d5484633744117c2b31bdd089634a8a8a841f035c20e417582ea2e520eac5c32a1e14bc21b8daa81e318940ea80f11a89071660a8c348223019c0448491282101fe0d281a101ca5842019c541044a008e01180150caa008c00a862b0a8208bc0e282312b36161c2f18333066a0b2426a8111067600cca2885e309aa0444a1a822f000618ac03f8129041e1fe470a407f87ca01fa19dc2310c56300433683e51e150b2601182c900290cd60118015038a08bcacd84f31e0d0cce0118015045e07142c385e3075d07160e29487075d071630f81c509aa106c2908023290e005402685470f7e2014330869709e608a2011c669004625846ae40238b7a008a198d06920d613fc802432f809a130a147c28f0cda0eeca128f2d06590a3e0e98273051e47f42f085bd0bed09de13b845b08c2406a196c1d30006083a195c5df121a30fc50586130d150ca60b08efe863f0f8c03f430b83de3a9a17bc577267d0bd60f782ef04b24c74aec87b90f861f9439283eb07290a6e38a84dd0df90a46001838c80234f749e984dd092e004435a4277a472117c80c41138cda199c1f1807f08d21b7c089874484eb293c524846f14a909ae456871b05ae22c422284270b264c1a134c2b30741087613b838283f74a1424b9288805b00b41c18021011e28444ee899714ba05ce3c58a1c809b000c13580030099053e3498697043a368a082ca3115862b040828a62809b05cc026820103f6053a026d4fb009a339a10ec69710a2301c6c58445226105ce69181731a460ca410e94fb002e13cc13a421d8652348c188832904d253ec9a482710b860c2c00b8ef7015e2684148898d07ee52cca5d8e7710fa0872148c9a1131a127ca5994bb0846332a13ac86105ee2e3408d8c21064909a619484f90622170c185829b2ac60a4422282692692558c148844505ee09bc195966084d30bdc2e1948906da194418f8f1f04d2150c13a8f9d05ea0964961432b90c2558c00b8b8d015e03f404e800522621c34ab89125009e11847df4329809a53ec64d401b80362fca192c09d015e001210ec445013a))))) (q (q (q (ReplayFast.packedGroup 6 0x172405240b7acde29c205ac6450469026e32394632a2e4dd4496805d1a75023e49d92031d1101e608382d50b5d014e06182a680a3465491d8189224d012e1d48f808023004490e403f89d64cfa008c05125064a240d6809b250e00fc8bd8161002202d487b401180a20044942805306265112008c01101364a1c0289283080200fc8bd80472512124c0d6808902c23cdc79c80b709ae13ac0ca91c52682018c06b83e90d46203c067927f009640da029c011007e45ec0289283008e4a240d6809b250e05840478111281a511c03c95d500a640da05bd33f003e547a05ac4850d41023e06580cf21ee0c4c81b4011802240dc04784d700a64a1499f82af21f5014e944803f00a6137405b401180a24a0c0978051011e135c15792832512004494290fb267d00460b0803f22f6011c05a80790d66026c9438493087a3b9400891c501b249fc2f98168811f02d401f917b00a24a0c023809b250e058405d91c5011e40dc0789285288a069a078c4eb025e08ba047c0bb238a036493f808f24ea0af42f9928c811f02ec8e280d924fe0abc028928301364a1c01f917b011e17cc94687eb250a0c4c87b84852516206c77d885481b30ad415882b7250249d4946808f1d1d02ee05d809b250e01449418401007e45ec0239289035a02240b080d71f8a353406c903702be43dc025927f056249d41258297051e505a025c04b048649340e5829324e903669a086b901b1014602891c5007e45ec94481931f8a4fb438080f102c2066405a85da83334a2402891c5032600fc8bd80d701364a1c24981ad011205847d2880f019649fc87b82e926b9064e26b84dd0325014602886d5206e4a2c22f928509d63c1a0c9cf07250901460788051251206b401f917b02c200ec0678b3700f103c601f917b0302062478090f681a31fd429387268137064c944921d035a026c87b803f22f6032c0b0872909ae13ac0a191c4816f02dc8e2409ba43a03c4941803f22f6058479b80d1081e026c9a78f5f1e9a54f4a7e963d0426000c0cc948c834f11b403c4195807e45ec0b084d709d659a48e240f181e2064e068921c82d3226494540f1813610242298f5f0e523cdc79c9435082a14d4078957309e610c20afc1a9007e45ec0658161028503469428f371e72034481b928902be43dc056c04b015a04a477040d181a24a1401f917b02c201c406780d90d661ae49e9870302d206040c490f701563c04057801f2506511423f928903f60ffc0088449238a135c76c8f931b5609b41dc942682d30584370928881b300fc2dc917a81a34a1401f917b02c2483406c8183034e034481b803b019e065438086ff288e4f5403c8169032651120cad28501a240dc067803f22f648340d3818302c2070a068d20d007e4a2406890f7009620cc055419389fa4cba0c2c0d709ba147435a415fa43a020c24b8067007e45ec0b081ad019606245d682af1b55034601f917b0082020c24b806702c203640d98187243a032c0af8e83175a1bfc13e82af27aa05a433784fd071e095c23e8daf24e9014e26b84dd2c26471201fc03f00a64a0c26984071f4d014e3fc903701a243dc01c80c902c248749448193250e124c2008485030a483402981950ef5014e943805308ee13f41e64195a88e3a920c2c1850141064e01f80530e5213cc0c940d180a60e4201fc03f2506014c513403fa43a4a243fc9037019e07ec942816108ba00fc03c86b327a6004474d8e972389014e0299283038e43dc90e8195241a069c0c081610ff240dc06781f680a7071c87b921d032a48340d3819b00a60604132805102c23cdc79c80cf03861c04381944704c64934068927f053a19e2131d35d11d60a5c93f927503f62602028c051206d071e131920d032e071c9418f3909a6509421842659e0e13dc7dc897a84c7071c941809302b606841df870c838f098c06481c684c706040b092890ff240dc90e81ad03ef070c3809447291e4a2a0ecd54715b505860b0921c83931b940ac416182c240dc0e491c502821fe48bd41c9a5160724b0984d71dba02340b0903701b622bc0289285250607ec22d8e9b0eda013c3b287d3249a26442a288990b3907260b0903703b202de05b917b00a2013c1898003033a4a2c92692830a8a04ec02384d709d64a140fd83ff08b63a6c0e4842a80a301449ef82430ec907660b081c78ff240da0b0c071029a1c1c8bd80e30d9205820c9c0030235058603881fb250a05348bd870701c6033c09d84d700060d5c9419445007e3bb474d414383121b647e2412f88c24a2a092ced51da619e2090c1c703b104560f78549280a05ea040c6470ca613ea032c1c915622d4407e8c388027004c0908b83000632041798da11cee000c64081151a8e28440408e3509e60b747278e5d094a04940f289931cce495c691852119f20194a9d4125800632045fe82a9063a1ce437c8da102422e0c57b81bd0326027470840819b42000c6408bfd02422e0c0928081037a2bda040c12117060aa418e87390df2020470841259cee000c64082a9142207944c98e671a4655c467c841b18ed048608a8d47077619b4a128e670242183c74f41219cee04546a383bb002604941d6828f024104961dd83dd16a9048673b8003190204546a3866d07765094733801317fa07bc1548121071a3ca474f412187b619445ce814303ee) (ReplayFast.packedGroup 6 0x13ac8a64039957a2bec5658ae9147e29c457f846108be56843c387930f3e20943db8ad709e62b8a01ac02d0b86057ca878109000600bca438035245e00e455e846108be4b6499692e0807305340a39189022e477201ac02d0042000c088402d805a170c0af950f007249240e19091006a4c540848003071a1d5c0578193226a348c0b081b3029a171c8d040358212000c00b8035071a051c091c85d1a4500e601681c30dba0424001815f0b8618a401c81231c12070400b8fb902420e3482a81731a45048e0e18039204202860af8109032a02f201cc15f021202f40168003038600e407b814d2b060e0492580352426047490580fd2cd500e60af8109017a00b400181c30332492c8b881a703023ee401a819b032e048c874920b0e1a246c06480390141069e0cc91710212000c08d839119de13cca9e83d5247e115c6db845d248906660af8109017a00b40a38035032b04740a7c1bd012104765c28b7908de2d7a088cd23071900d60e186dd0212000c0af85c30c5238240e080171f7204841c6946d1a460d640b991d4805b070c36e85c302be543c0848003005e18a4836923325d202f45d8814d231a1c3401a80e30aba54f42aa8e0903821b1408584f3005902f605e8afa806b00bca70811b0722446c279870d267e4b7401a84851b6d04260848201021207940af825d000600bc2e18111290e0054328946f28da1a2c1e285c9130a023400c802902ca18cc0cc88330d8a1c3427985550cc214843ff88050e661f2c0d385711196111446d411182be0054088831109e62292088c0170006070c0af825d0dba04242e18015284a0f0c8798111023a13cc10e814e823b0c042e1950f0c523d0c27d86570c4a14c422a910902f2065408e41cd86de33f20e5c423088a4c0a0cac08b0329071e91385568387013c36a95708367352445e809d11b9069e0bd939083331a5c48f887712aa50c446241958326005434986970dda51bc4bb4193804222e44478a1d136e08ac4f940498cda01220bfc6390c7e395a0b4d0890926421a0b0cacb2c3628fa0afc1d50ba20aec3914149975e300c1e48bc2825f2264373411d960a3c12088c1d31745041e34a834081b31a5457940498c5a5362017c04d06da012406c802f15124ddc27b84f926ea191c5458a7f14f229f430a86130c5e2a14222810726d6144c540811d1506164c1054107884629ea017c049005e041c1b680d9147e28bc9ba8647147613dc51a84450c5e184c30a84f914664ddc5208a312aee108c3ca936b0f7e144c4de8a37023a28e2083c04906da041c061937709ee13e49ba86470c2a184c3178aaf15922b345618ac1025e044420d94f882230124557844515824dac28985c302222b12097cac70b2620e2083c0c3020e01241b6937709f204bc21883a109ee0db49ba864708ae4ddc3138049005e0134a8a83e300160c84174804f03b61d92097c36d26ea184cb25410781b201241b6810714ae4ddc27b84f926ea191c52c8a4d148e292c30a86130c5e294cabb844508461e549b587bf0a2626f45278a51023b170c088cf5d0a15041e061802f015e000c02484f9020e29941b78a9e820f00bc001836d09f24ddc08d809d000a17c4024810305f5036632d80c28093012427b80c281a730845e94055a29e15a489f4049805e0db4061937709f24dd432386150c5e000c026804900aa36d46504055809a01541bd8b0f1826302c606844501fe50ec3c787990f361becac780e12a46034a02ac04d180a329c6528b23196632b4a65849f088a1e3c3cc879b0df61edc2718ca9029214340ad87c880930dc41ba8b111846309c6148c2f093e50ec0968445121d00be02680c309ee13e4017822f000636d40f08c2315365774650402f86da030c02a804f09ee013409f84f926ee00bc1a381cd0006012402686c502e2034c1ba8a0d1869034e6068c190a26303a024c04d061a0dc41bd86c5194e32cc0b88513195100be0c080c309ee0db49ba864708ae00bc157804d027e015402780d90c2213e49bb862700920c3409482e72c721d94ac282d518a10126027804d027e030c31381110092000c5364049ac8a0abc0c085930092041c22280d3248642248fa81a9019e03c40bf85d3253a0b5498941118006299a083c00314e5034e15785190a2e03c480d8bad01a6417416582c70dd103c63d8836704ee58948714049904e213c2e1804881b30db40619377009a1f1408380d906de000c07840d9ac8a20b45458a7f01b22a12083d645155a2a8441a80d9154d03c6b228a6714e629b441380d9888a315c98892451116145c1b3405581860db49ba86171d8200bc27c80550eca094c16a8c51017501a626e8a4c80ab0b9c017c0c306da4dd430986150c8e13e427b9377009a0f9c07883bf07820eec06c87690a1a0154017815d06261fe409f8068805f0074017811d1065015602a819d13561b12034c0d90be6115c1b680c326ee013402793290daa08f4ab8801d003e01a4139834f1f4609ac1b68145020e0444717827525e10446026836d14b6116c4398a82820f49ac89192f525fa37fc5eb92ba81b301341b680d926520074119876481e30db406193750372191c08381a50ff203c2083c31301e317d406cc04d06da1f42065d63b00fd030e001832e81770c4c03f4069809a36d403483f51366356427291e2814b)) (q (ReplayFast.packedGroup 6 0x19477e858121ae21bc0638237055e00e47df901b02d23fcc81e8131013205045d64039ac8a1c4c0f2803b08c602840788039020a11ac51b405783861c4c2e1802d038e005c27b802f0c523dbc9169067027a00ec8ed867926a2023488b403d803600de001870c806b070c00b84f70b86115c389802d24ae07940e3815f00365484017862909f2466c7eb916b230e3d0c9a98433000653ec09e914b028e198c33c86252c324d441758e090746096c6878104805b006c00b84f709f24d4c01694fb027900b6016801b002e13e431486190c42184c75f805726a614c47d3852d09ee182c2a885330cb6070c0af8035006e001401e80591fb63f1c26e806d0ad215947e6807b1fbd01b67268e4108de37e202cc541103100f67eb916b229645dc0a3803d00ed00de2e1815f0386005c27b85330a5a006c2a8860b0c2614c427c8fa70c5218643108ebf006e015c016803526a6196c2a0805900da028480d81411fe502860a6813680db15042e1815f0386005c32d84f70a6614b400d855109f2182c2988fa726a618a430c86210c263afc01b8057005a00d402c806d029a117c3ea80ee80db00b42a085c302be070c00b865b09ee14cc296801b0aa213e430585311f4e4d4c31486190c42184c75f803700ae00d402c806d0ad215940488141202201ec81140919ff63f9c03dc2d50fc101b600b86130006006c27c86290c32188475f93530a5a170c2268e09271a3a0202cc1d900ee0164036844515ea2b9c2378ac880db3efc80d8ff3205606240d48e8304fa0a0c5d1904e80b301b402c845f00f600f4878808d831220f201ec03d030205e40b1407ba18e06242dc944723ea1c043704077956a2aec2378aae80b301b402c807b00ee20648da407b9032490a03bc089092613740db921b0e1601dc15786b30d764f743e9820f0b320ce410c8233243d0166873805921c501b623180cf0192439c02cc4dd216d00d61c081d918ae346401a924b227247fc02c9272806b222c01a84dd226249149388059831200f201ad0cb2376470c0c48eb4805b005c27b86130006006c27c86290c32188475f8057006e4d4c2988fa70a5a182c0af95210cb6070c2a08ee300a200d48d0931524924c3489a838123f6222c016405189ee04ea01acee3006a00e40c0805908be49048cd8189225d00e601c845f00f61ebc2cf4039a48220f48f940359dc640748478fd9210e3f047fa81ad028200b626e81428037005c0af85c30c52155430982cf09f2000c00d802d26f653ec01a8e09054d00d608d8f9d018e23548d0402d802e53eca7485c30c52005c2ae953d0aaa184c9ba84f7000609042fb815f027e398400d84f9059e148422b81e50cb6070c2a09639005a00e401a80511c121c6c1fa82d7039622b2028c11b0702046402c827706d2014422d8461210d016608d8065000a1f547ec40358a82070c00b865b09ee170ca9e845702be1554167801b0c5215743099375000609042fb8e612c7200e40f2852109f200b43a98621001638241da811b02b600d201cd2fd20ea0c843ea9120806b00e401a805108460e8201cca9f0d2a2b6201ac06d148228ac5148a37064a28f200dd4e90b86005c2ae953d0aaa184c9ba84f7000609042fb84f90a42115c0f2802f0386057cb1c94fb0036398401680350072076402c94cf05da190c39886a9041a129434a8aea80b32a1c2378a80807300e402c808d19c6081466c408d88de1a546784059995211bc6574039a93e0bb439887390e7a1e5c01c8059041a1aa4a8e8b6b0c7a38da02cc3f307e221ac86e403986424fa4117403591ea11bc63a8c2b187a00e4607402d805a00d46048c55184a30dc01cc3cb064100d601a8cc7194608146644035a93e0bb439887390f2e00d434a863d041a1aa201acdfd299637da016ca9d0d2a2b3200dc0170b8615742aa861326ea006c0148241119d00ae22283368037170c00b855d0aaa184c27b80030c3213e429985310c42070c0af86c5040e3c24a7d8ee9011a04fc41983810efe212c2378856802f0424001802f0386057c2e186292a1e00b4010801b1c12005c7dc83c11a46521c0908111006a4ac40ef9069245e00ac0a3870d23ba15742aa80e300b2270201acfb90782170c05e802b0e1a15742aa80590c3e184c298810b2b762702015c3471dba20cc0ce8e812c72157200dc1090006057c01a80bd023a006c07e955a8037057c084803505c600b42e1801b175602ac279840b267e000c0e1802b00723f2c67782768073028401a402b82be042417180bd0006070c2e1802b022e1c34230845f04ee051c8f6402b89e6057c084811d017a0084001802f000a02440de916522de04443ab81b2803713ec084803502be02f4001811b1842070c377811d0b8618a40a78c21023645bc33c80a3015e034c07c801b09fe3c0c01540358b86057ca8781090006070c01a803909e6046c6108fd8807313ec0e185c302be543c01a908f203a00bc834802d00420424001840b17564cfc05590871f8200e422d907f144e3f6408881891a9100e60b98abc806b00b42e1815f2a1e042400180350072491c0b0840b09e64cfc920845f1bae0d7c6f44161823630848b6403982be000c084802d0b86543c01a8039029a051c0b0817396b206f46af416188c2117c0b084fb08164cfc9818a2723350586279811b2336) (q (ReplayFast.packedGroup 6 0x46444381090e9a1f7476d8065110504260798085010e21c41cc887481f30ee407b80f3023259da07bc96d027625b4079888d010a020c08587ad0df6063c0de885a81e7021404480f301ee1c749b787e50fae042407c89f112663c441dd89c90c56005c1628a031db6286a084c0f3027903de0798109116e020c04380171406258c07b410981e6042409ec05514461a544b6410981e626d40a18089010627c409e87a90f121f740848a1b131e280c2468425132904260798edb0211050e079893301e625b407c874f0f5604f409dc9f100aa04ea09ec0f3021702140448f11021504ee34a8a22826f12d41fa411d9e2210a47aa40f381e60f0450b804b00060002025c8a31dea19aca4d804b2a4903ce0448083010e03cc45186d7293103ce00184f909ee00041dd80f3023a234a079c085011203cc46188c9002e238c213913311be015434a88f281e704dc017810113aa03cc493891d00aa1a5449c41378106021c411882f139e1d3423889630263005c427411d928e210c4dc8925139e1d2c3a0893b29f6240a08cd3bf114500060008d30822f044437a87350f26045c08184c50c0600bc18b4117807250ec46c4111810a020c793819101fe00e2085c5071392129427989da8213005c50141058106021c47440f9939e03de00188ee81e73cf44e740f182022752077c95300aa25d2071c0031835035e0f786bd0ffe036c026866106ee17e4a0440d38eee50144de40cf8cda0c7a064c5c10cd2594205ec5690ac61e8205bc92303461cfa05ac1d72b3902b633293ff172d028634a8d84813714540c18664813323d412e93f6807b00f454686951532023402a8a91002e2a4c0018039013208240168a8f152a07bc0a9409989f200f654b8697151900d6a7d83e2805b023401684f7149a00f4529803514b2191427c8235149500f6016948714b200d634a8a44805b00bc27c85c50c4e00b409483c10a82023452d84311ed61c3c189824522fd00b618694fb1a4e13dc2a08431011a296c08d86272a2a00b400583e325ea463c2c980991eee113401e803481331c3c3af84570afa0bda016c5df0059024634a85f0811b005c134405f8bba017a045c63302fd01ee026816680f301344f140778ca207fa036c2450d8101960e0875680bf191c41b85bd0fd24dd2023c1ef0a4a0bbc12c817b1e2a576439b8731008e11c43ee87e512c653bc2d385ab1cc603340c38485058612540d8941a80b30964026866506760c243984055a90e015202bd37b018d015602a93f3130901565848ecd10161a2c34880030c2a142cb0780c3071a0154097801305c2005202ac2d31b5501467cb845d1f1d00e600b8a6b007659bc01c8a70807b177419a403b85f629ca01cc03914da178c584403994c202dc27b84f914ce02d4532402d81e650dc00b84310566521c00d802d0d1500d62f985ef015a4ca4027801d0e5d00b62f3811b277a261402f808b00421e3446a8945234221e4440846f1111006e32284cc802f005c2e1801b03aa142a00dc4ad1e85005e00b803909f2015c31480170036057ca9085c3005a071c0289353007600d492b81e5083613dc0e1805900da3dbc3258387089e1bbc0328ebf00aa01dc175845f007a37546e0831b188101de7ed84dd1f8d01b62e18017005a495c00d805900ae057ca9081c700a210cc1fe803b006a106c27b865b03861504001870d00ca01542cc87cf27a601b422f8fd91fb61fcc7e3406d887a00f42258cbf025a34a202ac569088a01548af8fcd028e00f2032c22f08be3f647e6856900d9015e00b85c3005a495c01c805700b353ec03c4057802e006c0e184f702be54840288059007200ec01a822f08be015c0ec8adf0ad240fa02bc0170036070c27b815f2a424d4c028805900ca00e401d8035045e117cab480570ad2159404881412021019607b8671271e1f9c0cf8003026a2dc2028d35300a1016601a81c3053600ec01a815f0036548420d8017038600e402c845f088a015c57a8ae7159206bc23784dd1fe9015e00b801b0b8600b40e3803901ee10cc0e18629068e000c33180570899016600b801b0b8600b40e3803901ee10cc01d80350836070c0af8629007a0d1c001866300ca015e70494fb2c3100f603b8ab915622aec29485651d8a169201dc035087a170c01681c702be006ca90841b002e13dc01781c30c521b7401c803d09f210cc1fe805700b20e0401d808d00ee01ec98a408d888a2bd45738ac9035e11bc03dc4dd23f500ee01d822e80b34d4c27b813d1ede192c786403b80ce0e040ec8adf15c2212498a9249212247ec22181ad0076033c06b8fa5030a06d410a8d4c80af4d4c36e9521234246343318ebf00b20e0402b405986aa04f202bcd1903b100d60af801b2a4200d400b84f70b8600b40e381c30dba00e422b930d248a00f48cf908b029a076427c8433019e4c440d68493011200bc972800324ae079420d86290cc63afc17580572c32382422693d9020a14a4237958b159d015e19c835506a20d4c8fb92f9253e035c15f93e48073170c01c40358b86005c01a803989f2026a01ac01709ee170c22b81c30e2618a433c801729f6170c01681c726a218a400b81c309ee115c389803d09f23d0c01a801b26a6015c331862505d6000c21983fd0042495c0af95210cb6150409e96192c8a38241ce83a30772) (ReplayFast.packedGroup 6 0x26f46b141538c4e053c00b8d77018235e40018c31184e354c218822702360d042c99198829f00bc00b8d77176e000c61381ef029e35f40608d7929f63294ace87370f7e33b46a9414f800635dc0608d790b22196c5db8c2706ca1af44d187ff008d030606094871ded0306a1c805f000613dc1b68d7b29f6521c6bf8a9f1ae632940968c2705da354c31380171aee358c2188227018235d4335813f2bb207bc5db812902360d048a44059800201620a6c2ed005e4ffc398873d125e1a3a015c4d70055011e06d804d008e0534a438176829b1a5c0a6404789e61a5c0a780db009a1a4c330865b008e35fa0a7c0170d2e036c0269487160213cc15986610bf618cc6cf8d971c1a35e20a6c2290cc1011e0019349155a0404a3540018002011a068c00101a1050e0008d4c827b000412f413b80024f32099c0010d3104c600086a48247000434f411d9c262f6412c8d2a8233317407e80528223126421281e280db000c088806d29f6303a036c0030222046433d810500da26f4625406d8f821e5c3dc87e500da000c0888b8f185619ec08286270412312c47a84251d12307427c8e9f02ae3162088c67b020a04642c9948700da53ec08e81ef09ee044208ec06d0cf6041408c859304124ddc1b694fb023a048c5f895ad173d048e036867b020a04642c9820926ee0db4a7d811d0a4602ac540831909f2335208ecd91177627a46544119a90e000c6388119290e53ec675411985da521c9bb836d0cf6082403681051cb62fbc0f781192bb104465278b9f00562f9a055c1ef28122e02036c2090c4e199c094854109f210c42e286451dd64deca438b090be64ddc017867909ee115c1dc93bd023a53ec001811b0cf604140368111128a1834055824d003a1c12088cb7116ca28dc0888b16823b1c4425e827a823310947004117837a2dc2082c10501d50446aee94d71929042e34b80171b19042634b8d8c820b005c15940eb9bb24dcc57584f71c8a13e46ca800318ea38ac080849f005e53ec67882ed0c8604b419f94df0e721b943ce879701d503e6080823081ef13a4ac440f3889e18ac4d740f1a1fe0a04141925a807f13b409f403189d600fc018835d0c56189c27d40ef881e564c59d40a5a086422c2b6909481130a64196408799ce109c1b24085a6ce33ca041c0551cdd019600b817d077600947188e0b0152396440a91330f2a056c3c4848d01260682029caab0d2a2bfc03280832b8e014a032c69515fe015456580030072019454482ed002e2bc4574862f0c9e19345718013094a31a455e408390ba031a032c69502462bfa025d4870025003e78f82028003000434b800f00020214044806510ea005c4ac80031186012c00a88fb0cd22504041889f12c203c44a38bf701dd020e041808712c611d4ace404b8002029471380031186005c4ac806510ea0004042808912ce041476d889f0fbe012c4b087ab128e1a4c78880ee801f003c000804d06e623ea078c69300010196032800e814b1a4c4ba40658002060400b8959012a036c026807d03ca02140438f150d2624744ba83db0172194434680a512cd003e00188c28003000441a80031186003c07b80650dea1cd43bb94fb11f5019600088350006230c041800f01fa02140c84001800201940788003112503c6032800110460194000800f01ee021404181bd01fa062c37a87350eee53ec44a406581ee019407880f30262020c043896308ea2cb2079d4fb105903c6032800f01ee02140418087037a00bc07e95b103161bd439a877729f6005c48540658006003c07b84f7022e13e4469400f81e6003c43694fb01ed003e079800310d221d400088650106021c00784811701003e0f780171105000607b84f901ee021404480650dea1bcc39a936f0fca00047888507094a13dc4dc400181ee003c001800101e621fc4a988df1376273c08189271e460ee4483838912310196001800101e6021404180f100ca21fc46f8f27137503c60798085010621d44618f27128d019600180f3010a020c032818f022206f44214065800621a443d80f11039003e00080f3010a0224041800f13ee22444ba80f9139a128403240f981ee003c079889112ea00044fb80850112020c27a89df094a019622c81bd10c5003e00b800101f2003c03281090d2a0214044808312b20474085410981ee189c4e18085011214243d68751077a0ee434a88c3139e2472032c6951281003e0078085011201943ef87ab02123c442848695021703dc4a384f51299042600080f98d2a254a032c0f700020194084801701f10426042808913d63c4428489c509e6276207cc08501123b6c4f08f110211019607b80f3010a020c3d686fb002e019476d819109f2000ca46400f81e61a5443a4001801e015400081e911e5000602a80f9001e24e41dc830d01ee03cc08c800081f3003c07980f900aa224207cc0f709f20154007808501062734085874f0df23c9c07c410b801e273c07cc00311e5003e00785c101ee189c0798119010a020c34a887512be04cc48e88c3139e1d3c37c8f2709f2251a007c00f00cb1a544b3400f81f2003c0328085010e042c1cc81e91185042e0f488be80cb003c07c89cf0d2a2472007c0f900ca0224043874d0e9e1f7437c8edb0b5a12240f4800f002e238a007c0f7010a020c793800f021313e44df406581e6)))) (q (q (ReplayFast.packedGroup 6 0x18600484f32a9a02542cb80150cb6271c06186610ffe1eec399806b084a3a7c030406b99463094ace8bb480c353b40778c2f177e567465640518d2e32ac0018c2d0cb6339c028808d1d16015427980111b062a9403094871b2d018625286370b2a05848884051812e3a2a008c01700a23634004806b00a232a40018c2b05da004403680eb00c22a8c01780771b0201e406094df0e7e3a7c05e8d0a80ef13dc00840518006014403b801718dd01de043801080a31a5400880eb00da01ac028801700ee01e627c801080ef0044075806d00ee191471284f70202053471f40778d2a0044075806d00ed01aea7d80118176005c08493a5020a02ec035859500220184075809717d6000c03c8117177630ac06b8ca880d701849d280eb0176025c035810a8023042c0088061274a03ac05d809700d700cc10f4011801201849d280eb0176025c19c8015058a0eec2ef8beb00f2157c0a5810b074a184c1488a0b0e420a3c008806b0d2e01849d280eb0176025c5f580030ff62eea085c10b0175045e34b80ba81df221416d40bb8012364c34a80eb0cce02ec094806081774dcc0018c73017634f400b8e5917e607bc701867b020a109403c859b0b26012a03cc00300f103860048e9e8177002403080171d3e3962058c42501190186030807700c22a8c058808700a502e6213808c8163018434b8aa280c30234004802f00c202c405c80fd0176364c00b8e5901c2380ca8a8d3d0cca1a5439b80eb0f7e26f402540e180c202ec00b8e590162364c0de80b901fa00bc5f981ef063a1ce437c82e51c0502ee08580b1017203f40178095008e1ffc2c681e500f902e6030800318561a5c63940b180c223c45a1408780da1a54075406189ee018404384f9017206f45b280b12bba53ec59540b989ee018404384f901620304aee94fb1951021e08b8d8080c302c427c80870006046c27b802f22ca018470c80f90dca05641c48cdf05da54e4230917080c3000c01784f9023602c4043916501760184039838901721b943ce8155025a049c0958ca919aa2caca6b94cb17f651ac24f878f0f32180417886fb01c205b437586f102461ed421f841f080a563c2498758817700bc27c80b1010e056437294fb0173021c017873327fe1a6ca658cd4816353ec00184f718ca30ac58b81bd181e04b427c802f18b204d45ae943a810f03f40808b6480ef005c5724051802e33a2018c03100fa3c7c05c8b9d00ee08dc1244031816200a619c801506560ce404a8e8a8033000c673400980a2021c0148031003219d4313862b0c5a091418980bb184203bc11f80090ce6006433a82ad0c52189c0928ebb1d863b2c0028545050a2fe2077c62b0c5a046a043c029006219d4122816500f900a601486290c4e18ac0468f7108623da445988590bba0972028c019023d00c631586290862021c0be808d02e601442308f210c5618a4313808d10b2025c230845d0c123e5c0188eef028e1a4c1098af280a301440bf849b09263e440778f8682ff3c6400c8f5900c205fc7c88f8f004203443668f7482ff0064339951880a30144046417d82e63e8404686290c5611840bf411f8ce617da043c08d023e021c046817302fa047e314862b005e047a043c62d0c52189c315808682ff10c47c5417d88c23dc20b9c6270c5613ec0b986290c4e18ac410843d011a10c40148e8d1d0e05f450980db008e15bc23341738c4e18ac27d84eb0c5218ac046843102e63a620bcc695018105deab4815c80a301c4028817382e60a7c748417388b6117c746416b8d2601ea0b4caf30d2a2a9208fc4311ed100a631380c2803319d431586730c5a279400c802900425974356811f0249059e44b83e305223d947b38128817b18ec1e8937c811b005c00181690d2a0acc35780bd29f613dc650808d045e57740b3416985661abc15980bd29f613dc662808d045e577427c8dc682cf13e4060416586261fe40d240bd802e24fa015c0971c6213dc015809729f638c2015c0551c4a386c25280971c620acc568800318b6189c00d8cd7027e0bb40968643290e115c716802b01d2111405e91c88057335c1598ad11c5a00ac70d4163809a073204bc16500aa006c00b8163008e20143ee80970d2e059c23c83d7123e256c450894327c625520b3c01b107d025e00d801700060f0404b883e81630254058416582ce011c3ff87bb002e05a403e81e5290e0acc0b28ced051105a669181678036058e1d2801482c31e6c39e82ed0e3204b41a6856b09c5057e017959c81eb148c2948e6a81d3199c07480f481e343fc078827f221d055e001866702d63e8a0a9d4cf02f6323a052c6e90149053e1ab829482732afc0fa930e8143028400b8e46814336140a994fb1bf202847288139012a004c02a8e41041239344b284f91c3904e60508e510cce04e4495815e82732fa400b8e471b0a057c313800318ce53ec6708b2d0e621f9409c8e4d1d1234cc56f8e9f029e2dcc07e815682733614104813882bf3cfc009415786de4d9c70e84f902a71a5c009414f9c82015409cc6951ca1039e4fc813881bb1a5c060c0c11af2005c6bb802f02a635f40018c271aa603742c282ed02ae329206ec14f05d2054c6be85c5002e35dc0f2815f002a025406e83c1042206e413380e71ded057e00b8d771aa603046bc81531afa055e02387ff0f76) (q (ReplayFast.packedGroup 6 0x26c204cc01516bd025e00a8c32812b005460f4085802a32c2041c015178501f600a8da880f7005472b406d802a34aa030c0151269012e00a8c88808f00545a54019802a00646d2401b8b26023200cc00311ea011c00d946f002a000c47a804700322e1467e804b1c720bfcb0387390f2e01549bf80108097005400188f519fa011c00d805509e6004472984a5002e01dc0048bff2a0e03d40254047802a058a00dc015000623d46a58019170a015408c80108033005c00a8061008e352c00188f50032006c5ff800903de05ec398873d0e76014c00a80550022000c47a8d4b05de287469f8e53094a24ec2d88cfd05fa004a032d5770119018600a8da4808f01dc00b8015004a0022022c171002100c62568010802b005c0228031002a348c7454031802a0a22011c03d02f600e200ac023002a0134036401580c2005403e8023078203ac2e282e912c258fca1b8c17278900560f280150046018406481e50062025406d80470ffe1eec058854e802b000c12e8015008e1ffc3dd873300c900c634b82d10d2e01840118003184a2fac018807b1a0900c6011854117d600c203dc09500fa0ccc023406180460184036c01501f60252030c65b012e3bdc06d80470ffe1eec03081e5012e074434b82d080c3011c3ff869b011a01b4030801080db008c03e83c100d9018659380dc8067142c0084029839e0042011c0610006008c06d804d00661a5c0148bb50d7a3092011c541004500ce2a087ff008e008a014c0830cb61f6403d8003012e015427980330186004401485cf094a021460d8b8b185e4f8c29188f50d8e389c6024085810602145d48bbf05de56f2042c7330d7a07bcace80db0b2205ec64c407b8e66020c11686932a3601eca118d1480c3020c00183c3012a011c3ff87330f76036c026865b00fa07949fb80850a92153c3008429062a23d42f48060810b025406d804d00fa079402387ff0e661eec2a48601062a3952041c0830776021c01240838a8200c4a8d809501b6196c06180470ffe1af41b140658d4e0262030c0971ded015e0018c7c804f108c046401b8cce02ea00cc30d065d003e34a826e8013366c6d9800f0ca2014c0018c7b00122df407e8d9b037a006433d808300223d146a083db0d1d003e029800318f600245be8d9b19e6003c16f8e48801f000c63d800916fa014c67987770e721be439b87dd01fa366c0de867b0106202c2798011031a17242ef85e300c213fc5e78e6a801300246a0805700360eec013800f0521009e00180850012350402b802700ca3924054805300320924679813f1291006e004801b1a81002633380bb010a2814691838f003233cc14880e91c92193c5808543018a02a400492b081d3366c1e38bf900a6000c63d808f127639ac39f83a50e92184c18140a181fe2f44a1d408593a6020a032c3bb010e01dc98f84f300c9006e58e83b90cda000c63d801900aa37b405d80111c62006c5be81030d1e0f6c042406d8b8a035a02bc5bd00f1008602a802109ee13e400192e32676046c3fc86450d1e2c242f98667002e521c2ef85ef00f253ec9bb81050fee03cc0504021a9f61914584802100da17cc27b84f900ae58ecb1c80a080af015c0d240d383de0c7202bc3bb054d0086322868f09ee4ddc68b80d3004213e400180e911aa015a074c4f9000600e40178b090be613dc074831d03ca0282074c05509f2004439c879726fe211402b40218702008402b40d3a6f61e34063406d81a601b4122937680db034c10084f90006034c333806d021210c4074410987825612074c4f9011a09f400180e9291a04242c994870899042600184f9291a046c27b86450d1e4ddc68b8381005a00e2074c4f90006046c27b80e9011a32d47ee919908ba467a074d48708ad034e174821b01a60a8c0638bcb26f1034e27b84f90626028602a8645290e53ec074824c806b00bc014cd650216005c6c1802902122ee401a80a129f602f46538aa11682034c04640358052017c6c384f9011a00d4060824f1541042600b8d83005207bc27c808d01820c6455040299b122a8408480171b06196c014810b800630a2014cd890052005412e8d87008e1ffc3dd947301623592014cd89005200bc33480330176038405085cf177234242c8810c806b02342cb84250b263624050800300be53ec69382e92872521c6148d87194e17241b6852505da2a8403b8d09006a0b5c1f695d904aa0794151821106263c041c886d28213025cb3340298cb6030c5a086931b16000c00b8c29005200c407e8ca71a124e2402340098012055a074c00901d104160048eb081f700244e340ef80120bda075c0091385035e004963c817b002461840bb801204a2043c009058901e60048e0880ef0024a8a406d80120a82035c0090cf1018608d8c2101860a448c540518c861caa022c01700471a5c028808d0b2e025432d802300aa018403580c3126e000c349866109e625c46598d71155a345461a87ff0ffa362c1768425161a166c3dd873d27d204b421094ed008a03ec0f583cf069a204c098406b804601540b5808d00a20304011805500c2165c1bc40618c6218dc6594023811a01442cb80110046025c0608b270f2e201c349807b021e32ca011c003001202340288095002a271c2cb84f32a9a196c06186610ffe1ccc3dd8061012a01ac4de80232655) (ReplayFast.packedGroup 6 0x16c041800900aa043405894bb0032016408782ef002a1494aec81e50062172405f403185d20fb4110825500620a8c1c88f0109a9020e17485c5003237b40438139278901f602a8fed008d016e001812b0012016c02a80ed29760274086405b80aa01dc08b40478006030c02d80090032016401a805500fa031404180770162011c074809705de014c07e83170e6e1cc43df873d0d6e021402480928107006402d8055018a01f402c803500520f0431d80bb010e033c521801480b7020c07680c50012030c00180970162016a041c003001203140418097008e027604e80b103de014c06180fd2b6204f4a26815680f7006402c807b079203aa045c02900aa002400c8059002604d40458ba08127004c09a94ec80df035c004405b81d20bbc04181ef062a1cdc3df830b018e004a014c06f01260bbc01480d101da030c00c80550012016408780fb12c2047c00a80cf0a4a0434058846f019a012402d4093805203b402a809281a300a40768055012601bc177800901ee07bc06180d1002a576408e944081a3015400c805901a2016c01480ed1ab9034634a80d081af004c09a8f7c81a303dc037800903de030c01480ed0032016401a80dd0026031c05880c4818f0bbcaec8d5d002901be001812a8053030c01485c5003201640638105006a0ba406e806f0025031e01480550b8a006402c869501ea0ba402d806f8bee019e2f280c6809356340fe81e502a900a602a811700aa52ec02a810d001202c401480d7013a04c403380550012006402c810f024a01bc33e8681009204a40b084691412005429280d10519035e04e813100aa002400c8059021e04940378031009211a406b815b031e1bd437b87bd08e2153498e828b0a42005412a8e78805300a4098409580aa2e4404a800882630154a6d8b9117c2027400c805900f601f40048125016201bc0188131002a149498e8ccd051a1f0423483f90df2356c06b4131801200640588055024a016402d809d026101be00480b100aa049404e806f002a037400981319412524c23482551e4a27ea014c0550012006402c80f7021e52ec092810d016200a4037801501ba004c50484690a023c5c4fd4029813a18ec0588029009211a40988015141203740094131a63a1ee43e188110e4a0522024c01901621a544fd878702ca000c04b4029803200c404e80b10d2a19fc014816302b611a4a1589fb199a23443c387830c0200540b287e5072e16f404b804901d102560f781308097000c0258097079202520b2c0312b6d05860048013026a05820b1c0310065058606e8ba082b30c3c1ad4019803213ea0abc01305560052098c0030095006600c813080b3005c27a805882ab576400a4153820204f207bc055022d004607b801081330264111414d829a46320a8d22d107a476a0a6c14d230a027c8c381270daa3f420a6c11d08ae461a0a5c0b90c0d052634385a3051501be2928117024a043403794ba828f1a5401a4143800630ba09ec0d3280a0c2a09ac01300360022040c4fb01024dd2098c017001104ae02a9348811b119404641298882023203ac075011901ce039808c824f117c046411d88b6023208ac46101190376222808c81b713f4a1b40118a1a004206bc5110021033e3358010819b18ec16440c988123e9a015c02b1c6502a633380ce80c7018c0a1400d805e003204cc541042501b603680db2bda148c08a40598032002202ac0990042005c004832b002a149406b80550022000c05480db2bda037427980c9024e01b408e80cd009a0162066c06d05de12940f780a90a4a106432195c32ace103438f874b0e6211cc143896324da59540a980cd036204f2093c0550022008406b80dd09e6032425280992bda000c06d801700120cac00a8525018a541ca37841881bb035c01080c50042005c004800301ae036c04c95ed03de0372076c0e100110376010800301ba036c00c80c9040a014a04cc6670176015401080d701320314001886101b6004403b806d024e317206bc0550022008400b800901ae17242f185df0026005423788d10fb61ef44de808c81af008407680d7002903b602a801108de008400b80090d16193407680128217004c00b800901db39ec04640d7874a16f402a8e270bbe184c3268a0b0b66004c390934f01860a4409740a381da37b200cc019011a150405180551602202ca4384f3002200542e480130216164c4c1868901b9028e00c808d09e63bdc02980c306320d8a049cfed01d100660468541003216f45808125022e028c27980fb01ae3bdca5d801102160d8c0928117020656d4174816f0f2a004c3df8150803300540f2808d0252049408b85c50146035c00882e9054a0ab412a809300320432094c015011a150400180551016521c27980110b92004c2c981290216260c06d81ef2bd904a604694870026164c02a801109e6199c2a080bb00ee4ef4a1b810b08622542093c0fd00a504960f783628033149423793e1084a10ea00ac01926ad002600a8008823f00540b3411d802a0472029c01500a5046600a814880270054009405b802a016a08bc0151341043e00a8270821b0054a59410b802a2162076c01501d9042600a8896820b00544b740f5802a2892079c015143d03ae00a8d3481d3005468940dd802a37d206dc01518a5032600a8dfa818b00546b740a9802a))) (q (ReplayFast.packedGroup 6 0x301401c80c100aa30d40268035184a01943c7873d00ee01c460d4033819e02ea017c06100422dba014c0610051009e0018047180a04b401a4015837a0052011c06102f1007e08a9170803b000c0774019802e1a540168aa48027009c080805c80231a54008855f0b92004c023800317be30142de80171a4e17dc6558b99003a007c00d81ef24aa15b493840138022157c2e4804717be16f40114011800600442e588f50b7a0ce42af867b0b9217dc011801f254e1a144bc80e680231a5400c856d0ace00bc008852305da18e42e480130d0a0d1401987f10f3a139c01a805900ea014406040338066030424f803500ea0142019c49d00b200d4252803280271a5400c856d0ace00441768639010a1cfc3b8801300be00d4034849f010d01a634a80110032159c2b680850ee218e4176873f0026017c01a879d0cfe137a02fc52305da18e402c80c100ea1d8402c80c1042e148c176806903e2017c02e4069857201a2042c6950032159c0088085010f018406040858e660bb431c85230fe201bc2608f5080eb0164031c0b90181017e06f8101093e128c09980630d6602cca3a808c80331a54017801105da172400c80c1017201461868d27001e017200cc0110036148c176863900b200d406e85750f8e1f343f886b1093a129400c8685006700cc988402f80220bb431c815f03de1cdc39887bf0e7a3df42b386810031004619c85cb0abe19ec2e48695002e36642de85f705ce007c00885670ada008c988868507ce039a011cf5f08aa104c2d94011802e1a542e485cb1b3219ec2de85f7003e0b9c00880230d0a4a92011c33907ce4a5a008c0170d2a172401785cb1b322a942de85f7003e008c00e801105da174c2ea855f0aca158404281ed03ce014401a80590182040402f805c80a30bb431c855f09ae014422b873f014a4a9c3f880750a32129c254813a810b4094929932d022a4942017c5c90d2a005c6938bbc8023005c4ab400b8022002a00ac02f0029020e0178152810300bc06a407f805e028203ec02f015901ee01780b480f300bc05b4073805e034a028c02f00a101c601786b6800300bc00040438086002a037c02f27fd01a601794ce80bb00bca9c404f805e537a022c02f29ad01060178ef8807f00bc332403b847e002a01bc07b0015008e123800a803f08ec005401d8482002a00cc02f0691004e017834a801f2e2c0808a44801b00bc011400b808e002c01f80728017004c017804d08ae0184001800b001e01542f88019001a041c01d400d80060184005800c80330184001800b001e01542f8804d0032002c03091db062601c488b804100fa48b40a08189035228cc01381dc8033113406e8146801f000c030800b023601340a6400b803e0074009806102ee007c01b8061001600640fc83428017007c02e8013005e013400e800f006e0534039861703020154022800b00f20eec1d6855301110066009805507c61c1403c83bb00321d92022d06323ae07cc914400f803a007c017804d0026027c0c0806100060d1c0a78bb101920394022800f0661007e009804d003a044c030800308ae01cc30980bb009e007c1a395a704a20572027c5590aaa58e433b9584803f00bc00f80610131007e96e92d7024e419200ec02f0daa0c4c0308003003a0eec03f401d809e4ca400f804d00c202041c182d9003a1fe4121823d00aa0f8c189800300fe01bc4c585f3025e22b492f9115028a4ab41418a52809f01541f1831300e2018402680030ff201fc994804f0782007400f933f00d20b5c45480f104f216fc09b91d925b6137403e4069809a475c930814525a601a4967407da5ae1b5483340338e5200ca02dc05b0389017e05c833c8013017c004402d805a002203dc663001101ce9ba800880df0f040d2806b014e0a72036c02116cd004600483891dba0042033c0211629018627c800880b71a544f74021801205e4010800318c6011c66e804b01820b7c56c405381821a54015404b8096013627b80088097002406080211fa9012602a8e22808f53ec004403185de0bb464f4029822212da00ccdc90349005608080f90391004ea1c8008801f049c03981508013005c023802900aa002400c805900b6003c1e281090096013400980531396028c030803107920bbc5f080b100920052030c01305d2006400783c500a6272c6f6805b00c204d40338c5080a7006400986690146016c00780550212011c014805903fa04d400ac457002a014a030c04700aa03d41e48060802b06f4922401380b601540078109009a0ce4025804700f6000c0148009023207bc00a85a11aba004c09a806f011601b435e87c301621e7439d859b062a0d84a88401580aa016c0078119008e005434a805500b6003c025804700122f8411c80b105e9003e0018055269200c4061805b008e0154004810d0d2a02c40078b91012a0bd42cd80151aba04d2007c055001e002408680b100620bbc00c80c300b603ec4b0811f002a033c024846f021500c602d807c801f016c0018055008e04ac7f68003008e0154007805b0006011c02a8009021a1a54058803107862e4404382f5002900c602a80470d2a03cc004810d016252ec00c8059021e0bbc17480310b4205bc009813509b2148c2cd94ed2ac207ac0f887b90f8612a425387e50eba1cec091809b1cc61c5c13083fa8063) (q (ReplayFast.packedGroup 5 0x2bcc72580472bba33d2000c0070012003c0008033008e036c05480ba8003003434a8007001e0024012800b017201540028047006201740808afd14b2217c000803c80170154003800f001a00140238009004e004c00f8019002a0134070802300420044047807907820072003c00d000e002c02a86950035002e02a8047001a1a5400280071cd233ec0058af8804f1a54006402380c20122010c0610e35007e0308ad8803b01845f2401b80c238da00cc06119b900560308e3a80270184015401180c234ba007c061001e10c4002800d0236004401081030172004c02081ef0059004e030802102060052008c055001a011c008877d00aa2d8400280130d2a0bb4598401180aa1a54017400f801a0154008806102365234036800d001e0364030811b291a10c40068015837a45a2007c061001a001404c81bd003e0052006c0610032030405c800d0036013401a93550f321cec0308005008e0d0401f807700de322a006c0610032030405c800501c2011c026803526aa1e543cc87890e7600742438469015202ec0118101001e07bc006402380e601f200ec061018234140228a9c8037018400c80c1000a011c1a0805d00820bb40f78b9880332a9403080c1000a35a400982ed008e32aa008c69516fd001e002801105da001c00d80190296018429180550182008c055802f017a2f9200cc01900c2012a00cc0070036001400880b900f600b40038011000a002e08082ed0015001e0038055002e05a2003c061002e014c002801100aa005c0038019009a392a00cc00500221a54003804d0069001e32082ed093e04b406e804f000d004602a8047002e004467a869519550046023801100c201540bc8cdc8023001402380550172006400d82f900210066041822514ed004602a804700322a2a005c0b900b9001603080550016004400e811b015e024400580050d2a05d200ec055002e002c00e80e10d2a015a00ec061002e00a4218804d008e0154005805b07c64bd47bb8037004e010c947801d25de15a478d402780c2015402383e300b6005c01484310022013401c9235004e19dc09f80cb1156478a013c061001600e400b802900aa011c1f1843100b648d40dd81bf0012157c0268f7725ea00440358121256a00dc7bb8047003a4bbc9798127092e41c40d5803b251d004605e8061009a00e402380550016019c0088c1918da2c840de807e80231a54005c0610072030402c8047180a015461a863d00a22e2c00b8c2d009a00d401380110286002447a808101c60384588811b01fe0564005843122910046291801b002203742a38f790ae10166030801700c630b2028c061008e) (ReplayFast.packedGroup 0 0x6005c026800100aa002c002800d0d2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39277 : (runProg 6 (evenMask 217) (s39277,get4 s39277 0) p39277).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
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
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h64 h76 h79 h84 h96 h104 h108 h112 h116 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u111 := (R u112 (R u108 (R u104 Z2485 104) 108) 112)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have good : Claims4 f s39277 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,Z6767,(R u1 Z4 1)⟩,⟨(R u84 Z903 84),Z4680,(R Z7295 u80 80),(R u84 Z903 84)⟩,⟨(R u1 Z1666 1),Z5309,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2946 57),(R Z5727 u102 102),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z194,Z4092,(R Z6860 u111 111),Z194⟩,⟨Z1079,(R Z4805 u76 76),Z7588,Z1079⟩,⟨(R (R Z1921 u102 102) u103 103),Z5410,(R (R Z1921 u102 102) u103 103),(R (R Z1921 u102 102) u103 103)⟩,⟨(R u64 Z3220 64),(R Z5972 u80 80),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z456,(R Z4328 u102 102),Z6973,Z456⟩,⟨(R u121 Z1274 121),Z4921,(R Z7796 u116 116),(R u121 Z1274 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5508,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3471,Z6264,Z3471,Z3471⟩⟩,⟨⟨Z652,(R Z4484 u100 100),Z7112,Z652⟩,⟨Z1413,Z5047,Z1413,Z1413⟩,⟨Z2658,(R Z5617 u96 96),Z2658,Z2658⟩,⟨Z3670,(R Z6596 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3982 u76 76),(R (R Z6791 u80 80) u116 116),(R u65 Z24 65)⟩,⟨(R Z942 u20 20),Z4730,(R Z7427 u80 80),(R Z942 u20 20)⟩,⟨Z1715,Z5339,Z1715,Z1715⟩,⟨(R u121 Z2962 121),Z5759,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z269,(R Z4204 u96 96),Z6889,Z269⟩,⟨Z1121,(R (R Z4829 u76 76) u96 96),(R Z7621 u116 116),Z1121⟩,⟨(R u57 Z2089 57),(R (R Z5431 u96 96) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3322,Z6032,Z3322,Z3322⟩⟩,⟨⟨(R Z492 u76 76),(R Z4376 u100 100),Z7003,(R Z492 u76 76)⟩,⟨Z1319,Z4951,Z1319,Z1319⟩,⟨Z2507,(R Z5527 u100 100),Z2507,Z2507⟩,⟨Z3531,(R (R Z6342 u80 80) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4530 u102 102),(R Z7161 u116 116),(R (R Z702 u80 80) u110 110)⟩,⟨Z1476,Z5216,Z1476,Z1476⟩,⟨Z2719,(R Z5645 u96 96),Z2719,Z2719⟩,⟨Z3722,(R (R Z6702 u111 111) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4010 u76 76),(R Z6815 u111 111),(R u1 Z40 1)⟩,⟨(R u84 Z1007 84),(R Z4750 u76 76),(R Z7468 u80 80),(R u84 Z1007 84)⟩,⟨Z1770,(R Z5358 u100 100),Z1770,Z1770⟩,⟨(R u57 Z3033 57),Z5791,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4262 u96 96),Z6907,(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R (R Z4849 u76 76) u102 102),Z7667,(R u7 Z1148 7)⟩,⟨Z2145,(R Z5450 u100 100),Z2145,Z2145⟩,⟨Z3373,Z6124,Z3373,Z3373⟩⟩,⟨⟨Z547,(R (R Z4427 u96 96) u102 102),Z7041,Z547⟩,⟨Z1349,(R Z4982 u96 96),Z1349,Z1349⟩,⟨Z2560,Z5575,Z2560,Z2560⟩,⟨Z3575,(R Z6440 u111 111),Z3575,Z3575⟩⟩,⟨⟨Z779,Z4571,Z7205,Z779⟩,⟨(R u126 Z1546 126),(R Z5243 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2807 126),(R Z5667 u100 100),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3782,Z6725,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4046 u76 76),(R Z6837 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R (R Z4787 u76 76) u100 100),Z7523,Z1046⟩,⟨Z1834,Z5380,Z1834,Z1834⟩,⟨(R (R Z3095 u44 44) u58 58),Z5833,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z410,Z4284,(R Z6938 u80 80),Z410⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z4872 u76 76),Z7748,(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2212 u44 44),Z5476,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3428,Z6188,Z3428,Z3428⟩⟩,⟨⟨Z609,(R Z4452 u96 96),(R Z7070 u80 80),Z609⟩,⟨Z1388,(R Z5011 u102 102),Z1388,Z1388⟩,⟨Z2614,(R (R Z5597 u96 96) u100 100),Z2614,Z2614⟩,⟨Z3621,(R Z6528 u116 116),Z3621,Z3621⟩⟩,⟨⟨(R u65 Z856 65),Z4627,(R Z7255 u116 116),(R u65 Z856 65)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5273,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u120 Z2855 120),(R Z5698 u100 100),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3809,Z6748,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3864,Z6771,(R u1 Z12 1)⟩,⟨Z908,Z4692,(R Z7301 u80 80),Z908⟩,⟨(R u65 Z1692 65),(R Z5316 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2950 121),(R Z5739 u102 102),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4108,(R Z6866 u111 111),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4811 u76 76),(R Z7594 u111 111),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1946 u40 40) u46 46),Z5417,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨Z3255,Z5992,Z3255,Z3255⟩⟩,⟨⟨Z472,Z4346,(R Z6979 u111 111),Z472⟩,⟨(R u121 Z1280 121),Z4933,(R Z7806 u116 116),(R u121 Z1280 121)⟩,⟨(R Z2321 u61 61),(R Z5512 u96 96),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3500,(R Z6288 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z663,(R Z4495 u100 100),Z7131,Z663⟩,⟨(R u84 Z1429 84),Z5056,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2662 u116 116),(R Z5623 u96 96),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3675,Z6608,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3988 u76 76),Z6795,(R u65 Z28 65)⟩,⟨(R u84 Z947 84),(R Z4735 u76 76),(R Z7444 u80 80),(R u84 Z947 84)⟩,⟨Z1729,(R Z5343 u96 96),Z1729,Z1729⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5766,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z294 u72 72),Z4220,Z6893,(R Z294 u72 72)⟩,⟨Z1126,(R (R Z4834 u76 76) u96 96),Z7633,Z1126⟩,⟨(R u57 Z2099 57),(R Z5435 u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3327,Z6056,Z3327,Z3327⟩⟩,⟨⟨Z499,Z4392,(R Z7013 u111 111),Z499⟩,⟨Z1326,Z4956,Z1326,Z1326⟩,⟨(R u57 Z2518 57),(R Z5536 u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,Z6362,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z710 7),(R Z4535 u102 102),Z7179,(R u7 Z710 7)⟩,⟨Z1487,(R Z5222 u96 96),Z1487,Z1487⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5652 u96 96),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3738,Z6713,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4015 u76 76),Z6819,(R u1 Z45 1)⟩,⟨(R u84 Z1017 84),(R (R Z4773 u76 76) u102 102),(R (R Z7477 u80 80) u116 116),(R u84 Z1017 84)⟩,⟨Z1787,(R Z5363 u102 102),Z1787,Z1787⟩,⟨(R u121 Z3047 121),Z5805,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4267 u100 100),Z6911,(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R (R Z4854 u76 76) u102 102),(R Z7695 u116 116),(R u71 Z1163 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5455 u102 102),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3384,Z6136,Z3384,Z3384⟩⟩,⟨⟨Z552,(R Z4432 u96 96),Z7045,Z552⟩,⟨Z1363,(R Z4987 u96 96),Z1363,Z1363⟩,⟨(R (R Z2582 u54 54) u58 58),Z5580,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3591,Z6460,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z814 1),Z4583,Z7220,(R u1 Z814 1)⟩,⟨Z1557,(R Z5249 u100 100),Z1557,Z1557⟩,⟨Z2825,(R Z5672 u100 100),Z2825,Z2825⟩,⟨Z3787,Z6732,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4059,Z6842,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,(R Z4791 u76 76),Z7531,Z1054⟩,⟨Z1871,Z5386,Z1871,Z1871⟩,⟨(R u126 (R u121 Z3155 121) 126),Z5856,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4299,(R (R Z6944 u80 80) u116 116),(R u65 Z422 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z4881 u76 76),(R Z7757 u116 116),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u108 Z2219 108),Z5482,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3443,Z6208,Z3443,Z3443⟩⟩,⟨⟨Z621,(R Z4456 u96 96),(R Z7074 u80 80),Z621⟩,⟨Z1392,Z5016,Z1392,Z1392⟩,⟨Z2623,(R (R Z5602 u96 96) u102 102),Z2623,Z2623⟩,⟨Z3645,Z6538,Z3645,Z3645⟩⟩,⟨⟨Z871,Z4634,(R Z7262 u111 111),Z871⟩,⟨(R Z1605 u79 79),Z5280,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2862,(R Z5707 u100 100),Z2862,Z2862⟩,⟨Z3824,Z6752,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R Z6780 u80 80),(R u1 Z16 1)⟩,⟨Z917,Z4704,Z7337,Z917⟩,⟨(R u65 Z1700 65),Z5321,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2954 121),(R Z5745 u102 102),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4119,(R Z6872 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1104,(R Z4818 u76 76),Z7598,Z1104⟩,⟨(R u7 Z1990 7),Z5421,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3261 u111 111) u128 128),Z6002,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨Z484,Z4354,Z6985,Z484⟩,⟨Z1291,(R Z4939 u96 96),(R (R Z7830 u111 111) u116 116),Z1291⟩,⟨(R Z2347 u111 111),(R Z5517 u96 96),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3506,(R Z6304 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4500 u100 100),(R Z7143 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨Z1461,Z5204,Z1461,Z1461⟩,⟨Z2668,(R Z5628 u96 96),Z2668,Z2668⟩,⟨Z3708,Z6626,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3996 u76 76),(R Z6804 u116 116),(R u65 Z32 65)⟩,⟨Z961,(R (R Z4740 u76 76) u102 102),(R (R Z7450 u80 80) u111 111),Z961⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5348 u96 96),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u57 Z3019 57),Z5777,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4236,(R Z6899 u116 116),(R u7 Z302 7)⟩,⟨(R u7 Z1132 7),(R (R Z4839 u76 76) u100 100),Z7646,(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),(R Z5441 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3339,Z6080,Z3339,Z3339⟩⟩,⟨⟨Z514,Z4408,(R Z7020 u116 116),Z514⟩,⟨Z1337,Z4965,Z1337,Z1337⟩,⟨(R u121 Z2541 121),Z5551,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3563,Z6400,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z719 7),(R Z4545 u102 102),(R Z7193 u80 80),(R u7 Z719 7)⟩,⟨Z1497,Z5234,Z1497,Z1497⟩,⟨Z2761,(R (R Z5657 u100 100) u102 102),Z2761,Z2761⟩,⟨Z3754,Z6717,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4028 u76 76),Z6823,(R u65 Z65 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4778 u76 76),Z7493,(R (R u84 Z1021 84) u116 116)⟩,⟨Z1805,(R Z5369 u102 102),Z1805,Z1805⟩,⟨(R u121 Z3057 121),Z5810,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4274,Z6920,(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R Z4862 u76 76),Z7735,(R u71 Z1171 71)⟩,⟨Z2171,(R Z5463 u102 102),Z2171,Z2171⟩,⟨Z3390,(R Z6160 u111 111),Z3390,Z3390⟩⟩,⟨⟨Z560,(R Z4438 u96 96),(R Z7053 u80 80),Z560⟩,⟨Z1368,(R Z4992 u100 100),Z1368,Z1368⟩,⟨Z2596,(R (R (R Z5587 u96 96) u100 100) u102 102),Z2596,Z2596⟩,⟨Z3596,(R Z6488 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z840 65),Z4598,Z7229,(R u65 Z840 65)⟩,⟨Z1566,(R Z5258 u102 102),Z1566,Z1566⟩,⟨Z2839,(R Z5678 u100 100),Z2839,Z2839⟩,⟨Z3795,Z6738,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z141,Z4067,Z6848,Z141⟩,⟨Z1062,(R Z4797 u76 76),(R Z7550 u116 116),Z1062⟩,⟨Z1883,Z5392,Z1883,Z1883⟩,⟨(R u126 Z3199 126),Z5864,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4308,Z6952,(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),(R Z4892 u76 76),Z7770,(R u57 Z1244 57)⟩,⟨(R Z2241 u111 111),Z5487,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3449,Z6232,Z3449,Z3449⟩⟩,⟨⟨Z632,(R Z4465 u96 96),(R (R Z7080 u80 80) u116 116),Z632⟩,⟨Z1397,Z5021,Z1397,Z1397⟩,⟨Z2634,(R (R Z5607 u96 96) u102 102),Z2634,Z2634⟩,⟨Z3653,(R Z6562 u116 116),Z3653,Z3653⟩⟩,⟨⟨Z884,Z4643,(R Z7270 u116 116),Z884⟩,⟨(R u64 Z1615 64),Z5288,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u120 Z2908 120),(R Z5712 u102 102),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3835,Z6756,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3966,(R Z6785 u80 80),(R u65 Z20 65)⟩,⟨Z935,Z4714,(R Z7375 u116 116),Z935⟩,⟨Z1706,Z5326,Z1706,Z1706⟩,⟨(R u121 Z2958 121),Z5753,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z263,Z4200,Z6885,Z263⟩,⟨Z1109,(R Z4825 u76 76),(R Z7610 u116 116),Z1109⟩,⟨(R u7 Z1996 7),Z5426,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3317,(R Z6022 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z488 u76 76),Z4368,Z6995,(R Z488 u76 76)⟩,⟨(R Z1312 u58 58),Z4946,(R (R Z7852 u111 111) u116 116),(R Z1312 u58 58)⟩,⟨Z2420,(R Z5522 u100 100),Z2420,Z2420⟩,⟨Z3522,(R Z6318 u80 80),Z3522,Z3522⟩⟩,⟨⟨Z686,(R Z4510 u100 100),(R Z7150 u116 116),Z686⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5209 u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2688 u20 20) u56 56),(R Z5639 u96 96),(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,⟨Z3715,Z6652,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4002 u76 76) u100 100),Z6809,(R u1 Z36 1)⟩,⟨(R u84 Z999 84),(R Z4745 u76 76),(R Z7461 u80 80),(R u84 Z999 84)⟩,⟨(R Z1763 u102 102),(R Z5353 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z3029 57),Z5784,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4248,Z6903,(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),(R (R Z4844 u76 76) u100 100),Z7654,(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R Z5445 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3355,(R Z6112 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4419,(R (R Z7034 u111 111) u116 116),(R (R Z540 u76 76) u79 79)⟩,⟨Z1341,Z4977,Z1341,Z1341⟩,⟨(R u121 Z2548 121),Z5561,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,Z6412,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z725 7),Z4555,(R (R Z7199 u80 80) u111 111),(R u7 Z725 7)⟩,⟨(R u126 Z1535 126),(R Z5238 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2770,(R (R Z5662 u100 100) u102 102),Z2770,Z2770⟩,⟨Z3775,Z6721,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4042 u76 76),Z6829,(R u65 Z69 65)⟩,⟨Z1032,(R Z4783 u76 76),(R Z7510 u116 116),Z1032⟩,⟨(R Z1817 u103 103),Z5374,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z3069,Z5826,Z3069,Z3069⟩⟩,⟨⟨(R u1 Z392 1),Z4279,Z6926,(R u1 Z392 1)⟩,⟨Z1182,(R Z4867 u76 76),Z7742,Z1182⟩,⟨Z2200,Z5469,Z2200,Z2200⟩,⟨Z3422,Z6172,Z3422,Z3422⟩⟩,⟨⟨(R Z572 u44 44),(R Z4447 u96 96),Z7061,(R Z572 u44 44)⟩,⟨Z1373,(R Z5000 u100 100),Z1373,Z1373⟩,⟨(R Z2610 u116 116),(R (R Z5592 u96 96) u100 100),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3613,Z6502,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z849 65),Z4607,Z7249,(R u65 Z849 65)⟩,⟨Z1590,(R Z5266 u102 102),Z1590,Z1590⟩,⟨(R Z2849 u56 56),(R Z5686 u100 100),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3803,Z6742,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z163,(R Z4080 u102 102),(R Z6854 u116 116),Z163⟩,⟨Z1074,(R (R Z4801 u76 76) u100 100),Z7571,Z1074⟩,⟨Z1897,Z5404,Z1897,Z1897⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z5960,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨Z441,(R Z4318 u96 96),Z6962,Z441⟩,⟨(R u121 Z1265 121),(R Z4897 u76 76),(R Z7780 u116 116),(R u121 Z1265 121)⟩,⟨(R u112 (R u108 Z2280 108) 112),Z5501,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3456,Z6248,Z3456,Z3456⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4470 u100 100) u102 102),(R Z7092 u111 111),(R Z647 u79 79)⟩,⟨Z1404,Z5034,Z1404,Z1404⟩,⟨Z2652,(R Z5612 u96 96),Z2652,Z2652⟩,⟨Z3663,Z6576,Z3663,Z3663⟩⟩,⟨⟨(R u84 Z894 84),Z4648,(R Z7280 u111 111),(R u84 Z894 84)⟩,⟨(R u64 Z1626 64),Z5301,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u57 Z2939 57),(R Z5720 u102 102),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3841,(R Z6762 u116 116),Z3841,Z3841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,Z6768,(R u1 Z5 1)⟩,⟨(R u84 Z904 84),Z4687,(R Z7298 u80 80),(R u84 Z904 84)⟩,⟨(R u1 Z1672 1),Z5312,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2947 57),(R Z5730 u102 102),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4099,(R Z6861 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z4807 u76 76),Z7589,Z1082⟩,⟨(R Z1923 u103 103),Z5411,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u64 Z3221 64),Z5984,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z459,Z4331,Z6974,Z459⟩,⟨(R u121 Z1276 121),(R Z4924 u96 96),Z7797,(R u121 Z1276 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5509 u96 96) u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3472,Z6268,Z3472,Z3472⟩⟩,⟨⟨Z653,(R Z4490 u100 100),Z7128,Z653⟩,⟨(R Z1415 u20 20),Z5049,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2659,(R Z5619 u96 96),Z2659,Z2659⟩,⟨Z3671,Z6600,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3983 u76 76),(R Z6792 u80 80),(R u65 Z25 65)⟩,⟨Z943,Z4731,(R Z7428 u80 80),Z943⟩,⟨Z1723,(R (R Z5340 u96 96) u100 100),Z1723,Z1723⟩,⟨(R u121 Z2963 121),Z5760,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z270,(R Z4211 u102 102),Z6890,Z270⟩,⟨Z1123,(R (R Z4830 u76 76) u96 96),Z7622,Z1123⟩,⟨(R u57 Z2091 57),(R (R Z5432 u96 96) u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3323,Z6040,Z3323,Z3323⟩⟩,⟨⟨Z493,(R Z4380 u102 102),(R Z7007 u116 116),Z493⟩,⟨Z1320,(R Z4953 u96 96),Z1320,Z1320⟩,⟨(R u57 Z2509 57),(R Z5528 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3533,(R Z6348 u80 80),Z3533,Z3533⟩⟩,⟨⟨(R Z703 u110 110),(R Z4531 u102 102),(R (R Z7170 u111 111) u116 116),(R Z703 u110 110)⟩,⟨Z1479,Z5218,Z1479,Z1479⟩,⟨Z2735,(R Z5646 u96 96),Z2735,Z2735⟩,⟨Z3733,(R (R Z6704 u111 111) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4011 u76 76),(R Z6816 u116 116),(R u1 Z42 1)⟩,⟨(R u84 Z1008 84),(R Z4768 u76 76),(R (R Z7471 u80 80) u111 111),(R u84 Z1008 84)⟩,⟨Z1771,(R Z5359 u100 100),Z1771,Z1771⟩,⟨(R u57 Z3034 57),Z5794,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4263 u96 96),Z6908,(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R (R Z4850 u76 76) u102 102),(R Z7671 u116 116),(R u7 Z1149 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5452 u100 100),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3375,Z6126,Z3375,Z3375⟩⟩,⟨⟨Z548,(R (R Z4428 u96 96) u102 102),Z7042,Z548⟩,⟨Z1351,(R Z4983 u96 96),Z1351,Z1351⟩,⟨Z2563,Z5576,Z2563,Z2563⟩,⟨Z3579,Z6448,Z3579,Z3579⟩⟩,⟨⟨(R Z780 u48 48),Z4574,(R Z7213 u116 116),(R Z780 u48 48)⟩,⟨(R Z1547 u96 96),(R Z5245 u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z5668 u100 100),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3783,(R Z6728 u111 111),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4047 u76 76),Z6839,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R (R Z4788 u76 76) u102 102),Z7524,Z1049⟩,⟨(R (R Z1839 u40 40) u44 44),Z5381,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u108 Z3107 108),Z5834,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z415 65),Z4291,(R Z6939 u80 80),(R u65 Z415 65)⟩,⟨(R u84 Z1209 84),(R Z4874 u76 76),(R Z7751 u111 111),(R u84 Z1209 84)⟩,⟨(R Z2213 u44 44),Z5477,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3430,Z6192,Z3430,Z3430⟩⟩,⟨⟨Z615,(R Z4453 u96 96),(R Z7071 u80 80),Z615⟩,⟨Z1389,Z5012,Z1389,Z1389⟩,⟨Z2617,(R (R Z5598 u96 96) u102 102),Z2617,Z2617⟩,⟨Z3633,Z6532,Z3633,Z3633⟩⟩,⟨⟨Z859,Z4628,Z7257,Z859⟩,⟨(R (R Z1602 u79 79) u96 96),Z5275,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u120 Z2856 120),(R Z5700 u100 100),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3818,(R Z6749 u80 80),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,Z6772,(R u1 Z13 1)⟩,⟨Z909,Z4696,(R (R Z7305 u80 80) u116 116),Z909⟩,⟨(R u65 Z1694 65),Z5317,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2951 121),(R Z5741 u102 102),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4114,(R Z6867 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4812 u76 76),(R Z7595 u116 116),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5418 u96 96),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R Z3258 u111 111) u128 128),Z5996,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z473,Z4347,(R Z6980 u116 116),Z473⟩,⟨Z1282,Z4935,(R (R Z7815 u111 111) u116 116),Z1282⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z5513 u96 96),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3501,Z6292,Z3501,Z3501⟩⟩,⟨⟨(R Z673 u30 30),(R Z4496 u100 100),(R Z7134 u111 111),(R Z673 u30 30)⟩,⟨(R u84 Z1435 84),(R Z5195 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2663 u116 116),(R Z5624 u96 96),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3677,(R Z6618 u111 111),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3990 u76 76),Z6799,(R u65 Z29 65)⟩,⟨(R u84 Z948 84),(R Z4736 u76 76),(R Z7445 u80 80),(R u84 Z948 84)⟩,⟨Z1736,(R Z5344 u96 96),Z1736,Z1736⟩,⟨(R u126 (R u121 Z2997 121) 126),Z5767,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4222,Z6894,(R (R Z295 u72 72) u102 102)⟩,⟨Z1127,(R (R Z4836 u76 76) u96 96),(R Z7641 u116 116),Z1127⟩,⟨(R u121 Z2112 121),(R Z5437 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3331,Z6060,Z3331,Z3331⟩⟩,⟨⟨Z500,Z4400,(R Z7014 u116 116),Z500⟩,⟨Z1328,Z4958,Z1328,Z1328⟩,⟨(R u57 Z2524 57),(R Z5540 u102 102),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3547,Z6364,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z713 7),(R Z4536 u102 102),(R Z7185 u111 111),(R u7 Z713 7)⟩,⟨Z1490,Z5227,Z1490,Z1490⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z5653 u100 100) u102 102),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3739,Z6714,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4020 u76 76),Z6820,(R u65 Z62 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4774 u76 76),(R (R (R Z7486 u80 80) u111 111) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1788,(R Z5365 u102 102),Z1788,Z1788⟩,⟨(R u121 Z3048 121),Z5806,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4268 u100 100),(R Z6915 u116 116),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R (R Z4857 u76 76) u102 102),(R Z7710 u116 116),(R u71 Z1165 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5458 u102 102),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3385,Z6138,Z3385,Z3385⟩⟩,⟨⟨Z554,(R Z4434 u96 96),Z7046,Z554⟩,⟨Z1364,(R Z4989 u96 96),Z1364,Z1364⟩,⟨(R Z2584 u58 58),Z5582,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3593,Z6468,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z817 1),Z4584,Z7221,(R u1 Z817 1)⟩,⟨Z1560,(R Z5252 u100 100),Z1560,Z1560⟩,⟨Z2836,(R Z5674 u100 100),Z2836,Z2836⟩,⟨Z3789,(R Z6733 u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4060,(R Z6845 u111 111),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1056,(R Z4793 u76 76),(R Z7537 u116 116),Z1056⟩,⟨Z1873,Z5388,Z1873,Z1873⟩,⟨(R u126 (R u121 Z3156 121) 126),Z5858,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4300,Z6949,(R u65 Z424 65)⟩,⟨Z1235,(R Z4882 u76 76),(R (R Z7766 u111 111) u116 116),Z1235⟩,⟨(R u108 Z2224 108),Z5483,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3445,Z6212,Z3445,Z3445⟩⟩,⟨⟨Z623,(R Z4462 u96 96),(R Z7075 u80 80),Z623⟩,⟨Z1393,Z5017,Z1393,Z1393⟩,⟨Z2629,(R (R Z5603 u96 96) u102 102),Z2629,Z2629⟩,⟨Z3647,Z6540,Z3647,Z3647⟩⟩,⟨⟨Z873,Z4635,(R Z7263 u116 116),Z873⟩,⟨Z1611,Z5283,Z1611,Z1611⟩,⟨Z2869,(R Z5708 u102 102),Z2869,Z2869⟩,⟨Z3825,Z6753,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R Z6782 u80 80),(R u1 Z17 1)⟩,⟨Z928,Z4706,Z7355,Z928⟩,⟨(R u65 Z1701 65),Z5322,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2955 121),(R Z5748 u102 102),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z247,Z4191,(R (R Z6881 u111 111) u116 116),Z247⟩,⟨Z1105,(R Z4820 u76 76),Z7599,Z1105⟩,⟨(R u7 Z1992 7),Z5422,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6004,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z485,Z4362,(R Z6990 u116 116),Z485⟩,⟨Z1302,(R Z4940 u100 100),(R Z7831 u111 111),Z1302⟩,⟨Z2413,(R Z5519 u96 96),Z2413,Z2413⟩,⟨Z3517,(R Z6308 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4506 u100 100),Z7145,(R (R Z678 u30 30) u46 46)⟩,⟨Z1464,Z5206,Z1464,Z1464⟩,⟨Z2669,(R Z5630 u96 96),Z2669,Z2669⟩,⟨Z3710,Z6632,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3998 u76 76) u96 96),Z6806,(R u65 Z33 65)⟩,⟨Z969,(R Z4741 u76 76),(R (R Z7451 u80 80) u116 116),Z969⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5350 u96 96),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u57 Z3020 57),Z5778,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4239,Z6900,(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R (R Z4840 u76 76) u100 100),(R Z7650 u116 116),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),(R Z5442 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3351,(R Z6092 u111 111),Z3351,Z3351⟩⟩,⟨⟨Z515,Z4415,(R Z7024 u111 111),Z515⟩,⟨Z1338,(R Z4966 u96 96),Z1338,Z1338⟩,⟨(R u121 Z2542 121),Z5554,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,Z6404,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z720 7),(R Z4546 u102 102),(R Z7194 u80 80),(R u7 Z720 7)⟩,⟨Z1498,(R (R Z5235 u96 96) u100 100),Z1498,Z1498⟩,⟨Z2766,(R (R Z5658 u100 100) u102 102),Z2766,Z2766⟩,⟨Z3756,Z6718,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4030 u76 76),(R Z6826 u111 111),(R u65 Z66 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4779 u76 76),Z7494,(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5371 u102 102),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u121 Z3058 121),Z5812,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4275,Z6923,(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R Z4863 u76 76),(R Z7738 u111 111),(R u71 Z1172 71)⟩,⟨(R u108 Z2177 108),Z5464,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3403,(R Z6162 u116 116),Z3403,Z3403⟩⟩,⟨⟨Z563,(R Z4439 u96 96),Z7056,Z563⟩,⟨Z1369,(R Z4993 u100 100),Z1369,Z1369⟩,⟨Z2605,(R (R Z5588 u96 96) u100 100),Z2605,Z2605⟩,⟨Z3609,Z6492,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z843 65),Z4602,Z7232,(R u65 Z843 65)⟩,⟨Z1577,(R Z5262 u102 102),Z1577,Z1577⟩,⟨Z2842,(R Z5679 u100 100),Z2842,Z2842⟩,⟨Z3799,Z6739,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z156,Z4068,Z6849,Z156⟩,⟨Z1070,(R Z4798 u76 76),(R (R Z7564 u111 111) u116 116),Z1070⟩,⟨Z1885,Z5395,Z1885,Z1885⟩,⟨(R u126 Z3204 126),Z5868,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4311,(R Z6956 u111 111),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z4893 u76 76),(R Z7773 u111 111),(R u57 Z1248 57)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z5497,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3451,(R Z6236 u80 80),Z3451,Z3451⟩⟩,⟨⟨Z635,(R Z4466 u96 96),Z7086,Z635⟩,⟨Z1398,Z5024,Z1398,Z1398⟩,⟨Z2635,(R Z5608 u96 96),Z2635,Z2635⟩,⟨Z3656,(R Z6564 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R Z888 u20 20),Z4644,Z7272,(R Z888 u20 20)⟩,⟨(R u64 Z1616 64),Z5290,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z5713 u102 102),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3837,Z6757,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3974 u76 76),(R Z6786 u80 80),(R u65 Z21 65)⟩,⟨(R Z938 u20 20),Z4715,(R Z7404 u80 80),(R Z938 u20 20)⟩,⟨Z1712,(R Z5327 u96 96),Z1712,Z1712⟩,⟨(R u121 Z2959 121),Z5755,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z265,(R Z4201 u96 96),(R Z6886 u80 80),Z265⟩,⟨Z1114,(R (R (R Z4826 u76 76) u96 96) u100 100),Z7612,Z1114⟩,⟨(R u7 Z1997 7),Z5427,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3318,(R Z6024 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z489 u76 76),(R Z4370 u96 96),(R Z6999 u116 116),(R Z489 u76 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z4947,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2425 u48 48),(R Z5523 u100 100),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3524,(R Z6322 u80 80),Z3524,Z3524⟩⟩,⟨⟨Z695,(R Z4514 u102 102),Z7152,Z695⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5210 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z5641 u96 96),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3716,(R Z6664 u111 111),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4004 u76 76) u100 100),Z6810,(R u1 Z37 1)⟩,⟨(R u84 Z1001 84),(R Z4746 u76 76),(R Z7462 u80 80),(R u84 Z1001 84)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5354 u100 100),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u57 Z3030 57),Z5785,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4251,Z6904,(R u7 Z312 7)⟩,⟨(R u7 Z1143 7),(R (R Z4845 u76 76) u100 100),(R Z7658 u116 116),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),(R Z5446 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3357,Z6114,Z3357,Z3357⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4420,Z7037,(R (R Z541 u76 76) u79 79)⟩,⟨Z1343,(R (R Z4979 u96 96) u100 100),Z1343,Z1343⟩,⟨(R u121 Z2550 121),Z5562,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3570,Z6416,Z3570,Z3570⟩⟩,⟨⟨Z764,Z4559,(R (R Z7200 u80 80) u116 116),Z764⟩,⟨(R u126 Z1536 126),(R Z5239 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2771,(R Z5663 u100 100),Z2771,Z2771⟩,⟨Z3776,Z6722,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4043 u76 76),Z6830,(R u65 Z70 65)⟩,⟨Z1038,(R Z4784 u76 76),Z7512,Z1038⟩,⟨Z1821,Z5376,Z1821,Z1821⟩,⟨Z3071,Z5828,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z398 1),Z4280,(R Z6934 u80 80),(R u1 Z398 1)⟩,⟨Z1184,(R Z4868 u76 76),(R Z7745 u111 111),Z1184⟩,⟨Z2206,Z5471,Z2206,Z2206⟩,⟨Z3424,(R Z6176 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z599,(R Z4448 u96 96),Z7062,Z599⟩,⟨Z1374,(R Z5006 u102 102),Z1374,Z1374⟩,⟨Z2611,(R (R Z5593 u96 96) u100 100),Z2611,Z2611⟩,⟨Z3615,Z6508,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z851 65),Z4615,Z7250,(R u65 Z851 65)⟩,⟨Z1592,(R Z5267 u102 102),Z1592,Z1592⟩,⟨(R Z2850 u56 56),(R Z5694 u100 100),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3805,(R Z6745 u111 111),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4083,Z6855,(R Z164 u20 20)⟩,⟨Z1075,(R (R Z4802 u76 76) u102 102),Z7572,Z1075⟩,⟨Z1914,Z5406,Z1914,Z1914⟩,⟨Z3211,Z5962,Z3211,Z3211⟩⟩,⟨⟨Z443,(R Z4319 u96 96),Z6964,Z443⟩,⟨(R u121 Z1268 121),(R Z4899 u76 76),Z7781,(R u121 Z1268 121)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z5502,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3458,Z6252,Z3458,Z3458⟩⟩,⟨⟨(R Z649 u79 79),(R (R Z4472 u100 100) u102 102),Z7097,(R Z649 u79 79)⟩,⟨Z1406,Z5043,Z1406,Z1406⟩,⟨Z2655,(R Z5613 u96 96),Z2655,Z2655⟩,⟨Z3665,Z6580,Z3665,Z3665⟩⟩,⟨⟨Z897,Z4674,(R Z7281 u116 116),Z897⟩,⟨(R Z1627 u30 30),Z5302,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u57 Z2940 57),(R Z5723 u102 102),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3854,Z6763,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,Z6769,(R u1 Z6 1)⟩,⟨(R u84 Z905 84),Z4688,(R Z7299 u80 80),(R u84 Z905 84)⟩,⟨Z1680,(R Z5314 u96 96),Z1680,Z1680⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5731 u102 102),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4104,Z6862,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R Z4808 u76 76),Z7590,Z1088⟩,⟨Z1931,Z5413,Z1931,Z1931⟩,⟨Z3231,Z5988,Z3231,Z3231⟩⟩,⟨⟨Z461,Z4334,Z6975,Z461⟩,⟨(R u121 Z1277 121),(R Z4926 u102 102),(R Z7800 u111 111),(R u121 Z1277 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5510 u96 96) u102 102),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3489,Z6272,Z3489,Z3489⟩⟩,⟨⟨Z654,(R Z4492 u100 100),Z7129,Z654⟩,⟨(R u84 Z1422 84),Z5052,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2660 u116 116),(R Z5620 u96 96),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3672,Z6602,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3984 u76 76),Z6793,(R u65 Z26 65)⟩,⟨(R u84 Z944 84),Z4732,(R Z7436 u80 80),(R u84 Z944 84)⟩,⟨Z1724,(R (R Z5341 u96 96) u102 102),Z1724,Z1724⟩,⟨(R u121 Z2964 121),Z5762,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z271,Z4214,Z6891,Z271⟩,⟨Z1124,(R (R Z4832 u76 76) u96 96),(R (R Z7630 u111 111) u116 116),Z1124⟩,⟨(R u57 Z2095 57),(R Z5433 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3325,(R Z6044 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z496,Z4383,Z7009,Z496⟩,⟨Z1322,(R Z4954 u100 100),Z1322,Z1322⟩,⟨(R u57 Z2512 57),(R Z5530 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,Z6352,Z3534,Z3534⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4532 u102 102),(R Z7173 u80 80),(R (R Z704 u80 80) u110 110)⟩,⟨Z1481,Z5220,Z1481,Z1481⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5648 u96 96),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3735,(R Z6708 u111 111),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4012 u76 76),Z6817,(R u1 Z43 1)⟩,⟨(R u84 Z1010 84),(R (R Z4771 u76 76) u96 96),(R (R Z7472 u80 80) u116 116),(R u84 Z1010 84)⟩,⟨Z1773,(R Z5361 u100 100),Z1773,Z1773⟩,⟨(R u121 Z3045 121),Z5795,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4264 u96 96),Z6909,(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R (R Z4851 u76 76) u102 102),Z7672,(R u71 Z1158 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5453 u100 100),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3378,Z6128,Z3378,Z3378⟩⟩,⟨⟨Z549,(R Z4430 u96 96),Z7043,Z549⟩,⟨Z1358,(R Z4985 u96 96),Z1358,Z1358⟩,⟨Z2576,Z5577,Z2576,Z2576⟩,⟨Z3581,Z6452,Z3581,Z3581⟩⟩,⟨⟨(R Z782 u48 48),Z4575,Z7217,(R Z782 u48 48)⟩,⟨Z1553,(R Z5246 u96 96),Z1553,Z1553⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z5670 u100 100),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3784,(R Z6729 u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4055,Z6840,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,(R Z4789 u76 76),Z7525,Z1051⟩,⟨(R Z1842 u44 44),Z5382,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R Z3119 u116 116) u128 128),Z5837,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4292,(R Z6940 u80 80),(R u65 Z418 65)⟩,⟨(R u120 Z1212 120),(R Z4877 u76 76),(R Z7752 u116 116),(R u120 Z1212 120)⟩,⟨(R Z2214 u44 44),Z5479,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3433,Z6196,Z3433,Z3433⟩⟩,⟨⟨Z618,(R Z4454 u96 96),(R Z7072 u80 80),Z618⟩,⟨Z1390,Z5013,Z1390,Z1390⟩,⟨Z2619,(R (R Z5599 u96 96) u102 102),Z2619,Z2619⟩,⟨Z3642,Z6534,Z3642,Z3642⟩⟩,⟨⟨Z864,Z4630,Z7258,Z864⟩,⟨(R (R Z1603 u79 79) u96 96),Z5276,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u120 Z2858 120),(R Z5701 u100 100),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3821,Z6750,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,Z6773,(R u1 Z14 1)⟩,⟨Z910,Z4702,Z7322,Z910⟩,⟨(R u65 Z1695 65),Z5318,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2952 121),(R Z5742 u102 102),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4115,Z6868,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4813 u76 76) u96 96),Z7596,(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5419 u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z3259 u128 128),Z5998,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z476,Z4350,Z6981,Z476⟩,⟨Z1288,Z4936,(R Z7821 u116 116),Z1288⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z5515 u96 96),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3503,(R Z6296 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4498 u100 100),(R Z7135 u116 116),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1443 u76 76) u96 96),Z5198,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R Z2664 u116 116),(R Z5626 u96 96),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3679,(R Z6620 u111 111),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3991 u76 76),Z6800,(R u65 Z30 65)⟩,⟨(R u84 Z950 84),(R (R Z4738 u76 76) u96 96),(R Z7446 u80 80),(R u84 Z950 84)⟩,⟨Z1746,(R Z5346 u96 96),Z1746,Z1746⟩,⟨(R u126 (R u121 Z2998 121) 126),Z5774,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4224,Z6895,(R (R Z296 u72 72) u102 102)⟩,⟨Z1128,(R (R Z4837 u76 76) u96 96),Z7643,Z1128⟩,⟨(R u121 Z2115 121),(R Z5438 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3333,Z6068,Z3333,Z3333⟩⟩,⟨⟨Z503,Z4404,Z7015,Z503⟩,⟨Z1331,Z4962,Z1331,Z1331⟩,⟨(R u121 Z2535 121),Z5549,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3548,Z6368,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z714 7),(R Z4539 u102 102),(R Z7191 u80 80),(R u7 Z714 7)⟩,⟨Z1495,Z5231,Z1495,Z1495⟩,⟨(R Z2745 u61 61),(R (R Z5654 u100 100) u102 102),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3741,Z6715,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4026 u76 76),Z6821,(R u65 Z63 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4775 u76 76),Z7491,(R (R u84 Z1019 84) u116 116)⟩,⟨Z1790,(R Z5367 u102 102),Z1790,Z1790⟩,⟨(R u121 Z3055 121),Z5807,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4271 u102 102),Z6916,(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R (R Z4858 u76 76) u102 102),Z7733,(R u71 Z1167 71)⟩,⟨(R u108 Z2164 108),(R Z5460 u102 102),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3386,Z6144,Z3386,Z3386⟩⟩,⟨⟨Z557,(R Z4435 u96 96),Z7047,Z557⟩,⟨Z1365,(R Z4990 u96 96),Z1365,Z1365⟩,⟨(R (R Z2585 u54 54) u58 58),Z5583,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3594,Z6472,Z3594,Z3594⟩⟩,⟨⟨(R u1 Z823 1),Z4587,(R Z7225 u116 116),(R u1 Z823 1)⟩,⟨Z1563,(R Z5253 u100 100),Z1563,Z1563⟩,⟨Z2837,(R Z5675 u100 100),Z2837,Z2837⟩,⟨Z3792,Z6735,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4063,(R Z6846 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1058,(R Z4794 u76 76),(R Z7543 u111 111),Z1058⟩,⟨Z1876,Z5389,Z1876,Z1876⟩,⟨(R u126 (R u121 Z3157 121) 126),Z5859,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4306,Z6950,(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R Z4889 u76 76),(R Z7768 u116 116),(R u57 Z1239 57)⟩,⟨(R u108 Z2225 108),Z5484,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3446,(R Z6224 u111 111),Z3446,Z3446⟩⟩,⟨⟨Z625,(R Z4463 u96 96),(R Z7076 u80 80),Z625⟩,⟨Z1394,Z5019,Z1394,Z1394⟩,⟨Z2632,(R (R Z5604 u96 96) u102 102),Z2632,Z2632⟩,⟨Z3649,Z6542,Z3649,Z3649⟩⟩,⟨⟨Z881,Z4636,Z7265,Z881⟩,⟨Z1612,Z5284,Z1612,Z1612⟩,⟨(R Z2877 u103 103),(R Z5709 u102 102),(R Z2877 u103 103),(R Z2877 u103 103)⟩,⟨Z3830,Z6754,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3895 u76 76),(R Z6783 u80 80),(R u1 Z18 1)⟩,⟨Z930,Z4707,Z7363,Z930⟩,⟨(R u65 Z1703 65),Z5323,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2956 121),(R Z5749 u102 102),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z261,Z4195,(R Z6883 u116 116),Z261⟩,⟨Z1107,(R Z4822 u76 76),(R Z7602 u111 111),Z1107⟩,⟨(R u7 Z1993 7),Z5423,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6008,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z486,Z4364,Z6992,Z486⟩,⟨(R (R Z1310 u30 30) u58 58),Z4942,(R (R Z7840 u111 111) u116 116),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2415,(R Z5520 u96 96),Z2415,Z2415⟩,⟨Z3519,(R Z6312 u80 80),Z3519,Z3519⟩⟩,⟨⟨Z683,(R Z4507 u100 100),Z7146,Z683⟩,⟨(R (R Z1469 u30 30) u61 61),Z5207,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2674,(R Z5631 u96 96),Z2674,Z2674⟩,⟨Z3712,(R Z6644 u111 111),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3999 u76 76) u96 96),Z6807,(R u65 Z34 65)⟩,⟨(R u84 Z997 84),(R Z4742 u76 76),(R Z7453 u80 80),(R u84 Z997 84)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5351 u96 96),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u57 Z3021 57),Z5781,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4240,Z6901,(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),(R (R Z4841 u76 76) u100 100),Z7652,(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),(R (R Z5443 u100 100) u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3352,Z6100,Z3352,Z3352⟩⟩,⟨⟨Z519,Z4416,(R Z7025 u116 116),Z519⟩,⟨Z1339,Z4969,Z1339,Z1339⟩,⟨(R u121 Z2544 121),Z5557,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3566,Z6408,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z722 7),(R Z4547 u102 102),(R Z7195 u80 80),(R u7 Z722 7)⟩,⟨Z1499,(R (R Z5236 u96 96) u102 102),Z1499,Z1499⟩,⟨Z2767,(R (R Z5659 u100 100) u102 102),Z2767,Z2767⟩,⟨Z3757,Z6719,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4032 u76 76),(R Z6827 u116 116),(R u65 Z67 65)⟩,⟨Z1023,(R Z4780 u76 76),(R Z7499 u116 116),Z1023⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5372 u102 102),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z3059 121),Z5813,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z387,Z4276,Z6924,Z387⟩,⟨(R u71 Z1174 71),(R Z4864 u76 76),(R Z7739 u116 116),(R u71 Z1174 71)⟩,⟨(R Z2187 u110 110),Z5465,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3412,(R Z6164 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R Z569 u44 44),(R Z4440 u96 96),Z7059,(R Z569 u44 44)⟩,⟨Z1370,(R Z4996 u100 100),Z1370,Z1370⟩,⟨(R Z2607 u116 116),(R (R Z5589 u96 96) u100 100),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3610,Z6496,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z845 65),Z4603,(R Z7236 u116 116),(R u65 Z845 65)⟩,⟨Z1578,(R Z5263 u102 102),Z1578,Z1578⟩,⟨Z2843,(R Z5682 u100 100),Z2843,Z2843⟩,⟨Z3800,Z6740,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z159,(R Z4071 u96 96),Z6850,Z159⟩,⟨Z1072,(R Z4799 u76 76),Z7568,Z1072⟩,⟨Z1888,Z5396,Z1888,Z1888⟩,⟨(R u126 Z3206 126),Z5871,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z436,Z4316,(R Z6957 u116 116),Z436⟩,⟨(R u57 Z1250 57),(R Z4894 u76 76),(R Z7774 u116 116),(R u57 Z1250 57)⟩,⟨(R u108 Z2271 108),Z5498,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3454,Z6240,Z3454,Z3454⟩⟩,⟨⟨Z644,(R Z4467 u96 96),Z7087,Z644⟩,⟨Z1400,Z5027,Z1400,Z1400⟩,⟨Z2637,(R Z5609 u96 96),Z2637,Z2637⟩,⟨Z3658,Z6570,Z3658,Z3658⟩⟩,⟨⟨(R u84 Z891 84),Z4646,(R Z7275 u111 111),(R u84 Z891 84)⟩,⟨Z1623,Z5291,Z1623,Z1623⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z5715 u102 102),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨Z3839,Z6758,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3975 u76 76),(R Z6787 u80 80),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),Z4716,(R Z7413 u80 80),(R Z940 u20 20)⟩,⟨Z1713,Z5332,Z1713,Z1713⟩,⟨(R u121 Z2960 121),Z5756,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z267,(R Z4202 u96 96),Z6887,Z267⟩,⟨Z1118,(R (R (R Z4827 u76 76) u96 96) u102 102),(R Z7615 u111 111),Z1118⟩,⟨Z2083,Z5429,Z2083,Z2083⟩,⟨Z3319,Z6028,Z3319,Z3319⟩⟩,⟨⟨(R Z490 u76 76),(R Z4371 u96 96),Z7001,(R Z490 u76 76)⟩,⟨(R (R Z1314 u30 30) u58 58),Z4948,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2426 u48 48),(R Z5524 u100 100),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3527,(R Z6328 u80 80),Z3527,Z3527⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z4520 u102 102),(R Z7155 u111 111),(R (R Z700 u80 80) u110 110)⟩,⟨Z1474,Z5212,Z1474,Z1474⟩,⟨(R Z2690 u20 20),(R Z5642 u96 96),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3718,(R Z6668 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4006 u76 76) u102 102),Z6811,(R u1 Z38 1)⟩,⟨(R u84 Z1002 84),(R Z4747 u76 76),(R (R Z7465 u80 80) u111 111),(R u84 Z1002 84)⟩,⟨Z1765,(R Z5355 u100 100),Z1765,Z1765⟩,⟨(R u57 Z3031 57),Z5788,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4254,Z6905,(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R (R Z4847 u76 76) u100 100),Z7660,(R u7 Z1145 7)⟩,⟨Z2131,(R Z5448 u100 100),Z2131,Z2131⟩,⟨Z3359,Z6116,Z3359,Z3359⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4422 u96 96) u100 100),(R Z7038 u80 80),(R Z543 u76 76)⟩,⟨Z1346,(R (R Z4980 u96 96) u102 102),Z1346,Z1346⟩,⟨(R u121 Z2551 121),Z5564,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3572,Z6424,Z3572,Z3572⟩⟩,⟨⟨Z770,Z4566,Z7203,Z770⟩,⟨(R u126 Z1544 126),(R Z5241 u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z5664 u100 100),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z3778,Z6723,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4044 u76 76),Z6832,(R u65 Z71 65)⟩,⟨Z1041,(R Z4785 u76 76),(R Z7520 u116 116),Z1041⟩,⟨Z1822,Z5377,Z1822,Z1822⟩,⟨(R u64 Z3078 64),Z5830,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨(R u1 Z401 1),Z4282,(R Z6935 u80 80),(R u1 Z401 1)⟩,⟨(R Z1203 u20 20),(R Z4870 u76 76),(R Z7746 u116 116),(R Z1203 u20 20)⟩,⟨Z2207,Z5472,Z2207,Z2207⟩,⟨Z3425,Z6180,Z3425,Z3425⟩⟩,⟨⟨Z605,(R Z4450 u96 96),(R Z7068 u80 80),Z605⟩,⟨Z1377,(R Z5008 u102 102),Z1377,Z1377⟩,⟨(R Z2612 u116 116),(R (R Z5594 u96 96) u100 100),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3619,Z6512,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z853 65),Z4616,Z7251,(R u65 Z853 65)⟩,⟨Z1594,Z5268,Z1594,Z1594⟩,⟨(R u120 Z2852 120),(R Z5696 u100 100),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3806,(R Z6746 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4084,Z6856,(R Z166 u20 20)⟩,⟨Z1076,(R Z4803 u76 76),Z7577,Z1076⟩,⟨(R (R Z1919 u102 102) u103 103),Z5407,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u64 Z3218 64),Z5964,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z452,(R Z4320 u96 96),Z6965,Z452⟩,⟨(R u121 Z1270 121),(R Z4900 u76 76),(R Z7785 u116 116),(R u121 Z1270 121)⟩,⟨Z2295,Z5504,Z2295,Z2295⟩,⟨Z3469,Z6256,Z3469,Z3469⟩⟩,⟨⟨Z650,(R Z4474 u100 100),Z7100,Z650⟩,⟨Z1407,Z5045,Z1407,Z1407⟩,⟨Z2656,(R Z5615 u96 96),Z2656,Z2656⟩,⟨Z3666,(R Z6592 u111 111),Z3666,Z3666⟩⟩,⟨⟨Z899,Z4676,Z7282,Z899⟩,⟨Z1659,Z5305,Z1659,Z1659⟩,⟨(R u57 Z2941 57),(R Z5724 u102 102),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3858,(R Z6764 u80 80),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,Z6770,(R u1 Z7 1)⟩,⟨(R u84 Z906 84),Z4691,(R Z7300 u80 80),(R u84 Z906 84)⟩,⟨(R u65 Z1689 65),(R Z5315 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2949 121),(R Z5738 u102 102),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4107,Z6863,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4809 u76 76),Z7591,(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5414,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R Z3237 u61 61),Z5990,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z462,Z4339,Z6976,Z462⟩,⟨(R u121 Z1279 121),Z4927,(R Z7801 u116 116),(R u121 Z1279 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5511 u96 96),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3498,(R Z6284 u111 111),Z3498,Z3498⟩⟩,⟨⟨Z657,(R Z4494 u100 100),Z7130,Z657⟩,⟨Z1424,Z5053,Z1424,Z1424⟩,⟨(R Z2661 u116 116),(R Z5621 u96 96),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3674,Z6606,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3987 u76 76),Z6794,(R u65 Z27 65)⟩,⟨(R u84 Z945 84),(R Z4734 u76 76),(R Z7437 u80 80),(R u84 Z945 84)⟩,⟨Z1726,(R Z5342 u96 96),Z1726,Z1726⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5764,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z290,Z4218,Z6892,Z290⟩,⟨Z1125,(R (R Z4833 u76 76) u96 96),(R Z7631 u111 111),Z1125⟩,⟨(R u57 Z2097 57),(R Z5434 u96 96),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3326,Z6052,Z3326,Z3326⟩⟩,⟨⟨Z497,Z4391,Z7010,Z497⟩,⟨Z1325,(R Z4955 u102 102),Z1325,Z1325⟩,⟨(R u57 Z2515 57),(R Z5531 u100 100),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3545,Z6360,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z707 7),(R Z4534 u102 102),Z7178,(R u7 Z707 7)⟩,⟨Z1485,Z5221,Z1485,Z1485⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5649 u96 96),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3737,(R Z6712 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4014 u76 76),Z6818,(R u1 Z44 1)⟩,⟨(R u84 Z1013 84),(R (R Z4772 u76 76) u100 100),(R (R Z7476 u80 80) u111 111),(R u84 Z1013 84)⟩,⟨Z1782,(R Z5362 u100 100),Z1782,Z1782⟩,⟨(R u121 Z3046 121),Z5802,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103),(R Z4266 u100 100),Z6910,(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103)⟩,⟨(R u71 Z1161 71),(R (R Z4853 u76 76) u102 102),Z7688,(R u71 Z1161 71)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5454 u102 102),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3382,Z6134,Z3382,Z3382⟩⟩,⟨⟨Z551,(R Z4431 u96 96),Z7044,Z551⟩,⟨Z1362,(R Z4986 u96 96),Z1362,Z1362⟩,⟨(R (R Z2581 u54 54) u58 58),Z5579,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3589,Z6456,Z3589,Z3589⟩⟩,⟨⟨Z811,Z4582,Z7218,Z811⟩,⟨Z1554,(R (R Z5247 u100 100) u102 102),Z1554,Z1554⟩,⟨(R u126 Z2816 126),(R Z5671 u100 100),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3786,Z6731,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4056,Z6841,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1053,(R Z4790 u76 76),Z7530,Z1053⟩,⟨(R (R Z1843 u40 40) u44 44),Z5385,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z5855,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4296,(R (R Z6943 u80 80) u111 111),(R u65 Z421 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z4878 u76 76),Z7753,(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2215,Z5480,Z2215,Z2215⟩,⟨Z3439,Z6200,Z3439,Z3439⟩⟩,⟨⟨Z620,(R Z4455 u96 96),(R Z7073 u80 80),Z620⟩,⟨Z1391,Z5015,Z1391,Z1391⟩,⟨Z2620,(R (R Z5600 u96 96) u102 102),Z2620,Z2620⟩,⟨Z3644,Z6536,Z3644,Z3644⟩⟩,⟨⟨Z869,Z4632,Z7259,Z869⟩,⟨(R (R Z1604 u79 79) u96 96),Z5277,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u120 Z2860 120),(R Z5703 u100 100),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3823,Z6751,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R Z6776 u111 111),(R u1 Z15 1)⟩,⟨Z915,Z4703,Z7323,Z915⟩,⟨(R u65 Z1698 65),Z5319,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2953 121),(R Z5743 u102 102),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4116,(R Z6871 u111 111),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R Z4816 u76 76),Z7597,Z1103⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5420 u102 102),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R Z3260 u111 111) u128 128),Z6000,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z483,Z4352,Z6982,Z483⟩,⟨Z1290,Z4937,Z7822,Z1290⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z5516 u96 96),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3505,(R Z6300 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4499 u100 100),Z7137,(R (R Z676 u30 30) u46 46)⟩,⟨Z1447,Z5200,Z1447,Z1447⟩,⟨Z2665,(R Z5627 u96 96),Z2665,Z2665⟩,⟨Z3707,(R Z6622 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3995 u76 76),(R Z6803 u111 111),(R u65 Z31 65)⟩,⟨(R u84 Z952 84),(R (R Z4739 u76 76) u100 100),(R Z7447 u80 80),(R u84 Z952 84)⟩,⟨Z1758,(R Z5347 u96 96),Z1758,Z1758⟩,⟨Z3018,Z5775,Z3018,Z3018⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4230,(R Z6898 u111 111),(R (R Z297 u72 72) u102 102)⟩,⟨Z1129,(R (R (R Z4838 u76 76) u100 100) u102 102),Z7645,Z1129⟩,⟨(R u121 Z2117 121),(R Z5439 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3337,Z6074,Z3337,Z3337⟩⟩,⟨⟨Z509,Z4406,Z7016,Z509⟩,⟨Z1336,Z4964,Z1336,Z1336⟩,⟨(R u121 Z2538 121),Z5550,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3550,Z6380,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z716 7),(R Z4540 u102 102),(R Z7192 u80 80),(R u7 Z716 7)⟩,⟨Z1496,Z5233,Z1496,Z1496⟩,⟨Z2757,(R (R Z5655 u100 100) u102 102),Z2757,Z2757⟩,⟨Z3753,(R Z6716 u80 80),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4027 u76 76),Z6822,(R u65 Z64 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4776 u76 76),Z7492,(R (R u84 Z1020 84) u116 116)⟩,⟨Z1791,(R Z5368 u102 102),Z1791,Z1791⟩,⟨(R u121 Z3056 121),Z5809,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4272 u102 102),(R Z6917 u80 80),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),(R Z4860 u76 76),Z7734,(R u71 Z1169 71)⟩,⟨(R u108 Z2166 108),(R Z5462 u102 102),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3388,Z6148,Z3388,Z3388⟩⟩,⟨⟨Z558,(R Z4436 u96 96),(R Z7051 u116 116),Z558⟩,⟨Z1366,(R (R Z4991 u100 100) u102 102),Z1366,Z1366⟩,⟨(R (R Z2586 u54 54) u58 58),Z5586,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3595,(R Z6484 u111 111),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z827 1),Z4590,Z7227,(R u1 Z827 1)⟩,⟨Z1564,(R Z5256 u100 100),Z1564,Z1564⟩,⟨Z2838,(R Z5676 u100 100),Z2838,Z2838⟩,⟨Z3793,Z6737,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4064,Z6847,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1060,(R Z4795 u76 76),(R Z7549 u111 111),Z1060⟩,⟨Z1879,Z5391,Z1879,Z1879⟩,⟨(R u126 Z3197 126),Z5862,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4307,Z6951,(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R Z4890 u76 76),Z7769,(R u57 Z1242 57)⟩,⟨Z2235,Z5486,Z2235,Z2235⟩,⟨Z3447,(R Z6226 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z631,(R Z4464 u96 96),(R (R Z7079 u80 80) u111 111),Z631⟩,⟨Z1395,Z5020,Z1395,Z1395⟩,⟨Z2633,(R (R Z5606 u96 96) u102 102),Z2633,Z2633⟩,⟨Z3651,Z6548,Z3651,Z3651⟩⟩,⟨⟨Z882,Z4642,(R Z7269 u111 111),Z882⟩,⟨Z1614,Z5287,Z1614,Z1614⟩,⟨(R u120 (R u104 Z2907 104) 120),(R Z5711 u102 102),(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,⟨Z3833,Z6755,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3955,(R Z6784 u80 80),(R u65 Z19 65)⟩,⟨Z932,Z4708,(R Z7367 u111 111),Z932⟩,⟨(R u65 Z1704 65),Z5325,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2957 121),(R Z5752 u102 102),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z262,Z4196,Z6884,Z262⟩,⟨Z1108,(R Z4824 u76 76),(R Z7603 u116 116),Z1108⟩,⟨(R u7 Z1995 7),Z5425,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6020 u111 111),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z487 u76 76),Z4366,Z6994,(R Z487 u76 76)⟩,⟨(R (R Z1311 u30 30) u58 58),Z4944,(R Z7842 u116 116),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2418,(R (R Z5521 u100 100) u102 102),Z2418,Z2418⟩,⟨Z3521,(R Z6316 u80 80),Z3521,Z3521⟩⟩,⟨⟨Z684,(R Z4508 u100 100),(R Z7149 u111 111),Z684⟩,⟨(R (R Z1470 u30 30) u61 61),Z5208,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2680,(R Z5638 u96 96),Z2680,Z2680⟩,⟨Z3713,(R Z6646 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4000 u76 76) u96 96),Z6808,Z35⟩,⟨(R u84 Z998 84),(R Z4743 u76 76),(R Z7454 u80 80),(R u84 Z998 84)⟩,⟨(R Z1762 u100 100),(R (R Z5352 u100 100) u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z3022 57),Z5782,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4247,(R Z6902 u80 80),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R (R Z4843 u76 76) u100 100),Z7653,(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),(R Z5444 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3353,Z6104,Z3353,Z3353⟩⟩,⟨⟨Z535,Z4418,Z7026,Z535⟩,⟨Z1340,Z4971,Z1340,Z1340⟩,⟨(R u121 Z2547 121),Z5558,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,Z6410,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z723 7),(R Z4548 u102 102),(R Z7196 u80 80),(R u7 Z723 7)⟩,⟨(R u126 Z1533 126),(R Z5237 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2769,(R (R Z5661 u100 100) u102 102),Z2769,Z2769⟩,⟨Z3763,Z6720,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4036 u76 76),Z6828,(R u65 Z68 65)⟩,⟨Z1025,(R Z4782 u76 76),Z7502,Z1025⟩,⟨(R (R Z1816 u100 100) u103 103),Z5373,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u121 Z3060 121),Z5816,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4278,Z6925,(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),(R Z4866 u76 76),Z7741,(R u71 Z1175 71)⟩,⟨Z2189,Z5467,Z2189,Z2189⟩,⟨Z3413,Z6168,Z3413,Z3413⟩⟩,⟨⟨(R Z570 u44 44),(R Z4445 u96 96),Z7060,(R Z570 u44 44)⟩,⟨Z1372,(R Z4997 u100 100),Z1372,Z1372⟩,⟨(R Z2608 u116 116),(R (R Z5590 u96 96) u100 100),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3612,Z6500,Z3612,Z3612⟩⟩,⟨⟨(R u65 Z847 65),Z4604,Z7248,(R u65 Z847 65)⟩,⟨Z1579,(R Z5264 u102 102),Z1579,Z1579⟩,⟨(R Z2848 u56 56),(R Z5685 u100 100),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3801,Z6741,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4072 u96 96),(R Z6853 u111 111),(R Z162 u20 20)⟩,⟨Z1073,(R (R Z4800 u76 76) u96 96),Z7569,Z1073⟩,⟨Z1893,Z5403,Z1893,Z1893⟩,⟨(R u126 Z3208 126),Z5958,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z440,(R Z4317 u96 96),Z6961,Z440⟩,⟨(R u57 Z1254 57),(R Z4896 u76 76),(R Z7779 u111 111),(R u57 Z1254 57)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z5499,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3455,Z6244,Z3455,Z3455⟩⟩,⟨⟨(R Z646 u79 79),(R Z4468 u96 96),Z7088,(R Z646 u79 79)⟩,⟨Z1401,Z5028,Z1401,Z1401⟩,⟨Z2651,(R Z5611 u96 96),Z2651,Z2651⟩,⟨Z3661,Z6572,Z3661,Z3661⟩⟩,⟨⟨(R u84 Z892 84),Z4647,(R Z7276 u116 116),(R u84 Z892 84)⟩,⟨(R u64 Z1625 64),Z5298,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z5716 u102 102),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z3840,(R Z6761 u111 111),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3976 u76 76),(R (R Z6790 u80 80) u111 111),(R u65 Z23 65)⟩,⟨(R Z941 u20 20),Z4729,(R Z7416 u80 80),(R Z941 u20 20)⟩,⟨Z1714,Z5338,Z1714,Z1714⟩,⟨(R u121 Z2961 121),Z5757,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z268,(R Z4203 u96 96),Z6888,Z268⟩,⟨Z1119,(R (R Z4828 u76 76) u96 96),(R Z7616 u116 116),Z1119⟩,⟨(R u57 Z2086 57),Z5430,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3321,Z6030,Z3321,Z3321⟩⟩,⟨⟨Z491,(R Z4372 u96 96),Z7002,Z491⟩,⟨Z1317,Z4950,Z1317,Z1317⟩,⟨Z2427,(R Z5526 u100 100),Z2427,Z2427⟩,⟨Z3530,(R (R Z6340 u80 80) u111 111),Z3530,Z3530⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z4524 u102 102),(R Z7156 u116 116),(R (R Z701 u80 80) u110 110)⟩,⟨Z1475,Z5214,Z1475,Z1475⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z5643 u96 96),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3719,Z6672,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4008 u76 76) u102 102),Z6812,(R u1 Z39 1)⟩,⟨(R u84 Z1004 84),(R Z4749 u76 76),(R (R Z7466 u80 80) u116 116),(R u84 Z1004 84)⟩,⟨Z1767,(R Z5357 u100 100),Z1767,Z1767⟩,⟨(R u57 Z3032 57),Z5790,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4259,Z6906,(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R (R Z4848 u76 76) u100 100),Z7661,(R u7 Z1146 7)⟩,⟨Z2136,(R Z5449 u100 100),Z2136,Z2136⟩,⟨Z3372,Z6120,Z3372,Z3372⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4424 u96 96) u100 100),Z7040,(R (R Z544 u76 76) u79 79)⟩,⟨Z1347,(R Z4981 u96 96),Z1347,Z1347⟩,⟨Z2556,Z5565,Z2556,Z2556⟩,⟨Z3574,Z6428,Z3574,Z3574⟩⟩,⟨⟨Z775,Z4567,Z7204,Z775⟩,⟨(R u126 Z1545 126),(R Z5242 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2803 126),(R Z5666 u100 100),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3780,Z6724,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z88,(R Z4045 u76 76),Z6833,Z88⟩,⟨Z1044,(R (R Z4786 u76 76) u96 96),Z7522,Z1044⟩,⟨Z1828,Z5378,Z1828,Z1828⟩,⟨(R u64 Z3089 64),Z5831,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4283,(R Z6937 u80 80),(R u1 Z402 1)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z4871 u76 76),Z7747,(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2210 u44 44),Z5473,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3427,Z6184,Z3427,Z3427⟩⟩,⟨⟨Z606,(R Z4451 u96 96),(R Z7069 u80 80),Z606⟩,⟨Z1384,(R Z5010 u102 102),Z1384,Z1384⟩,⟨Z2613,(R (R Z5596 u96 96) u100 100),Z2613,Z2613⟩,⟨Z3620,(R Z6524 u111 111),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z854 65),Z4619,(R Z7254 u111 111),(R u65 Z854 65)⟩,⟨Z1597,Z5269,Z1597,Z1597⟩,⟨(R u120 Z2853 120),(R Z5697 u100 100),(R u120 Z2853 120),(R u120 Z2853 120)⟩,⟨Z3808,Z6747,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z4091,Z6857,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1077,(R Z4804 u76 76),Z7578,Z1077⟩,⟨(R (R Z1920 u102 102) u103 103),Z5408,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u64 Z3219 64),Z5968,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z453,(R Z4322 u100 100),Z6972,Z453⟩,⟨(R u121 Z1271 121),(R Z4903 u76 76),(R Z7795 u111 111),(R u121 Z1271 121)⟩,⟨Z2310,Z5505,Z2310,Z2310⟩,⟨Z3470,Z6260,Z3470,Z3470⟩⟩,⟨⟨(R Z651 u79 79),(R Z4478 u100 100),Z7111,(R Z651 u79 79)⟩,⟨Z1410,Z5046,Z1410,Z1410⟩,⟨Z2657,(R Z5616 u96 96),Z2657,Z2657⟩,⟨Z3668,(R Z6594 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u84 Z901 84),Z4679,(R (R Z7290 u111 111) u116 116),(R u84 Z901 84)⟩,⟨(R u1 Z1663 1),Z5308,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2945 57),(R Z5726 u102 102),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3859,Z6766,Z3859,Z3859⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39277 ok39277)
