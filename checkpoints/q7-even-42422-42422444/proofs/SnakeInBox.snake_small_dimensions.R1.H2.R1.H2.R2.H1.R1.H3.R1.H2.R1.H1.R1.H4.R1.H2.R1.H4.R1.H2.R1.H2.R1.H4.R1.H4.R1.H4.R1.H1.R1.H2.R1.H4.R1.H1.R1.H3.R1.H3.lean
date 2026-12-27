import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s18331 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8264961083723387158552) (lf 155653) (lf 155653)) (node (lf 1107989974220161190) (lf 8855446079352376918102) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 123710025212065) (lf 3309873)) (node (node (lf 116560313385109) (lf 9150566931048665137180) (lf 116560313385109) (lf 116560313385109)) (node (lf 15503909063) (lf 7674728314962298044424) (lf 15503909063) (lf 15503909063)) (lf 109412288167125515646877738) (lf 3359079)) (node (node (lf 85837127663781805736230924) (lf 123159932829786) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15101206733) (lf 675621312932266004) (lf 15101206733) (lf 15101206733)) (lf 679987) (lf 1490998)) (node (node (lf 24741897609229) (lf 8634112153373526245428) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564384921) (lf 91264431472666) (lf 14564384921) (lf 14564384921)) (lf 3252619) (lf 119860995244116))) (node (node (node (lf 1188963496839159812) (lf 94568469331996) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 94905178124558541550665754) (lf 81372115451924) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1876069) (lf 3277119)) (node (node (lf 14362787991) (lf 112162266251316) (lf 14362787991) (lf 14362787991)) (node (lf 15637979273) (lf 81368826675212) (lf 15637979273) (lf 15637979273)) (lf 7315497005) (lf 3252619)) (node (node (lf 1318945) (lf 136355548954736) (lf 1318945) (lf 1318945)) (node (lf 46734814781461) (lf 747678906970325012) (lf 46734814781461) (lf 46734814781461)) (lf 2007253) (lf 116559775957036)) (node (node (lf 3288719403) (lf 8855392018564662329398) (lf 3288719403) (lf 3288719403)) (node (lf 104576584825608357357961242) (lf 792721500313878560) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162383) (lf 126458467762266))) (node (node (node (lf 647199) (lf 7527082315773431414812) (lf 647199) (lf 647199)) (node (lf 1432179320012783646) (lf 936823494652559368) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 108203214782563847118798918) (lf 3178833)) (node (node (lf 119307280507029) (lf 126456051843126) (lf 119307280507029) (lf 119307280507029)) (node (lf 44535388921925) (lf 96760244682764) (lf 44535388921925) (lf 44535388921925)) (lf 132507192090855) (lf 3383707)) (node (node (lf 2886000675) (lf 8634103141776224976940) (lf 2886000675) (lf 2886000675)) (node (lf 103367511432038939215151126) (lf 7305631311597431685142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577781943) (lf 126455917625396)) (node (node (lf 1466419) (lf 8265096210403906191418) (lf 1466419) (lf 1466419)) (node (lf 6241820701) (lf 855775193632063526) (lf 6241820701) (lf 6241820701)) (lf 3162395) (lf 136355548954736))) (node (node (node (lf 1220629) (lf 8412553052910864777244) (lf 1220629) (lf 1220629)) (node (lf 55531042086981) (lf 8781325793804024987656) (lf 55531042086981) (lf 55531042086981)) (lf 66528037642343) (lf 3473755)) (node (node (lf 50031738707987) (lf 131955086458956) (lf 50031738707987) (lf 50031738707987)) (node (lf 7449747535) (lf 127550328487948) (lf 7449747535) (lf 7449747535)) (lf 132507192107185) (lf 1277980)) (node (node (lf 1491111) (lf 8855274923874838855732) (lf 1491111) (lf 1491111)) (node (lf 66526426882133) (lf 8191147084731138834454) (lf 66526426882133) (lf 66526426882133)) (lf 958525) (lf 123157785346106)) (node (node (lf 134152566751396) (lf 9150566957436944203852) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332690034719) (lf 891809488209231920) (lf 53332690034719) (lf 53332690034719)) (lf 3211559) (lf 123155503644696)))) (node (node (node (node (lf 548883) (lf 7822257240352062128152) (lf 548883) (lf 548883)) (node (lf 3691421721) (lf 9150666044325327929434) (lf 3691421721) (lf 3691421721)) (lf 1013431976446263456) (lf 3227961)) (node (node (lf 30238650343447) (lf 9150666010240467468316) (lf 30238650343447) (lf 30238650343447)) (node (lf 15637995717) (lf 999873890375778312) (lf 15637995717) (lf 15637995717)) (lf 15839617250) (lf 3441003)) (node (node (lf 14765260957) (lf 126458870415456) (lf 14765260957) (lf 14765260957)) (node (lf 1728595) (lf 81368826724372) (lf 1728595) (lf 1728595)) (lf 2023635) (lf 1753174)) (node (node (lf 33538393350181) (lf 7896044233139708969014) (lf 33538393350181) (lf 33538393350181)) (node (lf 16711885013) (lf 118753161723930) (lf 16711885013) (lf 16711885013)) (lf 3350935) (lf 128657088397396))) (node (node (node (lf 145137145610249) (lf 112160655638556) (lf 145137145610249) (lf 145137145610249)) (node (lf 1556667) (lf 7852343322) (lf 1556667) (lf 1556667)) (lf 107598678076773038304034852) (lf 3457347)) (node (node (lf 2214797335) (lf 123157382692916) (lf 2214797335) (lf 2214797335)) (node (lf 15638143113) (lf 1044916484389896204) (lf 15638143113) (lf 15638143113)) (lf 15906726061) (lf 3449251)) (node (node (lf 10625473221738958618640) (lf 7896017206044386557996) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 102762974726248130400632852) (lf 936830091722833940) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121147447) (lf 125355869110316)) (node (node (lf 3154468903) (lf 8855401025763917086774) (lf 3154468903) (lf 3154468903)) (node (lf 14899970267) (lf 972865486348435488) (lf 14899970267) (lf 14899970267)) (lf 3293455) (lf 125359358771296))) (node (node (node (lf 3288473613) (lf 8486313007608072929308) (lf 3288473613) (lf 3288473613)) (node (lf 1564859) (lf 666607516607741960) (lf 1564859) (lf 1564859)) (lf 128108608643239) (lf 3375445)) (node (node (lf 88520954912905) (lf 117660227125306) (lf 88520954912905) (lf 88520954912905)) (node (lf 44535388872717) (lf 4966268940) (lf 44535388872717) (lf 44535388872717)) (lf 131957436268774) (lf 98966247473176)) (node (node (lf 10773348927598900822020) (lf 7896026217641687826484) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 122609976631447) (lf 7231871356900223533078) (lf 122609976631447) (lf 122609976631447)) (lf 8121147481) (lf 102266795671606)) (node (node (lf 3959840787) (lf 8265105217603160948794) (lf 3959840787) (lf 3959840787)) (node (lf 14832853197) (lf 999890383050194982) (lf 14832853197) (lf 14832853197)) (lf 3440925) (lf 7822122132363240767512))) (node (node (node (lf 46731190542357) (lf 8265060165114212745244) (lf 46731190542357) (lf 46731190542357)) (node (lf 15369609413) (lf 720650712136286216) (lf 15369609413) (lf 15369609413)) (lf 15638257893) (lf 3408225)) (node (node (lf 1286173) (lf 123159530176596) (lf 1286173) (lf 1286173)) (node (lf 6375989319) (lf 107757106135052) (lf 6375989319) (lf 6375989319)) (lf 132507057660081) (lf 102265050841116)) (node (node (lf 32438747504683) (lf 8855355988668131672116) (lf 32438747504683) (lf 32438747504683)) (node (lf 66526426882073) (lf 7674728322658879438870) (lf 66526426882073) (lf 66526426882073)) (lf 14020074998952721350716) (lf 131953878499386)) (node (node (lf 1499191) (lf 8855491109851092566092) (lf 1499191) (lf 1499191)) (node (lf 15101321431) (lf 882809985535868990) (lf 15101321431) (lf 15101321431)) (lf 3326247) (lf 136349643374616)))) (node (node (node (node (lf 1409359877) (lf 8265096191712208519192) (lf 1409359877) (lf 1409359877)) (node (lf 171527438237720) (lf 8855491123045232099428) (lf 171527438237720) (lf 171527438237720)) (lf 7181475939) (lf 3391803)) (node (node (lf 10256777044238889312274) (lf 112161729380396) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 14027382921) (lf 720657306387382284) (lf 14027382921) (lf 14027382921)) (lf 7315742821) (lf 3441009)) (node (node (lf 2214846487) (lf 126459138850916) (lf 2214846487) (lf 2214846487)) (node (lf 6107619411) (lf 720657307058569236) (lf 6107619411) (lf 6107619411)) (lf 1728691) (lf 1884262)) (node (node (lf 90673421238059478307651620) (lf 8633913996089433210934) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16711884953) (lf 972886377069330458) (lf 16711884953) (lf 16711884953)) (lf 3211529) (lf 123159664394326))) (node (node (node (lf 42334217674757) (lf 125354795368476) (lf 42334217674757) (lf 42334217674757)) (node (lf 4094124061) (lf 96764875587632) (lf 4094124061) (lf 4094124061)) (lf 9003074085041039229124) (lf 3211591)) (node (node (lf 2214797333) (lf 131953475846196) (lf 2214797333) (lf 2214797333)) (node (lf 1044953874766004360) (lf 882787994900283404) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 15906676941) (lf 3219847)) (node (node (lf 10625756950164884619280) (lf 8855247897879028072492) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 9003002018649834406036) (lf 747680004065935382) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2040055) (lf 100067638165556)) (node (node (lf 7449468967) (lf 8634085132875273601078) (lf 7449468967) (lf 7449468967)) (node (lf 6510321755) (lf 90164919877668) (lf 6510321755) (lf 6510321755)) (lf 3227925) (lf 136354475212896))) (node (node (node (lf 5435957257) (lf 7822239228152575868956) (lf 5435957257) (lf 5435957257)) (node (lf 1556640) (lf 6124994647185017716744) (lf 1556640) (lf 1556640)) (lf 131407143526567) (lf 3490133)) (node (node (lf 972865490711134356) (lf 128655343566906) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 120960239378628) (lf 87965896540172) (lf 120960239378628) (lf 120960239378628)) (lf 62129722695761) (lf 116558433779736)) (node (node (lf 15302230181) (lf 8633895980591412068404) (lf 15302230181) (lf 15302230181)) (node (lf 9076798002144061571270) (lf 8191102048734865047574) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905708437720) (lf 119858981978166)) (node (node (lf 102266796671155) (lf 8855464078357723643962) (lf 102266796671155) (lf 102266796671155)) (node (lf 15101304989) (lf 104458571202602) (lf 15101304989) (lf 15101304989)) (lf 3211553) (lf 94568200896536))) (node (node (node (lf 83417800140907063963435012) (lf 8265096193911231774748) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1630279) (lf 7010510420318724866056) (lf 1630279) (lf 1630279)) (lf 16712081641) (lf 3514795)) (node (node (lf 15944730714125) (lf 131955623329876) (lf 15944730714125) (lf 15944730714125)) (node (lf 62128917192783) (lf 122052099522572) (lf 62128917192783) (lf 62128917192783)) (lf 1007735) (lf 123155772080156)) (node (node (lf 10994736874783114616866) (lf 8855392017465150701620) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 66526963769369) (lf 87963749056538) (lf 66526963769369) (lf 66526963769369)) (lf 16040845503) (lf 119860458373196)) (node (node (lf 4228309015) (lf 8265123246295321624660) (lf 4228309015) (lf 4228309015)) (node (lf 53332690018385) (lf 1044939574134521918) (lf 53332690018385) (lf 53332690018385)) (lf 3260715) (lf 7527082313574408159256)))) (node (node (node (node (lf 2483134469) (lf 8412679151501408124952) (lf 2483134469) (lf 2483134469)) (node (lf 33539064422427) (lf 74775045685256) (lf 33539064422427) (lf 33539064422427)) (lf 7181459491) (lf 3522875)) (node (node (lf 12215058583) (lf 125355869110316) (lf 12215058583) (lf 12215058583)) (node (lf 15638077637) (lf 792714901499052044) (lf 15638077637) (lf 15638077637)) (lf 7584194637) (lf 3391859)) (node (node (lf 4228112411) (lf 131956831289446) (lf 4228112411) (lf 4228112411)) (node (lf 14698602707) (lf 7969714097152671875092) (lf 14698602707) (lf 14698602707)) (lf 958549) (lf 98967589650476)) (node (node (lf 11812577444) (lf 7896161326730020814902) (lf 11812577444) (lf 11812577444)) (node (lf 52232909905995) (lf 1071975465952673818) (lf 52232909905995) (lf 52232909905995)) (lf 3178765) (lf 131955757547606))) (node (node (node (lf 9887797121270329483268) (lf 6641602571436743295004) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1564735) (lf 1044949471014486096) (lf 1564735) (lf 1564735)) (lf 1892455) (lf 3342663)) (node (node (lf 5972893705) (lf 117659958689846) (lf 5972893705) (lf 5972893705)) (node (lf 58829979607107) (lf 87963077918732) (lf 58829979607107) (lf 58829979607107)) (lf 1957999) (lf 3441021)) (node (node (lf 15100813465) (lf 8043618180232095678508) (lf 15100813465) (lf 15100813465)) (node (lf 48934106488855) (lf 82468338352150) (lf 48934106488855) (lf 48934106488855)) (lf 2023655) (lf 117659824472116)) (node (node (lf 11216124826914795126800) (lf 7896125300132025040954) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510321749) (lf 855774094120435748) (lf 6510321749) (lf 6510321749)) (lf 3277079) (lf 128658296356966))) (node (node (node (lf 1543675923) (lf 8412535038512355262492) (lf 1543675923) (lf 1543675923)) (node (lf 5033746499) (lf 7305586267904576503816) (lf 5033746499) (lf 5033746499)) (lf 9076870067985174806694) (lf 3424599)) (node (node (lf 32437539397651) (lf 117661435084876) (lf 32437539397651) (lf 32437539397651)) (node (lf 1062970472298815684) (lf 91264431472652) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 13577312605488510992432) (lf 125354526933016)) (node (node (lf 1324087980348203042) (lf 8043618184630142189620) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 9076798002144061472918) (lf 999881586956910614) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1007675) (lf 131953610063926)) (node (node (lf 4094074901) (lf 8412670172889455689804) (lf 4094074901) (lf 4094074901)) (node (lf 8265136760400524181660) (lf 118753161986090) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3195173) (lf 112160387203096))) (node (node (node (lf 117110136316053) (lf 9150539909450900865052) (lf 117110136316053) (lf 117110136316053)) (node (lf 1468220762757849154) (lf 74771757088776) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 61030076604459) (lf 3424613)) (node (node (lf 51129505521677) (lf 125358687682646) (lf 51129505521677) (lf 51129505521677)) (node (lf 12396716473473078771788) (lf 6124994653782087483412) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 1007715) (lf 131951865233436)) (node (node (lf 33538393350187) (lf 8855419039062914973748) (lf 33538393350187) (lf 33538393350187)) (node (lf 119311441764505) (lf 747687700647411738) (lf 119311441764505) (lf 119311441764505)) (lf 15973728446) (lf 128656551526476)) (node (node (lf 93696104730988573316399126) (lf 9150611997831264501844) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 12986944728738600517712) (lf 3522861) (lf 8855247886883911794712))))) (node (node (node (node (node (lf 286725) (lf 8633895965198249279512) (lf 286725) (lf 286725)) (node (lf 1107989974220161174) (lf 8855491115348650704982) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 123710025179297) (lf 3424565)) (node (node (lf 116560313417877) (lf 8634103132980131954716) (lf 116560313417877) (lf 116560313417877)) (node (lf 15436792007) (lf 891787497976676360) (lf 15436792007) (lf 15436792007)) (lf 130857723322594) (lf 3457383)) (node (node (lf 121506840682645) (lf 131956025983066) (lf 121506840682645) (lf 121506840682645)) (node (lf 16174948557) (lf 7674521155976508391444) (lf 16174948557) (lf 16174948557)) (lf 111830139851395718072385586) (lf 1523770)) (node (node (lf 59926403964965) (lf 8855473082258443518004) (lf 59926403964965) (lf 59926403964965)) (node (lf 136903762043033) (lf 936839987327189018) (lf 136903762043033) (lf 136903762043033)) (lf 3260675) (lf 123159530176596))) (node (node (node (lf 1188963496839159812) (lf 98966515908636) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 94905178124558541550600218) (lf 972858891627593748) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 107598678076773038304280644) (lf 3309887)) (node (node (lf 1253401) (lf 116560312827956) (lf 1253401) (lf 1253401)) (node (lf 15638143185) (lf 936830091722391564) (lf 15638143185) (lf 15638143185)) (lf 16175177963) (lf 3375481)) (node (node (lf 53328528793625) (lf 6715425585324827770924) (lf 53328528793625) (lf 53328528793625)) (node (lf 51133264076821) (lf 81368826855444) (lf 51133264076821) (lf 51133264076821)) (lf 2007221) (lf 117659287601196)) (node (node (lf 3288719399) (lf 9150539923744552026166) (lf 3288719399) (lf 3288719399)) (node (lf 104576584816600607743361050) (lf 855771895097180192) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211535) (lf 128657491050586))) (node (node (node (lf 1216014783430770704) (lf 7822230220953321111580) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1432179319744348190) (lf 5534689829625983565832) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 108203214782563847118798886) (lf 3211601)) (node (node (lf 88520954929289) (lf 131953610063926) (lf 88520954929289) (lf 88520954929289)) (node (lf 44535388921869) (lf 104457765601292) (lf 44535388921869) (lf 44535388921869)) (lf 16175194347) (lf 85772107743256)) (node (node (lf 1351717) (lf 8855464070661142249516) (lf 1351717) (lf 1351717)) (node (lf 103367511405016791359471638) (lf 720658408717680662) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16577650871) (lf 128654940913716)) (node (node (lf 3959857203) (lf 8412670162993851039802) (lf 3959857203) (lf 3959857203)) (node (lf 6241755165) (lf 891803990651093030) (lf 6241755165) (lf 6241755165)) (lf 3195163) (lf 85772107743256))) (node (node (node (lf 46730922074131) (lf 8855274910680699322396) (lf 46730922074131) (lf 46730922074131)) (node (lf 11953868503918561476612) (lf 74771756957704) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 66528037642341) (lf 3490139)) (node (node (lf 10404224882845128286226) (lf 136353133035596) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 5302214727) (lf 96761989693452) (lf 5302214727) (lf 5302214727)) (lf 132507192074449) (lf 94568469331996)) (node (node (lf 1884327) (lf 7822338320538517733428) (lf 1884327) (lf 1884327)) (node (lf 48934106603545) (lf 855766397539041302) (lf 48934106603545) (lf 48934106603545)) (lf 893021) (lf 125356808634426)) (node (node (lf 134152566751380) (lf 9150593979034708475980) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332690001951) (lf 972874282441457712) (lf 53332690001951) (lf 53332690001951)) (lf 3227943) (lf 125354526933016)))) (node (node (node (node (lf 548899) (lf 7896044216647034552344) (lf 548899) (lf 548899)) (node (lf 8120623157) (lf 9150612004428334268512) (lf 8120623157) (lf 8120623157)) (lf 1013430876934635680) (lf 3277113)) (node (node (lf 47832447000599) (lf 98967589650476) (lf 47832447000599) (lf 47832447000599)) (node (lf 13356277897) (lf 1071931485487448072) (lf 13356277897) (lf 13356277897)) (lf 15973834978) (lf 3457387)) (node (node (lf 14765236372) (lf 128657893703776) (lf 14765236372) (lf 14765236372)) (node (lf 5839167571) (lf 936830091722440724) (lf 5839167571) (lf 5839167571)) (lf 2023603) (lf 1785946)) (node (node (lf 26941055082509) (lf 8043618185729653817398) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564368537) (lf 96761989693466) (lf 14564368537) (lf 14564368537)) (lf 3482023) (lf 131955623329876))) (node (node (node (lf 1245321) (lf 116558702215196) (lf 1245321) (lf 1245321)) (node (lf 1532082) (lf 8254996506) (lf 1532082) (lf 1532082)) (lf 128108474425509) (lf 3178821)) (node (node (lf 1677910025) (lf 125356405981236) (lf 1677910025) (lf 1677910025)) (node (lf 1044953874766020804) (lf 1071938082556772364) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 16175177957) (lf 3473785)) (node (node (lf 87046200935750735069642768) (lf 8043591158634331406380) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 102762974726248130400518164) (lf 8560262109091584475156) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7986798679) (lf 126455380754476)) (node (node (lf 4228243499) (lf 9150548930943806783542) (lf 4228243499) (lf 4228243499)) (node (lf 14765744338) (lf 999887084515311648) (lf 14765744338) (lf 14765744338)) (lf 3326223) (lf 126458870415456))) (node (node (node (lf 5435957261) (lf 8855247889082935050268) (lf 5435957261) (lf 5435957261)) (node (lf 1564855) (lf 7674512142180183867400) (lf 1564855) (lf 1564855)) (lf 131407277777095) (lf 3391829)) (node (node (lf 119307817394325) (lf 119859250413626) (lf 119307817394325) (lf 119307817394325)) (node (lf 100344827939109294114947140) (lf 118753161592844) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1974385) (lf 100065759117336)) (node (node (lf 125906229502117) (lf 8043600170231632674868) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211661586583) (lf 7305658333195195957270) (lf 118211661586583) (lf 118211661586583)) (lf 8121032793) (lf 112162400469046)) (node (node (lf 12282405043) (lf 8634058113476532584506) (lf 12282405043) (lf 12282405043)) (node (lf 14832853149) (lf 8781695105466144456742) (lf 14832853149) (lf 14832853149)) (lf 3490077) (lf 7895909108658213191704))) (node (node (node (lf 46732801155093) (lf 8633995046589074866204) (lf 46732801155093) (lf 46732801155093)) (node (lf 15369674949) (lf 8191075019440519381000) (lf 15369674949) (lf 15369674949)) (lf 16712016103) (lf 3440993)) (node (node (lf 18143888236565) (lf 125358553464916) (lf 18143888236565) (lf 18143888236565)) (node (lf 7449731143) (lf 108856617779212) (lf 7449731143) (lf 7449731143)) (lf 132506789224625) (lf 112160655638556)) (node (node (lf 32438613270563) (lf 8265096207105371308084) (lf 32438613270563) (lf 32438613270563)) (node (lf 66526963769429) (lf 7674737329858134196246) (lf 66526963769429) (lf 66526963769429)) (lf 2007261) (lf 136351925076026)) (node (node (lf 3691405351) (lf 8412679184486756958292) (lf 3691405351) (lf 3691405351)) (node (lf 14967070935) (lf 891817184790626366) (lf 14967070935) (lf 14967070935)) (lf 3162411) (lf 6715389545532692463640)))) (node (node (node (node (lf 2483101701) (lf 8412670144302153367576) (lf 2483101701) (lf 2483101701)) (node (lf 171531867439128) (lf 675614719150833672) (lf 171531867439128) (lf 171531867439128)) (lf 7181492323) (lf 3440955)) (node (node (lf 10256777044239291973655) (lf 116559775957036) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 15638143175) (lf 738671705165299724) (lf 15638143175) (lf 15638143175)) (lf 7315742797) (lf 3457393)) (node (node (lf 4228128799) (lf 128658162139236) (lf 4228128799) (lf 4228128799)) (node (lf 6107586627) (lf 7305631310497920057364) (lf 6107586627) (lf 6107586627)) (lf 1108019663920054450) (lf 1917034)) (node (node (lf 90673421238059478307651596) (lf 8855274924974350483510) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 9150593986187843240088) (lf 118753161986074) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3227913) (lf 125358687682646))) (node (node (node (lf 42334217805837) (lf 128653330300956) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094074925) (lf 96765278240816) (lf 4094074925) (lf 4094074925)) (lf 9003074085041039229092) (lf 3227975)) (node (node (lf 1677893641) (lf 102266795671606) (lf 1677893641) (lf 1677893641)) (node (lf 50032947060803) (lf 82468338319372) (lf 50032947060803) (lf 50032947060803)) (lf 15906676909) (lf 3375485)) (node (node (lf 10805813401) (lf 7896026213243641315372) (lf 10805813401) (lf 10805813401)) (node (lf 9002984002601856041108) (lf 82466190868502) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16712130791) (lf 102266661453876)) (node (node (lf 1450033) (lf 8634103147273783115830) (lf 1450033) (lf 1450033)) (node (lf 6241869909) (lf 1044925280483098660) (lf 6241869909) (lf 6241869909)) (lf 3162391) (lf 128658162139236))) (node (node (node (lf 3288604689) (lf 7896026204447548293148) (lf 3288604689) (lf 3288604689)) (node (lf 1441952) (lf 6493929528659879837704) (lf 1441952) (lf 1441952)) (lf 135805726941351) (lf 3539285)) (node (node (lf 972861642219094152) (lf 131953878499386) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 129756332400836) (lf 972865486348091404) (lf 129756332400836) (lf 129756332400836)) (lf 62129722499121) (lf 117657945423896)) (node (node (lf 15302295717) (lf 8855256909476329340980) (lf 15302295717) (lf 15302295717)) (node (lf 8191327264458147414166) (lf 82468338483222) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1121531563521933528) (lf 123157516910646)) (node (node (lf 1482805) (lf 8855491099955487916090) (lf 1482805) (lf 1482805)) (node (lf 14832804045) (lf 107757106135082) (lf 14832804045) (lf 14832804045)) (lf 3244321) (lf 98966247473176))) (node (node (node (lf 83418980732527781374738436) (lf 8486457122796149047324) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 47834057990211) (lf 7231871349203642138632) (lf 47834057990211) (lf 47834057990211)) (lf 1117024664621465828) (lf 3539297)) (node (node (lf 33537051025429) (lf 136353669906516) (lf 33537051025429) (lf 33537051025429)) (node (lf 62128917192781) (lf 127550328750092) (lf 62128917192781) (lf 62128917192781)) (lf 974947) (lf 125354795368476)) (node (node (lf 10994736881380318601250) (lf 8265105214304626065460) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 123709622509781) (lf 891800691847462938) (lf 123709622509781) (lf 123709622509781)) (lf 16510730462) (lf 123158993305676)) (node (node (lf 3691307031) (lf 9150566961834990714964) (lf 3691307031) (lf 3691307031)) (lf 53332690018337) (lf 3309867) (lf 7822230218754297856024)))) (node (node (node (node (lf 2483200005) (lf 8634040080386325397528) (lf 2483200005) (lf 2483200005)) (node (lf 34638576050203) (lf 82471626653708) (lf 34638576050203) (lf 34638576050203)) (lf 15504023779) (lf 3162431)) (node (node (lf 14362542231) (lf 128654404042796) (lf 14362542231) (lf 14362542231)) (node (lf 14027366537) (lf 855765297221763084) (lf 14027366537) (lf 14027366537)) (lf 7584194605) (lf 3424627)) (node (node (lf 6375596059) (lf 136354877866086) (lf 6375596059) (lf 6375596059)) (node (lf 119861130461395) (lf 8781370836397368541204) (lf 119861130461395) (lf 119861130461395)) (lf 958517) (lf 100067101294636)) (node (node (lf 15839133869) (lf 8265096208204882935862) (lf 15839133869) (lf 15839133869)) (node (lf 52232909840411) (lf 738678304785334304) (lf 52232909840411) (lf 52232909840411)) (lf 3195149) (lf 136353804124246))) (node (node (node (lf 253969) (lf 6862963500321660567580) (lf 253969) (lf 253969)) (node (lf 34638576148527) (lf 666607512983797768) (lf 34638576148527) (lf 34638576148527)) (lf 57731273252903) (lf 3195211)) (node (node (lf 84628054144109948558278664) (lf 119858981978166) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12175328513094859710530) (lf 90162369609740) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 62129856929895) (lf 3473789)) (node (node (lf 123156108116120) (lf 8412634126500250615852) (lf 123156108116120) (lf 123156108116120)) (node (lf 52232641470535) (lf 936831191234068502) (lf 52232641470535) (lf 52232641470535)) (lf 2023639) (lf 119858847760436)) (node (node (lf 1369155862660497424) (lf 8633995063081749282874) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 6510321741) (lf 91264431505446) (lf 6510321741) (lf 6510321741)) (lf 3293463) (lf 131956831289446))) (node (node (node (lf 1812111379) (lf 8633895967397272535068) (lf 1812111379) (lf 1812111379)) (node (lf 97322144410151951708749891) (lf 675614715862499336) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 1908841) (lf 3490135)) (node (node (lf 50031738724379) (lf 123158993305676) (lf 50031738724379) (lf 50031738724379)) (node (lf 5436465227) (lf 999890383049900044) (lf 5436465227) (lf 5436465227)) (lf 13577312605488510795824) (lf 126454038577176)) (node (node (lf 1324114368627269666) (lf 8264979113515059462196) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 9076798001593970114710) (lf 7231916392896497319958) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1007725) (lf 112162668904506)) (node (node (lf 3557072917) (lf 9150539935839179931724) (lf 3557072917) (lf 3557072917)) (node (lf 1826911) (lf 122052099522602) (lf 1826911) (lf 1826911)) (lf 3227941) (lf 116558433779736))) (node (node (node (lf 117110136348821) (lf 8043744272225569259548) (lf 117110136348821) (lf 117110136348821)) (node (lf 1468229558850871362) (lf 792708306174345224) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 109412288176133265261609034) (lf 3457381)) (node (node (lf 85837127663781805736280084) (lf 126458199326806) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12396644407632502292496) (lf 675621310784782356) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1007699) (lf 136349911810076)) (node (node (lf 26941055131661) (lf 8412724202890844700724) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101272279) (lf 90162772344858) (lf 15101272279) (lf 15101272279)) (lf 3162371) (lf 131955086458956)) (node (node (lf 105015642841255) (lf 9150666041026793046100) (lf 105015642841255) (lf 105015642841255)) (lf 12986944728738600517664) (lf 3178801) (lf 7527091320773662916632))))) (node (node (node (node (node (lf 548869) (lf 8855256894083166552088) (lf 548869) (lf 548869)) (node (lf 1107986125593821334) (lf 9150593986731289870426) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1013431976714764496) (lf 3522869)) (node (node (lf 954862087519273109) (lf 8855464061865049227292) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 14027382981) (lf 936823494653067272) (lf 14027382981) (lf 14027382981)) (lf 130857723322594) (lf 3359083)) (node (node (lf 10738704532) (lf 136354072559706) (lf 10738704532) (lf 10738704532)) (node (lf 132506252353741) (lf 81366679240724) (lf 132506252353741) (lf 132506252353741)) (lf 2007251) (lf 1671244)) (node (node (lf 33538124898317) (lf 7527109351664846848054) (lf 33538124898317) (lf 33538124898317)) (node (lf 15101272277) (lf 972868784883023898) (lf 15101272277) (lf 15101272277)) (lf 3293443) (lf 125358553464916))) (node (node (node (lf 145136608681988) (lf 100066027552796) (lf 145136608681988) (lf 145136608681988)) (node (lf 94905178115550791936065562) (lf 747680009770287126) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 107598678076773038304280612) (lf 3350935)) (node (node (lf 18143619768341) (lf 117659824472116) (lf 18143619768341) (lf 18143619768341)) (node (lf 14564335753) (lf 972858889278226444) (lf 14564335753) (lf 14564335753)) (lf 15906726117) (lf 3408249)) (node (node (lf 53328528777241) (lf 6862999537914772619308) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933972254741) (lf 792714903244111892) (lf 48933972254741) (lf 48933972254741)) (lf 8121147495) (lf 119858310889516)) (node (node (lf 4228259887) (lf 8486466144289054965814) (lf 4228259887) (lf 4228259887)) (node (lf 122060556427474) (lf 891800692116209696) (lf 122060556427474) (lf 122060556427474)) (lf 3244303) (lf 131956025983066))) (node (node (node (lf 1140957193) (lf 8043591149838238384156) (lf 1140957193) (lf 1140957193)) (node (lf 11732412989545260630046) (lf 5903624711100845686792) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 131407277777123) (lf 3244369)) (node (node (lf 119307817394327) (lf 112162668904506) (lf 119307817394327) (lf 119307817394327)) (node (lf 42336231399437) (lf 107756703137804) (lf 42336231399437) (lf 42336231399437)) (lf 16175194343) (lf 1245208)) (node (node (lf 55528894341157) (lf 6863008549512073887796) (lf 55528894341157) (lf 55528894341157)) (node (lf 122610110881943) (lf 8191075027137100775446) (lf 122610110881943) (lf 122610110881943)) (lf 2039929) (lf 131953475846196)) (node (node (lf 3959873587) (lf 8855392020763685584954) (lf 3959873587) (lf 3959873587)) (node (lf 15101305051) (lf 936839987327483942) (lf 15101305051) (lf 15101305051)) (lf 3244315) (lf 6715317487938654404632))) (node (node (node (lf 46731190509587) (lf 7822338307344378200092) (lf 46731190509587) (lf 46731190509587)) (node (lf 11953940561512599404548) (lf 972852292208508936) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 132506789404901) (lf 3277151)) (node (node (lf 10404368998033204142098) (lf 117661971955796) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 6375989323) (lf 1044931877552914444) (lf 6375989323) (lf 6375989323)) (lf 132507192074417) (lf 98966515908636)) (node (node (lf 15436529831) (lf 8043699249423435006004) (lf 15436529831) (lf 15436529831)) (node (lf 66526963769431) (lf 7305793441184017317910) (lf 66526963769431) (lf 66526963769431)) (lf 892989) (lf 126456320278586)) (node (node (lf 1098977826827436180) (lf 8634103159368411021388) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 105784551419033653416149022) (lf 999895880608333872) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260711) (lf 128653061865496)))) (node (node (node (node (lf 1161964990027153412) (lf 8412553050711841521688) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 8120623129) (lf 8855491120846208843872) (lf 8120623129) (lf 8120623129)) (lf 1859683) (lf 3309881)) (node (node (lf 10256632915856673923090) (lf 100067101294636) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 14564335815) (lf 675621309442588684) (lf 14564335815) (lf 14564335815)) (lf 1941613) (lf 3285391)) (node (node (lf 120957017759892) (lf 131956428636256) (lf 120957017759892) (lf 120957017759892)) (node (lf 6107603027) (lf 972858889278275604) (lf 6107603027) (lf 6107603027)) (lf 1859795) (lf 1835104)) (node (node (lf 33538393350157) (lf 8264979114614571089974) (lf 33538393350157) (lf 33538393350157)) (node (lf 16711950553) (lf 104458571202586) (lf 16711950553) (lf 16711950553)) (lf 3514795) (lf 136353669906516))) (node (node (node (lf 24740957921293) (lf 119857237147676) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094124085) (lf 1044925281758674980) (lf 4094124085) (lf 4094124085)) (lf 128108474179749) (lf 3195205)) (node (node (lf 48929945346057) (lf 126455917625396) (lf 48929945346057) (lf 48929945346057)) (node (lf 972891882010476680) (lf 82465117093900) (lf 972891882010476680) (lf 972891882010476680)) (lf 16175177933) (lf 3506553)) (node (node (lf 10625756950164884652056) (lf 8264952087519248678956) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 121510330785989) (lf 720658405899059222) (lf 121510330785989) (lf 121510330785989)) (lf 7986798647) (lf 128654404042796)) (node (node (lf 7449468971) (lf 8265123229802647207990) (lf 7449468971) (lf 7449468971)) (node (lf 14899962066) (lf 1071944679626981408) (lf 14899962066) (lf 14899962066)) (lf 3178773) (lf 128657893703776))) (node (node (node (lf 2214731785) (lf 6863008536317934354460) (lf 2214731785) (lf 2214731785)) (node (lf 12819243169) (lf 675614712641273864) (lf 12819243169) (lf 12819243169)) (lf 131407277777063) (lf 3424597)) (node (node (lf 119307280490633) (lf 123157785346106) (lf 119307280490633) (lf 119307280490633)) (node (lf 100344827939109294114897932) (lf 87963749056524) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129856913457) (lf 102264782405656)) (node (node (lf 12081004709) (lf 8264961099116549947444) (lf 12081004709) (lf 12081004709)) (node (lf 122609976533143) (lf 747680006481952790) (lf 122609976533143) (lf 122609976533143)) (lf 13872496543863466164312) (lf 116560447045686)) (node (node (lf 12550840499) (lf 9150566947541339553850) (lf 12550840499) (lf 12550840499)) (node (lf 15101305045) (lf 96761989693482) (lf 15101305045) (lf 15101305045)) (lf 3522845) (lf 8264843990133075312664))) (node (node (node (lf 46731190509573) (lf 7896161312436369653788) (lf 46731190509573) (lf 46731190509573)) (node (lf 125908377247941) (lf 738665110645800968) (lf 125908377247941) (lf 125908377247941)) (lf 16175145189) (lf 3473761)) (node (node (lf 18143888236557) (lf 126458065109076) (lf 18143888236557) (lf 18143888236557)) (node (lf 1712209) (lf 114354578604044) (lf 1712209) (lf 1712209)) (lf 1085498367919587536) (lf 116558702215196)) (node (node (lf 58827831877675) (lf 8412670159695316156468) (lf 58827831877675) (lf 58827831877675)) (node (lf 53332287332377) (lf 936831191234461718) (lf 53332287332377) (lf 53332287332377)) (lf 1941725) (lf 116561923440716)) (node (node (lf 3691405335) (lf 8634040113371674230868) (lf 3691405335) (lf 3691405335)) (node (lf 123160269373654) (lf 972881979022852158) (lf 123160269373654) (lf 123160269373654)) (lf 3195179) (lf 6715425574329711493144)))) (node (node (node (node (lf 4630585349) (lf 8486457120597125791768) (lf 4630585349) (lf 4630585349)) (node (lf 1531963) (lf 747672313188892680) (lf 1531963) (lf 1531963)) (lf 6913024067) (lf 3473723)) (node (node (lf 10256777044239291965458) (lf 117659287601196) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 14564253833) (lf 747678904554258444) (lf 14564253833) (lf 14564253833)) (lf 7315742765) (lf 3482023)) (node (node (lf 6375612447) (lf 131956697071716) (lf 6375612447) (lf 6375612447)) (node (lf 14430150867) (lf 720657309206052884) (lf 14430150867) (lf 14430150867)) (lf 991349) (lf 1966192)) (node (node (lf 90673421238057828838834188) (lf 8633995060882726027318) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1794139) (lf 122052099522586) (lf 1794139) (lf 1794139)) (lf 3260681) (lf 126458199326806))) (node (node (node (lf 9887652997286160605188) (lf 131951865233436) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4094074909) (lf 104461456982078) (lf 4094074909) (lf 4094074909)) (lf 9003056068993060733092) (lf 3260743)) (node (node (lf 2214797321) (lf 112162400469046) (lf 2214797321) (lf 2214797321)) (node (lf 58829979623499) (lf 936831191234035724) (lf 58829979623499) (lf 58829979623499)) (lf 15906480301) (lf 3391869)) (node (node (lf 123705863938201) (lf 8264961094718503436332) (lf 123705863938201) (lf 123705863938201)) (node (lf 9003002018649834291348) (lf 882787994900316182) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16712130775) (lf 112162266251316)) (node (node (lf 62125695688749) (lf 8855473083357955145782) (lf 62125695688749) (lf 62125695688749)) (node (lf 6241869901) (lf 792723699337134116) (lf 6241869901) (lf 6241869901)) (lf 3211543) (lf 131956697071716))) (node (node (node (lf 5436088337) (lf 8043600157037493141532) (lf 5436088337) (lf 5436088337)) (node (lf 4765294659) (lf 7010438362724686807048) (lf 4765294659) (lf 4765294659)) (lf 131407143297191) (lf 3359063)) (node (node (lf 972865490711134344) (lf 136351925076026) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 129757137731789) (lf 90164919828492) (lf 129757137731789) (lf 129757137731789)) (lf 62129454063665) (lf 119856968712216)) (node (node (lf 125356406571173) (lf 7527109350565335220276) (lf 125356406571173) (lf 125356406571173)) (node (lf 9076798002144061571222) (lf 936831191234199574) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1007723) (lf 125356540198966)) (node (node (lf 3557187605) (lf 9150666026733141884986) (lf 3557187605) (lf 3557187605)) (node (lf 14832803997) (lf 108856617779242) (lf 14832803997) (lf 14832803997)) (lf 3277089) (lf 100065759117336))) (node (node (node (lf 99516339658901) (lf 8634031075386093895708) (lf 99516339658901) (lf 99516339658901)) (node (lf 56630151012419) (lf 7305658325498614562824) (lf 56630151012419) (lf 56630151012419)) (lf 1925227) (lf 3375461)) (node (node (lf 18143888187405) (lf 119861129461846) (lf 18143888187405) (lf 18143888187405)) (node (lf 62127843418129) (lf 130849266286604) (lf 62127843418129) (lf 62127843418129)) (lf 974931) (lf 126454307012636)) (node (node (lf 1417261) (lf 8486466143189543338036) (lf 1417261) (lf 1417261)) (node (lf 14564384981) (lf 87965896540186) (lf 14564384981) (lf 14564384981)) (lf 16510730430) (lf 125358016593996)) (node (node (lf 7986405415) (lf 8855446078252865290324) (lf 7986405415) (lf 7986405415)) (lf 53332689952801) (lf 3375405) (lf 8264952076524132401176)))) (node (node (node (node (lf 4630683653) (lf 8486511163792654336024) (lf 4630683653) (lf 4630683653)) (node (lf 32439015923739) (lf 7852343308) (lf 32439015923739) (lf 32439015923739)) (lf 15772459235) (lf 3211583)) (node (node (lf 117659959230615) (lf 131952938975276) (lf 117659959230615) (lf 117659959230615)) (node (lf 15638143173) (lf 882786895388639244) (lf 15638143173) (lf 15638143173)) (lf 7315693645) (lf 3473779)) (node (node (lf 4228112407) (lf 131957099724906) (lf 4228112407) (lf 4228112407)) (node (lf 1744981) (lf 738671705568083988) (lf 1744981) (lf 1744981)) (lf 2040053) (lf 102266124582956)) (node (node (lf 15839109284) (lf 8412670160794827784246) (lf 15839109284) (lf 15839109284)) (node (lf 50033349713947) (lf 747685504040091680) (lf 50033349713947) (lf 50033349713947)) (lf 3260685) (lf 123159932829786))) (node (node (node (lf 385041) (lf 6715425576528734748700) (lf 385041) (lf 385041)) (node (lf 34638576148511) (lf 882780298318807048) (lf 34638576148511) (lf 34638576148511)) (lf 61029808136231) (lf 3457357)) (node (node (lf 88520954929301) (lf 123157516910646) (lf 88520954929301) (lf 88520954929301)) (node (lf 12175328519692063694914) (lf 91262015455244) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 62129856929839) (lf 3506557)) (node (node (lf 2617548835) (lf 8633995055385167888428) (lf 2617548835) (lf 2617548835)) (node (lf 52232641372183) (lf 720658406570197014) (lf 52232641372183) (lf 52232641372183)) (lf 2023607) (lf 123157382692916)) (node (node (lf 16174686381) (lf 8855355991966666555450) (lf 16174686381) (lf 16174686381)) (node (lf 6510321693) (lf 936839987327221798) (lf 6510321693) (lf 6510321693)) (lf 3408153) (lf 131957099724906))) (node (node (node (lf 1812127763) (lf 8855256896282189807644) (lf 1812127763) (lf 1812127763)) (node (lf 1613893) (lf 7674521149379438624776) (lf 1613893) (lf 1613893)) (lf 62129454243941) (lf 3359067)) (node (node (lf 32437673615379) (lf 125358016593996) (lf 32437673615379) (lf 32437673615379)) (node (lf 5436465223) (lf 107756703268876) (lf 5436465223) (lf 5436465223)) (lf 13577312604388730732592) (lf 128653061865496)) (node (node (lf 1324114369164197927) (lf 8486340042399976734772) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1777753) (lf 7305703369191469744150) (lf 1777753) (lf 1777753)) (lf 1007709) (lf 116560715481146)) (node (node (lf 93091568025196665124454420) (lf 8412679180088710447180) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332690034775) (lf 127550328750122) (lf 53332690034775) (lf 53332690034775)) (lf 3309861) (lf 117657945423896))) (node (node (node (lf 98966516727957) (lf 8855401011470265925660) (lf 98966516727957) (lf 98966516727957)) (node (lf 1468229559387799623) (lf 855758700957646856) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 109412288176133265261609002) (lf 3506533)) (node (node (lf 85837127663781805736280076) (lf 128657222615126) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12396716465226540220432) (lf 7010438369321756573716) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 811091) (lf 1409068)) (node (node (lf 59926672416811) (lf 8486511179185817124916) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709622509721) (lf 792723697592205338) (lf 123709622509721) (lf 123709622509721)) (lf 3187075) (lf 136353133035596)) (node (node (lf 105015642742935) (lf 8412697199984778100822) (lf 105015642742935) (lf 105015642742935)) (lf 12986944728738600452128) (lf 3211569) (lf 7822239225953552613400))))) (node (node (node (node (node (lf 286739) (lf 9150404799263056248856) (lf 286739) (lf 286739)) (node (lf 1107989974220062870) (lf 8855491117547673960538) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1013431976714764448) (lf 3424567)) (node (node (lf 1237015) (lf 8855491083462813499420) (lf 1237015) (lf 1237015)) (node (lf 14564253893) (lf 972852292208902152) (lf 14564253893) (lf 14564253893)) (lf 15973843179) (lf 3391851)) (node (node (lf 120957017759892) (lf 125359358771296) (lf 120957017759892) (lf 120957017759892)) (node (lf 131956429430988) (lf 891794094777647124) (lf 131956429430988) (lf 131956429430988)) (lf 2023651) (lf 1736788)) (node (node (lf 59926403964941) (lf 7822257256844736544822) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709622493337) (lf 4966400026) (lf 123709622493337) (lf 123709622493337)) (lf 3318163) (lf 126458065109076))) (node (node (node (lf 145137145552900) (lf 102265050841116) (lf 145137145552900) (lf 145137145552900)) (node (lf 12752216242) (lf 7852081178) (lf 12752216242) (lf 12752216242)) (lf 107598678076771388835266596) (lf 3547567)) (node (node (lf 1677910037) (lf 119858847760436) (lf 1677910037) (lf 1677910037)) (node (lf 15638077577) (lf 999880487445102604) (lf 15638077577) (lf 15638077577)) (lf 15906726093) (lf 3424633)) (node (node (lf 53328528777233) (lf 7527082324569524437036) (lf 53328528777233) (lf 53328528777233)) (node (lf 102762974726248130400632900) (lf 855765298027413524) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121147479) (lf 123156845821996)) (node (node (lf 7449485359) (lf 8634040096878999814198) (lf 7449485359) (lf 7449485359)) (node (lf 122060556427474) (lf 936836688792600608) (lf 122060556427474) (lf 122060556427474)) (lf 3260687) (lf 136354072559706))) (node (node (node (lf 2214731789) (lf 8264952078723155656732) (lf 2214731789) (lf 2214731789)) (node (lf 12819325111) (lf 7010429355525432049672) (lf 12819325111) (lf 12819325111)) (lf 128108608643271) (lf 3260753)) (node (node (lf 119307280507017) (lf 116560715481146) (lf 119307280507017) (lf 119307280507017)) (node (lf 59928551710733) (lf 108856348983308) (lf 59928551710733) (lf 59928551710733)) (lf 16040943847) (lf 94568200896536)) (node (node (lf 10773132750418740527108) (lf 7822239241346715402292) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 119311441649815) (lf 738672807227195414) (lf 119311441649815) (lf 119311441649815)) (lf 8121147497) (lf 136351522422836)) (node (node (lf 3959840803) (lf 8043744288718243676218) (lf 3959840803) (lf 3959840803)) (node (lf 14832853205) (lf 972868784883318822) (lf 14832853205) (lf 14832853205)) (lf 3277083) (lf 6862891440528599253016))) (node (node (node (lf 29139004497941) (lf 7896125283639350624284) (lf 29139004497941) (lf 29139004497941)) (node (lf 14295867589) (lf 6125039683181291503624) (lf 14295867589) (lf 14295867589)) (lf 136904835916005) (lf 3318163)) (node (node (lf 10404369013426501156891) (lf 119860995244116) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 7449731147) (lf 104458571202572) (lf 7449731147) (lf 7449731147)) (lf 132507191877809) (lf 100066027552796)) (node (node (lf 15436529831) (lf 8265060178308352278580) (lf 15436529831) (lf 15436529831)) (node (lf 53332287348761) (lf 882787995303313430) (lf 53332287348761) (lf 53332287348761)) (lf 761917) (lf 128655343566906)) (node (node (lf 134152566636692) (lf 8855464088253328293964) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101321435) (lf 1044931877553127472) (lf 15101321435) (lf 15101321435)) (lf 3309863) (lf 131951596797976)))) (node (node (node (node (lf 872488965) (lf 8043699234030272217112) (lf 872488965) (lf 872488965)) (node (lf 8120606745) (lf 9150666047623862812768) (lf 8120606745) (lf 8120606745)) (lf 6913040483) (lf 3359035)) (node (node (lf 10256777031044749778962) (lf 102266124582956) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 15638077639) (lf 81365605449740) (lf 15638077639) (lf 15638077639)) (lf 7584194667) (lf 3408241)) (node (node (lf 2214846491) (lf 136354475212896) (lf 2214846491) (lf 2214846491)) (node (lf 5704933443) (lf 1071938082556821524) (lf 5704933443) (lf 5704933443)) (lf 1859763) (lf 1867876)) (node (node (lf 59926672416781) (lf 8412553067204515938358) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101272217) (lf 108856617779226) (lf 15101272217) (lf 15101272217)) (lf 3178761) (lf 119861129461846))) (node (node (node (lf 24740957888517) (lf 123155772080156) (lf 24740957888517) (lf 24740957888517)) (node (lf 4094124077) (lf 7852343338) (lf 4094124077) (lf 4094124077)) (lf 130307497435301) (lf 3162439)) (node (node (lf 5972893719) (lf 128654940913716) (lf 5972893719) (lf 5972893719)) (node (lf 1044953874766020744) (lf 82466190835724) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 16175177901) (lf 3187075)) (node (node (lf 10625756950164884652048) (lf 8486313016404165951532) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 9003002018649834406084) (lf 738672804676976662) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986667575) (lf 131952938975276)) (node (node (lf 4228243495) (lf 8412724203990356328502) (lf 4228243495) (lf 4228243495)) (node (lf 1810525) (lf 747687703063347236) (lf 1810525) (lf 1810525)) (lf 3195157) (lf 131956428636256))) (node (node (node (lf 3288473609) (lf 7527091322972686172188) (lf 3288473609) (lf 3288473609)) (node (lf 1556656) (lf 5903633718300100444168) (lf 1556656) (lf 1556656)) (lf 128108608413863) (lf 3473749)) (node (node (lf 720660063086346376) (lf 125356808634426) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1062970472298815684) (lf 891800691847462924) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 62129856716849) (lf 112160387203096)) (node (node (lf 125356406571173) (lf 8486322028001467220020) (lf 125356406571173) (lf 125356406571173)) (node (lf 135804116066455) (lf 7674593214670058078230) (lf 135804116066455) (lf 135804116066455)) (lf 136905708437736) (lf 117659958689846)) (node (node (lf 12550856883) (lf 8634103149472806371386) (lf 12550856883) (lf 12550856883)) (node (lf 15101305037) (lf 1044931877552914474) (lf 15101305037) (lf 15101305037)) (lf 3178785) (lf 8486204919017992585240))) (node (node (node (lf 46732801187861) (lf 8043735265026314502172) (lf 46732801187861) (lf 46732801187861)) (node (lf 125358554316997) (lf 6494001586253917896712) (lf 125358554316997) (lf 125358554316997)) (lf 16712016101) (lf 3490145)) (node (node (lf 33537319477275) (lf 128657088397396) (lf 33537319477275) (lf 33537319477275)) (node (lf 62127843434573) (lf 118753161986060) (lf 62127843434573) (lf 62127843434573)) (lf 974965) (lf 119857237147676)) (node (node (lf 58827831894059) (lf 8486457135990288580660) (lf 58827831894059) (lf 58827831894059)) (node (lf 66526426865689) (lf 8781695096670051434518) (lf 66526426865689) (lf 66526426865689)) (lf 16376496348) (lf 117661435084876)) (node (node (lf 4228309031) (lf 8855401042256591503444) (lf 4228309031) (lf 4228309031)) (node (lf 1843297) (lf 999903577189728318) (lf 1843297) (lf 1843297)) (lf 3244331) (lf 6862999526919656341528)))) (node (node (node (node (lf 1409392645) (lf 8634031073187070640152) (lf 1409392645) (lf 1409392645)) (node (lf 34638710399003) (lf 74774643032072) (lf 34638710399003) (lf 34638710399003)) (lf 7181459523) (lf 3506491)) (node (node (lf 118209782161559) (lf 123156845821996) (lf 118209782161559) (lf 118209782161559)) (node (lf 15637995657) (lf 81366679191564) (lf 15637995657) (lf 15637995657)) (lf 7584194661) (lf 3359091)) (node (node (lf 2080595991) (lf 136354743648356) (lf 2080595991) (lf 2080595991)) (node (lf 14698586323) (lf 7674566191972782178324) (lf 14698586323) (lf 14698586323)) (lf 958565) (lf 2031736)) (node (node (lf 130304007577765) (lf 8855355989767643299894) (lf 130304007577765) (lf 130304007577765)) (node (lf 52233044189259) (lf 130849266286618) (lf 52233044189259) (lf 52233044189259)) (lf 3293449) (lf 128657222615126))) (node (node (node (lf 9887797112474236461060) (lf 136349911810076) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 4094009373) (lf 104461859635262) (lf 4094009373) (lf 4094009373)) (lf 9003074085041038983332) (lf 3293511)) (node (node (lf 5972959257) (lf 116560447045686) (lf 5972959257) (lf 5972959257)) (node (lf 58829979639883) (lf 999881586956746764) (lf 58829979639883) (lf 58829979639883)) (lf 8855504637150434525356) (lf 3416479)) (node (node (lf 15100813469) (lf 8486322023603420708908) (lf 15100813469) (lf 15100813469)) (node (lf 1761367) (lf 891795194289274902) (lf 1761367) (lf 1761367)) (lf 16712130743) (lf 116560312827956)) (node (node (lf 1369121227842879504) (lf 7822338323837052616762) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6241869853) (lf 8560081973902582349860) (lf 6241869853) (lf 6241869853)) (lf 3227927) (lf 136354743648356))) (node (node (node (lf 5436219409) (lf 8264961085922410414108) (lf 5436219409) (lf 5436219409)) (node (lf 5033730115) (lf 7231799291609604079624) (lf 5033730115) (lf 5033730115)) (lf 9076843046387410583718) (lf 3408215)) (node (node (lf 32437673631771) (lf 116561923440716) (lf 32437673631771) (lf 32437673631771)) (node (lf 129757137707204) (lf 1044925280483049484) (lf 129757137707204) (lf 129757137707204)) (lf 13577312605488510992464) (lf 123155503644696)) (node (node (lf 56628540137507) (lf 7822257255745224917044) (lf 56628540137507) (lf 56628540137507)) (node (lf 9076770979996205891734) (lf 972859988790034454) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1007707) (lf 128655075131446)) (node (node (lf 4094074917) (lf 8265096220299510841420) (lf 4094074917) (lf 4094074917)) (node (lf 14832738461) (lf 114354578604074) (lf 14832738461) (lf 14832738461)) (lf 3293473) (lf 102264782405656))) (node (node (node (lf 117108525703317) (lf 8855392004271011168284) (lf 117108525703317) (lf 117108525703317)) (node (lf 56630687948871) (lf 747672309900558344) (lf 56630687948871) (lf 56630687948871)) (lf 59930564976683) (lf 3391845)) (node (node (lf 33537319477269) (lf 123159664394326) (lf 33537319477269) (lf 33537319477269)) (node (lf 62128917192721) (lf 5903633724897170210836) (lf 62128917192721) (lf 62128917192721)) (lf 974899) (lf 128653330300956)) (node (node (lf 26941055131685) (lf 8265123228703135580212) (lf 26941055131685) (lf 26941055131685)) (node (lf 136903762043093) (lf 972865486348091418) (lf 136903762043093) (lf 136903762043093)) (lf 16510599358) (lf 126457528238156)) (node (node (lf 34638307581975) (lf 9150593983432754987092) (lf 34638307581975) (lf 34638307581975)) (lf 53332287299617) (lf 3457325) (lf 8486313005409049673752)))) (node (node (node (node (lf 1122313) (lf 9150666008041444212760) (lf 1122313) (lf 1122313)) (node (lf 94905178124558541550665770) (lf 8254996492) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 15772475619) (lf 3244351)) (node (node (lf 117659959230615) (lf 102266661453876) (lf 117659959230615) (lf 117659959230615)) (node (lf 14564237449) (lf 891794094777597964) (lf 14564237449) (lf 14564237449)) (lf 7315693613) (lf 3506547)) (node (node (lf 6375596055) (lf 136355146301546) (lf 6375596055) (lf 6375596055)) (node (lf 48933972369477) (lf 6493992585651732906004) (lf 48933972369477) (lf 48933972369477)) (lf 2007269) (lf 112161729380396)) (node (node (lf 129754184655012) (lf 8634031089679745056822) (lf 129754184655012) (lf 129754184655012)) (node (lf 104576584825608357357961290) (lf 87965896622112) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3293453) (lf 125358956118106))) (node (node (node (lf 647185) (lf 6862999529118679597084) (lf 647185) (lf 647185)) (node (lf 11732412989545260630046) (lf 74771756843016) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 65427854647335) (lf 3490125)) (node (node (lf 84122774184073) (lf 125356540198966) (lf 84122774184073) (lf 84122774184073)) (node (lf 1679437) (lf 2818785292) (lf 1679437) (lf 1679437)) (lf 62129856897071) (lf 3539325)) (node (node (lf 2885984291) (lf 8855355984270085161004) (lf 2885984291) (lf 2885984291)) (node (lf 65427317907479) (lf 7231844335302459260950) (lf 65427317907479) (lf 65427317907479)) (lf 16577781975) (lf 125356405981236)) (node (node (lf 16107577516) (lf 7896161328929044070458) (lf 16107577516) (lf 16107577516)) (node (lf 6241820749) (lf 792724798848761894) (lf 6241820749) (lf 6241820749)) (lf 3522841) (lf 136355146301546))) (node (node (node (lf 5570256915) (lf 7822257242551085383708) (lf 5570256915) (lf 5570256915)) (node (lf 46734412128323) (lf 8191029983444245594120) (lf 46734412128323) (lf 46734412128323)) (lf 66527500755045) (lf 3391835)) (node (node (lf 50031738740763) (lf 126457528238156) (lf 50031738740763) (lf 50031738740763)) (node (lf 6376005711) (lf 4966400012) (lf 6376005711) (lf 6376005711)) (lf 132507192107241) (lf 136349643374616)) (node (node (lf 10847144912193109418018) (lf 8633913994989921583156) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 53332287348821) (lf 792716002755739670) (lf 53332287348821) (lf 53332287348821)) (lf 1007677) (lf 119859250413626)) (node (node (lf 99517816152213) (lf 8855419052257054507084) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690034767) (lf 882802288954474544) (lf 53332690034767) (lf 53332690034767)) (lf 3162407) (lf 119856968712216))) (node (node (node (lf 116558702772373) (lf 8265123215508996046876) (lf 116558702772373) (lf 116558702772373)) (node (lf 12027736550504854511682) (lf 882780298721918984) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 109412288176133265261412394) (lf 3539301)) (node (node (lf 85837127663780156267462668) (lf 131955757547606) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12396716473473078771728) (lf 7231799298206673846292) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 811059) (lf 1474612)) (node (node (lf 33538124898341) (lf 8855446060660679245876) (lf 33538124898341) (lf 33538124898341)) (node (lf 16711885015) (lf 855774093314916378) (lf 16711885015) (lf 16711885015)) (lf 3195139) (lf 117661971955796)) (node (node (lf 855784546461073558) (lf 8412724221582542372950) (lf 855784546461073558) (lf 855784546461073558)) (lf 12986944727638820388896) (lf 3244337) (lf 7896026202248525037592))))))
set_option maxRecDepth 524288 in
private def p18331 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xca210fc559043d0e8e2ab83a28743155c1d0468d8aae2802112c5590449088e2ac82228443156411043278a320c9a214c5170851108e28b8422884b145c212468b8d521a6a32cc6a90cb1181e35486068cf31aa433c46718d6e1aca304c6a10c11176e35085da8b631a842d846278d5e32022bdc6af0af5186631386188c0b189c30245f98c4e17e22e6c6270b9916fe31385be8cdf19c433746638ce2198a32dc6710cb5194633886508c7f19c431f45cb8ce2172a12dc69504b51a1634a868a8d071a54341463d8d2a18f233dc6950cf5160e36085828d031b0434246678d821a02306c6670c19177633385dc8ccb1a34332460b8d1a182a2eac68d0ba915fe358857e8c5b1ac431645d98d6217622b4c6bf0ad11ad635e85688d671ad42b4469f8d6615a234ec6bb0ad11a5e35c85688a071a7c28146298d3a140a2c1c6970a05096e314825a801b160c006457f8afe00322bdc57b001931e60268020847f086c08c81ab047d313602e8c4c98af043c62b4c758aae31d21bbc53506ed10ce28f843283cb148c0f243318a420cc2218c51f086110de28f8436886b147c21a43358a420cd2199c52106650cbe290832e83c7148c0f141e78a46079a2a7c51d0a9d154e28e85529813148c604457d834215f2191c073061e0c8c5fd402198f20082641c17503a6053263bca4901e228fa631c0bd0131315e02d80eb01c5312e1fb8c4a98670ba463f45f78d2a17da30ec04f0b0316042f745fb808604a22f9c04f18c517ae20e84888bbf0504012858f0d5e177c2f58c33047a05ca2f6c1af0bcf05042e3c21b02e617b4358861d0232315a2e1c5c301da03ac55045c395a203c458a45a9843605cc2f986670b3e09cc00080348b0b030c04c424583de0912139c119043602562e380e2808717542e8868d0d6217c42e18c828073012409e818b003205642f385df0cce1abc2d485850b3e16ec2fd8043001a00e404a81b904e60bbc5ea829117ad31ce0db8175029930fe08c81f718ed171e2e381728c47130c2bc45c798e6171a30fc6670c4509160d782448bc7045c0f98c3e848b046410d8c33048a178c350861e992307bc0f88b4c8b831abc2e040a580b202940464c8f85020d5a635cc6b02e5169e2d3804298af07bc62b4c8d871e102a645c0bf00553226317858e990f16242d042bd84b20af2628cc51008532160d48c328c771ac431d4c55808631540474c4b8052312c0984c8382e6001c0714c598b2617ba2d0c2db18b10bf602185a10d5e190417e4c399872010a2d5c5ab00850af623c82bc990316840214c7f80861684357858f004930d661a815a8d331adc34c850298fb004c0104c57843608fa61fcc570cce179c0ac8007000630fa62bc5970b76315a628cc5102b9188634686208b8b017408b821b03ee038c63b85b70b89310e0068043188615fa63dc6670be518e61a2809a8c4b189431c45a38b46010a63ccc4b025131de02e808c98eb0ec418883dd0741184635b861098e71a342f84c718be6199c2cf4c6f8ad21a9435b86b48b1b1634328465f8d6e197a353c6a90d4d31b62d4804292a308e4128464b8d6e192a401c803041e2542635c043188617b2634c6af0bd5319e0a0843d02bd319635085e29897174c2c9c6a10b25183e360860e8afb05c42f5857d1895318e00880208b371ac42cd4bfb8a0615a45fd869698c3109461dc503187619d22f0c14118b605c42f08c538d6217b2628cc530bc5162631c80430b1216aa2c3c5df0bce15f42c3858f0c6e31422d2c5a500853146628802498bf010c13d85a50c671a843194c5d8bce199c31b4c5b8282056a62cc25904f5315e0108001011917f601a81b70b361ac42fe45b78d4216da62ac5b718a71a842d246018b0e1802628c00504f516ce35785b2989f1a342e34c3d987a177a626c1170119312e2fd81b69893030c0154c478d5e177a622c6b10b8518be357862e98871ac42d14c39987216a2620c1290bbe1abc2e74c2f808630bc2e745818b02164c01445b98b721a342f24c3f811a00842d98c3d8d5e163a2d7c6b10b5d30ee36086969873056461bc5870bcd1a1e35b8686986b179c02185870b5130ce0a08158986306dc02185fb185f1abc2d0469389b2162e2c586928aa3148413383d3065d0dde29083770aa130b6298851d071215422c6c58d0d5930ae090825298530ef409283fa984f025c1024c2581b603ea611c0751837148c0e581e287fb15a41fe8c1b0d69308629b8c14983f0fec28c830b0cd619341944c1d87f2192c60dc6b70cd13066290831506f20f5403b8330982f14840e6807903c50dfe29a837f182b14742a8469b8d36140a2e4c5c90c9b1aa43264c138a6215d2608c6490cbb1b0432e46558d821952301c6a90c050d9e297836701160d02167c4a707920b3a607c6a70d5219aa606c1df00f9078629181e08c371abc30d4c0b8d1a16e2604c1cd03c1301e2b486790d521ae21acc00504f20d6417e4c05817a01fa601c4b50add300628e85310aa10d6631786af0c810d4e1ac850906a52ffe25a85058a0a2ff61eb856e97f71b043594bf98aae124c15a847e8cef1adc33b4bf78aae0ed425081910ad217dc34a86ba97eb155c1da82b5074528061d883a093eb1434284816108ad27be4f789f506c228024f7c36506d627ba5f9c49907760b2a2a6c5150a99) (ReplayFast.packedGroup 6 0x8a445940418952067201cc039177e2e2c5e681a90082028c63d8a7b016a02e405580b317422f8c5af8b2518c62b8c0f48639013601146428be5068e30dc08d8c5d17c1010601c8b8b177e010453d818f1742043c05e8ae2831f2f340c7804515c5063e2dc8b5f028206a45198a310052163c2c88c470b3616bc6428c5b03d207d40f58c63164a016c008857b082a2b8c078813f00e600dc5da831d061e0afc12f862917be096c137843b085a2f9a020c03900822f345df8b8b0b722d7c5d0802b017e2c94075818d820a1b82024c1810bb5010601c8bcd177e2e2c2dc8c4916bd00fe00d81db00e100e61a781a3007e2e1c01c80a3008229e402780b901562f645a98adf013618e4007834717b62f5408d8c328083028c5c381a300822e7c029810f016e02a45ec8b530136026431c834703d22f6c5ea82e918a210ec1548bdc808301045c386a915be17840d180af17b20a7c1548bd317ba0a9414a8bd717aa0b242fe4039869e00fc5c3824f00722e7c087804914f22b7c05ec00f01da31e2024cb9f170e043c02981a304722b7c07681290d72174c2eb8bb10c12180402486b1042101265c38b9f00a6068c02485f316a6043c07681290ba616c42e8859b188a173c31385d70c0206ec0db818f031a287c07680bf018e2c8c5ec805b002e15f401b80730c2a0efc17783250c7a0b2a024c10f00a616cc2e7812901da2b7a01cc03f007201060248ade8073093c1a7803f170e068c01c8a790bc62d4c56f800f004616442cd85af03aa010408d8bdb15e602f4591805b01e201c401a81d303b605d40a68bb0989b0d340504af394f2003c011858f188e18bc0d185e316a6287c0ac800b01360cdc1a6827917a9075653c800f004616442d7859b0b1e17040d185e316a608e431386c5018a02f45ec8b2300b603c407280e300e201cc01b8035061a0ecc11681d5064a128410f86150c2e18f433182cb05be0e7a50fc1e90131032612d8628807300fc5c386a9007e2b7c1a78b87034600ac06180c916a62c8c02e81f3189a03c400b80390b6a2ec42cd85af006a320c03846a9822e17866248b52807f0d3c0a085e1159230ac01f461d817e026403e81e903a6326464245fd89aa0b7417e45f383e6313209fc181027d15f602d8c5700e2154e0e1821e869f2e042fe8bba8697302c00643238c1e1a7a0bec6270b56163c3128025000a09e2047c489083a055201fc5fd0282068401f804f011e2b440bd800f02e217bc2c98ba90045023e01f804f0bfa05040d0808f02fa028c05e8c9702f6003c354417d809e05040d0859f02fa02e40558aef1566318c0f4809b0c7232141a38af1186e31c4575417d8282167c0278c970c3a318a047c03f009e17f40a081a10afa028c047817902fa05ec50e8a1f1542325c02d80110be603142c785910b262bbc6238c690af616bc0ac8c5b02e610540fa81eb192a2bb4191843915de2a8413a8aeb050a0a0c1478ae9069e0d2c5798553064a0ccc2a588f2992b105402d8a1f143a068464a83238b4a035c1914c95887209d416f8aeb15e2324e1a68282811f028c047457d807e17f40a0859f154215f40f48c85186e165c64985f28afb17f40a0803f0b3e324c2be459f809e167a649c0b3154115f62fe804f028215f40bd8099192d2ea605180b901562ea45a18099013618e40f48347175632145d28c87823630dc62e461d83d218746424c8185c20b7c5d685711755187661b85970051023e0a081a10c3a05c201fc5fd0282023c01f8ad10bc305ec024857c807f0684640803f00ae012451f8aed05362ba41538af30522178457585e908760954312827a9903050463d859f147d31ee051802a8bc305040ac8c9303e62aca2cfc17b0af9023e2fe81a1011e00fc02b804915da2b4451f82a7192e2bcc649829b0bd22ba4148862515d610ec13bc25504f5023e2fe81410342023c5688a6902f605c42f78c7b18ca167c0ac81e904ee32042dc8099168509de56885c3190e2c52047c1410342325451f817b0bc205c421c85ef18f616dc632859f02b207a464d8c6314b6045c02e808f18da0cdc13b82831505326e51f8c77190e292264ac6bf192932662f2860b0421325664a802a992705046494c958186325c0bd8c94992f16e45594c95828206840b88c7b0b3e16e45808ab3002e03c401a4c9382b207a42c24c87802e00d2640c0bf18e716e45a14c71823631761748c6c8b7307cc64285b91899196e32d850298b300d400181708b3b16742ea8128981b19741ef839e97e7043c075801118f11aa60b88c59004517f63548b9d00a62b64076817b034217f4001857c827f006409f803518e205c2354cad9009205ec0d086a9164203c400b85fc8d532b6435f8a77001e01240bd81a1036e1aa42ff4a018236189a360c53b07d215ca2edc13f03b605c40a385db0bdd1afe064802a8d7b03c410346bb8d6a19bc1fc46b98346012400c818b0bf91ace07480f1164602f435946b798ca3212359cc0d0136150c10046b183a631ca103c05b04e507fe0ff850b040d1abe62e827a8d53164c01245a9835616a2350c2e3190d0d6616e835884e706ac13940a58222029234dc2dd04f517860d485e088ff155423f44818aaa120223ec55508f911ee2aa847a873f155c1cf44278a2e109a34ac2f317e5077628d81dc8657146419543298a32)) (q (ReplayFast.packedGroup 6 0x2e8a021cb15008e2a8201fc0190282000401e80110086312401f86a8808729f41038a48807f05042e28042802300fc0a085c7002100fe2d9824515cd00de0a080358b8e29f2008cb2701d62e8a000c001007200fc0088b8715be09345cf810f0179004601f8001170e28bc00c803903662f440d7811903de178c0648b53176200dc0d781ef0192046451781b300b60044011858f0b2217042cd8adf01e200d201bcb2315be003c011858f0b221704623859b02b2001c0668035806a038c0728037042e2fda066c0ed173e1acc63140c9827a31f461e8158807f000400c8039007e29e45c38adf049a2e7c08780ed0252174c2d885b70be62d4c645815f164600345d840718396078201fc00114f2000456f8019170e2f440f78119035e00ac0108b9f01da01c2010c13318921afc0ff8b2301e22092006c05b007d000600c8039000200840068ac9001e28ac514823903520504011858f188e31a46428c5b02e605c40f4822f038a08840c3860f03e62ce41268b75019204545ca8571172e10f46268b8e8193003c63c80f90d3d0036064811b021e06a4126800d15a22eac00780230b1e311c62d84390ae22eb421e8c931749032612681a90052163c2ca8c470c4e175464281e9019202640668015001e00445748ad1154204c40608aef18960fcc5768af1050a15c457582eb15e903360a081a90b0205c40ba80290b1e311c64281e902e6032431380a1013216542ea80cd017a32045d381bf0e26139c2748486819b06a46238c5b0c4e05045688bf3025204c455080d9018215ec577827507e62bac1a68af0819306a464b80bd0bc62d0a010c001004200645c68ac9001e008c2c78c470bc101ce29d83e90aed010e55986bd1601008600080190352050402180c90232008451a8a3715ce003c011858f0b22311c634859b0b5e321462d817302e207a4296821d01ae03740c08c63006e15ec5dc8b27057e1054039831d061e097c3148be904b609bc21d842d17e1032600c8001008603241228ae7017a2e8a064c1a90282091451a8a3715ce003c011858f0b22170462386270b3616bc6428c5b03d214b40f58c63164e016c078857b01ca00dc039841504ea0c4c12f80c8808706a40a0804316c6086c0b985ef0b26008c0078ab2808706a42f14001803200e4000804314c6033459c824d19162c245ba8ac9020a03d437040cd819a0444073c24d16e90336066824d16ea04a40f986b70ba50336564824d16ea03d40f980cd1611010e021824d14d2043c0d485b914b628fc076813f14da0d3c07340438352010c126812b029e04fc0af8b9b021e044c5cd414f9916170a095c24d035204ac09f814f02bf0d3c015414f8b722d1a095c0ed18e5010e64b824d15a2043c021811381ce02fc0c640e7813207a46208c84818f130c243404381d218742e1400d821e045c5a14001803206a40008b8d14c6010c5ba81131592003459c80c701ea322c584400d9592010c5ba8113145628a40d4814103ee039c584801701ea029402c85b50b76302c006859b0b5e314c61b85a718b200dc039815f030a061c1df825f061e105413a825b0d39039e0fb804316ea044c066c02b019a2e4c64285e518161754305809302620d9410940c783de01c609485d700bf187c12140438086312459c404383ee047402186bf1611010e02c808d0b7630dc6424001803206a40a0803903aa090401085fb00e2285c50c8a7d14d2086c13985a90afa010c0b9800100be06140c38599025617c462980370776313c2d1869f181a039a038c0210bfa2e8c01586a91916031c0828bed03520504593805b012a086410e8017027e2ee451b8a351066063c410818700e216b42d785c1188e15ec2e880e5190a316c20a812b062607d4047c68b07621a5a038c07100e6074c192808f029e10bc5f445fd82821af42e28609191618522fdc1a9028203b42e18a691746086c0b985ef0b6e30fc6458b42848306a40a085b3048229f410d86bd0bfa05ca120c2410bf51aa62dc8b628c3713940df424182821af42e28c49048116ce0d4814101e216cc53e8c77047f086c0b9823f0be116ce2f686bf164d090635f8b0083ab09042d98ae703aa2b4230ac1d5162918260ea8b428bfb17c4524823f8c4208fa2fdc5b918922d8a120c019035205042d980210bf629f410d81730be2188412045fb8352050457385c3043605cc2f785b7187e322c55945e183de32122d9ca3f003206a40a08ae7043605cc2f785b7187e2acc06182290d99008608c810f1745006601c8b81003229dc56c85b30bf62e7408785e1008a003c01045fb807209342d945e181da09345ce45b3803229dc56c8045001e2eec5c08bc10b6615f42c780228b672e045dd801914ee2b64022800f004603b45ce80f116422f042c7861b047f08fc0f48c63192116761e9856e8afb086c0d585c118d215f400381728afb086c08c80e283ab06ac10d81d4883b09345e0434f8afa06320c7c1970912143c20e81e302a500665c08bbb031e2e7456c8039005600645d780ed069e15f6370871300ea05340a981970bd50d3e5ce8ad9170203b40c64019808e03b408780190302167401a42ef883e1222165c375062a1542152c3f705f50a56648823e83ab043c2fd41b784aa09e20c7c039049a063a024c0170091063e5dd8b811782086c62481ff1922) (ReplayFast.packedGroup 6 0x1b402280238422008c3068596802f1b843868529038a036c1db82310b0a0484050812b0a2a156404380170442184c30b86190d4e181c2e586630cde15a40fc80fd0e0e0c341b580b707422e24532854d07fe0b1c1f083df0352011426882fc802f1614050812b0132028c11d823d002e0dac3834017961a2e4c5658a6503de005c0228023170a163c0b380950c4e2e64171845517210f9605083830256031438185350dce105406d83e48a6b0284095853487cb0f94586453592a21c3437083b1038a14542ac823101b6088430986190c9a15a4246820b09d2044439b44e987620c341b5832907cb2ddc07a8aca870702840b880c50e060264631841d0472101c3858383062a01e419785150ab20f94373873104620edc06d81c304421864133826b0ad21d2c24e875487cb14542ac81c504161b9411883b701b6088430c826704d615a439a849d0e7d0e0e1f280610a2a15642b7848d070610540e284a509d21bc2252c5150ab20ec41b586ed0462129227ec61904410e0e24685150ab213f4373874d04620edc1c144fd838a1b8424685150ab213a611883b7094b036c241c3230441101e1f4840688ff125424f84a50ead1076631825087cb148c290808282e30c641d540c5883a05c428a8099018a028460c87030ab204cc04783e5020a04240308075075e0f2c241874d0e621d4c3a58751061a08b41b583290ca211fc35a8757093a12960068754890714542ac81c50a52082c39b87350e7a1cec186836b06521924328858308fe1034244874288ff156424982b517b22e4c10c86b4885f1e041b5879c884f04cc128441d8ada0424631810a882b1d341b5875287cb0f4409a810882e3026406280a102e21c5a1d3c58d06510e8e0998104818b03040628104870b0dac1c1c30d01cb039434b434f82e60c9a196c6c107d210242738252864b14542a686a5062719dc33884f908490c3e29a838318290ba60788ad285cf058c0b0854102a206fc0a684ab08ca106c218824d039615bc28981e304060cb40818c04852b12540b6869f0c1e087a0a3c13d028d0a1624b824084fb1044213427585860b0454e40ad954a02b4546427388aa059a12fc66f0d69096e1e5810a80b3016402e8a8e848f15fc2c84227820615ba0e7c247039e089a086c3d7021909162b3835f183d09062078424847f0c2c1af8328843b15942b0855f042f103c630421380ea078a103c07903c507d61e6856e83d70c641d341d58b920ca20e6c50d086106ae2b486190445063618b8550830f0c5c19741858cf21a220c1c69d0b1613720b9c6510d6905c629a8c1482bf0734115414f8c9619dc21184fd064d04fe24a869f0d0211fa097c315066504b634e8685090104ae18a833082531a042fa4113870a0cba088c5230add03e61e483a481cf172c35a40e58c9a0ca2071c25d08450376340869e816f0ecc05b40d98a3a15ba066c285065d0326637854c817b104424040b7861a0e8a04ac2e70c4d023e1eb8108811b0f241d5405b88861a0c314404d84b2012613d8c890049010e291851f02a500f602780248073107c241403789ce132201ac3ed0a7615d2010c1f316d9003625285ea800300040068bbb18f629e405180b901562f645a9809b0c720cdc1a38bdb17aa0ba456f800f008a00942c7862f04fa09e421d825517ba0a745e94011835e046461c400d8072008401b800d009a01145688ac90bda0042006c035006e00345348047147d00de0008037007a010c05a8b74808700f401b8021000206a405a8ba8807b00dc0108001007200f40d480a3049a2e3456480b9015607bc0078b931672321461b863901362e542ef834718da0ba45c7403d807200dc0108001007a06a40a080a3049a08fc05c80ab17da2d8c631809b0c7207a41a38bef190a321c5f5403d849a06a42f380b3164d00de01081a9028200040518039006a00345318a69021e00dc05b80a9150e296c31c809901362a240f4834715060ba42d18c6d18a630dc0b88c6702ea2a2c27381be80770f542b74037821e06a40a080a3150a02dc0548a8714b618e404d8a89066e0b7c1fa85a30c4e169c62985cf0cca05cc1f280db025d00d60108001007231ec531824d035200da010c001001a29dc01080b5173900860068a770042011456c40218002028c0068a7701722f1c0558b4d007218e45e4809b068e2f0c1748b8102360cdc20e81ab003216ac005801b8c4a09e200cc1ab043631aa006cc7b00030004006801914f2011456f4019801a000400c8b9f008e2b7a00cc039049a00345c38adf00322f440f7802100550036000800d008a2b24000800d008a013401e801900722b442f38011849a2b9a006c001003200e40068a6300222e34564804701cd00460088ac9008e1afc5ba401180762c24564804716ea07bc64285e51816312459c805901190036000801900720044006801b049a322c01a403f81020f54084400d801a006e51f8047049a29a2006c141007600f412685c30086016c04a8559043a08640af803f008e287456a801b001a176c2d685af03061704623857b0ba203946428c5b062604b42968415011d00fe5688049173500d664b804718e5004600880190282000401e8035007e16e46458b62807f050401e821b02e617c43108c8b0529004600c8141000200f4008803f0086016c1398ae7008e))) (q (q (ReplayFast.packedGroup 6 0x101c24f86710d4a083434b86790d3e199c2b48619038a14a416382730442036c36a82710b520d741b2878f062a14ec1aa83570ae20a0424584870f4210342b6845f01c60cba2d4c5290b9e1532138c2c704e109ce16380170dfa0f7c01a8515077a08bc2ac8407093e19c4352820d0d3e199c294823904e6036c36a82718ba60c5429d837906ae15d413884b90986131c3d287a108c6103c220427384720b1c00b86fd07be00d428a83bd045e1564203849f0ce21a9410686970cf20714294823b0ba21b542e983150a760de41ab857504e6130c26385a90f4a1e840c084630481174e1f7878f07da0d94311854d08c61e922e8c239058e005c37e83df006a0ef411785150ab2101c24f869f0cba0fbc63a82af07da15dc28385390912059c25385a900661dba157c2390dfa08bc0e2849f0476108400b853b0aea131c0b38151055d173e231845f0b9d00d628a83bd045e1564203849f041a1a7c32e85690c32071429480e907de174416380350dba1e8c2688c7504421e5c11c831506f214ec1ab857504e607bc0f88b30806b08bc2ac849f0d3e1a040e2816d082202fc23e8239097200d42bc45d1845e156424f85690bf21a7c3c4816d082202fc11d85830472036c1848781011a1db40c9c24f006606cc0c94407841608342db8707058e1c4c0e283bd045e12540b684070475171611787850f660b1c24a816d0f3e036c11d45b7801a1e1436c873f040e01e4288850f091215b41c5833087bf1bf41de836b0b6e194400b83df012a171427a832900c205440f345c58e0217443874323845e156424a83230b8917461de836b07de08bc28a8559002e127c2b486710c321a942e2854d08c6117c38985cf8b9e128c244841f0e21173e3dd85c7883e131c24543df877a0dac11785150ab20f7c2b486190e0200341de83ef0a2a1c4c2e2c1c501d208bc0b680bf044a07c45578b5701da03c459e8afb019604ea2e0c00d0e2516e628781e087bf00341ef45b7845e14542ac86b5091a11fc2508495093e14a40e2832d0b6e1434206808d0a060c343d1800d0f3d16de24487128b6b0f142c04305895a0c122d9c30105a916c624e84930e52003439645af87860edc3b841ab837a06aa2d6c53f191d04ae1e68373025516ae387845f0e210abe2d48181055e2dfa2d4caad157a07dc561459b8dd6036c3b845998dfe05143874305860a0b52187c175001a128c2538151037e0c3c3824595882210922c6c16d018916061f383a8818b03142c080ed01e22c422c0c0c5152e03ac566430f81b600cc1878ac102ee2afa268c4d10ded15f61e8813702110cb624a849f06590e1611785590a2a1cf439a87370e7612841c2456b856a0e7a2b0c36d09d30c3419444e786520c343a842c7878e0b1a26dc4db09ce1b2403786d089cf01a4033873689b71b0c372806b0dd91076185836306511026208816d056a120201fc03f02090c3e55d8b7b02f62df2163c31707550abe5bc81f7165d005e00b80a101320c3c38b42958d3a162c26b423b8ab208945138322808715bc021819c835712bc0cd40238d261a7200bc023002e06ac11c81f9837e093a0d5c023014214ec11c8577068a0d342ba82510b0a093c27384e5055d031655f8b7101ea2c12060c68508f9005e00b80c10e060284062801700461b841188239075e14542ac853b0aee15d41a4834d097208ec0fc869d0cf6162c0d584c90ada06740a1819b036610740b0815303c6143c22b845b09b21ed43de841105f90136171804c8357005c0118239035507e600b80a10a76008c11c85750aee0d240fc823b8ada06742b5800d029613240e8841b0a2507e610881ab8ada06740cd841d031d049e06e847c8047031401186e0818315b40de819a817f156411782948047005c1d7856d0a2a031438185590132028411883e503f2318c05f80c104a6008c06381bd0476049c06d82c70eae1c6c23f81aa858f036c11881c50442184c326804509d201e438341278ab21d443d18725038a0a52011c06104a606cc1f28515058e1c2c11883af0a2a156405180db0812008c03c83d30a6a15a430c8221038a070c398402381b6020c0e984db0ea610545bb8a651596049c007802289b7036c11881c50442184c326870d09d21c1a204c0db04621d643d781c5041608843a2861300f21934274878a858f0f9411883af0ab21b041f483cd079e12e420482ed09b61d643d281c501b60b1a26dc5350d3a162c26d42c78462156411086170c32172c331856901fe14d416387a48a6b123c24c8497065b1de40068774858f1e2c3bd82c7016d08ee196870c83f302843818017075e08ec0fc44d181b61e8a0fcc1f907ca08c428a85590ad21864110840781b61c2a196c37d065906ae0b681aa87cb0c641f583ac8477005c2b6823b080e066c06383e4880f005c2b6823b018e06f41f2c6fd07bf1254389423b802e15b411d819b0706003424481510a1e079404a438387061ef424d872c8707123c24a872e8477005c2b681bf033a063c11d809485fb109411ec4630e2908ee0a581bd0423084424b84910f7908463d9848f0f6907e60e081c50386078c39840958e02011610586fe802f026400b83810141005e05081710e16028404c80170272101a00bc0a1070604ac06287030132028c1f285850dc2036c00b874d082a2c345658a6500de) (ReplayFast.packedGroup 6 0xc1c11087270e5e1c7c17982b500422f12110c1c502da08845a981f3177508860b6822f073608ea000c3070f5a1e8c00087bd0ef20e6c1798b3b03e62e0a0fac53108e2153a0c9c493081105a606b83d70ada047c0b0870108ea00342438489000214c42a7844506fe1c8c07d81f481af047c298854f07b61474380856f091a035c0c98169001a15cc263837f03eb07142ac87230f1e1e543c9822f07320e5c29681a5881e145c5fd419389be15ca0b4c46b099215ca06bc51d0ade058400084750a6215cc2a78c1509be132423380d7096d047e0b08701002e02fc08f83db038e07240b485310ae6022c2a78c1508e211ac151829d099211d4000816b034a064a0e4c3cb0751071e2988391182905ae0b58ab505822ac20c9c77307ba1dc20b5c2c3058a2da208fc0bf066e058438080170a62153c60a816b07da15cc1c8861b023e11c423582a9099211d40c986c4834b0f5c06b419381162d445ac8a5f16c205042cf416b8a9e0b1c1e5810902160eac09980810a220784237815082d31b541ee86d6823f2adc0f98ada81fb0bcc35d40d785460a7416840bf8a62029660a854f072211c409d81bf04a501b612f83fa80cb05cc11f403582e61582017c531071a3052016c0170dfa00d413880bf0dce1d4c06b802d0b6a1d42016c74d078211fc11785150ab2036c18685690d3e173432e8681016e0e84016874b00660acc55f8aad01fe03f40b5806d00ca0d2c052402d85ca036c3a683c108fe08bc0b383cf0eb20e143ab816d05722afc599823b005a00bc08f84ff0392071c23e857f097a168a0b3c3cf0609035e163875101b60edc1e6852108fe08bc28a85590ad217342fc861901ae1cc42b78167061e1d5c0b68abf044a2e1c5998223032200b401781c9038e0adc15c81a5023a310a0b3c0db076e08bc0a181e103ce0704030823b030203fa06bc51508fe08bc2ac85690c0a070c107823b0d9605b41c381390eae034400680610eaa05140ee40bf802e1bf401a8271017e1484163816701ae05a40fa879c82d3071411785150ab20edc06d820b041a05a42b48619044207bc0f88161166105a618e84a1093e0cb42db83d305ae09b42e240d78dfa00d400b8271017e059c16385210a2a082c10681690f3a1cec06b86d482d312340e2822f0ab20edc06d8569047618640b48221030208e40f781f104a2093c59882e7165d059e00b86f10416083437286c301af0e1c09c807901a102fe37e8035002e09c40c986e101ae02fc3c182cd076e059a166c16d092a071411782cd047502fe0b68495038a08bc28a83c1017e08ec17a81f1155e03b40788b3d15f604e403f42f5845e071424a816d078208ec06d85150f3a0f943c883610645035e01a870d0dfa00d400b827103261b8411785150ab2035c3c4800d070a1e143b6849f00660f0c2b4861902d20b3606d81678b021e0206bc6fd006a005c13881930dc208bc28a85590782035c0b38779094200cc2b4861902d2160426841678a52145418287bd070619c435281670a9a118c2e087b282cf0d741b786dd02720c0420540d78dfa00d400b827103261b841e0838502ce123425187050a2a0f0411785590ad21864006838504de005c019816901b6160406b4169838a2ab40f8822081af00cc1e0822f0a2a156433886a50d6a18fc00680170f4a1e7c13085a915ba2ac41668ae9158a0dbc1b0816900ba0b6c17a80d718a9059e24384890a1a0eac2618166870b129c2d942af87b612e42bc40c78946031a0c9c1c5002e1bf401a82710a2a0ebc38683c5079e0e140b681930dde1bac15a82af16a5064e0e2851502da12541d7822f0ab202fc2b4823b047217e40c9859a870b1bf401a801704e21c341e783c5075e15b40e28529045e14542ac8385080e1de42688033155a07c42508482880f0034244850f02a2078404a4385870a1bb437786f7061a12242068bfa82cf071411785150ab2059c3bc84d1070600cc556856903e213f20b3c5290a2a0034244840d083e059c0008415094200cc34b8bfb080e19e41ce87810f4a1e7c231826108451056196876d17f60c343b84407955a07cc55e42af83e202fa138c57d0ea60abc138857d01c7038c3a943df8ca20c9a1aac6510a050abe2be83d5021204cc071c20d0dad00d637e8017006a038c157835507be0f54099810887bf00d4370435586aa08343614385892a127c37b800d0de50d561ea810b00f6083410586c8855f005c07186e107de09c4139c20d0d8909c60998109020a023c1d783cb00c201d4105838481f7128419640e387de08bc28a855908fe1b9c07184150e9a0ee435a86510cde03ec3658133021204141e5806109cd03ee1dc82710242042408283cb01f509c61dc83ff07f60f6c13883d707961d2c3a8830d0ac20c9c16482c1014e2aca138c3b902160ea407dc0610ac21d42071c3d50212042c099807b0d96083c39840358dfa08bc28a8559002e0ef41ef803508fe1d342b4869f058e173432e875101b631d43a7831501c609c41de80e907de1b2c09d812501f6029c5964271862a0de456580330aa21d2a071c3bd06ba0dc436585510e9600cc07f80fd00c20484068403587be0ef407483ef0dfa08bc28a8559002e0714203849f0ce21a9401a80e30b520d943bf83e5085e036c15784a481c7005c37e83df006a14541de822f0ab2)) (q (ReplayFast.packedGroup 6 0xe8204cc09906ad1ace208847a8d630c2c47a46a98102042a1d0c3a10d3d1a8661d82848d270c0464642b385662fd2348c8bf041622aa306c555076a1832346c20d0ff11a2e1dc88e68ae70f6c2b945a9841a1f6a2cac543184d05fe32e861c82f3127c28b81790ce21a7c2d4868f0d0213640bb85e082f305e434786770d0e16540bf85e08d13117c48446678cee192c2ca86670651032e298810b0212032c60a46578cae0d02333c06102860792274c2f304bd06260a181e082f3104426c8179031213a42f0466583c61986030841c8bc3104423e41d18aaa301c0e840c18d3a104406045d38a2e17822e8c5d10ba518fe28b85a88aeb14e42ba43a18cba0e8231ec31107ba0d9a315c4b90a9d18a6237834a8ae712e42b9457b8af618ac1324623883610d2232c4ab08c9187e193863d0c9d1876186868c83d70fac0f5461b841622f230bc5290a4e252230ac20d0e6108a612482288c1b1a7c32e8bf481fb0eec07e460b87aa01dc1c583348af312c42bc46098a3e12c45fe45eb8aae17aa303c09906b517f60a288968bf717ec1da83b113c517ee50283bb13c1167629084ad0b39032628a80c88beb17d44b383c3108d17d61dd83bd108117ce2f983b1076e21c22f9c9f1077a21ba2f8c49f0ce114ce1d9853287bf0f7c33e45ed878217b2299c2610a6517be24e8261069d17b61d983b910fd17ae186834e8bcf09840a745e1846617822f1c36b01c917860a285a886570cac33e45df8772215a220c68308811716292894e8a03140412e85c503b90d3e28c834e8a9f14c42b944258cf2109422d854e8bb70d841b589fe8baf14640a285a903ba14042a583288ba312442e845d38ba6127c24e893c8ba7250425089e48ba31254249893a88db11b421945cf8b9e174443283bb10e117461de83c313ad173e1df83b9078221a210ec45f043917160a184368657194419545b7961e2c6c0768aaa88cb106c232843282e705cc19545b380de03922d8c30d061627f22d4c555082212442d1cc070849167e10588248b37082c4614587981e153205ec49101791606328867c8aff118410e457984d200b22b0c46309b1076632681d9065114ce18680b718220c9a28ec0a101a9143610787e486ab103c1aa4087810e0d02096c555025913f6425823112c113a60c2842489cf1a942a644bd8a2e12f226fc5310aed13462478491110912f62aa8491082204b2155c283055504662ac855512bd006608c8018896f0144350442f846210ba252c3b30ac1051e0098146857b0b8c15e4113879a044a16cc3d705b109f6248827c819b14ec066428588ba0a1211fc3b9047d07ae1e581ea889311240b14489894216c2010c5590041121e21e804889071444115447f85e60fe2238c1391919113e28d8559045a1a720cac1450329111625c82b784960ada0adc49708450126024815a86a314ec18c83eb06a10ba617484450932125c4f2444585d2284424e89e885d3123c249849113cd03ae07582e916ed0cc61e68330885f0edc612442b904220c40a2882280bb017408b8c428853127421142e5887a0b9220ac3b3061a0c9a12fc25f07fd03ae07a80eb159510261e482d484ff06a462d4009801209fa203ca85058a2902202c3b309d10f16208849108490e6e20d8432873314342838356872f0e5c5b980f1159d0e5e07a80eb158d0b6625a82d8870b051424f84288093002c001804886ef0f2408843738b1e18bc13c434b8a62153a196c0a914850c8e52780a714890c7605a80b301562bda187c5370a9d0c1660e832685eb106c22b415b8b0e056a172c1b102b50b3620f848a8573113c0b142b78a7a15d2039c24b00e503361f48373080a0c54066835085671a1433042718d4a19dc21142238a7215ca10ec5250a9907462088422831f14f41258576805b106c016411f816a02e41ff40958002025428e8223031e14c408f418f891a14d42478497033606742b783d307ae1c4c387818f0296020a08fc095182a153c38087110a5a1c0c0e28001023e14742ac821d0e1e003425980bf0e2606742b781d10dfe104c21583af0a26146c116830917f5087638885590a2e103c1bf838d07121c24386870707720c2c5fd8503045a087432886ff028608fc11dc06103cd088e0d58714812b00040d5822308e602fc04a8716844700040d58715023e058400081ab002e1c0411d800d09521224387819b033a121c20684970366050c25c84d90446109211dc7110e26132425d8b6f03e62f2a111c6790d2105a603a83a2823f00040d5845b023e05a42a7871504421c5a0b4c00103561c5408f81690443118438841698a621c5a08fc0010356047c299871502d21c5a08fc00103561c54000811f02d3118c38780bf0129047e22d854f0e2d035e299846b0a9d02fe259814b033900862aa80c70ecd00063818001005e0082052c3c100d21072016c469086100860168716800300b438b837f0e02047c00080bf004214742ac87230f221dfc11780d702d20ee428c80a500da0c34090878f03930f2c084416986ba300206bc48d17fa03ea052c3b90a3201b435a81210ca20414030832880430f541bb8109021604cc03d86d304121ce2000c3db000214c40e480a4800314c405281610e02005c06b83af07ae05a40fa83070706000401087250f3a1e943b8816d05e62d540f98bbc8043) (ReplayFast.packedGroup 6 0x1a7434286fd0e0a0a7c3cf876304b21eca14fc70b0e26064c381412d82da04b212cc16d04f9079620f8488827f03b402585ab0206260403e873f01d6117c20f874081db012c2d58103001a03b403e80ea81db03b4255800d0096040c2d789810a2a057c05f825903ca1ba437586f70dc605b415a822f027e12e415b82b083cb057c081829f11221cb4363871d056a036c5ba812503ca1c9a14fc15f02060a7c168803305aa1b343b382b515a204940f2876085ab040c06d816d15721b7409281e50d110b463ad816d0ef10a7e0af827d0eb61b3c06d8b71024a07943b9427d80662b7c55f82b501b61d9a12cc15f0daa1bbc3b887250066276c56681250f3a07961e6811081db003402585ab020601fc075815f017e03b4377872513b60312076c1030b56012c03f80eb02be03b436186e90dd61bdc37182b502da2c8c0588b9e81db057c08180c501ea170c07687890ef21d9c39680690066036c54740ed82be275c15a889081d71cec37287350e860ad407a404b809617aa026c30313d9012e256898106060b5416883d304ba01fc134804b143228ac4c0845f0db6107c514849102be008408185af0a2a27fc34e867b04fa050c0f281cb0561012e18182d102ce12b416a83d304d201fc15f84cb020626042a280ed0daa1bbc3ce87810f3e049403480eb01ea117c58b8a91050e0a7c1c9804b072e291419b8359009903b61688269095a0b541e9807f08b613b412e815f0042059c15f81030b5e132c4c085450f7603ac06280f5050e0e4c1cb833705c6096435986310c6618ec32282bb08ee27fc36886d70f060be403480ec8da3040c4c085150ce2130433486d10eba1e1461481250ea2036c0b7845f07c2257c55c49ff82be08dc118823d0e391eee26289fe81d703ac3dd45af875e28bc2d78109146128ce2d78a318dde1eb41da859d0dd528be16389f1020a1eb63d683c107860ef43b68a2782ce1e0a3d6c6ed077e0ee437581670de116be1de83b70b5e059c3ce46d98e260034387468993021eb4006841f0d121ea22e1c9810daa1b3c15a86dd001a1b6207ac5c3144e2dd407a8ac88db71b6c1b787868db31b6420f845f0db503b658b8b0b01da2a8a515c6c306de1bb2514c78906de1b72513c5c31611073611986e2822709ac0e68112842312341778210943b152c4c04a198db20dbc3c242ab84d609b4183802d055509b61e9826d05ad285e4c0874508c6118439f85790e811b2636489809423155c2ac875e940b28143b983b10ee128161da83bb0f3916ae2d589808d9708b4119871c8d93073c30ac6150d92082c3654103820617ae4c086ff0b57083c36244898b56260207dc0fb0912224209bc5eb0f020ed43b64103856201c411e81510562306c081823d00e2050c0af813713fa12ac08849ff93021bd422f86f28207040c09d83cd00fd27f600689810a2a1c2c38987150e061bf40b68221045e15e438282b517ee0ed4266813e8563057c000823d835602fc0b8c70f047a260209bc1370b6a04ea09bc45b1302151409b83cb07561444284817101360b1c1c9822b0d5227dc00081ab17fe02fc0158307056127de125820293e30b1c0e4807e93db09a4168430587720b5416b82ed04ba0c124f4c18102f62c7a4f2c4a905dd1efe25a8bfc8f6f125c24787b7001a1efa4f1c19b0966054c0cc49e1896209a416b49db8ebe05b43d149d782da1d7c15a875a8867053428784328f6b057c0004397872e1ed24e3c2490129260622d834b0e2d257e0258c5e92bb1cbc3de816d0ed110c6258843092a3092c1284561892e15824a7c3f5022a04c24a0c1ab0001185610786148bfb17f448341d18922074240ec36b06de2072158c26f056120661b78818927b117c456492f838605b4112403b8a4200ea22cc24b040106461178190829f053c27341fb8a2611640fd81609237131c15b414b8966052c1cd4911896610ca43fc92f12ba05b44c048698ada04222a1c31506af150c04b8356904314841e3856e8ad715b40cd4485862215aa20fc41f0909206e2588436890f0bac243481787a60cd23dac7b5153d1eee5528b0d01da2c623dacb1301da2c1a3cbc78f122e248422e891a8f1f1e3c48a846112211e3e22f846312310cb60588121063a0cb20d0c1a102ee30c22c4c153029a12cc218400b8b1209ec0058c3489bb06cc26e47758a7e0a0422c42138a7a072c1098c1b0496081c1018c0504a11d662318497064b145c19284f309e2168a3aac2310ce11d4e02b82df1861030628b80c08ea31564092823104bd1d3e247849311c11cc60f98c848e530b7419c81b68d670b8c12c827888ff0eec23f46af81b631d22f9c1c10b05091e1238024874f0e9c2a644a384d600b222ac45502c5121625184848bdb124435945e189221782169c5ed0be5061e1e38186819b0f34066413f8aaa04fa168c2d30ada0b42172c43d0d5e0b922f8c5170be10c4e28b83128e3f0ed434b46bb88c21aea2e4c3b7061a01a419485c9085d1b4e3ed820f114517ae1d983bf0ee113061d985ea88a7114c289419182da0642242c4c1090911b623689f70776276a236c3b9077e278a0dec4ab08d9067e0de819e8aa708b42a94205813608122cac1630b2916e62dc84328d83025c0ff46bd8616271a35dc49901911ae635c836106de206a35cc9ed06d2205a35bc30d0766)))) (q (q (q (ReplayFast.packedGroup 6 0x316018845b018a03842598113071609ac1558173005a143c11585950129038606280e11302116c0a682470441038606280e1001a008401889810e8a09ac30586f9027e073c2cd40c5818a00c2076c3d50215031603c81e48097057c4ff86e9045e1b8a01ac2b1047a03b2010c0210062084c1584021804200d4025808303921c2a01ac021006a020c025c2c70e1500d60998030804300d438581d9035603fc02583e50041012e02582350399012e37282370e3100864c08121058e012c08181d9035603fc3d6827d03aa03ec28a80210e6e0a7c3a187390e6a1554185825f069e0f6c13083ad0e7e14241364021858e1eb408080210212097c10583db031e1d32010c51500de03143b7820b047e1d2c32881cf00421ad2080c2c70212097c10583db031e1b9a062c06f020208fc194872309f6039c06241018ca6194432585cd0d6a19a40808a2105860ffa0eac73d0f061e443b986f10e4e0c2c03781d50189097e28a806d04b70eec1dc876c83b3012c018898102e200340ec874502721dec3de84930aaa0b1c3c583bf024214543d7836b04b61e6418581330df208d42d9425b8ef61ef42498555058e1e2c1df831903d60eb437c83db046a01b20ecc3e50206012c29a898108c205c400682c70242145413e825b0e821e1c3dc87950f561ddc2aa830b07720bcc1ff825f03b219aa12dc981058e040c13e804b0a6a05c400681210a2a14e412d82d50f121e0c3b6855505f30eec27442d58a2a1c341dc826d801a0484114826d0aee0f6c03682d18ab215543b3426d8a3e09341258001096615ac2b7425b84b608a4136427d84fa0d841b5879084fb1dfc1b2878284db09b411a86fe84db1b9412cc22d0dd105ce2c4843480970b1c4c0808d07920c2418c83a907b605cc12c840905ae0c04134804b04da0c143d784630f5109b64f784630bb509660b9808d096a14441158001049607e20b9c4ad06061022084c2290041040e09c803081ff0e8c01840f585e60ffa062c233006601bc0804035806a1c2a023c3ed031d00d60828035008e003407a86e50e8603140d5871902da03aa07ac421130203d408281ab04161b9c0e781090dd103d60d584ab020a0b1c3d689810a2a116c06280f5046a28742e0855508ee082c35a86970ca2180c07f806f02e6140419440ff8e421d340b681cf0eb901960a68464808f041437082c7008e1bfc0378706808f1bfc01a80470912107c389404781ea031408282c70f5a260423b87070aaa08d428a86b50d2e194430183e5007e1e4c2eb81ab0e4500fe1858361065100d616381051302145401f8035008e012c108806508c61cfc37987b3046a01bc1e085550d6a19442da83e50f5208fc3c94065820a14543a287bd0df208d403785550782019201fc2c7020a260428a800d007e1d143de86f90f1608d42aa80c501ea01bc1e0847700cb16d41f287af00ca1e6201fc00d058e04144c08461007e132437a87b90f0e1d0406280f508f201bc2db403f807e03761148702807f0414370855913021084163851504621bfc36c87070212123c03783c1096600b42a5825d02e500c62d586ff01fe085401f80dd0062040c4c0845b03ca27c413e87a508c21e841cd862310d209ac03f40ff807e040c07f815f04b21d7a07fc5ab01d708a4399403f82060e5407f80eb007e01f207fc0ff02be1c0a07fc39501fe09b4075c103020a037400680310b56285c075426d820603fc06e8421017e042608286e10dfa163436c40ff842a0e5406e80310b56040c22d80ff02121d1437c827d10d216e2084c0ff042a0e5406e800d006216ac081898108b61184136807f010221a408480bf07a20e0c13e839b086e1e1c395881d04ba08bc260427d81ba02fc018814313f909b613686e50e8221a4251426d80f61b82123c26b0c4503fe030855701ba003401889810a2a03a41db823101b601f403f80bf07061ad42e580ff01c2091c0198704848f02fc37e413f8e5e257413e877a81c312c413640dd806205c2025c9810f16118c3c240478b8e00d63c789808063040c4c0804b020a27c401880350f46003420f879f08be1e8201ac9810096040c168810907a200c434483d702be0084082807b00c216bc28a8047001a02fc3b387890dba03ec396822f0069011e02380dd05a100c61688031008e03760ba813e808f06ac37e40318096040c168810907ae0f44082807b02be27c403085af130200c43ae86cd0ebe1d843ad830d094a0ad4324865d073e08341ed818f0e9100c6025810305a204241eb80bf07a2041403d89f100c216bc4c080310e4a224436387270e420ad4252830d0c9219741cf820d07b6063c38d40318096040c168810907ae02fc07d83d102be0084082807b13e201842d789810a2a08bc38580310d9e1db401a8772806305b4117804b02060b4408483d7017e03ec0af80210b5e260428a82b515be2e1c01880e101ba040c15a8b9f15be011c02582d102120f5c05f80fb0902106420b802b048e29e2168c103007e012a14fc2d11301012e08185ab1302012c4f8829f0dca03140d587190d921ccc0b6874305a3003420f893d0e7d0a7e081804b04b327c40f2cc1b056104fe15880ed82a201c2025c1030b5e012c076813f03ca057c0d586fd04b21bbc37486f30dd61bdc0b6822f056a12f212cc9ff02be00844c0851501f6) (ReplayFast.packedGroup 6 0x68c027811d151a00640ac85e9188e163c01e8029000a028c04d83370035006600481ef15290026550800915462a5c0108027155611e40b182cd0e250026004801105722a7c0b18439089a2aac0d384cf0032013c0038a3b004a001400a80130d362a745498637085a18040a88175037100662c7862f020100465508a971532004400c802115521c44223844b09162aac23c8712803300845548a9f0032009c5558053152a0a6454e825500a1014e0108019004e2aac003816302c20b340e78a97151e2a8423c876704362a6c0fe824d019e00b436e405185d60b940a08a9680332a5c54f801115462a842d08637186e006413f8a9480332a7c008800714762a8c55085a10c6218ec0108aa90892058402c848b039e2aac0d68479057a2a3c25b80df0ecd00460568a9500422aa400c84e509d62aac551843d153e0a4c1448aa5153a2a5c0088083049a0fdc5484011952e2a6c0108aa9051e2a8c1708010803302b454a843900422aa40038a3b00a62a8c0288019153e0a2454e8015152e06a40a08055154e2a3c1418aa1069a0b6c12b805d151901561448a9d05262a94057805e803300840568a9500a62a8c00c8aa715460b740038a3b152e06a402a8011153502e62ee859680a72aa40138aab087a014a056c43902c5024616e82768007068c027859318ca00a400180a3143e02b202bc0570189009e0138a99009e2aa4153828f05460a6451d8a9f154a2a7405c802904aa163c3178c4700b22a5454b8c850e6207a454680a1066e043c13c4037990a2a5a013caa9006e112c54f82a7147610e41518299154a2a7400a82550172009c2c7862f021e09ea01bcaa905462aa42718c01006e0034048410f80422a8455482e300a504260278028818b0a245544003807a000c0ac40c388a2114a057c11b151d017e1f882df00a2189c320805e81070b841768aa1018a017c23c8257010502462398797155100460a0805103de0044547405f80a20bb455080c505b60bea02ac051049a2a4408a8c2f00bd006621c801902c62a5200cc43905ba014421e8aab099215c423a8a9b152e050400c8a8e800f001c0488a9080a3014402a80ae80a70a3c54f404f80a6013c057ca91000e28ea049c1a7099a06ea02fc051016a253a003c007001300845544007852e2a7c004800715562a6c1548aa500b22a540d781ef015e1614546811d00be024a057cc4903fd001e061824d1532001c6248a8c81270ce4057809280bf017c2dd41058ae22a9a048c02115422aa415380911545040e16d8aa08123024401580a3054209d4082805505b60fdc15286470baa04c2048c10f151d001e0818a9505520a845528a9d034602bc0f982a715461ca431a8637181630dc048800702b1040e0048aab00b311340b14009818612e40848a8d02062a6401580a300122a5417582a1153a06dc31a8c0b00b207a40b0405980b20242004c1a705d610f40f9815d0bca17a4605862500120242081c0c305d60a8454e81b70c6a302c01580a3022607c40814113812604740814109856e1612061c3370212030c546410986720412061c0c3013504161548aa4804b01440124103849a2a6a02bc05709aa0bfa080c5a1154103ee02b80ed8362121a06ec2e3154103562aa85570ab2272a062c0c516520b1455140c585920b0455040838c8618ec15d404d82a60672025c7cf10e601ac4244035929a24d40a289ae80630ee41de882a805b0c7419683228043013401680350956003401080311302145422d81ab018a000406e81e5184601e402580830e5a1cac371871d0e42035406d830d09261832041c02d0356116c01a84ab018a000401880dd1846079403c87ad0096018421080210aae260428a86d90e0e1254186808281bb00b40d58035009a05342328710809b00b401a84ab08b606ac02680c582be10cc115404d806200d44c0802d0356031437e84210db200840268705056a124c20980fb0a2a04b438140c58dfa08bc06e4035818a1bf40188021005a260438780fb08be031407685570a2a00d40e9814504660554244841f0e26104407f81cf0e06070c0b68bb116f60e742a38bfa81ff082c3804035806a1bfa07dc39507660ec451980fb0b3a01dc5028135020903ee513813681db124424f872d083e1caa03dc07b01d903160d5802d805a05c2041c54b01c900b601085570062260428a800d018a00b41c18083057e0ed407d878b0e5e0c34114813f0ed21be411783a30afa01842f187ae81f708a4010855713020034016838301060ed428a80fb0d3e1a042e08703037e03fc0b686fc81ff008415a8bf9099a2f3207dc02d006208a40708169009503863658733045e1c62041c00d01c21de42bc808281c303ec3bd857901c103ee006802d07060314010898108b6118407d80ff0e0a0404084822b0a1e040a084c5790ec9040622d89810202050c01085570a2a08bc0b6869f0d3a1a042fb8191099a11f4206810384d210c2080c269103503fe1ca83af13c204da07dc98108c21cac06ac5791121020e4c087bd08c21ee2016c4b3018a00841ca803108b603840168579010500b6016841b050e0e3c1c080d507da063c0b04083896600b420d80bf0a3e0e54041818f0496010c128842708020f62041c16101aa0a2c14080a10105035629c84568107034c06a8227010503864c082210e29)) (q (ReplayFast.packedGroup 6 0xf04408405388d2014a16ec9b705e62702164c2c9110503de1b580f6851b08bc1464177839605da0b5c51502d5045e2ac8116824f155409342db877a1d4202ac4ef00a903e624980f880b3155402c4007835e001a16ac3b712c9086e208830b0be6086a166c2cd06c20dbc40542cd90120da44df42c9804221ac0798874858b26741dc89ae820f08a4070407780ee0f5408342c39002083c4a642c18ab215544c842bf8a5222e209bc139026d08de11b8839045e20fa158c2b106d60dc43fe42bd878e09a2037c1b3049d00fe037803e85770aec10588b08577166c4a942b98a4e14a44d4405382c2014a159c5290b890a7e292829e856320041b7899a85571f8c10688be854b26341b28988813314fc1408375062a0262150c51101310a3e147899b077a21420f4c1e911b60ef4414429380fe078a11bc23704622492029c53f00a500c6149803111d10a7e293852913490a6614c820b0d190a664a9820f10090a5e2ac855513a509ee1e0827a85270f041dc882e851f0f042ef428d846e08cc41f428b8a4e14944ba41918322210c1de896a85131d3c48e4287882a0c9c1df89de85070d841b787dc84f322c410787e684b7096c13c88e884ff26fc1b289c084ef09dc40c89ea84f708d4037811c84e31564138404f870e04e4027427987720efc46d42578a8a095c3f1419187820642135c55904d509de1b48361102509d624c82f884e315544e7426d891e244a089c36f022509ae11785f084cf0f3c13340c18cea1a042f040af815e02ac060840705820b2451f426989060e92133c4b5022105fe207852b0d41039e20880e682b712e41ed8222826b118c2b3826101e613cc27a83df02b5045625a80d881ef0efc130813509e613d41ef842881e7045427340ef87ba03cc20282450c9203bc0bf40f381e603dc30e40518a7a014210ec4b50339015e2ad84f9043a117c138401180ae160400842638496109a12fc4c70445095e48b820f115503060608a3c848f0954131424389e213ec1d3423d88fe15cc02e422b86de01a40dd42278aae1c7a09ac49d026908862578110843712443334207891e12ec26b40d38cea19fc30785f90c0a006a03cc38b040e143c285851100f2306c60b8333002e058404a80d305420a2c22b4185830a17b20fec5fd115107de15a853282d7145c28c89f8801308c400440af82d602bc55982c916d907a61dd83c3105d079605580a7148d076657e80b314a90756239829318010746116883a839b082c3f941c98392073440383610ffd07361b1836f135507263fe899906d2268a0ddc3bf04c20cac02b41b98622036c07c41ad871600620c6c38b031906a6092836d0b9103962ab855912b1020e28b81d080130c3406d8559001203941f98082834f076c3ac419f89a2221a0acc28102b106564a2884d00de261a0bdc19502f61fba0cac06700d2255a0c8c3b9108d062e28c851b1145060646e849711c105f6507836d13f505ee0bd885f00d61f1a0bdc06f00ce20220bcc4fd045a08d44314115893a045202fc53f00bd05de29e89f682e712540c84171876a12120aec4b506ed05661bc8542829f12bc0cf41418a4a1aea09fc55502f104de1e78692826b0eec130836b029d03d61dd80f48263162c02e40dd881e037422e858100ad04b626282b6810f0c24043802880bb126402e411d8a32039208bc3b701b60e8208ac3bf0bcd012628c8048822701a41d3410f8aca1374129410988ce0c3a082c1450481040e1e9832e8203070c11681dc81f7300431c84de81f30ad4159847a81ef198c32f86b50cd203dc1fd405184960142078c31f17f5039e2ac81c50d31037e1f5831901f103761af8010819f0d1404f40c5862e0232060ca81058629fa057c16b16cd012e02580af00d201bc3fb40af902a019c4b740ad8ab21d52050c4c3056d024e01282dd06e5020e11880e7085d017e1c08c8e80bb0bcc26b40598922030202bc2610851015627a84f107820392029c28105e9014629181cb00e2093c12882e70401013e1e6840a80930f0403480e4800b00145728ad702ee2b8201ec03d160602cc52e403d814e02ac5254037806e2d140558a6a806f02d40548a5e8053142428882028037070c2488235028a24bc0b6819501e2077200cc267102d00461858261077e0c9a004c5570a321ada003c1ef048500160028bcf03022eda002c18b02f62eca001c029000a000c0048a950142026c0f480a3000e163c6238036800f001c51d81090021000e0148003000b2a3408b8a8e8007006c5518019000a2a7c0048a950022013c0038a3b068e0d345528aa707e2000c550864505f6015c13a4029803200440048a950346013c2d28007147600440048a9500362a8c2c98027153a001454f82870005009e00a80248037006c010802680372aac0028a9f0022002454a80071476013c147828d00062aa42ff80928033040c0878aa2800b03740048a95000a2a8c00c80110346001c51d804f0091006621e843b004e2aaa002ca9700122a540038a3b002203ec555800515360064547811b020900660048a9502820b740038a3b0022068c02786270b4a05f42c78c65066e00a40ac80a301160062002c009152a050416e8007147600440d1804f000a189c2d2817d0b1e319419b802902b2028c0fb801981362a32002c2dd000e28ec0088009152a) (ReplayFast.packedGroup 6 0x240b48079001207ac004807900020f2c11080db013a017c03d82730dbe1df41378307005602ba041c8d3118e233c4668339118901e600481690012148c04189410012017c000807901a202fc03d832d11aa23cc48b891f11c6241418685fb04c20ad4071817d050e07dc3278685017a08642f740e384c2243c3f4836d0c3e1a5206ac52f06b501e6004852300f2020e3df800080f300240b489410012036c02f809500f614e407180210556020c106807906d61f6a041c8b701ee0c743fd40798a5208342a6807901ee1f6203fc3ed04bd01e6356866f0d56162c478823d11ad017e2be800880a70d6406a89148013250400440178fa21f943ec81930fbd0026041805305960254140857901de05ac03c838106a2005c3da8a1104221c0c0b085c700be0e6425a83090a221dd40ce819b03c612e40a181b300c20a84169807f0f5e1e2c37c80090f4901fe010802309b208c434786f10dda0dac18740798106025414080ef00a60b2c291801700fe04ec0f182510a22143c0fd40538106014c04a828100f205ac07780f1021e039c1f281a911e6243c3f4836d05b61fa2073c02100a6025403c808301e2039a087c2e913ca0c9a078c28101de0e04183835107b2044400b87b504de16b4156851103c2078c0cb86bf04a5039e0418095050214ec073831907d6181a073c0790106025414080ef00a60f64088838301ce0d7414940e78646156424685cf0a52039c06440ef87d20dec04cc01706a501e6041809500f20262073c231106220bc41580f71051014e04180530129036e05f8000816f036c1128479016d035624c81808107250438b8395010609f404a80010296034406a815d05d2020c1ca85cf0042039c15c82970a9a032435286a3071e08c407789d081cf0254000814b01a203540ae82e90042020c1ca80f101ce0bac118885910a204d442740e7804214a42a686ab0d5a162c3378397021e08c40738113026a0c2c433411390ca21c423f815b00b9043e010854d0d5a19bc355858b0b9e0dd408989b705ba270407a8121021d044e010854d0d461a942af8515026a086c4dd40f18b9e00841a3814301e20e2c2aa811281e30084294834e81df07944e240d5812a00040a58083072a034413e80d500420b4c07782b901e2153435286a3071e08c446940f181de245415c80d500420b4c46980c9033e00842a680c90d4a124432f8a0d140e1abc50140ef81aa008428a80f1072e05c4077823106ee216c42985270a9a062435240ef85a603bc4c6417181e200841cb85150a521534352817104620ddc0c4830082e3008413f40ef8aca261c4c5898901de2132078c0d500420b4c0788759092e050c089c23b059103c6136827081a300044f28094810716d41ca82ff012a00044f280d50296099c1ca81130106005c38180d10dc208c438a831b0272094c0d989e504ce052c17480210a2a14e4291802303061a5c34f84b905da19e432e822308e20f6c2b6819d0286077c289840d05fa0b8c3d9879f02e21e4a041c0d505d2008435c81c9059a09dc0e280830462083417040838a52104404180f10b51044e04a800113ca0354133814b05d200841ca8113002e1c0c06880610dc208c4164c5150d2e032432684f50a4e14a4194899882270004133809513ca052c1ca839b0042099c18f811304620ddc073835f0a4e214a073c0210a2a14a42a682c901ce1a921bbc37710da0c4443741138042044a1bac9bf026a26e218fc02106ea270c4c78861101a16c4034831e873703541748021057e03220a5c46902950e5e1ba88ce868f1d64138c02104e20d1a1cac07904e709cc38042bf8a4e0afa089c1130a4e23221c7c0210a2a21dc442887d0436221a011c51500450d1e4838831068e23e21c5c0211366267c4d880f7132903e620880db062203e21b9c30d0d61044e46388270fae0dcc0894383916608343eb4377861a0c2c43d4375846220c213fc27f0a2a0b4c46388cd1196232441388d30aae125c07782fa86e70c3435e435f86be156406483730462213a1b9c55901e60324118885086bf127424b899686b7196c31e4359893a0602068c13901a10b6e48788e311aa20dc17982da869f0b4406442ff85fe0edc1e088e6869b155c2ac8938868f0ef417d42a185421bec3c6876b0f4e00243d842038a7a026c1014345881e110a13fc27f06c20dac4e441e581e626f20ecc1e503b10a8615089f3076e21e219cc46301ed0cde1dc87c88667145c2d1432d8aae15644e6432b84fa1e343d8835f0f350c3e325830f06521e220bec17d103d0c9e193849b0932125c49d4327864e250c25089e6864f127424f893e835322244fd8a0913aa207c0d48a0e864722ec41288bd116e1f540d488b283f714fc0fd835a863f14a41d3431d841a22d218ac29f019106160c283c4861f19dc32583c506521e12182c0a903e6299a181c8b701162392150c3c1076622020fdc57103f50a4e140853f05420a4a180c833046223420ddc45d081e06ea171c9dd06c2276216ac2e307860b5217fc82d076620aa02ac05501910bee2938365019103c628a80f101910be642b83b713590bd612e810285d7261c4c6898f01ee2612173c36101e5040e1bc831502050b961638a0485c721041da8844831310442aa86770d320f140e0818881a30e3c06842e18f920d843e542df877a))) (q (q (ReplayFast.packedGroup 6 0x1241b8806d0561012602f8055009e00e4024807b021e012c06482cb00f101ee01c80c50093013c147807b021e012202fc497093e0a640d5805e80f70a3c027803900f60b0440184910192037c03c407b851e021402780390a8a031c06f8299072601e424b80c90ab2288c074884c80f3149c30b820f0ffd012606484f5009205e43f6827b0f890126107883d0092251a015c02b129901b61b282cb0ffd017e3f5820f1245015602a803880bb01641b580e280b322dc10588a280ab04dc30a40538a2e19c418980e5028a0d32027c0ef009d012e17c83bd0762215201cc5450842027401c404181a60f1201cc153002d00ae1b28948802f03c43878039002e00ac1148160805701c401540398182005c0be802b904608c407540178e0a005c0158055009601040f4803900a600ac07882290105014e01085150ce21a3c15b84b900ba1c5201cc02b0e19005e02a802b008201c40f4801701e2016401c88a11122238410781450fb2014c3ac403981e200ac00b804100e2012c02a805903d2008428a805f00da00e415b8229098e0b4201cc02101ee150428a867105f601e41ae803880f31a3c3348325028a08f444e406d91620adc11482f30972131c168829480bf008428a82b7045212e426382d10ce21a3c02e8278807300e444a8159112500e628a86710d1e1a5c33c860305f603dc0a285d3070a0ccc12e840d09fe0774030812f00ba12e402f8079066a23f42b6803880bf122c477405983d200840fe863f1236242a02ac041025a005a029c36b06ca235c0ac88d8809703c4029814f00a901062a280090056005c0bb803303d208a402085591166082c44f40418576038c23182f3093a145414a8183097206cc11183db18560ff200bc017009606ac15b80410991012e00b802b01e215140f4807b0042038c019849d035611cc15d82f300960c1c51c404b8a2a060c0d981988067228410588b4802f00ac07885450a2a01ec01081e9012a0adc11484b90066083c02a804b002e11cc02c8559145a051444740598d2e19c433c868f00be04140b4401784520adc125851509860b4434b869f05f619e434080ad026a030c00b87d6809708a4036804b119900ce0f48021115200cc1b2837104961f4c06188a48067026415b84b90452092c02c80a1006602f4061828b01910166457811900b20324292887e812b08a404a40c382c61b02056c895020a23ea036c1fd0482242202bc3db04bd013e4a282311079012e33d844e806702642fa85150066012c027818f056e073c1ed84b900ae02f403680ad024a1fc205ec5150ab213c44b081310a9902b628a80c901fa14944c140578a2a212c42481310afd013e28a82b30a9a032435286ab0d5a1a9c2ab85590b1619bc02b87f11082030c056804f1851015e02b80bd0ff21fbc02e847f04920aba05ecc29024a0f6c07a8961057a036a02bc84b108a20fc23f804f878e0342025c0bd01e6013c4b187f100d205c4025404f81ee013c09287f2806717d44b3884712fe25f449687f5019a00cc0a085570ab2015c4bb895b04ba0f1c0c381cf04d2033c4a683eb1436022c4b940f3908603dc42040cd92ce211c4b5897d0fea103c11540bf828a0c92027c51504ea03d427885868057013c015807382722542015c04f004201c407880f90056092c0c78073056e010412884030992080c03e809b0a2207fc198844d019a136c595402b80421454193824b031e01cc11483e7056e0f6c25c802b041e1f0c3ee87d70fbe0c4408b402b8276095c01580e505aa02fc3e980f3116222840a088ac81f3013c010807101e206ac0e7818f00e60f9c15b80a10972095c015820f0a1a1f743eb87df0fb203e43e140f386d22292066c2830da5026624f849d124d013e2a28009009e05dc078869108c60aea027c17b04e604e404c83cd070e013c066851d05360cbc14882a713e9026607885450132002434880f304160afc45a88b905ce22da079c8a31142185c0798361114905f611a859e813309cc09c825106fa05ec140824907d202620bdc5450012185409c89c704a105e60e687fc82ef08a44a041718aba090a07ec49901f905ae28b817e822f08c408b40e981d205ea097c8ff025e23c20b4c9091232017446f41318d4a1aac09880ac8107155c2ac82d11196020c2548820817b02f44b440ad908202b44aa4161846a0962015c5d1115e10440b0802b0856228445288a70372227a015c02b030a05b44aa82b512b105864938839125224ac0dc8924817f131c2ba40bd92fe03dc4b84055817e02f2025c3c101920154292804a81e303c4125816108d2106c488846503f1058600680f1056e052c264415b8a1a22ba0a5c1bd0a1e141c0b18200827708dc146823503a104d61f5818e82271b4c1b7836b0fc1044626c8178821f155c2ac898a81b7036c4bc822712d1036e06d8931094225a2078c70101820112077c235045a2132073c2b5114d038e30d88a881b7126424d892681a30f6c13440c392ca083c40740c18a8a027205fc49d093e224205ec89909422372057c8970772224a04ec0090426027400480bd015e072c29182b7031e05dc1a480c2817b058c057c0090a7a072c22c409d8012026c0bb407b80e2002203cc379025d00260af800880bf224444e805d112d00ae06083c48013002401580790796148c60180008057) (ReplayFast.packedGroup 6 0x19b433b864b0b1600fc0a18c090066010411f8405006a23ec47c88f5040e09ac0ae82cf1135010645b88ed11d6239404584970082135a01fc03f083a23b414288ea80832d3c21e8b6a807f23ec14288f8806b08fc47d88d9037623e2019c8c7047e2322018c0030fc20274014838911d214640af88cd0ab200241bf80310056008c00688bd1212241c47b8033038a103c296830b0286140c0f386510cc100ce185828502d619f40e086510cc900c606b809c805718a404e402998020272011c1f50139006600c806900d6208a008c003118600a43f3400d8022008c0064029802208244584023802222c40018c0111860e4410487e68023030449081c70182248400188c30fce004461688f0804302ac182400d801a2482008c37f11fe14bc1b1830b01ae246428c815f18020d2c469838d053a116c2378559038a243448a840f002203542c188e11206192400080a51069005e051809d007d003600182ba80030f5c16b84b5002e08a4010831707ae0034000402180a21ed200bc3d707550026004825a801b098c3544009802e003400180090a8a0b14105809d0045005e3048030801b00d412d8031004200340158016801b003445483b9114500860108029042a05d400040218452010a006c3af006200340e98609006611b2006c00d004200c41d781d30067032c354400d806600c41d7800d01b211b428283aa801b00d412d8029028a158c11484a700860104208816d001a08e42a986130a621092006c06f0019010e46683b9118d00360148145001a12e4609404191de0ee4485402984b602bc25a83af0085008e4bd83b912d900864fc83b91415006641588a300ce1f6a00bc53706fe035c011400d82da05cc09485e0800b145c28c88ea8007006400b8029002e000c025800d00e60012006c1ab00c9001600b8003009604240e7800d05a20084026832b056e092c0c78263008e12e41ed8031000a1c24293854d0d561a8c2c58655010e0234020824f019206cc088400586561d1c3cd86fb009200143c6404d858e011a025c04b03560534001824b0295012e001800d09920ada024c7b70f81005e00c8017007d010629a8288807f1bfc362820f0e2d000e001870e80770f2408a4029870200a201cc55707ba19c432b401980320272001c01900061c5a01ac90f077223ca019c03311d20ecc480403387621a2a011c1cb02c6081200ccc210722005e06b824b02c603ec0ff4005861609ea001c421004600e40a886fd000a01c42cc8081003215f400b84db02ce000c58e81bf13d100660108005007200d401186fd093e10842cc80810226073c02480e100660c92002c0230842054403880190842008c0a8803900421514020857d00fa005c0958167013606fc00282b7049611cc22681fe80331084011815100e20b1c210802302a200e40108041007e073c24f859901c200ec03e801700320c9201dc023056e092c01d824f09c206fa024c3d7021500661ae8018807f00fc10786d507621b5a01fc73d07621cea01cc0230842054401f84210046054401081cf00e2038437e849f0b3201241318031007200a41ae83248073008c210815100e21bf424f827d00710126163804706f200a201fc57d007d00e60e780e1004201243bf87910e721c8c1dc8038809310840aa8017039e0084293854d0d4a1a8c32a8049011a0f241d483db0496021a024c2d300a5011628b82168083222c10787d0807f04dc00b4029812e0adc12586c1005211541ab4039893e08cc05f40238a8a027401140358e1a1c1c07b87048047008c2be8034804700e401a8023007e15b43544023835600e44f182790366008402084b50952056c16382e5088a10442aa84970ac2008c34786770d0e0bf423d81d701ce1cd2020c03b006900fe210804c8073098c01ac035043a005a01ac42102a500ce0c8820f05be0cdc3e640098a8a0274004402b80ea04cc0864009804200242be8615001204cc03b802b001204cc047402b81c6016407b803280370a7415182d8801300842a28009008a08a402a80390092006c01f852107a6017c601802b008200d41b2818d0596012c03689a6808300e4015854906ba013c28b82c7021e012c34b860305960a940e181ad0aa201fc0308309020206940a2893680570b2c015403f80aa017400dc049009e015401c8517007e14841e98c0300be0104087804b00360c94064869d09e6149c02b867b028a108c17a89328037013c01c8517006a0bec064869d0d2e15a4279867b0bee180c30c842304ba040c4d3861710a624cc00d8988808300fc01c818d009100d621089b1129a263442b8035008224d202fc52100720f4c601849f111900fe0278055051e00fc087805f00f6250419280c909e613d427b8079021e145c147804f0d6a198c2b48619115e20f44a289471296254c4a680b7022e049c09f829500460f840b7875280f7015401f805f021e0a3c0278517064a032427a805700f3076c08e805880af13d441e89450566252c02b811680bf250424b82ba807f00e402a828f007e017c160804f0192149c4a080790592185c0d389a880f3037c01c406d8ba624ca02fc28f009e129c06f82ef053e0c542ac84fb032a0e9c4c3403f89221d5c24b855b091a00e428b80df018e26a4177899313420ae442e8953007e0c2c4da81c306a9012602a80390586)) (q (ReplayFast.packedGroup 5 0x14b41f78009031600341ae846f053a22ac24b80dd1142006c08380010072229a006c0070412005c600835d0016000c0518823024a0ef406b838906fe22b4451808500322294296808b014a0c2c32486530c9619542df834301760d2c0b281f5013e007c22d829d0546004457c8aff009200f2005c0070412005c01788a8800f000c3804005813a00bc04e81c7013a0d2c235809d000600c4014802b0712002401a809d00460dfc04f834b03aa0aa414e838902ca116c1ae800d0d8a001417982f705e2003c00380a9014e0c0c00588fb117223e446c852d03e600840f6808903e2103c50a8a7514e629c40db824d0c6629bc2d284cf036a016c44a803b06e5002e04e823f0c9619a41fd83db0c560102003c35d013a0594011837f013e0d2c1c4829d03aa0aa4362800f001a0bc417b82f308b6294452b8a591426001c030802d00260f6c26f824d03c6294c0f381c109a6050c00a81a30015005612a843f002a23ac472833b0089005600e80630642011445f81570af5002e47d83e30015004e058835d07f619ac32c8013118223ec476832106cd004e52f806106ba10f421f8a610ae207640f788b9116e0c841a04007804602741a581d506fe027c52c816514a2003417882f70d8a004c090812307ea00dc00381b1035e005453040078016169c21e862114c2001c00ac57114a9004e04e802306fe027c0b28a51001a1b1405d8a4f0b7a16fc33b86110c9619cc526803f07f6050c1ed811b1812137c0198239049a078452981a10382068c10f822f1861003e011800d05e20bdc17986c5013a0d2c22d80b5016602ac023800f144a2d24013801504aa163c2c88093166218bc3168091048e0994295841d0616125c327811d0d0609141a284bf1401003e3628023001a02741bf800f0cee192c01f8013004a02e4021400f8046003417882f7013a0d2c22d866907f60f6c26f8049167e09345ad81a3166a046c63f800f1561012633483fb0d1e0bdc07682f105e6009c00a82550b22024c31683e304ca125c26c81a318fd011e011800d05e20bdc362809d069607541bf8b4b16ca2d0401380150b1e16442ec80430cd20fec1ed84df049a2d740d18a01166d010e0e986770c9600fc0a1813d028e30240a4826b0065010619f808b067a107446088bf0c9e103c2204035813a00a4011834b00560e2400482a90546000c1bf809f03aa059422d803106ba00d41ed854f09720034362803d00c201041ff811f01522972020c6690cda192c2c5804109ae08fc24b88f8806b02740148023069600ac1c4800905520a8c14e800306fe027c0ea816508b600c41ae800d0d8a00f41fc80610cd2) (q (ReplayFast.packedGroup 1 0x1437f800301fd00060008c0107221b12000c005002e028c00081f50021000600b834b0016001c104801718020e24451837f114a0c2c04580d7115a) (ReplayFast.packedGroup 0 0x10e2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18331 : (runProg 6 (evenMask 217) (s18331,get4 s18331 0) p18331).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [19] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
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
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 36] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  intro h20 h28 h64 h69 h84 h94 h96 h100 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u3 := (R (R u69 (R Z3902 u20 20) 69) u84 84)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s18331 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4806,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1389 u92 92),Z5799,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2484,Z3550⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z5034,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨(R u100 Z1799 100),Z6858,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2744,Z3784⟩,⟨⟨Z678,(R (R Z5165 u20 20) u84 84),Z678,Z678⟩,⟨(R u100 Z2067 100),(R Z7047 u101 101),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u57 Z2947 57),(R (R u69 (R Z4132 u20 20) 69) u84 84)⟩,⟨⟨Z1082,Z5408,Z1082,Z1082⟩,⟨(R u100 Z2277 100),(R (R Z7326 u77 77) u101 101),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3322,(R u69 Z4560 69)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z4904 u20 20) u84 84),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨Z1470,(R Z6147 u101 101),Z1470,Z1470⟩,Z2560,Z3610⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R (R Z5077 u20 20) u84 84),(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨(R u100 Z1860 100),(R (R Z6895 u70 70) u101 101),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u62 Z2792 62),Z3854⟩,⟨⟨Z758,(R (R Z5190 u20 20) u84 84),Z758,Z758⟩,⟨Z2145,(R Z7101 u101 101),Z2145,Z2145⟩,(R u126 (R u121 Z2997 121) 126),(R u69 Z4216 69)⟩,⟨⟨(R u7 Z1132 7),Z5470,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2318,(R Z7438 u101 101),Z2318,Z2318⟩,Z3382,(R u69 Z4632 69)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4941,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z6726 u70 70),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,Z2634,Z3689⟩,⟨⟨Z576,(R (R Z5097 u20 20) u84 84),Z576,Z576⟩,⟨Z1925,(R (R Z6921 u70 70) u77 77),Z1925,Z1925⟩,Z2852,Z3881⟩,⟨⟨(R u1 Z823 1),Z5299,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2212,Z7195,Z2212,Z2212⟩,(R u121 Z3059 121),(R u69 Z4296 69)⟩,⟨⟨Z1235,Z5544,Z1235,Z1235⟩,⟨(R u62 Z2367 62),(R Z7599 u101 101),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3441,(R u69 Z4724 69)⟩⟩,⟨⟨⟨Z440,Z4973,Z440,Z440⟩,⟨Z1729,Z6763,Z1729,Z1729⟩,Z2671,Z3738⟩,⟨⟨Z618,(R (R Z5145 u20 20) u84 84),Z618,Z618⟩,⟨(R u7 Z1987 7),(R (R Z6980 u70 70) u85 85),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2908,(R (R u69 (R Z4052 u20 20) 69) u84 84)⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),Z5337,(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87)⟩,⟨Z2245,Z7245,Z2245,Z2245⟩,(R u62 Z3190 62),(R u69 Z4396 69)⟩,⟨⟨(R (R Z1336 u92 92) u94 94),Z5730,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2405,(R Z7712 u101 101),Z2405,Z2405⟩,Z3500,(R (R Z4761 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4816,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z1397 28),Z5835,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R Z2505 u128 128),Z3583⟩,⟨⟨Z499,Z5054,Z499,Z499⟩,⟨(R u100 Z1847 100),(R Z6871 u101 101),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R (R (R Z2770 u85 85) u101 101) u125 125),Z3805⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u94 94),(R (R Z5173 u20 20) u84 84),(R (R (R Z702 u70 70) u77 77) u94 94),(R (R (R Z702 u70 70) u77 77) u94 94)⟩,⟨Z2083,(R (R Z7062 u77 77) u101 101),Z2083,Z2083⟩,(R u121 Z2956 121),(R (R u69 (R Z4156 u20 20) 69) u84 84)⟩,⟨⟨Z1087,Z5422,Z1087,Z1087⟩,⟨(R u100 Z2282 100),(R (R Z7339 u77 77) u85 85),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3328,(R u69 Z4576 69)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),(R (R Z4910 u20 20) u84 84),(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,⟨(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R (R Z6269 u77 77) u101 101),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125)⟩,Z2586,Z3627⟩,⟨⟨(R u28 Z552 28),(R (R Z5081 u20 20) u84 84),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u100 Z1864 100),(R Z6899 u70 70),(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u126 Z2807 126),Z3861⟩,⟨⟨(R Z779 u32 32),Z5199,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z2159,(R Z7158 u101 101),Z2159,Z2159⟩,(R u57 Z3022 57),(R u69 Z4232 69)⟩,⟨⟨(R u7 Z1141 7),Z5478,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2345 u77 77) u101 101) u125 125),(R Z7475 u101 101),(R (R (R Z2345 u77 77) u101 101) u125 125),(R (R (R Z2345 u77 77) u101 101) u125 125)⟩,Z3388,(R u69 Z4652 69)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4947,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u127 (R u96 Z1583 96) 127),(R Z6742 u101 101),(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,Z2643,Z3707⟩,⟨⟨Z583,(R (R Z5106 u20 20) u84 84),Z583,Z583⟩,⟨Z1937,(R (R (R Z6926 u70 70) u77 77) u101 101),Z1937,Z1937⟩,(R (R Z2874 u87 87) u103 103),(R u69 Z3988 69)⟩,⟨⟨(R Z888 u20 20),Z5318,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2228,Z7219,Z2228,Z2228⟩,(R u28 Z3081 28),(R u69 Z4316 69)⟩,⟨⟨(R u57 Z1254 57),Z5552,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2382 126),(R Z7620 u101 101),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3454,Z4741⟩⟩,⟨⟨⟨Z453,Z5005,Z453,Z453⟩,⟨(R u100 Z1750 100),(R Z6787 u101 101),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u100 Z2695 100),Z3759⟩,⟨⟨Z652,(R (R Z5150 u20 20) u84 84),Z652,Z652⟩,⟨(R u7 Z1995 7),(R (R Z7010 u70 70) u101 101),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2920,(R u69 Z4068 69)⟩,⟨⟨Z1025,Z5370,Z1025,Z1025⟩,⟨Z2252,Z7267,Z2252,Z2252⟩,(R (R u62 Z3194 62) u64 64),(R u69 Z4412 69)⟩,⟨⟨Z1341,Z5747,Z1341,Z1341⟩,⟨(R u127 Z2433 127),(R Z7770 u101 101),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3506,(R (R Z4766 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5857,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,(R u57 Z2512 57),Z3591⟩,⟨⟨(R Z517 u3 3),(R (R Z5062 u20 20) u84 84),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R u100 Z1851 100),(R Z6886 u70 70),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u62 Z2777 62),Z3828⟩,⟨⟨(R u7 Z710 7),(R (R Z5178 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u57 Z2095 57),(R Z7070 u85 85),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2963 121),(R (R u69 (R Z4172 u20 20) 69) u84 84)⟩,⟨⟨Z1098,Z5427,Z1098,Z1098⟩,⟨(R u100 Z2288 100),(R Z7379 u77 77),(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3352,(R u69 Z4596 69)⟩⟩,⟨⟨⟨Z266,(R (R Z4915 u20 20) u84 84),Z266,Z266⟩,⟨(R u62 Z1510 62),(R Z6509 u101 101),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2607,Z3644⟩,⟨⟨(R u28 Z558 28),(R (R Z5085 u20 20) u84 84),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u100 Z1870 100),(R Z6909 u70 70),(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R u126 Z2815 126),Z3868⟩,⟨⟨(R Z783 u32 32),Z5205,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z2185,(R Z7175 u77 77),Z2185,Z2185⟩,(R u127 (R u121 Z3045 121) 127),(R u69 Z4256 69)⟩,⟨⟨(R u7 Z1148 7),Z5490,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2351 62),(R (R Z7506 u85 85) u101 101),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3415,(R u69 Z4668 69)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4956,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z6751,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,Z2652,Z3713⟩,⟨⟨(R Z595 u92 92),(R (R Z5111 u20 20) u84 84),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z1972 u70 70) u101 101),(R (R Z6940 u70 70) u101 101),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,Z2890,(R u69 Z4012 69)⟩,⟨⟨(R (R (R Z913 u66 66) u81 81) u84 84),Z5323,(R (R (R Z913 u66 66) u81 81) u84 84),(R (R (R Z913 u66 66) u81 81) u84 84)⟩,⟨Z2236,Z7224,Z2236,Z2236⟩,(R (R Z3120 u92 92) u128 128),(R u69 Z4340 69)⟩,⟨⟨(R (R Z1282 u73 73) u81 81),Z5574,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u126 Z2390 126),(R (R Z7654 u85 85) u101 101),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3470,(R (R Z4751 u20 20) u84 84)⟩⟩,⟨⟨⟨Z461,Z5014,Z461,Z461⟩,⟨Z1765,Z6809,Z1765,Z1765⟩,(R u100 Z2709 100),Z3763⟩,⟨⟨Z657,(R (R Z5154 u20 20) u84 84),Z657,Z657⟩,⟨Z2038,(R (R Z7024 u70 70) u101 101),Z2038,Z2038⟩,(R u57 Z2938 57),(R u69 Z4096 69)⟩,⟨⟨(R Z1046 u5 5),Z5379,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2261,(R (R Z7295 u77 77) u85 85),Z2261,Z2261⟩,(R u127 Z3257 127),(R u69 Z4524 69)⟩,⟨⟨(R u28 Z1347 28),Z5761,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2459,(R Z7785 u101 101),Z2459,Z2459⟩,Z3522,Z4788⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4870,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1455,(R Z6007 u101 101),Z1455,Z1455⟩,(R u57 Z2525 57),Z3596⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R (R Z5067 u20 20) u84 84),(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨(R u100 Z1856 100),(R Z6890 u70 70),(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u62 Z2786 62),Z3835⟩,⟨⟨(R u7 Z719 7),(R (R Z5184 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u121 Z2121 121),Z7078,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u62 (R u57 Z2971 57) 62),(R u69 Z4192 69)⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),Z5464,(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,⟨Z2306,(R Z7394 u77 77),Z2306,Z2306⟩,Z3372,(R u69 Z4612 69)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4921,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1553,Z6683,Z1553,Z1553⟩,Z2613,Z3651⟩,⟨⟨(R u28 Z566 28),(R (R Z5093 u20 20) u84 84),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1888,(R (R Z6917 u70 70) u77 77),Z1888,Z1888⟩,Z2825,Z3876⟩,⟨⟨(R u96 Z803 96),Z5227,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2198,(R (R Z7182 u77 77) u101 101),Z2198,Z2198⟩,(R u127 (R u121 Z3055 121) 127),(R u69 Z4280 69)⟩,⟨⟨(R Z1205 u20 20),Z5533,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u62 Z2360 62),(R Z7533 u101 101),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3427,(R u69 Z4696 69)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4960,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1672 1),Z6757,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2665,Z3719⟩,⟨⟨Z605,(R (R Z5139 u20 20) u84 84),Z605,Z605⟩,⟨(R Z1976 u70 70),(R (R Z6965 u70 70) u101 101),(R Z1976 u70 70),(R Z1976 u70 70)⟩,(R Z2900 u64 64),(R u69 Z4028 69)⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z5332,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z2240,(R Z7235 u85 85),Z2240,Z2240⟩,(R u62 (R u57 Z3131 57) 62),(R u69 Z4360 69)⟩,⟨⟨(R u28 Z1300 28),Z5711,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2396,(R (R Z7674 u85 85) u101 101),Z2396,Z2396⟩,Z3489,(R (R Z4757 u20 20) u84 84)⟩⟩,⟨⟨⟨Z482,Z5019,Z482,Z482⟩,⟨(R (R Z1787 u3 3) u36 36),(R (R Z6823 u85 85) u101 101),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,Z2735,Z3778⟩,⟨⟨Z667,(R (R Z5159 u20 20) u84 84),Z667,Z667⟩,⟨(R Z2051 u36 36),Z7040,(R Z2051 u36 36),(R Z2051 u36 36)⟩,(R u57 Z2942 57),(R u69 Z4112 69)⟩,⟨⟨Z1078,Z5394,Z1078,Z1078⟩,⟨Z2272,(R Z7307 u77 77),Z2272,Z2272⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R u69 Z4540 69)⟩,⟨⟨Z1367,Z5777,Z1367,Z1367⟩,(R Z2475 u64 64),Z3534,Z4796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4809,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1390 u92 92),Z5811,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2487,Z3566⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z5043,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z6863 u101 101),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,(R (R Z2766 u101 101) u125 125),Z3789⟩,⟨⟨Z691,(R (R Z5169 u20 20) u84 84),Z691,Z691⟩,⟨(R u100 Z2068 100),Z7048,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u57 Z2948 57),(R (R u69 (R Z4136 u20 20) 69) u84 84)⟩,⟨⟨Z1083,Z5409,Z1083,Z1083⟩,⟨Z2278,(R Z7327 u77 77),Z2278,Z2278⟩,Z3323,(R u69 Z4564 69)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R (R Z4905 u20 20) u84 84),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨Z1471,Z6155,Z1471,Z1471⟩,Z2581,Z3611⟩,⟨⟨Z546,(R (R Z5078 u20 20) u84 84),Z546,Z546⟩,⟨(R u100 Z1861 100),(R Z6896 u70 70),(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R u126 Z2800 126),Z3858⟩,⟨⟨Z765,Z5193,Z765,Z765⟩,⟨Z2149,(R (R Z7112 u85 85) u101 101),Z2149,Z2149⟩,(R u126 (R u121 Z2998 121) 126),(R u69 Z4220 69)⟩,⟨⟨(R u7 Z1135 7),Z5471,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2320,(R Z7455 u101 101),Z2320,Z2320⟩,Z3384,(R u69 Z4636 69)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4942,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R Z1578 u32 32) u63 63),Z6731,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,Z2635,Z3690⟩,⟨⟨Z577,(R (R Z5099 u20 20) u84 84),Z577,Z577⟩,⟨Z1928,(R (R Z6923 u70 70) u77 77),Z1928,Z1928⟩,(R u127 Z2853 127),(R u69 Z3976 69)⟩,⟨⟨Z864,Z5300,Z864,Z864⟩,⟨Z2213,(R Z7196 u101 101),Z2213,Z2213⟩,(R u121 Z3060 121),(R u69 Z4300 69)⟩,⟨⟨(R u57 Z1242 57),Z5545,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2368 62),(R Z7612 u101 101),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3443,(R (R Z4733 u20 20) u84 84)⟩⟩,⟨⟨⟨Z444,Z4976,Z444,Z444⟩,⟨(R Z1734 u36 36),(R (R Z6773 u77 77) u101 101),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2677,Z3739⟩,⟨⟨(R Z620 u5 5),(R (R Z5146 u20 20) u84 84),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u7 Z1990 7),(R (R Z6986 u70 70) u101 101),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2910,(R u69 Z4056 69)⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),Z5363,(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87)⟩,⟨Z2246,(R Z7259 u101 101),Z2246,Z2246⟩,(R u62 Z3191 62),(R u69 Z4400 69)⟩,⟨⟨(R (R Z1337 u92 92) u94 94),Z5736,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2408,(R Z7719 u101 101),Z2408,Z2408⟩,Z3501,(R (R Z4762 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4817,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z1398 28),Z5841,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R Z2506 u128 128),Z3585⟩,⟨⟨Z503,(R (R Z5057 u20 20) u84 84),Z503,Z503⟩,⟨(R u100 Z1848 100),(R Z6873 u101 101),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R (R Z2771 u85 85) u101 101) u125 125),Z3806⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u94 94),(R (R Z5174 u20 20) u84 84),(R (R (R Z703 u70 70) u77 77) u94 94),(R (R (R Z703 u70 70) u77 77) u94 94)⟩,⟨(R u57 Z2086 57),(R Z7063 u77 77),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2957 121),(R (R u69 (R Z4160 u20 20) 69) u84 84)⟩,⟨⟨Z1088,Z5423,Z1088,Z1088⟩,⟨(R u100 Z2283 100),(R (R Z7347 u77 77) u101 101),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3335,(R u69 Z4580 69)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R Z4911 u20 20) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,⟨(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R (R Z6271 u77 77) u101 101),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125)⟩,Z2590,Z3632⟩,⟨⟨(R u28 Z554 28),(R (R Z5082 u20 20) u84 84),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u100 Z1865 100),(R Z6900 u70 70),(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u126 Z2809 126),Z3862⟩,⟨⟨Z780,Z5200,Z780,Z780⟩,⟨Z2162,Z7168,Z2162,Z2162⟩,(R u57 Z3032 57),(R u69 Z4236 69)⟩,⟨⟨(R u7 Z1143 7),Z5479,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2346 u77 77) u101 101) u125 125),(R Z7476 u101 101),(R (R (R Z2346 u77 77) u101 101) u125 125),(R (R (R Z2346 u77 77) u101 101) u125 125)⟩,Z3390,(R u69 Z4656 69)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4949,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u127 (R u96 Z1586 96) 127),Z6743,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,Z2645,Z3708⟩,⟨⟨Z585,(R (R Z5107 u20 20) u84 84),Z585,Z585⟩,⟨Z1945,(R (R Z6928 u70 70) u77 77),Z1945,Z1945⟩,Z2878,(R u69 Z3992 69)⟩,⟨⟨Z908,Z5319,Z908,Z908⟩,⟨Z2230,Z7220,Z2230,Z2230⟩,(R u28 Z3091 28),(R u69 Z4328 69)⟩,⟨⟨(R u121 Z1265 121),Z5562,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2384 126),Z7632,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3456,Z4742⟩⟩,⟨⟨⟨Z456,Z5008,Z456,Z456⟩,⟨(R u100 Z1752 100),Z6790,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u100 Z2700 100),Z3760⟩,⟨⟨Z653,(R (R Z5151 u20 20) u84 84),Z653,Z653⟩,⟨(R u7 Z1996 7),(R (R Z7016 u70 70) u101 101),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2923,(R u69 Z4080 69)⟩,⟨⟨Z1028,Z5375,Z1028,Z1028⟩,⟨Z2254,Z7273,Z2254,Z2254⟩,(R u126 Z3205 126),(R u69 Z4416 69)⟩,⟨⟨(R u28 Z1343 28),Z5755,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u127 Z2439 127),(R Z7776 u101 101),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3517,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4862,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5963,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,(R u57 Z2518 57),Z3593⟩,⟨⟨(R Z518 u3 3),(R (R Z5063 u20 20) u84 84),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u100 Z1852 100),(R Z6887 u70 70),(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u62 Z2780 62),Z3829⟩,⟨⟨(R u7 Z713 7),(R (R Z5179 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u57 Z2100 57),Z7075,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R u121 Z2964 121) u125 125),(R (R u69 (R Z4176 u20 20) 69) u84 84)⟩,⟨⟨Z1100,Z5428,Z1100,Z1100⟩,⟨Z2291,(R (R Z7384 u77 77) u101 101),Z2291,Z2291⟩,Z3353,(R u69 Z4600 69)⟩⟩,⟨⟨⟨Z267,(R (R Z4917 u20 20) u84 84),Z267,Z267⟩,⟨(R u62 Z1518 62),(R Z6511 u101 101),(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2608,Z3645⟩,⟨⟨(R u28 Z560 28),(R (R Z5088 u20 20) u84 84),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1876,(R (R Z6911 u70 70) u101 101),Z1876,Z1876⟩,(R u126 Z2816 126),Z3873⟩,⟨⟨(R u96 Z796 96),Z5213,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z2186,(R (R Z7176 u77 77) u85 85),Z2186,Z2186⟩,(R u121 Z3046 121),(R u69 Z4260 69)⟩,⟨⟨Z1182,Z5495,Z1182,Z1182⟩,⟨(R u62 Z2354 62),(R Z7510 u85 85),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3422,(R u69 Z4680 69)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4957,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z6753,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,Z2657,Z3715⟩,⟨⟨(R Z596 u92 92),(R (R Z5112 u20 20) u84 84),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1973 u70 70) u101 101),(R Z6942 u70 70),(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,Z2894,(R u69 Z4016 69)⟩,⟨⟨(R (R (R Z914 u66 66) u81 81) u84 84),Z5324,(R (R (R Z914 u66 66) u81 81) u84 84),(R (R (R Z914 u66 66) u81 81) u84 84)⟩,⟨Z2237,(R (R Z7232 u85 85) u101 101),Z2237,Z2237⟩,(R Z3121 u92 92),(R u69 Z4344 69)⟩,⟨⟨Z1288,Z5581,Z1288,Z1288⟩,⟨(R u126 Z2391 126),(R (R Z7661 u85 85) u101 101),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3471,(R (R Z4752 u20 20) u84 84)⟩⟩,⟨⟨⟨Z462,Z5016,Z462,Z462⟩,⟨Z1776,Z6810,Z1776,Z1776⟩,(R Z2714 u84 84),Z3764⟩,⟨⟨Z658,(R (R Z5155 u20 20) u84 84),Z658,Z658⟩,⟨Z2044,(R (R Z7025 u70 70) u101 101),Z2044,Z2044⟩,(R u57 Z2939 57),(R u69 Z4100 69)⟩,⟨⟨(R Z1049 u5 5),Z5383,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z2269,(R Z7300 u77 77),Z2269,Z2269⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R u69 Z4528 69)⟩,⟨⟨(R u28 Z1349 28),Z5766,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2461,Z3524,Z4789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4872,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1461,(R Z6035 u70 70),Z1461,Z1461⟩,(R u121 Z2535 121),Z3606⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),(R (R Z5069 u20 20) u84 84),(R (R (R Z541 u67 67) u73 73) u79 79),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨(R u100 Z1857 100),(R Z6892 u70 70),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u62 Z2787 62),Z3837⟩,⟨⟨(R u7 Z720 7),(R (R Z5185 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7081,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u62 (R u57 Z2972 57) 62),(R u69 Z4196 69)⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),Z5466,(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,⟨Z2310,(R Z7405 u101 101),Z2310,Z2310⟩,Z3373,(R u69 Z4616 69)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4923,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1564,(R Z6713 u70 70),Z1564,Z1564⟩,Z2623,Z3663⟩,⟨⟨Z568,(R (R Z5094 u20 20) u84 84),Z568,Z568⟩,⟨(R Z1894 u5 5),(R (R Z6918 u70 70) u77 77),(R Z1894 u5 5),(R Z1894 u5 5)⟩,Z2826,Z3877⟩,⟨⟨(R (R Z806 u72 72) u79 79),Z5262,(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨Z2200,(R Z7183 u77 77),Z2200,Z2200⟩,(R u127 (R u121 Z3056 121) 127),(R u69 Z4284 69)⟩,⟨⟨(R (R Z1207 u20 20) u32 32),Z5538,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u62 Z2362 62),(R (R Z7572 u85 85) u101 101),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3428,(R u69 Z4700 69)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4962,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1680,(R Z6758 u101 101),Z1680,Z1680⟩,Z2666,Z3722⟩,⟨⟨Z609,(R (R Z5141 u20 20) u84 84),Z609,Z609⟩,⟨(R u7 Z1981 7),(R Z6968 u70 70),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2902 u64 64),(R u69 Z4032 69)⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z5333,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z2241,Z7240,Z2241,Z2241⟩,(R u62 Z3181 62),(R u69 Z4380 69)⟩,⟨⟨(R u28 Z1302 28),Z5715,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2401,(R (R Z7675 u85 85) u101 101),Z2401,Z2401⟩,Z3491,(R (R Z4758 u20 20) u84 84)⟩⟩,⟨⟨⟨Z485,Z5021,Z485,Z485⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z6833 u101 101),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,Z2740,Z3780⟩,⟨⟨Z675,(R (R Z5160 u20 20) u84 84),Z675,Z675⟩,⟨(R Z2052 u36 36),(R Z7041 u85 85),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z2943 57),(R u69 Z4116 69)⟩,⟨⟨Z1079,Z5397,Z1079,Z1079⟩,⟨(R u100 Z2273 100),(R (R Z7308 u77 77) u85 85),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3317,(R u69 Z4544 69)⟩,⟨⟨Z1378,Z5786,Z1378,Z1378⟩,(R Z2477 u64 64),Z3545,Z4802⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4810,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1391 u92 92),Z5821,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R Z2501 u128 128),Z3570⟩,⟨⟨(R Z492 u66 66),Z5044,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u100 Z1845 100),(R Z6869 u101 101),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R Z2767 u85 85) u125 125),Z3801⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),(R (R Z5170 u20 20) u84 84),(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨Z2070,(R (R Z7056 u77 77) u85 85),Z2070,Z2070⟩,(R u121 Z2952 121),(R (R u69 (R Z4148 u20 20) 69) u84 84)⟩,⟨⟨Z1084,Z5420,Z1084,Z1084⟩,⟨(R u100 Z2279 100),(R Z7328 u77 77),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3325,(R u69 Z4568 69)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R (R Z4906 u20 20) u84 84),(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨Z1472,Z6183,Z1472,Z1472⟩,Z2582,Z3613⟩,⟨⟨Z547,(R (R Z5079 u20 20) u84 84),Z547,Z547⟩,⟨(R u100 Z1862 100),(R Z6897 u70 70),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u126 Z2803 126),Z3859⟩,⟨⟨Z771,Z5194,Z771,Z771⟩,⟨Z2151,(R Z7122 u101 101),Z2151,Z2151⟩,(R u57 Z3020 57),(R u69 Z4224 69)⟩,⟨⟨(R u7 Z1137 7),Z5476,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2342 u101 101) u125 125),(R Z7468 u101 101),(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,Z3385,(R u69 Z4640 69)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4944,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1579 u63 63),Z6733,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2640,Z3691⟩,⟨⟨Z579,(R (R Z5104 u20 20) u84 84),Z579,Z579⟩,⟨Z1931,(R (R Z6924 u70 70) u77 77),Z1931,Z1931⟩,(R u127 Z2856 127),(R (R u69 (R Z3980 u20 20) 69) u84 84)⟩,⟨⟨Z882,Z5313,Z882,Z882⟩,⟨Z2222,Z7199,Z2222,Z2222⟩,Z3071,(R u69 Z4304 69)⟩,⟨⟨(R u57 Z1248 57),Z5548,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2377 126),(R Z7618 u101 101),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3445,Z4736⟩⟩,⟨⟨⟨Z447,Z5002,Z447,Z447⟩,⟨(R Z1735 u36 36),(R Z6775 u77 77),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2693,Z3754⟩,⟨⟨(R Z621 u5 5),(R (R Z5148 u20 20) u84 84),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u7 Z1992 7),(R Z6990 u70 70),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2911,(R u69 Z4060 69)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5365,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2248,Z7265,Z2248,Z2248⟩,(R u62 Z3192 62),(R u69 Z4404 69)⟩,⟨⟨(R Z1339 u94 94),Z5739,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2423,(R Z7720 u101 101),Z2423,Z2423⟩,Z3503,(R (R Z4764 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4820,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u28 Z1404 28),Z5847,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2507,Z3586⟩,⟨⟨(R Z514 u3 3),(R (R Z5058 u20 20) u84 84),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u100 Z1849 100),(R Z6884 u70 70),(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2772,Z3823⟩,⟨⟨(R (R Z704 u70 70) u94 94),(R (R Z5175 u20 20) u84 84),(R (R Z704 u70 70) u94 94),(R (R Z704 u70 70) u94 94)⟩,⟨(R u57 Z2089 57),(R Z7064 u77 77),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2961 121),(R (R u69 (R Z4164 u20 20) 69) u84 84)⟩,⟨⟨Z1090,Z5424,Z1090,Z1090⟩,⟨(R u100 Z2285 100),(R (R Z7364 u77 77) u101 101),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3337,(R u69 Z4584 69)⟩⟩,⟨⟨⟨Z261,(R (R Z4913 u20 20) u84 84),Z261,Z261⟩,⟨(R u62 Z1507 62),Z6395,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2602,Z3633⟩,⟨⟨Z555,(R (R Z5083 u20 20) u84 84),Z555,Z555⟩,⟨(R u100 Z1866 100),(R (R Z6901 u70 70) u77 77),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u126 Z2812 126),Z3863⟩,⟨⟨(R Z781 u32 32),Z5201,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z2167,(R Z7173 u77 77),Z2167,Z2167⟩,(R u57 Z3033 57),(R u69 Z4240 69)⟩,⟨⟨(R u7 Z1145 7),Z5481,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2347 u77 77) u101 101) u125 125),(R Z7478 u101 101),(R (R (R Z2347 u77 77) u101 101) u125 125),(R (R (R Z2347 u77 77) u101 101) u125 125)⟩,Z3412,(R u69 Z4660 69)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4952,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1640 96),(R Z6748 u77 77),(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2646,Z3710⟩,⟨⟨Z587,(R (R Z5108 u20 20) u84 84),Z587,Z587⟩,⟨Z1950,(R (R Z6934 u70 70) u85 85),Z1950,Z1950⟩,Z2885,(R u69 Z3996 69)⟩,⟨⟨(R (R (R Z911 u66 66) u81 81) u84 84),Z5320,(R (R (R Z911 u66 66) u81 81) u84 84),(R (R (R Z911 u66 66) u81 81) u84 84)⟩,⟨Z2233,(R Z7221 u101 101),Z2233,Z2233⟩,(R Z3092 u64 64),(R u69 Z4332 69)⟩,⟨⟨(R u121 Z1268 121),Z5564,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 Z2386 126),(R (R Z7637 u85 85) u101 101),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3458,Z4744⟩⟩,⟨⟨⟨Z458,Z5012,Z458,Z458⟩,⟨Z1755,(R Z6800 u101 101),Z1755,Z1755⟩,(R u100 Z2704 100),Z3761⟩,⟨⟨Z654,(R (R Z5152 u20 20) u84 84),Z654,Z654⟩,⟨Z2030,(R (R Z7022 u70 70) u101 101),Z2030,Z2030⟩,(R Z2925 u128 128),(R u69 Z4084 69)⟩,⟨⟨Z1032,Z5376,Z1032,Z1032⟩,⟨Z2255,(R Z7278 u101 101),Z2255,Z2255⟩,(R u126 Z3207 126),(R u69 Z4516 69)⟩,⟨⟨(R u28 Z1344 28),Z5757,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z7783 u101 101),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3519,Z4784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4863,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1447,Z5979,Z1447,Z1447⟩,(R u57 Z2521 57),Z3594⟩,⟨⟨(R Z519 u3 3),(R (R Z5064 u20 20) u84 84),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u100 Z1853 100),(R Z6888 u70 70),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u62 Z2781 62),Z3830⟩,⟨⟨(R u7 Z714 7),(R (R Z5180 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u121 Z2112 121),(R Z7076 u101 101),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 (R u57 Z2966 57) 62),(R (R u69 (R Z4180 u20 20) 69) u84 84)⟩,⟨⟨Z1101,Z5460,Z1101,Z1101⟩,⟨Z2295,(R (R Z7385 u77 77) u101 101),Z2295,Z2295⟩,Z3355,(R u69 Z4604 69)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4918 u20 20) u84 84),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u62 Z1519 62),(R Z6577 u101 101),(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2610,Z3647⟩,⟨⟨(R u28 Z563 28),(R (R Z5091 u20 20) u84 84),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1879,(R Z6912 u70 70),Z1879,Z1879⟩,(R u126 Z2818 126),Z3874⟩,⟨⟨Z797,Z5215,Z797,Z797⟩,⟨Z2188,(R Z7180 u77 77),Z2188,Z2188⟩,(R u121 Z3047 121),(R u69 Z4272 69)⟩,⟨⟨Z1186,Z5500,Z1186,Z1186⟩,⟨(R u62 Z2356 62),(R Z7516 u101 101),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3424,(R u69 Z4684 69)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4958,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1663 1),Z6755,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2658,Z3716⟩,⟨⟨(R Z597 u92 92),(R (R Z5113 u20 20) u84 84),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1974 u70 70) u101 101),(R (R Z6953 u70 70) u101 101),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,Z2897,(R u69 Z4020 69)⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z5329,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨Z2238,(R Z7233 u85 85),Z2238,Z2238⟩,(R u62 (R u57 Z3129 57) 62),(R u69 Z4348 69)⟩,⟨⟨(R u28 Z1291 28),Z5584,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u126 Z2393 126),(R (R Z7667 u85 85) u101 101),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3472,(R (R Z4753 u20 20) u84 84)⟩⟩,⟨⟨⟨Z478,Z5017,Z478,Z478⟩,⟨Z1777,Z6811,Z1777,Z1777⟩,Z2719,Z3775⟩,⟨⟨Z663,(R (R Z5157 u20 20) u84 84),Z663,Z663⟩,⟨Z2046,(R (R Z7026 u70 70) u101 101),Z2046,Z2046⟩,(R u57 Z2940 57),(R u69 Z4104 69)⟩,⟨⟨Z1076,Z5385,Z1076,Z1076⟩,⟨(R u100 Z2270 100),(R (R Z7301 u77 77) u101 101),(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R u69 Z4532 69)⟩,⟨⟨(R u28 Z1350 28),Z5771,(R u28 Z1350 28),(R u28 Z1350 28)⟩,Z2463,Z3527,Z4792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1464,(R (R Z6077 u70 70) u101 101),Z1464,Z1464⟩,(R u121 Z2538 121),Z3608⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R (R Z5070 u20 20) u84 84),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R u100 Z1858 100),(R Z6893 u70 70),(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u62 Z2789 62),Z3839⟩,⟨⟨(R u7 Z722 7),(R (R Z5187 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2136,(R Z7083 u85 85),Z2136,Z2136⟩,(R u126 (R u121 Z2992 121) 126),(R u69 Z4200 69)⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u94 94),Z5467,(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z1127 u70 70) u85 85) u94 94)⟩,⟨Z2313,(R Z7417 u101 101),Z2313,Z2313⟩,Z3376,(R u69 Z4624 69)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4937,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1565,(R Z6723 u70 70),Z1565,Z1565⟩,Z2632,Z3675⟩,⟨⟨Z573,(R (R Z5095 u20 20) u84 84),Z573,Z573⟩,⟨(R Z1897 u5 5),(R (R Z6919 u70 70) u77 77),(R Z1897 u5 5),(R Z1897 u5 5)⟩,Z2829,Z3878⟩,⟨⟨(R u1 Z814 1),Z5264,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2207,(R Z7190 u85 85),Z2207,Z2207⟩,(R u127 (R u121 Z3057 121) 127),(R u69 Z4288 69)⟩,⟨⟨(R u96 Z1223 96),Z5539,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u62 Z2364 62),(R Z7573 u85 85),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3433,(R u69 Z4712 69)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4963,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1712,Z6759,Z1712,Z1712⟩,Z2667,Z3733⟩,⟨⟨Z611,(R (R Z5142 u20 20) u84 84),Z611,Z611⟩,⟨(R u7 Z1984 7),(R (R Z6974 u70 70) u85 85),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2904 u64 64),(R u69 Z4036 69)⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z5335,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z2242,Z7241,Z2242,Z2242⟩,(R u62 Z3182 62),(R u69 Z4384 69)⟩,⟨⟨Z1313,Z5719,Z1313,Z1313⟩,⟨Z2402,(R (R Z7676 u85 85) u101 101),Z2402,Z2402⟩,Z3495,(R (R Z4759 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z487 u66 66) u73 73),Z5026,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨(R (R Z1790 u3 3) u36 36),(R Z6850 u101 101),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,Z2741,Z3782⟩,⟨⟨Z676,(R (R Z5161 u20 20) u84 84),Z676,Z676⟩,⟨(R Z2053 u36 36),Z7044,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z2945 57),(R (R u69 (R Z4124 u20 20) 69) u84 84)⟩,⟨⟨Z1080,Z5398,Z1080,Z1080⟩,⟨Z2275,(R Z7309 u77 77),Z2275,Z2275⟩,Z3318,(R u69 Z4548 69)⟩,⟨⟨Z1384,Z5790,Z1384,Z1384⟩,(R Z2478 u64 64),Z3546,Z4803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4811,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1392 u92 92),Z5832,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R Z2503 u128 128),Z3575⟩,⟨⟨Z493,Z5051,Z493,Z493⟩,⟨(R u100 Z1846 100),(R Z6870 u101 101),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R (R Z2769 u85 85) u101 101) u125 125),Z3803⟩,⟨⟨(R (R Z701 u77 77) u94 94),(R (R Z5172 u20 20) u84 84),(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z7061 u77 77),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u121 Z2955 121),(R (R u69 (R Z4152 u20 20) 69) u84 84)⟩,⟨⟨Z1086,Z5421,Z1086,Z1086⟩,⟨Z2281,(R (R (R Z7337 u77 77) u85 85) u101 101),Z2281,Z2281⟩,Z3326,(R u69 Z4572 69)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),(R (R Z4907 u20 20) u84 84),(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R Z6245 u77 77) u85 85),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,Z2585,Z3620⟩,⟨⟨(R u28 Z549 28),(R (R Z5080 u20 20) u84 84),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u100 Z1863 100),(R Z6898 u70 70),(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u126 Z2806 126),Z3860⟩,⟨⟨Z773,Z5197,Z773,Z773⟩,⟨Z2157,(R Z7139 u101 101),Z2157,Z2157⟩,(R u57 Z3021 57),(R u69 Z4228 69)⟩,⟨⟨(R u7 Z1139 7),Z5477,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2344 u77 77) u125 125),(R Z7474 u101 101),(R (R Z2344 u77 77) u125 125),(R (R Z2344 u77 77) u125 125)⟩,Z3386,(R u69 Z4644 69)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4945,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u96 Z1580 96),Z6739,(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2642,Z3692⟩,⟨⟨Z581,(R (R Z5105 u20 20) u84 84),Z581,Z581⟩,⟨Z1934,(R (R Z6925 u70 70) u77 77),Z1934,Z1934⟩,(R u127 Z2862 127),(R u69 Z3984 69)⟩,⟨⟨(R Z885 u20 20),Z5317,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2224,(R Z7209 u101 101),Z2224,Z2224⟩,(R u28 Z3080 28),(R u69 Z4308 69)⟩,⟨⟨(R u57 Z1253 57),Z5551,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u126 Z2380 126),(R Z7619 u101 101),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3446,Z4737⟩⟩,⟨⟨⟨Z452,Z5003,Z452,Z452⟩,⟨(R u100 Z1749 100),Z6780,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2694,Z3756⟩,⟨⟨(R Z623 u5 5),(R (R Z5149 u20 20) u84 84),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u7 Z1993 7),(R (R Z7003 u70 70) u101 101),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2914,(R u69 Z4064 69)⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),Z5366,(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨Z2249,(R Z7266 u101 101),Z2249,Z2249⟩,(R u62 Z3193 62),(R u69 Z4408 69)⟩,⟨⟨(R (R Z1340 u92 92) u94 94),Z5740,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u127 Z2430 127),(R Z7721 u101 101),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3505,(R (R Z4765 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4851,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z1410 28),Z5850,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u57 Z2509 57),Z3589⟩,⟨⟨(R Z515 u3 3),(R (R Z5059 u20 20) u84 84),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u100 Z1850 100),(R (R Z6885 u70 70) u77 77),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u62 Z2774 62),Z3827⟩,⟨⟨(R u7 Z707 7),(R (R Z5176 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u57 Z2091 57),(R Z7067 u77 77),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z2962 121),(R (R u69 (R Z4168 u20 20) 69) u84 84)⟩,⟨⟨Z1092,Z5425,Z1092,Z1092⟩,⟨(R u100 Z2286 100),(R (R Z7377 u77 77) u101 101),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3351,(R u69 Z4592 69)⟩⟩,⟨⟨⟨Z264,(R (R Z4914 u20 20) u84 84),Z264,Z264⟩,⟨(R u62 Z1509 62),(R (R Z6469 u85 85) u101 101),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2605,Z3642⟩,⟨⟨(R u28 Z556 28),(R (R Z5084 u20 20) u84 84),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u100 Z1869 100),(R (R Z6905 u70 70) u85 85),(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R u126 Z2813 126),Z3866⟩,⟨⟨(R Z782 u32 32),Z5203,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z2183,(R Z7174 u77 77),Z2183,Z2183⟩,(R u57 Z3034 57),(R u69 Z4244 69)⟩,⟨⟨(R u7 Z1146 7),Z5488,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2348,(R Z7495 u101 101),Z2348,Z2348⟩,Z3413,(R u69 Z4664 69)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4955,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z6749,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,Z2649,Z3712⟩,⟨⟨(R Z593 u92 92),(R (R Z5109 u20 20) u84 84),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1971 u101 101),(R Z6939 u70 70),(R Z1971 u101 101),(R Z1971 u101 101)⟩,Z2888,(R u69 Z4008 69)⟩,⟨⟨(R (R Z912 u81 81) u84 84),Z5322,(R (R Z912 u81 81) u84 84),(R (R Z912 u81 81) u84 84)⟩,⟨Z2235,Z7222,Z2235,Z2235⟩,(R (R Z3119 u92 92) u128 128),(R u69 Z4336 69)⟩,⟨⟨(R u121 Z1274 121),Z5573,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2388 126),(R Z7641 u85 85),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3469,Z4746⟩⟩,⟨⟨⟨Z459,Z5013,Z459,Z459⟩,⟨(R (R Z1763 u66 66) u97 97),Z6807,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u100 Z2706 100),Z3762⟩,⟨⟨Z655,(R (R Z5153 u20 20) u84 84),Z655,Z655⟩,⟨Z2033,(R (R Z7023 u70 70) u101 101),Z2033,Z2033⟩,(R u57 Z2933 57),(R u69 Z4092 69)⟩,⟨⟨Z1038,Z5377,Z1038,Z1038⟩,⟨Z2258,Z7292,Z2258,Z2258⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R u69 Z4520 69)⟩,⟨⟨(R u28 Z1346 28),Z5758,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2454,(R Z7784 u101 101),Z2454,Z2454⟩,Z3521,Z4785⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4864,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1450,(R Z6005 u101 101),Z1450,Z1450⟩,(R u57 Z2524 57),Z3595⟩,⟨⟨Z529,(R (R Z5066 u20 20) u84 84),Z529,Z529⟩,⟨(R u100 Z1854 100),(R (R Z6889 u70 70) u85 85),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u62 Z2783 62),Z3833⟩,⟨⟨(R u7 Z716 7),(R (R Z5181 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u121 Z2115 121),Z7077,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 (R u57 Z2970 57) 62),(R (R u69 (R Z4184 u20 20) 69) u84 84)⟩,⟨⟨Z1115,Z5461,Z1115,Z1115⟩,⟨Z2297,(R (R Z7387 u77 77) u101 101),Z2297,Z2297⟩,Z3357,(R u69 Z4608 69)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4919 u20 20) u84 84),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u62 Z1520 62),(R Z6579 u101 101),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2612,Z3649⟩,⟨⟨(R u28 Z565 28),(R (R Z5092 u20 20) u84 84),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1885,(R Z6914 u70 70),Z1885,Z1885⟩,Z2821,Z3875⟩,⟨⟨(R u96 Z800 96),Z5217,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z2189,(R Z7181 u77 77),Z2189,Z2189⟩,(R u121 Z3048 121),(R u69 Z4276 69)⟩,⟨⟨(R (R Z1203 u20 20) u32 32),Z5532,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u62 Z2358 62),Z7520,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3425,(R u69 Z4688 69)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4959,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1666 1),Z6756,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2663,Z3718⟩,⟨⟨Z602,(R (R Z5138 u20 20) u84 84),Z602,Z602⟩,⟨(R (R Z1975 u70 70) u101 101),(R Z6957 u70 70),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,(R Z2899 u64 64),(R u69 Z4024 69)⟩,⟨⟨Z932,Z5330,Z932,Z932⟩,⟨Z2239,(R Z7234 u85 85),Z2239,Z2239⟩,(R u62 (R u57 Z3130 57) 62),(R u69 Z4356 69)⟩,⟨⟨(R u28 Z1299 28),Z5710,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u126 Z2394 126),(R (R Z7673 u85 85) u101 101),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3473,(R (R Z4754 u20 20) u84 84)⟩⟩,⟨⟨⟨Z479,Z5018,Z479,Z479⟩,⟨Z1782,(R Z6812 u101 101),Z1782,Z1782⟩,Z2729,Z3776⟩,⟨⟨Z664,(R (R Z5158 u20 20) u84 84),Z664,Z664⟩,⟨Z2050,Z7038,Z2050,Z2050⟩,(R u57 Z2941 57),(R u69 Z4108 69)⟩,⟨⟨Z1077,Z5390,Z1077,Z1077⟩,⟨Z2271,(R Z7303 u77 77),Z2271,Z2271⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R u69 Z4536 69)⟩,⟨⟨Z1358,Z5772,Z1358,Z1358⟩,Z2472,Z3531,Z4794⟩⟩⟩,⟨⟨⟨⟨Z141,Z4901,Z141,Z141⟩,⟨Z1469,(R (R Z6079 u70 70) u101 101),Z1469,Z1469⟩,(R u121 Z2544 121),Z3609⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z5074 u20 20) u84 84),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u100 Z1859 100),(R Z6894 u70 70),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u62 Z2790 62),Z3840⟩,⟨⟨(R u7 Z723 7),(R (R Z5188 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2138,Z7084,Z2138,Z2138⟩,(R u126 (R u121 Z2996 121) 126),(R u69 Z4212 69)⟩,⟨⟨(R (R Z1128 u70 70) u94 94),Z5469,(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,⟨Z2316,(R (R Z7428 u85 85) u101 101),Z2316,Z2316⟩,Z3378,(R u69 Z4628 69)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4938,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1574 u32 32),(R (R Z6725 u70 70) u101 101),(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2633,Z3677⟩,⟨⟨Z574,(R (R Z5096 u20 20) u84 84),Z574,Z574⟩,⟨Z1924,(R (R (R Z6920 u70 70) u77 77) u85 85),Z1924,Z1924⟩,Z2832,Z3879⟩,⟨⟨(R u1 Z817 1),Z5265,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2208,Z7194,Z2208,Z2208⟩,(R u121 Z3058 121),(R u69 Z4292 69)⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u87 87),Z5542,(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨(R u62 Z2365 62),(R Z7582 u101 101),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3439,(R u69 Z4716 69)⟩⟩,⟨⟨⟨(R u1 Z405 1),Z4969,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1717,Z6761,Z1717,Z1717⟩,Z2668,Z3735⟩,⟨⟨Z615,(R (R Z5143 u20 20) u84 84),Z615,Z615⟩,⟨(R u7 Z1986 7),(R (R (R Z6976 u70 70) u85 85) u101 101),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2905,(R u69 Z4044 69)⟩,⟨⟨(R Z943 u3 3),Z5336,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2243,(R Z7242 u101 101),Z2243,Z2243⟩,(R u62 Z3183 62),(R u69 Z4392 69)⟩,⟨⟨Z1322,Z5729,Z1322,Z1322⟩,⟨Z2403,(R Z7706 u101 101),Z2403,Z2403⟩,Z3498,(R (R Z4760 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z488 u66 66) u73 73),Z5029,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R Z1791 u3 3),(R Z6857 u101 101),(R Z1791 u3 3),(R Z1791 u3 3)⟩,Z2743,Z3783⟩,⟨⟨Z677,(R (R Z5162 u20 20) u84 84),Z677,Z677⟩,⟨(R Z2055 u36 36),Z7045,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z2946 57),(R (R u69 (R Z4128 u20 20) 69) u84 84)⟩,⟨⟨Z1081,Z5400,Z1081,Z1081⟩,⟨(R u100 Z2276 100),(R Z7311 u77 77),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3319,(R u69 Z4556 69)⟩,⟨⟨(R Z1388 u92 92),Z5796,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R Z2480 u64 64),Z3547,Z4804⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18331 ok18331)
