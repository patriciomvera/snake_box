import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s26559 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150485866255372320796) (lf 57349) (lf 57349)) (node (lf 97318390292645) (lf 1130493675550572552) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 1103496271471706186) (lf 14430134419) (lf 14430134419)) (lf 69826438225983)) (node (node (lf 139271) (lf 8265096207105371308084) (lf 139271) (lf 139271)) (node (lf 9076626847213796245654) (lf 1130500273425743892) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701911) (lf 7010456379322219577356) (lf 69825498701911) (lf 69825498701911)) (lf 3309867)) (node (node (lf 84122774184073) (lf 981886981804605498) (lf 84122774184073) (lf 84122774184073)) (node (lf 13624713411) (lf 138002265882656) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 7010528451209908797478) (lf 57731273498697) (lf 57731273498697)) (lf 3506533)) (node (node (lf 10773348923200854310916) (lf 8855446079352376918102) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 110514274869385) (lf 138000118513706) (lf 110514274869385) (lf 110514274869385)) (lf 1666396739890462770) (lf 1116991673835913268))) (node (node (node (lf 1335443) (lf 1080949680932519964) (lf 1335443) (lf 1335443)) (node (lf 7449468967) (lf 1130517864806744072) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 16442523736) (lf 1761367) (lf 1761367)) (lf 3318163)) (node (node (lf 5436219409) (lf 1053941277307781172) (lf 5436219409) (lf 5436219409)) (node (lf 12416622745) (lf 137998775877654) (lf 12416622745) (lf 12416622745)) (node (lf 15101313244) (lf 6051225691885624573972) (lf 15101313244) (lf 15101313244)) (lf 3359031)) (node (node (lf 10404369013426366930954) (lf 1116994970625966138) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 15369576645) (lf 1130507971080994852) (lf 15369576645) (lf 15369576645)) (node (lf 9224444023324234498250) (lf 1071957873766629432) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3473779)) (node (node (lf 10847144907794593103878) (lf 1026940570264436826) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15772377291) (lf 134701986283568) (lf 15772377291) (lf 15772377291)) (lf 9224480056518695862450) (lf 1117002668952191048))) (node (node (node (lf 13221568645) (lf 954857687458938924) (lf 13221568645) (lf 13221568645)) (node (lf 3959840787) (lf 1130494775330652172) (lf 3959840787) (lf 3959840787)) (node (lf 48934106603593) (lf 6272586614173472079880) (lf 48934106603593) (lf 48934106603593)) (lf 3293455)) (node (node (lf 10182836931262867980292) (lf 8265105215404137693238) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12685107373) (lf 137998776467478) (lf 12685107373) (lf 12685107373)) (node (lf 15772442787) (lf 6125057705276382412822) (lf 15772442787) (lf 15772442787)) (lf 3162439)) (node (node (lf 990878240020267148) (lf 1026930674659786824) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768226848774) (lf 1103478676869480486) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 62129856929871) (lf 1008923970718318603)) (node (node (lf 12416491657) (lf 1035951068054077536) (lf 12416491657) (lf 12416491657)) (node (lf 1062970472298741900) (lf 138001058168888) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 16712130775) (lf 119856969007194))) (node (node (node (lf 1188989885118226438) (lf 1035922480751755308) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1387139475112755220) (lf 134699570364428) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9224371956933029675162) (lf 882780300735184904) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178785)) (node (node (lf 7822230220957683957892) (lf 1035927978309894198) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819325111) (lf 1130525562596212762) (lf 12819325111) (lf 12819325111)) (node (lf 57731273252903) (lf 747682206444732442) (lf 57731273252903) (lf 57731273252903)) (lf 3539285)) (node (node (lf 158336117121040) (lf 8855446078252865290324) (lf 158336117121040) (lf 158336117121040)) (node (lf 57729796874311) (lf 134701315325990) (lf 57729796874311) (lf 57729796874311)) (lf 7584210993) (lf 1080949682677350428)) (node (node (lf 90068884532267569981440010) (lf 9150666050922397696102) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901350691461298454544) (lf 1130517868833275972) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2056427) (lf 1117024659184746608)))) (node (node (node (node (lf 548869) (lf 9150548916650155622428) (lf 548869) (lf 548869)) (node (lf 8707709976289488486564) (lf 1130496974085505032) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933972369477) (lf 1130525565817438282) (lf 48933972369477) (lf 48933972369477)) (lf 1040481)) (node (node (lf 647175) (lf 981883683269722164) (lf 647175) (lf 647175)) (node (lf 66524279136309) (lf 1103489670777962516) (lf 66524279136309) (lf 66524279136309)) (node (lf 12913288357932669026382) (lf 738667311682322444) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3178801)) (node (node (lf 828746454143238280) (lf 8634103149472806371386) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 14161600707) (lf 134705073340448) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642341) (lf 7453340380972290916390) (lf 66528037642341) (lf 66528037642341)) (lf 3457383)) (node (node (lf 125905692565667) (lf 9150611998930776129622) (lf 125905692565667) (lf 125905692565667)) (node (lf 936859236700815496) (lf 1103512761998884906) (lf 936859236700815496) (lf 936859236700815496)) (lf 2007251) (lf 1026920780799967286))) (node (node (node (lf 1089541) (lf 8633895976193365557292) (lf 1089541) (lf 1089541)) (node (lf 11216124826914795126800) (lf 1130525561388253192) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641372183) (lf 138003608305758) (lf 52232641372183) (lf 52232641372183)) (lf 3260681)) (node (node (lf 1812127763) (lf 8043618185729653817398) (lf 1812127763) (lf 1812127763)) (node (lf 2039993) (lf 1103478675795738646) (lf 2039993) (lf 2039993)) (node (lf 1859683) (lf 828743699054985236) (lf 1859683) (lf 1859683)) (lf 3277113)) (node (node (lf 120407060603027) (lf 9150539933640156676168) (lf 120407060603027) (lf 120407060603027)) (node (lf 15369674949) (lf 1130512369127571492) (lf 15369674949) (lf 15369674949)) (node (lf 15906726117) (lf 891820485338775620) (lf 15906726117) (lf 15906726117)) (lf 3375481)) (node (node (lf 12282290339) (lf 8855491117547673960538) (lf 12282290339) (lf 12282290339)) (node (lf 14027415693) (lf 1103512762401538096) (lf 14027415693) (lf 14027415693)) (lf 2007221) (lf 1026937273474383956))) (node (node (node (lf 11074183301) (lf 963864886713696300) (lf 11074183301) (lf 11074183301)) (node (lf 12148170899) (lf 1130500272888872972) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882121) (lf 7305604282303086018568) (lf 66526426882121) (lf 66526426882121)) (lf 3227925)) (node (node (lf 117110136283283) (lf 8486484158687564480566) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548445) (lf 1130494776270176282) (lf 1548445) (lf 1548445)) (node (lf 1603338648727339076) (lf 6789149499130388987926) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3293511)) (node (node (lf 990895282651824268) (lf 9150639012831959007304) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 127008023044291) (lf 1103489671985922086) (lf 127008023044291) (lf 127008023044291)) (lf 69826438324327) (lf 1117024657037197319)) (node (node (lf 96768164659336) (lf 1080987064327864416) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449747535) (lf 1130512370872401982) (lf 7449747535) (lf 7449747535)) (lf 16577650871) (lf 1117015863091724384))) (node (node (node (lf 106507) (lf 9150666019036560490540) (lf 106507) (lf 106507)) (node (lf 9002857884217955877012) (lf 137998105378828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853205) (lf 936823495189987336) (lf 14832853205) (lf 14832853205)) (lf 3293473)) (node (node (lf 1252030384766599174) (lf 9150666024534118629430) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12819308721) (lf 134701180551200) (lf 12819308721) (lf 12819308721)) (node (lf 127008828350631) (lf 8781559990880253329434) (lf 127008828350631) (lf 127008828350631)) (lf 3277145)) (node (node (lf 2885984291) (lf 9150611997831264501844) (lf 2885984291) (lf 2885984291)) (node (lf 57729259986953) (lf 1103478677137915946) (lf 57729259986953) (lf 57729259986953)) (lf 62129454063665) (lf 954857689203769388)) (node (node (lf 102266125508770) (lf 1080992561886003306) (lf 102266125508770) (lf 102266125508770)) (node (lf 16175079633) (lf 1103512763743715396) (lf 16175079633) (lf 16175079633)) (lf 2056413) (lf 7895981168451274506268)))) (node (node (node (node (lf 286731) (lf 9150593952646429409308) (lf 286731) (lf 286731)) (node (lf 3288719403) (lf 1103486371437723656) (lf 3288719403) (lf 3288719403)) (node (lf 1531270608053633044) (lf 134704133767248) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162371)) (node (node (lf 2214731789) (lf 1008905281033994292) (lf 2214731789) (lf 2214731789)) (node (lf 12416639157) (lf 1130514567077117972) (lf 12416639157) (lf 12416639157)) (node (lf 123160269373654) (lf 765688908372852748) (lf 123160269373654) (lf 123160269373654)) (lf 3309873)) (node (node (lf 101165338624136) (lf 8855473085556978401338) (lf 101165338624136) (lf 101165338624136)) (node (lf 1613893) (lf 138004682096672) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040712) (lf 792726999885283370) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342697)) (node (node (lf 12148056197) (lf 1035945570495938646) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 1103489672657010736) (lf 1663051) (lf 1663051)) (lf 2023635) (lf 963872585039921210))) (node (node (node (lf 4630585349) (lf 7379535393577343860780) (lf 4630585349) (lf 4630585349)) (node (lf 1450157) (lf 1130534357481406472) (lf 1450157) (lf 1450157)) (node (lf 122609976533143) (lf 5534689829625983565832) (lf 122609976533143) (lf 122609976533143)) (lf 3195149)) (node (node (lf 14161191059) (lf 8855274924974350483510) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814563866) (lf 1130511268676403222) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504023779) (lf 6789167512429386874900) (lf 15504023779) (lf 15504023779)) (lf 3440955)) (node (node (lf 18143888236565) (lf 9150548940839411433544) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670170696942895236) (lf 1130517866685792292) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1974509) (lf 936857580050448454) (lf 1974509) (lf 1974509)) (lf 3187075)) (node (node (lf 11879637157) (lf 1117012562812010586) (lf 11879637157) (lf 11879637157)) (node (lf 14027366541) (lf 1103490772705525816) (lf 14027366541) (lf 14027366541)) (lf 8121147447) (lf 116558434123860))) (node (node (node (lf 188423) (lf 9150593961442522431532) (lf 188423) (lf 188423)) (node (lf 12550824099) (lf 1103489670241091596) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769417) (lf 738665112659066888) (lf 66526963769417) (lf 66526963769417)) (lf 3293463)) (node (node (lf 117108257235077) (lf 8855446061760190873654) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564735) (lf 1130504671874973722) (lf 1564735) (lf 1564735)) (node (lf 1099008066820260036) (lf 7453313350578433622038) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3260747)) (node (node (lf 1564823) (lf 8265105231896812109908) (lf 1564823) (lf 1564823)) (node (lf 126458200129735) (lf 1103492970520854566) (lf 126458200129735) (lf 126458200129735)) (lf 131957436268774) (lf 774704908015599644)) (node (node (lf 1400875) (lf 1035953267077333092) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 1130525565012131902) (lf 6375989319) (lf 6375989319)) (lf 8121032761) (lf 1117018062114979940))) (node (node (node (lf 1155085) (lf 9150404814656219037748) (lf 1155085) (lf 1155085)) (node (lf 34638441930775) (lf 1130488178797658132) (lf 34638441930775) (lf 34638441930775)) (node (lf 1843421) (lf 6789068428839538032652) (lf 1843421) (lf 1843421)) (lf 3162407)) (node (node (lf 12282175639) (lf 9150485882748046737466) (lf 12282175639) (lf 12282175639)) (node (lf 12752224432) (lf 138000118136864) (lf 12752224432) (lf 12752224432)) (node (lf 1108016365720846534) (lf 765702102512386084) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490139)) (node (node (lf 12013838499) (lf 9150666041026793046100) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745221) (lf 1103489672254357546) (lf 57730333745221) (lf 57730333745221)) (lf 132507124990128) (lf 1116987275789402156)) (node (node (lf 128655344099490) (lf 1130480481410842632) (lf 128655344099490) (lf 128655344099490)) (node (lf 5839167571) (lf 1130517868967493702) (lf 5839167571) (lf 5839167571)) (lf 2007229) (lf 810733703289798684)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855473069064303984668) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154468903) (lf 1130512367248523272) (lf 3154468903) (lf 3154468903)) (node (lf 1098999269653364884) (lf 138002668781648) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3227907)) (node (node (lf 3288473609) (lf 1026919679543509044) (lf 3288473609) (lf 3288473609)) (node (lf 12416639129) (lf 134700107366420) (lf 12416639129) (lf 12416639129)) (node (lf 53332689952801) (lf 7305739392490930634764) (lf 53332689952801) (lf 53332689952801)) (lf 3424565)) (node (node (lf 50031738724379) (lf 9150639005135377612858) (lf 50031738724379) (lf 50031738724379)) (node (lf 14295802051) (lf 1103478676735262756) (lf 14295802051) (lf 14295802051)) (node (lf 1630363545429098570) (lf 7305766438277950718008) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3482023)) (node (node (lf 125905692565637) (lf 8412724223781565628506) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175328513094792527882) (lf 1103492971191943216) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2056371) (lf 954873082366558280))) (node (node (node (lf 4630814725) (lf 8265042159511796252716) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 137998104789004) (lf 1466419) (lf 1466419)) (node (lf 1108003719927611542) (lf 5682272789415183171592) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162383)) (node (node (lf 7748434236364146507923) (lf 9150485880549023481910) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150619963546) (lf 1130517865746268182) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15772475619) (lf 6789095455934860443670) (lf 15772475619) (lf 15772475619)) (lf 3277119)) (node (node (lf 1279039888305635348) (lf 1008916276150272072) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 56630687899719) (lf 137999715991588) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941677) (lf 114356189331536) (lf 1941677) (lf 1941677)) (lf 3383707)) (node (node (lf 11879637129) (lf 1026943868799320160) (lf 11879637129) (lf 11879637129)) (node (lf 990906280788394124) (lf 134702523154488) (lf 990906280788394124) (lf 990906280788394124)) (lf 7986798679) (lf 1117010365533585494))) (node (node (node (lf 1188959098322862084) (lf 9150611975841031946284) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 31339638464533) (lf 1103492968776024076) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232909840411) (lf 7305703361494888349704) (lf 52232909840411) (lf 52232909840411)) (lf 3244315)) (node (node (lf 6641530511650192507012) (lf 8855464076158700388406) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1432179320012849198) (lf 1130514567479771162) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1099008066820014244) (lf 82470352125974) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3375445)) (node (node (lf 158331889221648) (lf 963886876946251860) (lf 158331889221648) (lf 158331889221648)) (node (lf 48933166964805) (lf 134701315194918) (lf 48933166964805) (lf 48933166964805)) (lf 16108085478) (lf 954848893110747164)) (node (node (lf 58827831894059) (lf 1080989263351119972) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750412361) (lf 1103490773510832196) (lf 53331750412361) (lf 53331750412361)) (lf 16712122612) (lf 126454038773862))) (node (node (node (lf 10537246853) (lf 7822320306140008218676) (lf 10537246853) (lf 10537246853)) (node (lf 105015777091751) (lf 1130493676355878932) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810589) (lf 7010438364923710062604) (lf 1810589) (lf 1810589)) (lf 3309863)) (node (node (lf 14429642899) (lf 9150548933142830039098) (lf 14429642899) (lf 14429642899)) (node (lf 4765294659) (lf 138001460477984) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720617126) (lf 7453313358275015016484) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375461)) (node (node (lf 15235113123) (lf 8634058128869695373398) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852041) (lf 1130514568553513002) (lf 48933703852041) (lf 48933703852041)) (lf 974931) (lf 1008905282778824756)) (node (node (lf 24741897609229) (lf 1130488177992351752) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 134703462809670) (lf 14698586323) (lf 14698586323)) (lf 1126034063100707004) (lf 7379535384781250838556))))) (node (node (node (node (node (lf 90117) (lf 900805695837372444) (lf 90117) (lf 90117)) (node (lf 97318390292621) (lf 1103473177297993736) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 1130517869235929162) (lf 14698569923) (lf 14698569923)) (lf 14093884494345342271550)) (node (node (lf 385041) (lf 9150539922645040398388) (lf 385041) (lf 385041)) (node (lf 9076653869361651826838) (lf 1103483073708097556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451415) (lf 738667307118886924) (lf 69825364451415) (lf 69825364451415)) (lf 3440941)) (node (node (lf 101715094462613) (lf 8486511182484352008250) (lf 101715094462613) (lf 101715094462613)) (node (lf 14161584323) (lf 134704133701664) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642343) (lf 7305739406784581795878) (lf 66528037642343) (lf 66528037642343)) (lf 3539301)) (node (node (lf 11611185315) (lf 9150593984532266614870) (lf 11611185315) (lf 11611185315)) (node (lf 114912455614601) (lf 1130525563669954602) (lf 114912455614601) (lf 114912455614601)) (lf 2023669) (lf 98966248079412))) (node (node (node (lf 1597587) (lf 1116978477951549468) (lf 1597587) (lf 1597587)) (node (lf 7449600047) (lf 134699301928968) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 16845176920) (lf 52232775721031) (lf 52232775721031)) (lf 3178761)) (node (node (lf 1204243) (lf 9150666023434607001652) (lf 1204243) (lf 1204243)) (node (lf 12416622745) (lf 1130493676490096662) (lf 12416622745) (lf 12416622745)) (node (lf 123709958095056) (lf 6789095454835348815892) (lf 123709958095056) (lf 123709958095056)) (lf 3424567)) (node (node (lf 10404369013426299748362) (lf 7896161336625625464904) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 125908377215173) (lf 1103489671851704356) (lf 125908377215173) (lf 125908377215173)) (node (lf 9224444023324234498218) (lf 1071961172301512766) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3506547)) (node (node (lf 10847144912192639614982) (lf 8634112174264247173210) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129207314768067) (lf 1130525564072607792) (lf 129207314768067) (lf 129207314768067)) (lf 2040053) (lf 109961364357192))) (node (node (node (lf 10000375941) (lf 8043744281021662281772) (lf 10000375941) (lf 10000375941)) (node (lf 12282405043) (lf 1103475376589717516) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882133) (lf 6493947543058389352456) (lf 66526426882133) (lf 66526426882133)) (lf 3326223)) (node (node (lf 10182981046450943836164) (lf 9150548930943806783542) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685107357) (lf 1130534358420930582) (lf 12685107357) (lf 12685107357)) (node (lf 1876069) (lf 6789140491931134230550) (lf 1876069) (lf 1876069)) (lf 3211591)) (node (node (lf 990895282651873428) (lf 8855473093253559795784) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 98531217821735768159698950) (lf 1130500274633703462) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129856929839) (lf 1117015860944044043)) (node (node (lf 12416589961) (lf 9150639026026098540640) (lf 12416589961) (lf 12416589961)) (node (lf 5436465227) (lf 1103512762938409016) (lf 5436465227) (lf 5436465227)) (lf 16712130743) (lf 1026943870544150624))) (node (node (node (lf 10268778629) (lf 8855491092258906521644) (lf 10268778629) (lf 10268778629)) (node (lf 101716973625493) (lf 1103503963892465676) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029609626) (lf 7674737322161552801800) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211553)) (node (node (lf 7822230220957885309060) (lf 8855491097756464660534) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564859) (lf 134700510019610) (lf 1564859) (lf 1564859)) (node (lf 61029808136231) (lf 6789167515727921758234) (lf 61029808136231) (lf 61029808136231)) (lf 3359063)) (node (node (lf 1297089471455658000) (lf 9150593983432754987092) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 44535120453641) (lf 137999850209318) (lf 44535120453641) (lf 44535120453641)) (lf 62129856716849) (lf 1116978479696379932)) (node (node (lf 102815948431523) (lf 1080990362862747750) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396716473473078722576) (lf 134703328460868) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 2056411) (lf 131951596912752)))) (node (node (node (node (lf 286727) (lf 8486484144393913319452) (lf 286727) (lf 286727)) (node (lf 8707709976289488486540) (lf 1103478674856214536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972254741) (lf 134703731245130) (lf 48933972254741) (lf 48933972254741)) (lf 991345)) (node (node (lf 647215) (lf 8486511179185817124916) (lf 647215) (lf 647215)) (node (lf 171527639580724) (lf 1130511268542185492) (lf 171527639580724) (lf 171527639580724)) (node (lf 123710025195735) (lf 6789149493632830849036) (lf 123710025195735) (lf 123710025195735)) (lf 3211569)) (node (node (lf 84122707067016) (lf 8855464078357723643962) (lf 84122707067016) (lf 84122707067016)) (node (lf 15235342531) (lf 138003608223776) (lf 15235342531) (lf 15235342531)) (node (lf 62129454227529) (lf 8781505954281794551846) (lf 62129454227529) (lf 62129454227529)) (lf 3178857)) (node (node (lf 12148121765) (lf 1026938371241181270) (lf 12148121765) (lf 12148121765)) (node (lf 110514207752328) (lf 1130534359763107882) (lf 110514207752328) (lf 110514207752328)) (lf 2007219) (lf 1053942378564239414))) (node (node (node (lf 872488965) (lf 8855256905078282829868) (lf 872488965) (lf 872488965)) (node (lf 11216124826914795126800) (lf 134699302060040) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038939215151174) (lf 1130534363252768862) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293449)) (node (node (lf 10134659219) (lf 8264979114614571089974) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 1130500273559961622) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 6789149498030877360148) (lf 6913040483) (lf 6913040483)) (lf 3309881)) (node (node (lf 120409073885339) (lf 954873080621727816) (lf 120409073885339) (lf 120409073885339)) (node (lf 14295801989) (lf 1103492970386636836) (lf 14295801989) (lf 14295801989)) (node (lf 1941739) (lf 936856480538820676) (lf 1941739) (lf 1941739)) (lf 3408249)) (node (node (lf 15503515811) (lf 1053962168028708954) (lf 15503515811) (lf 15503515811)) (node (lf 13624713357) (lf 1130534360165761072) (lf 13624713357) (lf 13624713357)) (lf 8523817079) (lf 1035944472729141332))) (node (node (node (lf 13221666949) (lf 8634058105779951190060) (lf 13221666949) (lf 13221666949)) (node (lf 12550856883) (lf 1103483073171226636) (lf 12550856883) (lf 12550856883)) (node (lf 53332287332425) (lf 693629115311538184) (lf 53332287332425) (lf 53332287332425)) (lf 3162391)) (node (node (lf 99516339658901) (lf 8634058111277509328950) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685058221) (lf 1130496975293464602) (lf 12685058221) (lf 12685058221)) (node (lf 1603338648727339044) (lf 7453232285785140805654) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3342663)) (node (node (lf 1269911) (lf 9150666034429723279432) (lf 1269911) (lf 1269911)) (node (lf 117661167575234) (lf 1130511269750145062) (lf 117661167575234) (lf 117661167575234)) (lf 69826438324303) (lf 1117024657037197323)) (node (node (lf 101166211170440) (lf 1117015861346893920) (lf 101166211170440) (lf 101166211170440)) (node (lf 5302214727) (lf 1130514569895690302) (lf 5302214727) (lf 5302214727)) (lf 2039929) (lf 123155503890528))) (node (node (node (lf 221195) (lf 1080958477025542188) (lf 221195) (lf 221195)) (node (lf 9002857885867424645268) (lf 1103512759985618956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810651) (lf 936823496263729160) (lf 1810651) (lf 1810651)) (lf 3326241)) (node (node (lf 1252047976952643590) (lf 1080963974583681078) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12685090993) (lf 137999715434528) (lf 12685090993) (lf 12685090993)) (node (lf 135805726941383) (lf 84669375381530) (lf 135805726941383) (lf 135805726941383)) (lf 3359067)) (node (node (lf 2886000675) (lf 1026937271729553492) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 1130500274902138922) (lf 48933703852101) (lf 48933703852101)) (lf 132507192107217) (lf 963864888458526764)) (node (node (lf 128654404575394) (lf 1117021358905032810) (lf 128654404575394) (lf 128654404575394)) (node (lf 132506252353737) (lf 1130534361507938372) (lf 132506252353737) (lf 132506252353737)) (lf 2056381) (lf 8043555121041219354652)))) (node (node (node (node (lf 286739) (lf 1008892086894460956) (lf 286739) (lf 286739)) (node (lf 3288719399) (lf 1130507969201946632) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522401300) (lf 1103503968455868496) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3187075)) (node (node (lf 3288473613) (lf 8486529193584326639668) (lf 3288473613) (lf 3288473613)) (node (lf 1515703) (lf 1130517865612050452) (lf 1515703) (lf 1515703)) (node (lf 1843297) (lf 765688909446594572) (lf 1843297) (lf 1843297)) (lf 3326257)) (node (node (lf 1269787) (lf 9150620990736868098106) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 1130494776941264932) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282196226605860044872) (lf 8781541985277836836906) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3441003)) (node (node (lf 15369412773) (lf 9150666042126304673878) (lf 15369412773) (lf 15369412773)) (node (lf 58829979639883) (lf 1130511270421233712) (lf 58829979639883) (lf 58829979639883)) (lf 2023603) (lf 1008908581313708090))) (node (node (node (lf 1409392645) (lf 8043618180232095678508) (lf 1409392645) (lf 1409392645)) (node (lf 16174686381) (lf 1130484879725854732) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568553951430) (lf 5682263782215928414216) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3244301)) (node (node (lf 10403111059) (lf 9150422830154240180278) (lf 10403111059) (lf 10403111059)) (node (lf 1414162721943142426) (lf 1103490770423824406) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772459235) (lf 81370840498196) (lf 15772459235) (lf 15772459235)) (lf 3473723)) (node (node (lf 18143888236557) (lf 963880279876485192) (lf 18143888236557) (lf 18143888236557)) (node (lf 1630279) (lf 134701180977188) (lf 1630279) (lf 1630279)) (node (lf 16175177901) (lf 936857581124190278) (lf 16175177901) (lf 16175177901)) (lf 3219847)) (node (node (lf 12416508069) (lf 8486529217773582450784) (lf 12416508069) (lf 12416508069)) (node (lf 15906513037) (lf 1130512370469748792) (lf 15906513037) (lf 15906513037)) (lf 8523800679) (lf 1008923974476496982))) (node (node (node (lf 319495) (lf 1008900882987483180) (lf 319495) (lf 319495)) (node (lf 12550824083) (lf 1130511268005314572) (lf 12550824083) (lf 12550824083)) (node (lf 12691792317210438565960) (lf 7305676339897124077576) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3326231)) (node (node (lf 117108525670533) (lf 9150593966940080570422) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576148527) (lf 1130507970409906202) (lf 34638576148527) (lf 34638576148527)) (node (lf 1099008066820260004) (lf 7305766419586253045782) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178833)) (node (node (lf 1826967) (lf 8412679184486756958292) (lf 1826967) (lf 1826967)) (node (lf 126458200121538) (lf 1130514568285077542) (lf 126458200121538) (lf 126458200121538)) (lf 131957436268774) (lf 810733705034629148)) (node (node (lf 32438747504683) (lf 9150639028225121796196) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731143) (lf 134702925938750) (lf 7449731143) (lf 7449731143)) (lf 8120901689) (lf 125354527146084))) (node (node (node (lf 80999653353768227677749252) (lf 8633913994989921583156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31339772698647) (lf 134700106776596) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101304989) (lf 5682272791614206427148) (lf 15101304989) (lf 15101304989)) (lf 3211559)) (node (node (lf 14429659287) (lf 9150539925943575281722) (lf 14429659287) (lf 14429659287)) (node (lf 12752191664) (lf 134701985955872) (lf 12752191664) (lf 12752191664)) (node (lf 1108016365720846502) (lf 765702103586127908) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3277151)) (node (node (lf 15235063971) (lf 1080980467258097748) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 1130511270018580522) (lf 48933166948361) (lf 48933166948361)) (lf 1085498367919390896) (lf 900818891721736244)) (node (node (lf 1417261) (lf 1103463281693196296) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 134703462678598) (lf 6107603027) (lf 6107603027)) (lf 1941725) (lf 8486322014807327686684)))) (node (node (node (node (lf 1204357) (lf 1035913684658733084) (lf 1204357) (lf 1204357)) (node (lf 4228243499) (lf 1103492968507588616) (lf 4228243499) (lf 4228243499)) (node (lf 1098995421161226388) (lf 1103512764549021776) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3252619)) (node (node (lf 5435957257) (lf 8855473082258443518004) (lf 5435957257) (lf 5435957257)) (node (lf 16711622839) (lf 137998642249748) (lf 16711622839) (lf 16711622839)) (node (lf 6510338081) (lf 828739303156154380) (lf 6510338081) (lf 6510338081)) (lf 3473717)) (node (node (lf 50031738707987) (lf 1053944575842664506) (lf 50031738707987) (lf 50031738707987)) (node (lf 15369543875) (lf 1130500274499485732) (lf 15369543875) (lf 15369543875)) (node (lf 1630363545429098538) (lf 7453340390867895566392) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3359091)) (node (node (lf 8412526040113556504708) (lf 9150593986731289870426) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12175328519692063694858) (lf 1130514568956166192) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 1859795) (lf 963880281621315656))) (node (node (node (lf 9463472261) (lf 9150485875051465343020) (lf 9463472261) (lf 9463472261)) (node (lf 3691421747) (lf 1103472078054785036) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553853078) (lf 675614717875765256) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3211535)) (node (node (lf 1220629) (lf 900819989488533558) (lf 1220629) (lf 1220629)) (node (lf 9224218816401005428890) (lf 134700241453078) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15504007363) (lf 7010456384819777716246) (lf 15504007363) (lf 15504007363)) (lf 3350935)) (node (node (lf 1279038238836817932) (lf 8486529204579442917448) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98530627489893313900199942) (lf 1103512761596231716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1957999) (lf 1116978477548142599)) (node (node (lf 12416508041) (lf 8634112177562782056544) (lf 12416508041) (lf 12416508041)) (node (lf 1062963874826322060) (lf 138001058037816) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 7986798647) (lf 117657945751638))) (node (node (node (lf 9740205138888510980100) (lf 8634112148975479734316) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1387139475112869924) (lf 1130514566540247052) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1558297154224275482) (lf 7305793433487435923464) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277083)) (node (node (lf 7822122132367603810436) (lf 9150611981338590085174) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1432213954964701230) (lf 1130517866014703642) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1892455) (lf 738675003700281370) (lf 1892455) (lf 1892455)) (lf 3391829)) (node (node (lf 1297089471455658000) (lf 9150566961834990714964) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 57729259987013) (lf 137999850078246) (lf 57729259987013) (lf 57729259987013)) (lf 16040935654) (lf 963856092365504540)) (node (node (lf 90067113590792198824411146) (lf 1117018060370149476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843434569) (lf 1130512371275055172) (lf 62127843434569) (lf 62127843434569)) (lf 136905708437688) (lf 1080992563630833770))) (node (node (node (lf 11611119757) (lf 8265042163909842763828) (lf 11611119757) (lf 11611119757)) (node (lf 7010591510958326464662) (lf 1130494775867523092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 6051225687487578062860) (lf 1826911) (lf 1826911)) (lf 3162411)) (node (node (lf 118209782145171) (lf 8265123232001670463546) (lf 118209782145171) (lf 118209782145171)) (node (lf 5033730115) (lf 134703328296992) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 828752498369429540) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391845)) (node (node (lf 8338730055520019054755) (lf 9150566962934502342742) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874249) (lf 1103496269324222506) (lf 57729796874249) (lf 57729796874249)) (lf 974899) (lf 1026919681288339508)) (node (node (lf 26941055082509) (lf 134699301470216) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 138001997692998) (lf 14295916739) (lf 14295916739)) (lf 8523735135) (lf 8043618171436002656284))))) (node (node (node (node (node (lf 155653) (lf 9150539909450900865052) (lf 155653) (lf 155653)) (node (lf 95119232770189) (lf 1130494775062216712) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 134703731114058) (lf 14698569875) (lf 14698569875)) (lf 1040505)) (node (node (lf 385035) (lf 954862085505450036) (lf 385035) (lf 385035)) (node (lf 9076653868811560468630) (lf 1130504671472320532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451407) (lf 828739301008474124) (lf 69825364451407) (lf 69825364451407)) (lf 3457325)) (node (node (lf 101715094462601) (lf 9150593969139103825978) (lf 101715094462601) (lf 101715094462601)) (node (lf 15235326147) (lf 138002668584992) (lf 15235326147) (lf 15235326147)) (node (lf 62129454243913) (lf 7453313359374526644262) (lf 62129454243913) (lf 62129454243913)) (lf 3359079)) (node (node (lf 12148056227) (lf 1008923972731666518) (lf 12148056227) (lf 12148056227)) (node (lf 114912455598217) (lf 134701583761450) (lf 114912455598217) (lf 114912455598217)) (lf 2056437) (lf 900819991233364022))) (node (node (node (lf 1597603) (lf 9150395803058917769260) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 137997836812296) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 134706147213400) (lf 52232775720983) (lf 52232775720983)) (lf 3211529)) (node (node (lf 1543675923) (lf 1080962875072053300) (lf 1543675923) (lf 1543675923)) (node (lf 16711622837) (lf 1130494776001740822) (lf 16711622837) (lf 16711622837)) (node (lf 15101313232) (lf 8781343814799604269076) (lf 15101313232) (lf 15101313232)) (lf 3178809)) (node (node (lf 10537361555) (lf 8265096218100487585864) (lf 10537361555) (lf 10537361555)) (node (lf 117111478853765) (lf 1130511269615927332) (lf 117111478853765) (lf 117111478853765)) (node (lf 9224435015574619766954) (lf 7674737355146901635140) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3539315)) (node (node (lf 10847144912193109417990) (lf 8855473103149164445786) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128657491845314) (lf 134701986414640) (lf 128657491845314) (lf 128657491845314)) (lf 2007269) (lf 963886878691082324))) (node (node (node (lf 11074117765) (lf 8265105209906579554348) (lf 11074117765) (lf 11074117765)) (node (lf 12550840499) (lf 1130496974353940492) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348809) (lf 6789095448238279049224) (lf 53332287348809) (lf 53332287348809)) (lf 3178773)) (node (node (lf 117108257235091) (lf 963870384271835190) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548469) (lf 137999044313114) (lf 1548469) (lf 1548469)) (node (lf 57731139264581) (lf 7010501420816051503126) (lf 57731139264581) (lf 57731139264581)) (lf 3227975)) (node (node (lf 990895282651873420) (lf 9150620998433449492552) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 127007083520195) (lf 1103486373450989606) (lf 127007083520195) (lf 127007083520195)) (lf 69826572574823) (lf 123153758814219)) (node (node (lf 828759099600830600) (lf 1053965466563592288) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436465223) (lf 1130534360702631992) (lf 5436465223) (lf 5436465223)) (lf 16577781975) (lf 1035951069798908000))) (node (node (node (lf 13490135177) (lf 9150638997438796218412) (lf 13490135177) (lf 13490135177)) (node (lf 9002857885867424759972) (lf 1130525561656688652) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224362949183415074970) (lf 891787498916200456) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244321)) (node (node (lf 1237015) (lf 9150639002936354357302) (lf 1237015) (lf 1237015)) (node (lf 1564855) (lf 137999044902938) (lf 1564855) (lf 1564855)) (node (lf 108203214782563847118798918) (lf 828746999737548826) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408215)) (node (node (lf 1335331) (lf 1008922873220038740) (lf 1335331) (lf 1335331)) (node (lf 57730333745223) (lf 1103512761730449446) (lf 57730333745223) (lf 57730333745223)) (lf 7584161873) (lf 85772108546076)) (node (node (lf 129204227498147) (lf 1117019159881777254) (lf 129204227498147) (lf 129204227498147)) (node (lf 15101206729) (lf 1130525565414785092) (lf 15101206729) (lf 15101206729)) (lf 2056379) (lf 136349643423864)))) (node (node (node (node (lf 548871) (lf 981870489130188828) (lf 548871) (lf 548871)) (node (lf 8707709974640019669132) (lf 1130500272620437512) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1531272257522516036) (lf 138002266128458) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 991329)) (node (node (lf 9961593105863934033926) (lf 8855446060660679245876) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 171531867463734) (lf 1103490770289606676) (lf 171531867463734) (lf 171531867463734)) (node (lf 15101321435) (lf 7305658327697637818380) (lf 15101321435) (lf 15101321435)) (lf 3244337)) (node (node (lf 101165338640532) (lf 9150611983537613340730) (lf 101165338640532) (lf 101165338640532)) (node (lf 14161633475) (lf 16442523680) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738633) (lf 91266445148198) (lf 66527500738633) (lf 66527500738633)) (lf 3228009)) (node (node (lf 11611185285) (lf 8634112172065223917654) (lf 11611185285) (lf 11611185285)) (node (lf 114362699792520) (lf 1103483075587145776) (lf 114362699792520) (lf 114362699792520)) (lf 2056439) (lf 1080963976328511542))) (node (node (node (lf 1409359877) (lf 9150404810258172526636) (lf 1409359877) (lf 1409359877)) (node (lf 1369155862660497424) (lf 137997836943368) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 103367511432038389123694614) (lf 134706147213416) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3326217)) (node (node (lf 10403094675) (lf 8486340043499488362550) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629418) (lf 1130504671606538262) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181475939) (lf 747678907909849108) (lf 7181475939) (lf 7181475939)) (lf 3359035)) (node (node (lf 981886983818403986) (lf 8265105225299742343240) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 15369543813) (lf 1130514568150859812) (lf 15369543813) (lf 15369543813)) (node (lf 15906726061) (lf 936856481612562500) (lf 15906726061) (lf 15906726061)) (lf 3449251)) (node (node (lf 15503646887) (lf 9150666044325327929434) (lf 15503646887) (lf 15503646887)) (node (lf 14832771269) (lf 1130507972423172152) (lf 14832771269) (lf 14832771269)) (lf 8121147495) (lf 1080980469002928212))) (node (node (node (lf 13221798021) (lf 8486511174787770613804) (lf 13221798021) (lf 13221798021)) (node (lf 12282388643) (lf 1130504670935449612) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 693629116385280008) (lf 66526963769429) (lf 66526963769429)) (lf 3227927)) (node (node (lf 117108525703317) (lf 981884782781349942) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685058205) (lf 1103478676064174106) (lf 12685058205) (lf 12685058205)) (node (lf 1603336999258325028) (lf 747680007421476886) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3162443)) (node (node (lf 1564827) (lf 1080973870188331080) (lf 1564827) (lf 1564827)) (node (lf 126457260597442) (lf 1103490771497566246) (lf 126457260597442) (lf 126457260597442)) (lf 69826438324271) (lf 131949851967499)) (node (node (lf 101166882275464) (lf 8855473108646722584676) (lf 101166882275464) (lf 101166882275464)) (node (lf 6375989323) (lf 1130517868430622782) (lf 6375989323) (lf 6375989323)) (lf 8121147481) (lf 1035953268822163556))) (node (node (node (lf 352267) (lf 1116987274044571692) (lf 352267) (lf 352267)) (node (lf 1499191) (lf 1130534357749841932) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 74773770731528) (lf 14832853149) (lf 14832853149)) (lf 3195173)) (node (node (lf 1252047979033059334) (lf 1116992771602710582) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 104466222612656) (lf 134701314785312) (lf 104466222612656) (lf 104466222612656)) (node (lf 131407143297191) (lf 747687705076613156) (lf 131407143297191) (lf 131407143297191)) (lf 3440987)) (node (node (lf 11208532131) (lf 8855473099850629562452) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874309) (lf 1130504672948715562) (lf 57729796874309) (lf 57729796874309)) (lf 132507191877809) (lf 1008900884732313644)) (node (node (lf 128655344107691) (lf 1117024657439916144) (lf 128655344107691) (lf 128655344107691)) (node (lf 131956429430984) (lf 1130514570432561222) (lf 131956429430984) (lf 131956429430984)) (lf 2007277) (lf 9150359765465805717532)))) (node (node (node (node (lf 548883) (lf 9150611967044938924060) (lf 548883) (lf 548883)) (node (lf 4228259887) (lf 1103489669972656136) (lf 4228259887) (lf 4228259887)) (node (lf 117112149942421) (lf 1130525566220091472) (lf 117112149942421) (lf 117112149942421)) (lf 3195139)) (node (node (lf 5435957261) (lf 8855464075059188760628) (lf 5435957261) (lf 5435957261)) (node (lf 12416639129) (lf 134700107235348) (lf 12416639129) (lf 12416639129)) (node (lf 53332690018385) (lf 792710506137124876) (lf 53332690018385) (lf 53332690018385)) (lf 3375413)) (node (node (lf 32437539397651) (lf 1035930177333149754) (lf 32437539397651) (lf 32437539397651)) (node (lf 11953940559313576148996) (lf 1103475378200330276) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925227) (lf 93465468403754) (lf 1925227) (lf 1925227)) (lf 3457387)) (node (node (lf 15369281669) (lf 1080981566769725526) (lf 15369281669) (lf 15369281669)) (node (lf 58829979607107) (lf 1103490772168654896) (lf 58829979607107) (lf 58829979607107)) (lf 2056419) (lf 1053944577587494970))) (node (node (node (lf 2483134469) (lf 8633913990591875072044) (lf 2483134469) (lf 2483134469)) (node (lf 16174686381) (lf 1130485979237498892) (lf 16174686381) (lf 16174686381)) (node (lf 999917328870719638) (lf 7305577260705321746440) (lf 999917328870719638) (lf 999917328870719638)) (lf 3260685)) (node (node (lf 12013756563) (lf 837769594705231926) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 1130512368188047382) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369789635) (lf 1071938082557329428) (lf 15369789635) (lf 15369789635)) (lf 3506491)) (node (node (lf 15944730714125) (lf 9150566955237920948296) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834058006599) (lf 1130525563267301412) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941733) (lf 108858631192646) (lf 1941733) (lf 1941733)) (lf 3416479)) (node (node (lf 11208532105) (lf 8855464099248444571744) (lf 11208532105) (lf 11208532105)) (node (lf 14832672909) (lf 1130514569493037112) (lf 14832672909) (lf 14832672909)) (lf 8523800663) (lf 1053959970750283862))) (node (node (node (lf 581639) (lf 8486529189186280128556) (lf 581639) (lf 581639)) (node (lf 1482805) (lf 1103490769752735756) (lf 1482805) (lf 1482805)) (node (lf 12691900407449987481672) (lf 765686709349597192) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3162395)) (node (node (lf 117110136348821) (lf 1008906380545622070) (lf 117110136348821) (lf 117110136348821)) (node (lf 69823216705591) (lf 1130511268944838682) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099004218327990436) (lf 7453340372176197894166) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3244369)) (node (node (lf 1827007) (lf 8855401042256591503444) (lf 1827007) (lf 1827007)) (node (lf 1646665) (lf 1103496269055787046) (lf 1646665) (lf 1646665)) (lf 131957436268774) (lf 837755302798901276)) (node (node (lf 58827026571307) (lf 1053967665586847844) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449862223) (lf 138001460822078) (lf 7449862223) (lf 7449862223)) (lf 66527500640313) (lf 1080990364607578214))) (node (node (node (lf 9887580933094851559428) (lf 9150422829054728552500) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 34638307581975) (lf 137998641659924) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810645) (lf 6124994649384040972300) (lf 1810645) (lf 1810645)) (lf 3227943)) (node (node (lf 118209782161559) (lf 8043744288718243676218) (lf 118209782161559) (lf 118209782161559)) (node (lf 12617973936) (lf 138000520839200) (lf 12617973936) (lf 12617973936)) (node (lf 1071983720075411622) (lf 792723700276658212) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3318163)) (node (node (lf 11476983971) (lf 1117009264277127252) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 1103490771766001706) (lf 57729259970569) (lf 57729259970569)) (lf 132506990543024) (lf 954862087250280500)) (node (node (lf 26941055131685) (lf 1103464381204840456) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 1103503967784779846) (lf 6107619411) (lf 6107619411)) (lf 1941693) (lf 9150404801462079504412)))) (node (node (node (node (lf 1335429) (lf 1053928083168247836) (lf 1335429) (lf 1335429)) (node (lf 7449468971) (lf 1130514566271811592) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 1130534362313244752) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3285391)) (node (node (lf 3288604689) (lf 9150620987438333214772) (lf 3288604689) (lf 3288604689)) (node (lf 136901614297241) (lf 1130534358286712852) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332287299617) (lf 855760900920426508) (lf 53332287299617) (lf 53332287299617)) (lf 3506485)) (node (node (lf 10404224881745549475850) (lf 9150666026733141884986) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 125908377182403) (lf 1103483074781839396) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630361895557480490) (lf 8191246182614638837816) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3391859)) (node (node (lf 1368103) (lf 1008926171754922074) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 1103496269726875696) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1859763) (lf 1008916277895102536))) (node (node (node (lf 10000343173) (lf 8265096202707324796972) (lf 10000343173) (lf 10000343173)) (node (lf 3959857203) (lf 1130493675819008012) (lf 3959857203) (lf 3959857203)) (node (lf 9076798001593970114710) (lf 6051225685288554807304) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244303)) (node (node (lf 46732801187861) (lf 9150539923744552026166) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548475) (lf 1130525562327777302) (lf 1548475) (lf 1548475)) (node (lf 15504007331) (lf 693636811892932630) (lf 15504007331) (lf 15504007331)) (lf 3547567)) (node (node (lf 86322065875085) (lf 8855464086054305038408) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217785703672605851654) (lf 1130534359360454692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129856929895) (lf 981879282806915079)) (node (node (lf 12416589989) (lf 8855473106447699329120) (lf 12416589989) (lf 12416589989)) (node (lf 1062970472298791052) (lf 1130525564609478712) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 7986667575) (lf 1053962169773539418))) (node (node (node (lf 9740205138888510980100) (lf 8855473077860397006892) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1387139475112869908) (lf 1103496267310956556) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1558295504352788506) (lf 7674728314962298044424) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375389)) (node (node (lf 7822230220957885309074) (lf 8634112154473037873206) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1432213954964668462) (lf 137999044771866) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 61029942616135) (lf 828746997589868570) (lf 61029942616135) (lf 61029942616135)) (lf 3473749)) (node (node (lf 158336117121052) (lf 8412724220483030745172) (lf 158336117121052) (lf 158336117121052)) (node (lf 40136939708425) (lf 1103503965637296166) (lf 40136939708425) (lf 40136939708425)) (lf 1974385) (lf 1026906487148806172)) (node (node (lf 90068884478223274941366282) (lf 8855491124144743727206) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396644407632502259728) (lf 1130514570298343492) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 136905708437688) (lf 1117021360649863274))) (node (node (node (lf 94568470126724) (lf 9150485879449511854132) (lf 94568470126724) (lf 94568470126724)) (node (lf 9076653869361651925158) (lf 1130496974890811412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 6125012663782550487052) (lf 53332690034775) (lf 53332690034775)) (lf 3195179)) (node (node (lf 14429905047) (lf 8486484160886587736122) (lf 14429905047) (lf 14429905047)) (node (lf 5033746499) (lf 138001863180320) (lf 5033746499) (lf 5033746499)) (node (lf 62129454243941) (lf 8781478931584518651940) (lf 62129454243941) (lf 62129454243941)) (lf 3424613)) (node (node (lf 1351717) (lf 981902374967394390) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 1130517867088445482) (lf 57730333745161) (lf 57730333745161)) (lf 811059) (lf 1053941279052611636)) (node (node (lf 1351106279510458404) (lf 137997836353544) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14295916691) (lf 1103512763877933126) (lf 14295916691) (lf 14295916691)) (lf 8523735103) (lf 8633913981795782049820))))) (node (node (node (node (node (lf 286725) (lf 954848891365916700) (lf 286725) (lf 286725)) (node (lf 97318390243469) (lf 1103475376321282056) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 138002265997386) (lf 1744981) (lf 1744981)) (lf 1040497)) (node (node (lf 647179) (lf 9150548929844295155764) (lf 647179) (lf 647179)) (node (lf 1515577) (lf 1130507970007253012) (lf 1515577) (lf 1515577)) (node (lf 69825364418639) (lf 738667310608580620) (lf 69825364418639) (lf 69825364418639)) (lf 3522861)) (node (node (lf 101715094446217) (lf 1008908579568877626) (lf 101715094446217) (lf 101715094446217)) (node (lf 13624729795) (lf 16442392608) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755017) (lf 7305766428382346068006) (lf 66527500755017) (lf 66527500755017)) (lf 3408231)) (node (node (lf 15369281699) (lf 8855464093750886432854) (lf 15369281699) (lf 15369281699)) (node (lf 114362699792580) (lf 138000118644778) (lf 114362699792580) (lf 114362699792580)) (lf 2007267) (lf 1008906382290452534))) (node (node (node (lf 106663500726404) (lf 8412535047308448284716) (lf 106663500726404) (lf 106663500726404)) (node (lf 1369121227842879504) (lf 1103503963624030216) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 48934106488855) (lf 134705073422430) (lf 48934106488855) (lf 48934106488855)) (lf 3227913)) (node (node (lf 1812111379) (lf 1116991672091082804) (lf 1812111379) (lf 1812111379)) (node (lf 1515673) (lf 1130496975025029142) (lf 1515673) (lf 1515673)) (node (lf 15101296848) (lf 738671705165398036) (lf 15101296848) (lf 15101296848)) (lf 3227961)) (node (node (lf 12550643867) (lf 8855392028460266979400) (lf 12550643867) (lf 12550643867)) (node (lf 125907571875973) (lf 1103490771363348516) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175177963) (lf 891820484265033796) (lf 16175177963) (lf 16175177963)) (lf 3252619)) (node (node (lf 88859811120685952352403462) (lf 1035947769519194202) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027415749) (lf 138000521297968) (lf 14027415749) (lf 14027415749)) (lf 2007253) (lf 1008922874964869204))) (node (node (node (lf 13221601413) (lf 9150548925446248644652) (lf 13221601413) (lf 13221601413)) (node (lf 12148170915) (lf 1103478675124649996) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769431) (lf 7010456377123196321800) (lf 66526963769431) (lf 66526963769431)) (lf 3195157)) (node (node (lf 117108525670547) (lf 8265123229802647207990) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548461) (lf 1130493676758532122) (lf 1548461) (lf 1548461)) (node (lf 57731139018789) (lf 738672809240461334) (lf 57731139018789) (lf 57731139018789)) (lf 3260743)) (node (node (lf 8117414155484147122316) (lf 1035937873914544200) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127008023060679) (lf 1130507971215212582) (lf 127008023060679) (lf 127008023060679)) (lf 62129856897103) (lf 1080990361923141643)) (node (node (lf 101166882275492) (lf 9150666047623862812768) (lf 101166882275492) (lf 101166882275492)) (node (lf 6376005711) (lf 1130511271360757822) (lf 6376005711) (lf 6376005711)) (lf 16577781943) (lf 1053965468308422752))) (node (node (node (lf 109961364447364) (lf 1053936879261270060) (lf 109961364447364) (lf 109961364447364)) (node (lf 9002857885867424759956) (lf 134699570495500) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101305051) (lf 891787499989942280) (lf 15101305051) (lf 15101305051)) (lf 3277089)) (node (node (lf 47832446984211) (lf 1053942376819408950) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819341497) (lf 1130534358689366042) (lf 12819341497) (lf 12819341497)) (node (lf 108203214755541699262988326) (lf 828747000811290650) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3227993)) (node (node (lf 2617548835) (lf 8855464092651374805076) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 1130534359494672422) (lf 48933166964745) (lf 48933166964745)) (lf 7584161841) (lf 900814493675225132)) (node (node (lf 129205167022243) (lf 9150666053121420951658) (lf 129205167022243) (lf 129205167022243)) (node (lf 16174948553) (lf 134703328591940) (lf 16174948553) (lf 16174948553)) (lf 2056429) (lf 7379472334386467536924)))) (node (node (node (node (lf 155659) (lf 8486511165991677591580) (lf 155659) (lf 155659)) (node (lf 8707709976289488437388) (lf 1103483072902791176) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1531272257522515988) (lf 1130534361910591562) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 925793)) (node (node (lf 1140957193) (lf 9150593965840568942644) (lf 1140957193) (lf 1140957193)) (node (lf 12416639157) (lf 1130512368053829652) (lf 12416639157) (lf 12416639157)) (node (lf 15101321431) (lf 747674509863337996) (lf 15101321431) (lf 15101321431)) (lf 3260721)) (node (node (lf 101165338640520) (lf 8634112156672061128762) (lf 101165338640520) (lf 101165338640520)) (node (lf 15235375299) (lf 16845176864) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642313) (lf 792726998811541546) (lf 66528037642313) (lf 66528037642313)) (lf 3309929)) (node (node (lf 15369347237) (lf 9150621006130030886998) (lf 15369347237) (lf 15369347237)) (node (lf 114362699776136) (lf 1130507971886301232) (lf 114362699776136) (lf 114362699776136)) (lf 2023651) (lf 100065759707190))) (node (node (node (lf 2483101701) (lf 819749698637578284) (lf 2483101701) (lf 2483101701)) (node (lf 1369155862660481040) (lf 1103512759717183496) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 122609976631447) (lf 138004682096744) (lf 122609976631447) (lf 122609976631447)) (lf 3178765)) (node (node (lf 12013707411) (lf 8633913996089433210934) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814629402) (lf 1130507970141470742) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181492323) (lf 747678908983590932) (lf 7181492323) (lf 7181492323)) (lf 3391803)) (node (node (lf 1286173) (lf 8855401035659521736776) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 1103496268921569316) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175177957) (lf 107759119564868) (lf 16175177957) (lf 16175177957)) (lf 3539321)) (node (node (lf 126456052375714) (lf 1080983765792981082) (lf 126456052375714) (lf 126456052375714)) (node (lf 15906513093) (lf 1103489673193881656) (lf 15906513093) (lf 15906513093)) (lf 8121147479) (lf 1117009266021957716))) (node (node (node (lf 73735) (lf 8855446056262632734764) (lf 73735) (lf 73735)) (node (lf 12282388627) (lf 1130507969470382092) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 6272631650169745866760) (lf 66526426865737) (lf 66526426865737)) (lf 3277079)) (node (node (lf 99516071190661) (lf 8486511180285328752694) (lf 99516071190661) (lf 99516071190661)) (node (lf 12684992669) (lf 1130500273828397082) (lf 12684992669) (lf 12684992669)) (node (lf 1603338648727093284) (lf 747680008495218710) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3195211)) (node (node (lf 1826971) (lf 1117002667207360584) (lf 1826971) (lf 1826971)) (node (lf 1035945575462789314) (lf 1130512369261789222) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 132507192090855) (lf 136347898544139)) (node (node (lf 101166882259080) (lf 9150621013826612281444) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449731147) (lf 138001460691006) (lf 7449731147) (lf 7449731147)) (lf 8121032793) (lf 1080989265095950436))) (node (node (node (lf 614411) (lf 8633895980591412068404) (lf 614411) (lf 614411)) (node (lf 34638441930791) (lf 1130485979774369812) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101305045) (lf 6051198665889813790732) (lf 15101305045) (lf 15101305045)) (lf 3227941)) (node (node (lf 100615582834835) (lf 8412616119798322495546) (lf 100615582834835) (lf 100615582834835)) (node (lf 12752224440) (lf 137999849668640) (lf 12752224440) (lf 12752224440)) (node (lf 135805189808295) (lf 6789167521225479897124) (lf 135805189808295) (lf 135805189808295)) (lf 3473755)) (node (node (lf 11476967587) (lf 9150621005030519259220) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 1130507971483648042) (lf 44535120437257) (lf 44535120437257)) (lf 132507124990160) (lf 1053936881006100524)) (node (node (lf 1053944578930204834) (lf 1103458883646619656) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1728595) (lf 1103496271203270726) (lf 1728595) (lf 1728595)) (lf 2007261) (lf 774704906270769180)))) (node (node (node (node (lf 548899) (lf 1026906485403975708) (lf 548899) (lf 548899)) (node (lf 7449485359) (lf 1103490769484300296) (lf 7449485359) (lf 7449485359)) (node (lf 1098999269653364932) (lf 134704133898320) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3219847)) (node (node (lf 2214731785) (lf 9150611980239078457396) (lf 2214731785) (lf 2214731785)) (node (lf 16711622839) (lf 1130525562193559572) (lf 16711622839) (lf 16711622839)) (node (lf 53332690018337) (lf 792710507210866700) (lf 53332690018337) (lf 53332690018337)) (lf 3391797)) (node (node (lf 50029725442067) (lf 8855491099955487916090) (lf 50029725442067) (lf 50029725442067)) (node (lf 125907571876035) (lf 1130496975964553252) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076604459) (lf 96764003287088) (lf 61030076604459) (lf 61030076604459)) (lf 3285391)) (node (node (lf 125906229502117) (lf 1117010363788755030) (lf 125906229502117) (lf 125906229502117)) (node (lf 12175256455500754599946) (lf 1130512369932877872) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2056403) (lf 1080966175351767098))) (node (node (node (lf 2483200005) (lf 7822320301741961707564) (lf 2483200005) (lf 2483200005)) (node (lf 1974449) (lf 1130488178260787212) (lf 1974449) (lf 1974449)) (node (lf 1108007568553951382) (lf 666607517547266056) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293453)) (node (node (lf 14161240211) (lf 8265042165009354391606) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 1130514567211335702) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369789603) (lf 6125012669280108625942) (lf 15369789603) (lf 15369789603)) (lf 3244351)) (node (node (lf 18143888187405) (lf 9150593976835685220424) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630151028807) (lf 134701181108260) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676909) (lf 999907975907491910) (lf 15906676909) (lf 15906676909)) (lf 3359103)) (node (node (lf 12416589991) (lf 9150612004428334268512) (lf 12416589991) (lf 12416589991)) (node (lf 1062970472298791108) (lf 1103496270263746616) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 8523800631) (lf 1080981568514555990))) (node (node (node (lf 1122313) (lf 8634103141776224976940) (lf 1122313) (lf 1122313)) (node (lf 31339638579237) (lf 1130512367516958732) (lf 31339638579237) (lf 31339638579237)) (node (lf 1794139) (lf 765686710423339016) (lf 1794139) (lf 1794139)) (lf 3195163)) (node (node (lf 117110136283269) (lf 8634103147273783115830) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823216705583) (lf 1130512368456482842) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074083391570215076) (lf 855766399552307222) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342673)) (node (node (lf 122058542629014) (lf 9150548947436481200212) (lf 122058542629014) (lf 122058542629014)) (node (lf 44535120453701) (lf 1130517866820010022) (lf 44535120453701) (lf 44535120453701)) (lf 16108085482) (lf 900805697582202908)) (node (node (lf 58827831877675) (lf 9150666049822886068324) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 1130534361105285182) (lf 1712209) (lf 1712209)) (lf 13872496543862660726840) (lf 1117019161626607718))) (node (node (node (lf 9887652990688889487364) (lf 837768495193604148) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93696104730989123407855654) (lf 1103472078591655956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832803997) (lf 6789077436038792790028) (lf 14832803997) (lf 14832803997)) (lf 3260711)) (node (node (lf 12282159251) (lf 8265105217603160948794) (lf 12282159251) (lf 12282159251)) (node (lf 1597507) (lf 138001057775648) (lf 1597507) (lf 1597507)) (node (lf 1108012517094375590) (lf 792723701350400036) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3514795)) (node (node (lf 12013887651) (lf 8412697199984778100822) (lf 12013887651) (lf 12013887651)) (node (lf 57730333810761) (lf 1130512369530224682) (lf 57730333810761) (lf 57730333810761)) (lf 974947) (lf 963869286505037876)) (node (node (lf 26941055131661) (lf 1130485978969063432) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430150867) (lf 1130525565549002822) (lf 14430150867) (lf 14430150867)) (lf 1810621) (lf 819740902544556060)))) (node (node (node (node (lf 1597573) (lf 9150666010240467468316) (lf 1597573) (lf 1597573)) (node (lf 4228243495) (lf 1103496267042521096) (lf 4228243495) (lf 4228243495)) (node (lf 1098999269653250196) (lf 134705073340504) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3293443)) (node (node (lf 5436088337) (lf 9150639001836842729524) (lf 5436088337) (lf 5436088337)) (node (lf 1515701) (lf 1130488178931875862) (lf 1515701) (lf 1515701)) (node (lf 123709958095056) (lf 76972793987084) (lf 123709958095056) (lf 123709958095056)) (lf 3522869)) (node (node (lf 10404368996933625331722) (lf 1080966173606936634) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 14295834821) (lf 1130504672546062372) (lf 14295834821) (lf 14295834821)) (node (lf 131407411765419) (lf 101162049798200) (lf 131407411765419) (lf 131407411765419)) (lf 3424627)) (node (node (lf 10846928735012479320070) (lf 8634103167064992415834) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698504387) (lf 1130517867491098672) (lf 14698504387) (lf 14698504387)) (lf 1728691) (lf 1080973871933161544))) (node (node (node (lf 11074084997) (lf 9150539918246993887276) (lf 11074084997) (lf 11074084997)) (node (lf 3959873587) (lf 1103473177566429196) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 6125012661583527231496) (lf 53332287348821) (lf 53332287348821)) (lf 3260687)) (node (node (lf 46732801122309) (lf 954863185017077814) (lf 46732801122309) (lf 46732801122309)) (node (lf 12685107381) (lf 134700241584150) (lf 12685107381) (lf 12685107381)) (node (lf 15772442819) (lf 693636812966674454) (lf 15772442819) (lf 15772442819)) (lf 3195205)) (node (node (lf 846763051944411276) (lf 9150611991234194735176) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217821732469624815622) (lf 1130496976098770982) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 69826572574827) (lf 100064014286859)) (node (node (lf 11879620745) (lf 9150621011627589025888) (lf 11879620745) (lf 11879620745)) (node (lf 1062970471896088716) (lf 134702523285560) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 16712130791) (lf 1080983767537811546))) (node (node (node (lf 1188989884648439812) (lf 9150620983040286703660) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1387137825643986964) (lf 1130517865075179532) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9224371956933029675210) (lf 882780299661443080) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490077)) (node (node (lf 7822230218758660702340) (lf 8855473083357955145782) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11732696719070832541742) (lf 1103503964831989786) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 61029942616103) (lf 7305658335394219212826) (lf 61029942616103) (lf 61029942616103)) (lf 3490133)) (node (node (lf 1297089471455658000) (lf 8486511196778003169364) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 48933703852103) (lf 1130525563401519142) (lf 48933703852103) (lf 48933703852103)) (lf 62129856913457) (lf 1053928084913078300)) (node (node (lf 90068884532267570048622602) (lf 9150639029324633423974) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396716465226540187664) (lf 1103496271069052996) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 16712106168) (lf 128653062029418))) (node (node (node (lf 139275) (lf 900818889976905780) (lf 139275) (lf 139275)) (node (lf 9076653869361651925142) (lf 1103478675661520916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701915) (lf 6789095450437302304780) (lf 69825498701915) (lf 69825498701915)) (lf 3244331)) (node (node (lf 963870386017198226) (lf 8634058113476532584506) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 13356277955) (lf 138001997414432) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 891802893152731172) (lf 66527500755045) (lf 66527500755045)) (lf 3457381)) (node (node (lf 55528894341157) (lf 8412724221582542372950) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455614661) (lf 134701583630378) (lf 114912455614661) (lf 114912455614661)) (lf 679987) (lf 1080962876816883764)) (node (node (lf 1351104630041640972) (lf 1103472077786349576) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698602707) (lf 1130534361642156102) (lf 14698602707) (lf 14698602707)) (lf 8523604031) (lf 9150422815860589019164))))))
set_option maxRecDepth 524288 in
private def p26559 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35ac56c4dd580b200140744dcd9b9a0232471c6310e661a2a415c5e50bc222c441581d711c5003600681b3109537466e8808c9ba71c9c3264dd18c9a373e393863c9b9b19041158dcb8c421a426e4c0090679002e10b85e30bc2089c6d086890016014402a8613154e2ad433d8d6b03ba371e28b8ab69b8b01ac0368aca9b87028404c8a209b7f1cc4325400d8bd6179c39e82090caa05540a8814d1b5e01b410e800d16362a8c5638aeb166a02741ea8d51133f04bc098807d008629e2006c6550e7a36bc10e806d029a05440aa85eb0bce08242f185e10b2a16140068af5159e2aac5d183d51066283401d807d025e354404f8b9f07520ec45cd84d71726145c22c899f098e2e9a6a8c0511aa120ce028802f012e020602c808d1066188a006c6550e7a00346d78169043a01b40a6815102aa17ac2f382090bc617842ca858d03ea02044258279035e089c27886891ad6184c33d81dd0a2e2adc0288dbc909717ac17a408181020274050884b160a0ea45804daf829a05440aa8b6b15962a9c5c18af1042e01ac02883d5013a023431c86130d12085c116855f170d212e10e806d0bc617841e785171096077433e86170c76023404e8ac508b22c2a006c14d004a00742f585e70e7a082432a85e30bc206ac03e815502a204bc1d282f5037615c40068daf15562a8c54f8ab7157a07d428b8459109536be2f080511b7a145c6d7886710c6151442d4daf8a2e0f3c2f185e11b5e07d45638b35167211642af89a89b5f2bd45678a0d1746025c6d7400d801a2a9a592cb2514020d745944dbd843a01b45cd8b2d160230240fa809d07aa3682006caf116d62b2c5c18b79013a085c03580a907aa1164006473d8bca17846df46558bd6179c2f285e10e7a19546db8dbd1b8308246dfc17503e136f6118873c9b7705a403683b107522fac607803905f600626dcc4db068536de39e8db704622eaa6dbcb670e7a07cc0a68ae700d636dc6da809d162136de6cc8155185536d610980531b41195632a873d040a2e2c0368207175608440aa8c2b1b32054456180511622027404686390c261a246d9c1f3044d1956536873d1b622c4404880690bd6179c32a8b8b041a05540a8814d18562b0c573813300a236641ed808d043206c45b3465594da1cf46d88b11012201a40f985e50bc6178410081f1167a009401a814d15ce04cc039862f0c2619540aa8151074a30ac5618c0f0152116408f4db18bd6179c2f285e10416083c368c16f03e1196e39886c08c3b0f1402a808d0c7218f4309861b0da61b141ee847d0675003608f86570cb6185c30e863b0da2023400683968e7b1cf46d38b8b00da2c440aa8151029a30ac5618ae71b3236740548daf0122027c5368c1d07520ec46078beb08b20bec08f83970cb61c5c3684daf8152014403685e50bc617841ed808d03a6075448d811d11fe195423f86130cc2056a1edc0a900a20f6a6d6c6130c4601626a8c0a9011a0f6e31c863b0c7a184c30b861b0cc2195c326815b023e11f40754337813a014c0ac86610cca199c309861b0c3a18e433886270d1e02340d0806100b208b426d833707b600c45ff8c1d1aa22faa6d5c64f0e2e19da424c0e900b2210e32587310c451fae33187e98e66191a39ec7e90bc61cf46d38b8b0bc2165c2c6815502a205346158ac315ce02a43f58c0f1ad62ffc21e842910851fa63f488489b531ce438d48498bc617842cb858d02aa05440a68c2b15862b9c22c8c0f1ad62ffc21e84291091369e2f285e103d92116328816b033e188433c47e98bd617a42f185e10b2e16340aa8151029a30ac5738b11090611fc22c8d9d181e35ac21e87e9108a05141d484a29b4b19e404686210c81368e0b5819e9b43089c0468d9f8d1220ce39886388fd72b9c5888d9d1b3201ac2f585e90bca178c2f08459109620cc0ec87eb023e051432b865b0c2e187431d86d1072e023417d809f17d60ec460e4d9d825e04c40998a9d14da366e021807c9b33178c2f083d1079a365e5ff8d6b181d3656436860710d1364e0c98d689b2317842ad4d8f8ab615c26c6c5a7063e11d420b4d839b061ab26c5c0f505011a5e39a86968bbb16a42ee4d898b720ce421545dd8486099a14bc5c30b460a5c2ee4d8782e2009a350c7390d4136162d383f708ee033420c4d838e721a526c0c3f3081d1c7e38f85809aff168c2ed4d7d855210ea6bdc45b055e35e637886f70d691bae39c86ea9aef168c2ec4d7588561b64371c7390dc50ae62f282b7057209440f546998e5a1a626a2c5950b0e35126b9c2c90bf135c62d284d10be6105a6b7c4411adb0fc420642bb857605bc0f54d6b860e0e926b4c5a9053e0b141324d679ace31a41b08c649acf3574635836518c500060038001042606846b2c2291ac719c46b0c7310d110aee2f282ba9abf0b1c2fc4d5d86ee0d7c6334d5b869a17141a54d598d8e1c5c3274173857e0914132417182e205cc2d04d578bc20e926aac0ab01b5177e23883c08877168c2ef44358876164421a4d53943a11645144d5186fe353e17f834c9a9b0e0c1a64d4b870a019a217c42f0219352623c82cf0bf1351e2cb85891a8b0b246a1c4790bf135060ba81e88df71cd437d4d3f88e217e239bc7390e6d258669f89610886260269fc447089a255269ec3fb07fa009a2a0c5410a86023269dc175035d) (q (ReplayFast.packedGroup 6 0x55454f8ae1158a025c074864b0c9e1cc438b86230c7e02341e883cd078e37b456c4e2185260a7c4374e1f847e0b541574e1d8c8e1ccc3124e1b9596145c56c4d539aa627e26b2cd651bed38660a882809c2316542c685e109ee156a6fbc225109535966d382250bce17846b2800d02a205340aa855b0aae37142ae857507ae37dc0dd84ed1c1a08bc34687270c4e386455389f7157a08440278e111b9938667068e1580a2385c1088dcd1c222fdc5148e151851385e0288a09170e2ddc70ac36900c138461e883cd143237b45f64df78bc616542c685e1154a2cfc5778b5f09ee0144108809d1ad637341e68b528ac30f441e6856094e337dc5388a33026228da538c137026629c26fbca75158a04d451c4d65854e3854708819d1b4e16542c685e11aca024c050809d0ab628e45828df709ed38567088da71c1a3596109819d00a616542c685e102aa156c2ab855d029a13dc6e283331aca37346da83cd1705359610980530bc2156c2ab84db0aba35943104e11844a0032702c0e9015202945384ded9c26370e01580589b6b178c2f08b791ad62dda4c6ce13122300ac03a48618e4e19d23a3c6650c371c9c313461780a6383a309c06b122115865a98d6b169d01fe0548910801b002c32a85e30bc216542c6807f02a2186c0068b53154a38146b584fb169e36d459f806d07a6014410b85e70ae22d8c2af84dd0c2e3732044c6890459003642585610c36195403f800b0bce16542c682a7001a15c42798089181a157c26f87d48113070402982170bc617846b5898d1c06184c4308db1075202244f187470a9637325eec7390d59184e2f085e31ad6380c6da898d042e184c2af8ded03ae2e1a309c9e30e8e185c2a58e15141100362b0861b00fe002c32a85eb0bce16542c6857109e600345968b391b6a157c26f8209162e185c430400d8b2a16142f384d303920a9c2f58bdd0c2636d4104800d0abe14f45c381f510c1003600681f503f62ddc5228b8709c6273426383ab16e536d62f285e30bc236d2309c16700a6085c7048c0d1b8606842af86710c261a24114809d16012f762f185e11ad630346e1855f09be00344e68db1098e00ec5ee838100cd370e0f981f51b4e2de24c6c0990126370c1d489f09223053456445618c3605442f285e30bc215844888ab71b6a2a9a488c5610c36054403f800b0caa17942f185e10b2a16344888d6b09f6263459f8db583e200941d249dd84e623724c6c5e10bc635ac2f285970b1a05541d2843d004a07c45bb8b8309c610a44c649118bca17845bc8b5303da07cc580814d013a2b6403581551b6a0f54604456180da186c03f800b0caa179c2f185e10b2a16342b884f313ba38444888c0d013a15846b583d317f5384e2f185e11ad6295c1d48bf093bb178c2f08b5316c635ac2af8b4f09ba2772706c09d013227f230dc07f00161954706861b0a2e384c04e89109c27195470683cf00de158403f49118bce17842ca858d0ae213cc7088b0e8ac3014c10b808d0c72184c34485610459186e4258e0d00a619541e7806f00fe085c4888da71c26023431e861b0cea385450481c1170e2c5c26f816703413856029808d0c7a186c33a86390c26188c02c8007170e137c0d04e139b4e027457849119b6207cc7068655079e01bc03f800b0bce16542c6814d1b6a0274562857109e62c3c2af84df00f62442708c55f09be2772707c02d00b138360058aef0caa002c03f8151154a01441e7806f042e027404686390c261a245b18e0b8abe08b2704cb5309c62fb2703c7330c613816050809316ae0ea45204e0389c6137c5fd4e018bc617845648ad909c635ac56b4dff969e13745b14dfd8c7202326fdc4cb1b5316046d486f88bf717ec4d54df9808a01f2339c06d00a605ac31081dd0ce61ccc33e4df780760e0c0334dcf9b9e19d230bc5e50bc2185c4ee48618bc2216c430853f001937d6099808d00ea37ce31c87310c5d37c604981fb045137be01d807c9bdb17942f089150a7e243a488c5e50bc6269448881191031051e2f585e9028e019c0808142828f17ac2f4803b007a051a6f5c3cf07a62fb26f4c08d0c7218f4309861b0c461b146e4cdc900b9379e046833d0c7a379639386c49bc72e1c5c085d516d937860298055169d36f60b281f08c4305ac0d0407f82a201fa30bc1d7122101fe5558de100fe36f432a8daf00162d0c11085950b1a05540a68ba3159e2bd4054809f012e2e7c506884b038213cc5d384df00a62c6c0b381a10ce619e430b86210c2a1b246f182f7003200e41d88b929bc7178c2f083a51a9a2e6c5cb834385fa10a41a14de18caa36bc0058b430442014c2f285e1029a2b3c035808d0c7a186c33a8ba709be06840b2816b03e22daa6efc4e3067936f632a8daf00162d0c11080531b6229246d38b6b1b7a05ac11080530c7a186c33a81a109be2e9a6dec069011a024457a4daf8bc617841e783d3173635ac5cb485d8a2e0bf422c839c8113158c2af8c18801b178442e808910c5002e32a8daf001a002a044c54910d5002e2f582f5043a01b46d88da7036606ec0aa8151011236f40058a39146a28f441989f09b7b2bd458d8a0d10662aaa005c06d03ee024c00540898bc6178404483cf07aa0f4c6de8ddd9ad62fda6d7c00d1b62369c6d786549bb719340744dd9815205345654dd795ae) (ReplayFast.packedGroup 6 0x235e3a38158919718144ec415d8b2a16342f0815c91430aac08e486f809e023c4374873805600b453c8a330f2a2a02437c07300b6219e30d863290cb02a407448638c1a24e242dc3f508fa116a42bc47d137120ae2f585e90bc6179400d8049008a0524096482987623052357c7350d5d1f7e027809702b203a46e986648f2b081c6fc46818c0a228230fc68100321bd430f478b905627aa3bec5eb02060bba3b7c56d0aad1b6e569814b155d1ab639a86da8d4b08f412e467b847a0aba339c3a51795191e0f88b6e890b19ec6b08226806f00dc0da82b085530a4c1764037836a00dc0a68acf05520034564821300a6178c2f08155158a3844570809d1ad62b6403783cd1b410aa66b285eb0bce1cf46fb81b3041106d601b81b5029a00dc15481b50bc208c4174823702a2369c4318acb090a1dbc243c1b9021d12162f08ac9043219cc26d85450aa636da154c5e10462219a0dac23105522b4c0da85850b3216542c685e70bc2219c16a8829046e0a4c431827d036206b457284d310b613f442b42a9836a16642c685e1029638a40db8285055208c443382d510510aa67148bd50bc216542c281bd0bce134c11882a9046e218c42b850910c906d62f085e5046220d20aec55709e500de243814d090e06d401b815d090a054432344858bd616142cc85950bce17842f281b1158e0994269848510e5191e54f8ad10b3216342f085e515920a0413988ae82bb17842f2815c890f06d401b8e290b0a16542f385e10bca06f4269890905520a7c11b891910e638ac48b448582fe2422158c5eb05e106d601b81b48383179c1f48572836b17842f2884b02bb0a9c3ca4037856205342f0815d0382239c15880370b3216340da8e1883a7182c4f441b58bd616142cc85950bce178442581b11c5a2b1a0aec1f30562369c56581d31b8a07040da81f503f22b3c51b8ac502a22a7c028815d0dea19e46d18ac9037227e404b802f10660164311873102aa192c570848701d905765628a9f00a219443348e05008601f4097860902b906d60f982b11b4e2b2c0e980371b8a07045638151153e178c2cc858d0bc205545708ac5036a232c14081ad0362364400641b580a2120c24280ed0c9e1c5c31f8677011a368c04b8ac9036a27e201bc2b103e6369c0e080370d5a1ce434a85e30bc20a1c1538151029a05545628a9f1596371457081d30d4a27e43ef878b0f7a0a44242877d1066191611e825a856307043228647171e0ac40de8e3316410ac632281c115a607cc6d382b116dd191e0e0864515a6052c557805103e6369c5b781d30c8e2d1c6d186790dea19440fb8a4f1c462a1c05280e88c8f07cc6d38b6f029617ac2cc858d13aa09fc17685eb0b0a16642ca85e70bc206c4590826509a621bc0bf88d68383191401b86ad0e721a540f9823f0c8e05346d38b6f03a607045a38e2913ab06cc0db8b2103ea2e3a0e0c14d03e6369c5b7806d02962abc1398bad038207d40fc8b8f0386284c0a78bd115f220cc1e683d1078e384c5e5461797960f3c5eb41c1975a07cc2f085e51642096c0e081bd14262e3c30b8a4f03ee2dbc351c16f03dd185e04c8e2502962abc7118a87014a185c70e8e268c8f08fc32280370d621cb435186ad0e721a540f985e115a6369c5658dc502a2074c54f86470b6e27541398ad1054e0a7c1748acf03ea096c3be49d595a62b140aa8ae102a22a7c2f585e1159209dc14382f5046e06c40dc8557158e27e432a83d51065191e2f58e2f02fa191c143827305ea06c456446478bc22b4412d829f11411916323864505aa178416881f30b3217946f68d69114207b42c285950bce17844ea8b168c8b0b442f582ef0526178432288e6806f178401b82d10c8e0acc11f823d1c4238a2472c1ed1595191e16881d30c8e38c471a88e50d4a06cc0de89f915922b94567804f0132368c0fb86790ce228dc37a87310c561a24116856915b60ec456a8e3786ea00c402e48e59c6a16142cc858d0bc22b4471c81b104fa176c5728e3711c938e62f582ec9c6f175456e4e35958e38a4719c5850b2a179c2f084d30526235c0bf8e209c5b09947164e318c8e0b442f582d51c5e271416885eb05da2b440d8826f159138be2c285990b2a179c2f08ac71ad238b645089d582fe134c4ea464785a217ac2c285990b2a179c2f0864705aa37b46b488a11c520aa44f582f1046e27a426989d51c5705fc2848b389c5317ac1774ded8bc217ac2c2858d1bda0bb411b89e90bb6182c4f54ded8bd627160de82f0905718344e2464785a2191a158c14b056207cc2f585990b1a20aa323c14b056207cc2f585990b1a191c415c27f05da08dc303882a8c8f052c15885e105261916154860511c90ac62cc858d0bc2239c120c29304fd00de15782b1048208fc11e81d30c8e00dc0a689f90c8a1a960e181c1159e07d4563464595a2054454f805101d2192c39886a5051500de0f98ad3142637b4527814b155e388c543805101d2192c32787310e2e191433b8e271b4600dc5a381b5164137b60fc81f7164206fc5c746479bda2b4c57c80971c4a013c0f980590c46189439887330ce2191c6d18b471c4e293c0fc81f7164206c45c74e278bc617947118a87018204bc096801b00f9388e2f185e51c4538962f185e5005600b45278a871c4702b409e812c9bdb013c036814d02a2))) (q (q (ReplayFast.packedGroup 6 0x1cc436086111bee30246b583a517ee009417b8301035e00645f284db01ce0d7419f4df78bc20f2c1e78bf71856378e276855a9b73145c60440878022053402785e30bc2179404389d5168e2bbc2b08bb317822cfc6d381f103e60084012812d074a04bc5a9806f1b221ccc3188073148228cc5a182151b4136463318158978300445d98561029a2d1c4ea804f00da086c0404bb3805600b45208e2314f5176e0278e368ac3178c2f08560810f178c2f085e50e7a176c04383cd07aa0f1c1e88d991b6a156c2ab84ed17da2fec5f883a51c260e9c2b6802300562f6c5cb812d06ea07dc097886e8bb705340278bb30d821cc431185db005e2f046c88af89783176c0178bb30d821cc4311873d009e2f045788d91812e01626b0c22317152f065d986c50e4e18f416e804f00ae01b410d8db9011a025c70681b715e920ae28b876f1621176e5d986c50e4e18f40a6804f0bb60a1c0d98e0f16422bac036821b1ac1176e5d986c50e4e18f439e82dd029a2f042ed806d1b722c822edc14d05ba1cf45e08bb30d8e1c5c32786c50e4e18f436087310c4618bc1368113006e053c02b85e70bc205b40d781b10bb620ac03785171baa155c276855d0aea0f5c6dc8af91b222e3c04b81d51c2936e6027827104362bdc6b0c09701192f065b7827116d9176e16e8113006e053c0a585e30b2a16342f385e10bca165c6b583a5087a13c40118557025a15d42ed812f075210a452b8069011e2442415cbcb04e22ed22edc5e70aea16142c685db105617ac2f485e30b2a17842f283a507520e9c011820b09a204b40cd814901961ee43c8876b03ae378a5d9c26d05ba053402785e30bc235846dc82711bee2c940b681b3035e2ed426d8d6b074a2f045d982f706d20cf2592c04f00ae178c2f08b2d1ad60e9459482f7060210a4592833a9c1f1cf45b681b3162d37de16e804f029a09b46b08db90e7a178c2f08e0f16f236d41d28429170e0bdc6fb4db98bc617845e58d6b074a2f2401282f7085236e40d74e0f80da358416e804f0bc6178410d8833160235ac1d28b0f15fe0bdc2148df786d20cea6b0c73d05ba044c01b814d00de358428b8b6f15e209c41118b6d036637264198b169ac309b416e814d009e35846e484db068637542768bc9165209c40d98bb29bab2f5c59e827103662f126e4c5e1035e156c0b68b3c9ac301bc39e82dd029a17846e4855b00de1cf402784db068613b45e48aff1ac22dda6e4cbd716222e2c6b0c21b10650b760088113006e053c0a6814b009e2a945508aaf157a1cf404b8ded154e01b410d808d0c7218f439887270c461b1416e826d1b922adc28b8d611585372602785e30bc235ac1d28ab5004a0bdc18081af1562136c6dec35d06790b760a5814f157a37b40a68aaf00222a9439e8aa704362a8404b804f00da023431f87170d7218f439386c50c721cc43118d6105ba2b0a6b0c04f0bc2156c27684db156a2b041b48dc8810b12641f04011829e05340a5804f010a00445508aaf157a025c10f8ded1ac237dc046863d0e4e19d42f085e51b46067c6de8aa69ac30534158401180ae00446b08dab812e383457a4d61810a383c466c21f034923062f085e51b46067c45bcdbd15e1069602785410dea19e40cf8013000e2122008c085029e013c2f085e51c1e087c0d280110a821bd433c8da3033e19466de8b828a83013c31586511ba90696707821f010a013c04b808f1472388c5198a7515e202946d18dab01d10046707821f010a013c2f085410e2e18fc33b819f034a00446b0473f87aa36622a0ce0f043e02140a5814d0b3216340ce8285022600dc02785e1119a387445b873f118208cc2ab88eb162214f42a08dcf9b9e0692460c5e5116a369c41781d715e122de042814b029a16642c6819d050a053c2f485950bc21804241847f1622156c2ab856d161e13dc58284a306f623041a388b6919b199c3278e0f010a052c0a685990b1a067414285e30bc223343008db7046e155c5884e0f810a052c0a685990b1a0674142814f009e178c2f28e2515f22f4404b80590c46189c31487310e4e1c5c32586651c3a03a407688cd014612047074e21960235ac57f4e1d8cce193c02785e30bca03a407680a308fa383e096812f02b50b7630082dc9c0b2bc44738aea9b6f013c2f185e501d205640518db6810b02140a685eb05e2052c7028a350056053c55e8ded029a2abc10f8aa1012e013c6fb80809b5b36b431c4e058296053c55e8ded029a2abc10f8aa1012e013c6fb808d0c721cc43118e231c1e29ba6fbc06d00d22a9c6f9ca33146937b62f185e1079a0f4455b8d6b156902160a6804f0bc617842f282751c4a2be404b80590c46189439887330c72192c3188d91010a084c10c8b8f16de369c51981f103e6293c01080731b6f04bc0964d91829a2be404b814f17a2013c2f185e11b222a1c05280eb08522f246b58bcb00de0f340464d91829a2be404b814f17a2013c2f185e51c4602b4527812d00d204bc04683cd078e0f444c68bca96372e3c13a8aaa8da317842f28b1b0da22daa6b0c08d09b60f542ad8d9895032a0457348e782de239a540c2ab171529e61d28b9a949b190c1a086cb8d761b2a519c5e10bca080c0f649d99be602324eac09715dd245e05380a51592052c5524909825e04cc3ca8a4c91cf17842f2820103dd) (ReplayFast.packedGroup 6 0x4bc1ec864b0c9e1cc438b86230d1218fc33b80590052000c003802b00621a445d184990c691a462f08213044e08b404681a103e615742a3807d0aae29b231aca4917260ec45cf43d9812e05640b085eb010e0bd40aa8011009e239403580a9026618d4075868d0d220f6c39386f517462994313864104260164030808d00620f644148be491cb2b8424b8adc8fbf17942f5808705ea025c008804f0bc20b5c31186270e621c9c32586650d1a05840ac8635159e084c11381f303ea239231ac12f02aa02a4098813301d60f6c5d18a65152e084c113861183e6366a1edc5e308fa120415387c0810f021c1398155012e004402782e915a22ef405483db163e0b5c31187310c9603ac2128bba87b70044568806b012e013c473890916da05641ed82190cce023438b83c7079a0f4431a898d17690b5e02781a4837b025c008804f037a184416b891115a62e3c05488650fbe192c09781330e622124527862300b61e540178b20922306f43088097119918460de80e50022055c04b804f15922d1c05488650c221f7c3268a41025e04c43938a7b0d6e366c4ea8b3f04360b6615582d8837b03940088157012e013c0de8ac9168e01ac054861114822444097813114f6366c0f989d5167e086c15582b10f2a2c4c017816916b6076c33f867d0e4e1ccc313864d0cc6016c075844502c127560f9804f146608145a18b13042a00bc1138059122f186c34649118c2229040088ac9012e013c2f085e502b20cd433382d305561c5c59f868f03da28cc0f98227168518460088ac900d6025c02785e10bca04cc0ac83350cce0aac38b8b3f0c6a07b40f9802b00e50cd6054806b0a8204720dec011012e013c2f585e904e609d45698bad0c8e01ac0548611025e05140ac82f10cca199c51987270e2e2dbc30c86270c9a18fc10c80eb011a10840de805b00320d5419a82f706962f220dec02f037a2c82308c01104ea2b4c0358647012e039402788490c222f344378029005600bc0188a4f16422f1c03e879503e60eac58d8bcb04260f0c6d0486f80222b4c05480e502ae025c02785e90bc6016c31187310c9603ac21084a709211846424801115a602a403580e502ae025c02785e30bc2244402d86230e621844325801901d60bdc21083a509222f2c249886e922300ac0188a4f07622f1a437c01115a601ac04b804f00b6188c31387310e4e1844332801902b60bec4378bc68c8f17842f2816502d6191a424c35512222f344248bc706e62f3a488c379179d21260088ad3015201ac04b804f109203ac32587310c5e21bc1d88911149d21be09983b1149d21262108bcf084e2f24415c2ff06951d0604b8631809e01822a0c5e30cb2195c39387330c9a198c07582dd82b60756210849309210696017805881cf00ac16e4087812e004416b8087159e069456388e701ce2b2a0d2c0970022013c2f08167034a150411086f515ce19e4318408785ae021c04b804f10ca192c398862303aa370c52442d7812e084c0d241d5809e219432787170cee192c3988623012e17840ea81a500b20884003802f05ae18c60d182df89b6156a16ec13300e50b5e5c588e71679075604b80e784320692051c55b1755021e027808710ca192c39886230c9e1c5c33b8097009e17840d28059042608641108007005e1b440d18a3309b6156c5c54087812e00440d2821304322b3c5198aca8023178c2f085e5029e004416e808701462d7c5778bc1167e369c0f881f30042009409683a5025e2d4c0378bb313aa05643ef8667122e1c5c53d86351c4601cc52040a385ba053c0a6814b0bd6178439e80e703aa028c1ea83c707a236642ad855709da2fc42b682f083ab17a42f1858d0bc2165c036806900de2bc45228b791b6a35ac1d48429087a128c5be84990e81028e073873d010e0b740a7814d0296013c0518b6f15e2025c16b808d0c7a075439380051bb50b5e39e8af10bd216342f085e50b2e088c10a8b8b16d6156c2ab856d09da128c5be843d16ee1264214898505ae23da0eac73d15e2025c0278dac81470b7c04382dd029a013c05180051c4a03a410d8dd081470b7c04382dd009e178c2f281d5025a028c42442df80ae025c706808f10562bd20eac05703aa36ac0a681d514ea04bc073808705ba044c01b804f011a18e431e863f10de1cc439387170c62198432686b903ee075c0768af5171e056c24082de94eb086c1088b8e83ab039c16e8113006e053c0a6814b009e17a42c685e10bca165c0ea882b10de023410d821d03b22be45eb855b0aae15b427684a3179a10f45e48499085223da437c08705ba013c31c863d0e621c9c330864d01d202946db8a391c4629d2415c113006e178404b809b160a28e41d4882b160107560978113006e013c047863103aa0202318c08f01ce021c16e814d009e01cc43786330c620d5439387330c9a18ec076808d084210a410d821d17922f5c19fc4ed06a1039e39e808705ba053c0a6804f17a22c2c5c1809700da086c073808d0c7218f439887270cc219346db40e78e7a053c5c1806d0bc617842f28df7181235ac1d28bf700460c041e283d3025a2f9460a8c2b025e00c41ae83a90aae29942b6886f03ee2e8a043c2dd0022053c0a6804f0bc61784136808716be2f44585873d04e2025c5c18bbd00da086c0d98b35005e05a441980590c46)) (q (ReplayFast.packedGroup 6 0x20456280970c961c740f8802502ca0e94368806f15b11c766e28acb02d61b42325c5e30bc20f341e88dd68103000c2f080e70ab6136c2ab804f0bc601ac040864b0ce21b441e683d11c4119c604c809b15ea15b4582464b8bc217940b2816b0c95020603580030bc2039c2ad84db0aae013c2f185950b1a179404b84f7066635ac3388165000e05ac0f88db5079a0202338c55d0da206841e383cd0ce2300c398856d0d1208b45cd46919b3e08b2001c5e101ce155c00181510bca1a4410f821304322dbc2fd8b8e8d2317840738557000605442f28b470436085459f8b430bf708cc0f640e78006054407382d785ae08841118b4685af2d9c10f8bd681cf1a440018151037a004402785e10bca039c5b38ae716222f5c6158d9900d6023431c87310c4617ec5c581f102de0b5c59e461d846e0bc22fdc01115ce01ac0278d99011a18ec399867d0cae178c2f082ab02d6076c0f98d9d023a048400a800508b2303c6b583a517fe0c046fa8beb14da0d741d4861d1839039e348800302a206f400885e30bc2039c5af8bd115c217ec5c182ab0e3a0f3c1e987359bba302238ec5fb170605ac0088ae100d6013c2f185e1011a18ec31e87330e4e19f436281e10a2e30246b583a517ee0bdc18084e30c2736f45f245fb80222b84035804f0bc617842f281f1004a05940b783a5166a302401783cf0da2023426d84e30c722fdc39885fa81cf000c0a885eb05e20f543488011009e178c2f080e7006e2b243098dc51596386c04685171ad60e9431e8e0115ae0bdc180872715aa1b146de46138022013c2f085e503e228cc0128165146e01a4015808d0da218e426d84e30e622b5c2fdc6230c25039e1ea8691009e01ac04686390e62188c2fd80e705ae3812073c3d50d22013c035808d0c7a1c9c36285fb0e3a18fc38b86f30c721cc4311862f000605442f085e51052180439a845916f207b451981f301ce296a414c06b0bc217945b781ed146607cc0738a4e8e6b1a4424484970e6a2e023efc4f306a11cd600885eb0bd2178c51988e7028a203409982d714791c7602785e30bc217941c883a5004a0bdc18081f116e62cfc39a8db48bf70f54348804f00d6023431f87170d7218f439386750d8a18e4398862f000605442f185e10bf635ac1d282f70e3a0c041eb83a90fbe22dc4148a570266263245bc06b16962904018813300e920a602784e30c411f7e0278aef15fe2bf439ac4e31b791c762f185e1000605441ea804f00d6023431f87170d7217ec1d282f71ad618f439386c50e3a2bbc5828aff06c6377a38ec0030bc2178c0a883d5009e01ac046863f0e2e1ae42fd8d6b0c721cc4369871d179a2f2424c836307b917ee2f185e10e3a17ec5e5471d8c020aac16d468f8bc617842f2868f15f11b2628b88fe8d23000c0a881bd0022178c2f085e5012e0264047809b158a2be45858b1115ea28e45828a3307522bc4347cb010556145c22c88fe800706f40018011009e17842f28a9f154a2af4035868f1bda1a4455381f1004a1b2456182210e3a1b4404c808f1be62aaa38ec58d0b2e136c2718ab5086e0d4a364c00300222a7c0de8abd0bc217943488aa7154a07b46f6868f00d6013c2ad855709b61b24368821304662aaa368cda503411a4600181bd157a37b4552868f00222a7c035804f0bc208643488ac30ab6155c26d81a10cf21bd4320808d0d93026404d8aab0ada2ae2348c003154a08640de8abd1bda004454f85e30bc21a4455b85fb88b2145c2fd46918d1e013c2f185e11ad60e9455a82f70602138c558835d067a1b2437a8679034118de1e1808c837b000c0a98aa50d1e004454f806b02aa2abc10f8aa1012e013c2f185e10c6e068426d86910ab62aac56184e3156a35ac55b83cf011a18e431d87310e6618bc33e81bd154e0aac28b81e08d2317ac11282f08d1f17842f2816502d607c4553463782aa17ac178815300062a8404b8011153e01ac5528155155e087c02786790dea190404686750e4e1adc33f86370bc616542c685e1037a2a9c0b582ab05b607842a58ac30ab6155c2b684f7157235ac1e18ab6837b00440a98a9f00d62a8404b85e10bca07b451981f301ce28d203fc275119900362f185e1079e0f4c7104003800601fc006821f04ea06f40088ac4801b00340018af887b3084c2f0855b0aae136c2ae81a11ac608b2006c00300fe178400682130432088457a8af116220f646d3400d80222b1402785e10bca06f41398af705d22bd404c800d1622156c2ab84db0aba08b434687270cea068431088b68c9707c4578400d8a76003231ac15515f1184e1a6854786aa01721edc7350e3a16021ecc2330aad06f602781bd10c90cde0f981da837b193c38b8677118101fe57780038022025c0de815500062b243098b5f00fe0cdc5b382310ac217842f281ed167e08746a8812f026204cc53d8d9b14810cde2f08087846e155a03fc1bd02aa000c5af807f012e013c4258b63005201841be8b5a8053188c31387310e4e192c33280eb07b60582001c155012e013c04387df07b2199433387270e2e189c32686750c7e1a3c02c804f000a03ac2108097009e01841aa80030da22e8c10c86210852136c1a88b96800700ac00380030052025c02785e104261a44116808d034204bc2ae85470aae0cda1ecc08702aa025c027816102b2) (ReplayFast.packedGroup 6 0xda402e480d8052088c34882ab0022000c39e8dc50146013c310808d0c721cc4311800b0ff31b041b487e7809e06c40d28b388d830044001873d1b8a028c02780290c42023431d87330cae18e43988623001606c402e8005005600bc08e8aeb133e28f2321c04f0c851a46001873d00221a2601b8e1b15cd0e7628b839c8ce7000c39e8af100222b2c522813302b119462f1860108b22032310c21b1ac1088e05180290022000c39e8dc5009e0e9c1d4862117162dcc11186438ac20232310c0a30022000c39e8dc5009e086c046856115aa294c0158df515f9158631c87310c46013c01881d986ba016a051c0290666000c39e8011009e0f4c1e883c501ce2b9c5c58655185630741d48bd702a629b41558b11158604cc19a40298666002c001873d0022013c02b85e90b0a178c2ca85e70bc217942ab856d00520f441e583c5182a2df456d8c19180605540a98369074a2c145e68ab906020aac1c484d117c20f0419a88ef025e131c3ca8b308053002c2f085570ada15742ad84db0006004439e8dc5009e00a40ec8c1906c6028c1ef41d9805217842ad84db0022000c39e804f0bc60da40ec8561067a0bdc17e83a5160115866e286c50e4e18f4046821b15e1076602780030e7a00446e285e10ab6136c01483690146155c2ae85e30c4207641f084930ac21b1436387270e2e18f4327808d04362b2c5c1815309222a9c21080a901d5158602785e306820cf421082fd092215820ecc3690052002c2f085570ada156c26d801100061cf46e281d88c43013c001873d002237142f0855b09b600a41b480a30016155c2b6855d010a07665be821b0c41028e2f185e10daa1b5c39386bb0d8a190c19e808d05ee0bf410d83a516f100a600585e10aae15b42ad84db00060ccc008873d1b8a17a42c685e50b2e00a401b8ad315962b9456d815102aa0da456284a3087a2a7c5708499085218840ec88f68053002c2f085570ada156c26d80a317aa30640a8815506c62b040148c288147028c3258af906d2013c0a88aa1015210a4030884301d5192e31a8b0a81470da400585e10aae15b42ae855b09b6013c2f180a308f605540408bcd0152192c19e86c10d8e1cc438b86d30c9e0f840ea80ea8c97002443740a386d217842ad84db009e028c03086230e621b0419e82fd0ac1028e1b4800b0bc2155c2b6855d0ab6136c027864b02a2028c014c0a90051192e2f185e1179a12641f086d50e4e1b1419e82f705fa19ca051c00b0bc2155c2b6855d009e2ae424c83e100c2186c36a4029809e192a005c0030022013c2f08029159e028c5c7815102aa002c5558ba30ab6176c05484db174e2e5c1b483d10c9710a40758d590681028e001873d00522dac0088acf0bd617a42f385e10bca0aac0518daf1756155c2ed8575174e2e5c1b483cb17360ea457a83e7028a292409987f88147000c39e802916d6004456782ab0bc617842f280a3172e35ac5cd85db1756184e28b85fd1235176e2f08de2872b086c1558015002e048c1ca81e081470044001873d1b8a00a45b5821b009e023431e87270d8a178c2f08ba706d2028c19e82f705fa29e2051c5e109b6137405140298c2608542f085db0aae179c00185750ab613b426d802900221cf46e285eb0bca2b145788b0f15fe0aac1b4862107962c041d483e7041628e40fb88308c43013c6f446138bb6000c2f0855b09da136c01480110e7a3714027863515e22be45878aff161608440a8836907a22a8404684291499176e001800b0561158602785e30bc230246b583a517ee0bdc180861287ab35ac60441bd80061cf45b780111b8a013c2f185e1005e05a400c81dd05ee145c33940298bd6000c2f080290aae002c17840298bce00a42b840e79bd62ffc1e58c0e81032f440a98aae8053020401481f70bce000c2ba85e10ab613b42ae80110e7a371402783d501ce2fec0de8a6907960ea460643d5805208442ae86270e4e0f36346822c81cf013c03085db06d22f6c1d88a568053000c2f0855b09da00a42ae873d00ae2e0c0aa815301ce2a9c11689171c2d02062f380030aea17842ad84ed00521574008873d1b8a013c2f5808104160ea41e68b8316ee2de40aa83cb01ce37321e6c5e7000615d42f5873d0102082c1d480290aba08441e6815505610f3600185e10ab613b4008873d1b8a013c5fb8c0907963732040c5eb1aca0bc2014c0030e7a00442f585e90bce178401483c707aa0f341e8864b1b3236d42ad84ed0aea2fb45fd83a9074e384c1f3814504162f6c09981f706ea1f9a014c55d0bce15c400880030e7a371402780290102039e53a821516dd00a600185e10ab613b4008873d1b8a013c42580e70006054439e804f00ae2a9c6ec80291c2d06f639e8b8701cf0844040c6910119000e008804f0bc206f407385570aba000c0408ac915de2d7c2b0806b012e023431c87310d1218841168b428c430204577809700222b240358003009e06f45af8561011a18e439886d30bc2039c2ab855d0ada2d8c5ab83d989320dec1f0408180061784073855b09b606f4008804f0bca02045708b0b00d6025c310865117460f640b2816b105119462f085570ab6178c2ca858d0ada13dc60a8d6b07863022310c08d0c7a1c9c33a85e10bca1b443108650905307c45c1408180061784073855b09b6004402785e30bca)))) (q (q (ReplayFast.packedGroup 6 0xc39e8dc5001600a41ea804f01460b6c0ab81bd0caa0874046863d0e4e1934362863b0e6619f42f185e108b20f5c6b58b01156e04c40998a9114b61e546cd81f30d810f5e22c8117023217a42f28aff156a2fb441881331c2611f424183d70946241a0dec00b000600a41ea804f0bc2155c2ed81bd0ada2fec36a8bf10e4e0dec030c62700c10b6e001800b00520f5439e80a30022371402785e30bc2054408a82ab043602341ec86390c761cc439986d30cae19f40de811d0026078416d8bf7185635ac6dc42db8022000c39e8dc5009e023431f87170d7200a416d43d58bc61784321873f17ee37dc1ea46438bc2155c2ed856d17ee0f1c5f843d9825e000c39e80290146054408a821b055600446e2804f0bc6178404686390c7618fc39887330e2e1b4c33e86b9037a0f645fb8c2b0ac32c2c6b581310266302454b8a650a2e366c0f981de87b3045410d82ab05b711640ec860105b507662f185e11b2d06f6014800b000617842ab85db0aba15b45fb8aff17f60f645f841158bc617845e48bd11ad611645e540a39b6a11645c140298022000c39e8dc5009e00a4051811515ce2b2c321821d011904560ec802900061cf42f185e10bca04540de88ff0ac205545b78bd710de145c5e545618bc604542f085e5037a23fc480885d00520ccc00885950b1a055c32a854909e223f20dec11510ba076402781bd0ac2055431a8335155d158642e80a300520044001873d1b8a013c0ab86550ac2023410e864f01522a9a2b0c1bd0ff202a42b041bd90ba028c0148117037a0554327880c822b045442e81d9014600a400880030e7a371402788b71182023443983330bc616342f08597087a055c41486549183217400880030e7a371402786390c761cc439986230cae047c00280a900b60da456048b7822a21740ec80a300520044001873d1b8a013c08d87f9011a193c439c1550d8f2dbc10e8bd68c9f000c39e8011009e178c2f081570caa08745538b83085211644188b790c9e0e9438b82f706021b1c19d835d16e50b7604082dd10611fe631e87270c9a18e4398866110ba07640ac87f88ac321742f185e1157a116455b83a50ac20c04558485d83b2028c014801100061cf46e2804f01ca05440408b6f17ae0874046863b0e661b3c437885d179521be00880030e7a3714051804f03b200a45eb8b6f043a02342f185e1074a15841808bc6822b046408a81bd02aa00a40de865502a20ccc001873d0bc616342f08597087a2034414c21d154e2e0c21489790a9a25f2406c1bd02a2002c001812f03b2028c008873d1b8a013c04686390c7a1cc439386230c9a1fe409981a5106210a4532879510662cd20d2c04f146a1e540d28aa28ff3013c3258aa1085203aa0dec12f03b2028c014800b0022000c39e8dc5009e2dbc5eb8af9043a04c4099808d150e293c31d87951b361ccc59081f30c2a19f40de41d9814600a400880030e7a37140278621011a076432147e78bd2178c2f385e100fa007c02383a5076d1b0600880030e7a37140ed81df02d22cf459a85171649017604686390e62188c02e4643805200442f185e10d220e942b0830115a9076600880030e7a3714051804f0052188404686390e6219840ec861103b20044001873d1b8a028c02780290c42023431d87330cfa195c31c87310c46002c155811d0026076c0f987f88c23056457841d98022000c39e8dc50146013c0148621011a18ec399867d0cae04bc30881d914e2088c15586430246004c05381db151607cc023807c84472bc40988a7c83b3184409781d90022000c39e8dc50146013c0148621011a18ec399867d0cae002c3f382ab0446048c4148013101a076c0f9807d0d820d8c52f47e7825e076400880030e7a3714051804f0052188404686390e62188c0058b7d15e20d8c0998a450f2a2c5c017805a8c2304bc00880030e7a3714051804f00521884046863b0e6619f400582250232088c41487e7000e00bc4398b17147a18440ed47e783b20044001873d1b8a028c02780290c42023431c87310c461f9c249886f160a0d8c02d486f8022000c39e8dc50146013c0148621011a18e4398866102c11f9e001873d0022371401486210146013c046863b0e6619f408c800b0c7a1c9c1118829022e04bc32685e30fce054c248842110de22dc0758aa0916f04c44188a6e90df0044001873d1b8a20c4421caa7146a2a8c6cd833782d20cda418c04f01d520a60998af115d605a40fc81da8fcf002c01480a30022000c39e8dc5009e188404681d90232088c08b812f0c761ccc33e861505a217a42c285e30bce17842cb81570fce04c4099882901562034418841706320e9401383bd02ca366c00c81f305fa076c5bc4831815617ac2c2859901b603840818264905317945498a9d152e12643008906901b000c39e80290c42028c0088dc50096010c3218a528fcf000c39e80290c420b4405180111b8a178c2f08b1115e22c2c321868f15fa0c041d242238362000a0ecc01100061cf46e280a3009e00a4310808d0c721cc4330822315e219cc0ac86390e62188c00580030e7a013c0978795162e00bc1d881d916e5088e01482230d220044001873d1b8a028c0278621011a18ec399867d05561f9c0ed81f310191f9e014801100061cf46e280a3009e188404686390e62188c00580070fce) (q (ReplayFast.packedGroup 6 0x4861f48574823f1d1c0b0408389ba243a030c4e3121d015e32a8bd6805300ac03b4015981e16542c685e509f6382448a40118c3619fa005c3c3009e0bf4005400d809e002e1b1833c80071784008800b0132023c04d8003159e28dc56d83a90ede1a42001c00b0136023c04c809700061cf402b85e30bc22bd45788a39160a0ea4580800d1622145c00a82d105d205443258459021e1ef200ac00b012e023c51c809b160a0ea4580801505f60ec457e40158016025c0478a3901362c141d48b0100061cf4578800d1622145c04c8af5010600446e28af90d1e0aac5858153154202a400a81b115d50056027802f02d2187c0f0400d8016025c2f086710aad002e00180110bc61784014800b15ae35ac2ed869080170034014801100061cf46e2804f0bc617842f2801502aa054c16e80610016077c6b58123023e195c399863b011a150430b82ab120223fc19a854b1621047e08f812101520aac5574123800600a40aa82dd00221cf46e2804f0c6a081c046400b80c200540a98155001a00a400880030e7a371402785e30bc217940978157001606946b585410c2e02a4155890111fe048c2a58659162207643938133078618643268a6d10ca30746dd8dd4834b2ffc57f80e7079204cc709400b825e055c0308003005200540aa82dd02a6003400580110e7a371402785e30bc2023431c863b0e621ccc31186570cfa1b3c30881a51ad606f4054812305562be45e58849073a002402d41bd955e2adc1ca839c834b2f24155833682af01840018029002a055416e81530e7a18d42b04061800600a400a815505ba1cf42ed8b7703be2f241558060802b0034014801100061cf46e281bd002a0b740a88655043a2bc45538dd902ae047c32b87331b21055e001873d002a06f401482dd0caa0874578800b1b6a0f5400680111b8a013c2f1812f044604cc52287951b362c5c01780590c461cc4366839b0a86153411a89ae802b06f4001800b00520f5400680110e7a371402785e30bc2023431d87330cae1b3c0ab81510caa069408f801501522ad45538d6b05ed069600880030e7a3714027808d0c761ccc367800d0016178c2f083d705b635ac0d2801501520bde1ce8ab6834b17842f182db1ad6002c1eb801100061cf46e2804f011a18f4393864d0c761ccc36786390e62188c00681a515422c041ce80eb08420bda0d2c5e10bc635ac097801100061cf46e2804f011a18f4393864d0c761ccc36786390e62188c006800b02660694418842105ee0e7452d879510662cb217bc04f05ee00242a3834a85b704bc014800b0022000c39e8dc515fe2ad409982da87af04bc00880030e7a37145788aa702660f6452241578c761ccc367867d0cae37142f185e102ae0f5c090811f002a12241558bc917ae35ac1ce8bca891318fc38b86f316de2bc45c18b8b0c02122424b8b8087af178c2f083d70c22184c5e48d6b1796145c1cd46138bc617842f282ab066e240447f8d6b0c0236e2308cb1117ae367415581f30246004c0ed43d78bc62dbc1118b83171618043be87c082b30aac2f085e50c25046e55e8459156d022e615845903b1003601480030bc617840ac815502a6022c16e811b07ae077c6b585db0c2e0aac2a083350019150656183cf156d0cd6027833483bf054c0aa80290022000c39e8dc5009e2bfc55a81df015215021ebc73d16ee176c31a42dd85ba086c10e8bc90bb62f5a16ec73d16de2ddc2ed86208237022c0ac815302aa00a400880030e7a371402785e30bc2023431d87330cae19f40ef8d6b0bb6081c08d811d002602a40f08dc71585046e0ac808b040e18f4393864d0c721cc4330815508f6178c08d82ab05ba2be2103c6390e621984001873d0c21077e55a8b77179202a4450408b82b2054c08c83d7011601840ef800d801a2c420efc0030e7a00a431a808b022e0464097800b0022371402781310266077c1e483cf1c262adc5488a5b17da1e546cd8b2d03e600bc0b481db0cfe1c9c30c86270c9a006402d883105ee0d54210834a83bf04cc0458117023207646ce8a6d07860e4c0f98207183a077c59e8dbb0cfe190e39386188c6b36d41e78b8a80c300a4005801100061cf46e2804f0bc2155c2ed856d17f62ddc5f8837b066e19fc393806087af05640a9815500061cf41eb86350c421b1a31ac15902aa054c1eb8119025e00a4005801100061cf46e2804f0bc6178404686390c7618f439887330e4e198432b867d0d9e19342b083371ad6190c588863516020e5428b83988c87045c08c812f02a6002c00880030e7a37142f181310266190c41884210922124c0b0464394de28d43ca8842866f04bc57f813102662a3c52b87951b360cdc59445618022000c39e8dc5009e023431c87310cc2002c5788aa70ce60f663ca8dc887af04bc014800b0022000c39e8dc50bb62bfc55a8b77179204cc10d82db94ae1e544198b2882b300a4005801100061cf46e2804f01460f5416d8157037a195410e808d0c721cc433083d707b2056458543d987ae000c39e80290146004416d8157037a195410e800b07aa37142f185e108b20f646b58b011aa22ada1ecc0290022000c39e8dc515fe354455a43d78022000c39e8dc5001600a41ea804f01460b6c0ab81bd0caa0874046863b0e6619f42f185e1025e04641eb856117ed0f5e08c812f0022) (ReplayFast.packedGroup 6 0x454040801503721cf40018a3102b22822040c0150006047400a85e10102156c26d85570aba176c111873d1b8a178c0a38b791806154c5f68c0d043601541e28361011a18e431e87310e4e1b4c36283e103aa0d020a3c0150bc2156c26d85db04461cf46e281b90247000c504854b14422864516821b0786015417e83611bcd020600a8003010204760dc8a12810300540018081022b06e450e4081802a02040dc811c8103005439e82230372000c50482ab0101039e26f86d0812b01046a5408b8bc2155a041c53d134d01ae28b8c2a80c3014c0d04015856217842f2801515a62b64564806f00a6087c030868915ce239c51981ed079e2b1c51b81f3006a17f40488ac480c32b2410f805315b201bc2f085e50446156c56d84db0786018451981f1146e0594045406195b2088c56d83c30bc2156c26d8ac900c2027c5624061843e014c38e4015800616542c685e10bca01ac00a806114262d1c029864701060b5c02b8617012a2dbc0ec81f1004a13cc5ea8d4d09be022c5e6409580c2020c02b8b471796000c50980150b3216542c685e10a2e02541428aaf09e62f540e184df13ba2eb204ac057168e0ccc2f185950b1a17840a9811509e62f5426f89a281170254368408380c22f2c1118bcd078617842ab855b09b601ac2f2854d0bf62d1c323805307b21b42030c0610006028c50e406180c20b5c00a85950b1a17842f2808311ce28cc0f8802501ce022c0358003140a28c44fe8a0113e2014c1e78035012237d2073c0830bd228cc0734083810601842cc858d050a028c0ab408b89e63532041c061002a0ccc2f085e502a6020c08e8383028e048c00e803b03e2022a091c5950b1a019c07987de8117178c2f281230556022c19a83370ff61844588408b8bc2179422c808b1616299428b81330ff9048e5c58a4515e208745c1411d800617ac2f48a311aa628a44fe8337141228cc0a2821d13e1020e0a980610bd6187c2f484a30006178c5188d53145228844fe860109322672030c01500d61784111855b0aae136c2ae806116a63034029821f01062adc13a811d02d6069c33a87270d6e0b6208ec5e10bca17ec5bc408398060ccc0a98b010aa630240f0808d0c721cc4369808506ee301a030c5e10aae17942fd85990b1a018414285e10ab6136c2ab8223002a01ac1ec812303be0aac0ed8aa516ae2bbc02880a90786027c046863b0e66195c08e812f0105076e00181db04ea09bc4fb81c31559076e0b580530bc2156c26d82230bd216142f185950bce179445788a9034e0edc1c986790cea0bfc02386f50e4e190433f808d03b6152c0f983810fce019c0df834b1b0a134c19841df80d62df45788b3f154e0f0c04f805304ea0b72091c5e901cf179c1de4083846a1f9a030c5e10aae17942fd815304460054199806101060aac04080a38bd6187a041c5e90946178c2f28b7d15e2028c5c18499118e267416a88fa810317a425180030bc617946a98a29144227f424c88fa80c3054c11185e9094616642c680fd04fa070c0018d531452282415582f6802b01ac6f08e1101ce0b5c00a8bcb168e015c5e4864705fa138c0308aaf0152020428b8b6f03b2239c590803500321854399863b0d8602341a180910c9502060308aaf0b3216341428b471c22015c5e484e30006284c2ca84fb0bc21502030cb471c22015c5e484e30b1a165427d85eb0bd2178c072808115f211641ea851716de07645198133028a202a00ac58d1c22165427d85990bc217940308b53181e38242448e11181e38242c6859509f617ac2f485e302a630243008015134e0aac08c8b79103628cc0a240619c220b5c2c6859509f6039c6f0806b0bd617a42cc85e10bca0e6c142862100c207444738a3303da07c40a281f302ca020c0918b4f154a2bbc0ef8b1305fa02a40998035012200643098072824709d455a8aa1146a138c04886d08107020c6ff8e030107178c2f288ad119204643f940618b1a165427d85e10bca048c0308b4f167e2d8c1558517010518862c6859509f617ac2f485e30bca2d9c5618bff04ea30bc27088ad11922a0408c8a33028a1fca1cdce110bd6054c1cd861f83860bba244c285156e09d445688dd11c20aac29f8b790bf6237a030c27500c20aac55341238bc2179424482ab0245055e0018a090556055a30cc60b135d0e6e2c6859509f6000c2f18a05146228646a9839b1451184e32186328bfb276403b45418c262372030c5e10bca09d455a8ac30a8201820abc0030bc2179450289f702ae28c2244cb8b0b2a16345bb84fb091217f4470461384e6070c5d64611826629b22b0c09f0da1154e601809f160115365e6809f15f1152e00189fd013e28821ecc3d9043608645a343d987b22dba0aec15d0aa5151e2b183de8a831504561454387d615d22a0c517154d12265c584e3167d0f6610f8b3e87af196c31143d5968e015c2f185950b1a178427d8bc909c6268a1cec4e507b61c1a1cdc60109c6269a1cac5e30bc226bc4d4854913490cde2f185e50556180448043358bc617842f28bf7170630ac6b582ab0d92302217bc5e30bca240447d848111e90b766e7808c85b708646d142238bc21dba10ec1330ca1081e39986ce83c3178c2f083c707861cd20efcb3f146629020ecca4f14662dba0dec2370ae906962f18d5682af09d4091c517115d))) (q (q (ReplayFast.packedGroup 6 0x136437046b389121aca38fc46509911c76244851a8cbf0f2c32f441f8516107c31546a78b521a9a19ec161067a199238dc5f705e917062e08d7e8e3305dc0bc85a08403080438bc16f03d100fe01f80668e23181438847158a1a14244a147118c16278a387c5030a0e13fc49e470d8c161c26302894c8e0f18143d84705895a13321a0c3c506c619541a046ff8092037a37ec04d004d0776108816903ea077237bc3d309ba015237ac243059a077a379c2e104960752378c47900f60522374c46f0d991b9e25584ca88c7118c37c46df895637ea36dc4730941032e06581de8daf11bc10e40e387fe0b7a06ec0e30036037236ac3e5094d1b4e2cd82b08da30fe46c646cf860e0d32366c4a102aa0bba364c4c90ac21c4a152c2a508751b1e2978574831312dc0c483368d8b136412d46c38b3a099a360c48b09411afe1d0864c8d7b172413f46bb846e15c235cc32307ee088a35bc2c50326076a355c3eb094d1aa61fb82f68d4f0b142fc469f858a077a348c32904cd1a3e6c186a48d13172407a827e8d0f11ac1d082b48cff11b433f468580ca0e3a33fc12b05bd19f625b80268cf308dc17a4677896e12d40134675858217e2339c0cd05ed19c605e813a8cdf08d41784573846a15ca328c23d0565193e11882ec81031944040864f1a111476256851c8cdb0fcc22e43cf80de0f3c291466788d60b5a32fc2fd06d2196632a80548caf12e40f0465587ae016a328c08119a9193e13a82731a3519361ff846709160ad2060c52901810c2e017805a82471304091430986160c242d0464b87ee0872324c24303b1191e08d81fc85d70bac2fc464388be0f82320c0490156098c31fc10301b118f629582dc8c7712cc15846398956133230ac08f0c2918de06d80e3015e076231ac5590aae12e416e462787ee363217cc2f90675188614183308c3f09cc1a140c189660b72039c073018214943194617897213da20dc74702b50b6e20d82da8c2b00ac0414059805604cc02c4613847a0ab2308c47505ed180624e815a827f00840cd406d80da04fa2fec2dd096613040cd45fb85fe0d4a2edc4750bf1176614381cc8bab05c40cd45bf87261a5220dc67708360a2a2c2c3e70ae90cf630d8082860b0bfc19840118022016a141c3050606168213dc27b0b260a0a146c5d5051904fe108813e810b0f1c0424069842a08b2006c3c5001900a60348028833f0de46ae405f809e017a02dc04f00b5014e029819e80ef01a403b41dd80da077202ac055067901ce0348072873301bc1cc433b80aa0cea1a0c0550681068e02981a281d7014407540ed80a203b21cbc06f072d01d60348074811b168c04645818e5a1c7a2b0c72d0df9154e393870c8a9b1c9c373454b8e4e1a9a2a0c7270cdd149639386488a471cc46fe45218e621b3226cc6bd0d3d135e35e868689ab1bdc37844d38dee1b7a268c6f70cbd122638c8714890b1c6438444658e321bfa1c9c7390725118e39c870488c31aec388445f8d761b5a22cc6f50e1d107e37a86aa883b1c5c374441b8e2e1aa220cc7170ccd00663998018882f1ccc35f43d98e6619b21eac7250b010e6e3918580872b1c842c043938e36160200cc6150031016604b804f00b10b6e02982da868702a4074c05101d10cde2d284d284d316a413443358bc2148a15bc5e5056d0bde2d3841885bf178c23042dd8bc2149216cc5e308c50b5e2f18464856b178c22f42b18b4a1342155c5a509b109ae2d284d484cf169426b42658b4e107a111c5a7083508762d384168437169c20e41e18bc214820efc5a904cd076e2d4826a83b316a413241d58bca0ad2035c39100d506ee2df8d7682e716a40b941b5860e0d2a001c0031449069e0018a1c8343000c50c416b800628320aec0031411056600189f682af000c4f84147800627e20a0c003145904fe24281dc80b3235c02c4123897e009a08ec52b0bf1046e34d81158e321a12073c5350bf1028e0a085f7027d02362e085d8810f0b1c1044083809e0162040c081199609c4682408184ea09bc668406b802a053404080150bc616542c685e100d6020c4d582370aae26a427980a30ca9020e0358037002a0544046815505d2046c22c8b5f177a2e0c10c8273108a2192035c01502aa05442f0808300d6021c3444083802a178c2ca858d0bc2020a035c08d00de17841c9845916162d7c5c1806b043205ac111855b182a136c2b04083846e155c04140a38a8a268a041c4f30caa0e5429f8082810308c46d3405787ce0eda00ac2b1002a044c0018057036a06e450980570e7a000c50e8a090102145c518406b80d62e0a040c06f0e7a17842ed822305be048a02bc0150296023408980370006020436d8a1317962d1c57c806f038606fc5d68b2117aa09cc0b380a303a2369c0ec82330122045416b80570c2e039a051c06f168e0f645b78da30a2e19e402b86f5044619045e6854d0c6d020600a80a3010104562f0815c811b01440298aa48103044c01b814b0006281450e89fd13ee014c10f806f04ea020451883cf0a2e28246d388e7146607cc50089f1012200d42fe408180de014c00185e10bca088c510854b0786023431e87270cea02040d3816502d607c450440818bc20b7a00ac0030bd6005404089f9022a020400a8003037227e208ac1bb05d902062f582f1002a000c08e80150006) (ReplayFast.packedGroup 6 0x2c1629784f895ff0d1c27b4afd854e0442500c1950555254618d8266925b1134227879c91f711444af488192ca1144495487b93360fcc4b1487990f221f4447844b110521e643d88fb08a221e243dc87b089e2202492c7c90f42112c3d748b7924a280445b8afc924b24944968afe924b25444b18449124924b6221844f12592c061a584f495ff24dc220898295fb255c222892895f3049c5454af78aae13c23bbc7770ef127164e282ee8eef111c3bb479b888e11443cd42538f3a11243d9425184a2094c0134af5832a09aa2bfc5c7035a12c4279425d87de15fc12e821a95e30d2c27b42b982aa0ae2577c5a50a6a1792557c2e10de617241498aae92ef37bc1c446c58af61b1223fc47f12ed2bae194821c95cf266c30489b095c3120c23f898283ab21140ea478985121e2256ec5a70a6211d4419497f890625fa56dc4b7030e0cda405c52f10152b66188821c95af17142d04ab7956e1c1256ac1ab097a05ea3efc04d0092086a2b9c5330ae51c0640687df0e012b4e1f8897a90bb18344dc45e58bca2172568c94f159f182449b4a6f893229ba565c04d06612a1e0d68a8694f301941c6478b8f16181453c4ac98b06161c2784ac7850e10ea391c72308252b1605e8a7b0e092b0e11b8ac1854e0bd233ec2ab066e0cb433e4abd8476096a55cc23705d92ade39c8260956b0ffc3fe4a71952e29c2558c23701392abe42289d8955b17442654aab8b8a0d1c2194aa787ce15ba552c23b0512096a187c3f1081d0c36186830e954721b4304885095430a1c33c4a9f888611344bf44998c1a126254bc60d10252a4e26c825e952308ec12f4a8f93b618244db4a8b857a092c17082b6950f171c4ec4a818e72097a53dc7010e0613642698a7b04bd29f60c7820894f715fc20849f993f21824306897494f318244e14a75846a363a538c8230c122042537c8a70c12223a536c697146129a6119857494cb26dc21f89888cdf0b1c3374a5f88ea0e9c10e83fb07f20e9233ac5e50ce929161638a4492ef12044bb48d98512236252dc29304f526ae3898561101900de4d58119006d295e52b86070c0a25c252bc9730c1625d2529cd7d149f183c526ca490c0e18144e34a498c1e272430589ca8c1f1824307860d13d9127e238849e84bb02ec12e4a458462083a520c0f5086928f66c186129473134c38049238e561a5c356825d0afe103a3b2c0bd0ec922de22384511245067e45b819e946f1a643764a358b0617e2519c3131add28c6144873483330cb40cc8266945b207c05e897083a7074c303860513cd074e0e989ea893f0fa424f4a298c0a182c4524a2594122886303860b114d28764dc8605136d26ce28389b29433112c226893e91ef23dc2094885910a18144414a138e3207c2506c6051041282645286051145281605680e09403112c226843f126127f6225843f0f35201e22387a4900b201c302880493f3258c30289649027181440944998c0a224224ac499092a127458448fd8c0a1e0a24ccb070932307a47dc44b089a21f2477c44d0f010d0604d834091cb029c47e4831806a23ea38ac8e511dd16162d38830859b13fc38a409d8a621612042c09f010901a604e806881970b3406548ff806623fa4fbc4fd0dcd1ade14f86b693e3023c01449dd8bc6179409680230bc20e940a68014808b01140cd449b8c52106424d815a83ff05fc0ff49d9849609f24eac28705e9273e2c88d769353167427b49a7896614a419b49a58a3e15524d1c04901c1267e05e8773089e1e024c6c46f05ed25f62dc85af0b6a279246ec50b0a0a143c4e748b7916e359a0cfc8b718d6067c63648b791ba22da49dc4fd0a1614244a2470f927e1c3c49d497982ce087c0294943807a02ac08080da927b0fe416f4917897a009a48ac78f0f060a243f246c385961b0a488c16d035d243e23c8148881b0fcc206490986ea2f62041c0970105240604b841a8433088410c8d1291ff04dc048807491fb00cc09a80c28837106c04148fb83f601da47bc6e109b2098247ac36506e2316a477c8ef1a4e0df469448ef86e60dd469a48e791ca2fcc1b98bd891cb0d741b483671a5d238639c84ce91bb0d9c1b483631a712336633835918c123266328c5f06b631b2463ca2306ca285a460c2a701b1069e0fb81fb189d01ae03581a6916f22dc1bc837b1a6922de698837d1a6513e6258833689eb13e42c784f48cb311d4354401782fe133a003c017000e1962457c52f056122b61f88d888b870b1c11a82f4853b170c14e8d7e8b7f16fc12d48a98d8a1b9a450c91704511bc616786f090e71c8435246c38a6e065c36181d890df12c427b486588ee087201dc03b00cd21761618d42861f0c3c2d04849840621160ba81ea8de70af437944c58d2a13641c9872f098a175a421c77b0eba02f43d448338bca0af42fc483187ee17242d0482986a60e2a406c4ad099115e62bc857b0e49202e25882b08ffb172421946c9895a1b2428c4327862e0c9c01347fb895a132c362c6c50e051fe618882228fe701940e747e7858a07621cdc39b0fbf134c20647c189a60e6a3dec065068e0e2a3bec54f0ae11dbe6548ca3026631c239fc4cb0e73119434d4735847609721e7c46f0d5102261e780888e67329c0998c6e8e6331cc63e827519011cb611282d105e11c9e25684ca8e4b103c391c25d0e43)) (q (ReplayFast.packedGroup 6 0xe2a147c28f0bb93056147864897ef12b4232848917ee132a607c04d1735151e6bc845a80bb02842a3404f809e01721efc0a104520f7c22f869286770f2c17e833a82f307b40f4817903c1303629684b3031e0cda604c4b3066924f6234893c980f026402d4c038a2a15523a3c74700b52ffe23b8d7297f708f41c94bf7965205f40e88208975b14cc11a85709747149c5d64a4d858a293236ac4710da919ce23b867280af11d402b41998a720662348c5350d2120c6049883081c7119c071412988da04a20c4c53703110eee15f8ba287730eec2f983b897e311bc2534bed807a019a5f5c2b115b60c9a5f2c0bd0d492bd6127824d09620d141938af50f39232638a88c897c303ec1a6843884ff09fc0d9828481df03bc1404bdb8a5e0cb45004bd788f214bc2d282c9046e35142fc857505620ec45cf4bd58b8e06b45784bd1896a0c741584bcf859219e25b7c997129e11044ba455b8966156a5adcb5b0c0a2dba4c7c5ab131d2f361f98410814711cc0514bcb82a612825e4c14f05ad2f1e0a48145015a1bfa4cdc04b01bd12065708481133526464be8990978307c41064bbd819a028e250814f014507f60eb81fc81c7122c07147eb8fd6030a0abc16b02ba055a5dac339132d2ece26c872f0bad2eb62a7833496cf35045b34bab8a5e0cda5bbcb771a1e32540fc8cf496ef2ddc0fa81fb19212dde64381f719e12d9e27a8b67036904a60948b7696032d9c5804ba783ae0ab20aecda71aca07dc0ae4ba3848a077a5cfc14502922e2c056814d009600545cdc301004d2e5e05280ea972718143d24b8b804a05340d2c1a500292b4e0a9810a931f25f44c7486d971621b24adc4b30a5e0b740b78b828c1f183c569895a971f171c3ce85a08f370bfc5c042538f36094a5c5c9eb03ae24825c3c3370b3a07625c1c1e905b920de41c844d106d2e061238249004d1e76126879c96fb20ec428844b107d25ee0a9810e8f3b093c01347998f3211343ce4481890225ea5bcce1904f924660a68142922724642a4891292731724200824f0b41220623b8d3d004e031c17b47a592721e9444049fd8b92362a49cc94f12ea112c4e547a5889e113449c40b193fa1e92057c0af01621682380c5ab0e0122ae11e823b11552dde20282de932316b44c84b738a5a17842398d5e96df1ec43d184410f752db64ca844912992d6e5ad87ae96d71da4227876696cf17142794b638296042a5afc79f0c0e1e8a5adc7a108821ee25abc8e104b52d4e21c815308652d3e2d585af13292d1e2d585b111d52ce627f85091135049e1f287888197032c23981270941263e2d9898e966333bc67e851719f12c8617f834e8a3312b428c4ad98a02278255cc5cb03a52abe14f82ee95430a4c1774a4d853e19e2524c23b16492876032811092a72d0c0ec491790d205fc451478988e6129a161c94f0c0e252a15cc78913610a6e14d85c0824f0b0c09382b890f7181c4c947898c0e26b23bdc47b09411c062da85b711851bce189850b0e01183e1f983f512ad032e0658aef0c1e35f450e45cd8f121dea154c44712a5032e6be878b0b9a21ec23b860f0196092c11c859f0de6181442988d502fe0a24154490f921e096a2e6c60f0b9921ee43d80cb0b1635f43028b3914911bce06582451afa29ba362c17f15021c12307c60d1afa21ec56e860e85532b6412d40cb8552032c6be8add149917366be82c30f922b0c52645bf8d8a132a1cdc59b03ab0fec578412b8976245a02bc531063e015a065cd7d0f1621ec06582a91afa0b0c256839b025618144fc8b210b9a214c37983f302fe1f2c2df81d511a90e6e256887b01960aa46be812b0c0a27e4590885307e605fc5508aaf11aa16c41cd4aa190f626142d785bf15f2235242dc4bd035613da379c9650cff110c4c240cb8cfe1814154889101961f2a377c319043519fe1548d7d111e0b0c5a3887a8553183415441d585c217240ea42b785262ae2154cd7d10f60aa43048d850fc90aa633f8d7d15420b0c15b82e10de62a2c0e881130c12265c453886d10b605fc377811503fa089415442b78c1219fc6be8aa105860adc4538113132e216c37689eb07ea12b459888ec8cff18246be887b13620fe433f4aa195420b0c5a3c0d504d211dc0c881851a7a0bda5a1c1850322009a1a2c5c7035a12ec1a284f69543183443dcd7d15de2a3c6be8b4f10f6162c5a3487b9afa2d3c4288b43111e05fc4e184ad13960b0c526812b10f62a8457c88d2954308ec2db83d509b22a8412d4b4f9afa183c30482c315861f92095c2c302560ade17182b69697172414c8d8a968735f42d48b43168f2ce45264b43848a35f40658b3f8c121f9259ecd7d13f126ae4d58b28873708ec144839307361314394825b098e175a2dfc23b051216fa0eac29503a91ece22187b2967314c42f24ad98d36119456c870496271c8420849d996261a52487c7390e09075612581d513b101e603c890e966b0c4c1cd4b31847616f42c04b2d8226050a09fc049027d2ca6256851a8cff04ac16182b90cfd2c960bf87fa861b0c341d24a399472133a590c99d0c0a2b9a392c23b07e61c9258fc04301bd2c6e1f8839a8f4b1e943cc4b1196221e72065c2a101952c5e0c9826a96271bac22d4b1188821eca3d2c4450f492bfe2e28afe871b0d1c1c64b0f896209aa585c5c715fd) (ReplayFast.packedGroup 6 0x50a075c1370009039628f81ea80eb023c02d4035852606b40e3401988ea0992007c5570c2e1562002cc85026231fa001c15f00320394048800f00e2124c0b186650cc6374c7038161034605e4115811f006a000c002801502d636c40ae40058122003c072801902be124c0b186651ba6198c7038161034605e4115811f0b4e11bc41980350006012c05d86a71abe001410f87550ea21d4c11e81a704be17f434a875f17ba075c328805918aa314c1b28c56800b047c23785a71abe1a9c048800f0032057c1158833009601d4153800480eb043c002c0d9004207a2001c46f0b4e20cc05d8311046e0ca403a800500061a9c175810f0eaa1d843a9875d047a097c28588e08007000c0ac81a1084e03aa08fc46f0bea169c25385e7023d0a2e0aa82f0834f01c45bb81a718a20d9c67f422b88de1284038822a84eb18143e942718c0a088630587e2834f0d941be81a718b105e60bc846f04421282137c6050c162082054c0a901d50886247882a834702440af800f043e03940bc846f094201c4115875682f3124c072809102c6199430d815f08de129c007807106aa0c8c1bf81a3043e101c24981630cca15341aa817908de1aac25082210457053c07642218eba1d842848d7d0ec505e661d8c6d02f2319a0b0c46f074e129a0afc46f179503b616481448033024400780e501da101c249801902be058c332852511ca11bc250816102a630e20afc493012203b401980e5083503b623784a70122003c0728071014603b411582210056124c3a3815e84430f3c1038153044230d41bf875684570f3c1aa882b0122003c072849302be198c703822b186a00ac03a422b8122039400783cf01da01c4051822b040e054c110422b81ca124c0158900844330dc61884270eb5081e23784a0828f1814305899482671c640f440e581ca0244007846f0942123c0a783550266124c415814701223124015833c82c311bc0a784a0828f051c1b383651899051e625836919d5047e1d785f881cb051c2fa80e5155e11bc08bc155094103960a385f5026602440078493080e039408b82f102a2047c61c8cbd034618a420e84550b9e32fa08fc1470bea045c17a811f009604bc05688c0822f124c048800f023e012c07281470bea04cc097811708de12840b082e9040e02b40a8810f01b1081e0a88c3882c30bbc0a78207187103965f8811f009604bc048800f0926101c0728161015a036410fc2a7021d05e6213845282c304cc048817902c2199430d854d0346114c2108427189208661bf882a828f2fc423784a1026602440078493080e053c0a3837f02a605e410c81610cca186c2a681a308a6109c62442198266024408b8c38828f02442498117028d081e055863e828f081c2378091001e04cc08f84a1025e169c419814f028e357c2fc84931896087c16881610cd2372c110821905e6310c0fb81fb188230f46a08641187e30e452d82a704ea1e1210cc1470b4e0bac10c405585fa0f2c02a4221828e1d9c11082eb12f5088662182150c1608aa10fcc4b188e0b9c10cc5d31889081e2378091001e04cc250814f0926101c0bc84550a9a19940b041a38056016a0bcc091022e312a0b2c60b0f3d047e048800f026e04cc23784930942053c61981178056047c02d40ed88de2b4c25040e98fca01be30387e080a708fc157405185121dfa00cc0a5026e00cc3f58160801f11bc250814f08de003c009c48f0941003e2378c91001e129c15384a1092601440dc81bf00260ec400c810102aa05843318e0700de03a40768053197209bc65b40ed998609bc66040e998ea09bc63b406f997631e46628053826600d601a80748027003c249801302c10146153808080271994430846f1922129c15384a1070a01040df83b106320d2c0098019020203140aa8051004e05940d1805309c2087c6694051998e25e466b401988de12840a9810c8027198c70386650a96004c1458019051a333c676810104b232ba00ccccd191e040447f8cac8027322c66488ff020232aa007c46f1922129c15384a1070a124c0b086650cc619846e9886100320d0c07680e90842003c009815505e60bbc0dc8237046217d415e814f06320e9c1a581170346014426d855880a3045c028817900de0864110821f084e348a08bccdf084e3382037c0530a4601bc66f401988de324407284a70c02031406682a709420064040c15505e501be1e583d319d1006610380e500a20a9c1c2804108de169c0dc8237046206fc0a78def075e0c641d3883302aa009c040848f02ca01bc1a58731191a0bf41e58397073214540f68557003209cc1388d010a2e342a00cce07166200d400c807700ea045c0fc8ce2991b323468182751a31323613982711a0d1cc60728731015203ac64a8427193209cc6464c95993a323c1378c9a992302542534601854e043204fc09f0c010d4e01e80de860f0c1c1a94c878a5e1aea604c5291811193e163864e990300ec0e240878a66021a63ec3a10ccd31ce05580fe98e302f439a4c6f81ea043a2dfc5770b7d228604c88a100b5313e1648ac2985f01340cd42bf857e09a2615c1d90bea0cda1a4c4bb069213da3b4c76d089a1da25c1c2b1074e2e0a614c4b909e5307617282f2982b0b1460a4571858a064c60a43a387460ad22adc237160a15c42ad8336983335f453845dd89da))))) (q (q (q (ReplayFast.packedGroup 6 0x17141a44b39852a30724c8c5cb132118ee294863a82b3149c0ac417987ee05e2598c2c717812cb62f58b9e962311cc5de4b038132197a4c8c5ab13212bae0248d8695c3041c5f648c188e2129a3b9c8c10ee60d9c1af835918b923064608ae106e60dac6314ae19a4a0de462d48c19182349a063c0d3018e04aa56cc4710a6a0f9419083b68e3f1c7c5194ad782aa234244fc0bb165919d629c86748d031a046be889e95a70ca4405471f8e3e1b720b1c5b502c523064608d3094fb14dc163823114f9104e05e84128e73132c39c8a8c956726bc08c882093bf277c4f0854913cd277e29f854513bd14f64f289ed0a7a27aa557c321115d1e9e2ac81e0816302c458887a6954f11d410e4aa389622b5a546c23d04bd179629585e48f8b14a43e240bf82fe1bec34b80bf09952026404859b18f92a2e2858509129d29a62e58a4e87ab12ac2dc83d494b708f45ab4a1d86420572454c4ff1151286600e802101b5280601080250cfa0cc24d4c04b0c41267e13186fe91ef02f447b4783878211ac1d283b88cab0a843f3433b8caa0cea359c78314b50ab628d86b3055925e62f981bc92c7055421b420d85ba0eac10648dd8902272a166c2cd11ba258c28685071399258e46e89d70986237456c42418a6234fa059c2e1151602cc120493b87ee0fec5ea432797d62b6c33b8327140124b62998a68924b0b2c5c0826892030cac11147478a9e1d1a47fc347035a13d2009c5f7002523be0d68b7891cb008c00f80d88e1f1c3c64b8c8903ea324a470c3e50bbd201e15e82ee8f671ecc3e487af087e1ee23d9c8070f661e9a403c44d100d234616482ee91831dcc1b78c64912708f40bf82b303ae07fc09a825e910f0fdc1154873817a21cc209486183ae0582404c3a10c791fae16482f08e1f1c3c68881f919ed1c3e0fd81f719e50a3e162828e859b1c3c166893b12951f5e2958656857f091415f477584221dd23e2c4b304cd1eae23883ec89df0da437b44e989d213bc2d041758ada0fb2072c17501c91e6610b8e0a8f0b11bc10d478383720bca37ec60515c10a0e14186fc8ef300bc04dc09b00b51dd60fa82288d1f1a3c33d47738ee6317c1b18d2a8ee70d5c1ae8c688edf24943cc892d08a21e9a3b4ca6f017a29c2002c0050edd1d9e55187658c0a1d7e30688528ebb1da43b847578eae1ec2270cc2d17f2138c5b0433d95662fcc546833d00bd137e3ae84df09c22ff23aecb6509ba2d32218c04708611d6e1a1836106f6285a3acc54f18511d5e3b287828eab0fdc56b475387e2110c20747518646192a3a3c531154d1cce29c8d488e631ccc65047199906336c09a8ca68237046c0fe455b8a5e156a383c593135119f629a867c8cd3163c2c98c2a8ccf14d415842e788060b9a332c0cd0de11906306860b11a10d0e5158343182d18fe43389f08ba7168c3f0439786c60dbc1cb444b8c0a1f8a213c5ed0ae90e5e2e98bf886870d8c5fc42599672224c28188948443026c04c8b9c821718144b540bf8afa096a02fc4270176042c12c864108160d0c05f805f0c0a109c05d810b04b219042058343017e017c226844f0f961e8c1cb822080bf168c2d3863f0926112c49285ef0be22f9c0a48b0d093a305c291809507562fe45158c0b00be0f5c19d463f8b4617bc3e4863f0cc70fa4253463f8b4603a2113c0a1044d0d0e1a185a90b4623bc227863f0ee5109e12c85a7084d1986302892a8c8309642d385a90b461984331877511de190231fc63f0ef1198e12c86610b4e02f4213c707084d19862d385a90b461d643b187530c0a1d92264cda9099119063bc899f0c7f16a42d18781072e182c3bf46178c0e25d212cc259054e02ec50e45d397ce01342184259854e042c5df82a7021602ec2f785f10b46169c2d485d305ea04340df8bcb04b22cda2e9c2a70a9b02ec088454b86e60de45ef40618426018212cc25910f1149624a8b03092e1274609452386fe2f9a28fc0bd1001106e40880bd12c50f4e2d485a30b4e21e42d28b7d02fe25a450c89b682170f4c08585cf0836168c2d3851f083a249228fc5f1158510c62d285a70609106e2e7841b0b460b0a20dc5cf083616942d1844b086211564eb84538c0e276a218c5ef0b46142c00989c6883716942d185a712d225c428589288687168c2d4878082170f4c085834284fb0a4c13e4407967e1f221a1c40708360d0c2f8843102aa1872218c5830b1217c421b81510c3910762f7801288371694218841d072e106c3e684398a061f3a20ec44d083a13fc3e144318b4a169c3d584ff0f51109e2d185a70f5d107622687c48837142427f87d4868716942d183430fc213f43e844078b0616241a38b5282170f4c2c18589021603cc21b410b880e019405d84310215101e2c4858316a50f4e05d85a30b4e16a42e7888712ae02f43dc8809080e01941e944078b4617bc2d388b70942053c08f43d396c6047a1cbc5ef0d550d0e2d187d6867b109c2128bf485d7171c14242b3847a075c15942e78cce053c15a42af85a20ab2146c18f0a6e0cda115c47515d5069e1fb81a58b9203d421c41a38b4e178c23485f883430694180801482f30f3c237816b809608720b1cd6d07e235d20b0c2d5047e0ab2075c4b9174500160758005026a33720afc1fb01262184346822682bb14d415541598a9e195a08fc5f10bde) (q (ReplayFast.packedGroup 6 0x1694158859b0b2a163c10d406b80d600524b2c0650532073a4aec5a50bc212cc49c44d1852a13424a4c965088e25624a2c5c917c123ee22788fa927f0fdc1a681a4896f02ac06c80490ced10165e882b10b3612dc202467785560cdc1978676926b0a4c369c237183908ae19486d304551a160138677063622ba33ec2ab063619f22fdc3eb14f217ec34247c38a1a26ca3d4c7c3089a1ea2498c4670bf10ade15e82e1056d02d617280b490fb181443e40b5816a0a4c47fc23705e523c6302860d13811ec63d88bac90fb2504404c50713a11f2e4bf89988f6313fc286856f8c0a251a0abc5270a9e15ba035c06b02ad0c962d38d3d171d0996192838f007a0992154c2a912b91c860f1820881af035c390479788ea1e5c17b821d063203423cbc47507f634f4068832b04c912ee25e84ba8b8711dc2cd80c705ed12ee2cd84bb01a20bda0b5c16b05ed086e575821a8b6f1eec22187b08a3f054408744c5846e2ce21a2c7bb088e1f2a05ac61309fe142414785cb016a184c286851f151502d6309850909fe02d4147c60513c502d6309850d0b962a2c14980b5035a171c2e58345051e289205ac6130a1202d43028994816b184c28685cb1516173c28c86130a1216dc14985c3035a17443cb812f0b8e2d3c26287ad0da21efc08c8ce5029602d414044c5847a0fc45f284c510e5170e30985090b862832403c60d13791ff614c87fc8b0b17842c2451f8a3e23fc25c85568613122c55a40ef80ca0a6407781cb0506009c184838a9003276435247218192009a374c2930d6b0194350c0f1021d195e170880681df093c07746138c16232a2e1c2c905262ef228cc2950a3116de1708293150d0f563028816851f090c14783d501560a0228fc1ad161514660d684d185ca134226ac3f1017a1c8420744d181e209ea1eacb4318290b5e2f9821c8577091415e8d69053e064415d83bb015a036a0cec2a715ad04e615386e880070b0c09d894f11722c4c567880111e2253c49f81390006297c49a4003847e0b5408c8e1f0d6a1344001893109060fd46bd4003879e1b5c05d80028273200411f82d51252135449a813910fa147c0ce883b1622097c34a8bdd1c3e184c08981d103ae20244a4419d833a09de14385c2833b135449a8467058e178c29985f90b0e160c2c4813910fa08fc16a85b718e21a5426c87370d422f7413b8e1f0c26067408981d101c60b7c16b8087126211ec1c8817d07e20f543018519128a14ec32b89488273135449a85e30b5204e226ac23f0b6e04641f98e1f0d621ad42c084d5095612b4336894517462522589c13b05860b2456187a090c70fcc58986a48483153c35d413b8c0a04ea090c531024104ee43182c282730b1412040038272000c09d48639182218a3bfc48b0efd23061f488c093bf1814431443593be10d2621c2cf00f611e40a24a5f88d20fe4103814f094e0b5c1d08a5e986708c46408a449517181454542c38e1a0b0a5d6c60512812b5e56b86da95172504545894c8caf30cc32b451984b61a6c244851917592196188886498830a9c2e14bff8b4e2ffa61fc2a705e5276608c89d8987b12a428d451d83ae147205cc0b91202009a148c23d1649035606a829096232c4443e4c3b859a347a49dc59b12752c460bf883a90bb11dc58880cd10ba0ec42534a19943209a2209c4cd0afa104a61cc3f3162530de33a85e5019530d62698752986706d427d45198a761462556c17f017a360436e86e108ca136412f82610afa2ab23e0c4af0f812e8e1c8815887c31c9c5d1870287470f841d180268a3f147c4944c3186322a9a615c2a1058a0bba353c5350d4d30a629586a788e21a9a609c5310bb51c7e18984ab0e3d1b1e11b86c697fb08ec4874bf58a72083a449c46f0d55135e37c870317ba135c26c8892938f24dc28589c697d7156419a413382660b725e5c605120d217623b82648e63181442e413182621cc238cc91d0a1623c2098c719026e04c463d4bbd85ca0bba5d9c5f105e92e8e26b81fc90a721443028852973f01040334b798a6a13e2209c413017a1c824a5c605129516ae2d785aa96cb34f410d49618c0e275a202c0d10445100e2f185a107c31014201802687930f242b183e0887f25844e38993087e25c25b1c4430f5926e621280a892ff25fc4dc44c1897e130406845db8b4e176a41cc44f089a20e23bfc3ff086d1d863b080bd0efd2d5e4118607103d04d64c980a78c0e265a039c85f10d213f442c40338066024c0fb80a7026a01ca4efc6cf0b8a10da041c02d01051bd612987a08a7b277c29e429185221bd25a9c5930b3a13ca348c22b0b361a42471c3f711c526065d986a491c708746a781a68ffb019463747639062238c6f8428587ee1aa40d380d105fe087205bc12d016e008c1424689816a053434442858b9202d40a5814f0ffa0534142834c8b0b1e7401384c10b09151e08c83f313b21a92029c11907e6151c029418d8306063401346d787ee1b5a274c7af0ec602f43c042858be217ac27482848e431c8412f48c58c16260205ac0b5025916ae2d885ab11892d3630489968b7b1c042de88ec8eab12044d840d1818a034401340b3849e02ca1cfc5a70ea90b9e1cf82e6967f0264318405d879201723bcc37b0ef1155627685548ddf11d437741579b62055a043c235010d01d601580748693) (ReplayFast.packedGroup 6 0x5f40fe891c854721a4474886105462472067c2a1019d08e6189869f0e0a08e40be86548d87077c527469f895a2cd20efc2a1087507660ec81df00923552165c53d0f7d00160ed814d0f2a0012134c313147228ca0ccc69f03b5065e2e480f50efd033e1658199032e1b0c0ec80cf0f5906660cb853904d206642ce89508333065c13489250b3a06623e1c3f7154d0a8e151819302e51c864aa8449124d14ce246849e87df0fbc3fc422f8c56372c11742c1804a08cc0c6853305821c823d6c31b1701053e0a7814288131024406457b84b615ec2eb47618ec21eb23dfc5511a41035e2cf80d68b7b11e461b43c981420f222d7c5af0b790e5e1aa83968f6f1cc4547446b8bc230a2173c46b05cd17a62f48b2c85af12d416b46ef87f61bba35bc52f1705057e109815e803b007450046b385261aca1cbc37b072d11465be88371072114441e44b1853e12c40c98b170d6e1a7e025863681ff31cc07f82490d3d0cde29a83368f3729343cd45b78c0a16da3d8c5cb0c0a295c22189948f3709c41628ac11856054410f81b9037e35a4310c55716a50afe15f8933088624aa15fc449089e2562122c2450b5218844d48191057d035e12380d712022e0216dcd151a3e0b6c68640338066345a1fec29f058a167c1fe83fb12a5123e24786da8ea730ac0a8821e8ea32bf408880e0851f0ffc2458aaa82430a3c36a81208da32d8c3db4685817a1d4a33fc2c704622b02147c5cb051e293a33ec9670886261a088c1110156043a2b7c59110b634f2287c23b116111fe23f87ca889b2524226867e8a0f37040e4413182fe04c2154ca9f05510c1e1838976890701941538237039e24440e6438791aa113445f42b1848e2862155c2a70fe50a3e558812084370f9c18f80570da20e1a090c2ab0242086c2e582cd03260a3c0b142ab8436120c15882aa8907064c5d5859d1b250ac646085310436120c5ed8adb0d0a0a3e1248d9284370a3c10d870c855704843d8421b8a0e143c155828f0c0a14bc237821b15b634f45e882b10f45143e14789de8a0f141c27f87be8a0f04842b7828f8a1e19f42838121051d08ae29a822a8cfb19f43a88507055614bc237821b15b634f45e882b102421c8e30287d88cfb0484286887c85570aac3cd870c855719f409080b50a1a143c283879b139a226c46f896d0b4a14dc0c7828d051208ec22782ab0b2a0c4440387230ae22062391c0bd0e451e6e33e8533024229d2241c121090519f63cd867d0e191efe090887c8f37048433e850f0a0e0a3a33ec67d046e0af417182f08ea3141c09088f08cfb04ec283850f02420a3c46089df0242141c47d81210cfa120c283850f02422f5c403467d8a0e048433e860d111519f609084830a0e143c05a867d100e0a24643853b0c1a257c4dd8903109a203c0eb8873017a28c4188869b115e122461e467d8c1a233a241c60d0f850486090813b8b9604ea202cab3123d048609085d1080a120a334c3e91259199e1fb84751862034606886a886930d241034661891e081a202c4050242174625880ee869305541a4440591821434398412182421ba42e884050326101409085d1053e2c3c16284b103b2076c334804b0f362bda2e8c5cf02421c34330817d0242101425885cb0a1e28943028a4f0ba2199c47b87e3033a2082333c3110ccd19865bc84048243048433085cf024210145828193101605f41888bd70c0a174440188f710fd048633e82370b9604844fc47098476135233ec405101614bc2d2867d10660eb44bc467d846e048433e46b9847a135233ec40510162c140c9844f06222f5c2e586050c1a17445378a9710e6241a281c6050c1a235225bcbe5017a30d434e4405880a1c34241c50d0a1e232a202c405046e048439844058b96143409d4403857a2b0a1a4c2a711fd0c9646c8894864704ac27942d78636199a057c0af01b509fe258886f05fe2bc213cc1cf04f20722125c4011289058e29a867c81df0ca433340b5816a172c49a83030c1624d405a81630c7603bc1918709126a02d40b1863b01de14a45e885e115b60c94147411382260aca0b1c24b016a03bc49a834904aa058c225832300ca20a425a83fb1ae1092e49a8709126a0d24147416381de02d42e483f702c60c8c35c875105ae35c42f984770b3a101425b896304fd058e0778935016a058c3ea85070f3d058e471893f0be62f42077c60b0a0603bc05a84b3051a269c49a86050fc60a6432b871712fd03be05a863b0622269c0ca852915b612cc2f0824b126a16942e381ad10de0ccc17f879d17aa100c07787bf0f6e1eb43f184830886058a374c5cb14ad15c62398d728a070d2449a86050fc6278c28386e912990d2649a80b50aae15fa125c5cb016a24d412583038ae22892125c60b04950a0e29b8d5e84970cbc05a824b0a0624d41a48551051e173c12a87ad0fc61f6c2a4829315ae03743b08cb4849717242d285e1096614a44d3863b12ba0a3456d89b3181e0a0c181824b0265140e3fe80b5126a0d24281828f0e13141c38445038a06143c2b743498b4a12c40d6857f0692022c49c89990a52155a4d9c195030e009a4ccc4f915b60654013498d9a7a0ac24bfc559181119de19083e515b218ec1c3cd6b070d0cbe49a8a6885af09ac155859b05ad0c96258832f06490ac6068898c8437006c197867717a2))) (q (q (ReplayFast.packedGroup 6 0x172c0f7850d101116be21085ae87f70fec61840b98dde02e22cec1330ba915e62fb81168ae718143ab453f889e114a296c5730a762fda28fc5a70a3d111e3e384470f69147e2f0852d000913ae14a865689cb113c52b44cb8c161d8225fc5cb172505e623788e302f112e63dd84490f4512c61f88bfa889b181422644a58c161ec2251c237149d120617288d0879f18142e5860b144a295c229882082f30f3c0bc83f711ca251406c410d81ea0432235c60d13be11244c24463850e2b5a0ccc2c9033110364d7840d12e5114e05e85791246175a1fec60b0b96295c1618a25089e0ff2151c4670d81020604084a0853f0a9c032829f05450ff630283fd104223ac39580bd14d910f60998a2885470a9c03282a2853f25ec14f441f8dd2113c16143fd8c0a175c10fc8eb05122292079c0f3043d0eee448828911a90ee62e58914873f18343058641051222321cdc63f0c290dde1d087a6841b269c09041e583ca083216dc2db0ee10d161c880c085cf0b9c3c9432d94ca25a217bc60b12150b9e223879085b71db4223876a854b16e415242cb976a253a162c32d04cd0aee5cf81c8856305340a242a5867208020c5c1a903150a8628089be853f17dc250426b8b8e06b43ac406780ce0502129c60704971c84221844f125d076e0aa86bc807f01f401f41af8a5606ba021c04b0086076a124c6d10fc1091e17b86a90b220e6a122c9131241080625584e508c6132a0f7c947129e13fc4a041df83d218f20edc3e50a56177a0ecc4fd0fc104762f0811c8397178c49841bb81d612e40ac854f16cd06be2f085da833f215c4d0418b83d22faa099c1330315066646884730ae205340aa81450766128a0c9c15102aa10f20c8c297149d062e162829f0cf2294a0c2c609137d05ce24088dd0eaa11f44cb41678c0a0d12011c0230495000e0018133853e0b1423886cc825b2164285886880070a7c09685c1000504b65268a4e81ff090c6ca40af81fe02bc1be837106ee317208ac8c90e2a23d408a41238bc212e41cf40ff815e03fc1b9836b18d503fe63083791a59035e5b587708163008c1984003854a2934001829f01610326476860911a502c656b8a4e815f04b4057836d06de31b2057cc6906ea34e2001c29f0192000a053c6f504a6035a01fc475077d00162378d5e80070b142d48255000a178414f8003007e1f9c0b981db0b2616741248247007a250c0578ac303be029c05880ff03d2048a07fc5f30a520bd436682cd037207a445b81668163000c14f82c5007e1f9c05881b505ea036e0dc87068163029c14f803f0b521f9c2ce80050bc2164c0b9859f0a5604ca053c29f058a08c417a403f800600fc0538003949a000c14f81cf0326062c002829f0ea606440c280db01622d7a06dc331060214ac01184bf01b60b72058c0b108d60012058c0ff06a21d4c05888c881ff000c14f81cf0ea606ec00282c509620a7c0c881850316066407f82c2833312e419883010c7a008c06dc1e901b60eea07fc0ff031606443b981b500fa0ee207fc00508d60fb2001c29f0ea6001416280ff182a0ac40cc817303b61f1431b801f0696000c0afc1af0395000e0dd8b5b1192000a07fc237053e1d4c07f825503261e540d882a516b6057c1668c3b19b234341fe8273083d057e0028753054a08dc235815f07da1e540cf81b50972064c2f087d70c7a0ee42758245040105965cd863c82471564091833482bf1e7c30587a0825b34bc695837b18bd00ce0258330800b2934002812d054a00ca096c00503be074a019c7dd0c161f6a002c2c50b520764002829f007e35a40ed85990b26167401e80ae800b00142e581d916b6048416282550f360a7c07f81651642057c0cc8193030a062c19882bb16be0b9c01181ef033e036c0968d1502ce0ec46598ceb036200cc64f41658b962d6c0b283511191090e305860510d5076600282c505421d4c05387e70c92091c3cd81d9035e071a0ecc2a1058a029c0ed8173020204842e58255037208c40f68167059622da0b3c2431a3d029e15082c5037e0bd2002c2c5000a0a1c0b380a70fce19240b981db0b3a076431b8b5b003e012c01e826b00060d2c46441d9800a0a1c16280a702ce07645c385f305de045c52741d983b20b2e6158155094a1eac25041d9800a0a1c05387e7058a076c0ec81730202059c45b82f50b2616642cf82870b5209540dc8a130c420b34121ccd91a1a09cc16d41d9858a0b2c00240a78326059c22980a681ff0b1407f824303b1029e5ad80a70f41114e162800508a606fc4ea4453800a0b14143851f13890ff66368615193d0b2e14382a38a3e0bba053c0a70fc108e60d781cc82cf2b1c002415f809601340ed41158e2a233206bc7c9088a1ee2064c475058a0ff455382f70632032406b895280c3059c0af8060800b001408a82a516b5045615282c3053e045415282cb058a12c4053c0a70f5d045615287e0814f029c1f886f3019f181c3e940a78c0e1eea002c6c303be0b0c150855703be001405380cf0c2e11044cb853f178a1a9a067c2a103be00140538bbb0d4d029e52b82a30882029a002cc2b058a0a8417a81df103e264c4b889ed000a0fc422085b50176103c36e86d908ca04545ee8239019e275a151ca5705461bcc22942a387e2029a067c2c505420bd44f68225019e21a41518c150cae) (ReplayFast.packedGroup 6 0x23ba161c4b30d6d03be25980ee84ff171c2bf81ad0aae03f413f863a81cf11e407342c1902e226405e896a85432e6c1de427b94f6133a134c83f017a1fb207ec2e501fa09ea040c2870da60202126c1190cf5087e49086071239020614b821f010203a211ac297050e128c60e421f843e08d4143851904ba1314126425d82661ff456b8022849b0a1c11a85190cfe0a7435a80810266093426182cd144a0b0c150817f04ba09a443d424d89860b344ba896f12e224a42a2824c854b05fc31b424d92de220c41f824d12ad0a8641d88470e3e217a148c8a309fa2272132c4ab0e7109764a7899713ca1404134424d82fe0a92125c1b510560efa11ac2870346087e262819083df0b040134185830a27920f2c2cb13c906f61508936835f14ac1bb40e38b92038c0a5877e824f14c40de408181020a1c369827081030a1c09384710101004e36a8471057e004c36641a994ae20844ca86b9123d068e2378081810213440788486833301240cd41278b9613145274115849a06a44fe40d38d2e1abc04e40cd80f60b3c23c86f103de0512043c19b02de17f203ec86700e901e6099805080cf11b409483a280a3019c02881210a1a172c261852700ce0144002819d0895019e028812109fe00145348241189e1c8a028c06700f20a1c0028bcf00a101e6002807908c6019a03cc00505922b0c1cf8067800a0b240d185a700fa199429c81e514d201e4093806680fb068c2d38005010e01f40668789075e0ec42f48570819b068c04386d7000a169c42e82c9035e1b5403c847901a6019c06686ef0f0a2d941a585910b36155c12540cd8346021c36b80050b4e1b5409d85e7033203341fd834a819b1b5406640d38346021c36b80050b4e217416486d5027601e403380d30dde028c1a7803b07661dca033c0670ae1034e04381a3000a1b5436b85a70276179c0cc83fb069e03365708114810f00140d180870c4e3614164807914d2019c609407981a601e2043c087000a0b2430e8a68810f068c2e58087034600142d384790592047400282c90346033412e80bb0b5608d42eb872b0df629a410f8531101a351c432425d88f22462066c1a3000a11e416480cd1231092e0d584fa846b172c173844705b60a443bb421f8d0202fc4c0883483df02b44cd41e580f611e4076814d0cdd07062988d448347068c53481a3038200120e5c58d14690706298847905922ac425f8c23184217e20d1c00508f2068c03d8539059219fc5e38a448347070400285cb03461e241f2841e834707040d181c11451068e0d1872b017e090a0e0c07d0009068e30285d70b6216fc417407d893e08dc03e415785922b0204ec6a5113e19ea03ec1550fd5001609980050c0a01f430683ba80fb23043028005006f182c10f40198a5611d43e186a90cce13040c181e4800b04cc2e580050a1a006401b870d0daa293a01bc235013a04ea00cc019000a048428685090b96130c3028037156209040f740378c1a272200cc005024214ac2868471003204ec1f2831f11c2099403e4019800a048427f85090986181430b8019006e229443589af12e6173c556403782420fa40ab8ab10b69006629986bf114a21ac4758973049626540bf8708800b04cc30285cb0612001400c8539058e00dc043cadd149d00de23a85a70c1a2a5c2fc81a3120e2774204899c803300141848019010e00dc56e860b0c1a1904524884e806f00640438005006e1d92043c6050bb6001618484750b4e006430283fd0a720b1c002867503961884305863f047607042d880868383182c33f87e2810f1fec0be85a70a72001423a84ad046a14b40e080870d360e5429d81d104ba0c444d5463f8cd223aa310c9dd0fe221dc444840982322b921fec3fd06120064302860b08122b744758a4910d51026204823b164a0e1c1214409905e0a4445a43fd8612172c512838787d22fc2184c3090032172c20489f90c0a0e1c1fe8a9688131264184c6210812006430285cb117e08ec59283091081188620480190c0a18fc3fb86210c162084296867f0d361d5c39a463f8c0a0ff431f46218fde29243fb440988e2172c3318a2487fb08ec2d884ad18e2114c34d869508ca10241c943098cfe1d5c39a8a570a5a1a6a01bcb250c1a22aa00cc6050b96006429c830908ea0ff440e803715ba074a01bc5a70b96246c3c582c71abe072c01b43fd8612006416381ae8613006431083090b96293c1fe83098c0a19a42e5830915621e921c3c7f7070e114c45f4621803228a42e5866914dd010e0aa849e8033188453486210c9a192455c84750b4e18142958833048614ac05f817f0b7e182c395891f0bae296c18886d700322db4021807d11c116fe0bf85be8c9b1884534862107f9092e36a824a87fb182c5a386d507f9192651486219182188424c463f917e14fc36a88ba8c4318143af817f0c4114b61638539046a0fa4296463789ae1c9a293c2410a4e18140f746218c1a172c281823b11521fec4e082410f15143e11e850e8a8705ac0cd45278a4e08dc2a1461790360904410461583522d2a2f9c5270ef90aae11b82aa8483149c12045db8c1a2242184c5cb0c1a29c44fc83bb08a50436099849881c31934367830880470a4c0868c6f0046018c0704035846e00d22eac29305ca193a225c5090895014630580510f190ee630283b88b6b)) (q (ReplayFast.packedGroup 6 0xa2409982ac81d303a420340d5855e230406a8605031d0abe06a86050c161d320c7c60d0e8903566be80d51182063c3a540d59afa03520c7c6070e9d03563a786090e85015e19385cb14e20abc06a8605031e172c3068a4f00ae270206ac18f01aa12642e5817f1152183411d823d05f2062c15f418f82660c9c2e58a710c0a01e40c582c9016a004c2e5849902fe02fc3068a4f0e562f2c192823d031e1e94454878b0e8e2702193c60d0c0a04bc00280b50026172c09982cb02fe293c15b8237057e08f415288a90f1617cc4e04325816a004c2eb857b0aee1cfa18fc0790e6104c60988a70863b169c3b78bb8861f310c118814d0fd5093e0468661149d076e06c80fb0b92100421b829301f6093c0ed421b95062a142fc41678e0216bc4cb40478662011c5fa414788820c3a087c167054e051c224831d0436059c1038153021e019409d4147843623040a340f182ce0a5407886a105ca1aca18ec21b1182129210dc44d0c0a11ac302860b0c1a086c4e4430d9182074a0b3c60b02ce18142db84b911261f8a184c23110a907660ec87d50f9a14240c24307809a1672181c2af03090be603c88d285db209c03c882c85cf182415f42e1874209c434342858b5a0a1208ac2990229059600d816481af0d5406b42db91822b420c4c60703110b3e29f8b3c84d711ec13542cb893235f444742bf979635f448242b994562fe41ae8be6856313a40028842855f004c03c40d581aa01e2156c8fd1afa1e0214ec4710ce90a5e2fb8ac285231a042a488a683c7078c43842858b6616e44cb4267896a099a141c5a5154509fe00980790b990506009814104b30a1c21d825901d3230407442598266004c1dc41dd807602b20cdc5a5050501460098050803f009400f819a835309640d44011813207740178010847f1ecc610414583ae08fc0a2427b88ae0e9213bc6530d960be2080c0650f65037e22f83dc807b02ac01e810101bd07660ec84390fa1076627f81d884e32f24248426f8242061206fc13301bd097654d8a990bf1046e08d8644831f08f40bf872703ae0f843fd86f9044a0a1c5ee82af05d9058e16b89b302c505762d28537046a063c0ae82c704620972135c441115909a651688a284bb17e41da820e846b16541464185830a230411a42578b4a0c22129c1d1068a117211ac9e10c0e279210ec5a504ce179c2d041f18aa207be69d8bea83c71fd405e88bc837b02f413d41a98522225a0d1c013064a275a0d0c09711ae1d020cfc4590a25064622b8490831b09a4412418b85c20af45504189929a35f44a54149947a1a920a2c2d5055905063c786090f0d018626d8060815b05240a280ad06a5015e0bc80790b8e062403c85c308ee169c02b831f06560c645ea893b1b0a2e3c2f58141034200ec15840578b4e2a9c2cb859f07f224ec1868056831309ac03c4179816a01e20b7c17300f202c6058847f131503f60b78133033503ae38b80c081cf02f408c8a8d146e19b2071c17f0c71033e2d280ce80330fdc313847507f6221c32c8aa702d626dc05d83110266223c07e802701ce204400c817d031a05bc071817910a2234c34d823b08ca133c36289c7037a03ac4e140e787ee19cc3e4401987f611d41fb816b01fa009c099888f154e0c4432c80bb110e26dc09780d900321be43818bdd09b2039c42882c70a720624469879d0c29062611889cb041207440f18161120905e6071817881cf05fc073817984be08ec469401987f611d41fb816b01fa009c099888f154e0c4444389b70c4e0064428817f002e271c0de87050b8a06ac4e1854f0645006623a83f702d604cc07e865901b20fec0138aa70622221c4db8627058e14e400c89c3101a271c0de823303de06ac2838107038d0066163847507ee05ac09986590032036207ec659018a1f22073c17f01c7004c2c28ab71385038615f8b6e816311fc0cf401b803602c2067c5351a7d02de1378b568167008400d819a802704cc009401585a20052040c5a501cd01be2b984e8802701bc13b801280df01bc33f801280df004c05980810a6e30341938189051a163c03740b383220204143801308e214dc0c785a514fa30cc39e8d5e8103020406787ce80df29f405981f0804711bc4c68d3d063a0872009c0e1046a0a1c0098ad70ffa045428c80b70045004e11a82870daa1b4c1438481046a038403782870346038c129801281c708d407080e3050e09fc173806f0346195c4c885cb060618143058a570352074c41089e3132a0fc434282570f81038e14386d30102184c03740e1850e1b4c138806e816f11bc142406f846a0a1c0378297016e038c33b40b78da62b5c13f817904ba03742e084e90b4a11c429a883301c203f429e8551153a17e405b8ca505722d5c08c821e81fb11c42d28535106612cc0c580fc852f08d403788c1050e1704167406f850e1b4c11a828700de0a5c165848107ca2b6429a8321060e177a14bc06f052e020414389d70d6a0204067406f846a0a1c037829d05b50c262f085290ae10a760d1827f053a13ac173853d061214f44f6894f114e265c4f28975124227ac0f2897d0a0a0fc411e84af07390c264c7860710d2264c45189e113ce25c448e84af03ae0fc411e871d07290b9e29a84eb0966062c26842db80de0a74167c08108a901be14b87e5052e01ba165c5c715ea) (ReplayFast.packedGroup 6 0x10402c813b0b4e06240d881b9036e05045158a0f03d2004c00e815e831307e402c803b06a207e40078059027616942d18189059a137c11981850a1a21520c4c189038607e400785a50b462fe46168b61177e138c1818308831301042c385ed0312086c0f08a2b008200ec02c81b5142e04ec1b081a1074e287a10dc041024228aa0c4c1f90082016401d85a3030a0d440c441f98b0e160c2798ac9028317b42c3803b00b206d40f080410bde06e40d88a2f145627fc1258121008200ec02c81b5143616942d184311092285450384c70a2e274a020c2310082016401d85ed036a17bc1258431076e01c413a404180b204ec0208bf906ce3082020c05902760df41b48bf2801f016409d803b0b4a161c2c185a70b5207cc007801f037e2b2c0d88af1069e07e2007c1f30076003c02081410436086413a8a1500b204ec515827d86e2288a13ac0590076086c10c813b04930924137c37d06e62f9a124cbe306ea308211fc031005e2c8a10dc14100b204ec0c983b103f30ae40f4c1a11212285a0d0c35b06d228520c9ca6714aa0da44f7414180b216942c385830b4606e405784f702820ea40b28a668283160c2c384f700b216942d185ed02820b342b684df03c209ba0a0c0590276299c5fc83b1032502be0e181b900b200ec2c385830be217b41a581b506a20094279856d05de18d417181e88083003c02c803b0bde17b40208141015e06e40d08c1700b216942c385830b4613dc0b240af8282003c0208059027602bc50f81eb97de0d9c6084141801e010402c813b02821d6c057c059027610c4057414180b200ec2f785ed028206860da8431076d05060dc80590b4a161c2c185a309ee05045fc8165846e0b320a0c05902760d841af8c208083016409d803b0bde16942d385ed14ba0504528824b077a29541808363066201044f7414180b204ec1b68a6680370dd41b68a1e801f01642f7803b0bda01c40f9814102ca0684007824b027617bc2d285a70bda2fbc1b6837b17b2006c50b400f80b204ec0f5800f17b20dc45f941eb80b200ec2f785ed049506860b2807100b200ec2f785ed04962fe20b7c36b1445059602c813b066605941b4835d06c60d9c608800f17cd0596199807100b204ec0b2816f001e064e5f38359184105be02c813b0bde16942d385ed182e28ac1ab801b17cd05960388059027617bc2d285a70bda0d6c1b0816517be287c00dc01b003a0104150416580b204ec1b2835b06662f8c007c0590b0e160c2f885a70bda00741d381e903d607842b682e305de06dc007414180e2016409d803b0bde16942c385830b46169c2f681410036092c0b781a106d200740c981b9008213dc0b28b9b059a04841de81850ada137a0c9ca0703f227fa0a0c07100b204ec01d85ef0bda0504125819302dd068659b81f91709064e1ac8b7f03f22cca0b7cb2703f22dd20a0cb2303f22dc209fc2a9065903d612480978c1603a202cc059027e070c2d18355007603a407d8b0d145603d404b8741092618b422f83e5182e182c1f140fb8b4603a42d280fa827f168c02c81410b4a2efc07480fb816a01e413a40f58b46169c11f405980ca0d542f882a705de0b9414f82a7046200ec2f785f10b120bbc0aa8151029a042416f80f31612289c56f81a100b204bc6cd8a6281e716942d1816e807708dc2d1803b050e0b6a076c5a90b4a168c051c27f01d100ee2c1858b0076028c13e803b05d203cc07d80f5084217bc2d385a9027e037458f80ec81e7028c01d80f30b06162c14082e905d5028e01d81ad01e500ee07982370076028c0d881b7163a283c017821b03260d1c16283ec8327028c0db85830be216240c982ee8437283c26d842105622edc09d8341068e2ec2051c58701e62bfc09d803b046e028c15382c507da0ac2051c58701e62bfc051841d0b46169c3b78c20814700ec11b80f30b0e168c2d38aff027610741f6876f18220dec511403b846e03cc2c385830b4606e40e18aff09ee2efc1838bed04360c7401d80a2860f04ec2d285a7058a018c1f68305176e0db45d7421b8bde16942f885a30b4e17b42d480dd04350ac65df8bb706f6283a079c2370b4a168c15882cd01e60762158c3070562168c5df82a701d10d162d185510a7a30b2183c5a3050e08dc16dca4f058b17bc2f886cc81e7019407942b1846e1c442d282370c2613fc03c829300262efa10dc2b1043506265018a1709c628ba09dcd7d0276253c16d8188852b06541624265889e2cf211ac9d7103e245c26a422393ae282448e891704c903b60a680ec834b191415f40479596011a0cdc2a71366019408840cf8b7212c2064c503019102764d98b78802b1a5c35280bb08f21abc16480cf01460eac00a809c832f11c411a819a81e3172c49a8a4f126a062c30580b5002618140d2829501e2065c56b8689080a339a078c9350c1602d40098b4f01e2175a0d2c6050c1624d43f14199948210bc0d241718b4e05c418381990445035646089f8809f0354027432781aa373209fc13f17710c9625e8af084a72f74375811904a6194217cc8d31186111445c42f18c0e0ab2157c23b0d890ab61568d7d13610ab6306899d11821862131c26303f207ec5b44263962a07dc58c413f80be2a0a09bc5f105e102464cf8263027d020e04881370936020a0c7c4e9016a0ac20a0c14101d2)))) (q (q (q (ReplayFast.packedGroup 6 0x462c385830a76085c2b184f1045200443468b370c360e5c3184007835600ec00d80390bde16942f685a900a2001c2768c17185a004459b8045985e01141e040118ac6085c008835506de2f9c218876314cd004601785a30b52158c50482170b4a2284603817f0c5a275c22f860d0791001e007803900a208840d5803b0036136c2d285a9182e2fe4564834300820f1429d8311185e001c59b802f180e188c312865b07b2015460583ab01ca2e1438780110d920602028c01b145501061a183890275002e1078b37075600bc6038c0b07ae002a01dc01b001e2e9200dc01b001e06cc5d9401b8076003c00d8a0b00722e741bd84db16321de431581ad08b2016201dc00f003600e42b28b9c8053003c2d285a90356073c61781f300ed006e26d8039001e16942d4803b0442006c2af8569183613b45f7836902760e240d58041039e30bc0f98b3f0c46189432d8e0700aa30041d5802914b90106143803917de0da409d8389001e0884027802f0616197c3128c011c0e0eac4188a5c803700ec26d8039035a006c1aa804100a2085c03f81b300b2003c11084db0e16118432d862d00b60c2c004804f167600342768b2680ff014410b84db007600e400d8355008206b45db807f17861c2c23084ed0cb618b45d8809b00120032028c4db007600e400d81ad00a101fe1aa84db00b101461aa800f0442014402cc51300f21442028c5530799013e59781b3176d01062d285a30b52068c59f8051033e18aa00dc5a50b4e04ec00d836906f62fbc5ef830509da10c40268c1b14ba0104597403b807216942d38a1f0ad200ec09d801b06c2285450b8431060a13b44f7804d145e27fc020c2170ec500ee01c8a1f0ad2288c01c85ef0b46169c1c684a7087d00e600785a50b46169c020803b00b2013c1c580391416288c09b81c900fe17741a38a2f0abe19f44eb407f8082003c01d804f0072282c09b81c90b4a168c0af89d70abe15645174039807601640278041001e16942d1803917422c645c884c7039e01fc15381d880ff0e2c2d285a30b4e0d1c09640398082003c0e4807f00b20d54020804f0072026401d805b0c5611641c585a50b46169c05785dd068e03ec2af8b3b17d2131c096c3e5027d03ee26d83550a2614440d68078815f01641aa8041009e00e404c803b00b618ac6e587990076057c2d185a500b2013c1c58041001e04b405785a30b4a275c00785870be217b42d4820910d2245c07d8b3b0aaa0ea416e415f8b0e17b405a81ef024104b62b3803a815f34ec4b281d880ff01641aa8041009e00e404c803b00b618ac22c8dcb07162ccc5f184c700fe3014057812d02be157c6128555134a14540088b7e82bf16942d189d70eea02d469d8b7e825b0d5426d85dd0a22157c612407f80822ccc01d804f17c6131c02c83550072026402d8625082e0bec18a407d801e17c4145404f809e0e9c602805906aa013c511800f17420104599802f180e188c32d837f17e600ec17e8b0309de136c2ac8c24809f01f40968041007601641bf8355001e16942d185a707ca0ec403f804f172a2c64017833b0cbe108421f84fd027d013e03f815f164e28ec1e5802b009e2c0c10b84db0ab22cea0afc02f180e188c31285211c0e20c452a8b0307960bf426d84dd0732300c535407d825a01641aa8041001e0e9c1d88b2b173201f452c412d825a0e9c50d412d80b20dfc50b82fd079601044ff800f14160d5401d83b113de20c4319862f1bca148437b8055073228bc26d8c0280b300ec020800f0b4a161c2d185ed02760b340e4805902ca0e9c1d8812d03c213b40c9815f118d059650a837d17c504b62f6800f0be2083c2d285a30242211407d812c82bf003c1b4839b172a07ec593413793fe131c50a40fb801e098c5238a3b03ea290a07ac53d17522cec0fa8b88815f0104047c00f039100ee6108a2b0076023c0208355001e2e9459b8099005e016c3118dbf02aa05440a68c27157e26e4571403b808228ac59b8c21007604ec007837306ce2f645ca83b114aa07ec1cd40a98276169c13283d2811f003c09b403b8bde17c42f6813b04de20ac01d84210096017c12e407d80fa20c203fc00f0132023c5234039847e285401c89fe8083161c2c185ed003a0104026803b074e06cc27b87a70082013401d801d0366168c2c1858709ee01fc0c2855109be138203fc01d008206cc2c18587009a00ec27b83a700fe04842a88bf916c230b4271871080ff161c2f687a68083050407d804106aa007400785ef0b4a17c42d385ed015e148c5158ba5184200c404c80f504ba06cc5b08213180e188c3158dcb00fe36cc048407f9b7e003c5d28103157e06cc5b0809900fe2f4c0af80a9029a2b8a0afc42502aa309a07ac0f502830a9c00e40f59842017c21085a30b4e03d2057c38b008304ec020824914550106020813b00b30dd413e4041827628541378be2807716942d3837f060900765d9800f80b200ec020801d0276003c0a0882b04fa285200ec03b003a01640a081b50bde17b40af80af0ada092c101863482bf01640a0803b105606d42f785ed076d05060a085870b0613dc02c85a50b4605940074141801e00740208059027600ec19f81b9118d003e0078041037228aa007c04114562d840e18231177e004c00785a50be2168c176827305de054455f401d83f2) (ReplayFast.packedGroup 6 0x35f44608ae6800f14bc50e83e7155e0c8416b84b31bf21e0a002c605055900062d18001028203a2000c07d003a001c00280090016169c00085ef0b0617c42d185a90b12003c056800d027a00f416f84370202308460f80b501e5003e2d380010b0616240828107086e113454a400b800217bc2f885a70b5204ec0ee8265020e2a52004c0050b4e000400785ef0be216a4004815703b900261aa80050bde17c405d8143025e001c0078009001600a45d08b07183e304405083c7092a056c06f866a80130d5405d80010b4a160c2d3858907060e14219802d016a01e40a582a915760cf460f8be308522e5c1e88276800b001c00e80010b061624004801b00220e0c219802b000a00b66138c2117f2108c02f40058b4e16942d480b5000900ae00085a30b4e040454a4011803a006c00480070b4e16a400580110052304424a8b3d059602f440940298b4e102c59e40118036169c00085830b122a540068105086e1132006ca950bde16942f885a70bda1ea40bc825c8017169c0058525167a00440068a88803700042d385a9020e0372008c5a7167a110c000800f0b0617b42c483810aea10cc462400b801e16942f68ba1182212542ba8c210ad202d403c89b48013001c2d3813b04ca007400085ef0b0616245708009020a308460f8437024202d417080f2801316942d185a70b5230840c78a94800f17bc250400180fa00042f785a50b06168c2d385890012001c008813b0036002c21988e706220e9c1d883e9056a22dc5f98c0514c20f441b482fd01e602c40b9805701e227c4395862f0df6148440683988017002400083e9002204ec0038249003600440038009001e16942f885a707620bfc0198acb008e002c0548a61152a020c583400b9666002c53b401b983e004409d800706fa309a008c00107ce0022005c5a30b4e22dc210805e800f00242f785830b46169c2c48a27000e27d45118437084a002c25088b68017000400585a50b46169c1f5813f003a27ec24b8983053201e2003c009000e288c0078a0b000217c42d185a70bda16a4005842100be27cc0558b1f0dfe27bc10789ff03f61d7406b83eb0275002e2d185a70f660fac5ad4007800e289c00485ef0b46169c0818a23094227cc02f8b3d0842108c20588b7142e0dfc50a4007941e03b4005800713e5002e507854d01d90026000800f084d001e00781031765000600082a70015000600085a3012d000600e85a9001e00e400082210022002400385a50b4e006c10982a7045a1a3430d830b00b600b4018874115d229cc57d80dd019a024200dc00f04422d54576801b006200ac5a48a3f075618c45ac8b510c5a12741e186428037016c315862d1b96117c0348085168a05545ae400b801e001c0e640018002004409d8039071d000601c8a1f001200042b48a2a800317c400785ed0036004401c8a1f0012028400589ef009a00a40038a03042608a43458e070d26117c017820b07be01dc02e83c3000228bc50d84db134900be2d188690c1a0f8a014c5a503e607dc07e8a06803728ac00d8039143e0eac50d83c30012001c5018213002215a41ef401b8756002c02685a50bda16a40f980870036002c0be83110072287c0048007001e16942d185a9145607342b48121050e0a6450489e713ae2ff4474401b8072287c0048a2b0ad204842e94011800e003c0e483550b4a169c008801b142a00e450f8acb05fe285c1af8a22803700e4008816f143d004601c80110036152c608401b807200441aa81eb0b4a169c01c800716aa002417f843115960d3452e8061165d00461cb800b800e023a004c039001e2e745058221001218a420c800b025e003c5d0809f15e5002e0058039001e2e7450580071682088400486231b7e169c2d48011050e071402489a3140a02ac566861f155100462d385a900220372005c00f00722e7450582210016003c00385d90023003c1538b8c800b181400282c08017003c53f85a30b4e16a407484cb0b4603a40078a7f005a002431287e9025e002c55480a5018600340078ba0801b110c02f400b8296047a004c631001e0de45d04007800e00e40078009173a002c143804f001a07d40178b7a801b003c01c80070b4a168c0048c17001606cc2f885ed005208240208d3a801700e4004800f039e2edc009800a8013001c006801b00120044017c2931a750046017815f00760a6400840418532076201dc5a50b460762017c00f174a2cdc0fa8b848013006c006800f0072002411080070be217b41498d3b041200a45d28b37170a00bc108816900da089c28a868d0a82060403c8344805316942d1815f00e5006e006800f039d004669d800f0b0e168c2f681f1066a03d2006c009000e00e400781b30016004c5c681b300262efc0af839702da003c1108569002207cc2c385ed001a2fac1028a4b045e01d2008c5a50bde17b42d48044801b168c2a8853d1785002e0d9816d000e003c11c4009800e003c004816d0366283c00982388013001c515815f0b4616940078a0b0072287c2b489d70e9216a40d480a10be217b44ff8137122e05fc1078209075634ec50d82790786284410a8326800f006c515800f0072088400381f30076006c26d85f10bda305c0088c2d09da2fe41a18041001206cc005400989b618c431186250cb6381c02a800d181600241d5802914cd)) (q (ReplayFast.packedGroup 6 0x44449d81ad06560c643ce806b1696012c308406b822200dc19583190f3a06b42e38bd5025603dc149828080530cac088802903560c644404029806e044401485910b360fdc0ea402997ae11dc01b8111023e0bfc10c8d5b061e36141d383e9076202540358029039205d45808b53064612f406380f9024a02e208fc11109ea15ac7088bfe822300dc088411d853e0092088cd7d0652043e0698053008d043637e808308fa0212085c49f1449041e19c813a820b142c09d400585be0012081c2d9000904061d0800481fb123400240fb89160012071c4690009035e233800481ab0ffc00240cf8bc60012025c04b03b502ae6be80d48127313c012408998120182032c047054a02ac032804702fe16ec11e84af01121a642b08581151a038c05d83ee811305fc0eb823d0d061ac438981ff03fa2e9c594851d01260b4c0444079847a08ec03c40bf94f62f3426686e10afa2a4a022c4ab02fe08f421085b901f6033c09d85010dbe011405f853314ad033e25580fd13ee033c4608a56819f108425584db098608f412a80cf0d2a191412f8463014617ec06b40fd8b72108411e86f9019e0e4c05f84670d56295a07dca4f0b7205fc11e89f907e21b7c2808ab1027503d6304809e800f182400340f398820092003c0070835011e00380468067001c01940f1800e2d32076c007044503ae003823481d3001c0f140e7800e0be2072c00702cd037e003829081bb001c0c640d7800e09a2069c0070309033600381e48033001c00c40cb800e087a061c007122d02fe003860e816b001c12240b1800e1c62057c0070fc102b6003886c8157001c39d40a9800e255a052c0071325028600388f8813f001c4c1409d800e207a04dc00710e902660038870812f001c41f4091800e21a2047c00713d9021e0038920810b001c4cb4083800e272a03fc00711d901f6003897480f7001c48e4079800e22ca03bc00711e501d600388a680e7001c474406d800e1ffa034c0071045019e003882480cb001c3fa4061800e018418689c280c3001c30489ea80bf0a9c17740538a0204ea017c1d3005b2b14004c313001100ae29a816309f206fc0884025800e03a2011c0070269006e29a831b04cd00561fc8004800f0054197800708de129c003805304560fa43094015805a001e003815d0035001e00d802304da00540038a688047006c00a802301e21cac34b81330056183453482b7005e156a011c503002b18140338121004a017c00d88c100c204cc015860b031600544758b4702fa061c0ca8abd09b21cbc2eb844f021e04ec3f1848f00ca0a9c0114067804a017c00d88c100c200ac29480670c1601a401c818b017a119c4758725000901a6460860b04ae2082033c01b00be2304227813b143a18ec18b860b03361f8a012c60b0036009400a817d1182018401588eb10d6143c48f8aa50d2a2f7403389e9174e046c1688225187e1f8a033c01b1182247c012801502fa017c030802b01d60e4412b882101ce12dc00282a31329009602f801b1182018401580f10e561ca434b86ad0dc6182c48f823d17ca1914352882102fa02ec3f18a1d16f20a6409d89e3089e019c3e28d4f06220664206899504d60092033c86b0d5e27a45d382d111a1017e46086e8802b287400a401b80a6006c085400188e2000200dc01b00ce017c23980610056014c078872b00d20b2414988d1179e0b4406982f680d32be4033c01b00ce0184029802b016a114c1ea4067889e04ec02986d50e61018609985cb00c22892012c1290a5212cc14a8067004a02740d740619182043202ec471007100be0be805c800f00bc00381c1155d017e2e580530f6d01760d282ca800f001c017402b802600aa011c0230ea1014e03c85d500a50166147800480af0b2423c800080a7181402980570ebd014e46080530485015615a800480a701e405a801301e21cac05f843c80a324f4002404d888204ea020c0410195012618883130f7a04ea023c7b7008e067407440478092014448689db102a01544b480bd00b2001408c83f3009a011c2ff8800809b276c30389d700b2001402a8969102a1edc028890d0026013446d85f705aa1dec029405993b625843db846700b20a8c4c4405980921edc12a80590146016e11b8043808630fa02cc815009201544b480bd0f6e01444868be50d3a134c35581470275015607489db12c20d243db405181d2276c303840313ad013e2208008809b2b0c3e840498266225a023c0bd0d1d0116189844116350006000811c808300042f2403d800219d201dc001171d00e60008832806f00c44e78d8c80631b540184033914e08f449040319562293a00ac01b0d22006c018802f005604cc09d82c908f214d410685cb0c0a182c5128a4f14ae2bbc04081cb1a8a351c5a3844f123e166410e85d7002a1caa018c01b0d22006c106802f005604cc09d85cb09ca0f3a017c02b0266006c09d88c1005a2f5c01781210b9629bc1678a96805f006c259828d00361b1c000863b134e14bc1d383ad1066256a016c22b003500ae099802b118212641448502805704cc3028036805300043ef859c803b081c0a98600803701e418f88c10c2500460008b73058e14e4005873300f6310c5c5814d138a2f02007c0010b790036189813a8017000414e400585e20012004c6d5027500166be8005135a) (ReplayFast.packedGroup 6 0xbc05989a3008e00f40be804d002601fc003869b008a119412080d30dce2ac4087404d8192014c2fa804c80a700bc0238005001a03cc0be803d0086009401c80530482018425680790d76015429d808310a6051415f405381a6120c02989f900d229c202ac039001a04cc00280f3005e011c021803d02fa145425686bb0a76002412f86090065013633c8004807300142018024805f00142978025005e0a5c01c402f800a321c29d800d118204cc0798043007a05f4026806100aa034c257893500f2002412f80dd006600bc0a280e88013018434d84890a3600243b34055804a146400286c710160e9c188800d015608dc4608133008600f40be80790e360bcc0a6815502061da461c825e809b14bc56d82c30d8d01163b380610d46002465840438126001201ec005026608dc0128a6f187e0554085400d8266001407982370ab60094023800d007a221404b80a902fe010c00e8403187e01dc168823d151a1a545ee8ba7008a01b2021c9f9007b003400280250556010c45b803c80870014020c05b004900360028025189e0aac2ad8237009a0104021800c809f15e461f400d808e0034099800501e621e42288c1902fe2b140de80610482043a026c00501e6003c6278133008e221404b880500ee05fc4fc8237003a2b0c61f8a8d0bee1284168869501f62f741264041800a230401ec005004a0aac2ad8047001a313c0998769026629bc04c8a7114f6104a004c0ad03ae0b9a002ca4f14ae00742388133141200240cb85350122017403d800504ae0b240408d451a8e01840e58599019e075c231886302920c4416889c50439001629a805d00f6065c0488133141211c400e8a57013a001400986d5007a0464016865d0d2a1b643388a8d179a01c40be831100370efc00d87c504f500f6039809114ae023c0358088800b14d402e807b032e0244238801d0d4a1a545ee8011014a00b403e80d501f601840898004805b2f741f9811904a601ba008c01d0d4a1a7426983f1009e103a004c133141211c452b80470012004404e804100f6017401e852b018600b40304041802202940238a09047a01040518017053e0134075404187e20074352869d09a61b5400684108023011c504801d00220b24020846300ae0244061807b00c2075c08d872d0291002602381331412007452b800f00f6015436d846301f60024431405588e20004046805901f60152046ca5708e2003c03d813307e61dec04e81191412007422d88010dda004c34c8017013d015606a800500aa052c21a407d8966178408080c103be1e9c0bb807c80ff1914017826080fb0354141406d81a609040304069801a06f2003c255000e00ca025c2a7010d00ce034807c8033035c035400387ee000c1888aa680070234019804b110e011c3138003020a01cc03f88c10c120062019c033110e189c0468003021e0fdc0368061024611d41fd816b04a206ec127406d80da02340198887008e189c001810501220fdc553800b024d01b6099808d110e011c3138003020a0fdc32c8aa70176002c1578127141100ce04682c701e601b452740178cfe021a001c627000600cc23a8017075e192a00bc475007211d40468887008e012c3e186a9062202ec12780f311821d9c5378099002e01e45404033811a221c023847502661f0c354831101762fc400c8a6f149e026430485310072133c0198a80813729bc03c87fa813329bc527817f00eb03cc3b3406780c2026403380750136037c0a2409f808e030c5048a9100e5012e09984750536012c6c2802480971aa404f804b0c95027e32581a705fe0454068406f85660182036c139010d00be03680bd00ed008604a8a4e800304cc51280870daa0b3433f804701a6000401084ab003a1ce4037800f810e0af4171805e8003021c33f8133008e007407680c3057a003c0008139005e027204ac19d010d00be0178a568113032c16a8003003a035c3bd80e50046181c512804d07e2143c03d840f01d61b6439b8bdd0c060584430853b03a20222045c6070149021e6be802480df181c043403b8266289200ecd7d026600744608a24803b00ec00e80bd118202da034c075017a01a200ec01d00de08dc52b406f803a295c01d8133003a010c037406b81f6128201dc6db017611cc164814e803b02ec6be801d0049002e1958329074e011c0058105023a01aa010c17f01fd002e01b80210266011c03581110016024406180af0266282418c846f0622263425d81ab048e2c0405d8415011600ec039823b0d8a097c03086950c7a2f740e881e7011e058403d400b8cfe0ec41d7800b03062912005c06b04b20ec41d780210266011c0058a09062201ec11e851f00c2243c0be8b3080d7293c010c32b004100a60718054804f03c404f40218222008410c856f074e11d41f4827100aa01ac0728329008e056403084ad02660c64014831101e62b740f68095004e216c2c98ad502fa1c1437c8a6f14e21d9c03c84d707260fd4050409582222b741d3815901e607b409982370652011c1f48029076200dc0598095018a30fc0a68767026229ba04ac0a716ee1d9a010c111063211d401081ab01a20092010c1110b8a00dc014832908ea0c6401083230ada0fdc09980f3012a0a9c0e3884b02e1025609980d90c210086099802101a203cc11b80b3057501ae01480370266))) (q (q (ReplayFast.packedGroup 4 0x2b7400080610132026a006ca4f000300141c38000800f00c400388c1000a000c008834f01a6003408681910032004c149800f1a3900660998a6f000a001c56e800d002a0fd4069810700060644086822b008e12ac087828500220d3c03c8025054e34741ca83db090a1b94273842b085a09cc0734015800a000c0134007800a03bc000800300220d3c08780d3000a000c00a810d0322001a00ac005001b11d40018015020209c40064007800e34da006c10100190006002822b000100461fd8004801f033408380f4801b00540144007819a041c04540058266001c5108004800f00142ae8007001e032a003c0050c0e021c00382550aba293c52b80b70066005c07f800d00220064023800102fe012405f401982320fcc11e802d0cba1a5436c867104be1044038817d062211c429a801a80230034002855d149e181c00b80ff000e095401980b714ae08f404286d501c213546c0817f0db200b4023400d800a1574527800d0c0e005c07f8013000e095401980b714ae08f400c86d5010a039407083f109aa103c0be817f0db2011c5fd84a9066d00360028607000e09542ae800d149e02dc019847100220214250847b0a8e03ea006c0050aba295a003c0050aba0082002c04b000a08dc0128007009e0bd2003c00500720034099804301e6) (ReplayFast.packedGroup 3 0x11c103817f022e11ec4bd805f187e02dc15e81bf19f620040584009800e230400280030045001e52780010266001400180f315a611d401b80070b8e00d40d6893b003e0c942a14007800214c435d800515ba049c569804704820184256853b046e000c0728075026603cc0048a6f02fe024c03c825b04be0a1c05180bb05e61bbc0aa814d02a20424028806304f6005401f83f50622002c2644001800a00040018027001a0094627800501e6001c001822b1562043c099804715ba000406982850aba01842578107001e004c033876702fe019405a8200801f0034012823716720034002800704562ac40878133008e)) (q (ReplayFast.packedGroup 2 0x3f41034001802e001c000804101fd00060038041000e025400080030a32021a001c005000e11bc00e8001000600dc01d8009050e009410383fb022e25ec1a582ef05e60af4112802b037e06e406d8797097601e4023817b02fe0744323825e801300ec002803700120fd4003846f003a00042e8804b010e) (ReplayFast.packedGroup 0 0x35f40028001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26559 : (runProg 6 (evenMask 217) (s26559,get4 s26559 0) p26559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h64 h79 h80 h84 h96 h102 h108 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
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
  have good : Claims4 f s26559 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5000,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1103,Z5976,Z1103,Z1103⟩,⟨(R u121 Z2125 121),Z6654,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3231⟩,⟨⟨(R u7 Z303 7),Z5375,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1391,Z6128,Z1391,Z1391⟩,⟨Z2407,Z6923,Z2407,Z2407⟩,Z3524⟩,⟨⟨Z574,(R Z5565 u127 127),Z574,Z574⟩,⟨(R u65 Z1692 65),(R Z6328 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,Z7569,Z2669,Z2669⟩,Z3782⟩,⟨⟨(R Z887 u20 20),Z5799,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1848,(R Z6480 u108 108),Z1848,Z1848⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4797 u12 12)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5055 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1148 7),Z6012,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,(R (R Z6694 u108 108) u116 116),Z2189,Z2189⟩,Z3326⟩,⟨⟨(R u7 Z344 7),(R Z5414 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1432 96),(R Z6176 u80 80),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z7054,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,Z3572⟩,⟨⟨(R Z623 u15 15),(R Z5586 u127 127),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u102 Z1750 102),Z6368,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2766,(R Z7765 u108 108),Z2766,Z2766⟩,Z3839⟩,⟨⟨(R Z940 u20 20),(R Z5827 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1905 102),(R Z6518 u108 108),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u121 Z2964 121),(R Z4847 u12 12)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5276 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 Z1254 57),Z6052,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2244,Z6767,Z2244,Z2244⟩,Z3388⟩,⟨⟨(R Z461 u12 12),Z5474,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 Z1535 126),(R Z6228 u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2551 121),Z7202,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3642⟩,⟨⟨(R Z700 u80 80),(R Z5697 u127 127),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1790,Z6406,Z1790,Z1790⟩,Z2828,Z4595⟩,⟨⟨(R u84 Z1010 84),(R Z5846 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1976 102),(R Z6564 u116 116),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u121 Z3047 121),(R (R Z4882 u12 12) u127 127)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5306 u127 127),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6086 u108 108),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2344,(R Z6861 u116 116),Z2344,Z2344⟩,Z3469⟩,⟨⟨Z491,(R Z5502 u127 127),Z491,Z491⟩,⟨(R u96 Z1580 96),Z6284,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2623,(R Z7328 u108 108),Z2623,Z2623⟩,Z3715⟩,⟨⟨(R (R (R Z783 u12 12) u15 15) u32 32),Z5771,(R (R (R Z783 u12 12) u15 15) u32 32),(R (R (R Z783 u12 12) u15 15) u32 32)⟩,⟨Z1824,(R Z6442 u116 116),Z1824,Z1824⟩,(R u64 Z2887 64),(R Z4748 u12 12)⟩,⟨⟨Z1049,Z5866,Z1049,Z1049⟩,⟨Z2055,Z6612,Z2055,Z2055⟩,(R u126 (R u121 Z3155 121) 126),(R Z4901 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5027,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1124,Z5984,Z1124,Z1124⟩,⟨Z2138,Z6664,Z2138,Z2138⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u7 Z313 7),(R Z5396 u127 127),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1398,Z6138,Z1398,Z1398⟩,⟨(R Z2425 u15 15),(R Z6957 u116 116),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3545⟩,⟨⟨(R Z593 u80 80),Z5573,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u65 Z1700 65),(R Z6338 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2677,Z7599,Z2677,Z2677⟩,Z3789⟩,⟨⟨Z897,Z5805,Z897,Z897⟩,⟨(R Z1867 u116 116),Z6490,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u121 Z2952 121),(R Z4807 u12 12)⟩⟩,⟨⟨⟨Z35,Z5218,Z35,Z35⟩,⟨(R Z1205 u20 20),Z6020,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2207,(R Z6704 u116 116),Z2207,Z2207⟩,Z3355⟩,⟨⟨(R u1 Z398 1),Z5423,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z6190,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2507,(R Z7072 u80 80),Z2507,Z2507⟩,Z3585⟩,⟨⟨Z632,Z5670,Z632,Z632⟩,⟨(R u102 Z1755 102),Z6376,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u126 Z2803 126),(R Z7801 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3858⟩,⟨⟨(R u84 Z945 84),Z5832,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1954 102),Z6530,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4862 u12 12)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5284 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1271 121),Z6060,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2250,Z6772,Z2250,Z2250⟩,Z3415⟩,⟨⟨Z476,Z5483,Z476,Z476⟩,⟨(R u126 (R u96 Z1542 96) 126),Z6244,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7217,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3649⟩,⟨⟨(R Z704 u80 80),Z5703,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1805,Z6418,Z1805,Z1805⟩,Z2836,Z4721⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5851 u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1987 7),Z6576,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3060 121),(R Z4887 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5310,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1339,(R Z6096 u116 116),Z1339,Z1339⟩,⟨(R u126 Z2380 126),(R Z6874 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3473⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z5506,(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R u96 Z1637 96),(R Z6294 u80 80),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2655,Z7387,Z2655,Z2655⟩,Z3729⟩,⟨⟨(R u1 Z817 1),Z5777,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1828,Z6450,Z1828,Z1828⟩,Z2897,(R Z4774 u12 12)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5870 u127 127),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u102 Z2070 102),Z6626,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u126 Z3198 126),Z4928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5040,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1132 7),Z5994,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6674 u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3317⟩,⟨⟨(R u7 Z336 7),(R Z5402 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1422 84),Z6148,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z6978 u108 108),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3550⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z5578,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1712,(R Z6348 u80 80),Z1712,Z1712⟩,⟨(R Z2689 u20 20),(R Z7641 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3800⟩,⟨⟨(R u84 Z904 84),(R Z5810 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1871,Z6502,Z1871,Z1871⟩,(R u121 Z2956 121),(R Z4817 u12 12)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5223,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z6028,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2233,Z6731,Z2233,Z2233⟩,Z3373⟩,⟨⟨(R u65 Z422 65),Z5428,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6204,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z7108,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3593⟩,⟨⟨Z653,Z5678,Z653,Z653⟩,⟨Z1762,Z6384,Z1762,Z1762⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7823 u108 108),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3866⟩,⟨⟨(R u84 Z997 84),(R Z5837 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1963 102),Z6542,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u57 Z3022 57),(R (R Z4867 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5296,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1279 121),Z6070,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2259,(R Z6804 u116 116),Z2259,Z2259⟩,Z3428⟩,⟨⟨Z481,Z5491,Z481,Z481⟩,⟨Z1553,Z6256,Z1553,Z1553⟩,⟨(R Z2607 u116 116),Z7251,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3666⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5754,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R (R Z1816 u67 67) u103 103),Z6426,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,(R (R Z2872 u103 103) u127 127),(R Z4734 u12 12)⟩,⟨⟨Z1023,(R Z5856 u127 127),Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z6592,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u64 Z3089 64),(R Z4892 u12 12)⟩⟩,⟨⟨⟨Z247,Z5325,Z247,Z247⟩,⟨Z1347,Z6108,Z1347,Z1347⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6891,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3498⟩,⟨⟨(R u79 Z525 79),Z5530,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z6304 u80 80),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R Z2660 u116 116),(R Z7508 u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3739⟩,⟨⟨(R u65 Z845 65),Z5786,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1832,Z6462,Z1832,Z1832⟩,(R (R Z2926 u116 116) u128 128),(R Z4782 u12 12)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z5956,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u57 Z2086 57),Z6636,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3206 126),(R Z4951 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5048,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1141 7),Z6004,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2185 u108 108),(R Z6684 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3321⟩,⟨⟨(R u7 Z340 7),(R Z5407 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1428 84),(R Z6162 u116 116),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2463,Z6994,Z2463,Z2463⟩,Z3566⟩,⟨⟨Z609,Z5582,Z609,Z609⟩,⟨(R u102 Z1743 102),Z6358,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7734,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3830⟩,⟨⟨Z909,Z5817,Z909,Z909⟩,⟨(R Z1894 u38 38),Z6510,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u121 Z2960 121),(R Z4839 u12 12)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5251,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1235,(R Z6044 u80 80),Z1235,Z1235⟩,⟨(R Z2239 u108 108),Z6748,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3382⟩,⟨⟨Z436,Z5452,Z436,Z436⟩,⟨Z1497,Z6216,Z1497,Z1497⟩,⟨(R u121 Z2544 121),Z7178,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3610⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5692 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1773,(R Z6396 u116 116),Z1773,Z1773⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z7844 u108 108) u116 116),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3881⟩,⟨⟨(R u84 Z1002 84),(R Z5842 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1972 102),(R Z6554 u108 108),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u57 Z3032 57),(R Z4874 u12 12)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5301,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1302,Z6078,Z1302,Z1302⟩,⟨Z2310,Z6832,Z2310,Z2310⟩,Z3445⟩,⟨⟨Z487,Z5496,Z487,Z487⟩,⟨(R (R Z1574 u15 15) u32 32),Z6272,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R Z2612 u116 116),(R (R Z7288 u108 108) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3707⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),(R Z5760 u127 127),(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,⟨Z1820,(R Z6434 u108 108),Z1820,Z1820⟩,(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z4741 u12 12)⟩,⟨⟨Z1038,(R Z5861 u127 127),Z1038,Z1038⟩,⟨Z2035,Z6602,Z2035,Z2035⟩,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R Z4897 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u102 Z291 102),Z5353,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1372,Z6116,Z1372,Z1372⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6908,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3505⟩,⟨⟨(R u79 Z532 79),Z5557,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u1 Z1663 1),(R Z6316 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2664 u116 116),Z7525,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3775⟩,⟨⟨(R u65 Z856 65),Z5792,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1836,Z6472,Z1836,Z1836⟩,(R u57 Z2940 57),(R Z4792 u12 12)⟩,⟨⟨Z1082,Z5968,Z1082,Z1082⟩,⟨(R u121 Z2115 121),(R Z6646 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u126 Z3210 126) u128 128),Z4967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5001 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1105,Z5978,Z1105,Z1105⟩,⟨(R u121 Z2126 121),Z6656,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3237 u61 61)⟩,⟨⟨(R u7 Z305 7),Z5380,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1392,Z6130,Z1392,Z1392⟩,⟨Z2413,(R Z6932 u80 80),Z2413,Z2413⟩,Z3530⟩,⟨⟨Z575,Z5567,Z575,Z575⟩,⟨(R u65 Z1694 65),(R Z6330 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2671,Z7590,Z2671,Z2671⟩,Z3783⟩,⟨⟨(R u84 Z891 84),Z5800,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1851,Z6484,Z1851,Z1851⟩,(R u121 Z2949 121),(R (R Z4798 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5056 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1149 7),(R Z6014 u108 108),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,(R (R Z6696 u108 108) u116 116),Z2194,Z2194⟩,Z3351⟩,⟨⟨Z387,Z5415,Z387,Z387⟩,⟨(R u84 Z1434 84),Z6180,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2504 u80 80) u128 128),Z7058,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3575⟩,⟨⟨(R Z625 u15 15),Z5663,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1752,Z6370,Z1752,Z1752⟩,⟨Z2767,(R Z7793 u108 108),Z2767,Z2767⟩,Z3840⟩,⟨⟨(R Z941 u20 20),Z5828,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1914,Z6524,Z1914,Z1914⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4848 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5277,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1265 121),Z6054,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2245,Z6768,Z2245,Z2245⟩,Z3390⟩,⟨⟨(R Z462 u12 12),Z5479,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1536 126),Z6232,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2560,Z7205,Z2560,Z2560⟩,Z3644⟩,⟨⟨(R Z701 u80 80),Z5699,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1791,Z6408,Z1791,Z1791⟩,Z2829,Z4667⟩,⟨⟨(R u84 Z1013 84),Z5848,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1981 7),Z6566,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3048 121),(R Z4883 u12 12)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5307,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1328,Z6090,Z1328,Z1328⟩,⟨Z2345,Z6864,Z2345,Z2345⟩,Z3470⟩,⟨⟨Z492,Z5503,Z492,Z492⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z6286 u116 116),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2632,Z7333,Z2632,Z2632⟩,Z3716⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z5772,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1825,(R Z6444 u116 116),Z1825,Z1825⟩,Z2888,(R Z4749 u12 12)⟩,⟨⟨Z1054,(R Z5867 u127 127),Z1054,Z1054⟩,⟨(R Z2056 u38 38),(R Z6614 u108 108),(R Z2056 u38 38),(R Z2056 u38 38)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4902 u12 12) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5031,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1126,Z5986,Z1126,Z1126⟩,⟨Z2151,(R Z6666 u116 116),Z2151,Z2151⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u7 Z316 7),Z5398,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),Z6140,(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨Z2428,Z6961,Z2428,Z2428⟩,Z3546⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z5574,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u65 Z1701 65),(R Z6340 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2678,Z7604,Z2678,Z2678⟩,Z3793⟩,⟨⟨(R u84 Z901 84),(R Z5806 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6492,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u121 Z2953 121),(R Z4809 u12 12)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5219,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1206 u32 32),(R Z6022 u116 116),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2210,Z6708,Z2210,Z2210⟩,Z3357⟩,⟨⟨(R u65 Z415 65),Z5424,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,Z6192,Z1461,Z1461⟩,⟨(R u57 Z2509 57),Z7097,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3586⟩,⟨⟨Z635,(R Z5671 u127 127),Z635,Z635⟩,⟨(R u102 Z1756 102),Z6378,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7808 u108 108),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3859⟩,⟨⟨(R u84 Z947 84),(R Z5834 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u102 Z1957 102),Z6532,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u57 Z3019 57),(R Z4863 u12 12)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5288,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1274 121),Z6062,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2253,(R Z6775 u108 108),Z2253,Z2253⟩,Z3422⟩,⟨⟨Z478,Z5484,Z478,Z478⟩,⟨(R u126 Z1544 126),Z6248,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7221,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3651⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5705,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R (R Z1813 u67 67) u103 103),Z6420,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,Z2839,Z4723⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z5852 u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1990 7),Z6580,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3071,(R (R Z4888 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5311 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1340,Z6098,Z1340,Z1340⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6876 u116 116),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3475⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R Z5507 u127 127),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u96 Z1643 96),(R Z6296 u80 80),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2656,(R (R Z7393 u108 108) u116 116),Z2656,Z2656⟩,Z3733⟩,⟨⟨(R u1 Z823 1),(R Z5778 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,Z6452,Z1829,Z1829⟩,Z2907,(R Z4775 u12 12)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5871 u127 127),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2073,Z6628,Z2073,Z2073⟩,(R u126 Z3199 126),Z4929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5041 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1135 7),Z5996,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6678,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3318⟩,⟨⟨(R u7 Z337 7),Z5403,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z6152,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2454,(R Z6980 u116 116),Z2454,Z2454⟩,Z3551⟩,⟨⟨Z599,Z5579,Z599,Z599⟩,⟨Z1726,Z6352,Z1726,Z1726⟩,⟨(R Z2691 u20 20),Z7672,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3805⟩,⟨⟨(R u84 Z905 84),Z5814,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1885,Z6504,Z1885,Z1885⟩,(R u121 Z2957 121),(R Z4819 u12 12)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5227,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1221 84),Z6032,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2236 u108 108),Z6732,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3375⟩,⟨⟨(R u65 Z424 65),Z5429,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6206,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),(R (R Z7168 u108 108) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3594⟩,⟨⟨Z654,(R Z5679 u127 127),Z654,Z654⟩,⟨Z1765,(R Z6386 u108 108),Z1765,Z1765⟩,⟨(R u126 Z2813 126),(R Z7825 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3868⟩,⟨⟨(R u84 Z998 84),Z5838,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1966 102),Z6544,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u57 Z3029 57),(R Z4869 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5297 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1280 121),Z6072,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2264 u12 12),Z6822,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3430⟩,⟨⟨Z484,Z5492,Z484,Z484⟩,⟨Z1564,Z6260,Z1564,Z1564⟩,⟨(R Z2608 u116 116),Z7258,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3689⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5755,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6428,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R (R Z2873 u87 87) u127 127),(R Z4735 u12 12)⟩,⟨⟨Z1025,Z5858,Z1025,Z1025⟩,⟨(R u7 Z1996 7),(R Z6594 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u64 Z3090 64),(R (R Z4893 u12 12) u127 127)⟩⟩,⟨⟨⟨Z268,Z5336,Z268,Z268⟩,⟨Z1349,(R Z6110 u80 80),Z1349,Z1349⟩,⟨(R u126 Z2390 126),Z6901,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3500⟩,⟨⟨(R u79 Z526 79),Z5549,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z6306 u80 80),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R Z2661 u116 116),(R Z7510 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3754⟩,⟨⟨(R u65 Z847 65),(R Z5787 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,Z6464,Z1833,Z1833⟩,(R Z2928 u128 128),(R Z4787 u12 12)⟩,⟨⟨Z1076,Z5958,Z1076,Z1076⟩,⟨(R u57 Z2089 57),(R Z6638 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3207 126),Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5050 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1143 7),Z6006,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2186 u108 108),Z6686,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3322⟩,⟨⟨(R u7 Z341 7),Z5409,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1429 84),(R Z6164 u116 116),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u64 Z2464 64),(R Z6997 u108 108),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3568⟩,⟨⟨Z618,(R Z5583 u127 127),Z618,Z618⟩,⟨(R u102 Z1744 102),Z6360,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7735,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3833⟩,⟨⟨Z915,Z5821,Z915,Z915⟩,⟨(R Z1895 u38 38),Z6512,(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R u121 Z2961 121),(R Z4840 u12 12)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5256,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1239 57),Z6046,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2240 u108 108),(R Z6762 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3384⟩,⟨⟨Z440,(R Z5453 u127 127),Z440,Z440⟩,⟨Z1498,(R Z6218 u108 108),Z1498,Z1498⟩,⟨(R u121 Z2547 121),Z7179,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3613⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5693,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1787,Z6398,Z1787,Z1787⟩,Z2825,Z4113⟩,⟨⟨(R u84 Z1004 84),Z5843,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1973 102),(R Z6556 u108 108),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u57 Z3033 57),(R (R Z4875 u12 12) u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5303,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6080,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6856,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3446⟩,⟨⟨Z488,Z5497,Z488,Z488⟩,⟨(R (R Z1577 u15 15) u32 32),Z6276,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2613,(R Z7293 u80 80),Z2613,Z2613⟩,Z3708⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z5766,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1821,(R Z6436 u108 108),Z1821,Z1821⟩,(R (R (R Z2877 u87 87) u103 103) u127 127),(R Z4742 u12 12)⟩,⟨⟨Z1044,(R Z5862 u127 127),Z1044,Z1044⟩,⟨Z2036,Z6604,Z2036,Z2036⟩,(R (R Z3119 u116 116) u128 128),(R Z4898 u12 12)⟩⟩,⟨⟨⟨(R u102 Z293 102),Z5356,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1388,Z6120,Z1388,Z1388⟩,⟨Z2401,Z6918,Z2401,Z2401⟩,Z3517⟩,⟨⟨Z535,Z5559,Z535,Z535⟩,⟨(R u1 Z1666 1),(R Z6318 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,(R Z7529 u116 116),Z2665,Z2665⟩,Z3776⟩,⟨⟨Z859,Z5794,Z859,Z859⟩,⟨Z1837,Z6474,Z1837,Z1837⟩,(R u57 Z2941 57),(R Z4793 u12 12)⟩,⟨⟨Z1088,(R Z5970 u80 80),Z1088,Z1088⟩,⟨(R u121 Z2117 121),(R Z6648 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u64 Z3219 64),Z4971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5019,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,Z5980,Z1108,Z1108⟩,⟨(R u121 Z2128 121),(R Z6658 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u7 Z309 7),(R Z5381 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1393,Z6132,Z1393,Z1393⟩,⟨Z2415,(R Z6936 u80 80),Z2415,Z2415⟩,Z3531⟩,⟨⟨Z580,Z5570,Z580,Z580⟩,⟨(R u65 Z1695 65),(R Z6332 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2672,Z7591,Z2672,Z2672⟩,Z3784⟩,⟨⟨(R u84 Z892 84),(R Z5801 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1857,(R Z6486 u116 116),Z1857,Z1857⟩,(R u121 Z2950 121),(R Z4801 u12 12)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5206,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1182,(R Z6016 u108 108),Z1182,Z1182⟩,⟨Z2196,(R Z6698 u108 108),Z2196,Z2196⟩,Z3352⟩,⟨⟨(R u1 Z389 1),(R Z5416 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1435 84),Z6184,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),Z7067,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,Z3581⟩,⟨⟨(R u79 Z626 79),Z5665,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1753,Z6372,Z1753,Z1753⟩,⟨Z2770,Z7798,Z2770,Z2770⟩,Z3841⟩,⟨⟨(R Z942 u20 20),Z5829,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z6526 u116 116),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4859 u12 12)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5278,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1268 121),Z6056,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2247,Z6769,Z2247,Z2247⟩,Z3412⟩,⟨⟨Z470,(R Z5480 u127 127),Z470,Z470⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z6236 u80 80),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2563,Z7206,Z2563,Z2563⟩,Z3645⟩,⟨⟨(R Z702 u80 80),Z5700,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1794,Z6414,Z1794,Z1794⟩,Z2830,(R Z4671 u127 127)⟩,⟨⟨(R u84 Z1017 84),(R Z5849 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1984 7),Z6568,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3058 121),(R Z4884 u12 12)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5308,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1336,Z6092,Z1336,Z1336⟩,⟨Z2346,(R Z6865 u108 108),Z2346,Z2346⟩,Z3471⟩,⟨⟨Z493,Z5504,Z493,Z493⟩,⟨(R u96 (R u79 Z1585 79) 96),(R Z6288 u116 116),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2634,(R Z7358 u108 108),Z2634,Z2634⟩,Z3718⟩,⟨⟨Z811,(R Z5773 u127 127),Z811,Z811⟩,⟨Z1826,Z6446,Z1826,Z1826⟩,(R u64 Z2895 64),(R (R Z4750 u12 12) u127 127)⟩,⟨⟨Z1056,(R Z5868 u127 127),Z1056,Z1056⟩,⟨(R u102 Z2067 102),Z6620,(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4903 u12 12) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5035 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1127,Z5988,Z1127,Z1127⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6668 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z5400,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R (R Z1419 u12 12) u20 20) u32 32),Z6142,(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R (R Z1419 u12 12) u20 20) u32 32)⟩,⟨(R u79 Z2431 79),Z6964,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3547⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z5575,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u65 Z1703 65),(R (R Z6342 u80 80) u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2680,(R (R Z7628 u108 108) u116 116),Z2680,Z2680⟩,Z3795⟩,⟨⟨(R u84 Z902 84),Z5807,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6494,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u121 Z2954 121),(R Z4810 u12 12)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5220,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z6024 u116 116),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2215,(R Z6710 u116 116),Z2215,Z2215⟩,Z3359⟩,⟨⟨(R u65 Z418 65),Z5426,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6196,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),(R Z7103 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3589⟩,⟨⟨(R Z650 u69 69),Z5673,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u102 Z1757 102),Z6380,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u126 Z2807 126),(R Z7810 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3861⟩,⟨⟨(R u84 Z952 84),Z5835,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1961 102),Z6536,(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u57 Z3020 57),(R Z4865 u12 12)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5293,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1276 121),Z6064,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,(R Z6777 u116 116),Z2254,Z2254⟩,Z3425⟩,⟨⟨Z479,(R Z5487 u127 127),Z479,Z479⟩,⟨(R u126 Z1545 126),Z6250,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7223 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3661⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5706 u127 127),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6422,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,Z2840,(R Z4727 u127 127)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5854,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1992 7),Z6584,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u64 Z3077 64),(R Z4889 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5312 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1341,Z6100,Z1341,Z1341⟩,⟨(R u126 Z2384 126),(R (R Z6879 u108 108) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3489⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R Z5508 u127 127),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z6298 u80 80),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2658,(R Z7499 u116 116),Z2658,Z2658⟩,Z3737⟩,⟨⟨(R u65 Z840 65),Z5780,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1830,Z6456,Z1830,Z1830⟩,Z2914,(R Z4777 u12 12)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z5872 u127 127),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6632,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R u126 Z3204 126),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5045,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1137 7),Z5998,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2171,Z6680,Z2171,Z2171⟩,Z3319⟩,⟨⟨(R u7 Z338 7),Z5405,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 Z1426 96),(R Z6154 u108 108),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2459,(R Z6988 u108 108),Z2459,Z2459⟩,Z3563⟩,⟨⟨Z605,(R Z5580 u127 127),Z605,Z605⟩,⟨(R Z1735 u38 38),Z6354,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2719,(R (R Z7683 u108 108) u116 116),Z2719,Z2719⟩,Z3806⟩,⟨⟨(R u84 Z906 84),(R Z5815 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1888,Z6506,Z1888,Z1888⟩,(R u121 Z2958 121),(R Z4822 u12 12)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5231,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1223 96),Z6036,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2237 u108 108),Z6741,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3376⟩,⟨⟨(R u65 Z430 65),(R Z5430 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1495,Z6208,Z1495,Z1495⟩,⟨(R u121 Z2541 121),(R Z7169 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3595⟩,⟨⟨Z657,Z5685,Z657,Z657⟩,⟨Z1770,Z6392,Z1770,Z1770⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z7828 u108 108) u116 116),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3875⟩,⟨⟨(R u84 Z999 84),Z5840,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1968 102),Z6548,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u57 Z3030 57),(R Z4872 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5298,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1288,Z6074,Z1288,Z1288⟩,⟨(R Z2268 u12 12),(R Z6825 u108 108),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3441⟩,⟨⟨Z485,(R Z5493 u127 127),Z485,Z485⟩,⟨Z1566,Z6264,Z1566,Z1566⟩,⟨(R Z2610 u116 116),Z7259,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3691⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5758,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1818,Z6430,Z1818,Z1818⟩,(R (R Z2874 u87 87) u103 103),(R Z4737 u12 12)⟩,⟨⟨Z1027,(R Z5859 u127 127),Z1027,Z1027⟩,⟨(R u7 Z1997 7),(R Z6596 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3091,(R Z4895 u12 12)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5338,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1358,(R Z6112 u80 80),Z1358,Z1358⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6904,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3501⟩,⟨⟨Z529,Z5551,Z529,Z529⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z6308 u80 80),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R Z2662 u116 116),(R Z7518 u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3756⟩,⟨⟨(R u65 Z849 65),(R Z5788 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,Z6466,Z1834,Z1834⟩,(R (R Z2930 u116 116) u128 128),(R Z4789 u12 12)⟩,⟨⟨Z1077,Z5962,Z1077,Z1077⟩,⟨(R u57 Z2095 57),Z6642,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3208 126),Z4964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5053 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1145 7),Z6008,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2187,Z6688,Z2187,Z2187⟩,Z3324⟩,⟨⟨(R u7 Z342 7),Z5410,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1430,Z6168,Z1430,Z1430⟩,⟨Z2472,(R Z7005 u108 108),Z2472,Z2472⟩,Z3569⟩,⟨⟨(R Z620 u15 15),Z5584,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1746,Z6362,Z1746,Z1746⟩,⟨(R (R Z2744 u54 54) u61 61),Z7751,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3835⟩,⟨⟨Z917,(R Z5822 u127 127),Z917,Z917⟩,⟨Z1897,Z6514,Z1897,Z1897⟩,(R u121 Z2962 121),(R Z4842 u12 12)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5270,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 Z1242 57),Z6048,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2241,Z6765,Z2241,Z2241⟩,Z3385⟩,⟨⟨Z459,Z5471,Z459,Z459⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6224,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u121 Z2548 121),(R Z7184 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3620⟩,⟨⟨Z683,Z5695,Z683,Z683⟩,⟨Z1788,Z6400,Z1788,Z1788⟩,Z2826,Z4221⟩,⟨⟨(R u84 Z1007 84),Z5844,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1974 102),Z6560,(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R u57 Z3034 57),(R Z4879 u12 12)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5304,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6082,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6858,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3451⟩,⟨⟨Z489,Z5499,Z489,Z489⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z6280 u108 108),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2619,(R Z7297 u80 80),Z2619,Z2619⟩,Z3712⟩,⟨⟨(R (R (R Z781 u12 12) u15 15) u32 32),Z5768,(R (R (R Z781 u12 12) u15 15) u32 32),(R (R (R Z781 u12 12) u15 15) u32 32)⟩,⟨Z1822,Z6438,Z1822,Z1822⟩,Z2878,(R Z4745 u12 12)⟩,⟨⟨Z1046,Z5863,Z1046,Z1046⟩,⟨(R Z2052 u38 38),Z6608,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R (R Z3120 u108 108) u128 128),(R Z4899 u12 12)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5361,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1389,Z6124,Z1389,Z1389⟩,⟨Z2402,Z6919,Z2402,Z2402⟩,Z3519⟩,⟨⟨(R u79 Z538 79),Z5561,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u1 Z1672 1),(R Z6320 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2667,Z7530,Z2667,Z2667⟩,Z3778⟩,⟨⟨Z864,(R Z5795 u127 127),Z864,Z864⟩,⟨Z1838,Z6476,Z1838,Z1838⟩,(R u57 Z2946 57),(R Z4795 u12 12)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5972 u80 80),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),Z6650,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u64 Z3220 64),Z4975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5020 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1114,Z5982,Z1114,Z1114⟩,⟨Z2136,(R Z6660 u108 108),Z2136,Z2136⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u7 Z310 7),Z5388,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1394,Z6136,Z1394,Z1394⟩,⟨Z2418,(R Z6955 u108 108),Z2418,Z2418⟩,Z3534⟩,⟨⟨Z586,(R Z5571 u127 127),Z586,Z586⟩,⟨(R u65 Z1698 65),(R (R Z6334 u80 80) u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2674,Z7598,Z2674,Z2674⟩,Z3786⟩,⟨⟨(R u84 Z894 84),Z5804,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6488 u116 116),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u121 Z2951 121),(R Z4806 u12 12)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5216,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1203 u20 20) u32 32),Z6018,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2198,(R Z6702 u116 116),Z2198,Z2198⟩,Z3353⟩,⟨⟨(R u1 Z392 1),(R Z5417 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u84 Z1437 84) 96),Z6188,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),(R Z7068 u80 80),(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩,Z3583⟩,⟨⟨(R u79 Z628 79),Z5669,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1754,Z6374,Z1754,Z1754⟩,⟨(R u126 Z2800 126),(R Z7799 u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3854⟩,⟨⟨Z943,(R Z5831 u127 127),Z943,Z943⟩,⟨(R u102 Z1951 102),(R Z6528 u116 116),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4861 u12 12)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5283,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1270 121),Z6058,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2248,Z6770,Z2248,Z2248⟩,Z3413⟩,⟨⟨Z473,Z5481,Z473,Z473⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6240,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2576,(R Z7213 u116 116),Z2576,Z2576⟩,Z3647⟩,⟨⟨Z703,(R Z5701 u127 127),Z703,Z703⟩,⟨Z1799,Z6416,Z1799,Z1799⟩,Z2831,Z4699⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5850,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1986 7),Z6572,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3059 121),(R Z4885 u12 12)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z5309 u127 127),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1337,(R Z6094 u116 116),Z1337,Z1337⟩,⟨(R u126 Z2377 126),(R Z6867 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3472⟩,⟨⟨Z509,(R Z5505 u127 127),Z509,Z509⟩,⟨(R u96 Z1633 96),Z6292,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2637,(R Z7360 u116 116),Z2637,Z2637⟩,Z3727⟩,⟨⟨(R u1 Z814 1),Z5776,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,Z6448,Z1827,Z1827⟩,(R u64 Z2896 64),(R Z4772 u12 12)⟩,⟨⟨Z1067,Z5869,Z1067,Z1067⟩,⟨(R u102 Z2068 102),(R Z6622 u116 116),(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u126 Z3197 126),Z4925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5037,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1128,Z5990,Z1128,Z1128⟩,⟨(R (R Z2159 u46 46) u58 58),Z6672,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u7 Z335 7),Z5401,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u96 Z1421 96),Z6144,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u79 Z2434 79),(R Z6967 u108 108),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3548⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z5577,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u65 Z1704 65),(R (R Z6344 u80 80) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2683,(R Z7639 u108 108),Z2683,Z2683⟩,Z3799⟩,⟨⟨(R u84 Z903 84),Z5809,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6500,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R u121 Z2955 121),(R (R Z4812 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5221 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1208 u20 20) u32 32),Z6026,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2228,(R Z6712 u116 116),Z2228,Z2228⟩,Z3372⟩,⟨⟨(R u65 Z421 65),Z5427,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6200,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),(R Z7105 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3591⟩,⟨⟨Z652,Z5677,Z652,Z652⟩,⟨Z1758,Z6382,Z1758,Z1758⟩,⟨(R u126 Z2809 126),(R (R Z7813 u108 108) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3864⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5836 u127 127),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u102 Z1962 102),Z6538,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u57 Z3021 57),(R Z4866 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5295,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1277 121),Z6068,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,Z6794,Z2256,Z2256⟩,Z3427⟩,⟨⟨Z480,Z5489,Z480,Z480⟩,⟨(R u126 Z1546 126),Z6252,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7225 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3663⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5707 u127 127),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R Z1815 u67 67),Z6424,(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2852,(R Z4731 u127 127)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5855,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1993 7),(R Z6588 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u64 Z3088 64),(R Z4891 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5323,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1346,Z6104,Z1346,Z1346⟩,⟨(R u126 Z2386 126),Z6887,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3491⟩,⟨⟨Z522,Z5526,Z522,Z522⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z6300 u80 80),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2659,Z7502,Z2659,Z2659⟩,Z3738⟩,⟨⟨(R u65 Z843 65),Z5781,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,Z6460,Z1831,Z1831⟩,(R (R Z2925 u116 116) u128 128),(R Z4780 u12 12)⟩,⟨⟨(R Z1074 u69 69),Z5954,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2083,Z6634,Z2083,Z2083⟩,(R u126 Z3205 126),(R Z4936 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5046 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1139 7),Z6002,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2183 u108 108),(R Z6682 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3320⟩,⟨⟨(R u7 Z339 7),Z5406,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1427 96),Z6160,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2461,(R Z6990 u116 116),Z2461,Z2461⟩,Z3564⟩,⟨⟨Z606,Z5581,Z606,Z606⟩,⟨Z1741,Z6356,Z1741,Z1741⟩,⟨Z2735,(R (R Z7728 u108 108) u116 116),Z2735,Z2735⟩,Z3823⟩,⟨⟨Z908,(R Z5816 u127 127),Z908,Z908⟩,⟨(R Z1893 u38 38),Z6508,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 Z2959 121),(R Z4823 u12 12)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5248,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z6040,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R Z2238 u108 108),(R Z6744 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3378⟩,⟨⟨(R u65 Z431 65),Z5447,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1496,Z6212,Z1496,Z1496⟩,⟨(R u121 Z2542 121),Z7175,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3609⟩,⟨⟨Z663,Z5691,Z663,Z663⟩,⟨Z1771,(R Z6394 u116 116),Z1771,Z1771⟩,⟨(R u126 Z2816 126),(R Z7830 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3880⟩,⟨⟨(R u84 Z1001 84),Z5841,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1971 102),Z6550,(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R u57 Z3031 57),(R Z4873 u12 12)⟩⟩,⟨⟨⟨Z141,Z5299,Z141,Z141⟩,⟨Z1290,Z6076,Z1290,Z1290⟩,⟨Z2295,(R Z6827 u116 116),Z2295,Z2295⟩,Z3443⟩,⟨⟨Z486,Z5495,Z486,Z486⟩,⟨Z1568,Z6268,Z1568,Z1568⟩,⟨Z2611,(R Z7263 u116 116),Z2611,Z2611⟩,Z3696⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z5759,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1819,Z6432,Z1819,Z1819⟩,(R (R (R Z2875 u87 87) u103 103) u127 127),(R Z4739 u12 12)⟩,⟨⟨Z1032,Z5860,Z1032,Z1032⟩,⟨Z2030,Z6600,Z2030,Z2030⟩,(R Z3095 u58 58),(R Z4896 u12 12)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5339 u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1363,Z6114,Z1363,Z1363⟩,⟨(R u126 Z2393 126),Z6907,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3503⟩,⟨⟨(R u79 Z531 79),Z5552,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1659,(R Z6312 u80 80),Z1659,Z1659⟩,⟨(R Z2663 u116 116),(R Z7520 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3763⟩,⟨⟨(R u65 Z854 65),Z5790,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1835,Z6468,Z1835,Z1835⟩,(R u57 Z2939 57),(R Z4790 u12 12)⟩,⟨⟨Z1079,Z5964,Z1079,Z1079⟩,⟨(R u121 Z2112 121),Z6644,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3209 126),(R Z4965 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5054,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1146 7),Z6010,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2188 u108 108),(R Z6690 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3325⟩,⟨⟨(R u7 Z343 7),Z5413,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z6172,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R (R Z2501 u108 108) u128 128),(R (R Z7032 u108 108) u116 116),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3570⟩,⟨⟨(R Z621 u15 15),(R Z5585 u127 127),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u102 Z1749 102),Z6364,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2761,(R (R Z7764 u108 108) u116 116),Z2761,Z2761⟩,Z3837⟩,⟨⟨(R Z938 u20 20),Z5824,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1902 102),Z6516,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u121 Z2963 121),(R Z4846 u12 12)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5275,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 Z1248 57),Z6050,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,Z6766,Z2243,Z2243⟩,Z3386⟩,⟨⟨Z460,(R Z5472 u127 127),Z460,Z460⟩,⟨(R u126 Z1533 126),(R Z6226 u116 116),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2550 121),(R Z7186 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3633⟩,⟨⟨(R Z699 u80 80),Z5696,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1789,Z6404,Z1789,Z1789⟩,Z2827,(R Z4367 u127 127)⟩,⟨⟨(R u84 Z1008 84),Z5845,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1975 102),(R Z6562 u116 116),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u121 Z3046 121),(R Z4880 u12 12)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5305,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6084,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2342,(R Z6859 u108 108),Z2342,Z2342⟩,Z3456⟩,⟨⟨Z490,Z5500,Z490,Z490⟩,⟨(R Z1579 u15 15),Z6282,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2620,Z7325,Z2620,Z2620⟩,Z3713⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z5769,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1823,Z6440,Z1823,Z1823⟩,Z2885,(R Z4747 u12 12)⟩,⟨⟨Z1047,Z5864,Z1047,Z1047⟩,⟨(R Z2053 u38 38),Z6610,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R Z4900 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5362 u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1390,Z6126,Z1390,Z1390⟩,⟨Z2404,Z6922,Z2404,Z2404⟩,Z3521⟩,⟨⟨(R Z543 u67 67),Z5562,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u65 Z1689 65),(R Z6324 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,(R Z7550 u116 116),Z2668,Z2668⟩,Z3780⟩,⟨⟨Z882,Z5796,Z882,Z882⟩,⟨Z1845,(R Z6478 u108 108),Z1845,Z1845⟩,(R u57 Z2947 57),(R Z4796 u12 12)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5974,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2121 121),Z6652,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u64 Z3221 64),Z4977⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26559 ok26559)
