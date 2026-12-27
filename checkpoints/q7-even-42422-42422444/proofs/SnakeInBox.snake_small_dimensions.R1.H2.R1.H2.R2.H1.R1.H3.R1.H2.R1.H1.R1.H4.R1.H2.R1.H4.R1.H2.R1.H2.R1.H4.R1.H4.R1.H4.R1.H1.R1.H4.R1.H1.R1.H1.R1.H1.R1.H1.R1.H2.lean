import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s29305 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490125) (lf 90117) (lf 90117)) (node (lf 12148056197) (lf 1008905279020466228) (lf 12148056197) (lf 12148056197)) (node (lf 8412634141899923931268) (lf 6051207673089068548108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 108203214782563847118798918)) (node (node (lf 1138699) (lf 954846689523597323) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 963872583295090746) (lf 12819243183) (lf 12819243183)) (node (lf 14698520779) (lf 909831583300042772) (lf 14698520779) (lf 14698520779)) (lf 62129856913457)) (node (node (lf 84023517546404981246148614) (lf 1008922871206674443) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091735) (lf 9150539935839179931724) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 8781388854094412939290) (lf 1744981) (lf 1744981)) (lf 8523735135)) (node (node (lf 10477894764999764770828) (lf 1026904286380720152) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 851282596235411612) (lf 1071931485487005704) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 14832853149) (lf 7453277332776530870314) (lf 14832853149) (lf 14832853149)) (lf 3195173))) (node (node (node (lf 1204359) (lf 3277145) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 8412670159695316156468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113812943986883) (lf 7231862344203410636812) (lf 113812943986883) (lf 113812943986883)) (lf 66528037642343)) (node (node (lf 7526974222789667537028) (lf 810742494416699403) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702701) (lf 963886874261880896) (lf 11879702701) (lf 11879702701)) (node (lf 1062962225558880396) (lf 122052099637268) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 679987)) (node (node (lf 48929945346069) (lf 136347898544139) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515577) (lf 9150621005030519259220) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 7453313352777456877594) (lf 48934106488855) (lf 48934106488855)) (lf 3227907)) (node (node (lf 2080595991) (lf 837755301054070812) (lf 2080595991) (lf 2080595991)) (node (lf 12819316910) (lf 693629114774667272) (lf 12819316910) (lf 12819316910)) (node (lf 123710025195735) (lf 8191264192615101841456) (lf 123710025195735) (lf 123710025195735)) (lf 3506477))) (node (node (node (lf 4630618117) (lf 3359079) (lf 4630618117) (lf 4630618117)) (node (lf 101166882259080) (lf 981884780365217846) (lf 101166882259080) (lf 101166882259080)) (node (lf 48933166964805) (lf 7453376395475658784780) (lf 48933166964805) (lf 48933166964805)) (lf 15235375275)) (node (node (lf 1695919) (lf 954863182198259723) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 1026940568519524416) (lf 12282388627) (lf 12282388627)) (node (lf 16040714443) (lf 747680006884605974) (lf 16040714443) (lf 16040714443)) (lf 8121147495)) (node (node (lf 48932092846089) (lf 819738699360550936) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107974297) (lf 1080987064327864416) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798001593970114710) (lf 7453376406470775062560) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162383)) (node (node (lf 123705863938201) (lf 9150395803058917769260) (lf 123705863938201) (lf 123705863938201)) (node (lf 5570617411) (lf 882780299124572168) (lf 5570617411) (lf 5570617411)) (node (lf 15101313244) (lf 891817185193279550) (lf 15101313244) (lf 15101313244)) (lf 3424567))) (node (node (node (lf 1368199) (lf 3506547) (lf 1368199) (lf 1368199)) (node (lf 1351106279510458404) (lf 1026920779055136822) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933703852041) (lf 747682203089190932) (lf 48933703852041) (lf 48933703852041)) (lf 69826572574823)) (node (node (lf 12013756563) (lf 126450682822667) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 8265060189303468556360) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 891795195497594902) (lf 1728595) (lf 1728595)) (lf 8121147481)) (node (node (lf 85231410240267290920763402) (lf 1116976278525181976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105016045559979) (lf 134703731245130) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794139) (lf 909817290588504100) (lf 1794139) (lf 1794139)) (lf 3162395)) (node (node (lf 12013838499) (lf 954857687458938924) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 693631310173995020) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139018789) (lf 8191264204709729747014) (lf 57731139018789) (lf 57731139018789)) (lf 3350935)))) (node (node (node (node (lf 548871) (lf 3244369) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 1116991671687970868) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 7231799293808627335180) (lf 1630279) (lf 1630279)) (lf 127008828350631)) (node (node (lf 614411) (lf 1080947480969019403) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 954873077803057216) (lf 16040452267) (lf 16040452267)) (node (lf 1679437) (lf 107759119400980) (lf 1679437) (lf 1679437)) (lf 7584161841)) (node (node (lf 118207768879251) (lf 117656200593419) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015642841255) (lf 9150611993433217990732) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531272257522516036) (lf 7453232287984164061210) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1040497)) (node (node (lf 1279039888305586188) (lf 1080947481909264408) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356211743) (lf 6272568599774962565128) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832804045) (lf 7453376411968333201450) (lf 14832804045) (lf 14832804045)) (lf 3227943))) (node (node (node (lf 1597579) (lf 3539291) (lf 1597579) (lf 1597579)) (node (lf 12416589991) (lf 1008905281033994292) (lf 12416589991) (lf 12416589991)) (node (lf 127007486189767) (lf 747674509326467084) (lf 127007486189767) (lf 127007486189767)) (lf 66527500738633)) (node (node (lf 253963) (lf 1116987274916986924) (lf 253963) (lf 253963)) (node (lf 16174686353) (lf 1035944469373550656) (lf 16174686353) (lf 16174686353)) (node (lf 5436465227) (lf 7453178242589612261398) (lf 5436465227) (lf 5436465227)) (lf 2023651)) (node (node (lf 31337759301641) (lf 702645109048705048) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558553) (lf 981902374967394390) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511405016791359471638) (lf 909811792493494298) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3547567)) (node (node (lf 6375596055) (lf 85770363207708) (lf 6375596055) (lf 6375596055)) (node (lf 35738356228129) (lf 738665111585325064) (lf 35738356228129) (lf 35738356228129)) (node (lf 123160269373646) (lf 7453376419664914595896) (lf 123160269373646) (lf 123160269373646)) (lf 3244337))) (node (node (node (lf 9463472261) (lf 3342697) (lf 9463472261) (lf 9463472261)) (node (lf 1342104577746755594) (lf 1116992771199598646) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 57729796874311) (lf 8781559983183671934988) (lf 57729796874311) (lf 57729796874311)) (lf 129757540335786)) (node (node (lf 11879456909) (lf 102258876825611) (lf 11879456909) (lf 11879456909)) (node (lf 31339638579221) (lf 119855223881792) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750412365) (lf 765694405394120726) (lf 53331750412365) (lf 53331750412365)) (lf 8523800663)) (node (node (lf 101715631349911) (lf 9150404799263056248856) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416622745) (lf 1117019159881777254) (lf 12416622745) (lf 12416622745)) (node (lf 48934106603545) (lf 7453232293481722200100) (lf 48934106603545) (lf 48934106603545)) (lf 3293455)) (node (node (lf 1008894837687255184) (lf 819749698637578284) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14161584323) (lf 891787498379329544) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 8191264200311683235902) (lf 1859683) (lf 1859683)) (lf 3277113))) (node (node (node (lf 1188963496369373188) (lf 3408249) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 97318390292645) (lf 954865381221597242) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 855771894291628052) (lf 110514274869385) (lf 110514274869385)) (lf 1648379043718676558)) (node (node (lf 29139004497941) (lf 136347495432203) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772698647) (lf 9150539933640156676168) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107619411) (lf 8191264178321450680342) (lf 6107619411) (lf 6107619411)) (lf 66527500640313)) (node (node (lf 85232590957989897410068490) (lf 8412616101106624823320) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911211163) (lf 7231754255613330292744) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558295504352788506) (lf 7453250308979743342630) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293467)) (node (node (lf 15235080355) (lf 819754092523339828) (lf 15235080355) (lf 15235080355)) (node (lf 97926681115943860034904068) (lf 765688905285664780) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1603338648727093284) (lf 108858631192646) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3227973)))) (node (node (node (node (lf 286739) (lf 3391829) (lf 286739) (lf 286739)) (node (lf 10847144912192639614982) (lf 8412616116499787612212) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 47834057990211) (lf 6272586616372495335436) (lf 47834057990211) (lf 47834057990211)) (lf 135805189808295)) (node (node (lf 1663115) (lf 810733698323546123) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 1035937872303685696) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 111056043720724) (lf 44535388872717) (lf 44535388872717)) (lf 132507124990128)) (node (node (lf 963853893275631750) (lf 119855223881735) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135802505322663) (lf 8412679184486756958292) (lf 135802505322663) (lf 135802505322663)) (node (lf 1531272257522401300) (lf 7231889373497756303386) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 991329)) (node (node (lf 846764701413228684) (lf 7527082315773431414812) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 69823216705591) (lf 675614716802023432) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034767) (lf 909820590197129258) (lf 53332690034767) (lf 53332690034767)) (lf 3162411))) (node (node (node (lf 7158066364012550996100) (lf 3342687) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879620745) (lf 7896044233139708969014) (lf 11879620745) (lf 11879620745)) (node (lf 127008023109831) (lf 8191120057635816423436) (lf 127008023109831) (lf 127008023109831)) (lf 13282196226605860028488)) (node (node (lf 1187979) (lf 900818886352863243) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 981902372551442496) (lf 3959857203) (lf 3959857203)) (node (lf 5302214727) (lf 7453205264187376533526) (lf 5302214727) (lf 5302214727)) (lf 1859763)) (node (node (lf 31338296188949) (lf 774702707247513624) (lf 31338296188949) (lf 31338296188949)) (node (lf 66524816023605) (lf 9150621006130030886998) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804653068487) (lf 8781559990880253329434) (lf 135804653068487) (lf 135804653068487)) (lf 3260681)) (node (node (lf 53328528793629) (lf 9150539909450900865052) (lf 53328528793629) (lf 53328528793629)) (node (lf 35737953509409) (lf 7453313342881852227592) (lf 35737953509409) (lf 35737953509409)) (node (lf 53332690018385) (lf 909828286778523704) (lf 53332690018385) (lf 53332690018385)) (lf 3375413))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 12550758563) (lf 7822338321638029361206) (lf 12550758563) (lf 12550758563)) (node (lf 57729259986953) (lf 792716001010696212) (lf 57729259986953) (lf 57729259986953)) (lf 1941709)) (node (node (lf 792721505079361672) (lf 109960223064128) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1387139475112869908) (lf 1080989262411497536) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 62128917192783) (lf 792716004769005590) (lf 62128917192783) (lf 62128917192783)) (lf 7986667575)) (node (node (lf 101165338640520) (lf 900803493190172696) (lf 101165338640520) (lf 101165338640520)) (node (lf 1116994424628740248) (lf 134703730999316) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 53332287332425) (lf 7305703376888051138596) (lf 53332287332425) (lf 53332287332425)) (lf 3227925)) (node (node (lf 1335331) (lf 981879282807078956) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 909801897425715208) (lf 15235342531) (lf 15235342531)) (node (lf 1876195) (lf 891820483728162884) (lf 1876195) (lf 1876195)) (lf 3473723))) (node (node (node (lf 9731907717) (lf 3187075) (lf 9731907717) (lf 9731907717)) (node (lf 103915460010125) (lf 1026922976333267002) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490487432) (lf 909817289648668692) (lf 13490487432) (lf 13490487432)) (lf 16175194343)) (node (node (lf 83417800140907063963435012) (lf 1008916274136809479) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638307581975) (lf 8855446071655795523656) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916739) (lf 82470352125974) (lf 14295916739) (lf 14295916739)) (lf 136905708437688)) (node (node (lf 981870491076804746) (lf 918817895323631640) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 846779546229620890) (lf 675614712372822024) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245066907) (lf 7453367402570055188518) (lf 122610245066907) (lf 122610245066907)) (lf 3490077)) (node (node (lf 55528894341157) (lf 819754096684089396) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747322053) (lf 882782497342128140) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099008066820014244) (lf 1071967769371279434) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3293511)))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 8412634130898297126964) (lf 15503581351) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 7453178237092054122508) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1108016365720617126)) (node (node (lf 9887797112474035109892) (lf 1026906483658555403) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 167133284016172) (lf 954875276826345536) (lf 167133284016172) (lf 167133284016172)) (node (lf 130305886871693) (lf 5906235412) (lf 130305886871693) (lf 130305886871693)) (lf 974931)) (node (node (lf 1253401) (lf 1080989262411497483) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 1008922873220038740) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134155184283844) (lf 7231916395095520575514) (lf 134155184283844) (lf 134155184283844)) (lf 794689)) (node (node (lf 2214846491) (lf 7822239228152575868956) (lf 2214846491) (lf 2214846491)) (node (lf 11732696719620923899934) (lf 6272586614173472079880) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 69825364451415) (lf 7453367408067613327408) (lf 69825364451415) (lf 69825364451415)) (lf 3309867))) (node (node (node (lf 2483101701) (lf 3424613) (lf 2483101701) (lf 2483101701)) (node (lf 101166882275492) (lf 900819985864589366) (lf 101166882275492) (lf 101166882275492)) (node (lf 8486466157489772093574) (lf 7231979437793722482700) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 15906463915)) (node (node (lf 1433739) (lf 1080962874132037643) (lf 1433739) (lf 1433739)) (node (lf 12148170915) (lf 1080981565829988416) (lf 12148170915) (lf 12148170915)) (node (lf 7449731143) (lf 7453223278585886048278) (lf 7449731143) (lf 7449731143)) (lf 2007269)) (node (node (lf 48932092846101) (lf 8855247886883911794712) (lf 48932092846101) (lf 48932092846101)) (node (lf 11511308765289750364184) (lf 1008926171754922074) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 999917328870719638) (lf 7453250305681208459296) (lf 999917328870719638) (lf 999917328870719638)) (lf 3195149)) (node (node (lf 10625756967207516225564) (lf 9150611967044938924060) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1597507) (lf 855758701360300040) (lf 1597507) (lf 1597507)) (node (lf 6510338081) (lf 882809985938522174) (lf 6510338081) (lf 6510338081)) (lf 3506485))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 954863185017077814) (lf 26941055131661) (lf 26941055131661)) (node (lf 57730333745221) (lf 82469277843476) (lf 57730333745221) (lf 57730333745221)) (lf 16175177901)) (node (node (lf 1812127763) (lf 117653516058635) (lf 1812127763) (lf 1812127763)) (node (lf 1098981675520925874) (lf 126452293746752) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12396716465226540220488) (lf 855766398478565398) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 16577781975)) (node (node (lf 32437673631771) (lf 981868287690801176) (lf 32437673631771) (lf 32437673631771)) (node (lf 1414164371814629418) (lf 1103492970789290026) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426865689) (lf 7453367401470543560740) (lf 66526426865689) (lf 66526426865689)) (lf 3277079)) (node (node (lf 3422871587) (lf 94566456229932) (lf 3422871587) (lf 3422871587)) (node (lf 55530236715075) (lf 74773770665992) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007331) (lf 107759119499332) (lf 15504007331) (lf 15504007331)) (lf 3211583))) (node (node (node (lf 110511187435657) (lf 774702701744422923) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707655931444491223180) (lf 102263037624378) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12175256455500821782538) (lf 909820588183601172) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 16040911023)) (node (node (lf 30238650343447) (lf 1080976068271767559) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104703966975552176150) (lf 9150666034429723279432) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134419) (lf 6272631660065350516762) (lf 14430134419) (lf 14430134419)) (lf 1941725)) (node (node (lf 18143888236565) (lf 963853891597418520) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107357) (lf 909801896485748744) (lf 12685107357) (lf 12685107357)) (node (lf 990912328639266970) (lf 8191264187117543702566) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211553)) (node (node (lf 12148056227) (lf 918833285130879028) (lf 12148056227) (lf 12148056227)) (node (lf 125907571875973) (lf 76971719688204) (lf 125907571875973) (lf 125907571875973)) (lf 61029942616103) (lf 3195211))))) (node (node (node (node (node (lf 155653) (lf 3539277) (lf 155653) (lf 155653)) (node (lf 15369412773) (lf 1026919677798383668) (lf 15369412773) (lf 15369412773)) (node (lf 8412670170696942895236) (lf 6124994649384040972300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 108203214755541699262988326)) (node (node (lf 106507) (lf 1008889885857349639) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 1026922978078392378) (lf 16040468655) (lf 16040468655)) (node (lf 14698537163) (lf 104458973855764) (lf 14698537163) (lf 14698537163)) (lf 7584210993)) (node (node (lf 84023517546408279848181766) (lf 1080980466318344203) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107859607) (lf 963882478899740748) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972369429) (lf 6272640667264605274138) (lf 48933972369429) (lf 48933972369429)) (lf 8523735103)) (node (node (lf 1279039888305635348) (lf 9150620972045170425880) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1564735) (lf 5682272789415183171592) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 7453313361573549899818) (lf 15101305045) (lf 15101305045)) (lf 3227941))) (node (node (node (lf 1335431) (lf 3359067) (lf 1335431) (lf 1335431)) (node (lf 11879637157) (lf 9150539922645040398388) (lf 11879637157) (lf 11879637157)) (node (lf 118210990497987) (lf 7305649320498383061004) (lf 118210990497987) (lf 118210990497987)) (lf 62129454243913)) (node (node (lf 7527046280383705464964) (lf 819749693805658123) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686383) (lf 981901273039798336) (lf 16174686383) (lf 16174686383)) (node (lf 1062970472097464460) (lf 6980042772) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1666396739890462770)) (node (node (lf 18143619768329) (lf 136348771008632) (lf 18143619768329) (lf 18143619768329)) (node (lf 35737953558581) (lf 1035944470984310868) (lf 35737953558581) (lf 35737953558581)) (node (lf 52232641372183) (lf 7453340374375221149722) (lf 52232641372183) (lf 52232641372183)) (lf 3252619)) (node (node (lf 4228112411) (lf 954848888547180572) (lf 4228112411) (lf 4228112411)) (node (lf 12819284142) (lf 693629115311538184) (lf 12819284142) (lf 12819284142)) (node (lf 123710025162959) (lf 909823888732012592) (lf 123710025162959) (lf 123710025162959)) (lf 3522861))) (node (node (node (lf 2483200005) (lf 3178857) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 1026920777310011446) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 909804095912099852) (lf 57729259987013) (lf 57729259987013)) (lf 130857723248842)) (node (node (lf 927837190414745734) (lf 1026920777309929483) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12550824099) (lf 1035947767908483136) (lf 12550824099) (lf 12550824099)) (node (lf 14966972615) (lf 747680007421476886) (lf 14966972615) (lf 14966972615)) (lf 8121147479)) (node (node (lf 84628054252200188107210772) (lf 7379517368183718068248) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416639129) (lf 1117015861346893920) (lf 12416639129) (lf 12416639129)) (node (lf 53332287348821) (lf 909815091028377632) (lf 53332287348821) (lf 53332287348821)) (lf 3211535)) (node (node (lf 123705863938193) (lf 819749694476828716) (lf 123705863938193) (lf 123705863938193)) (node (lf 97322144410151951708749891) (lf 882780299661443080) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123709958095008) (lf 891817186803892286) (lf 123709958095008) (lf 123709958095008)) (lf 3522871))) (node (node (node (lf 1630343) (lf 3539315) (lf 1630343) (lf 1630343)) (node (lf 1351106279510458380) (lf 1035927978309894198) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 57729796874249) (lf 765696601867108372) (lf 57729796874249) (lf 57729796874249)) (lf 62129856897103)) (node (node (lf 14161240211) (lf 131948912050183) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 8486421118188385828936) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167571) (lf 891795196571336726) (lf 5839167571) (lf 5839167571)) (lf 8121147449)) (node (node (lf 85232590831888008332066826) (lf 83571339952152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559963) (lf 630578715964833800) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909840411) (lf 909817291662245924) (lf 52232909840411) (lf 52232909840411)) (lf 3195163)) (node (node (lf 15235063971) (lf 963864886713696300) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 720652908340871180) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603338648727339076) (lf 909835983359918150) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3547567)))) (node (node (node (node (lf 155659) (lf 3293521) (lf 155659) (lf 155659)) (node (lf 1324087979878400006) (lf 98964502741044) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 56629748359235) (lf 7453160222693544607756) (lf 56629748359235) (lf 56629748359235)) (lf 135805726941383)) (node (node (lf 1155211) (lf 1116976279800709144) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 963880277192015936) (lf 12819226791) (lf 12819226791)) (node (lf 44535388921925) (lf 909835981346619412) (lf 44535388921925) (lf 44535388921925)) (lf 62129454063665)) (node (node (lf 118209782161559) (lf 1008926169741606923) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841239) (lf 9150621000632472748108) (lf 105015642841239) (lf 105015642841239)) (node (lf 1531272257522515988) (lf 747682205907861530) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1040481)) (node (node (lf 103914654638235) (lf 1116976278928293912) (lf 103914654638235) (lf 103914654638235)) (node (lf 69823350956087) (lf 6493929528659879837704) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832803997) (lf 909820588586516522) (lf 14832803997) (lf 14832803997)) (lf 3260711))) (node (node (node (lf 1335443) (lf 3162463) (lf 1335443) (lf 1335443)) (node (lf 11879637129) (lf 1080962875072053300) (lf 11879637129) (lf 11879637129)) (node (lf 127008023060679) (lf 747674509863337996) (lf 127008023060679) (lf 127008023060679)) (lf 13282160193960349040712)) (node (node (lf 647179) (lf 819754091852234763) (lf 647179) (lf 647179)) (node (lf 1080961229026328720) (lf 1080980466318344256) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5436465223) (lf 693636811892932630) (lf 5436465223) (lf 5436465223)) (lf 2023635)) (node (node (lf 48929945346057) (lf 702645113209454616) (lf 48929945346057) (lf 48929945346057)) (node (lf 66524816023607) (lf 8412724221582542372950) (lf 66524816023607) (lf 66524816023607)) (node (lf 122609976631495) (lf 909811793030365210) (lf 122609976631495) (lf 122609976631495)) (lf 3178761)) (node (node (lf 6375858207) (lf 9150485866255372320796) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 7453232278088559411208) (lf 35738356162593) (lf 35738356162593)) (node (lf 123160269340878) (lf 909828285167910968) (lf 123160269340878) (lf 123160269340878)) (lf 3260721))) (node (node (node (lf 11074084997) (lf 3162479) (lf 11074084997) (lf 11074084997)) (node (lf 1342104577679573002) (lf 100064014368822) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 44535120453641) (lf 738672804676943892) (lf 44535120453641) (lf 44535120453641)) (lf 130857051963562)) (node (node (lf 10805715081) (lf 954865381221548043) (lf 10805715081) (lf 10805715081)) (node (lf 29140480991253) (lf 1080987063388209216) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843434573) (lf 765694405930991638) (lf 62127843434573) (lf 62127843434573)) (lf 8523800631)) (node (node (lf 101715094462601) (lf 819738703521300504) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622837) (lf 1117024657439916144) (lf 16711622837) (lf 16711622837)) (node (lf 53332287348761) (lf 7305676355290286866468) (lf 53332287348761) (lf 53332287348761)) (lf 3326223)) (node (node (lf 123156108116120) (lf 900814488306450476) (lf 123156108116120) (lf 123156108116120)) (node (lf 15235326147) (lf 891787498916200456) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 909831585313407038) (lf 6913040483) (lf 6913040483)) (lf 3359035))) (node (node (node (lf 9740205143286557491204) (lf 3424633) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103915460059301) (lf 963872580610555962) (lf 103915460059301) (lf 103915460059301)) (node (lf 13490503876) (lf 882793492458504212) (lf 13490503876) (lf 13490503876)) (lf 1648386740367253582)) (node (node (lf 46731190542357) (lf 136348770959424) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508519) (lf 954873080621727816) (lf 65424767508519) (lf 65424767508519)) (node (lf 6107586627) (lf 909809595080851478) (lf 6107586627) (lf 6107586627)) (lf 13872496543862660726840)) (node (node (lf 120409073885339) (lf 9150485864056349065240) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844221098) (lf 7453115184498247565320) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12765570287405265141786) (lf 7453277330577507614758) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3375389)) (node (node (lf 12013887651) (lf 7527091336166825705524) (lf 12013887651) (lf 12013887651)) (node (lf 112713432342723) (lf 792710503452540940) (lf 112713432342723) (lf 112713432342723)) (node (lf 1099008066820260036) (lf 111056580640842) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3162439)))) (node (node (node (node (lf 548883) (lf 3424597) (lf 548883) (lf 548883)) (node (lf 12282290339) (lf 9150485879449511854132) (lf 12282290339) (lf 12282290339)) (node (lf 56630151012419) (lf 6493947545257412608012) (lf 56630151012419) (lf 56630151012419)) (lf 1108016365720846502)) (node (node (lf 1155085) (lf 819740897712504843) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 1080973869248479296) (lf 62126769446957) (lf 62126769446957)) (node (lf 1495239061920104460) (lf 111056580591636) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 132507124990128)) (node (node (lf 7896026202252887867526) (lf 119855223881739) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322647) (lf 963886876946251860) (lf 135802505322647) (lf 135802505322647)) (node (lf 134155184283858) (lf 7453250302382673575962) (lf 134155184283858) (lf 134155184283858)) (lf 991297)) (node (node (lf 990879889489084556) (lf 810733703289798684) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11732417495893935570974) (lf 8781325793804024987656) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 69825498701911) (lf 8781559999676346351658) (lf 69825498701911) (lf 69825498701911)) (lf 3195179))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 12416491657) (lf 8412553067204515938358) (lf 12416491657) (lf 12416491657)) (node (lf 7896134315035445444742) (lf 7305703363693911605260) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16040960227)) (node (node (lf 1187975) (lf 918833285130780683) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 1008923970718318656) (lf 3959873587) (lf 3959873587)) (node (lf 6375989323) (lf 6125057705276382412822) (lf 6375989323) (lf 6375989323)) (lf 1728691)) (node (node (lf 48930482233365) (lf 6715425574329711493144) (lf 48930482233365) (lf 48930482233365)) (node (lf 66524279119897) (lf 1035945570495938646) (lf 66524279119897) (lf 66524279119897)) (node (lf 122609976533143) (lf 1071941381092212762) (lf 122609976533143) (lf 122609976533143)) (lf 3293449)) (node (node (lf 35736342732825) (lf 954848891365916700) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362543153) (lf 7231979435594699227144) (lf 4362543153) (lf 4362543153)) (node (lf 53332690018337) (lf 101162049798200) (lf 53332690018337) (lf 53332690018337)) (lf 3391797))) (node (node (node (lf 13221798021) (lf 3309935) (lf 13221798021) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 9150503894947532996662) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933703852101) (lf 882787994900283412) (lf 48933703852101) (lf 48933703852101)) (lf 1941677)) (node (node (lf 1204243) (lf 112155286831115) (lf 1204243) (lf 1204243)) (node (lf 1387137825643986964) (lf 1117018059967332416) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 62127843418185) (lf 8781442895090918227990) (lf 62127843418185) (lf 62127843418185)) (lf 16712130791)) (node (node (lf 828750302635278472) (lf 918817891968090136) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1531963) (lf 1103492969447112726) (lf 1531963) (lf 1531963)) (node (lf 53332287332377) (lf 7453277329477995986980) (lf 53332287332377) (lf 53332287332377)) (lf 3162391)) (node (node (lf 2617548835) (lf 1008900880973955116) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 8191264170624869285896) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 891820484265033796) (lf 15369789635) (lf 15369789635)) (lf 3506491))) (node (node (node (lf 10268778629) (lf 3219847) (lf 10268778629) (lf 10268778629)) (node (lf 130303739076749) (lf 1035930175722225722) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 90165322481684) (lf 1663051) (lf 1663051)) (lf 16175194319)) (node (node (lf 83418980732527781374738436) (lf 1008916274136809483) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65425170161703) (lf 9150611991234194735176) (lf 65425170161703) (lf 65425170161703)) (node (lf 14295916691) (lf 7231844337501482516506) (lf 14295916691) (lf 14295916691)) (lf 16712106168)) (node (node (lf 981886983818403978) (lf 8412670144302153367576) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 855786745484361882) (lf 693629111150739464) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245001371) (lf 7453376409769309945894) (lf 122610245001371) (lf 122610245001371)) (lf 3522845)) (node (node (lf 10773132750418740527108) (lf 837768491032854580) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840344261) (lf 891789696731086860) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 999910174930747466) (lf 1892455) (lf 1892455)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 15503646887) (lf 9150503893848021368884) (lf 15503646887) (lf 15503646887)) (node (lf 98531217821732469624815622) (lf 8781343810401557757964) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129454243941)) (node (node (lf 9887797121270128132100) (lf 1080949679992307723) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1369155863667154988) (lf 963882476215304256) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 130305886822541) (lf 122052099571732) (lf 130305886822541) (lf 130305886822541)) (lf 974899)) (node (node (lf 18143619768341) (lf 1117019160485757030) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651925142) (lf 8486529211176512684116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 7453277323980437848090) (lf 1761367) (lf 1761367)) (lf 3162371)) (node (node (lf 2214846487) (lf 9150404801462079504412) (lf 2214846487) (lf 2214846487)) (node (lf 11732696719070832541726) (lf 6493947543058389352456) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 69825364451407) (lf 7453376415266868084784) (lf 69825364451407) (lf 69825364451407)) (lf 3375405))) (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (node (lf 96768164659336) (lf 918834384642506806) (lf 96768164659336) (lf 96768164659336)) (node (lf 8486466157489704943750) (lf 7453340366678639755276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040878283)) (node (node (lf 1695883) (lf 1116991672963498036) (lf 1695883) (lf 1695883)) (node (lf 12148170899) (lf 1117010363385823296) (lf 12148170899) (lf 12148170899)) (node (lf 7449862223) (lf 6272640665065582018582) (lf 7449862223) (lf 7449862223)) (lf 2007253)) (node (node (lf 31338296188937) (lf 9150395792063801491480) (lf 31338296188937) (lf 31338296188937)) (node (lf 11511308769138242404376) (lf 9150612001129799385178) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1108007568553951382) (lf 7453277327278972731424) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3244301)) (node (node (lf 10625756967207516225560) (lf 9150620974244193681436) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4765294659) (lf 855758702970912776) (lf 4765294659) (lf 4765294659)) (node (lf 6510288977) (lf 882809986475393086) (lf 6510288977) (lf 6510288977)) (lf 3522869))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 963870384271835190) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166948361) (lf 82470351585300) (lf 48933166948361) (lf 48933166948361)) (lf 15906676941)) (node (node (lf 10403111059) (lf 119852807749643) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296319140) (lf 1117024657037197376) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12396716473473078771788) (lf 7453367393773962166294) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 16577781943)) (node (node (lf 50031738724379) (lf 1026904284635594776) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629402) (lf 1103492971191943216) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 103971162662587912732344344) (lf 7453376408669798318116) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3293463)) (node (node (lf 6644097059) (lf 9150485875051465343020) (lf 6644097059) (lf 6644097059)) (node (lf 46734412128323) (lf 1071931485487497224) (lf 46734412128323) (lf 46734412128323)) (node (lf 1859779) (lf 107759119564868) (lf 1859779) (lf 1859779)) (lf 3244351))) (node (node (node (lf 13490069641) (lf 819738698689216523) (lf 13490069641) (lf 13490069641)) (node (lf 8707709976289488437388) (lf 7822338323837052616762) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12175256455500754599946) (lf 909823886718533652) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1080995317645164718)) (node (node (lf 47832447000599) (lf 1080976068271767563) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957927) (lf 1080973870188331080) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569923) (lf 7453223280784909303834) (lf 14698569923) (lf 14698569923)) (lf 1941693)) (node (node (lf 18143888236557) (lf 981868290106933272) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058221) (lf 74772159561736) (lf 12685058221) (lf 12685058221)) (node (lf 999919527894007962) (lf 909818391173873702) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244321)) (node (node (lf 15369281699) (lf 954862082686713908) (lf 15369281699) (lf 15369281699)) (node (lf 117111747289221) (lf 999876089398591500) (lf 117111747289221) (lf 117111747289221)) (lf 65427989127207) (lf 3342667))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 286725) (lf 286725)) (node (lf 15369281669) (lf 1035926877187342388) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172895966150788) (lf 6272568601973985820684) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407143526599)) (node (node (lf 221195) (lf 1008889885857349643) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 1035930177333149754) (lf 11745452199) (lf 11745452199)) (node (lf 14698504387) (lf 909834881834975252) (lf 14698504387) (lf 14698504387)) (lf 62129856716849)) (node (node (lf 84023517546408279781031942) (lf 1117009265149542484) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669479) (lf 9150566957436944203852) (lf 135802102669479) (lf 135802102669479)) (node (lf 46734814781461) (lf 6494001596149522546714) (lf 46734814781461) (lf 46734814781461)) (lf 69826438225983)) (node (node (lf 1279039888305635340) (lf 1035911485635477528) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356244535) (lf 6051207670890045292552) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 7453340383171314171946) (lf 15101305037) (lf 15101305037)) (lf 3162407))) (node (node (node (lf 1204363) (lf 3473755) (lf 1204363) (lf 1204363)) (node (lf 12416508069) (lf 954862085505450036) (lf 12416508069) (lf 12416508069)) (node (lf 127007083520195) (lf 7453223273088327909388) (lf 127007083520195) (lf 127007083520195)) (lf 66527500755017)) (node (node (lf 7527046286980976582794) (lf 1008900880973791243) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879686289) (lf 1008922871206674496) (lf 11879686289) (lf 11879686289)) (node (lf 1062970472097415308) (lf 6272586621870053474326) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2007267)) (node (node (lf 31338296188951) (lf 6346382606463792283672) (lf 31338296188951) (lf 31338296188951)) (node (lf 31339772813337) (lf 1080980467258097748) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038939215151174) (lf 7453367395972985421850) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293443)) (node (node (lf 6375596059) (lf 981870486714056732) (lf 6375596059) (lf 6375596059)) (node (lf 105015844192430) (lf 7453205256490795139080) (lf 105015844192430) (lf 105015844192430)) (node (lf 1008928926708973774) (lf 8781560002974881234992) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3178801))) (node (node (node (lf 4630683653) (lf 3228009) (lf 4630683653) (lf 4630683653)) (node (lf 10994520700901422022666) (lf 1035927976698970166) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 40136939708425) (lf 909804096448970764) (lf 40136939708425) (lf 40136939708425)) (lf 130857723248810)) (node (node (lf 9731940489) (lf 1035927978913873974) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 1080983764853276736) (lf 12550824083) (lf 12550824083)) (node (lf 16040714439) (lf 6494019608349008805910) (lf 16040714439) (lf 16040714439)) (lf 8121147447)) (node (node (lf 84628054252196339615170568) (lf 7822239225953552613400) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16711622839) (lf 1035953267077333092) (lf 16711622839) (lf 16711622839)) (node (lf 48934106603593) (lf 909815091565248544) (lf 48934106603593) (lf 48934106603593)) (lf 3244303)) (node (node (lf 123705863905425) (lf 7896026213243641315372) (lf 123705863905425) (lf 123705863905425)) (node (lf 13356277955) (lf 882780300735184904) (lf 13356277955) (lf 13356277955)) (node (lf 15101313184) (lf 909831583702794302) (lf 15101313184) (lf 15101313184)) (lf 3178809))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 1351104630041640972) (lf 1080963974583681078) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 57730333745161) (lf 882790193923571732) (lf 57730333745161) (lf 57730333745161)) (lf 69826572574799)) (node (node (lf 945853788618670227) (lf 131948912050187) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 34638441930791) (lf 8855355999663247949896) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107603027) (lf 909809593470238742) (lf 6107603027) (lf 6107603027)) (lf 8121032761)) (node (node (lf 85232590957989897477251082) (lf 7527172385566955733016) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911276715) (lf 5534653800828964536328) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558297154224275530) (lf 8781559996377811468324) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244315)) (node (node (lf 11476983971) (lf 9150620983040286703660) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 738667307118788620) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727339044) (lf 108857557385286) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3457347)))) (node (node (node (node (lf 286731) (lf 3342673) (lf 286731) (lf 286731)) (node (lf 1324114368157466630) (lf 7527172400960118521908) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 56630151028807) (lf 675616915288408076) (lf 56630151028807) (lf 56630151028807)) (lf 135805726941351)) (node (node (lf 1269899) (lf 83571339624459) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 981894675969933376) (lf 16040452263) (lf 16040452263)) (node (lf 44535388921869) (lf 108857020432404) (lf 44535388921869) (lf 44535388921869)) (lf 132507192107185)) (node (node (lf 118209782145171) (lf 1080983764853276683) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 1035940072937799756) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544182333624451366932) (lf 747682206444732442) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1040449)) (node (node (lf 103914654638221) (lf 6715425576528734748700) (lf 103914654638221) (lf 103914654638221)) (node (lf 69823350956063) (lf 7453160220494521352200) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832738461) (lf 909820589123387434) (lf 14832738461) (lf 14832738461)) (lf 3309863))) (node (node (node (lf 1597587) (lf 3277151) (lf 1597587) (lf 1597587)) (node (lf 12416508041) (lf 1116991672091082804) (lf 12416508041) (lf 12416508041)) (node (lf 127007486173379) (lf 7305676342096147333132) (lf 127007486173379) (lf 127007486173379)) (lf 13282196222757368004680)) (node (node (lf 647199) (lf 837768490630152203) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 1117009263874179136) (lf 1466419) (lf 1466419)) (node (lf 6376005711) (lf 8781343815899115896854) (lf 6376005711) (lf 6376005711)) (lf 2023603)) (node (node (lf 48932092846103) (lf 6715389545532692463640) (lf 48932092846103) (lf 48932092846103)) (node (lf 66524279136281) (lf 1008923972731666518) (lf 66524279136281) (lf 66524279136281)) (node (lf 122609976631447) (lf 8191264180520473935898) (lf 122609976631447) (lf 122609976631447)) (lf 3211529)) (node (node (lf 86441664369572614550798358) (lf 900805695837372444) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592305) (lf 7453250292487068925960) (lf 4362592305) (lf 4362592305)) (node (lf 122610177982670) (lf 909828285704781880) (lf 122610177982670) (lf 122610177982670)) (lf 3309873))) (node (node (node (lf 13221568645) (lf 3244399) (lf 13221568645) (lf 13221568645)) (node (lf 11611234467) (lf 9150485880549023481910) (lf 11611234467) (lf 11611234467)) (node (lf 57730333745223) (lf 747680004065902612) (lf 57730333745223) (lf 57730333745223)) (lf 1974509)) (node (node (lf 11879456905) (lf 1080966172666970123) (lf 11879456905) (lf 11879456905)) (node (lf 31339638464533) (lf 1117015860944044096) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412361) (lf 8781415873493153955862) (lf 53331750412361) (lf 53331750412361)) (lf 7986798679)) (node (node (lf 101715631349897) (lf 837753097870065688) (lf 101715631349897) (lf 101715631349897)) (node (lf 136901614280857) (lf 1103492968507588616) (lf 136901614280857) (lf 136901614280857)) (node (lf 48934106505241) (lf 7453250307880231714852) (lf 48934106505241) (lf 48934106505241)) (lf 3178773)) (node (node (lf 123156108116112) (lf 954857684640202796) (lf 123156108116112) (lf 123156108116112)) (node (lf 13624729795) (lf 891787499989942280) (lf 13624729795) (lf 13624729795)) (node (lf 6913024067) (lf 8781560010671462629438) (lf 6913024067) (lf 6913024067)) (lf 3391803))) (node (node (node (lf 1188989884648439812) (lf 3449251) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 97318390243469) (lf 981886979388473402) (lf 97318390243469) (lf 97318390243469)) (node (lf 110514207752328) (lf 909815090625380372) (lf 110514207752328) (lf 110514207752328)) (lf 13503584177088541540430)) (node (node (lf 46732801155093) (lf 8456241163) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307680295) (lf 963880279876485192) (lf 34638307680295) (lf 34638307680295)) (node (lf 14430150867) (lf 8781559988681230073878) (lf 14430150867) (lf 14430150867)) (lf 16712122612)) (node (node (lf 120409073868947) (lf 900803496814116888) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844221082) (lf 630578719991365640) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610379350219) (lf 7453313359374526644262) (lf 122610379350219) (lf 122610379350219)) (lf 3440925)) (node (node (lf 15235113123) (lf 7822239241346715402292) (lf 15235113123) (lf 15235113123)) (node (lf 125907571876035) (lf 828739301008375820) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099008066820260004) (lf 999910174259544138) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3227975)))) (node (node (node (node (lf 548899) (lf 3473749) (lf 548899) (lf 548899)) (node (lf 15503515811) (lf 900818889976905780) (lf 15503515811) (lf 15503515811)) (node (lf 56630687948871) (lf 7231817308207136849932) (lf 56630687948871) (lf 56630687948871)) (lf 1071983720075411622)) (node (node (lf 42334217805837) (lf 85766202163211) (lf 42334217805837) (lf 42334217805837)) (node (lf 167130062790700) (lf 1117002666804314176) (lf 167130062790700) (lf 167130062790700)) (node (lf 1495237412451287052) (lf 111057654333460) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16175186096)) (node (node (lf 963870386017198214) (lf 1026943867054456843) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135801968320663) (lf 9150566961834990714964) (lf 135801968320663) (lf 135801968320663)) (node (lf 134154714497220) (lf 765696604417376282) (lf 134154714497220) (lf 134154714497220)) (lf 925793)) (node (node (lf 990895282853224602) (lf 6863008536317934354460) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 96114251527134608856891422) (lf 6051225685288554807304) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 69825498701855) (lf 7453313364872084783152) (lf 69825498701855) (lf 69825498701855)) (lf 3244331))) (node (node (node (lf 872488965) (lf 3375461) (lf 872488965) (lf 872488965)) (node (lf 12416589961) (lf 8486340043499488362550) (lf 12416589961) (lf 12416589961)) (node (lf 8486430125394151096454) (lf 7453277316283856453644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040960203)) (node (node (lf 1433745) (lf 963869282075574283) (lf 1433745) (lf 1433745)) (node (lf 12282405043) (lf 1026938369496236096) (lf 12282405043) (lf 12282405043)) (node (lf 7449731147) (lf 6272631657866327261206) (lf 7449731147) (lf 7449731147)) (lf 1108019663920054450)) (node (node (lf 31337759285257) (lf 810731500105793560) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023577) (lf 1080981566769725526) (lf 66524816023577) (lf 66524816023577)) (node (lf 135804653068439) (lf 7453223284083444187168) (lf 135804653068439) (lf 135804653068439)) (lf 3326217)) (node (node (lf 10625612834976808796184) (lf 8265105201110486532124) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362543137) (lf 7305766411889671651336) (lf 4362543137) (lf 4362543137)) (node (lf 6510338129) (lf 7305793463174249873470) (lf 6510338129) (lf 6510338129)) (lf 3424565))) (node (node (node (lf 73735) (lf 3342703) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 918834387998048310) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 909809593067159572) (lf 57729796874309) (lf 57729796874309)) (lf 16175177957)) (node (node (lf 1543675923) (lf 116553870213131) (lf 1543675923) (lf 1543675923)) (node (lf 1387139475112755220) (lf 125352782102592) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 101553901350691461298487368) (lf 7453313350578433622038) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 16712130775)) (node (node (lf 101165808427144) (lf 954846689523925016) (lf 101165808427144) (lf 101165808427144)) (node (lf 34638576050203) (lf 1103492969715548186) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 7453313358275015016484) (lf 66526426865737) (lf 66526426865737)) (lf 3211543)) (node (node (lf 2885984291) (lf 1080958476085624876) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 8781559980984648679432) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 891820485338775620) (lf 15369789603) (lf 15369789603)) (lf 3522875))) (node (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (node (lf 6936768500368374268044) (lf 1080966172667019322) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 50033081294923) (lf 909818389160312852) (lf 50033081294923) (lf 50033081294923)) (lf 16175194287)) (node (node (lf 83418980840614172431630340) (lf 1117002668079775816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855654) (lf 1026930674659786824) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698602707) (lf 7453205266386399789082) (lf 14698602707) (lf 14698602707)) (lf 2007277)) (node (node (lf 981886983751221386) (lf 954846692342661144) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685107381) (lf 882780298318872584) (lf 12685107381) (lf 12685107381)) (node (lf 999920078253867210) (lf 909818389563260966) (lf 999920078253867210) (lf 999920078253867210)) (lf 3490079)) (node (node (lf 10773348923200854310916) (lf 837768495193604148) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713432342661) (lf 909804095509004300) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731273482279) (lf 6980042832) (lf 57731273482279) (lf 57731273482279)) (lf 3490121)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 918833288486420532) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768226848774) (lf 7231844329804901122060) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 66527500755045)) (node (node (lf 9887797121271134789642) (lf 1116978478823964700) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 167133284139057) (lf 1117004865827602496) (lf 167133284139057) (lf 167133284139057)) (node (lf 1062970472097464516) (lf 6979977236) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 811091)) (node (node (lf 13745439023113) (lf 126452293746699) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 9150611997831264501844) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232775721031) (lf 792718202181648410) (lf 52232775721031) (lf 52232775721031)) (lf 3187075)) (node (node (lf 4228128799) (lf 819740902544556060) (lf 4228128799) (lf 4228128799)) (node (lf 105015844192430) (lf 7231817306008113594376) (lf 105015844192430) (lf 105015844192430)) (node (lf 105785658228184424395685918) (lf 909823887121399856) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3440941))) (node (node (node (lf 1409392645) (lf 3506533) (lf 1409392645) (lf 1409392645)) (node (lf 101166211170440) (lf 954863182198341686) (lf 101166211170440) (lf 101166211170440)) (node (lf 1646665) (lf 7453367388276404027404) (lf 1646665) (lf 1646665)) (lf 16040878251)) (node (node (lf 1433735) (lf 98964502642699) (lf 1433735) (lf 1433735)) (node (lf 12550856883) (lf 117656200593472) (lf 12550856883) (lf 12550856883)) (node (lf 13893198023) (lf 6494001593950499291158) (lf 13893198023) (lf 13893198023)) (lf 2007221)) (node (node (lf 48930482233353) (lf 810731504266543128) (lf 48930482233353) (lf 48930482233353)) (node (lf 11511308769138242387992) (lf 1117012562812010586) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1108003719927611542) (lf 7453313356075991760928) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260685)) (node (node (lf 10625756967207516209176) (lf 1035913684658733084) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 5033730115) (lf 7305793433487435923464) (lf 5033730115) (lf 5033730115)) (node (lf 53332287299617) (lf 882809987549134910) (lf 53332287299617) (lf 53332287299617)) (lf 3359031))) (node (node (node (lf 1122439) (lf 3424627) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 981884782781349942) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259970569) (lf 1071939182068416532) (lf 57729259970569) (lf 57729259970569)) (lf 15906480301)) (node (node (lf 12013723795) (lf 123151745286155) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319574692) (lf 131949851967552) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12396716473473078771784) (lf 882787995705966614) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16577650871)) (node (node (lf 32437673615379) (lf 1035911484024553496) (lf 32437673615379) (lf 32437673615379)) (node (lf 1414162721943142426) (lf 1103492971728814136) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 103972048106303450790821912) (lf 891802892078989348) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3326231)) (node (node (lf 11208532131) (lf 900814491930394668) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021443) (lf 74773770731528) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859747) (lf 909835981749305414) (lf 1859747) (lf 1859747)) (lf 3277119))) (node (node (node (lf 13490135177) (lf 837753097467133963) (lf 13490135177) (lf 13490135177)) (node (lf 11879702699) (lf 8855355991966666555450) (lf 11879702699) (lf 11879702699)) (node (lf 13893214411) (lf 96762392346644) (lf 13893214411) (lf 13893214411)) (lf 1974385)) (node (node (lf 84022336846697872777953286) (lf 1117004867103031372) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957911) (lf 1117002667207360584) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569875) (lf 738675006653104154) (lf 14698569875) (lf 14698569875)) (lf 1810621)) (node (node (lf 15944730714125) (lf 8412724187497681911832) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058205) (lf 74772696432648) (lf 12685058205) (lf 12685058205)) (node (lf 15101305051) (lf 8781559997477323096102) (lf 15101305051) (lf 15101305051)) (lf 3277089)) (node (node (lf 12148121765) (lf 963869282075672628) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172896167502018) (lf 76972793430028) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 57731273252903) (lf 3440973))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 1080962874132135988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167501956) (lf 6493929530858903093260) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 131407143526567)) (node (node (lf 352267) (lf 1026904284635267083) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 1116994970625966138) (lf 12819226795) (lf 12819226795)) (node (lf 8043708269824413548682) (lf 107757508788244) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7584161873)) (node (node (lf 100615582834835) (lf 116556688949259) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669463) (lf 8486529206778466173004) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972254741) (lf 7231871359099246788634) (lf 48933972254741) (lf 48933972254741)) (lf 1040505)) (node (node (lf 1279038238836817932) (lf 9150666008041444212760) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823350956091) (lf 6124994647185017716744) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101304989) (lf 7453367404769078444074) (lf 15101304989) (lf 15101304989)) (lf 3211559))) (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 11208532105) (lf 981883683269722164) (lf 11208532105) (lf 11208532105)) (node (lf 118211393167559) (lf 7453232280287582666764) (lf 118211393167559) (lf 118211393167559)) (lf 62129454227529)) (node (node (lf 7527046286980775231620) (lf 1080958476085461003) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16174686381) (lf 1026937269984591936) (lf 16174686381) (lf 16174686381)) (node (lf 1695823) (lf 6493947550754970746902) (lf 1695823) (lf 1695823)) (lf 2007219)) (node (node (lf 48930482233367) (lf 6715317487938654404632) (lf 48930482233367) (lf 48930482233367)) (node (lf 66524279136309) (lf 1117009264277127252) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215151126) (lf 7453376403172240179226) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3318163)) (node (node (lf 4228112407) (lf 1116978477548437532) (lf 4228112407) (lf 4228112407)) (node (lf 35738356228145) (lf 7453223270889304653832) (lf 35738356228145) (lf 35738356228145)) (node (lf 123160269373654) (lf 7453340390867895566392) (lf 123160269373654) (lf 123160269373654)) (lf 3211569))) (node (node (node (lf 4630814725) (lf 3309929) (lf 4630814725) (lf 4630814725)) (node (lf 1342096881098178570) (lf 1080963973643763766) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 48933703852103) (lf 909804097522712588) (lf 48933703852103) (lf 48933703852103)) (lf 130857723052202)) (node (node (lf 10805715085) (lf 1080963973643681803) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 1117012562409111616) (lf 1482805) (lf 1482805)) (node (lf 16040845519) (lf 7453250300183650320406) (lf 16040845519) (lf 16040845519)) (lf 8523800679)) (node (node (lf 88520954929289) (lf 8412535036313332006936) (lf 88520954929289) (lf 88520954929289)) (node (lf 136901614297241) (lf 1117018060370149476) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526426882133) (lf 909815092638990368) (lf 66526426882133) (lf 66526426882133)) (lf 3260687)) (node (node (lf 88521156264080) (lf 9150404810258172526636) (lf 88521156264080) (lf 88521156264080)) (node (lf 13624713411) (lf 7453376393276635529224) (lf 13624713411) (lf 13624713411)) (node (lf 15101296800) (lf 909831584239665214) (lf 15101296800) (lf 15101296800)) (lf 3227961))) (node (node (node (lf 40133852209157) (lf 3375481) (lf 40133852209157) (lf 40133852209157)) (node (lf 1351106279510409228) (lf 1116992771602710582) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 99135754527523827993837576) (lf 909811792090447892) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1648386740367253606)) (node (node (lf 15944596496403) (lf 131950724382784) (lf 15944596496403) (lf 15944596496403)) (node (lf 34638441930775) (lf 9150503904843137646664) (lf 34638441930775) (lf 34638441930775)) (node (lf 5704933443) (lf 909809594007109654) (lf 5704933443) (lf 5704933443)) (lf 8120901689)) (node (node (lf 85232590957988797898440714) (lf 7822320290746845429784) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 105015911276699) (lf 5682227753418909384712) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224209946) (lf 90165859713060) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3277083)) (node (node (lf 12013854883) (lf 1116987274044571692) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 747674506507747340) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603336999258325028) (lf 108858631127110) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3195205)))) (node (node (node (node (lf 548875) (lf 3375445) (lf 548875) (lf 548875)) (node (lf 1324114369164140550) (lf 7822320306140008218676) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 56630687899719) (lf 6125012663782550487052) (lf 56630687899719) (lf 56630687899719)) (lf 131407143297191)) (node (node (lf 1400971) (lf 774704900767711243) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 1026930672914726976) (lf 16040583343) (lf 16040583343)) (node (lf 42336231399437) (lf 108858631045140) (lf 42336231399437) (lf 42336231399437)) (lf 16175186156)) (node (node (lf 819738705199775878) (lf 1117012563684425818) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642742935) (lf 1117004866230616140) (lf 105015642742935) (lf 105015642742935)) (node (lf 1531270608053633044) (lf 6494019610548032061466) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 991345)) (node (node (lf 121506840682637) (lf 810733699129049116) (lf 121506840682637) (lf 121506840682637)) (node (lf 34638576148511) (lf 675614716265152520) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826911) (lf 8191264189316566958122) (lf 1826911) (lf 1826911)) (lf 3326247))) (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 12416589989) (lf 7822257256844736544822) (lf 12416589989) (lf 12416589989)) (node (lf 127008023044291) (lf 7453250294686092181516) (lf 127008023044291) (lf 127008023044291)) (lf 13282196226605860044872)) (node (node (lf 1216014782356865030) (lf 98960341893131) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 3691421747) (lf 116556688949312) (lf 3691421747) (lf 3691421747)) (node (lf 7449747535) (lf 7010483406417541988374) (lf 7449747535) (lf 7449747535)) (lf 1859795)) (node (node (lf 18143619751945) (lf 774702703086764056) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737953542169) (lf 1026938371241181270) (lf 35737953542169) (lf 35737953542169)) (node (lf 118211661586583) (lf 909811794104107034) (lf 118211661586583) (lf 118211661586583)) (lf 3227913)) (node (node (lf 1318945) (lf 9150503880653881835548) (lf 1318945) (lf 1318945)) (node (lf 4362592289) (lf 7453277314084833198088) (lf 4362592289) (lf 4362592289)) (node (lf 1843297) (lf 8191264197013148352568) (lf 1843297) (lf 1843297)) (lf 3326257))) (node (node (node (lf 11074117765) (lf 3260783) (lf 11074117765) (lf 11074117765)) (node (lf 12550774955) (lf 900819989488533558) (lf 12550774955) (lf 12550774955)) (node (lf 48933166964745) (lf 765694402843820052) (lf 48933166964745) (lf 48933166964745)) (lf 1941733)) (node (node (lf 11879587985) (lf 102263037575179) (lf 11879587985) (lf 11879587985)) (node (lf 1387139475112869924) (lf 123153758814272) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 62127843434569) (lf 7453277321781414592534) (lf 62127843434569) (lf 62127843434569)) (lf 7986798647)) (node (node (lf 87971199107208) (lf 837753102030815256) (lf 87971199107208) (lf 87971199107208)) (node (lf 16711622809) (lf 134699569807372) (lf 16711622809) (lf 16711622809)) (node (lf 66526426882073) (lf 8191120070829955956772) (lf 66526426882073) (lf 66526426882073)) (lf 3195157)) (node (node (lf 123156108083344) (lf 963864884029161516) (lf 123156108083344) (lf 123156108083344)) (node (lf 14161600707) (lf 909801896888844296) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 104460584615998) (lf 15504023779) (lf 15504023779)) (lf 3440955))) (node (node (node (lf 1188989885655097350) (lf 3539321) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 130304007577741) (lf 1008908577555349562) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490503816) (lf 87966299193364) (lf 13490503816) (lf 13490503816)) (lf 1648386740300070990)) (node (node (lf 46732801187861) (lf 9329164352) (lf 46732801187861) (lf 46732801187861)) (node (lf 30239992635415) (lf 9150566955237920948296) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698586323) (lf 82469278318614) (lf 14698586323) (lf 14698586323)) (lf 136905708437688)) (node (node (lf 837755303000948874) (lf 9150503878454858579992) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 855787295844155546) (lf 8781280757807751200776) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245066955) (lf 7453340380972290916390) (lf 122610245066955) (lf 122610245066955)) (lf 3473693)) (node (node (lf 1351717) (lf 9150404814656219037748) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 855760899175251980) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099004218327990436) (lf 111057654448202) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3260743)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282355879) (lf 7822338320538517733428) (lf 12282355879) (lf 12282355879)) (node (lf 98530627489893313900199942) (lf 7305604284502109274124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1108012517094375590)) (node (node (lf 9887652997285959254020) (lf 900805696709787676) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1369155863667154988) (lf 109959619084352) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 121509793849541) (lf 1071967769371164692) (lf 121509793849541) (lf 121509793849541)) (lf 16175169712)) (node (node (lf 963870385950048390) (lf 123153758814219) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 981901275455766612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364932) (lf 765696604954247194) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 925761)) (node (node (lf 990895282651873420) (lf 819740898383806492) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11732696719620923932702) (lf 6125012661583527231496) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 52232909938767) (lf 7453340386469849055280) (lf 52232909938767) (lf 52232909938767)) (lf 3260715))) (node (node (node (lf 1409359877) (lf 3391845) (lf 1409359877) (lf 1409359877)) (node (lf 828759099600830600) (lf 9150422830154240180278) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8486466154191170060422) (lf 7453313345080875483148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040960171)) (node (node (lf 1695889) (lf 1026919677798285323) (lf 1695889) (lf 1695889)) (node (lf 12550840499) (lf 1035945568885194816) (lf 12550840499) (lf 12550840499)) (node (lf 6375989319) (lf 6493992586751244533782) (lf 6375989319) (lf 6375989319)) (lf 2040053)) (node (node (lf 48929945329673) (lf 7527082313574408159256) (lf 48929945329673) (lf 48929945329673)) (node (lf 11511056563710617616408) (lf 1117010363788755030) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 135804116066455) (lf 7453232291282698944544) (lf 135804116066455) (lf 135804116066455)) (lf 3178765)) (node (node (lf 10625756950164884652056) (lf 981870489130188828) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362477601) (lf 7453340364479616499720) (lf 4362477601) (lf 4362477601)) (node (lf 53332689952801) (lf 7453367415764194721854) (lf 53332689952801) (lf 53332689952801)) (lf 3473717))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 9150539923744552026166) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 82468740972564) (lf 44535120437257) (lf 44535120437257)) (lf 16175177933)) (node (node (lf 1812111379) (lf 116557561364544) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759972) (lf 1117019159478976576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396644407632502292552) (lf 7453340372176197894166) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 16712130743)) (node (node (lf 1269787) (lf 963853888912883736) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 1103492970520854566) (lf 32439015923739) (lf 32439015923739)) (node (lf 48933972287513) (lf 7453340379872779288612) (lf 48933972287513) (lf 48933972287513)) (lf 3227927)) (node (node (lf 2886000675) (lf 1116987273641459756) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 74772696924168) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 107758045757508) (lf 1892579) (lf 1892579)) (lf 3162431))) (node (node (node (lf 10268844169) (lf 3383707) (lf 10268844169) (lf 10268844169)) (node (lf 8707709976289488486564) (lf 1116994970222854202) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12175202411205714526218) (lf 91264834125844) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 132507192058063)) (node (node (lf 1237015) (lf 109960223506504) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 1035937873914544200) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134467) (lf 6125057707475405668378) (lf 14430134467) (lf 14430134467)) (lf 2007261)) (node (node (lf 1286173) (lf 8412679151501408124952) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 891787497707831304) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253867162) (lf 909818390100131878) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178785)) (node (node (lf 10773348927598900822020) (lf 900818886352961588) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377215173) (lf 76971182817292) (lf 125908377215173) (lf 125908377215173)) (lf 61029942616135) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3227993) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 7896161325630509187124) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768159698950) (lf 7453205258689818394636) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 57731273498697)) (node (node (lf 6346382602072256233604) (lf 85770362912779) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1369155863667154988) (lf 112158642372672) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 990904631520952460) (lf 130849266335764) (lf 990904631520952460) (lf 990904631520952460)) (lf 811059)) (node (node (lf 31337759301653) (lf 131949851967499) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 1026937271729553492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775720983) (lf 792718202718519322) (lf 52232775720983) (lf 52232775720983)) (lf 3195139)) (node (node (lf 6375612447) (lf 837755296893321244) (lf 6375612447) (lf 6375612447)) (node (lf 12819316918) (lf 7453178234893030866952) (lf 12819316918) (lf 12819316918)) (node (lf 105785658223678075989245982) (lf 909823887658270768) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3457325))) (node (node (node (lf 2483134469) (lf 3539301) (lf 2483134469) (lf 2483134469)) (node (lf 101166882275464) (lf 963870381587300406) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535120453701) (lf 882782498684698636) (lf 44535120453701) (lf 44535120453701)) (lf 16040681643)) (node (node (lf 1695879) (lf 100059853537291) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 1008926169741606976) (lf 12282388643) (lf 12282388643)) (node (lf 14966972619) (lf 7453232285785140805654) (lf 14966972619) (lf 14966972619)) (lf 8523817079)) (node (node (lf 48932092911641) (lf 6863008534118911098904) (lf 48932092911641) (lf 48932092911641)) (node (lf 12416639157) (lf 1035951068054077536) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553853078) (lf 7453340377673756033056) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3293453)) (node (node (lf 88521223381137) (lf 1116978477951549468) (lf 88521223381137) (lf 88521223381137)) (node (lf 5033746499) (lf 7453367386077380771848) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212065) (lf 7453376422963449479230) (lf 123710025212065) (lf 123710025212065)) (lf 3408183))) (node (node (node (lf 1237127) (lf 3473779) (lf 1237127) (lf 1237127)) (node (lf 11068262641749675245580) (lf 9150611981338590085174) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 57730333810761) (lf 738675003700232212) (lf 57730333810761) (lf 57730333810761)) (lf 1957999)) (node (node (lf 14161207443) (lf 125351036977163) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675520925860) (lf 136347898544192) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12396716473473078755400) (lf 882787996242837526) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 2039929)) (node (node (lf 50031738740763) (lf 1080947480969347096) (lf 50031738740763) (lf 50031738740763)) (node (lf 105016045559987) (lf 1103492972131467326) (lf 105016045559987) (lf 105016045559987)) (node (lf 103972048137830297584074776) (lf 909817290051633188) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3408153)) (node (node (lf 11476967587) (lf 9150539918246993887276) (lf 11476967587) (lf 11476967587)) (node (lf 46734412161093) (lf 675616911396077580) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 909835982286176326) (lf 1876069) (lf 1876069)) (lf 3309887))) (node (node (node (lf 7379382255801213173892) (lf 83567178874891) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702695) (lf 954865384040333370) (lf 11879702695) (lf 11879702695)) (node (lf 13758980291) (lf 909828284765110292) (lf 13758980291) (lf 13758980291)) (lf 62129856913489)) (node (node (lf 84023517438318590189256710) (lf 963886874261880843) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091751) (lf 8486457149184428113996) (lf 105015777091751) (lf 105015777091751)) (node (lf 8043744303020015894674) (lf 738675007189975066) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 134156258083004)) (node (node (lf 18143888187405) (lf 8855446045267516456984) (lf 18143888187405) (lf 18143888187405)) (node (lf 12684992669) (lf 74773770174472) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 7305703380186586021930) (lf 14832853205) (lf 14832853205)) (lf 3293473)) (node (node (lf 15369347237) (lf 981883680853590068) (lf 15369347237) (lf 15369347237)) (node (lf 7822338331541218279556) (lf 1071933684510261260) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 61029808136231) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p29305 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x96412587950f262194439872f0e861e9c03680af0532133c67247df905e1f7a7c3c1291cdd3e160d082e91cdd3e0e6c083a71b050e6e0d183551cc20e6c3c488650fb53e061d383a91a753dfe7bf8cbf05ce35b27bfc2f105ca33523fdc7e10ff526de4388760934b269438689b69efb219443987830f121e9c0fa820d1cfb186c14c4875811221d42de8e7d0e813dee01684049ef30184181810e9eef2ce43868abe9eeb041c0724f73885614f2740ce810495396e05786851cb53dc602c820c9edf12b40574f138d1613624cfc0591e2526564ca838b133d3db60e9820a9ed70a8c06147478e8e02ba7b4c7eb0e553d9e28d85ac9ecb095414a4f638b6a13727b0c3bf08f53d7e00280689d473a8c05747f990e61fe27aec08f04fa030a7adc0cf01853d6606480c29eaf0154057874110e21cac03680051cc5167e382859e9eab02dc0e74ea5815e3a9407f4f5380c209fc0614f5180de3b440dd4f4f80aa001c0364f4d8b5e13727a5c2f11cdd3d26125801102c13d1e17083a49e8b00d404d4f439d9e1e527a0c4b11e513cf62548055077e3cf279fc0551e7b112c20c4f3b8e5e21943d48f369e73201426c4f37875a0a7279ac70507353cce057874110e21cac0364f3180aa048c07f4f2f870a06d23a5c74b015d3cb62db8e089e573b3c4044f2988a21c8e02a87229df7048c77d4f278e8202ba72dce5b0539398e731820c90eb12a4057485b90ea216c3514f1d80aa3c72792c35507253c8e76787a89e430f142194f1f80aa01ba2d3c51b0b5e169a78ec03900d13c6e38c81b69e330eac14e4f178b6e1372737c0551d5a20bc3c6820b002200147374ead80aa1ccc3ad8eac9d473a8c10747dd90a21f7278ac0af1ceb39d40dd4f1381b20684043835505e2058477f8f119d4e1d92787c82f0f313c2e0d180851e153c3643287e88fe71f843f94f0b872605843ef882f0ed126b638389ac9e131d0c0574e8386aa02bc74181609c1302bc26e8e090e813c1e141868e9e0b3b440da4f0380aa025c0358f019d9e1cea77fc0d901f909161aa82449dfb021c12247cd90ea1f3277dc055033606d407e8ea70ef53be642887969def091c77ac0971de71e64417873e9de3022c064826d1d8121ae436886a9ddf1d24057481190ea2042776c2b105a138ae3c88e2b05293bae0eb8ebd9d7a3982774c8650f123982773c2b1059d3b963a788730e593b8e16681f29dc30c041d24edf818a1c9a76ec05f0602043a76dc14d1db3032c0e34ec985623b22740c0af1d021e4a76bc8710f213b5638989d89da721943c44ed18ef63b3e432872e9d8b01647624ecd8b5e06e2765c057015e3a940824ec9859e07a41ad47cb90ee1f2a341c68305393b1e3c98ea905313b1601b80688e7321cc39c4e5d9cba0a62761c7410f2202bc0af824a9ccf1a8c73388349d83013c04f4ebf810e01640eb8eb11d7b091c3c38ebb90e61e4a751cea30f113ae602c8eb09d3b097414c47278116012404f471d8f0a1e3438e87270e561fc474e47ed8e8a02ba391c0af0e821d1438e87230e561fb474ece9d00d93ade43287ec9d6b1e147584eb38f1a20bc3f84eb183ae0832757c057025202bc3a087450e3a1c8c39587571d5b01a400180fc853712bc14d4eab812e0a5439c8ea990e61e9a750cea1015d3a9e43287569d4b1d5c751c8650e893a863a38e1f01f90a6e05786850e920a6c74fc7270f593a7600384189d3721c43a94e9980ae00e40918e9780d239660578e590e553a5642887669d270a1c1d04e91894e030a747c2e1073d39ae73587849d1b05dc0e34e8b834203f2744c8710f093a1e43987628fd721c43f54e85815e3a0e3b18e8190e61d0a73fc281074139f638e8e7b8eee06da73bc087076239da73cc0590762082c0da878510e21dda73bc1b5015e39d672c87769ce70c7414583a082e702340b94e718eb221443c54e6f81fa01a4736c7531cd721c43954e6990e61d3a733c87710b13996393878c9cc71e3405787270e9139860eb820a9cbf0a5472ec0af1cb71e9472cc8710e81395e05a83a49cab02d41d04175811a05d2724c4c30b591f0e14783a08e531ca43e141e99c921f2a0f3c1e703d21ad2729c10b0639060e0ad81828f6721d43d94e518d7a0ad416c4e4f8742393606085aa9c97387401847bd90ee1ef2724c8770f61391e272850a9c8b03ec17b485d90ba1a8a409c76d10da204a721c82310ee1daa720c0e31c7f038435a46ef8d6e1bba71ec877104538ee35b86ec903721dc40d47b590da1ed271cc28704a538de2a28e3589c614220f0c1e103be0dc2135c1df04d6094a719c5330a560392703c3cd1c0d38c67188bd708922f2a718ce2517b211345e44e2f853238b63c28e2b90e21e92714c4c30a661692713c8710fad389622f84471799388e03184350db210ca710c7ef1c3f21443ac40bf817602fc0184e1d83c2078c35a45398db214e403184bd0869386e03184bd086538660658147038d385e34786970506385626380c29c2716142514e118da61bc226dc4ad09b61674402882b90e220aa707c5850949383632e86fe9c171adc3794e0990e22012703c091097a121a29fc53f0d5614e2702c58d06fe1bfa701c58d0dfd38060f28252906f21d441b4dff8b0a1bfa6fec0e302e137ee27884f3006137e6159838506b137de0f282850441) (q (ReplayFast.packedGroup 6 0xf47d2c2470f3220bc39f8e8d012d3e8e0eb8f491f4305dc70c4f9784b2095c6124f9380be051c087801b01ba034c012802b022a075c70c8177031e06347a48c671f2606ac69685331a4e34ac7cb8d2105ca0e9c09c89409f2f08cc67d8d2f04ae17f475f4f9396aa017c0a380cb00fe075c04380591f26348416c82e51cc21e244328795048e032c12a8257014633ec103865b07e612727c9c1d7010e01641198cfb1a5e095c75f82470bfa1e4c69388730a661d0c6968f6f1a513d2604381a306aa3e4c0b047e99ad2342404381a306aa1fa469b8ef5184e09640bd82490f3220bc39f87691f2d3bd61d583550346031477a8d6d1f42095439381770ec606d409f8d768ec7021c3be877910a221cc3cb87631e913e861aa83ab010e38ac1244ef5810e08cc6a481d504ae38ac1254ea99d521e4a3f4c08700be051c087802b004a006c06980dd18ea1fa46138259007a05f475ecef504911fa602f8147019601fc70c8767887a032c0438b5702ee06340b087650ece219442887e90f2e092c1248015000a075412a8d49014608cc24482d9040e177c1f983e71ae110ee21d8ebd1ade365c6c2875999ae1d646914f9f810a3b327afcf5f1b953e766e5868b1b891d6606c81a1010a1d647668da69ebf17f46df475980b20ba4730878b10a21d6407e811f19013b360eb82331aae372c12b82470f2621cc6e287a70d160a6275ecebd1a3635ac6c08ccf010a068c1aa80d903ae0bc412587950f261e644328873105e1d5c3ec876910463c940b08119036605dc76c8d3a9d7b3c847bf8ebd1a26331c617808503460bc47cd8d4d0466360c7af8ecc9f3701640e9825d007e082c3c68785105e21c43a4873f0f4a02bc04d82991f2b132c6c54ebd810e075c75e8ca918160d5412587950f26219443987830f121e9c7ca8db69f2f025c00181609f2b09640eb8059046632e401f8eb1053207d430d8cea9d7b0bc40eb808700b23e2460c82591d793e261788ee983ae021c02c83551dd13dfe6b48d09197e309c04381a306aa036412c82490f3220bc3b481611edb05f463a4f218cca33a46898cc71e423b327afc12d1b193c8663c81211b193bae3458d8a9d9b0bc441187530eb221c442887c50f163ad46c18f831d870cec6c686e91b213b0614e86211b213ad602c82331eda3532674cce919520bc475a81d7010e0164730878910ca1e54123825719f608cc690811f18cd3ad617881a71ce93ab604380c50ef61e540da824702ee09543934e7580b239843c6882f0eb603f406a8c6699d3075c043835504961e543c9879910ca21cc41787890f4e1da41aa81a300b239841788f9519d136de02c8f7f1cc133a6062872704aa33ac14c868b19c9208e0d1805905e23bfa332cd09197e03640d18d6906aa021c332817702c21d9c4288797049607546a482331efe35b41d38f0a8ccb03143938ced04aa16e63c988730f4e169e14c85979af613363458d7488773bac2cb8d6f1b2e348c6c28bb719ae16e421d8c8101b206840eb808500b200dc762872b10e21c6c3a987851d86005c07f820d094e0ee4209851b1b7e018c037443b8b4e34fc2668179190101be02c806f08761cac2f988711d6901be034806f007610f47908db6899b048c06c81a1010a01640b187650ec62194439872f0e861de403780af036e13346e245a78b4e16e60958dc68b4f03640d081d7010a169c123879510ca1cbc7628c808b4f031c042808b04aa095c6ab8c81009e3b1404f872b02ee21c43b081628b2f3bac3328d6b1ad22eac6848cbf010e0d5402a81a301b233a40b481610ac2165c69b8123075616e46bc88230f2a1e4c43288730eae1de479885a70375208e02a8087049600146ba80691af61cbc34588650f523c622dcc0871aea16e473a8f6e8b2f05dc02a8087012606bc0638ced0f2a219439787570b2e3e6c07f84e90aca208c6bb8d7510ee11843b5806b006e06222cbc79310e61d0c3ca88650eae165a676c0870116092c12481d504aa3b046a44ce986aa021c3b2876710ca214439787970496001402a8f9c99633e6c0d1805506aa3bfc3a988710e5601540438ead105e1e647af824a8ccb3bac04580591f120bc46548ccf171a331c04281a306aa075c12587950f261e644328873105e1cbc3c487430ef21e9c3ec8769041a02bc2f984a71f2e15847cf8ce91f4232c41d58f19072e0a5433e866504aa095c6768cb90cf6013c05a809f0b5205dc7664fa18346031c7ca81c702323b1462a4f95810a05dc7ca81609f3f3dbc6724f97810a05a47cac0d718a93e267cb8b9f1952069c737811d18cd3bae7ca8eeb1f1235ac6b48bab1a1232fc613808706aa015401a825904921e54432872f1f3b35dc6ba812b08c201aa2cbc055015e165c7cd80fe9f130bc47c48ca89dd73bac7ca808503463e5c6b58d69175632fc613835500aa0964124879510ca1d5c77f8f9b825635da7ccc06308753e5e02c80851f2e0d540eb8ee984963ba43ca4f9783463e446634f959ade365c6918d85176e335c61d8059010a075c0d0803504b2091c3ca879310ca21cc39787430f4e01b40578299099e3712775cd091a3630646898059010609647754f939df2092a7c8cbad1f1f39bc0958d8c9f1b16a42d58f8b89ea15e277ccef90ecd3e260d1808500b20bc46678b8d198e302c1aa81d7006a) (ReplayFast.packedGroup 6 0x309c63a825901ae05f41248ef902c1083621d820d1a3635ac6c0808503460d540eb824b0f2a1e64432882f0f121da43c68d9509b63f3669d8c7b1f97021406b817902c1136e02f8149021e034c746420d832610ec26d8d131ad22eb40d1820d1a720eac3ec8c789ea316f42308f509f93176c0184fc780be043a6a0c13d1b191f6609781791e0a3b12106cd6900b22d6404580c7041a04640a48d831f0631e41728ec50e561cbc43888650f0a1ea4105829503a609546a6804f013e028c0c7818d0ec3194437f420d9ad2017c08780d31f7e31e40bb820d0ec21f5e09b8d8c8ec3068c0428ec50e5621c43b08161070a0e1c4a5420d80be043c63c817701a600b408a80931b1a04dc10682e51281083601b805903460214762872b0e5a1cbc398887110e6219442887410e361d843c2874f0f522084057816101e20a5414e820d03a63b9c3cfc2650de31edc2cdc8570f3d0836253851b00b2017c00b820d082617cc6c484350e2a1c3c6c6843d0abd136e0c9843b09b61bc42cd8d410817075c043805f06aa102c125879310e61e9c3ec8355034631b41d58fc68b3704645d58d091a6e068c1aa83ab00aa021c7e4824b00220014034872b0e5e21c443287410ec21f5c3bd80af02d20e5c0dd84a70ac2166c2d785a91af13f261d5879310e61e9c3ec8fc79e321c241cb46f19f8e1bc46a0cb9f19ea319c1d5819d00b2021c0978ec50e561cbc43888650e821dec3d480af03763c642688d288de3017c378840b810e075c1aa824b0f2621cc3a1879510ca1e2439787210346016406b8f4902f22e9401b80af1d62005c03684a70be60ee4205843d086a3502378c08703ae0d54125879310e61e9c3a1879510ca1e240d1805900be31b41d580af1d623c6425385f30cfa198c64b867b016a1bc40874fc79756342469b81a306aa0eac63a8fc3825e05e47c0c7630369136e043819308763e040eb84db0232052469388650f2a092c1aa8b9f1f67319c6908ec51cd61e32693c72f0f121e345d88ec518fd1e3602c8fb289b7075c02f810f022a006c01680d31d1a2e7c633803709b6075c02c8087035634b42998d271a56113c036872b10e21e143c88e61071e092a26dcfbf031e2e7c01b851b03ae016406380870116017c7e0824b048e09540518489039e16bc6948fc3070a0e1c1498e6109b61e34696882f0a661ccc6938d2b089e01b27e1cb9f1f8634bc69484630d162a4c7e2c64d0d2d3f0e23785330b813f060eb8059010e1e543c9886510e61c8439787890e86005c0368eb1015e102c21e85f3094e10d46934fbf818e071a746c0c71d1a3d227c0c0c7010e064c21d8bab1a1201540d183551f02046463a803701ae01a439588710ec21e440b0817719d93e061aa81a3018e017c08780d318ea00dc02a80871f02071a7c9c65b0dfd3e060bb81610eca219439780691ecb04dc6bb41c9818e022c050809f03923c9632e82711bfd1bc6069801b06aa021c045824b1e921e4c0bb8873013e1e9c7b241938876064c68d86f11ad51fa602f8147021d1d2604280d302c205f463d46f19b0202140eb835504961e4c43987d90e861e54432878903461bc43a48d9505ca3e04792474980b2017c0a58eb11b4617f46cd8d9d015e12b46d0853302291bc602f81471c32043c0bb80d31e91064e21d87e91f26344c3788d3907561d24617817b1f7e360c17289970323064c37e81909f7f30bc63c803d1a72344c0bd80851d5609747d7c2331a991d2669c83ab1a26068c02c87491b060b947d7811900fa31e451c8179036a1dec3be886510a21e243d58d91041e188c14e4faf92823e5609f8d8c8f5b12b46c547498092017c0a582331a9a074c6c880c500fe022c689808516b231e406b80431f5e095439380a30b1a06541be83510dda0452378c1a3010a2d6402c805f028e045408780dd18f21eb4617803d02fa3efc6c18f8305ca36443a4820f0bfa362429b8d8d0de204e437489488e93068c042878d0f0a20bc43887490e7e1e9405780991f2a0a727dfc0cb16b208cc0e38fad06fa0b723d6c05f028e045402c8e19031a3efc0e98d4d0466360c7c18d9105ca362c345829d0f521eb4432882f0f121d241078f6f0bfa3f046c74fbf80be051c08780dd022a01647df8d8305ca082c3c6882f0e92362c7b780af1b1e12ac7e0c5331b113efe5ac823305ba3eb27d7c059052a397c3d488650e421e0c3c4801703ea083420985e11b1211a46c34fad86a21bb636a86ec9efb01643ca8f7d0f253e4e04381d71f263ebc7d68c1919ea09647dcc2470f2621cc3d38faa9f5b075c043835504963ee43ca88650f1201647d68e6104b23ef61728c369f6b3ed40bd817917e93ee60eb8fb904b2095c7ddc23318493ee6043835504961e4c43987a71f56307c7da8fb7810e0d541258799105e1cfc7a48003012d3ed660f817d18d93ebe0eb80591f5e33d40ce83ab1f5234841728e611f631e244328ead027e34aa7d4c1d7010e08cc67d82571f52091a7d7c1d7010e01641aa824b0f2a21943c48faf1e92034c06b8fb118fe3ece1728e609f63017c0a5810e9f5f03140bb872704aa3ea27d6c79310e61e9c3ca88650f12016473082e51a7a3eae1d582949f531e4c43987a7052a0a641d58fa79a8e3e8e3458d429f27075c043805f0196051c08780d31f263e8c60c8c6704b2))) (q (q (ReplayFast.packedGroup 6 0x164108420f80b2083a082c057020903fe02b80fe8203015c080410380ae040a07ec05701f911e604484788133020c04c409d81060272125c087049511ee044847a8493021c1244167810a059a376c6b70dd921160a48f78908321b442e47c190da1f0241cc86d10711c86432872090772194422481f90ca207a3e3c8650f8d1e0e43287828ea321943a8483390e23c9a38dc8710e351fde438884a8fc721c43fb47d58fc61f523ddc7e30f751e8e3f187a28ee71f8c3b941ad906606b2413c833104d205e4198816900320cc40047f590661fd23b8c8330ee10f0e42b83c28fff215c3ff483190ae20ea392c8770e4920be43b88408fc31f8442a482d8fc22122410c7e1106120363f0880c8fcf20bc42947e5905e211a3ecc85110591f2642888208f3321443e4477d90a21df238fc8730e3d1e4e43987e68f0321cc3c046a390c61a8a3c8c8610d451dd642f86a28e4b216435143c38fca0f0a0d6c7750359005e39280168e431c8400b471f8e3e005a38dc71b002d1e2602a8c8a8f0b0d540d183928ed301540cc812f006e05e4645475780b239823a9c0d900ae3a2a3a2c1991f951d060478e388e4f1adc708426b811e09aa243c091090d029e04580a68147022c05145ed8d7217b216dc6bd05b50b7635e82dc844301841104253811e094a2f8c08f1c01144e35d8512886b018c21a411580be045208bc05f022d01fe02e807e8143022c050409f8116027a052c08b0149044e02f81128223017c08845eb8d7217aa2f7c6b90be116e635c85ee8a331aec28c45158d76145228bc6bb0a2d0b6635e82d885bf1af416f42d78d7a0b5a21dc08d1bf905c6046817082df02340b7443780c610da21cc063087110ce031843285371b4c71d410f879a386a057c0611bed01160738d09021e35dc0a68d6d0232031402e808b0342015c6b58d69010e064c12a872702ee070421d804510ca1d143a780ae808b017406c81a100ae1d5c14d80ff008a146c28f85211ae235e46b98469078a130c219443b9aee046468480d90342015c21d80ff0ea621c43d285978b2e0a7221dc51b0a3e14846bc8d73098616aa0c9c14d1ada068402b8d6b010e064c3a081770b72091c124800506a60a6c1ce8865051e1d146be843b015d1d0602480c50116021c5ab87270142073432e85850e82091c0ea8d490e8709c437f474180ae1e4c43987430ed202ba0c9c0c500ba022c6b580870325043e02480c500ba022c0d080571ad635a40438fbf00fe05dc21e810f04aa028c2448d7b0ed202bc3a08871100a133426c8d748ed301743a7c4a701860a3c3a4cd7d087712bc6ba410f80ba068402b8087021e00140ea8d49046635b46bd8193053621943a287a9015e0a64253868101860a3c6be429b823e03640d080570ea21d5c07883231dfd064e0d080571cbe129c061828f1afa0a6c6ba410f810e091c3c988730e861e9c0578299094e030c1478d7d0d0a35d2073c43b01ce35bc6cb8d231b0a02140eb81931a7e043c61d825902f6091c3cc882f0e7e025c01a803f176e355c1198da70e5f0ec4379410f9b2e064c69f8d23021e2edc26d8c808de738ac12344db83320edc3ec410f9b2e064c69f8d23033236140eb8059021e04640a58da719020ec40bc81b51d5a1df443288510f121eac758829d1b8e369c03e8dcb1c16188c3748a94821f064c02f810f022a03740158049018a022c69f8d851b2e136c12a82570e4e028c6ab858d032a1bec1be86490ba2081a26dcd230332075c0428059048e3afc3c988730e86136c6e48e331ebd136e7b78dc4832736140eb8d23010a365c64081931876096401e817d1ded064e6918c8101ae36140eb80851b2e016404580c703262edc01b84db023205247628da70e561cb4397887110e621943c287910e9e1ea4730824704aa095c6ab804f013e05dc07883231f3a0a7226dcc811a46064c5db8d97018e361402f810f0056006c7df8177031e063426d865b826e371a26dc0370116035c0eb808516be3b14395872d10e221cc3c8874f048e03c412a8257058e028c6ab820d9f26081a0c9c0851b0a365c0a38fbf031a017c02480c7028e01fc3f480dd005632045af8ecd1b4e0b640c981391b8d064e7668da70092031c0458b5f0326095412b80a31aae081c32d83f30ba217aa0c9c1d700b2091c3ca879310ca21cc3c487a71cc20a5419583230de624ea073c43b032608340738d1b1ad6360461a808503460d540eb824b0f2a1e64432882f0f121da43c687491b2a3f34205c05f0292043a073c0e70816342460c8d1319ea020c12c81d71f71102e0d184db00b2102c5d68c2f1a7200d41d5817b1a82322e782806889b702146b48bab1a6e309c1aa817b006a096475e40e781ce136a344c3990e120a7226dcbad18f21f5c6b48bad1d8a1cbc43287a91e6e0e263448d9081cf017c04384db18ce34245cf8c19006e01640eb8259048e1e543c9879910ca21cc417872f0f121e9c39f8ec51cc20a5404b811901ce0e24087802d1f81136e043805f03460d5426d81d704961e544328c8b021e04640a48d269917021c1aa81d704961e4c43987430f2a21943c4872f0e4201640d1802d01a63d247e780af1d62129c2f98c8b02fa00dc00b806d082610f421a8c40991717cc2538bf5006a005c0368413087a10d46454fcf96f205f45b544db810e) (ReplayFast.packedGroup 6 0x16140e647438232031c5ab874302ee063407985071ae209cc37f449b87960f2435a4273809e09cc24d80a28e87013c0638b57013e09cc3a1474f82320b8402e8147197e015c0d087531c3e1d3c3a341c9876635b463a865b1a922d5c02781c9031e0634674c0c716bf1bfc438c04f04e6194405143b385c20c0465f8c75075a2eac08e8037032701a47368752808b01145d581931ada21c463a8d49009e35b40638b5701ae00dc09a80690e5a1ccc7348e9f16be05dc0c6818f01e635dc2838d7107660954051849b0dfd32c634284af09b10ece6b683b305292d7e02780c716ae32c2438c65b18e9064e0228bab01ce064c63a8d49009e0c840638b5707062d7c0a48cbf10e205dc658c09f01423c940e64b5f8642031c1c181c702ee06344388cbf10ef3b7406e8371073d21c601b80d703420474034872b0e5a3a6c73480fd01fe03c415786d1059e0bd43de87b0832700e412b81d5048e1e5476780691eca31d2022c0e716ae31d41d68d6d032606340c7865b1a9219940228cbe90db0d4c1cf466580921fa401580dd05b2083413986fe841b031c10680a28cb7095c02184cc832731d476f8fbf04aa051c0c98cbe899b0754166824703e61e0c3ca43ad846635246bd825703aa13340dccec7048d039e07382e10cca06e4436431f82fa2d7a0dcc65b0cca039c17083ad063e36144388d83185e34e4689817b034621dc0bd83ab0346083c3c58e890efa1e940dc87151e3121de7ca83ab036a1dec3bf87c71d3e364419d86211e3121c66178d390756344c0bd81a310e22eb401a8d410f1121c66178d390756344c0bd8faf007e097443143ad81ce199418f8d130cb630bc43b82e110e2361461783ad17591a2672c8ec4875b0eb41708c79006a068c658872b0e66389c74f868899631f5c03448719b0a322c6a682331f06360c6c88d8b10e231e2645c03f03a6097410587870e723e8404b48779b0a0c5c66382e1010a068c7c882331f36353218fc66503ae196c07382e1063e306412c82470f5b1e547698756863f075c18f824b048e0d5412c8c3a8cb7199407382e10cb621b23acc1230ea5196e3ac866501ce196c6898d85175a1eb469c83ab0ed231e2439cd8d10ca362a3d6cd8501160b8406387ad00be21cc08c8149020e3e0c63c8ec50e561ccc7448e9f04160a540e881d304aa35340278031014619442ed864890e72d641708c7910e6076c0ec81d31a9a013c0e481770fae00dc06b8d850346024c762872b0e5a1ccc4db8e891cd23a7c0b08163041e03cc07884e510ee1e6c3d88ee7074e099414a48778e4a17ec6c8487398f2082c73287330fae3b1463c47ad9b0a068c1708f8f198d196e332875901ce0b843d68bb70eae39943998c810cb63b123d6c2e103ae1d5c3c38e651d761ccc1258355173e319c76281371a551d6633280e705c221b43ac866501ce0b8443988771a723614689819907561eb408c814b1b0631e40bc81b50ef61dfc76987c71d3e083c760833a8f5b344c04281990756322c6c187ad04aa3b7c0bb8d911b1a04fc37481b506761f1c3bd47ad80b2397c14a84a70f5a1ea46c78ed3041e17cc6c885fd1b1214cc7cc802d0221322e1198d4d1b22074c1058e890f4a3bac78c487783ae21dc6918fa919ea34841d5819d1f621d5a5afc0d71e9121de0eb87570f0e3aec125824706aa095412b8d3f1dbe355c0cc81770466369c73c813f1b8d21ce33280e71e420c5c6c28f9f1a451d6633280e705c21d64436cd971a363ba46c0431f8f2a3b4c1054317862e1ab418f47598092031433280e705c21d646c28f21028e01fc21e886d1f06073c75a85af0f1e3a246c8880d0f4a362c345829909be095424480a290db31e44368d831b22362c438c68b053a1ea43e387db8fb63632436ceb51d1236443d28eeb05391d6633280e705c2075c3ac81470eae1e1c3c58ebb0f32092c123825710da0d546338cfb0466348469783a70fb634aa436c049018a075c3ab87871d76091c12a80a309121e3c406878b0f3201fc21e808719023b346d38dcb10da0a4c0e785af09be3712436cdc70fb704e43b3c6e906751d663328ce90eb1199607382e11a1235bc6b48d6b06aa1994613825904921e543cb8ebb1e1e3b3c3ee87a70e7e1e141d583a71a6e35b43b38bab006a21246ba829909a601b23b3cc271ad209646848f7f046638646a4817703aa3eda332cd091ade35a41aa8d6b01ce0b843328bab0ece34dc1d5886d18e91d9e6848cb1197e068c1aa8767023205246b68c75074e00dc1c980691d9e1f6a3b3cc751f7e00dc68480d703460d540bb81610eca3b3c7b280688ccb022c6848d6f034635a41aa8d6b01ce0b8406286651dea012469b81471c3201fc0bb8c7501ae3a3478581d1074e1d9c17e8d6c90db06647e1486580aa3d42431c0831d55218602c8e6290bf0164751485d81123d0238ec05b0e3921660cd8e988a7314e429d439b80b20e6a122c0870489215e2568f1690ab02247b0459f8976167a429c0831e0521460cd8f30909712ac79f484981063d12423c4611c4901b602a806c80d30154034406b80aa01aa0b0c08502c1082e02c820a8137020c04d4247810e091a0b1c08502c505a604281688837016c20d441980b6106204bc083012d11de0448476882f016c20b441f80b6107a20ec05b0839059604281648423)) (q (ReplayFast.packedGroup 6 0x3cc77385cd0f592d7662a8c97034220cc2578c908d073b1478f855d9926118464842cb95f2075c5ae8d551d6a32e46b082cb18e2095406b8ec5006e1cac39687310e663a2476b8e690f923a7c105824b05c20d4c341801b00a2045c6ac851b0a0e116c07a83270ab91a0e17080c7013e05dc1ce80f1051e0c8c3418d6496bb2be406381d700b2021c190814910ee0b2c6388cb902ee095406b8ec5006e068404f872b0e3620cc00f80511d363a242538d5901fe3ae41dd851b0be63e646ad487190e22d46032823e95f3095c7084871818e075c19081cf038e161c0bb818d10ee21c457c872b1d12082c17086ff0d7a1adc1a84af9818e21c40e3818d039e161c7628b510dfd21de0eb8059010e0b2c12b8c7101ae3b1401b872b0e5a3a2476b871b1cd2082c75c824b0b9a03c407986cf06ae1f0e77387ad89ce0ece39287b08597075c708824718e21e547678ec483c732446af80d70595047e02281d7010e039c0f1811f1272075c04387ad07662daa3d6c119019621dc57c804b00fe10f43d681d716ba09646238c370d162d843c3878f1d123aec41687a504960a741a983350c5e17e43e18c4896c3075c1058df305d2302a5aec1d7010e091c37981b90f2a1a2c7698b611b611eb60eb8087188636ac12c82470f5a1bca43bc2331db605dc4c3411f83c6011408f8ba510ee34f463681391a891eb619487ac90ef075c1198d351a8e095c7d181b88ec337bc2fe8dde824336c42fe8da8823f039c0f18045023e2de413c8ba702422ec409c8bd0824309c408c8121171a0fae1808876824304845e8427983ae095c13c8596823f039c022876104660fac12a8049018e028c244811904e208cc03f843d023e03dc6f18c250d162d7466a87570f1e203426f85af039d335611982e106520cb43f4829d1d821ea42ef883b0c612d7602480c70146122476f818f04e208cc03f843d16ba1994170831306161d5c16c878f041a20340158e1d09b2044429684ad1b5d30961198dab192204e46f5411f984a335408f813919cd335662a812d1925309663f8cd5024236b260fc5fd095621821f5c1d7010e091c37981b90f2a0fac7698b618652082a3b0c2390232075c7518247037239843ca8e6300861e0c7698f7d03e6082c5b082c705c23eb408a8def024233aa0f1c04503ae021c07381e30ec224e660f83b384b20eca3b0c1d712722dac12c82471e1e1cfc5b58fcf0ec22de22afc6e90abd261e0eb8f970372398c6cb8c25188d24e60658af904663a2c76c8e9904b230dc7468c47184a37cc74487a5053a073c2c381970df60df47058697130e0cc449c4df3819601740eb8df29d33075c12387951da62d34170820a9d17075c0a38e8d04b23a2c0dc4e8d986e3ad46054e8b83ae021c38b86f29be7082c75c82e10bf217f43f48c49188200946a1c28f19d313140614c258d16310a5a6c1cf0b0e065c37d83791d32191a57cc1d71f2e06e40eb8717010e165c379825918491d8601e809684f31c5c0dc427584f21bec13a41e3808a075c0f18ba5018a01247d381b904aa095c76f80a31a6a16340ca86fb06fa1d841198d451a7a01f46a38e0b0dd2351c6a1869708be2be23b0c2331a7a1a5c4af89390c920cc435486ef130d0b2e0eb82571d7e0b2c12341e3808a039c0f18761047d09c602780c704e2063404f476196f2031c3b0825504ae2e9c027809f031a063c5a68ce88ec3035c0eb8059010e3afc12387951d763c3c76987a704160a64170876102922e340d08eef0cc62f545a9c28f07451d860eb82471d7e2d3406381c702ee06340c782cb16be2e9a165c1d70f2a3b4c10586cf0f061d447878059010e010c7be82ca83c7031c073804500923a3412a8edf014606340c78ea303c6051c3b08eb50ca22d4a3b0c2551dbe012406380a3031a063c5ae876087d73a2c6d841e381ce011412b8049018e09540518edf031a063c751805d011601fc75e82391d6a21c424e83eb07e62d4c760803103c619225a9cb530dfd378e0248edf031e063402c808716c233ac33282e106260c2c3ab82d91cca08340158e1d022214bc2968de31be6069425b8eee9d8300ac06e82d9040d3af60638d5516ba2d7a75ac2e91d631d5c73887529d570a3c0614ea38092031c12a80a30912095c0eb8233029a358c0e7807f0b5e10f46af868b09be20244038ed31d76082c75c824b05c217e41a98d651d330a3c1ce4e8d808a075c04383b28597010c00b81f303ea03cc2e682cb07ba178c2738e669d171a2c6d54e639ac61a2c6af4e61992a1a2c6484e5f82c237f617083ad86a60e72022c0451a6e0eb46fe8baa9c733b3c78f4e259c4a35d26fecdfd18e938ae39486a29c4b11846bb4e1b88ca35ea708c1d5007238061238f4300d137f60cc8179025e00dc6fbc3b70f110eb602283ac90c709640438863000a1bca6cbc03f03aa35f604b8d799de6091a1d6cd37075a31d22d3c25502ee3b7a2cbc08704ae075437943ad833205e41d68d6d076204c40da877f1d3e165a022c0450b4d35ce1708301197e04743a945a7984e096463a817d007a025c39f8e9f0b4d349e0c9874f85c20e8a3a1ce6d00d10ece12386f31d761e9c38b8298839306340c786fe808b011407383b31ada31d432d8d490392046402780d7018e022c043874f175600dc034872d1cd235dc3a1818f0142) (ReplayFast.packedGroup 6 0x32a4341804f006e3b1406a82550e561cb404f8ed71cd205dc6f5462389aa04c419080e7070637bc3118c71973e319c0eb812f006e3b1457c872b0e5a33ec7448ed71cd2013c1058eb9048e092c36782551d920acc04f835b02ee1f3c07887c101aa0bda311cdef09aa0c8407381e30c46006c0278edd10ee04bc0918c54899f021c12381b90f2a3aec7678f09099e3c7a43bcaf910ee05e46384df18d6e1bfa311c623192b136c64a4623835e0c843118d5f825e04f464946238c46095404f80a302ee16346af88769bdf13540eb81310642039c1c1811f173e33d40e38177031a319c1f580371952047406a8af91d8a1cac3968ed71cd237ae1258ec901e117d62fc86811c5e3dc226ac0451a1104c6062805d0116039c0988d6b1a36367402c80851a8a135408c814d1a7631ec2fa8d9e89ab022c02e80c51a8a346c0428d8103ae368c26a8d3b033204cc43044d5818a01246d1807f087a36040eb8d1b00ba022c76d81cf031a05dc2d783eb18f6333c06b81a1184a0d4c0998ebf1d7209543c5878f0146387c40684891a8a135433f8da5051e030c1ce84c7098a0b846d08d9b1bc7148c0824d45894e12bc658c0c3051e3692099c5f90bfa36946a18d9a8263031402e808b01ce04c46b48d131b1601640428807026604640a68d3918f236342fac19902f216f44198e7a8267344c04280590092031402e808b00fe08cc21e8d911a9a1a2c0998255013e028c24485f51a720664403897f90663ce2403c4a7095e030c1478d928beb05dc0e9868b1a26021402c81cf031a16bc1f58c7909be331c06b80431012201c40581a10e423b4c7438e9f02c2082c7b88163053a0acc36785f509d637e43b0c7d50d4504ce0e982990f521e0c7698f710bfa36242348d87008e17840fa41318262342469481d7046634bc67d868b196104c603281e28243047c02280e7024204640eb81af009201640988255013e028c0bb858d032a1bec1bc837d00b2075c08c813104aa25fc02c81d70262095c0cc8d551d1e39e2098c199010e091c3798ebb07623c2463f81791bc50486024807f023e06640d7804503ae016404381311dde2184787824704aa027c05181770b1a065437d849d08d21d84090813f1ced04c602e808b023e039c64b8d45026604c46d64d45823e039c045805d192e05e4024804503ae06bc0cc8de304aa027c051858d032a351411c4de3810e091c37981b90f2e0ec43be8dab09a313440db41e3823e01140f180e69bbf17cc33e866317aa3586147867a9963095c0dc41e38332075c0f181191ac203145bc817901ae32c46f14d6183c604646ef8d6103ae2de406b819902f221b46124ddf8232022c0eb814b1bbe091c125825706a608cc65c8e8f1d61377e02e819900b2021c3ca87971d763a9c74a877d1e12066464b817901ae06dc0b185610b2216bc25380c3051e377c25785bd1be1377e6728ded01fe146c2d24c97894e32442578eab192d078e0cc81d703c603145bc817901ae30941a98ddf1bc702d41d28d6185c20c047588b8c927302d46a3877683c7075c0f18939048e095c6f182331ac124e649c8de396f2377e0998bd092730c841c182331272358663881331ac124e63ca8ed31d72075c10586cf0f2e3a543c1819900b2021c12b8597037206cc73080d702361d14021816306ae07d439082f70b9613ac71541e383ae078c123825704aa06bc49c8ba7009e36c604f8d63814616346afc1951a8b1bec5a8c37d12ff19242e885dd040d24e60d780491dbe028c119858d1ac6357c0ca868b0df61a5c6b085c70b7a25fa0f1c1d70f2a3b4c10582e10f2e3a540f1893916f1078e0eb87951da6082c17087971d2a08cc0f181b904ae31c449cc86d0e89078e02c808703323aec78487970efa39840bc81b709a2078a165c3c51f31047e02281d7010e0b2c49c82cb023e01140738b51016a35140eb8d471b622fd409b8c449b631cac39b8259006a212404b81b900da05f42698c909a8b351c39580691e3e00d46a24d4783ae351a6d7cec500d200d45fa4da984b200d47004d45988a1194623462383ae3afc12381b90f2a188c71c4b518596047c032804516a208fc08c81d700b2021c0a4868304b22fd46058c4501ae00dc76281a10e5620cc74d8e890e36129c07f8eb90772146c29085f31f323102341c1d7048e1e54767868296a3039c165811f008a075c6d48bf516a20b843ab8e650e663b146a2811d0602302a5a8c2cb16a136a60438259006a3e926a2cbf5026a30da5a8c0e7039e071c2c3819706f20e7a165c2cb023e2d4463681371a89351e7448ed71a7b082c6fe824a99d7146c66ac5f31f3132c61a98c2582c23be41254b6186a605825a8c2cb023e2be469a804f00ca01140eb8059010e039c63680d71d8a00dc395872d1d123b5c38d8e6904163ae4123824b0b9a0b84367825506ae2d443d68321047d2d461a981771cae027a165c11f008a039c1658b5116c204d409b8dac96c331fc0a08c9296a3046406381c7031a0fac5a8811d026e339a5aececf00d92d4662a812b192521c61e28434859721c41658b508f87118465847ad81e21f0c07942cb8596013c19081490f5a399439986828f5b2be406381d700b2021c1058eb905c21b3c341872b0e5a3b5c7348247049609541a98357013e0e740bb828f16ba035c01b80f10e36)))) (q (q (ReplayFast.packedGroup 6 0x5f40658d4d04ea0974645892505c22d3209bc03d02fa035c17487530eaa1d6c7348e871cca03c4079816302c2082c1078d91059213941ac81db0bf61d82090c0cb01ce0114097809d1a262d6409081370342331c0a38fbf031a063c5af8238826f31e406b808b0196021402c8383026e082c107800503b607640d68f090fda39a47438ea701fa331c0a38fbf02ee36440b1816101e617ec1ac84e50ec106b602e84a701860a3c6c985f91b2104de0658e651dde04c62678d8a82432d646c182e105d2331c0a3811f9f7e06340c7866504710276022812f010e075c0908259048e1e547698131013a348437983290ead027602281d7024209641238f0f0e7e021c02c812f023e06640bd8eef013a1cbc6d584cb037104c602281d70242096412387951da63b3c0498087025e04c469086f30eae0ec41748cf51952319c6d7803d173e3e843444131808a075c0908259048e3c3c39f87970efa021c02c812f023e06640bd81b71dde06d404e83b1099236aa090c12f024234840988c67027234aa098c045025e04846908c1903ae021c0738131035e0ec42cb86f319f609540278137015a06b45cf8d29037a05dc0d880a7091234ac2308f1f1e56135a0decd2b0b7a11840de8ed11e3d06b604386f304aa3b7c2cb8cfb009e03146b14137876204dc5cf8d2910ca34aa09bc1d7010e0ec437982550116016402e80c51dbe3ab40bb8ed31cee06d475c84a70efe3a7c14e80c30cc60a3c69841318242306467a8045025e34840738137173e2be467d804f026202b406381d70706319c762872b0e6a3a2476b880d0eae091c12582e905c609541ad80a30fa612240d68d291a5611842d884d6826f04c40638d2116aa319c32d8cfb04e204dc02480ad018e075c06a82e903521d5c69687870f161e3c75d8e1f101a091c125810104aa0d4c28d809f0146122469484db0382393a26dc04900fe10f47898d2e8263319c0638d210116021c02c8131173e3b143958e8910661d5c75c84a705d232a402f80c3051e34c42fc8d2e82633484633865b19f609c40638b55026204de65481471f7e063c5af413185d239d2090c045025e039c08f8121186e04c409f8c44826306640d78fb5186e0ec402c8e77036a1dec3bf87771da63a7c75c829d0cc631241478d468243047c022812f01ce04840988137027a04ec6d644d188c216f478f8ed1036d078e2618432826f066409b83b10ed232444328c92826f136c63f4131976204c409f8bd082630ec42cb8ba7009e075c04386f304aa06640988177013e2f3c5e885bd127206ea098c3b100b239dc0da84a70ef61dfc7698e9f1d72377c14e4121818a0484097c13103c635ac68d8d81186a04dc69d84d1175e31ec09787ac8faf201c39844d1986a346c69d817b076e08cc6a941379b02346c61a84d1175e31ec3d681371b3d1eb6190817d01ae00d40eb808500b201a4395872d1d123b5c38d8e690eae3ae4123824b0d9e173412d83570f5913466c08c3504663b6c6a98177076f096c6cb41e3826201140f183b71a2630640eb8c6702fe00f434443b7876e13446178d41006a05ec0cc8df689a3075c26880350fad134626d8bf4876f0edc6178bad02f608cc268803f1a9913461198d911a9a074c12e80970e761cfc3c18ed31d3e07d473e8f70876f13444c38877109205ec1db8862930f075c3eb8b6b03ae1f5c424cfbb03de165c0d98986900f1df440344d183ae016442484d110ef2dac01e8b7889a306bc7da887709a200f47dd44d1835e3ed40cc808517ea324412c824703721e5c75d877d09a23c2243bc2571b2e010c5fa484983ae1f5c5b58fbb03ae095c1238f7d188d1f5e0bd868984b235f20f1c0450262078c6898c1919ea075c12c82470f2a3c3c767873f0d122e7c01a806d109206e42698d288d1308cc76d8cfb02ee365a0f1c0450262039c08f8c2f1a72078c5d686890fae31e2344c1e3175a00d45ac80690e5a1ce47348689198e0c040a4840b022a31e4015801b01a6037c06e817d01e2025c163825504ba0d446a686d5040e174435a4689806a01a4395808500b206840c9883305c2362c2578b531b25078e1198edb1a9a05dc0e9825d007e025c39d873f0f063b4c74f81f51ee20a6430d8d90808b34240228d688263039c09881e31ad6346c6c08baf0d1234ec09784d589aa3672403cf1b036904be0978c7a89ab022c63d803703320214034872b09aa02d46a346899b020fac6678c7b023a00dc6d180c701161a24035872b1d12351c75c80bd02651a262328d9e8d07351425580631b35135602c80690e56351c41980bd1a89078e09880e703c635a45d684d518f1188e05a83a289ab362c689808500b2022c26a8d39033204bc762872b136e20cc3a284cf06a6395226acd13010a016404580c7099e0fac66381a1023a1a221f5c0c70292071c0c683ea899f201c25580631b11078e26780c709aa04c4073862303c62e7c63380b5025e1a0a0f1c4cf018e188c26a80e710ee078a341c6831d8931c61e283fe90ef37ac6af8c95016a118c78f86839a8e1caa311c11f19e9133e31184d502620c8407383830d0631c431186830232135419081e3099e013c43b44cf833206bc08c81d700b20c8443b8deb099e09546d84deb89b63242341c11909aa075c098832101ce0e0c08f8b9f19ea2be40a48cfb18ce) (q (ReplayFast.packedGroup 6 0x3240458041175634246b480e71a6e02740c88d6f050206f401b8c74837b066402a808500d21cac7678e9b136e06f465f80d91cbe1d620dec05f0186129c3f6419182721cac0348003000a3d2209cc355136e3b5c0f980110495039e00b80411ad234245ab8139032206f46b7823d050203247788271009e09b40c780a301ce0aaa0decbab18ea035c01b81f3037a1d920c8c13900822eac00b8c75006e08343958190841b342406b8d691d3626dc0f98d6f05020fac6b98cbf073a06845b041f386aa068c0b04139802e03240208bab1ad234240bb8ef11a9208346b6803903aa01540348c750e5a1e04734872b010a035c166871b03e607dc07a825507ba04e2106c0171a1235a4020820d1ade0a045d58ef11a9200e41f58d27197d08365d58ef11a9200e4064835519da1e540dececf032338940354139813e01446b84133857a0dc2021c35507520112020c0171ad2010c0208d37184e34240bd81990462352401f825b012e1cf43be8133036d010600b8d091ad201040218d371ada08c46a4809d18ea07540cc80d702621d441da8eac826735d42de8d768243091c75d8e911e1102760bc8c74808b06647c04043808235b400b8d69008a010c6138c75024200f404e412f8ce6030a021cb5718ea04840248281019a010c26682551dbe028c155818d031e039e32b86fe808b35a468480171ade011461380e7024308c46a440e783aa0c7c63a40459ad234246b780411ada005c1188d4918ea075406b80431e92169c2664041846a005e0978045002e365463d81391b3d005e0228d1b010a36046b58059025e36540738017175e010469d819909aa30d401a817b00d21cac396873110661ce43be8099036e13246ce40419b023ad4667804103ae021402c8121186a00d4034872b0e5a3b5c39c8e69048e096c6a98c7b01ae05f438d80f301320ee4280848907b6366402983fe8243017c02c808b018e04cc2f981211b42133c0de8da50bfe366a090c0c7011602140d28121094e12ec658412190661cac09041339d723994399812198f600dc034411f9d123ae2020c43d1d6a333c02f81d7010a016478f872b0e5a3a2439c8e690eae3ae417582e318f6035c01b871b0b9a010461a817d01e6026427383db0eea0f0c2fe8da28083022c06381331b45005e02280171b0204bc0738d6b1a3634ec0cc8085008231ec06b81790242064403b8c7b1b3e048461a803d00ba075c03e8da30712047c6cd844d112e08321c4c0591e1220cc4308e690eee04cc07981b70aa2225a08fcd951b3e368c37484a7023e00a444e8e230ddd04860eb8120841b129c25c8cb082430314045805d024101066ca8d6b1a363ad46678d3b0332075c0428059041a30d40bd8683008202dc6ce807b1b460e2460f8d9a87131c7c1c48533106636846cf87770b6606da38fc111005a10ca379c2e10ead01060eb807f1b4601046cd85fd1d7221843c384b91d763694125828f0d130d4c1d0404188d236746cf8d990b7a124402081b701321ce43bc420d9ad6066402e81d7010a022c0628120813b096c2664017808a36040978d951ad6346c75a8ccf028e032c07381d7010a027461a868300fe08340d28da11b461a2417087570f0e1e3c73287391cd23aec416824b02b2057463d843d00b200f400b80f301320ee4280848907b6366423484051b3e366c2ef86e90bfa18b2344cda3028e032c02e8d951ad61fa408a80250a6a14cc26781331b3e1bbc30c86e913051a0e0258c7b1aa605f41db420d828e032c0428059041a0b843ab8e651dde1a0c0888025023d1a0e6ce8389895612b46cd85331b410836065805d03ae02143f480250243368c099811f10c102760228d81025e36546b58d1b1d6a333c0a380cb01ce075c042805916b601247df8c7b02ee06340c780d7013a0b84189830b0eae0b643c38e651cd23aec123825502423bbc0d28da10262354c106802b1c3a14b4088413180860b3407841218116047e3418d9c813b051c5ad811e808b04bc04e80451b0631e409c8d8c808b0114097809d1b06344c07381211a7204c45d68199076221ca098cd831a72344c0988d131a720ec40cc817b036a1dfc74f8389053904c66c18c2f07620164062808b0332021463c8179036a1ddc09888328ccb0ba43a946639ee2005420c465b898e3582090c12f024208fa2cbc5f90d0219a226dc3c30ee9133e1478e14837b130c2998438835b17443244137810a0164019804f00a201a463c8d4d1b0e1cb406b81d3059a39a43c0871f01ea0f740fb412181ce0114097809d1b06344c0908c2f035a04dc0d281a11b1e06f466344cb9d6610720decd131b0630bc0d680cb028e01fc21e8c7901ae05f401e8d9109960b8418981bd041e1e1c3c5878f1d121ce47348799105a1e9404b80f1099e0a4c3ed44cf853a0cc431744cb9b22051c0658d8316b21fa408a80df01ba14d435a8d8d0dde06f437485d7130506b6019804b18f2353406b817d04ba0b3404b80f10ea21cea09bc09d024230bc022812f1b06344c0738383035a051c663813718f109d62eb8616847339c410741ad813a04840738045025e06b46c141bd9b2201746c185f90bfa364c6c4828f098a030c6c686ef0dd2222a0d8c64d0c9106b60658c2f1a260e0c63c8137198e06b40e381cf0b0e065c37d837f16a106b66898c2f18f2) (ReplayFast.packedGroup 6 0x3b0a0c8c0431b0a010400b82351b060b9468982831b2601bc0d1808500b2074c1058e651dde12bc6c540e781ae04c2037c2311a99010e020804301ce01ba0aec4c31f31039e073872b1d121d5c17081d71dae21b412540e780d23c7c01b855c80df010c020801700de348c073815d032207dc3954191837a30620aec04300de005c02080e71a46306401a81d7032201a4123872b04b63a2467d875705ca08bc69040e79a46039c0fb872b02b907de0eb8e891dae1d5c1c7824a81cf348c0738cf50192075c0fb8d2107520b943ab87870f16399475d877d0e66091c0da806904aa05dc019809e83ef075c0fb826f0e561cc47448ed70efa1d5c797824a84df3c741178cfa83ef03240eb81771de233ec7088f1d04aa1cb4052809f0f021e4c244805118ce349469780390bc211740fb80ef07d1039e69180e71f650576034803718cd039e69181d71e9632a40a48c67006e01a43958e891dae1d5c12583850722258a037c0430082005c03780c9019e039c0ae8c3b1a7e37140bd84d11b8d09b60358f010131057607381d706aa064412541598e6a203426e41398292071a037c0430082075c0438059002e04e407b806f034609b461d803500d21cac3968e891dae1ce473487571d72092c367835702b2057404c871b1902173407984e707b61dd41e185fd1b9509b60d181d7010e016414880931902035c01b80690e561cb47448ed70e3639a43ab8eb90496091c2e686cf06ae056407984e70e4a1a8c3cd872905ee04c4133406f8082010c0eb808700b201bc0c8824b06aa0d5c61d803500d21cac3968e8910661ce473487571d721b3c6408165936e05920c8c08700b21e5475d8ecf1da63c240348f1f1d72129c01d8035087a10342f98c3d10e23102037c0170082010c09c819100dd06de328864880df022c02f81d7010e016464080d7006e01a43958e8910661c6c75c84a70772104c0618dbf050601bc6e68533097637220c8c1d7010e01641aa8191049605dc3ca8ebb1de23b3c7698f091e3a01a478f8eb9094e00ec21e840d0be635644388d5a82cb035c0be871b02c6026407985cd082613ac1ed84da8273075c0b28cd706aa064412581770f2a3b3c78e8069197200d409c41659f0a09b473782f11b4e03640b2822f1aad059673782f103ae021c02c80391e3a1cac74d8e8910661c6c07f8eb9094e0ee428d84110be63e646df41399de2302a021c041002e010c14081d702721d3c3ab413985021e1c75d8689049504ce2e885ea82430a04770411f87420e8c1bc8132808b075c04380590fda3bbc7698f0f1a79010e02081d7010e016400b8043019a03240678b9f176e2e945b580e7179e0d540bd8763184a092c09c81b700063aec39b8f0909920262021c041002e010c6918045173d02761788756808b08d46338d2105ca08c467d87571a5e0b343c5879906721ba469540438082005c04e811f0242010c5db8ba506aa0ebc0224043876e09bc1db8231046a34d40218d548243024c7da411f83ae048408f8bb7063e2de208fc3b704de075c1aa8f490496034c3ca8ed3023e1bcc3f44121812605dc7e78121046a369c75a8e1919ad04860eb835504961e547698e19023f08d46db409d8082075c0438059002e027408f80e702422edc5b58ba506aa267c045876304962e340db87971d76017c2d78e951e12059425385610b222f4c71480c3178e0a0c25c8bd48243010400b80e702420b8c11a8da71a7e021c02c8c8101ae08c46ab8dc502621d3473489b710661de40b184ad095606dc2b085af1b9238a46df42e38242335c11a8eb51b4d04860eb8f4901ae08d4636804318fd047e04e804103ae047c5db8f4901ae2de208fc09d0082075c08f8c3b06aa3d244cf824b01a6302c3ca87e91da61bca08fc05d013a01040eb808700b2005c0458049046a047c0908c8105c61e5412382550146030c25387ed034a372432884c70c8d047e00b8235013a010414181211b4e373464080d70462355c6e581310bf2047c3a642e381ae08d46d38751026209be1188d568243075c1aa8f490496035c3ca8c7f1da61e3204ec0170082075c0438059013a09bc0738121176e2dac1aa82e28243075c0908c3b06aa092c3ca8ed3046a3ef43ab412180ba039c0bb81d7010e01640458edf04aa0482137c09d02ee01040eb808700b209bc5db8b6b06aa068c171c08b04961e5475d8ea71e12208c2538b8d0543017c061426f8082075c00b826f18760d5412587951d4e208c70c8c0a84df075c76f8255048e1e547538ed31c3208d46db8cd70cca369a136c1a30342335a04ec177013a0102073c1a3033234fa04ec1d700b2005c1418087013a09b41378bb701ce2f52137c2a11dbd027600b8c43013a09bc323426d810e30ec62480e786aa068c2578e80813b2f3c76f8c42808334240208bab013a309c7b680e71a6e06643eb81bc81cf005c020809d184e039c6848bab18ea035c0678f6d050200d40de872b0e5a1cd439c880d012e0954155867d1af635d423181f3015a13742dd8d76841b172c2f341f3936e1a240b041bd806a01a2073c041175635a46848d6f032234246b48041175602746138035002e01a40bd8d37019e05dc6b781a306aa0154042872b0e6a3b5c419880d0492095404a80e7055619f46bd8d7508c6137c2d781cc81cf0a0c3a4409d802e))) (q (q (ReplayFast.packedGroup 6 0xd9c1cf40f185c21acc35681490a7614f403184c301e2063413c8c070b7f0a041d145a99dca03ca138c271009e1a9c35986ad1c3a022c1cf82c5109109e60a4814d0d5a1acc29e80630a76130c2068281171600dc1708b5319a60a1c662828b197a0464139418f8b7e063c0e6427380d21cac7448eb90bf233420c6cc5117be0a0420640f185c21acc35681490a762d4c39f814d02321a9c1d1828b050e03c46268bdf189e2dc462e818d039a0e7c2df835f04e506361708b5318ba1a9c0c6818f04e7059c37f80390076312c1398c5282cf01a43958e891d7217e462d40f185c21cfc0b3839e81af00dc76281d70e561cb476b8e891cd23ae436782f70f7e1ecc3e68af904963b9c07880d706b5059e5a982c3058a0d9c1af836506a61ab435981490a7a14ec261814d02320e8c05c828b102221240198279199a2e246528cbb01ae21c476281cd0b521cac0bb8561136e059a438cccb0b5e33242308685095e056443142798d661ab429d853d1092046413c484980c6130c3538031079a208c0e085bf013e383405042798066013c42487951d9e218c5c382791709218e762806b1982118466148498496091c0eb8cb2904707340c78f8c90232d946028c031d8a075c403c72b1dae092a39fc2e10c45092601e825904921e547878ecf0e7e01a404b817d17051e3662c8c4f18ae2dc42308259006a01ac3958ed70f1a3bf462581d7044a3132401cbe917fe2f845fb8087034203643f4c4af0fb7015c752416181aa05f40d081611e2203fa3ebc6850f860a64244848d04b2381c68947ad9a66345c342825905311e5e02980308f1b075412d8efc8f130a547548efc848f075412b82468ef712e42fb84188ef31a1414e4775898610e238dc4bd0e351da615a837d05b11d8e1b487408ec30d3416c47598b9617922a1c4e30a86142a3a6c82f10691d262c186fe8e8b160c28b473d89ea15da39dc6af0bd51cbe14383a28e3f193437f471b879a10d2379c2d30d3e179a203c6550d2d0ff61fe801f080d1a8e71d86a90bd91a263dd82ce8d0720943ff84948ccb15fc27785128bf7120417145cd856e0dc22ddc811106e178c34e85088b670f9424a456b8b3215aa2d3c4ef0a2d169610182da8a831b742a045918dba0c6a2b2c4ed0a25157e15a82da83d307a4776455d8dba042c18d45518ba2190a280c07d08e113ae2ea85d30061139e1bb86fe84c70a4c13144db81de061a26ac8030f460992268c7cb0ed51336127864486bb0ac41ae44cb91c21c3448e44c989ca15a221dc28706d20e92209c0590fe23adc73287ed001a3dc2208c089096a20ca206c08b018e030a1f5c11900d6118465543e9877e11441eec41907b73da40364339898614ac19c8571038616921e7c3ab07250f0e01d845d00d90ede2eb8642876b00ec2228419075f3da4035438f809202821c4c0db0fd10d5e06d816e867315c421d431f8cfe17dc33442f385ce03f2177c3ab033a1e22176c343022d03d657c81d700aa021c01b8ec501aa1cac396871b1d123b5c73487571d72092c36782e905de0bc42e68ec906b603d43e784e710810bae0eb8da885c713d42be85a10ae90b360aa8fc683c70f1429981e28593117c374862e835b193c0d6426184ae07540dc41db8bba3f220ecc1d9095a12dc6ee41d99bda12ac6f041938c0a182c35a409d9da602720c8c22f1971058e37d868e826f0f441e786b482631fcc20b4121810e3a0a08fc08706aa3a02073ce6b1ee101be32b868e8087385c2e0404185c23f1a00bc041002e010c037813118f204846c183831a260a4406b803700d21cac39689b70e7239a409b80e701e203cc164811f185e025c130879b0f9638f41ac816102ce06942728564823f344c0908d83006e01a43968e69026e039c6a68281023e3bc209bc03700d21cb43c0817702fa30bc06481371de2027c6a6825503a63b8a090cc790502344c0908c2f02fa058c0c88cc682c70a0418083a2824300dc034872b136e344c14081630322331c1f581211a720d4c3a24191806e01a439589b701ae068472f819282c700dc14081911a4e331a098c06f0086344c0208017026236446c28d8318f20b940fb8f85198e068c04280590522035c01b80690e561cb44db8e8910661ce4734820b041e129c0ed81d90bf217ec6c98283059a30bc0be8163012e03cc27282610f461a8a166c05f01163d620b2c3a90f1104c6021804100de005c6898d8502620594617426f819e071a0b2c03500d21cb4734873903460164042872b10663a241178d4d03a607dc7b882ed05e6059463c41319b0a04c468941f783a63c74735820a832303240bb813903ed04c6064808b03463d2c663805f010a01641178d4d1b22074c78e872b1d1220cc7b884a70bf2364c14180c280df010c020801700de2eb411a8281019a344c0988199034234e41668cc682632eb41188d4d1b060644137813118f107ce265821082630a0406b813103e61d32166c147023e071a137c1771c3207de69c817918f106f615a82d683232eb41188d4d03a6360c66382e90cca1d6c732820a80df010c6c28017175a344c02082351b06064403782e50346033402e808500b2074c105878b1cca387c3e48eef1046129c66381bd075234e40a381cf018616bc00c80251b1a01fc088843d0a36157c6c841bd85ca074c105878b0f32) (ReplayFast.packedGroup 6 0x1b5c1a286ee881b1a6434d840c8faf0d043b447cd8b9e17aa3e1c80110790fe61f683f900611eb60c488130a1d1e5600d8f7a8d131a2441f40e781ce01b23c8c0bb0172024404786a90da61d423c6c0eb08e91e0e3c18c0d091630223c1c48d091e3372285c5850a151d563c888170a111d46324864b0c9a19ea285c6570a151ce62f2873790621eda396c2af01d20b42394c2af05a11c8636c8f728b53160c2b2450b8122022c25143db812202342bf83da89331b44722447589c61524285440d8a160fae16883e98f7620621edc4ef0af10f66475870d12450ebe41885e2873b12c41f4435f8e5221ba1a8c091011a3e2a175c7130e0e23ba156ce6d01f909e602880a283d707ac0f686b484e7021c777427181b21f6a136c089096620ca134c1ab0fd909262d8859c839b0da40b74191898a10e20c6c27d04d2077c1294167809601fa07ac6ed16a603d20b0c7070e262b6207ac3a305021a54079c0f101e61c243868ada81e72d2c38b8ade81e31c3c383871315b9035e246848b17e103561d7841681372fe40958bde8133031c5fb40978956112c1ed841c807b118422b8cde802f183c110400980120b84356839f056e38ec1a840098d621ab435982e1029a052429d853d0986018c39f8b53031a0d9406a809301e609e406b8009173e2dcc5cc803d002e0e8c1458281172e2e6c0eb82591af2026a00bc48d1741002608c814d02921acc356853b0a7a1cfc1708b53031a035404980f30d62130c031836504f2035c004851b0342036407f87551d0e126400b803d01e22de200bc4c300c60d941708b53012e02645bc816106a60e7414580168133068406c80ff0eaa1ce4078817d013103c60d080d901062e0425a87da812f130c0318365012e2de42468b7a812f03640d0808302c205f41a9839d0502025c5d684750fb5025e07f87550e72020c04b87db04b211d45d740098986018c1b28b8d16e22e4c5c48b83007a05f45c784b5091a026439b8ed70fc611dc23c8009002a10440af824a81af1ac435686b3029214f4170853b16a6130c031873f06ca063406a809301e609e40a68119006a03c407a80d702ce09240c8848d039a01a20c8c035199e3154673817d08c2214c12d8190839b1cd4406872d0e7200d404c817702fa073462c8c5d0b5e118425784d6849300d46658c4f198e11840be848d04d9059e01a86b10d5a1acc29e82e116a609e40b38ccb199a331c23084af0d0a12340358f2b09b1059e1708b5302ce0a2c124416784b200d41388c5d02ce3132138c03502fa09c44314249831a0e741a982490f19035e170873f01aa03c407a86b30d5a052429d853d074600d41708b530986018c1b2814902320ab4190838305160a0406b8cd3197a09cc66240d78232315c6648cc102fa035a07ac6ad0d66052429e853b0986018c1b2818d023203d40a486b30d5a14ec0c68cab16a632b4358853d0986018c1b2809301e609e4654803507d6123439a83a3101a0a043e18ca681e3035401a86ad0d66052429e853b0986018c39f836505c206345a9811901e20bac1af848d09520e8c14080690e5a1ccc39a87391d3e203404c8177039a16bc26b84610f5a347a1afc0f1006a1ac45a984c300c60d940c6809301e609e46988d2b08c201ac39987351d3e20341d182810fae346a175c2e102321acc35681490a7614f439f80d501e2130c0318365031a03d2138cf01012d03d668a83a305160a0468582eb1a3903ce2d080f3073e0de40e640f18a3600d406c81a106bd03561708b530232146c07880d5010a068406c827101ea10341ec87db096a327a206c4a90fb50f6601b811906bf1d0c07f40f584e21ab435981490a7a0b8429d84c300c61cfc1b280d501e2068406c81190a3603fc3aa8e87093215840a6818d01ea0e7c3588b530986018c1b28279081a0a2c045811901b2068407f8e1f0e6202141af82c50586212401987db192e3b146bb8ec51c3601aa138c2e10d661ab40a4853b16a614f426180630e7e0d9435880d501e2068406c81190a3603fc3aa8e870932158413c814d031a03d4206828105163aec75383d9175e2eb45d581d7073e0d4c77e827104ae2e9a24cc86d02d10f660d0808500ae0b840a687ed16a612d42548bda86cb023c14380c281eb046406c81a1010a03d213cce07031f194432240f58a362d4c1d1828b01fe387c39880f516de1fa45b640f5900600dc762806b1856118461440d581e21acc35681490a761cfc29e814d01aa0a2c3a740d59d1e0d94170818d0232035413c82810e9d03ce2d081cd0b02065a06ac2c3058a0d7c1b28353031a2d4c03184c302321a9c28d808b081a063c1408271109200cc028880701aa03d437f40d580ae2dcc5cc8ba3172e2e745ca80d5010e075c28382571dfa1e543a88783103e1c8407981f502ee0f640e685af0ab503d626181190a3603d441185af03821264034872b0e621cd476b87c9101a16a40eb8efd04aa095c0528cfd1a0233fc24487c28b53318c68b8d1108b6141c2ad44999a062be467b40f5893216840e6817701ea318406a85a881eb204407a87cd1a2120466318af918bd1f36034872d1cd2035407a87cc900f343c5cd8d051a3e34640eb845b100e01aa24cc4991c0d1f3607985071a2d16a601b8d0d1a0e116c28385a900d509e66088c1317c22d9c07a8c0e831b)) (q (ReplayFast.packedGroup 6 0x322e27280ef0fd132065a3870d15a531fe03e846e98f702540c44c7981d624f263ac713139a2a9c5548a3d03e218741578327133d31b61908e0a8a232c7c3868aa687d70fac2884c678e262a7a631c0ed186b30d441e4c61845e1a5a62fc2af0d9e1c9262ec2a90d2d316e15782ce98b31cdc16a4c559e0e1a5a629c65f0d1d31461f58474989f0aa47b54c4d855e0c8c1674c4b855e0c8c0f882ce8d130f940f885cb055e0c8c34485e68f8712543e185e6809f013c0534c498afa37c2411c3d31045311e2e7861504461a52622c7071da9310e04a8494988307c404a8264987b1eec1694c3b855e0b4a050c04f014130de0778c3198622f6e3898bda8d4320f441f87bb102e1a841694277854e09da350c6a10a1d30d640b85108d871b0c55e4c31937e1c344d34c2f953a1c345874c2b84820e3c13d4c29854e1a5a613c7190e1623b2468cb5f11a13096612870d0e0e2b1a612cac90e262cf2466cc250e1a2332612caaf0e262c9a5a1c5850b812b365668acf8e221c4c3838ace959b2b34386871916852b3656f870b1599307e60f879b8e261e6a60fca2d0e1a2822609c5851be130362878c09902e20f21eac3d5078e17aa495c0ef01da24aa601c031058a219e27c86b4908f219c4234bdb8e0e26a22a0c4f9021a1502494c0ef01da24a25eac6b701e52c963868713150d2aae5928aaf0e122aaa592c70d0e2e2c92514ca2916331c3438c8b1894532a943858aae921b2a843868b128e2b1c5438b871912191c5638a870b0e122b2a38acadd0e2a2b3a500cabd0e162aca452c8a514521c345004bcf87c638da5c6c3210ddd2d061918728945728ac3848717141528ae515870d140d246615385b6921b2d043868aca91f72abc466c7071559229e3838ad4914b1c643858a0a90c728243cdc7071415186e30d899e8243068c090411f8346047a0b2c13b02c909a602c8268849312b4124431f89720c7a31cc653171918de0d288628be30a047ad42f3834e0bca2b5c4e90ad516de32b86968b6b12c442a459f8356167a2b3c61b0eb1005e14680168aa3193c2a8426b850e09aa249c2850be107865d580850112020c0438baf0c9a194c32788a7123207c4132879b0f962f3446681e10ace30bc60c863706d231242498c3a8acf07843268baf0c9e24645d588fb010602240438653114e07c4132879b0f962f344668e3d091202142da8d131a9a16dc027858f014e159c0b5890c8b6b07843268baf0c9e24645d580830112021c32988a703e209943cd87cb179a2334042863704a22f3c6b28cfb06d2355c249c703123d07863268baf0c9e24645d588fb010602240438653114e07c413287a11002124c3cd8e3d010a18e40f08c110b6a163c2b98567121916d60418087178e30c42da88a483c318e43268baf0c9e24645d580830112021c32988a703e209943cd87cb179a233471e86fb010a16dc2c78567121a15cc67c81e1179f013c10345b78112020c47d8087114e09943d0880109261e6c3e58bcd119a1dc471e8489010a2f1c45285b7179e24342da85668b6f021404180871136029c0c2804f0b6e353a5e9c2350d292f462ff871c979f1bec37c816b0aee1acc1b84bcd810a021c1ae4bc78df2170248ac4c712170a24061490183e20992452c8fb0df2022404180870ca6193c452891503e209943cd87a11c7a200424a83d707ca240428b808501121384277856912152ebe384871711d923ee5d786510c9a23ea5d7c717175d2ede15e83189763261c43c447581da11d25d7c65111a52eae3268bab11712eb63558e3a97571c2445e43dd87ba08425d3c6b10c2d2e962e8864f0bd92e8e12b8faa8e3b0f7438e4ba183ae08425cfc5830a252d9e06785c490cf219c718484790ce2f644238bdc90cf2d9c4334b9d8a5639222b8c0e30ae12e6e0e9820a871f03141c74b9985ca217a5cbc04708aa17841f34b9581b63b725c9c6510bb611fc3214b5d8b0e0dfc5ae4165833a05925c7c1dd04412e36127827697171a2c704405180a2027a5c4c5ff1ee12e1e2c485168a13139428441718ae605c2135c36104d52e16170843a970717f4209841f1703003c5bcc01510c12dce170885e96e320643dd82d496c320cc3ed872b000601a25afcb5f16ce2d825b7c1d710c12db60f882d50bd31cdc2f44b67889e11442258df496c32d845af4b658bf223ba5b0c06310cd2d7e031805d1c622f34031805d1c622f74031805d1c62111c5ec47a78f021e9a5aec6590dfd2d6e093819b03752d665e7848f16d9219e433846108c637a2433cde508ca379a30cc6eb0e4a219a2e7c5cf0bd9185630c86a90c292d5e007841e96ab074c4304271834209c205ec0bd07452d460f885e887bb005400283dc969b19542f54af98b96178a4dbce591e390d1e36b83470ddd0ed61dd83b4933f1a243ac4987869e382a49cc2111ce20412168c7b305a124960768eed0f72205c23a47ef8e621fbc2258417000e01aa1e7c19d079d1c7638e8f70923b0eec220841691df074c7b848e189ae225e5ae880890ef0124062807e90e7131421a4871878e121a2b8c57102e921be1d3829c90db0de470148638ac605a2429c1ab1e6921260d080d90209208e1ea86b4903f15cc703481381be14bc08b4811834e0412403c05f0222009406148039c8606123f4c0950f591a6e36e86b48d33) (ReplayFast.packedGroup 6 0xa9c1034da98cba38126d3c34b0e4d36962748c5e8f231e441ec4ba78d5a2e9a6d1cbe50bc22fc26d0c5ab0afa15e23c8c7911c751d4605d80b90122023c3a845cd811e02341ba85cc98531bec6144d9f854e196434b41ad811e02440d64cab995617023d1c7071429099e13387a30bcd251614786449267032c0b349279266251407789269b3b13141504d9b9cda04026ccc7071579365e0e982109b2b1a7c1674d9393161c344b04d918e0e2baa6c7ce670bc536362998d789977172c62f48e1891a2382511ccbb1446295c1918aac9b171adc5664a09934e03bc5044d898e1a2cda37bc6f70dea010a6a0cd290d1d0afe15f80309a53131c6a043b7898e12fc1db42958d160a72051c2951e39012602480a286b30e44159835899e7175c6944c6b8e3213720dec33f0379319633883b6983b0b941074b318d7a1ad24c1cb31130615245904c158bfa104a539cad914e60e445224bd189722f420bfc5890a3105f61f085e282f305fc0be8179183905fe60a817f19e509d613a867a82f731940bd8c6a9b0f00a420041eb83d6094a6c2c4bf10e10a5679182949b07037c08b435b85660d6a6c0ce9f1e311e260ea82570f1104965f78bdf17c22f9c7c48be88237046c0928bec9afb0dfc3298d089af7036c0884d79897a0f347cc4b818bf223bc3c7882d0c55104e2098b810831133632784cc9aef12ec33749eb8df61a5a168c0ed05a10cae1958a3b066227aa195c32b064e27e26bac0ef0e51054e08581529ae712a426c4d7180a6081a2d2c3490b490b761ba82dc8c27175c3094d6f8dfa144a6b6c4f90a7935ae0298d1c9ad301547994d658956148448e4d63811e0a140614d5f89620efc20b41ed84a607b432145438352378a266c5d10c890fa639483e90a8506d60da8ed100d50dae1588724849f1334127836a899b194c26647ef89561fba6adc2e91f0d07662c781d89a5319346944d598b0a171a31cc3770c7134c62be8d309a3f0dd468f4d5780b226da250c0571d41127e25086f9093d35561728b9a9aa73bbc74f886e81ab048c3f7844b1c3e2144009800301a909c604282709a9f012c7254d4d854e07f41204d498b06171a6a3c5eb03f60fe26a2c0ef1dd91bfe1bd86fe9a830a0c7ad40438d2e0aa40214d3f811a02442bc42bf857e219a4f8c9f114960c9c5054d3d820e0c7269dc31b13df085c1d048eb8d561ab4072488b92761c1c44588eb065e22ea30bc6db0436185a062ca6715be0c8c51640a3818a028a4a4cc1f0e0e1c4c1938a4a865b27bc4a4832c93e30cac19889f0997732ec5114a958d621aa418d4979952a25e2306c60d0d6934e6272850e952b1c1c3868a95119924fe1c3893e9a2f345c56f4d37857a342a27bc6dd09ed2a5654a8545157534d618386b49a6719d432245c38b4234c40c585c29a63168439e4d2f8e0e1c4c4b14d2d86f23402695c40f166d34a6338864499fb124c67e4d278caa17b268ec0911a391a6e15f869a9a4b0e144f84cfd8c2a33f4087469b89ea1a6a659ccfd1965348e13e82830c89348602985ea9a3f0adc16c4d1d878e00c268dc0ff001620ca0ecc4b303b10f4e1e984869a33130c21a4d17950e0e145334d0f8db60afc35a4a37946e343a68ac2bf0631219e36e88669a2717b435882d69a23192433a8252857f0afc160803096c301645b04d0f94ee0e445244d0d8dba13e416086b49a171b747294cd782160c5a49dcd0b1276335c5164d0b92c62b7c1998a0a92770cc449d4a31870e0e2c518494f870a253a534ca69072228f251bc38b070e28da684c5871be1341e32986fe9a0b06fc0614d03871627aa08fc1d7023d27ce4f4839113e534062c386fe92f3340c68085570a8a25e2681cb1312ea15345754d0195da15244b649899a021c5c38689889a03257c384896299ff130c2374cbb99761b7c1938a2299bb070466e4cfd8db2184a67dc9790e1a255a211c42308dd17a62f482ce99f33f1c29e493b94160cd449e432d8dbe24ec19a832d13d133de5d68b9e99eb0f1421b49ef929224ec504832913dd0fbe1f283ee95272bec3868a9299db275c38689e699cf2bf43868a9499bf07042e34cdd8b0e171a28bc0b70b590fbe1f18ae687671b441d98c4a86db0fbc28b416b82d60db266bcadf065e262a2eac8390f6a0b3c34f85d499a707e41008030981310ac235450998121422668c3e90a1d333e4bd8ccd855e0c9462843b3855e0eca2c0c1f104ca1bc416a41978b02065a665c1f116a209943d1c7a3107d33263d9875e998f018c6744cc38c3e1d62660c1f118b5065e0b58196997f08c42364cbd826e3e62351c6550d461cbe6308e0a89ef13dc35a43718d5a1bba1b6c3710e5e0db2628c0ed18a1173e32a85ce8bdf19542f74205840a17ba65dc331147932e64b5832f152924ee4a48933126a0cac49d4a23944627ec19589ec996710cc30a49499966252465c436f8d7e1b143608a62832f0de40cb42c586da0dbc04782c385860b14018494986620c8c1978948997332e45244197832a065c06381ce99730c944b04cb3864e0ccc19889408c2f185c3098cb1898a10ca656c65909cd32ae37c868e8b4f15fc2d34ca98b06170264bc45f08b211346e8436b8d620daa2eacc970bcd07ee2ea81fb0bd91f3632a87cc994f2a7c04a89d8994b0c8c4e34c9787ae145a64ac2bd06e5))))) (q (q (q (ReplayFast.packedGroup 6 0x35e203acbf70296042c02f84ab095212bc5f98bf517fe02441e68d79021e01e436d860f00ea34523cbc15506062f9c5b1810b02320b842538bf9169e055418382fd17ee12ac2308bf31e3e32f439585f31d12083a03cc4a7012212ac25684af17e62fec5ff83cd086601e4267449b89361e5a706c061169e3c740348be50066077401d803109362fc2704cf1917de0a741d883a305fe2fb2702c5fd17f937f66f1803900da1cac3f58d7117fe131c2608bfb17ea37cc6af4d7b80720e726aac4af17fd260e5fe8497892e2fda403c52117f1125e5fc81f383e62fc41dd8d5483e71e44065805d1aaa003c00a83bf17ea125c0f984c1100e17f45f3828d0185201e0658de300ba12ac20e851b0a4214745ef8bfb028e35ec40384cf17c20a345f781a310c22f9a24bcd55077e2fd46f184ab08122ffc18f85f717d608d45f686e91bfa107428d85210a3a2f7c5fd8147022a044424b86990456037c2898615130537f618f8beb046a2fb433f85f70fe21f941644d559bc635545ff831f0bee1dec33f8beb0fe208d43f282c917d935560658de3095607cc20c84170bfa146c290851d17ce2f7c5fd828d028e131c40341f38f22032c02e87f11cca37f475b88090fe239946f184ab0182131c5fd851d0b6238045f5823517da08c45f2822b17ce17f46aa81d303e6380e3a78bee9c031a2c26e4dfd81860a241468be917ce075c6fcc5fd1ee137de12b82989be714745fc4df1997a2fca6f7c0590e9621843fd801508f52dbe0438b6e9ab710ec5f04b9597fa2e545fe86810bfe12e41198bf917da1ba431788430fd63a2420c8d29802a2e22682c31f17f932562258bd0972b11345fc4a7d89562fda333c5f91d721e3c3f085978d0217e43338a7d03ae2fa414385970e9e083a53ec6810bf23dc43c78ed3105a1ea431787130539165e3c7882d0e0e18ba1fac6810bf213fc00683f51ee113fe02c82bd9dde08263f3866882931a042fc80ad17ee0c7c5f98063097a082415e8bef02920d945f48eb907eb1e3c3f08668857b06ac0d18bfb0ae62f82104c6811c0e122426c85970fce202a0a4cbf7063e2fcc1e684bd00c60a44340879104122d3c15e8be1033206840d28be317be2fec299856f1af20524088811500360c2e2eb8d0e8293032c0a4823e857b17e405682090ae62fec0d4819f17be2f8c06d82bd039a2fa475c878f101a1f8426e85950cd90af606580b50f2234145ca823e81cf2f8c068819d099e2fba06cc001001a039a004c5f30986018c3078be717fa1e4433c80c317ee032c5b1846303c62fd406c800883c702242548f5681b32ff45fb80cb16c6118c3078be70be62d3c0f18bef057a2f7c06c82f117e2083c73583c2857b109421587910c0a17cc0318def05c2083c744872b1e3e01b408c80330222037c68741e38856032c2618b4f0a2e16ac238856f038a03640c9830b0229002626180630f2219e406180cb16c6183c5f38b4f021e14cc2958bdf1bda026c0c98d5b1cde2fbc0048bec824b3c7c5b140d98c1e18143058bdf169e036440f863f03c6049206cc06317fa1e446948beb0c0a182c2f98b4f09122fdc34581e317de069c06c41e3851e0e8c1d082bd0d6a15bc5ce40d98122018c3078be7097e2d3c5f780d917c2207c0f186791bda030c0658b6281b32fbc3078be7078e12fc5a7815701b214cc0f18def0ce218fc5f48c9506aa29f206ccbdf1bda03641788b63041e013406584690f1610cc03f8e1f0a36046407f41e383c6181403183c701220fd41f8842b1bde343c06f856f09fd37be08b881301ba064a6f6cbdf01363d2a426c4dd0b622fe218fc31f109a1de26f5c3ab17dd213634285f7089212ac6f58809109a1374385866c9bd71a142fb844910761c4c317431f8f4a1fdc18f4d7197d61a14255844b17a22f9c5fe8deb044a2fb46f68e9f0532095414e886f1ae22fba6f6c7f10e663d3c3bd4d7197a22f9c1458bed03ba17dc3f2862b0c5e177c19a83b507422fc468f8d709bd72fac5fe85f708961a142558be5007201b439987350fca2034317871109b9378e2238bf89bc32fe42268bfc9bbf052c6eecb631b9b113c5fc4dcb96a62ffa68bcb8917e5213e2578433086a146c29985f317f62fe438281ab0cda09243ec884e8e8319fc5fb436186c20dfc3a04159895e1a140ac8f1e95072a0c5e1844b1bad2a0e21f844517ad24de49b8a8306660cbc54e4a8393f20cd450d4a7394e62a141c28a6294e3298456a8385150528ce5198a43072229c2519c38b070e28ca51aca7307160e1c51a4cb78a5614c40f3494f927e253c4b14c07971e090249fc93f129528de51b8d169803300412d8257180d30066008259196d28265048aac9b9324ac4ba49538a6e1ad22c6c58d093924de4b789370662254a6e3c0d7190d123e6e38c91091e2fda6e3c49109162fd244bc89718f1371609181029b7f12ac2de844709b935ce029840498f3122c6b94993878e100a309c6710c2524fe49f8940925724ac63c8992950307c44ec4a7f94b229fc1c28aae94b72a0452d8385157927de50a870d13ed348e3268d230cea1a424a8c70d12a10d8e1b18e549b6f334c16d456d88aa379224bc4970ada3612176c15505da053a6d8c3410abd36be048808f03611cee04a80ef03110fde1fb873b0e8936b600c80271b551e4617587909b57) (q (ReplayFast.packedGroup 6 0x2fdc24f848f09522fdc22a804d17c62fe42de8ae109ae20247868b9717ca08c45f5868b15ca09c61c985c680e3130c0268be31a3210cc28d853317f22f7c0388be70c1e2ffc5fe8bf7047312bc0cd80570b7a19fc22f855b09b901c60388bf7009a2f8c68c85f3098610cc28d853317be066c3e28bef16de09c45f4830b17c101c65fb804d17c6130c219853317be066c295851b1a3217cc02e8b4f095e12a45ff8bf5032602443e28bef099e0a3c11c82e1074a01c416147c585e208e23b5c04d0ed62f8a3d3c46117f101fe00f807e8ed7049c5fc472780d6001c20c46879cda3c7a333c09b16c5165e231859687271be434b40a3874e028c1c9825504ae2fa41a984928b2f12b46b4459584522fb228fc6810539125e28f8bf887bb018c3c880c306ca0a2c1408be917ce2fac333839588c62fda1c4c4a7098612f43368bfb17ee2fd423181e30b2a1372164c4c51f310a5e22885fd07b909161118be48423033c1504097895600e4231806d0e6a203439587f70fd608445ff867f0bee137404b8f3d17ea12fc5fd85930cd90846255803908c601b439a880d098e2fec3438f62829b19fc5fe4147845634145f5412d88923802065c1870ed61f2c1ae870707290136026898317e501360a6804d04562faa026c0cb17fa1e440a6812d04222ffc0a3804d05922fbc3408297045a09141d38bec852f2ff45ff868105222fc425384c3097a2fec5fb869517ea127c24781ab08aa022447c897e848b05341138be505922fbc3c880cb00ba030c6b1821717d20e2412b81d517c20a5c754824484230a346ce412d97fa053402e80cb04222fec3c884c301860a345ff8f5317d61a046b18be917be0b245f7822d044e04b45f68be50f8e0e9c12b87a9052d08460a682c917de2f7c0d3821117fe1c14116822b025a2fb45f587c505ce0e9c7138398825b05341648bef17fa08b41158bed17d60b9c1d38bf9025a1d9a108c14d0f22032c02e828d19d107ce1168bec829b2fe45fb814d0b2e2ff43c880cb00ba07cc5f984c51a862fa4061859717ce2ff4147828317de2fac345821104662fb4172886f1c5a1d5a108c1d717e22f946d1804704ae37dc3d381f4829b165c5f38bfd009a051c0a6807d17be2fb417486e917ee07cc22f8bf3098a350c1e28be910e632c424b872717d629341088cd68b2f2ff45fc859708be2fda2cbcbfd10862fe4026814d17da1ba45f38bff0bf2165c5f288ef0f1e20b43a0862e809b2fe40268bfd019601fc2348bf703e62fca2cbcbf917fa2f9c5ff85f9046208cc5f58bed0d02165a421cbfd17ce2ffc2fc8bf115e22fe422c884f046208cc5f58bed0b2f1ba431788431d121fdc60e859717dd2bc65f88bfd17ce17e43408beb046a08c45f68be51b4623bc3c7882d17f21164374862c909f2f946d18b80892f075c5fe87910196017408c8147029a2f7c5f682e90416030c3c5828f0f322fbc1d38766859308b45f68bfd0592125c5f942c980ba032c3c8828b01862fdc2628bff0cfe130c5fd84a704561a545fc86e908be16c426e8809107618c416485df0be6089c6d183c508d2013420184370b522bc211cc23902050846066805d04622f945fe81d30f22213c10885f10f1e13145fb882d17fe19fc1644e1b887a117421a83c517e1350e26280cb00ba023c485484f8f2217f42fc8bf31a862ffa15ec28517d2021c13f8beb051a2ffc02b84af0d0a0af2104cbff0d0a12bc2f980c10a3610ac4278bdf00ae069c70d8be7050a2fa410482729c37069c02b82f112721fb47658ed30022084249cc00b001a24e2427c42f109d25fe342897e9c3316740dd4e1583360674704cbdf061e2fba6e2ce6b00d9346e0668b630072033c5f18bf7016a066c0918d1b17ce382425484ab1be62fd45f982211af20b8428d80691cda3712704c0cd16c6033c5f1808710b137f67a685aa8e7f1cfc5f74df3969e12a425584ad17ea2fcc5fd8cb71af1346e0438123033607dc42c8f4b05c212bc6e58bee8b3b046409185419f8e2f7a0a7c51b17c62fe40a785bd0a662fec256819f0b390eb612b83ad1df904960d481a5033e2f7c5f08be3071237f45b140f785162d3c01580e101ee1ad443386d9044103de069802d005603dc046851b05160184303822105c20bfc5f68d1b02021d6c3ae8e1f1d3e1fcc398812517e61504267865b0cfa0aa431d8beb17ea38246af8be31bc60262092c08d098a10d4061843d00f6049268dcbdf025a2fe24dac4650e56201478f813d17c6026425685b11c0121d62998bfa8fdf12b479647c9827a3c7a3d6c4af17ed15c66d085ac8617018c1b48571169e0c2c5fa810f0ae614c40ba86411c7d0c2e3d683690ae22d3c5fc8057011e049c43a8177039a10ec00d802d06151eb602b871b1a322fd40168bf9039a049c0bb88748f2f17e45fe455b901220147538d1a8783017406680c285db042c083806505d906fe5fd8df3037d06d6042800117c20e4c0da835302ee05ba0dfcbfb0782377c0df8bec87831fac0048119082e06fc007800717da01ac18183011d9e2f9c1348bee837f042c00487eb0f2e04640d78099037e07142258bf90b6214744da87ef123a105c3e483c10f5a156a708c19d106534560d7879780ca0c840aa4079810e1fb2004c10b00ea1e5c5fb80ad095612a425684af17e62fd45fd8bff0012) (ReplayFast.packedGroup 6 0x2fec2618bf317ee17fc1df86690832134c23b401b894e00b400d847b08f20efc1de848917e62fc4200843d08d22d8c07a8f1e858b129c26284c709822fcc5fd860917e9047e19a8be700b2036c5f0808503460b1408f84a7098a131c260874b17e62fec5fa87fb0c13158c42a411f858a036c5f081a3066a2f9c04280df01ba2d3c08f85f303262fcc3938be90c1218fc5fd8bf5096e158c6f7472783ae0d5475c87238f0e1a6e75d824a8c1318f431f86b50db23684391411f858a036c5f0833517ce037c06e802d0cde047c34d8bf4823f00b416286090c222fcc06d8be1010a068c19a8be700b2037406f866f0e961fec1df8059169e11ec2b087230d6a18f408f47238a6a16b2304c2c501b62f8404281a3066a2f9c02c802d01ba037c337874b0ff6182474a80d3169e2fec3918bf50ac618dc1aa8be90c7a1ad423d83bf17e614dc164472397c21a6e02c863f023f047c5f4466f969e19bc5fd84b709662fcc5fa8679859218ec4a9466f8c2229f45f946118a660b22304c2c501b62f840d1833517ce016404280df01ba2d3c3a384bf17f62fdc25584a917e62fd429981931af112fe2568bf6858b2ffc06d8be103460cd45f38059010a0b141db87470fda1f6475b84bf0a3618245f985ff16f2107a304c51b01b62f840d1853317f62fe4382824917ed12fe06d8be1010a068c19a8be700b20edc77787e7097e2fec3cb87051aed12fe19a8be701b62f8404281a3076e00b40ae8bf30bfe12fc5cc8bec897f0cd45f385ff00b2036c5f0808503461fb47678eb7097e045408c814b1bbe1c9c5b144bf866a2f9c2ff80db17c202140d18b72876f037406d84bb097212d45fd8bf317ea38cc6bc42c597fe0cd45f3805901b6182435486d90db604543d685f317fe2f840d18383010a00b400d802100563bbc3a387e71d2a1df4337870517f6184425f83b70c961bec32982c504a5184608c81a301a6008401280c30b5a16ac2b085af038a05a45f183870375182606f80dd169e175c35a43b98f5a2dba19ac33517e6016c06d8be107720c3c5f781a306062fb406e80df169e0c5435a82e1010a18245ff8bf709563bbc3ef8611074e2fac111822b1bc62f945b180391ad118463c2863d17d118260d180850af72fdc1ccc4b9028e2d8c22587230bee2ff219ac0db17c20ee41878bef03460c0c5f680dd01be2d3c18a86b5020e04341708085005a18241648d791f322ffc5fa84a709862fec2bd85630e0a24444bd8eef0d321f7c59e833507310ee606f80dd00562d3c11083b917e6183630486110d690ee65a780df01ba00ac110833717fe036c5f084090cf20ee45b1869b034a2fec25f8bf517ee18346b8469b969e0cdc1dc8b6317fe12e42f980850d350ee65ff84b900b61024042804d077208b45f18beb17da2ff40cc83b11dde3a7c28f4679969e037c06e802b04420cdc5ff867916c6051c5fb4679969e037c06e802b04420cdc5ff84b90be6036c5f080850cf21a6e6e687228cf3009401080c303322f8c04c8f5b1ae1196e40381048c6b046c1168b628c57373478f460d97e6088411185f307722f945b18d7b17f91766016802b002e183c31d82c10bb1181e01c874301f9176643382c88b1f0da45f04389820a38846af43378c0e183207ac11917f2026c0a08bed060203d408a41658bf23dc43c7880d0fc20e22011c5d90cbe00bc0158b4f00462f7c08b881308621b6421581e71965008e2f98023042a2f9a011c16503a2009c0118337010e02245f48bf504fa077c25e8be50782030c5b180cf17c63dc40918e890e563c7219bc4af03a221820b2c027004606a40cd81a717f62f8c5f784c30be1004e146803917da2ff43c8846302ca01b47a9872b019e0aa43f58e9b17c604ec3158bdf066e004c2c7867a8c572fb45f1813b0c562fbc0ce83a910ca2fe2315c30f0c450cde5f18bed03360bcc39f80fc82cb131404b8bf281971cc43cc872b1c4e069c09183a902ca0cec06583368b1f17cc307884b17e515be3d3806a8a3b12bc3f643bb8fe62fc421e85bd169e137c5f9805b095636fc1dd8d65123a19f4342841917be146c28e8bff0be62fec31d863f0cb62fa45f78087033a0eac70887770376046409f8111022a2fb416080df1a69137e21e85bd01ce2fec25681b99c022ff2073c3cd097a018c21e85bd17fa11c43458e0109be12bc2448bff0c76381c073863f0c6a04cc2b78be517d206e416486790f8906e6025868b00c62d3c298869b1a9e387435a80170576081c5f3825503ae06e226bcbf5091e12a426b40e7835e018c14887910c56039c2c7462b97fa1e440f7843d00c611a45f88da30c562fbc03d84ce8c571a2c2de83ab1e321ea43d587af10761df4406862b16b6137c2f98bdf1b1a123a2c7c1af05222d8c068813d099e37ac432426d809a2f8c5fc85bd0a562fac262805d0b1e12b40cf85c504da10f45fe87910d1638044058e9f1e322fbc14787c580f6030a136c4ad04da1c6c2f9860f17fa2f9c22f88f316a909b62628bf504da2f9c3078435078a2fc424f80d708a62b82136c089095a01645aa826d0be6201421a83c517e2035c22984d68a5713141418791078113765fb8bf917ce2fcc0e98b890f1e20340268be3029a36fa1dcc22b0c290c2e5fe809717c90b0e04382571cb901c65fe8071079a2fd41e28bf10772))) (q (q (ReplayFast.packedGroup 6 0x5341d882c31cb60cd65f480851ab50a5607f815f00362f7c0268be3033617cc0808b4f05d22fb411a823317d62f945fe8b5507ea02145ff8be10c16181472041f397de0bc417381f317cd08e65fb84ad17f5068e0d18f1e82bf0404170801b17be2fdc25484af17ea2ffc0af8be705e204165a98bee81ff2fdc0168105086a006c5ef8021004a08e45b1809b01fe02b40cd81a717c62fbc2f8829517d50c4e01d889709b22fd4244881e852b2d8c21e8bfd1e3e1a2c39987351d3e2034635829481ff00b40828f99003608e45b1809b086a10f428d8bdf01a61a1c07f4239805a04147cc8bf9086a10f428d801b17be034c012804d08d21dac5f18bfd17e2066c2de823901fe2ffc3ae852b101a2fac26f84d6858b0da45f44139815e2fa40438d68820b006c5ef80d3094e130c25e8bfb17ea06a404481050fb6042609c8bde820b006c5ef84c3092e2fea080c01b17be034c08084a7098612f45fd8bf50352022424b8eca82032fdc082801b17be04245fd8bf9032604045b14193809a01c40938be2820300b4082843317f2006c0808e1f013611843988f1e821300b408284350be610cc27c851b00362f7c0698b4f035212b4765808512722f845f380e10c19041600d843d0212387c398810516c6026c78f415f969e12bc2ec8bfe820b04243ae880d087a0094026846917c62fdc5f88bf90b7a135c1dd8beb020a14ac6aa414980da00141054109887a006c5ef802d169e057c5f78149015a06a40cd81a117f62f8c5f0804d01c2038c5b1810917ce04047cc82c50326026408fc11f17fd040600d8bdf01a6146c04d8100858b04145f5802d169e3e642f98193041e2ffc3c78685101a37f2084c28b0211052600d8bdf01a605220afc01b17be034c0d3814981fa04e63b586668243036442f410580362f7c02b80d3005a048413f828104fa2f9c5f78be9034e021c08287ec8243006c5ef80d30042009406183c1019e2fdc5b18be30246066c07e84a11c3e0004398856e8213009401080c300362f7c069802d169e06a40cd81a117f62f8c5f0804d067203845b1860d1f3210d428d843d0136366c78f41059d4e3b4c0828ceb1741037e26184bd17f6158c5fa40dd84423e64170851b1091027604e876481b70bc4105401b81a600b45a780db01ba037c5f08085003605240848bff051e0a241468bef17d22f9c1aa8059024204e45f9861117f619e45fa863709663a1209cc01b02122ffc1468be702720a245f481d71c0a3dc209cc01b02122ffc1468be701b62f841478bef05122fa41aa81d70e45048600d810917fe0a345f3828917d20a3c5f780db17c217cc3934109803604245f5827d04fe2fa45f381210f0e04e42f98eb8827304843c3801b02122fac13f8be704fa2fa40eb8d17003604245f5827f17ce036c5f0828117de09f45f4835501ba0dcc060802d1f3238cc5fd8bfd0e0a17e4542412181b62f8400d810917d60a045f7827d17d20d5413f8be703ae1a6a084c13917e6057c5f382c516c6015406d8be100360a2c5f7828517d2052406080b5010a034c0168219076e3e6421a87ed0242042421e8ecf02ee2fe478f813d038e2f8a09cc15f17ce0b145b1805501b62f8400d828b17de0a145f48149016a021406984b91dde048474f817706260eac1d38be302722fb2189c51f17f90b1606d8be10036057c5f3828b17de0a145f4835517de01345f183ab0f12089c5f242118bfe2d545ca8be483470e545fe415f8f5a05241fa8bfc8293006c06080b501b62f840108025034a06640d18bfb17c62fbc267804d05162ffc5b18be7023e2fcc6e68bd0823f0f745fe401b81b62f840168025066a2f9c00d815f17fe047c5fa82c517e60c4c5f1821117d60e940d28bfb0a6610cc21e814917f90e9601280210036030c1898be30132057c5ff821117d61a14257833517ce036c5f08085074a13fa189c15f17fe1eb418943a582be2ffc19a879717cd0c4e06d8be103320cd45f3815f17fe1e5c19a8be700b2036c5f080851dde1f9c0af8bff0cd21d045fe42c582be2ffc01280210036030c19a8be701b62f842ff84b9058a2f8c0cc8400858b013404c8de317a22d8a08fc15f17fe12d408f8bef066a2f9c02c80db17c2021406e80d3058a2fcc189810d1c660e945fd8353034a3a1431b4313858a2fcc0af8bff096a11cc00d811f17de0cd45f380db17c2037c069802d1f3217cc1df857117f50b160af8bff066a2f9c2ff841882bf047c5f7833517ce016406d8be1010a037c06e802d169e11e45fa847b058a19bc35a863d07462fa4170810d03ae1d5c3c38ed31d761fe43f6824b02be0c4a162c11f058a2fba23dcb4f01ba037c08f8bef08f22fd42f9819308322fca23cc63b058a1ad220cc0250042006c061833517ce036c5f084b1080206645f1804d0132378c38e8b628803378420943bf80b202140d2885f0e8e0b8474a83a506a618da189c5d708f60b241df8bf2858b0c4c1d1401b894e0cd45f380db17c2006c0d2819917f62f8c26384c3009a2ffc5f98bf716c617fc6f1871c8037129c19a8be700b2036c5f080851dde1fb43a58e651d6e1fec1628bff003612f45f98bf70bfe34a42538de30831006e06d8be1010a129c19a8be700b21d2c3fd82c5023e2fbc5fa8bff094e021402c874b0ff61fb47678eb71dde1f9c2a8801b0ac6) (ReplayFast.packedGroup 6 0x2f8c2de8bf8824b067c5f1405b85222ffc2608bf5098e2fec044805b094e07740f28be517d204947778f0f048d04960af812482db2fac34584c50d2a05b40ee81e517ca09845f4416d897a2fd404484c317f613145ff868b094e006c110815f01ae2d8c026822d17c62fb41d888e31cb5035e23180d682bf06a40d58e0881af015404484a712fe35a406b8033078a02fa09cc0dd17f612b41118be5007204e42628bff17fa04ee231867f00da1cd4406884c81bb130c06e81398f22040206ecbf908c2130c0308055169e2fac09c8f990a6632dc5ef809b1e3e1cac7678e9b027603745f0808d0186051e0698bfc82770a2c142828d17de2fa45ff81a7010e147209cc3c517e200ec1e68bf517f2118444b81038d162ff2080c0131ea503fe1a983ce81ef16ac5fd40cb8c422ff2009c0cf17c6004c09d85948027088c5f280cf00ca006c00980af04522fa468d82cd17bd004e5fe8bf7019e2f8c1148bed1c2a0b841118be500aa006c2318f1f0e563b3c71380cb17be0c3c5f783a9036a14740098bfe81972fdc231822317ca3c7c3958e9b019e2f8c1148bed05c200e468d875317d22f8406581e517de0a943b140d381ee006c5f580ff17da034c08c8f790135034e1128be50e663a7c3958ed7003604045f7810317be0c0c42280d3033a2f8a081c72b1dae04045f7822517ca1ccc74f8e9b016e2d3c0d380d305c20c1417d81030a3614846f840d3816a034c11080af1be62fa404c8ba317c5040605a822517ca0bfc11080af03a20eb45f440ff97d603dc398879900ca02d405980b100362d3c19081410dd2301c1708767074e2fbc187831106120544377896b0482084c24d847081ef038c5f2822517da050478f40e3807201b2070ce890fd62e2400a877a8083006c7678ed31e3e052408c8041013503565ef81a71bd901e600d81111f8e146c29982e117f61c14429859f07360d4c2b0807881a701540578b8f17d22f9404389b6813b194c13d407982ea2f8202bc0610e663a7c39587f700aa1e440618f53051a0a2c5f58bff17de1a0425a84110a3e0e3433540219e962f9a00dc0ff17e629f45fb814700422f9c07f8bf300362f7c02b8be30336053202bc0ff17e600845f38de3009a2d8c012ce050e39008603c8bfb00420a145f4808700362f7c02b828b17de069c3a587fb013a1fb475380c101a600945f18f670fb6214431a409d813a2f8407f8bf30ac215cc2da8bf4804b006c5ef80ff17e6201c0268b630042006c5ef828b17de069c1428be9010e0402010c07917f602745f080e301c2006c5ef80d3004200940158b4f028e03545ff83370346131c11080c305c23b2c0d38bef01ee145c0b683a081ab051c5fb80ff17e6006c5ef813916c603545f1813916c603fc5f98021004a35c4111830b1eb5051e07f8bf30036201c5ef413981fe051c5f94079813a2f8403c813905c200ac0af8be7051608845a780e301c20cdc21d8be9010e2ffc00d8bdf035203fc2bd8bf28273057c5f380790516006c5ef81a901fe2fcc291809d17c2038c07080d300562d3c2a1875d0fe63b2c0438089001e2fa45fa841f0be6088432083110d6901e65f781f301fe2fcc069801b17be04e42a1875d0fe63a9c0af8be70352148c04e8be101c2015c0158ecb00f2003c5f4841f050a17cc0d1822117fe1644382890883e704e407f8bf301a6006c5ef85430eba1fcc0af8be70352148c0f98417001e3b2a09cc15f17ce006c5ef81a901fe2fcc29182e105ce2fb4116822503e62d8c5f2803900da1cd409c8d690fe617cc5ab41f3845a37720d1c08701122fa431f8bf482bf006c5ef81a901fe2fcc291814d97062ff2080c0d301361f6a04ec01b17be04045f3814d05e22fbc170809d0745053607f8bf314fa057a04ec14d17fe04045f3801b02ae23ac5ef81a101fe2fcc06980c1051e0a245f78be905e20d5404e815f02d212dc2b08bfb1ada16b20a6c0ff17e612e40808be70bfe006c5ef81a1010a015c777874b1cca1fcc0a681a317d608445c48b63002a001420f80fb1d2d068e00d8bdf02022f9c0a682e917da03fc5f984b90342021402b8eef1cca17fc11788ef17c9053607f8bf30972006c5ef81a1010a04045f385ff10bd04060ab81010346006c5ef81a1010a03fc5f981f317fe05341458bef02be0b9c5f6822d17fa2d8c2fb8f28829b021400d8bdf0342055c08081a301fe2fcc069802b029907ce042801b17be06840ab8101034603fc5f980d300560a340a6c22105c205320d1c0ff17e6006c01080250056129c25c84b717fe2fec146822101860b0407284fd09f2145a080cbf70436040400d8bdf0342021407f8bf30732372a080c10117f9057e07f8bf300362f7c04281a101a605364038eca82032fbc07f8bf314fa006c07f85f317be06840428bf300ae034c3a38e1f0cb6006c5ef81a1010a03fc5f982e717da08b47948b6281ff006c5ef805702be2d3c07f810117ce05345f081a1010a3bbc3f38bfd0c1e2ffc2f987410cd1053607080e30c1904060a68b6301fe17cc08082e100362f7c17881f317de068407c8be108762fa475c8e890e56068a0f9c01b17be04041788bef01fe17cc0af874f050e2dbc5f4414d8202006c5ef81f300362f7c0268be30336057c07f810105c2015c5fb829517ce183c116822704562ffc5f68be517d6)) (q (ReplayFast.packedGroup 6 0x342f98e8910563a7c5fa8d79041612f4170836501862fbc14482e505e22ffc5f68bdf0ef23f1c205838b029d035e0228be9011e2fdc02d802517e6018c011805717ce01345b18055078a035c3f6808917ea12f41b280c317de0a245ff80df0be6082406c843d021d037e02b8be70f2e132a06bc04517d2023c5fb802517e6018c01180d701be10d41b280c308662fbc144820881bf035c7698bf700b600945f9802300ae2f9c26284bd17fe2fd4342808901be10dc2f984fe81bf01345b1805500b6015c5f3802517e612f45fa80891e123a1c060804517d2146c0708bef07463a4c170835306d2082c5f0801101be05a2070c04d16c6015402d802517e612f45fa80890e9620842618bfb17ee13145ff870504922fe2022cbf700b600945f9802300ae2f9c0268b6300aa021c0eb8b6f04e61fb42f98f0f0fce3b3c05e8bf1078a035c439843517fe03043428e5b049619ac1c3804517dd035e0268b6300ae2f9c21e8040817b00ec22b806c8157066c5f14061809a2d8c00d811902823f1c17e8bec80b72fdc25f8bfb00ae2f9c0268b6300b603545f7802517e6018c25784a917fe2fd404884ce80b700945f9801b00c2016c0884061804a2fcc00d8009022e016e299823880b30b8400d811901f21502012cbf700ae2f9c0268b63089612ac012405780460a440268b6300b60a345ff8bf700ae35c45f9405780b2016c0118bf7050a2fa40268b6317fa118c055821917ca1c6c02b405980b60a345ff802317ee1a14257828517d2021c1458bef017201840268b63003610f40558be503ba34145f98bfd00b22fec06e85f30856087c08b8bdf034e0af202cc04d16c6015400d81ab0b2e20cc019880500b102ae01c806d0e563b5c123405783ba01345b1805b050a0a3406080b900c2006c5fa805707862fc402980310796192a02dcbf700c2008c148804d16c601545fe87910d16118c06184a7015605b45f9831f17fe016c26384c104422fec5fa82e102be022405e8bdf06060c3c5f68d5317dd02f629183891abe000c3f98735012d02ae0268b6317fa008c00d80bd17e6183c26184bd08622ffc5fd8bf50436085408b80ab01ad02f62f984a7009a2d8c23180230d160c7c5ff84c709822fec5fa8f3d1d6e1fcc40487351c02215c78f85af17c604640e740ab83522f7a011c02317d5025e225806c8047008c5fe407988ae123c1de806d0e561f8c23b405f8b3a2f8a011c04d16c61e4401185f30202008c3c885f90bfa2ffc5f98283198d008e0268b630046017c030806317be2f9c5f9845100f2025c46282f105d22fbc5f6822f17ca00e4036872b01c2372a04bc023009a2d8c0318bf308a201e40308be705c21a6448d809717ca08bc5f686e917f101e60268b630046018c5f9845100c22f9c02f8ba700f20b8436d831d045e2f9404bcd970072371203cc023017a01345b1806117ce017c06a8bee804702ac5ff8791009a2d8c073802317ce185407f8f5d01862fa41408eb917de1e2c74487dd0fb21cac03c804d072a2d8a011c0e701562ffc3c88f5300462fcc04b82448047129c00d84c3085a2fdc5fd811b006602fc10e8022823701345b1813b17ed039e3c8804d16c6039c080cbe70202088c5f2809717e604e45fb4097809a2d8c04b8bf681cf02ac5ff8791009a2d8c07f8f5d01862fa41408eb917de1e2c74487dd0fb21cac08d8bf30972039a08dc04d16c6386c0268b6300f33c7c08c8079013503fe0268b63094e039c5f984c3097a2fdc5fd8bf50cfe118c0f18165034a06ac0eb8be117de2fa41b4818d03a62f92073c4510e3902ae3c8804d16c60a0c5fb80c3094e131426084c717e62fd45fd8f3d01121fc475b8e65073a00e45f2822317ce01345b182691c060a5a038c87517bd016601883c5079a2fc45fa845518f101365fe879100e22fac05583c1094e08ac5f3804d17c601645ff852b098e2fdc5f98bfb089217f40cf841280b32ff43c8807117d602ac1e084a704562f9c02c823117ca01345f185f911de3b4c07387ed033e2fec26184dc81cf2ff45f385f90cbe02242658bf5097a1852055c07117d608ac5f38bfd009a2f8c141828104fa2ffc5f78be90bf206741dc407180e22fda03ac0ff02dd01c60268be300ea2f9c1168bed076201c45ef819b02362ff4345804d17c605d40dd877f1d3e0a72038c04d17c601d45f3822d17da0ec45fe868b003605d40388fc71c2a0c3c5f78f19027e1ebc5f9880d095604b2038c175009a2f8c03a8be7045a2fb41d8822717ca2ff4345811900fa2fe422f86e900e22fcc6df880910161f1c41d8e9f067a18c40f8829e80e32ff45fc845f009a2f8c0388bfb0b8a12b40cf826d11e623c472d8bfe80eb2ff4345804d17c6006c0558bdf02ea039c5f981270f5e20345fc845f1c02215c5fd8533022e01d40884127809a2f8c00d829d1e320ec45f78bed02963b72073c4ab089217f470088091d6e3b4c33140ab97fa01345f1819b01562fcc2558449182902ae0ba8bf9015601345f1819b00b22ff4345879100ba117c3f78bfb032601ec2348127095e12a45ff8bf5099e039c5f78d811015049e02c8b8a815701345f1819b00b22ff404480ab001a2fd41e684bd17f2117c0938e011012156c769851b19aa3dc209fcbe3003604442998bf917f6171409f84ad110a220c78a4175809a) (ReplayFast.packedGroup 6 0x69c0088beb019e2f8c0918021000e2f7c0268b63004600445f580cf17c6048c5f7822317ca00e442c806900161cac74d82f30b290046011804d16c601540038bdf17de069c00b87ed1da63a9c419872b002602dc0128bf100822f9c1788f4b10be052406d8bf70be6019c008809710222fcc28d82ca8083004c0038bdf17de069c0268b6300aa005c419872b004a2fc4020803300722f94022c1dd004602d405980b1009a2d8c00d82210be600c468e83c517ea2fcc42e8bfc8083004c0038bdf17de069c0268b6300aa008c00b88330e56006c74b859d17c6010404c4025809a2d8c01d8024802f004c5f7800717be008c059804d16c6006c04380890002002c0068be917ea005c5f281df1ad62fc4012872b1d363a2406d8be7044a2fb409482f2804b008c0268b63003602f4034809900bd005e0118bef0026005c5f18099009a2d8c0008bfd0d16118c79d806c802f01345b1808517c202245fa800b0002001c5ef81a70036048c1d582ef1e3a05dc395873102de05c47138e9b0efa0d4c5fd88511c32164c1cb401397de004c5f38017004a2fc400d808717d207940448bf5004602cc6b58be500160b840038bdf034e01345b1809b0c0d01060268b630f4e01b2012c01700160004170800717be069c011804d16c600945f580cf17ee2f8c22b8123055a01aa012c017010a2f840448bf5010e2fa400582e1000e2f7c0d38023009a2d8c00d802501322f8c09183ab01fa3bec3ad81770fbe01d2012c29105c2001c5ef8023016e01345b18b4f08ae03440128e9b01fa04640948bed05f60c1402087330e6a3a7c4068bfd0d16380426c82990b5e122412a81cb0926065c32083d30d69010602680bd16c500960268b630e5602f200bc00717be069c0268b6300aa20cc3958bf7002e02f45f84017800e2f7c0d3804d16c6008c17080b30162006c5a78eaf17da0bec182801517ca00e43d38d68802b077424d4013800e2f7c5f781a7009a2d8c7a580098212001e011804d16c6001c0678be3001204f45fc400980262f9c00a8e89002e0b843ab8be90046001c01280090dba01040678be3009a2d8c02a81f704162f94006822f10662edc0cc858e80832fdc00484ab095a21d45f9402580262f9c00a8e89002e0b843ab8be9000e06345cd8be48027005c0118007009a2d8c10d8012802f009400b8be6804b006c7e380151056008c00380cf17c62fdc004851b016a01345b1802517e614cc5fc815517f6067c124822f074621945f28bef071607da012c0150fd62fdc004851b009a2d8c22584ab1c0a107200bc01b1f8e008c0268007019e08a40aa40158e56008c00380cf17c62fdc0268b63001f2fe423087c8800f2fe40268b63000e11945fe40078012001c5f9853317f62fe40268b6317d6003c5f3804110122fdc25685b10371001e0078be70012146c003872b0fd63a246f08e051ee2005420d4007809a2d8c00d80071f8e04643154007809a2d8c0078be70012146c01180b30162006c5a782e10dba001c5fd852d17f2113c071806d1e3e2f9401d80611c3a126c5f84007809a2d8c01184b7029a067c5f180991bc6025c0a4800702621e3a007c01717e601345b1800f00462ff4228802501a62fe2012c01b04363f1a00bc04d16c6006c0078fc7061a002436e8023016e2d3c297813717f2183421a843d028d003e5f58009004602d40268b63169e042c0078bf30a5e14dc2998bf903ce2fec11080170be62ffc5fe84bb136a1a043fb866d0e0a0e8c5f7400f823201345b1800f0e5618aa007c023009a006c007884501a1003e3f580090216146c0128bfb009a008c05a800f0be6301a007c4b70fd6008c0268b6300aa107420f844b001e02640928832804b002428d8023016a013400d8b4f0a5a14d416681e70132378c11084ab0be61072004c023016602c40268b6300362d3c08b811105c20464004802517e601145f5805717ce0c3c1818315061a2fbc5f683a71c1a1cac39887331c4e06fc3cc8e9f06760a7402d8be503ba126c5f880cb0769016e08c82e1004602dc0268b63014638545f181c50b55015e0128bf31c0a01345b1802517e6006c08b81110012008c38e844b1bbe02645f68d1517c500965fb8bf90036045c088800905c2008c05b804d16c62d3c230802517d6033c5f1815504520c0418382fd17ce2fbc65e819d0be60482012c04d16c62fe4230801b022e04440048119004602dc14880d1038a3c7c39a880d004a06e2022c04d16c6006c08881170046033c17640258b6203da011c04d16c6008c0128bf317ee015c26184c517f62ffc0228bf908c216c40ac4045808a00945f9805709862fec0d58bef009a03d45b14057804a2fcc0268b63008a015c5ef81a717de06845f0808d00c606a406c8bfa80af01c45fb805b004a2fcc02b8be7009a2d8c00d811702220b8408c80d70e563a24105820f000a17cc6bc82cb17ea01e45f840d780e22fdc0128bf3009a2d8c05e8f1f17e210f41e2843280e301c45f78045004a2fcc031804d16c6035c5ef81a103522f845fd808d01b3133c08f40d797ee016c0128bf300ae2f9c011804d16c614cc5fc8bfb08c216c40208809037101c6022802517e6069c0d58070808b2fdc02d802517e6018c011805717ce01345b1801b008a2fa404780d717e200ec22b80bd1ad2036439587330112)))) (q (q (q (ReplayFast.packedGroup 6 0x17402c401780ba005a012c05d004906e602e8d6a836b017460141ab80ba1bda019c05d006506a602e8cd2834f017470b40c380ba030a018c05d0061069602e8dfa82eb1af40ba41a38b0e0de438f41a188ea0cbc5b8419f87ca25920cec65d0019066e27186cd0b961d520ccc6bd06fa1c7a0cbc3010229065619983271285064e0f8861a831b2ba41f78af2830701740ed414d80ba07e466985db029901c60388b6882ff15640758132816b0f8c2e580b482431acc5cf406384062e9202ecb5f00c60174090846f11ed0486386812082fb0f5c2d341778cb20032090c05d024105d61ba804482e3190c324828903d505be71d86a90b7101860308a2107be28620b6c4430ad905a66ed8de9087e37d20b2c083011230620afc5cd074105661c88a7482ab13dc15f414f8cb21a420a6c6b5029713f40a5401b8382161c00d414b89f600c2035c78300d6302c2488ce482931c1c50441478e1a2cd20a1c6530bba09343224141811e245209fc1d31bf1046e5718aff07c62c1a07fc11b01fe268209ec4f50a7504ee0f8807482731614064c697094603240284137867e1da2099c3e5186a008a028c4a300a21272021c6fd0df6010a098cd850b8104be2608870825b187c2e5817c8253261c4aa41278032361a092cc290dda03ca091c92b1b9226cc0748a2481cb1ac4357810d01c90486031846f11a1047e4c683311335046e4ca80ff81fe26a41c88996822f071c2e3411189da1d12036c43d00d904263768c24820b1bb456641039a4a27d2080c38506b503fe1c38385133903e627a80f90ae903f61958a1b153a0c8c52940f989ea1cf41ab853881ef28cc53840f582de15e2073c4e90b321492071c5870b8503862c4836c81bf193c09940dd8c9a319206cc64d1a21035e3218649098a242a06ac02d1f8d034e32a86770852311a008c0111506113c22384411781004600880d308b6114c5e440d39ba211845de40118022374a068c329070a032a067c471059611ba065c2b3093102d605a8bce818b360c28940bd8d761d2205ac3af102902ce1f284e301d61fa2008c0111bc902b64f880c481572abc07789a88153350434b406980d2300460240a381f60be202bc0fb00ad027662c85668137056c0d98385030613441ad409986e20b5a04bc2b310b5024e0f888370f6636542f2408d81d203b44d14079856217a203ac61d133d01c65e0848d177d01ae3c18cda80d3024c6008cb504ba3312033c13708650186508805f941a0f94507405b818e029202cc3490b06144c35984f109e636da02bc0e9064a050c6648728802f1b6410d8e5319ae042c69b86b30d4e1ac429d853d1caa130c21780c31a1e0a040398017046d01365188a3e809700bc12982891725011632b8dfe808313b427886168067351c0fd84eb07f20812012c675025d008e1f285e280430ad41a0855c80370dfc0ca40178096054200ac2b50682342a009c37b03fa06f2008ca8308ae2f2a007c25f0de20b3a006c6bd0dfd002e1f8817e8013055c1ae4007927e253c1c583911299001633d84c10c9100060038023009a2d8c000800900160264257800517fe2f9c06a81048017013400580d10045002e0048001015a001c5ef8023009a2d8c06787ad17ee2f8c5ff800502462f9c5a98f4b17dd002600082e100122f9c056800717be01345b1809b1cdd00265fb800594fa2fcc0268b63095a12bc5fd8bff0c1e0372001c2b705b90006004800717be000c055800300421cac3f58ed7000e2f7c0d08be1002200145f38001001e2fac00d800b06120c440068bf300262f941238be903ca07343b183610139004e0118099000e2f7c05980b100362d3c00a8bf11aca2fe2006c0230132001c5ef81a917f606845f0804d16c62d3c06e83390c19002e01180990006008439987e50e563b5c0038bdf03422f84008800517ce00040078beb016a01345b1843b17d2002c5f28225171e2fb42f98bfd0d16118c372862e801707541d64003802200145f38001000e2f7c0268b6300aa3a5c0198003007600e42508bf117ca0b840224001800e2f7c01180b5009a2d8c0438085015200040058be917c201a41b4872b1d363d1c07e4005809a2d8c0028be503a6008c05a8011004a1cac744820b05c2003476b801317d60eb45f4800717be005c21d8d5703422f82006c00517ca074c012872b1d12082c008804d16c6015402c800d106500960028be5009a2d8c01c8007013601a2002c007009a2d8c04d8004801b021c042800d17d22f845c2820a800b004c5f58011000e2f7c01180b5009a2d8c00b80050342066c5f08be30132008439587351d1220340128bf3192a2ffc5a982e107421d5c16240258046001c5ef819b17c602640d48bfb03422f8405b80b3016201345b1801b169e0ce4012804117e2040c189404180a60f1401881d11c3a3dc429885f305950096011800717be066c5f18099009a1e9c5b140218046001c5ef819b17c602640268b630f4e3c7a002c00717be008c05b804d16c6015441987ed1d2e2d843958ed3000a146c78f8f71087a103c2f9843917e5005e0038bdf009a2d8c043808501522fa45f08b851cdd004e008800717be008c0268b63019e2f8c0cd8e6f05c2003c0438334801f001c5ef8023019e2f8c0cd8bf7009a2d8c02a88330e56003a008c00717be008c0268b6317de) (ReplayFast.packedGroup 6 0xdf41bd82e704fe01641668e0b016a07441cf86fb02e20ff409381fc82e3142c6ac8b43038a168c11d40f9808a0dd41bd82c505cd02d60e882df146e0bb407b870707c6087c38982c50d8a29e412780b50566172c3aa84e5184a0b8c24280f8815f1af416d86b30d5a1ac415c82bb009636bc0b8803108fa01cc0dd8237015e34cc110419f83f60902093c71b03da00bc0b6405984fe0b9c0938e0b159a142c02c412785ce0a9402286fd0a32049c0cf42a58406349c35882da833f09f428941359af20b2401783d101b1046e09a8967033e25a2066c0a7019a189408d427f808a0b9c1be86fd0df60b34137c26f0d2d0546101820107fa100c1e38138818b1594062815084e32a4c3848717152d02d607b824f05960b7c05a804c817f060c05f808f05590116166804505ce161c35e871e845703041d141fd836e0b746da84551b8106de6e182e51b9d012e02581b6817f060c31e8633017202fa0b6c5db01b1013652d804d072228c4535416985de30fa090cad70e1a2d22066c6250c522c6a022c0cd04e6011204cc121192e02646ec84471ba904860b4816d1bae11246e9409988a611046f34045808a07f404c8045159a067402281fd04e203ca053c22b05ae2c72022c2e71c16011410182a4808b0b9c16686bd008a033413f82cd02420b9c17880a704f309e410c40a7814e09ee10e8c80814f0744166812107fa0b9c35e871f0afa0bc413f80a7073e09ec17c88cd07c636f217cc6290c3e08ac61c8b0b13ca02544dd427b83a2093c13082df05da09ec1f1850918490bce03e825e85e3083c17342ef98621c344eb8095153903e62d080f885db28dc2aa82df94fe29a41c3838b145d09fe10082de8483090413f823c85d31c3454742d787be0f8c584422b87c20f8c58040cd9c160a2c16f8203019a03cc16f822b0c9a083c7e2868f046219cc067422b819a0b5c16680f304560b7a15ec2310d2d08ae10081f90d7a08ac7e28045080a0932144c1c71a91069635787510349098607b8261146d09c615386591855059e6d7802505590336166828902ce0af4066827105cf382c07942e5887e36f216ec449088636e216cc7170e1a2bea144c28903fa353416e428985b21ab437782df0402080c0fc82d705120a7c0e8427b8b96178c09683e304f629441c28a9885bb026407942d7859a048609082d8859b382c56642cb849e187c07b41ed886a21cc38d80c103d90b1667985d701ba19c467e422b8bb60b6468f86ad01b20f3411540d98c9a036432140f5890a03d2002c253000902ce59b8b0f168e2c9c05989be82ab1d440aa40bf8bb60ab405f867a836f11fc0db416782ce0b7a161c5d310e50afe4238c71053f0afc14f846508b2117c5e040d78ba2193c06b42b785860adc22284571b810b0e6dc8bb3089636d2160c48f1b8e321215fc29f057e116c2298bd8857f2f142308dd8857b24cc16f403d99de00f45c8429f853e0af422a845717b90af65eb845d1be90ade5da843f17710a261fe8403078e19445c985db0c920a2468f8252800b001432242ad8c8a191c0488182854b1954689429f9bb6375c2318bc2853b2ea46b3844b1ab9082e6ed8bdd08ae37d201bc2b50db6082a01ac037006a000209ec6dd021604f2137c26f0b8d0a663a28ca9173a11aa14bc4c10375027e04f849e852b169410186b11a4d0a3605b80ce8517367c079408d925202344aa41778afa05da13fc27f04410a1e08a8cf084971af412540e78d92039a142c3250e590596042816481c313c407042839b3e03c2140c6570a1607aa13ec6b309e613c40d482da84f70f8c1f08a7a82bf02e40af4097812e21a213cc07d0a02108c2024277822613cc5cf42738692347a0a7c2a7029d09b61f884a484c31874127425f88de11c42128404849f28d4539424d846211c2124ca4b157a29e4065896284571acc15d8cf8813f007c04f421f8e261c1c52541e7812a079a08dc3df0235079e0758000837b06f42e241538e2629d2069c07b08e100ce0788d9f03ce018c0f38655159e087c34b82a90d1e1e44019802d18aa034c11582c9049a0fcc13c815307ee1ae437282491a5a1c4c3838aaf14162af44b1892514f109263838713049224ac557424d997e17ba0a9c1530431034e15480d30185092e1be8d0084930004123c713194e2f6a122c583098e170211fc697055208ee62a80c2843f083c10f423985520092115c6b90ba23432112c2c90d1d087e383871315b2189454b42158e26187410a41e783ce087638988a6843331fc28082cb0986131465541e78e2618740f382158e0e2b62108c2a70c7107b60f686468417082c18e420f8c9a19c4347420b856a0c0416c42098b12144c2c481a507f61462102cb6703e70e4c2e041eb968602a46ac41e781e2079610d86db0c25005e1a1801683c735e4236415382160d0c03e8153038a078c10b83171a6e39fc11f41e38f22030c0efc42718fd0776029823a83b70b0469e41d7840236c20eac377049d07460e58ce6827b168409e41cf86be1baa0e5c7070395073632c837f04ed072e3898a96833b16140ce41c1855e01d20dfc8030ad106f605b81c680e301c45ac848b09222daa020c6af008105062c58cde80af06cc02b405d80ba05020a5c05d0295055602e81548087017402140d780ba035a054c05d015106ee02e8c4e80b3)) (q (ReplayFast.packedGroup 6 0x1f6001879a80ef086c03e823c80eb07c404a8c2080e303b40d04063835a035a028c1f10381013e158807900ea0f941078b22806f1cdc5a840258b4e0a62010c5d1016900560558a0a802703bc6688d74800f07140124005960202544ef4003802a00146d3800500061b6c15a800704360c6401b86fb009d00160018699000a03cc001833f00260082026cd2b15f9010e40e8528800b001c02181370009012e67f80ce802b001c68f4005800e347c0038077002a012c00240158d32010a002c00700ee013403180430abe080410181f91ca21bf4088800500a2089c00a86af0ea2052a00ac01506ae010c72886fd056a2cc42bb85db02ba11b2028c007000a010c72886fb056a0c64027c3a1051e1a3c079401580860ad40654005800e010c2af820300ee018c00a8013009e080472886fd0d561aa469f8071012e001408380f4800b1bec18b80510009025e37d83a104d62512031c4ef0235013600380430d32001c03b804d0097010c72886fd06a2157c10086dd056a1af4025814d042e04341d08590809b001c03b806301e6010c2af8e510dfa075c0268071020e025c3548a9513de076a04bc0431ca21bf4026855f03f21bec00980d9090608fa031c097000e010c009801500c602cc05383fd12f2157c0278168812f01dc1ed8007012e010a03bc0070086157c10081f91ca21bec03b82b50d7a012c0aa82230d2e02fc0b980e4814f029c0c640778272001c021801300c600542af869902a201dc07f8219159903fe02780f480ef0054003804300260ad42af82010d3204e403183d9009e03d403b86a90306041c69d81da80ef054400380430abe07e472886fb056a004c35e80d900ee208c24386730d1d01de00380430026157c00a80630272013c15a869901ea1aac03b81731ee901de00380430026157c0fc8151002a018c09c8e5104021a6437d804f01ea049c07f8d2304a6339c008807702cd03d607a870d0165054600382e68273001c021855f03f2080434c81a502372e7c56640058426085c002411184021e54202802900e103d607a896081ef05e40bd800081eb275c4d38a9d03ce2ab2066c01d0441005600a8013000500560318014819739cc18d40b58dbe349c0794015800e03c400a81e50085025e13e80b480e71c1c389809680a3088c4f54015802a000c00380f1004319343b48e510dfa27ac0b1805104710056078864d0d2e03c4010800700060054154876905122b3a010c0070006032c07b804b1a3e0082025c20103f20ad435e86dd02aa0c7418c85db021a057c0d4402181e2032c0fc820101fe00540018033000e1b7c72889eb046209344bc820b19462f746d9811b1bb5005600a8003019603c400386df004205d45664021840207e401087d70c9a394437e80510096041c0ed88eb062e1aa41b18763004a1912010c2230b6d00560018015019608040fc800700e6069405a40158042005410b8273074101ce065820103f203c432680071a3e03d407f8073024e0af4066407380fa01ca07fc795080a06e40b640f7819603c41118fc481eb047407840cd8022072a065c003000e157a028c09101620142025c183009600c2062cc5d004901360268dae816b35bc728409b957a151c557409792c61564557407183f2052c07a81a8809b1abc69f40458e1e054a003c33f0007018c0018d9f0189000e022800300860d2c51b87130086000c022834b146e03dc06280cd0c9a092c1078261049e1c1c2e580ff0692001c0268a9f02fe23342c1826e809b292c0018a7900e2011407b80c5019a010c1a58a37041e093c2e5826106de193412583490642013456484810271013651b8007013623342d480b5009a1bac2748096813715642728618808b03146cf8151022203140668171008a161c0cc404580860d241a5898b137e06cc4f38a6700062a1c062839f0642011458780950136309406580eb0cca2332065cc6900b60002022c64d131626fc0d98a670642161404d8c25090217ec0288e13008a031c08a8cae8137026c0ad80eb06b623343e785a90f82032c59b41718e1a04420a8c71302230334062864d04960444021834b134e2b4c0018a7714920d244b080c5019a083c56b85cb02a230942be864d04dd05461598adf0d960c840ad835b0f9e1f0442080cb09ca2aec2d488cc8223033400180c500860d241a583210c9a092c3838ad514961b144d48a7912c6083c56c861d02221f3c1ad815702b630946988abd0492153c0e741118c3a292c362896310d620e43e086eb15f209242ac83d702222332001c0c50c9a010c6308002826b14fc4bc411d8c9a1a3a07cc6f9022d0336021834b15990316021834b01e501c653c82b31495008e1f28c0d004501ae1608071023a01aa05aca37000e153c02640b3931626fc4f38adf036602ca02cc4c70b59011659b898b01f6299a021c0450df60b9c13f805900fa010c10185cf033d010e02286fd00b209fc03e80c505ce0b3402180190a1602be179827880e704d4236405984fe0b9c14a804506ea0b9c13f82cd1c16074437d86fd06fa0dec02c80af1dbe01cc03b815107fa02d41cf80f902e207b40db80cd1b6a11346dd41519c1e264c02840af85ce09fc1668e0b01f205c402286fd06ea0df41bd8059016a07441cf86fb03da0adc1fe8151015d07b60c8868e82e303e402286fd06ea) (ReplayFast.packedGroup 6 0x22cc0a9808103d504060428155116e0a6c265812d106a1f2c34c81011155055606381538e2e22e2068c155130e0de40a986ed06f233dc068415382a622bc38688bc82a7057405580ed02a6232438688ce82bb020c043887f10f221f45e687d10b362404131815b910e031c44440d191aa220447f88cb179a1f3c3e080d10d3223020aac1e11a1103ae075805a82a707a45e6402d84ee00b467041058b5204120a8c657034d00de01b8cc08143249c050899901da26320a6c84719ea0a7a0a5c0c701e504ee599870d156d04e63328c24800b1a5c3478e0b053608d40258004826f367c498870d125d04d63868122826725444b6411f816a047a097c29b026503f605a80fc815b02d4056411b800a32aa089c119050d041e1748af481eb02344c740df92aa1c344ba40c99a4217b2063c407018e06b411c85508187195c06440ab823201d2053c11519c5028607580e913d901d66368063800603d202dc9350e1a24f2029cb19154900d658889770aa62caa017cf191c221e92014c38f16ba012200fc5610b5900261218008800b000c014806300b617145a185c10b0e001401080a10df20af42be85af18aa081434b8053003e1e4406184c50069007e260863b090e2d34017801f1b55014e02985c10df200a4002803d098a01d43e682c30bd501d62e086f90d2e081462a8587168600846d680c280a7170437c8697040a315401485871686001401086df007a32a42e280df1b5a01d2014c06300b617145a185c10b0e001401080a10df200f415e86df0afa32a42d78053025e0ffc01483c518aa081401a8075800e19cc1508134806b00046508c9916fa324c0ec803511c1018e2e086f9007a161c5a1800500420af4654806300a60afa031cb430b821be42c3800500420af414f405b9952170401e80050f4636442c380ef1359001602d80050b821be4397400580b607bc01e85c10afa161c6548b430b8a00142ef80a7183e018c47e89af160a2c0427280ef0a1e20643dd8007126e0b52031cc1f19522d0c01e80050bbe029c02d81ef0b82161c089806300ea02ac34e86a10bcd01d65748075107e1eec16a82d3016a0abc52b4075825a19c45904063902a206441887bb0de5001660f8ca900b607bc01e85c10afa161c5a18063020e001446680ef135e0f7c4d5400580b607bc2e0858719522d0c2e281af000a2d0c2e0803d00b607bc2c385c5035e01d457389ab026e046c16a87b90ee21cec0ff89da826f23d400385c480eb2d0c65485c10afa00f4083813700b6161c2e283df11fa01d440c8e470aae001c4b74137962a2c141ef8aee820f17042be8107158e1c3459e41079952016c2e08587168617140838113986e2332083c1ef0b0e06bc03a88191a7200164d880af05aa1ee43b8818903fe0012057c0b5144501d60f781af0ee61eec16a82d3016a0abc0ff810680c7029c4dc8b3b163a1394077850f10321eec16a82d3016a0abc52f405b974a17042c385c503e62d9c02d8987038d016e2e08587168617140f982a700b600f465483fd0afa018c2628e07015e06ea031c0990bde284c5798ae71356276c0538074807b2d0c2e0857d022617142c383d700c6071401e80210df232a40d78d9f0d2e261c1518c7f098a030c44e88fd117624144878c8b1151044e2808062815f227447e88bb120a03bc16040638b82161c37c85c50d2e0aa40e3403d8b8215f42c38b430b8a07cc5b3803d025e071c01e805303e62d9c6548b43015e018c63f403d849a07ca016c43d00fe33d421b802d022600f2099c6ed00962d0a093c003183d046e05a819519710446576870d15150436386894a820f266c4e38c7b14a5031e0488655080e0a5c34740a1818e028207fc22508d903d605a832c81cb07c410640c58eea06f421c40b7975a145203fc439086e02dc03f40b5818a02d41a382eb07b1031600180c481b3096c6bf40d798c62be2062c0b5018a222a065c3e3142d02d605a80c58dae2e3205fc1bb0b6d02d6079864d018a1a3a03dc07b051902ce3268d49015232a204bcd89157501de4ee81f11429019640b850c80a30914349404d809a2d22027c6bf0d8501160f1858c80632e4c0c782510061010602087070dbe000c0564041800603c41418707041e0142010c021043a02cc5678707008a013c05f80b50dc61b9c2d483210dbe03cc02080770431010604b8713023200cc17081cb00ca01045cf4065957a2b642e5812d081e20d441e882f0fea180c233806503ee32a43ba829c817f1c4c3838045009e1b7c37380bf0db6086c30980f2817f000c02780330dbe233456c85cb002a04ca05ac707008a1b7c001893a81570f9428740458166000c027804500661b7c38380ab0d761e6c38980f3159a2f6c2c18cad13b2091c04b8b51199620f41218801173e310c35784730361025e36f83d707c2025c0e540ab809e00cc3838713050602aa022c7130089025e2d38299159901161418707070202d402286df14160ac404b80bd841e03ca022c711008a29bc32680bc816b013c01987070157282c4ec8aaf002a0f945b6404f959e03c436f80031292013c1078214809f02ac02740b38e0e319a055c20f0e0e08440018050812f2b6409d89d880a31b7c389821f183e2b6402889d8809f1c1c6338d9f0c9a000c1c080bd00fa025c02787131501025e36f8b2514f1))) (q (q (ReplayFast.packedGroup 6 0x3466cc8aba809f1c2455e4029809e00a2054c04f0345028e0278b5c80cf013c0334093809e1c7a044c04f036902160278da8805b1b440514023815204045628c25130e013c06980a91482000c4ff82af010a02244ac80ab02122ac401680210e160b4455f87bf0346008c536402d81a602a45208959156203ec04980170a9a3094068829b005a103c56140d38d323092049cc250dda309406980930109034e054808901c6034c66e895881a7309470580030156309407180a913fe0a6c083834514820abc08580d3178e0012069c0d30095042e0548ac3184a022456281931afa2742083c0a91581034e02c8bd2817f0a6c09d409d87ae0f840128016811302a404e8089130e2b1a04ec09d01522562057c3e3002d02760428c250152027456080938d46024a04ec9a5000602a44ff80e9015e27440718c2505362b0c055811903e2027416a8ac50f721bb440b811b15621e3428b8289004102be0428d9f012502a6386808481271c24049409b88de11c406784210809024e3868ac480631774015801d028600c41c0409188d233d2040cd2f1b2501de386802080eb11b400b404f809e023c37a86a501221922039c9810e1a256a027cd8b03562f52017cca513ad008e36483911c89005e00b829b03a1005e0178017004500be0e8829b15ee005e0e880170d4609c200bc003020e27dc01787090e1a2a4c02785cb03a21a644c386ed147204cc03a811118b633343db87b1002e20c46d285e702fa2a32027c02f0e122a4c38689f7020e07c46cf89ca805f27dc0838a9705b200bc6cf8076805f041c2e581d10d32261c3768a4f026604446268ccd0f6e1ec457588311b4a179c0be808480471c3454840219556005e5148d9f018e008c5568017015604a200bc0c7154e273400189fb03e2008c55680211552172c46b8699147a1bb44c382af19821b3c55089550f6e1ec46d280fb10621ef455182f701ca330c2be82df07ae2a240408e3b0df61ab40b580168047000c55380211552187436f89cd13f602bc0498c7510d20052010c29b11f5005e0698116802b1b7c0798acd05d602cc01980b50e0e1c4c36f80f3159a031c56a8aaf002e1bac039809b0aaa042c09e81cb01523374272802102c2172c00186df159a03cc66e8713155e031c56a82eb002a008c54f81df017d00860638721050230241e48d730041005e38980b50e0e2abc36f82eb0d821b840278ad90006307c017801712c500be076840c801b00340174113801a09a2065c15915b9017e02f83e101950406384808481c70214068c70b1eed021e0f88739189901c60f88070810b2b240428089167a33dc0438b168153022434c8b3c81131b7c6124087984a000c51386ed0d32261c5948ccf14b9021638c8b388107096412e8d4a80df052400a400f8d5e06c2006c00d0e26003438388ec801b0034037887f000622bc00780a901061db43da82850d3222fa041c00d00de21fc00188af0106003c0748085030d01be4c380a8801b0034037808700062282043c06f001a02a45d8806f001a003c0548085010606cc07481810eda1ed41428699114501be054898700de0404037800301122292037c0a900de034438b80e3010e261c0ad40878106021c48086f11895038e34c898710f503460378089801e02a40428083010e06cc05580e90e2e16040c0876d0f6a0a140448699018e230a044c699118d01be054869900062eac05488ab130e016c38b88b9018e1bb445b88b5000a03ec458854d0536132c30f8112801f01bc00788930d3202a2007c06f0006224444a800d111e020c043800f01121e7c62640898526226c0f880c71131003e037800d111e2254001889106460abc0418087001e07bc0f88ba51131003600680a900de0214044808301a2244c44f88ed01c6241c26484e5105206fc3b981b309b6223445e837b069a0dc43b040e3984e034448b806f113e003448980850112020c2c18565121213a40df81af1a91034661380d10e1a2372068c0d1018e1c345d788e481a300340688c27024a04b438680850112020c46f80e302a104b605486b7010a0224041856b104a1ffc0968d070b061c3446f85b311a904b604280890ad620a43ea837b06ee1c344578bcd1191049632980a9010a022438688d318260ddc092812d11b21f4c413856a82a323542d488d881a31c3446d400d801a03440068151117a05dc5d7891e82a300340688151001a233c1bb82c7015207846244151801a01bc44f8665001a0214041890702a61f4c3b884db02a1054e0068bcd02a3000c45e400d984e194c05486b700de0214041870d112a23742be84e7001a23244578bcd0fa61dc426d866511a904b646488d311ba2f340ce88ae80df01bc054c8e90e1a2482037c06f0151040638c88848153309c05440e389920f9434140d1984e245a054c8dd0e1a245a037cd7d00060784037829b1a120de426585870d6e021404180870b8e17040e181c9031630440b2805d0926306c60785ff182e35e40718e068103171c054811a80df02046ac8b43038605440f0806f01a235640e1858719ba2d0c14d84cb0d6e021404180871a1221b40e4818b02ba09b4608800100ba03b460d89070cc2240a037cd5903862d0c35b80850106021c4578bab1a1207240c58c1100ba1c5c03788b881a303444578bab116234241bc88ad0202) (ReplayFast.packedGroup 6 0x31dc1178c7303a63a2406d85bf1905017e005822f18e608d45bd803900da057202bcc9d16f6177c64c815d08e20fb408a8c57025605cc39987e5025204942f986810592327a029c46f02cd014638689f2809b0a6c003404180422c64555800700ee000c512803114b2009428d8021130e00cc4ba815b00ad00ce003829b000a01ec07c40318d32001a012c90d00471bb4003401f80be018200cc54b0a92014a007c02f03ba11c2004c5830e2a001c70581050df21a5c00782350011003e00386f90d2e382c11a800e802b261c003400f800e38ec36981050df21a3c23784c5019d002e70580068013001c71d86d30299001e0a580070e1a0024566805101e5001e1458acd00160634003811104f6002406c800310c6003c0a9801e801f002c0798007004a0022005c00304f6001c0888acd0212034c04a800910c603cc04e800b048631043ce87a110722004072818f0929002e0038111159a042443180d3012a09ec0798009013a07c467981210b961f0c239800f173d001e56680f31232000c004800b002a04140708131000e009c0478019011602c405c80bb0a16081c15584330105001e00482090046162400380310065001e020800701e501060988c1f017a09ec031808100460024005812102ee172c0c380e91861008e0938acd0082002400580ab009a01bc03880751dce1edc4188023041e1c5c07840718e1a0102037c18d164a0102026c0a301e501060428acd0156063408c82b102020024082804f0016005413d8109028207c404082cf02b61ec440d80e70082007c1eb8b86804701c413d401f82320ac408481f1059e1edc41880e500de048200ac28b002a0024011800b003d008e0798009020a008c0268015031a0b12011c70d004501c609081770eb1008e0118009020a013c0ac80bd024101be03c8155058a045a011c0090016005400fc0f3004a2b3200ac0090006307c09c80f3159a0a0401180030516005408f80f3003e03f2011c28b01e604c46188071025a09ec0048023013a2b32011c023035e00246a48acc8047025404b827b00122b3404d801f0b06010403784730046055c0c2876d0ede20e42cd85e704ca172412181b080eb041c03a827a812f00245668051823602ca00fc27b00122b3404e809b012a193400f812101ba33cc239824309aa310a00fc27b001204142e5826719520a44028801e80df0024566809d0e1a310c3fe806f0006218a03ac1f101c501c6004800b020a03cc04b8159028501be0a880410ba9006e27186c90e490026079806f00e2000c60f88cd0e1a03bc06380ad101e206413d87cb0f760024592828b031a04c405a807480132b34063827b0266025c4928d451dce020461881ef03e204c40e68009003501be038800300420404431806f023204cc04b84e30d92031c13d80ef101e04f41b54143841e0482077cacd0266025c0778e35029230c2037c0210516062402784e30212000c4318071018e09ec0c681f100de1a840a1850e80e301c40108acd018e09ec1f28281022101c646680c704f6367c00181810102307c098813300e2025a0c0c3d7018e14040c041498a920522077c0ef0315001e0038d5881c7000c071418981e604ce099818882bb2dec64c815d1939059e5bd8c9d02ce323208fc0d30646047a0c7c12108e603720c6c18d159905e60768178831b02a4079418b89c6143a0c4c0c704f5061e0f8873900e90606057827a81a30344057819a816b038c07780b482ff1c34027417d80820544289417b800628120bcc0750e6e03920bbc12100b209ea0bac43d07cd05ce21e8f1e825310f40944125887a04920b8c43d0839042e21e810a802f112400b416d8896005a0b5c457002d05a6231801682cf114400b416588aa005a0b0c45d002d057e2ab801682bb119400b415b8a9a005a0acc40f002d05563138016804715e401141518afe008a06cc14100c5020e0a88083185a095c61940838106036203eca610e1a290a00ac01500f9054e1f08016813311ac04c8016829b053400b41519a96308c12c8d508287179c40c869f187904ce566800301e604cc60f8151050216a40a141518b52233407680ef01023374618414999ba02020a1c8cd025a0f9435085e7027b083c2e58120826703cc6cf8131013707c4093402f84be026a00ac015005d048600a8120809b00540264131802a33b204bc015012d04b600a8c2e825300543164125802a18c208dc0151245046600a8a76822f005456d4111802a2a72085c0150c5d042600a89d6820f00544f34101802a2b7a078c0151695038e00a8a2c81a700544d340b5802a26fa03ec0151381016630f8016802b03c40638014808313bc0114033812603ca00ac21d01e2367c00a40258b0e19340128ca90cca2e7c2b281310d5e01643214015802a01f40f88c44802b000c020801510d21ecc41b8033016a1b7c2f2869f059e307a068c545002d00be05a802e81573374031406580ca1ee203ac1f105a900460088074809f013c0558957130e0342027cabd01a2013c55c8699147e000c4fe80d30cae038c55a870b1566001448c8017139e07c466087b71062330c05f40d394022a6c069804f157204046cf89ce8203034414d80e3156a034409d85cb0d3228fc66087b70f6220c462f80e509c20f5c1f287450041038e06886a3009e2ae2069c00313f9)) (q (ReplayFast.packedGroup 6 0x3b436782af09c603ec03c875f0f7e20740318083005a149c294841502263b3c03680390076019461d401f80e6011c038870d163e15245974017808e023400f801702be056c0118b10803f023400a8072802f011c0468511000200440468017003e008c597401f800200443868089002f1b3c15784e301f6056403c8042802300c4046807d00620044023807714b100462f9801107ae02bc1f2802f004d00460038d9f002e00fc01a8031002a00040088031002a24b42a489c4802f001c01880150be6000400b801f123200bc1eb801100562722017c0070b6e0aa403786571232008c022846d01fe35e404f401f80620054000802f00220f9400f402f800e00ac0188d9f139100ae003870d0062367c4e140278062007e52a870d1475005e0038001002a00c4057801100b2035c005401180aa04344a0400b802a04da004c0af0109000645280470066001c063801707fa009c0118015000200bc06280988003011c00380c70066005c00f83fd002a009c028802300620044087800b00a600240008c891dbe05a45ba400b808e00cc00380c7002e0ff401380510062002c76f80a50c46015a005c047004600cc008810f0062005c00380c7003e0ff400a802700b600ac02b8623073e002c02f81c700d603dc4c8402b802a008c026807e8023011c00380c70066005c1fe801100de3f12004c0470066001c063801707fa005401380310012018402982c0802f011c00a802700a2008c0038033001216142db80c300de043c09a8016804f001c14080070152011c00380c70066007c1fe801500b6008c0158031004e0e7c6dd40519b3e001a019c8a5000e008c00ec64d0009002600e808f006227a450586cb011a280c011804f0116172c02c800902b2178c3a68600803b2294505801500b600c40268023000e00740388033001e02a45a9811500a23362047c047114a0234501802107ca27e41408006811b031c003408b809a05ea003c015000d010602380411365001e4c48003008e28ac00380ed155501c602380210a92013a015c04702be056c50f4007800e00aa030cd031439007e023801e8057000c515401d800600c44f480fb009d001e018802b00c2007400340618e1a00aa024c04700ed00ae00e802b0062292a015c01d0e2e00c4532401d855e0074023802100ea022200ec04715562d043dc881708ea008c38b814680131c34004400f8d1e2f1c038800e80130024330865f00620474523400980061c340048661140e193462940098e1a008c015870d003a00242fc85ff00c21b1c1578023009e20742e58cbb0f6202346c783d70e02149428380490041018638680090bf2022c00e86610cbe1b1c15785cb10b613840308021173e1c2c4e9814f159501863d982af0d8e172c42d808d0a0a140c2dd40098e1a0022015c04f09d2138c0be8020801300742e582af0d8e002403087bf10b61384015802109c60222004c01d0116172c15786610d8e197c0478091004200240b180928123008c02784e310b61efc016814f002a24ba047c38313aa0754065408b803a0abc363808103e21edc3d888310f7a1d642fc870300c10076330865f0e1a007408e8ad08113008c027401d8e1a1984063865f0c9e1334121808b0f621f2c1ac8a75003a1ef42e8855111ce0abc1ea80c9002a257c047804f006a0222047c2e10be6146c07d802d1af217e42ff80a68117022c0f78ba4808f0024023851280ab01540bc403780aa00da016c0550059004e02a8012811b0154394408b80aa316a042c05507d5002e0cb800a8107015424c408180aa330203cc05505a101d602a8c5080e32f4c005406f846a002a033c2330015018e02a814480c3015417a40178002018400b816916ed01865bf816d191d017e115836700cd015e02b805f02ca05ac5dd405f977205846e740579b722ecc0b48dbc80ab0c840054053824602841c5808d01ea03ac010402b8012144a013c0510206282a00ec02b004e00740c182510c89001e3848a46800b00140034049816e001a023cbad000d00fe71d8006806b1b54003402f8da6001a007c0070dda012a006c0070dda02fa000c0070dda3274003800f00160d141a78003064200bc646800d046600042348c73016e321c0b785e1193200d400c805b12e625f41f48946801b05740038b7b00aa00bc646800f00be31f40058345069e013406784a7098a3d541158c9f18de320c340800c805f102402980070812003c02f8c7d001608b4119800118ee31cc2fe813f0f1e1fcc416810b0cfa1a0464f8c99005e04ec0b886d3094e12dc13a8e4d193500be003800b068a0d3c01f400f800e002c1a2834f001e08b464e8c77053632640178c8d0bfa04ec01fc521022a315a017c007001e000414d800b045a31dc1198c7303a632746bc80911922321c2f083bd008e00bc3c387930f0205d40fa8489091e0954024402f800e003c14d800b045a31dc1198c7303a6327402f8345069e2d9464f82c9098a035462b80db19063f146b04001800e002c1168c77046631cc0e9805f18fa32741a78877000209742fa8c9f005e23bc6fc85f303223232017c03f04ba1e1c76987810f5207d40aa8e9c801f001c02f8c7d00160d141a78cf702ba11bc097829b00ae033c007802f0182033202fc0070dda001c0058345069e0454003800b068a017c3958c570452) (ReplayFast.packedGroup 4 0x18009009a0014386808d001e002c5a28b3f000600040038031001a0a0453184e3161a0abc1f280750026261466e89bc801f000c38c8008800b000c002400b808e2c8a004c04700420014000804d002a00c44ae8a45199a0222002c00100220abc00b800500b2002406880470b96001c0108049010e00aa004c009008e0092004c017000a00440008009002e001402c8001002202bc01b800b000d0026076815f055e0022002c047002e0044003800100460074002804f003e1c345898553165a367c14089e30d122c0a002c01d002e172c0008011055e001c00a80050a92138c007801b0e1a00b2007c007002a00044b18d9f076624c2002c047000e00742f9802300f600440188015009225d400c80fb1b3e003c0028281007a2784346811500960174033802900d10076023801700220054000801d01be001c00f85cb055e00540138963003600b66cf87b1010224ba013c01f0b961b3c38684e3055e00541d9875512620f9448c8970803f008c00a8cfa803b001c01180110002007c013804f0e1a008c0278719003a2cb200fc047000e008c00b800100220abc01880210e1a2c4c020801f01061efc3d98c4b0057367c4f0401f808e0b7c0548a28802f011c008808d002a000400b8023003e01cc01580270a2100ae0bf8b2e804f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29305 : (runProg 6 (evenMask 217) (s29305,get4 s29305 0) p29305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h8 h23 h64 h74 h79 h84 h96 h104 h108 h116 h117 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29305 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z904 84),(R Z5345 u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1761,Z6903,Z1761,Z1761⟩,Z2634⟩,⟨⟨Z194,Z4011,Z194,Z194⟩,⟨(R u71 Z1163 71),(R Z5558 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u117 Z1905 117),(R Z7139 u74 74),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2885⟩,⟨⟨Z517,Z4563,Z517,Z517⟩,⟨Z1373,Z5715,Z1373,Z1373⟩,⟨Z2136,Z7319,Z2136,Z2136⟩,(R u64 Z3219 64)⟩,⟨⟨(R Z673 u30 30),(R Z4893 u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1547 u96 96),(R Z6747 u74 74),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u126 Z2384 126),Z7637,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3729,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,Z5376,Z969,Z969⟩,⟨Z1792,Z6951,Z1792,Z1792⟩,Z2671⟩,⟨⟨Z295,Z4191,Z295,Z295⟩,⟨(R u84 Z1209 84),(R Z5608 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1973 u104 104),(R (R Z7167 u74 74) u108 108),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u57 Z2947 57)⟩,⟨⟨Z550,(R Z4731 u127 127),Z550,Z550⟩,⟨Z1394,Z5781,Z1394,Z1394⟩,⟨Z2198,Z7356,Z2198,Z2198⟩,Z3321⟩,⟨⟨(R u7 Z716 7),(R Z4978 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z6774 u104 104),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2428,Z7720,Z2428,Z2428⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3784,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5435 u96 96),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1820,Z7016,Z1820,Z1820⟩,(R u117 Z2764 117)⟩,⟨⟨(R u71 Z332 71),Z4331,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R Z5626 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2019 71),(R Z7222 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3020 57)⟩,⟨⟨Z566,(R Z4800 u96 96),Z566,Z566⟩,⟨Z1423,(R Z5851 u127 127),Z1423,Z1423⟩,⟨Z2241,Z7468,Z2241,Z2241⟩,Z3382⟩,⟨⟨Z797,Z5206,Z797,Z797⟩,⟨(R u1 Z1674 1),(R Z6858 u104 104),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z7777 u104 104),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3840,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5498 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1836,(R Z7055 u74 74),Z1836,Z1836⟩,Z2830⟩,⟨⟨(R u65 Z430 65),(R Z4451 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,Z5656,Z1341,Z1341⟩,⟨Z2083,(R Z7274 u108 108),Z2083,Z2083⟩,(R u64 Z3077 64)⟩,⟨⟨Z620,(R Z4836 u96 96),Z620,Z620⟩,⟨Z1475,(R Z6666 u116 116),Z1475,Z1475⟩,⟨Z2295,(R Z7553 u108 108),Z2295,Z2295⟩,Z3441⟩,⟨⟨(R u65 Z845 65),(R Z5276 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,(R Z6885 u74 74),Z1724,Z1724⟩,⟨Z2576,Z7820,Z2576,Z2576⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3691,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,(R Z5350 u96 96),Z917,Z917⟩,⟨Z1765,Z6909,Z1765,Z1765⟩,Z2655⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4039,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5588 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1924,(R (R Z7150 u74 74) u116 116),Z1924,Z1924⟩,(R u64 Z2896 64)⟩,⟨⟨Z523,(R Z4619 u127 127),Z523,Z523⟩,⟨Z1378,Z5741,Z1378,Z1378⟩,⟨(R (R Z2157 u46 46) u58 58),Z7326,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4902 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1559,Z6752,Z1559,Z1559⟩,⟨(R u126 Z2391 126),Z7667,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1001 84),(R Z5402 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1797,(R Z6966 u104 104),Z1797,Z1797⟩,Z2680⟩,⟨⟨(R u7 Z308 7),Z4248,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1227 84),(R Z5612 u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1981 7),Z7182,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2955 121)⟩,⟨⟨Z554,(R Z4738 u96 96),Z554,Z554⟩,⟨Z1400,(R Z5795 u127 127),Z1400,Z1400⟩,⟨Z2213,(R Z7383 u104 104),Z2213,Z2213⟩,Z3339⟩,⟨⟨(R u7 Z723 7),(R (R Z4990 u96 96) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1612,(R Z6802 u108 108),Z1612,Z1612⟩,⟨(R (R Z2451 u79 79) u127 127),Z7748,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1047 u23 23) u53 53),(R Z5441 u96 96),(R (R Z1047 u23 23) u53 53),(R (R Z1047 u23 23) u53 53)⟩,⟨Z1824,Z7026,Z1824,Z1824⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨(R u71 Z363 71),(R Z4371 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1291,(R (R Z5631 u96 96) u127 127),Z1291,Z1291⟩,⟨Z2032,(R Z7233 u104 104),Z2032,Z2032⟩,(R u57 Z3030 57)⟩,⟨⟨Z578,Z4811,Z578,Z578⟩,⟨(R u84 Z1434 84),(R Z5868 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2246,Z7495,Z2246,Z2246⟩,Z3388⟩,⟨⟨(R Z806 u79 79),(R Z5221 u127 127),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u65 Z1694 65),(R Z6864 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z7784,Z2507,Z2507⟩,Z3585⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3859,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1103,(R Z5511 u96 96),Z1103,Z1103⟩,⟨Z1848,(R Z7073 u74 74),Z1848,Z1848⟩,(R (R Z2848 u23 23) u53 53)⟩,⟨⟨Z452,(R Z4463 u96 96),Z452,Z452⟩,⟨Z1349,Z5670,Z1349,Z1349⟩,⟨(R u57 Z2095 57),Z7280,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3091⟩,⟨⟨Z625,Z4843,Z625,Z625⟩,⟨Z1487,Z6723,Z1487,Z1487⟩,⟨(R (R Z2320 u46 46) u61 61),Z7572,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3447⟩,⟨⟨(R u65 Z853 65),(R Z5314 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1738,(R Z6889 u74 74),Z1738,Z1738⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7828 u108 108) u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z943 u23 23),Z5357,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1776,Z6920,Z1776,Z1776⟩,Z2659⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4059,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R Z5593 u96 96),Z1182,Z1182⟩,⟨Z1937,(R (R Z7158 u74 74) u104 104),Z1937,Z1937⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨(R Z541 u79 79),(R Z4645 u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1385,Z5755,Z1385,Z1385⟩,⟨(R (R Z2162 u46 46) u58 58),Z7335,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R Z699 u74 74),Z4941,(R Z699 u74 74),(R Z699 u74 74)⟩,⟨Z1566,(R Z6760 u108 108),Z1566,Z1566⟩,⟨Z2403,(R Z7676 u116 116),Z2403,Z2403⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3757,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1008 84),Z5422,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1808,Z6979,Z1808,Z1808⟩,(R Z2692 u20 20)⟩,⟨⟨(R u71 Z318 71),Z4267,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R Z5617 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1990 7),Z7196,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2962 121)⟩,⟨⟨Z558,(R Z4783 u127 127),Z558,Z558⟩,⟨Z1407,Z5809,Z1407,Z1407⟩,⟨Z2232,Z7387,Z2232,Z2232⟩,Z3355⟩,⟨⟨Z762,Z5019,Z762,Z762⟩,⟨Z1623,Z6842,Z1623,Z1623⟩,⟨Z2459,(R Z7757 u116 116),Z2459,Z2459⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1067 117),Z5454,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1828,(R Z7042 u74 74),Z1828,Z1828⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R Z386 u104 104),(R Z4422 u96 96),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5640 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2038,(R Z7246 u116 116),Z2038,Z2038⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R Z4826 u96 96),(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨(R Z1443 u96 96),(R Z6146 u74 74),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2253,Z7515,Z2253,Z2253⟩,Z3415⟩,⟨⟨Z811,(R Z5239 u96 96),Z811,Z811⟩,⟨(R u65 Z1701 65),(R Z6870 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7798 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3594⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3866,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1119,(R Z5515 u96 96),Z1119,Z1119⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z7089 u74 74),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,(R u117 Z2852 117)⟩,⟨⟨Z461,Z4485,Z461,Z461⟩,⟨Z1358,Z5690,Z1358,Z1358⟩,⟨(R u121 Z2117 121),(R (R Z7288 u108 108) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨(R Z647 u79 79),(R Z4858 u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R Z1498 u125 125),(R Z6731 u74 74),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2334,Z7606,Z2334,Z2334⟩,Z3456⟩,⟨⟨Z882,(R Z5326 u127 127),Z882,Z882⟩,⟨Z1749,(R Z6893 u74 74),Z1749,Z1749⟩,⟨(R Z2612 u116 116),(R Z7839 u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z950 84),Z5367,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1788,Z6926,Z1788,Z1788⟩,(R Z2664 u116 116)⟩,⟨⟨(R Z269 u8 8),Z4099,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5598 u96 96),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨Z1960,(R (R (R Z7163 u74 74) u104 104) u108 108),Z1960,Z1960⟩,(R u57 Z2940 57)⟩,⟨⟨Z546,Z4683,Z546,Z546⟩,⟨Z1389,(R Z5773 u127 127),Z1389,Z1389⟩,⟨(R (R Z2188 u74 74) u108 108),Z7345,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u7 Z707 7),Z4956,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1578 u23 23),Z6767,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨Z2413,Z7706,Z2413,Z2413⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5431 u96 96),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1816,Z7001,Z1816,Z1816⟩,(R u117 Z2755 117)⟩,⟨⟨(R u71 Z325 71),Z4303,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1270 121),(R Z5622 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1996 7),Z7209,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z562,Z4796,Z562,Z562⟩,⟨(R Z1418 u20 20),(R Z5822 u127 127),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R Z2237 u108 108),Z7428,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3373⟩,⟨⟨(R Z782 u8 8),Z5045,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1659,(R Z6851 u104 104),Z1659,Z1659⟩,⟨(R u64 Z2464 64),(R Z7771 u104 104),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R Z5472 u127 127),Z1079,Z1079⟩,⟨Z1832,(R (R Z7049 u74 74) u108 108),Z1832,Z1832⟩,(R u126 Z2813 126)⟩,⟨⟨(R u1 Z398 1),(R Z4435 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1337 u74 74),(R (R Z5646 u96 96) u127 127),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R Z2053 u8 8),(R Z7261 u108 108),(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R u121 Z3058 121)⟩,⟨⟨Z602,(R Z4830 u96 96),Z602,Z602⟩,⟨(R (R Z1469 u30 30) u61 61),Z6470,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2258,Z7540,Z2258,Z2258⟩,Z3427⟩,⟨⟨(R u1 Z825 1),(R (R Z5246 u96 96) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1715,(R (R Z6876 u104 104) u116 116),Z1715,Z1715⟩,⟨(R u121 Z2548 121),(R (R Z7810 u104 104) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3608⟩⟩,⟨⟨⟨Z185,Z3983,Z185,Z185⟩,⟨Z1125,(R (R Z5520 u96 96) u127 127),Z1125,Z1125⟩,⟨(R Z1895 u53 53),(R Z7112 u74 74),(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u117 Z2864 117)⟩,⟨⟨Z499,Z4541,Z499,Z499⟩,⟨Z1365,Z5705,Z1365,Z1365⟩,⟨(R u121 Z2125 121),Z7308,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3207 126)⟩,⟨⟨Z653,(R Z4875 u127 127),Z653,Z653⟩,⟨(R u126 Z1536 126),(R Z6742 u74 74),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2346 u125 125),Z7620,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3470⟩,⟨⟨(R u84 Z892 84),(R Z5341 u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1754,(R (R Z6897 u74 74) u108 108),Z1754,Z1754⟩,Z2620,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3679,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z905 84),(R Z5346 u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1762,Z6904,Z1762,Z1762⟩,Z2637⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4021,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5576 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u117 Z1911 117),(R (R Z7140 u74 74) u104 104),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u64 Z2887 64)⟩,⟨⟨Z518,Z4579,Z518,Z518⟩,⟨Z1375,(R Z5724 u127 127),Z1375,Z1375⟩,⟨Z2140,Z7320,Z2140,Z2140⟩,(R u64 Z3220 64)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4896,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1553,Z6748,Z1553,Z1553⟩,⟨(R u126 Z2386 126),Z7646,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3733,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z997 84),Z5380,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1793,Z6952,Z1793,Z1793⟩,Z2672⟩,⟨⟨Z296,Z4195,Z296,Z296⟩,⟨(R u84 Z1215 84),(R Z5609 u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z1974 u104 104),(R (R (R Z7168 u74 74) u108 108) u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z551,(R Z4732 u127 127),Z551,Z551⟩,⟨Z1395,(R Z5782 u127 127),Z1395,Z1395⟩,⟨Z2207,Z7364,Z2207,Z2207⟩,Z3322⟩,⟨⟨(R u7 Z719 7),(R Z4981 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z6775 u108 108),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2432,(R Z7721 u116 116),Z2432,Z2432⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R Z5437 u96 96),Z1023,Z1023⟩,⟨Z1821,(R Z7022 u104 104),Z1821,Z1821⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4347,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u121 Z1279 121),(R Z5627 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2021 71),(R Z7223 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3021 57)⟩,⟨⟨Z569,Z4801,Z569,Z569⟩,⟨(R u84 Z1428 84),(R Z5852 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2243,(R Z7474 u104 104),Z2243,Z2243⟩,Z3384⟩,⟨⟨Z799,(R Z5209 u96 96),Z799,Z799⟩,⟨Z1680,(R Z6859 u108 108),Z1680,Z1680⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z7780 u116 116),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3841,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5502 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1837,(R Z7056 u74 74),Z1837,Z1837⟩,Z2831⟩,⟨⟨(R u65 Z431 65),(R Z4457 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1343,Z5658,Z1343,Z1343⟩,⟨(R u57 Z2086 57),(R Z7276 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 Z3078 64)⟩,⟨⟨Z621,(R (R Z4837 u96 96) u127 127),Z621,Z621⟩,⟨Z1476,(R Z6713 u74 74),Z1476,Z1476⟩,⟨Z2310,(R Z7555 u116 116),Z2310,Z2310⟩,Z3443⟩,⟨⟨(R u65 Z847 65),(R Z5284 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1726,(R Z6886 u74 74),Z1726,Z1726⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7821 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3694,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z938 u20 20) u23 23),(R (R Z5351 u96 96) u127 127),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1768,Z6911,Z1768,Z1768⟩,Z2656⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4044,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5589 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1925,(R Z7152 u74 74),Z1925,Z1925⟩,Z2897⟩,⟨⟨Z529,Z4623,Z529,Z529⟩,⟨Z1379,Z5745,Z1379,Z1379⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7327 u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z681,(R Z4903 u127 127),Z681,Z681⟩,⟨Z1560,Z6753,Z1560,Z1560⟩,⟨(R u126 Z2393 126),(R Z7673 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3750,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1002 84),(R Z5416 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1799,(R Z6967 u108 108),Z1799,Z1799⟩,(R Z2689 u20 20)⟩,⟨⟨(R u7 Z310 7),Z4255,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1232 u96 96),(R Z5614 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u7 Z1984 7),(R Z7184 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2956 121)⟩,⟨⟨Z555,(R Z4750 u127 127),Z555,Z555⟩,⟨Z1401,Z5796,Z1401,Z1401⟩,⟨Z2226,(R Z7384 u108 108),Z2226,Z2226⟩,Z3351⟩,⟨⟨(R u7 Z725 7),Z5000,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1614,Z6812,Z1614,Z1614⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z7754 u104 104),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1049 u23 23) u53 53),(R (R Z5442 u96 96) u127 127),(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨Z1825,(R Z7039 u74 74),Z1825,Z1825⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u71 Z365 71),Z4383,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1296,(R Z5635 u96 96),Z1296,Z1296⟩,⟨Z2033,(R Z7234 u108 108),Z2033,Z2033⟩,(R u57 Z3031 57)⟩,⟨⟨Z580,(R Z4812 u127 127),Z580,Z580⟩,⟨(R u84 Z1435 84),(R Z5872 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2249,Z7505,Z2249,Z2249⟩,Z3390⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R Z5235 u96 96),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u65 Z1695 65),(R Z6865 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),(R Z7785 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3589⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3860,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1107,(R Z5512 u96 96),Z1107,Z1107⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z7074 u74 74),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,(R (R Z2849 u23 23) u53 53)⟩,⟨⟨Z453,(R Z4464 u96 96),Z453,Z453⟩,⟨Z1350,(R Z5671 u127 127),Z1350,Z1350⟩,⟨(R u57 Z2100 57),(R Z7281 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z3095 u58 58)⟩,⟨⟨Z635,Z4847,Z635,Z635⟩,⟨(R Z1495 u125 125),Z6725,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2321 u61 61),Z7582,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3451⟩,⟨⟨(R u65 Z854 65),Z5316,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1739,(R Z6890 u74 74),Z1739,Z1739⟩,⟨(R Z2607 u116 116),(R (R Z7833 u104 104) u108 108),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z945 84),Z5361,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1777,Z6921,Z1777,Z1777⟩,(R Z2661 u116 116)⟩,⟨⟨Z247,Z4063,Z247,Z247⟩,⟨Z1197,(R Z5595 u96 96),Z1197,Z1197⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z7159 u74 74) u108 108),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R Z2928 u104 104) u128 128)⟩,⟨⟨Z543,(R Z4647 u127 127),Z543,Z543⟩,⟨Z1386,(R Z5760 u127 127),Z1386,Z1386⟩,⟨(R (R Z2185 u74 74) u108 108),Z7337,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R Z700 u74 74),(R Z4951 u127 127),(R Z700 u74 74),(R Z700 u74 74)⟩,⟨(R Z1574 u23 23),Z6763,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2407,Z7677,Z2407,Z2407⟩,Z3519⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R u84 Z1010 84),Z5425,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1813,Z6985,Z1813,Z1813⟩,(R u117 Z2746 117)⟩,⟨⟨(R u71 Z319 71),Z4271,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),(R Z5618 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1992 7),Z7202,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z559,Z4784,Z559,Z559⟩,⟨Z1410,(R Z5810 u127 127),Z1410,Z1410⟩,⟨Z2233,(R Z7394 u108 108),Z2233,Z2233⟩,Z3357⟩,⟨⟨Z770,(R Z5020 u127 127),Z770,Z770⟩,⟨(R u64 Z1624 64),Z6848,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2461,(R (R Z7764 u108 108) u116 116),Z2461,Z2461⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,Z5462,Z1070,Z1070⟩,⟨Z1829,(R Z7045 u74 74),Z1829,Z1829⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨Z387,(R Z4427 u96 96),Z387,Z387⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5641 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2042,Z7247,Z2042,Z2042⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z597 u108 108),(R Z4827 u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1447,Z6210,Z1447,Z1447⟩,⟨Z2255,Z7516,Z2255,Z2255⟩,Z3422⟩,⟨⟨(R u1 Z814 1),(R Z5240 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),Z6871,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),(R Z7799 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3595⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3868,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1121,(R Z5516 u96 96),Z1121,Z1121⟩,⟨Z1871,(R (R Z7090 u74 74) u104 104),Z1871,Z1871⟩,(R u117 Z2854 117)⟩,⟨⟨Z462,Z4487,Z462,Z462⟩,⟨Z1359,Z5696,Z1359,Z1359⟩,⟨(R u121 Z2119 121),Z7299,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z3123 u108 108) u116 116) u128 128)⟩,⟨⟨(R Z649 u79 79),Z4862,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R Z1499 u125 125),(R Z6732 u74 74),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2336,Z7612,Z2336,Z2336⟩,Z3458⟩,⟨⟨(R Z885 u20 20),(R Z5327 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1750,(R Z6894 u74 74),Z1750,Z1750⟩,⟨Z2613,(R Z7840 u116 116),Z2613,Z2613⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z952 84),Z5371,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1789,Z6931,Z1789,Z1789⟩,Z2667⟩,⟨⟨(R Z270 u8 8),Z4111,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1206 u8 8) u23 23),(R Z5599 u96 96),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨Z1969,(R (R Z7164 u74 74) u104 104),Z1969,Z1969⟩,(R u57 Z2941 57)⟩,⟨⟨Z547,Z4702,Z547,Z547⟩,⟨Z1390,Z5774,Z1390,Z1390⟩,⟨Z2189,Z7347,Z2189,Z2189⟩,Z3317⟩,⟨⟨(R u7 Z710 7),Z4964,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1579 u23 23),Z6768,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2415,Z7712,Z2415,Z2415⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5432 u96 96),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1817,Z7003,Z1817,Z1817⟩,(R u117 Z2757 117)⟩,⟨⟨(R u71 Z326 71),Z4308,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1271 121),(R Z5623 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1997 7),Z7215,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z563,Z4797,Z563,Z563⟩,⟨(R Z1419 u20 20),Z5826,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R Z2238 u108 108),Z7438,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3375⟩,⟨⟨(R Z783 u8 8),Z5049,(R Z783 u8 8),(R Z783 u8 8)⟩,⟨(R u1 Z1663 1),(R Z6854 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2471 64),(R Z7772 u108 108),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R Z5480 u127 127),Z1082,Z1082⟩,⟨Z1833,(R (R Z7051 u74 74) u116 116),Z1833,Z1833⟩,(R u126 Z2815 126)⟩,⟨⟨(R u65 Z424 65),(R Z4439 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1338 u74 74),(R Z5650 u96 96),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R Z2054 u8 8),Z7266,(R Z2054 u8 8),(R Z2054 u8 8)⟩,(R u121 Z3059 121)⟩,⟨⟨Z609,(R Z4832 u96 96),Z609,Z609⟩,⟨(R (R Z1470 u30 30) u61 61),Z6510,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2264,Z7546,Z2264,Z2264⟩,Z3428⟩,⟨⟨(R u1 Z827 1),Z5256,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1717,(R Z6877 u104 104),Z1717,Z1717⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7813 u108 108) u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3609⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3991,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1128,Z5532,Z1128,Z1128⟩,⟨(R Z1897 u53 53),(R Z7122 u74 74),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R Z2876 u127 127)⟩,⟨⟨Z503,Z4543,Z503,Z503⟩,⟨Z1369,(R Z5706 u127 127),Z1369,Z1369⟩,⟨(R u121 Z2126 121),Z7314,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3208 126)⟩,⟨⟨Z654,(R Z4882 u127 127),Z654,Z654⟩,⟨(R u126 Z1544 126),(R (R Z6743 u74 74) u104 104),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2347 u125 125),(R Z7621 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3471⟩,⟨⟨(R u84 Z894 84),(R Z5342 u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1756,(R Z6898 u74 74),Z1756,Z1756⟩,Z2622,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z906 84),(R Z5347 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1763,Z6905,Z1763,Z1763⟩,Z2651⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4023,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5580 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u117 Z1914 117),(R Z7146 u74 74),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2888⟩,⟨⟨Z519,Z4584,Z519,Z519⟩,⟨Z1376,Z5730,Z1376,Z1376⟩,⟨Z2145,Z7321,Z2145,Z2145⟩,Z3231⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4897 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1554,Z6750,Z1554,Z1554⟩,⟨(R u126 Z2388 126),Z7654,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3738,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z998 84),(R Z5381 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1794,Z6953,Z1794,Z1794⟩,Z2674⟩,⟨⟨Z297,Z4227,Z297,Z297⟩,⟨(R u84 Z1220 84),(R Z5610 u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z1976 u104 104),Z7176,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u121 Z2951 121)⟩,⟨⟨Z552,Z4734,Z552,Z552⟩,⟨Z1397,(R Z5787 u127 127),Z1397,Z1397⟩,⟨Z2210,Z7371,Z2210,Z2210⟩,Z3325⟩,⟨⟨(R u7 Z720 7),(R Z4983 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1605 u79 79) u127 127),Z6787,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R Z2449 u79 79),Z7722,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1044 u23 23),(R Z5438 u96 96),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1822,(R Z7023 u108 108),Z1822,Z1822⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨(R u71 Z361 71),Z4350,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),(R Z5629 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2022 71),Z7227,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3022 57)⟩,⟨⟨Z570,Z4803,Z570,Z570⟩,⟨(R u84 Z1429 84),(R Z5856 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2244,(R Z7475 u108 108),Z2244,Z2244⟩,Z3385⟩,⟨⟨Z802,Z5213,Z802,Z802⟩,⟨(R u65 Z1689 65),(R Z6861 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z7782 u104 104),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3581⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5507 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1838,(R Z7060 u74 74),Z1838,Z1838⟩,Z2833⟩,⟨⟨(R Z436 u74 74),(R Z4459 u96 96),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1346,Z5660,Z1346,Z1346⟩,⟨(R u57 Z2089 57),(R Z7278 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u64 Z3089 64)⟩,⟨⟨Z623,Z4838,Z623,Z623⟩,⟨Z1484,Z6714,Z1484,Z1484⟩,⟨(R (R Z2316 u46 46) u61 61),Z7556,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3445⟩,⟨⟨(R u65 Z849 65),Z5305,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,(R Z6887 u74 74),Z1729,Z1729⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z7823 u104 104) u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3627⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z940 u20 20) u23 23),Z5352,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1771,(R Z6912 u104 104),Z1771,Z1771⟩,Z2657⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4047 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5590 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1928,(R (R Z7153 u74 74) u104 104),Z1928,Z1928⟩,Z2908⟩,⟨⟨Z535,Z4639,Z535,Z535⟩,⟨Z1381,(R Z5746 u127 127),Z1381,Z1381⟩,⟨(R Z2160 u58 58),(R Z7328 u108 108),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨Z692,Z4937,Z692,Z692⟩,⟨Z1563,Z6758,Z1563,Z1563⟩,⟨(R u126 Z2394 126),(R Z7674 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3754,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1004 84),(R Z5417 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1803,Z6975,Z1803,Z1803⟩,(R Z2690 u20 20)⟩,⟨⟨(R u7 Z315 7),Z4259,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,(R Z5615 u96 96),Z1235,Z1235⟩,⟨(R u7 Z1986 7),Z7187,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2957 121)⟩,⟨⟨Z556,Z4769,Z556,Z556⟩,⟨Z1404,(R Z5801 u127 127),Z1404,Z1404⟩,⟨Z2228,Z7385,Z2228,Z2228⟩,Z3352⟩,⟨⟨Z728,(R Z5001 u127 127),Z728,Z728⟩,⟨(R u64 Z1615 64),Z6823,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z7755 u108 108),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1056 117),Z5452,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1826,(R Z7040 u74 74),Z1826,Z1826⟩,(R u126 (R u117 Z2800 117) 126)⟩,⟨⟨(R u71 Z366 71),Z4411,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1302,(R Z5636 u96 96),Z1302,Z1302⟩,⟨Z2035,Z7237,Z2035,Z2035⟩,(R u57 Z3032 57)⟩,⟨⟨Z589,(R Z4813 u96 96),Z589,Z589⟩,⟨Z1436,Z6006,Z1436,Z1436⟩,⟨Z2251,Z7506,Z2251,Z2251⟩,Z3412⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z5237 u96 96),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u65 Z1698 65),(R Z6867 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2521 57),Z7786,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3861,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1114,(R Z5513 u96 96),Z1114,Z1114⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z7076 u74 74),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R Z2850 u23 23)⟩,⟨⟨Z456,(R (R Z4467 u96 96) u127 127),Z456,Z456⟩,⟨Z1352,(R Z5679 u127 127),Z1352,Z1352⟩,⟨(R u121 Z2112 121),Z7282,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R Z3118 u108 108) u116 116) u128 128)⟩,⟨⟨Z644,(R Z4848 u127 127),Z644,Z644⟩,⟨(R Z1496 u125 125),(R Z6726 u104 104),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2323,Z7591,Z2323,Z2323⟩,Z3454⟩,⟨⟨(R u65 Z856 65),Z5317,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1741,(R Z6891 u74 74),Z1741,Z1741⟩,⟨(R Z2608 u116 116),(R Z7834 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z947 84),(R Z5362 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1782,Z6924,Z1782,Z1782⟩,(R Z2662 u116 116)⟩,⟨⟨Z267,(R Z4071 u96 96),Z267,Z267⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5596 u96 96),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z7161 u74 74) u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨⟨(R Z544 u79 79),Z4651,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1387,Z5766,Z1387,Z1387⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z7338 u104 104),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R Z701 u74 74),Z4952,(R Z701 u74 74),(R Z701 u74 74)⟩,⟨Z1576,Z6765,Z1576,Z1576⟩,⟨Z2411,Z7691,Z2411,Z2411⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1013 84),Z5426,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1814,Z6986,Z1814,Z1814⟩,(R u117 Z2748 117)⟩,⟨⟨(R u71 Z321 71),Z4279,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1265 121),(R Z5619 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1993 7),Z7203,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z560,(R Z4786 u96 96),Z560,Z560⟩,⟨Z1413,(R Z5815 u127 127),Z1413,Z1413⟩,⟨Z2234,Z7405,Z2234,Z2234⟩,Z3359⟩,⟨⟨(R Z779 u8 8),Z5022,(R Z779 u8 8),(R Z779 u8 8)⟩,⟨(R u64 Z1625 64),Z6849,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u64 Z2462 64),Z7769,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z5463 u127 127),Z1076,Z1076⟩,⟨Z1830,(R Z7047 u74 74),Z1830,Z1830⟩,(R u126 Z2809 126)⟩,⟨⟨(R u1 Z389 1),(R Z4431 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5642 u96 96) u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2051,Z7251,Z2051,Z2051⟩,(R u121 Z3047 121)⟩,⟨⟨(R (R Z598 u74 74) u108 108),(R Z4828 u96 96),(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨Z1461,Z6270,Z1461,Z1461⟩,⟨Z2256,Z7525,Z2256,Z2256⟩,Z3424⟩,⟨⟨(R u1 Z817 1),(R Z5244 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),Z6873,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),(R Z7801 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3596⟩⟩,⟨⟨⟨Z182,Z3875,Z182,Z182⟩,⟨Z1123,(R Z5518 u96 96),Z1123,Z1123⟩,⟨Z1873,(R Z7101 u74 74),Z1873,Z1873⟩,(R u117 Z2855 117)⟩,⟨⟨Z464,Z4508,Z464,Z464⟩,⟨Z1363,(R Z5697 u127 127),Z1363,Z1363⟩,⟨(R u121 Z2121 121),Z7301,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z651 u79 79),(R Z4867 u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u126 Z1533 126),(R Z6740 u74 74),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2342 u125 125),(R Z7618 u104 104),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3465⟩,⟨⟨(R Z887 u20 20),(R Z5339 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1751,(R Z6895 u74 74),Z1751,Z1751⟩,⟨Z2617,(R (R (R Z7844 u104 104) u108 108) u116 116),Z2617,Z2617⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R Z5372 u127 127),Z958,Z958⟩,⟨Z1790,Z6938,Z1790,Z1790⟩,Z2668⟩,⟨⟨(R Z271 u8 8),Z4116,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z5606 u96 96),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R Z1971 u104 104),(R (R (R Z7165 u74 74) u104 104) u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u57 Z2945 57)⟩,⟨⟨Z548,(R Z4707 u127 127),Z548,Z548⟩,⟨Z1391,Z5777,Z1391,Z1391⟩,⟨Z2194,(R Z7348 u104 104),Z2194,Z2194⟩,Z3318⟩,⟨⟨(R u7 Z713 7),(R Z4965 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6771,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2426,(R Z7718 u104 104),Z2426,Z2426⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3782,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5433 u96 96),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1818,Z7010,Z1818,Z1818⟩,(R u117 Z2758 117)⟩,⟨⟨(R u71 Z328 71),(R Z4311 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1274 121),(R (R Z5624 u96 96) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2016 71),Z7216,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z564,(R Z4798 u127 127),Z564,Z564⟩,⟨(R Z1420 u20 20),(R Z5837 u127 127),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R Z2239 u108 108),Z7447,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3376⟩,⟨⟨(R Z784 u8 8),(R Z5050 u127 127),(R Z784 u8 8),(R Z784 u8 8)⟩,⟨(R u1 Z1666 1),Z6856,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2472,(R Z7774 u116 116),Z2472,Z2472⟩,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R Z5487 u127 127),Z1088,Z1088⟩,⟨Z1834,(R Z7052 u74 74),Z1834,Z1834⟩,(R u126 Z2818 126)⟩,⟨⟨(R u65 Z427 65),(R Z4443 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1339 u74 74),(R (R Z5651 u96 96) u127 127),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R Z2055 u8 8),(R Z7267 u104 104),(R Z2055 u8 8),(R Z2055 u8 8)⟩,(R u121 Z3060 121)⟩,⟨⟨Z611,(R Z4833 u96 96),Z611,Z611⟩,⟨(R (R Z1472 u30 30) u61 61),Z6546,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2266,(R Z7548 u108 108),Z2266,Z2266⟩,Z3430⟩,⟨⟨(R u65 Z840 65),(R Z5257 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1720,(R (R Z6879 u108 108) u116 116),Z1720,Z1720⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7818 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3610⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3995,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u71 Z1158 71),Z5539,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u117 Z1900 117),(R (R Z7123 u74 74) u104 104),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2878⟩,⟨⟨Z514,Z4548,Z514,Z514⟩,⟨Z1370,(R Z5707 u127 127),Z1370,Z1370⟩,⟨(R u121 Z2128 121),(R Z7315 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3209 126)⟩,⟨⟨Z657,Z4883,Z657,Z657⟩,⟨(R u126 Z1545 126),(R (R Z6744 u74 74) u108 108),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2377 126),Z7622,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3472⟩,⟨⟨(R u84 Z901 84),(R Z5343 u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1759,(R (R Z6899 u74 74) u116 116),Z1759,Z1759⟩,Z2623,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z915,(R Z5349 u96 96),Z915,Z915⟩,⟨Z1764,Z6906,Z1764,Z1764⟩,Z2652⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4027,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5586 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1919,(R (R Z7147 u74 74) u104 104),Z1919,Z1919⟩,(R u64 Z2895 64)⟩,⟨⟨Z522,(R Z4587 u127 127),Z522,Z522⟩,⟨Z1377,Z5738,Z1377,Z1377⟩,⟨Z2151,Z7324,Z2151,Z2151⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4901,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1557,Z6751,Z1557,Z1557⟩,⟨(R u126 Z2390 126),Z7661,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z999 84),(R Z5396 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1796,Z6965,Z1796,Z1796⟩,Z2678⟩,⟨⟨Z298,Z4243,Z298,Z298⟩,⟨(R u84 Z1221 84),(R Z5611 u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1977,Z7177,Z1977,Z1977⟩,(R u121 Z2953 121)⟩,⟨⟨Z553,Z4736,Z553,Z553⟩,⟨Z1398,(R Z5788 u127 127),Z1398,Z1398⟩,⟨Z2212,Z7377,Z2212,Z2212⟩,Z3326⟩,⟨⟨(R u7 Z722 7),(R Z4989 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1611,Z6800,Z1611,Z1611⟩,⟨(R (R Z2450 u79 79) u127 127),Z7735,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1046 u23 23) u53 53),(R Z5440 u96 96),(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨Z1823,(R Z7025 u116 116),Z1823,Z1823⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨(R u71 Z362 71),Z4359,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1288,(R Z5630 u96 96),Z1288,Z1288⟩,⟨(R u71 Z2023 71),Z7232,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3029 57)⟩,⟨⟨Z577,Z4807,Z577,Z577⟩,⟨Z1430,(R Z5862 u127 127),Z1430,Z1430⟩,⟨Z2245,(R Z7477 u116 116),Z2245,Z2245⟩,Z3386⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z5220,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u65 Z1692 65),Z6863,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),(R Z7783 u108 108),(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,Z3583⟩⟩,⟨⟨⟨Z156,Z3858,Z156,Z156⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5508 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1842,(R Z7062 u74 74),Z1842,Z1842⟩,(R (R Z2847 u23 23) u53 53)⟩,⟨⟨Z441,(R Z4460 u96 96),Z441,Z441⟩,⟨Z1347,Z5661,Z1347,Z1347⟩,⟨(R u57 Z2091 57),(R Z7279 u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u64 Z3090 64)⟩,⟨⟨Z624,Z4839,Z624,Z624⟩,⟨Z1485,Z6715,Z1485,Z1485⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7557 u104 104) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3446⟩,⟨⟨(R u65 Z851 65),(R Z5312 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,(R Z6888 u74 74),Z1735,Z1735⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7825 u104 104) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z942 u20 20) u23 23),Z5353,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1773,Z6919,Z1773,Z1773⟩,Z2658⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4055,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5592 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1931,(R (R Z7156 u74 74) u116 116),Z1931,Z1931⟩,(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨⟨(R Z540 u79 79),Z4644,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1384,(R Z5752 u127 127),Z1384,Z1384⟩,⟨(R (R Z2161 u46 46) u58 58),Z7332,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z693,(R Z4939 u96 96),Z693,Z693⟩,⟨Z1565,(R Z6759 u104 104),Z1565,Z1565⟩,⟨Z2401,Z7675,Z2401,Z2401⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1007 84),Z5421,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1805,Z6976,Z1805,Z1805⟩,(R Z2691 u20 20)⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R Z4263 u96 96),(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R u57 Z1239 57),(R (R Z5616 u96 96) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1987 7),Z7193,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2961 121)⟩,⟨⟨Z557,(R Z4771 u96 96),Z557,Z557⟩,⟨Z1406,(R Z5806 u127 127),Z1406,Z1406⟩,⟨Z2230,(R Z7386 u116 116),Z2230,Z2230⟩,Z3353⟩,⟨⟨Z758,Z5010,Z758,Z758⟩,⟨(R u64 Z1616 64),Z6833,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2454,Z7756,Z2454,Z2454⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3822,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1058 117),(R Z5453 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1827,(R Z7041 u74 74),Z1827,Z1827⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u71 Z368 71),(R Z4419 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5637 u96 96) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2036,Z7242,Z2036,Z2036⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z594 u74 74) u108 108),(R Z4825 u127 127),(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨(R u84 Z1440 84),(R Z6030 u74 74),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2252,Z7509,Z2252,Z2252⟩,Z3413⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5238 u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1700 65),(R Z6869 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),(R (R Z7789 u104 104) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3864,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1118,(R Z5514 u96 96),Z1118,Z1118⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R Z7077 u74 74) u104 104),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,(R (R Z2851 u23 23) u53 53)⟩,⟨⟨Z459,(R (R Z4468 u96 96) u127 127),Z459,Z459⟩,⟨Z1355,Z5685,Z1355,Z1355⟩,⟨(R u121 Z2115 121),(R (R Z7283 u104 104) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R Z646 u79 79),Z4857,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R Z1497 u125 125),Z6730,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2332,Z7599,Z2332,Z2332⟩,Z3455⟩,⟨⟨Z864,Z5325,Z864,Z864⟩,⟨Z1743,(R Z6892 u74 74),Z1743,Z1743⟩,⟨(R Z2610 u116 116),(R (R Z7838 u108 108) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z948 84),Z5363,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1787,Z6925,Z1787,Z1787⟩,(R Z2663 u116 116)⟩,⟨⟨(R Z268 u8 8),Z4076,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R Z1204 u20 20) u23 23),(R (R Z5597 u96 96) u127 127),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨Z1955,(R Z7162 u74 74),Z1955,Z1955⟩,(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨⟨(R Z545 u79 79),(R Z4671 u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1388,(R Z5767 u127 127),Z1388,Z1388⟩,⟨(R Z2187 u74 74),(R Z7339 u108 108),(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R Z703 u74 74),(R Z4953 u96 96),(R Z703 u74 74),(R Z703 u74 74)⟩,⟨(R Z1577 u23 23),Z6766,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2412,Z7699,Z2412,Z2412⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1017 84),Z5429,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1815,Z6995,Z1815,Z1815⟩,(R u117 Z2749 117)⟩,⟨⟨(R u71 Z322 71),Z4291,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1268 121),(R Z5620 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1995 7),Z7204,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z561,Z4788,Z561,Z561⟩,⟨(R Z1415 u20 20),(R Z5816 u127 127),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2235,Z7417,Z2235,Z2235⟩,Z3372⟩,⟨⟨(R Z780 u8 8),(R Z5035 u127 127),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨(R u64 Z1626 64),Z6850,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2463,Z7770,Z2463,Z2463⟩,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,Z5471,Z1077,Z1077⟩,⟨Z1831,(R (R Z7048 u74 74) u104 104),Z1831,Z1831⟩,(R u126 Z2812 126)⟩,⟨⟨(R u1 Z392 1),(R Z4432 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1336,(R Z5645 u96 96),Z1336,Z1336⟩,⟨(R Z2052 u8 8),Z7259,(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R u121 Z3048 121)⟩,⟨⟨Z599,(R Z4829 u96 96),Z599,Z599⟩,⟨Z1464,Z6426,Z1464,Z1464⟩,⟨Z2257,Z7533,Z2257,Z2257⟩,Z3425⟩,⟨⟨(R u1 Z823 1),(R Z5245 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R (R Z6874 u104 104) u108 108),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7808 u104 104) u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3606⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3881,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1124,(R Z5519 u96 96),Z1124,Z1124⟩,⟨(R Z1894 u53 53),(R (R Z7102 u74 74) u104 104),(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2857⟩,⟨⟨Z493,(R Z4510 u127 127),Z493,Z493⟩,⟨Z1364,(R Z5701 u127 127),Z1364,Z1364⟩,⟨(R u121 Z2123 121),Z7307,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3205 126)⟩,⟨⟨Z652,Z4870,Z652,Z652⟩,⟨(R u126 Z1535 126),(R Z6741 u74 74),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2344 u125 125),(R Z7619 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3469⟩,⟨⟨(R Z888 u20 20),(R Z5340 u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1752,(R (R Z6896 u74 74) u104 104),Z1752,Z1752⟩,Z2619,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3727,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,Z5373,Z961,Z961⟩,⟨Z1791,Z6940,Z1791,Z1791⟩,Z2669⟩,⟨⟨Z294,(R Z4119 u127 127),Z294,Z294⟩,⟨(R (R Z1208 u8 8) u20 20),(R (R Z5607 u96 96) u127 127),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R Z1972 u104 104),(R (R Z7166 u74 74) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u57 Z2946 57)⟩,⟨⟨Z549,(R Z4727 u127 127),Z549,Z549⟩,⟨Z1392,(R Z5778 u127 127),Z1392,Z1392⟩,⟨Z2196,(R Z7349 u108 108),Z2196,Z2196⟩,Z3319⟩,⟨⟨(R u7 Z714 7),(R Z4966 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6773,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2427,(R Z7719 u108 108),Z2427,Z2427⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3783,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5434 u96 96),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1819,(R Z7012 u108 108),Z1819,Z1819⟩,(R u117 Z2761 117)⟩,⟨⟨(R u71 Z329 71),(R Z4319 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),(R Z5625 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2018 71),Z7221,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3019 57)⟩,⟨⟨Z565,Z4799,Z565,Z565⟩,⟨(R u84 Z1422 84),(R Z5846 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2240 u108 108),Z7455,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3378⟩,⟨⟨Z795,(R Z5056 u127 127),Z795,Z795⟩,⟨(R u1 Z1672 1),Z6857,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2484,Z7776,Z2484,Z2484⟩,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3839,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1097 u30 30),Z5497,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1835,(R Z7054 u74 74),Z1835,Z1835⟩,Z2825⟩,⟨⟨(R u65 Z428 65),(R Z4447 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1340 u74 74),(R (R Z5652 u96 96) u127 127),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R Z2056 u8 8),(R Z7268 u108 108),(R Z2056 u8 8),(R Z2056 u8 8)⟩,Z3071⟩,⟨⟨Z615,(R Z4835 u96 96),Z615,Z615⟩,⟨Z1474,Z6578,Z1474,Z1474⟩,⟨Z2267,(R Z7552 u104 104),Z2267,Z2267⟩,Z3433⟩,⟨⟨(R u65 Z843 65),Z5275,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1723,(R Z6884 u74 74),Z1723,Z1723⟩,⟨Z2560,(R Z7819 u108 108),Z2560,Z2560⟩,Z3611⟩⟩,⟨⟨⟨Z189,(R Z3999 u96 96),Z189,Z189⟩,⟨(R u71 Z1161 71),(R Z5550 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u117 Z1903 117),(R Z7131 u74 74),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2884⟩,⟨⟨Z515,Z4555,Z515,Z515⟩,⟨Z1372,Z5712,Z1372,Z1372⟩,⟨Z2131,(R Z7316 u108 108),Z2131,Z2131⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨Z663,Z4886,Z663,Z663⟩,⟨(R u126 Z1546 126),(R (R Z6746 u74 74) u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2380 126),Z7636,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3473⟩,⟨⟨(R u84 Z903 84),(R Z5344 u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1760,(R Z6900 u74 74),Z1760,Z1760⟩,Z2632,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29305 ok29305)
