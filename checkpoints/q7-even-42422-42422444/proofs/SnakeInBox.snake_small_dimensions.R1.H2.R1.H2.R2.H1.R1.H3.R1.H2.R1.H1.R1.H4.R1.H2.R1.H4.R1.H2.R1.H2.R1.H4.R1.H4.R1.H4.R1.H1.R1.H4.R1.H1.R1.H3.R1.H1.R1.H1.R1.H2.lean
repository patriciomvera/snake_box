import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s22517 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 900805694897848348) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1466419) (lf 1053958868554301524) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 855765297221861396) (lf 14698569875) (lf 14698569875)) (lf 3375389)) (node (node (lf 106505) (lf 918833288486420532) (lf 106505) (lf 106505)) (node (lf 12953526453) (lf 1130514566271811592) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701911) (lf 7305739406784581795878) (lf 69825498701911) (lf 69825498701911)) (lf 3457383)) (node (node (lf 1286173) (lf 1053942375879884854) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 1130517866820010022) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 1071964470836396100) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 112159515082828)) (node (node (lf 1368229) (lf 8412724209487914467392) (lf 1368229) (lf 1368229)) (node (lf 129206509478091) (lf 7674701293364533772296) (lf 129206509478091) (lf 129206509478091)) (lf 1728691) (lf 123155503644730))) (node (node (node (lf 1409359877) (lf 85770363600924) (lf 1409359877) (lf 1409359877)) (node (lf 31339638464533) (lf 117656200806486) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587159) (lf 855777391849848854) (lf 48934106587159) (lf 48934106587159)) (lf 3391797)) (node (node (lf 14161191059) (lf 1053941277307781172) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 137998641659924) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095056) (lf 8781541985277836836906) (lf 123709958095056) (lf 123709958095056)) (lf 3473785)) (node (node (lf 14966841503) (lf 1116998268757737530) (lf 14966841503) (lf 14966841503)) (node (lf 8412634141899923931268) (lf 1130517867491098672) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 131407411765419) (lf 125353654616164)) (node (node (lf 828759099600830600) (lf 918844282663174216) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1495239061920104460) (lf 666609712812425228) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 7986667575) (lf 1117002668952191048))) (node (node (node (lf 1630343) (lf 954857686519414828) (lf 1630343) (lf 1630343)) (node (lf 34638441930791) (lf 1117015861346893920) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348809) (lf 1071971067906097174) (lf 53332287348809) (lf 53332287348809)) (lf 3547567)) (node (node (lf 117110136316053) (lf 8043645207327418089526) (lf 117110136316053) (lf 117110136316053)) (node (lf 105565935485086) (lf 1130494776270176282) (lf 105565935485086) (lf 105565935485086)) (node (lf 15772475619) (lf 8781505964177399201848) (lf 15772475619) (lf 15772475619)) (lf 1053928084040663068)) (node (node (lf 8338730055520019054755) (lf 123152819290170) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 1130534361507938372) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 69826572574823) (lf 963856092365504540)) (node (node (lf 1351106279510458404) (lf 1035937873914544200) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448519) (lf 738667307118886924) (lf 14027448519) (lf 14027448519)) (lf 2056381) (lf 117657945636950))) (node (node (node (lf 112711552966797) (lf 94566456623148) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974220161190) (lf 128651317084266) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029609626) (lf 8191246166121964421146) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359067)) (node (node (lf 10268868744) (lf 8043744286519220420662) (lf 10268868744) (lf 10268868744)) (node (lf 106115490054320) (lf 138001057775648) (lf 106115490054320) (lf 106115490054320)) (node (lf 15369543845) (lf 7305793463174249873470) (lf 15369543845) (lf 15369543845)) (lf 981884783653765174)) (node (node (lf 99517413499013) (lf 900825487046672448) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101460473106039095304) (lf 666607517547266056) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 679987) (lf 1026919681288339508)) (node (node (lf 12819243183) (lf 112158642667596) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556937) (lf 828739303156154380) (lf 123709085556937) (lf 123709085556937)) (lf 991329) (lf 1117019161626607718)))) (node (node (node (node (lf 1597573) (lf 9150548916650155622428) (lf 1597573) (lf 1597573)) (node (lf 3557187603) (lf 1117009264277127252) (lf 3557187603) (lf 3557187603)) (node (lf 1531272257522515988) (lf 792714904183635988) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3293473)) (node (node (lf 270345) (lf 963869283820683316) (lf 270345) (lf 270345)) (node (lf 16711622837) (lf 1130488178260787212) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195679) (lf 8191210143922015158310) (lf 123710025195679) (lf 123710025195679)) (lf 3457387)) (node (node (lf 18143888187405) (lf 100064014762038) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289283) (lf 1130504672948715562) (lf 117111747289283) (lf 117111747289283)) (node (lf 2040039) (lf 1071965570348023878) (lf 2040039) (lf 2040039)) (lf 1008923973604081750)) (node (node (lf 1515687) (lf 9150593972437638709312) (lf 1515687) (lf 1515687)) (node (lf 129207314800843) (lf 882780299661443080) (lf 129207314800843) (lf 129207314800843)) (lf 2007253) (lf 136349643374650))) (node (node (node (lf 10000343173) (lf 819749697698054188) (lf 10000343173) (lf 10000343173)) (node (lf 1387139475112755220) (lf 1035947769519194202) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 52232641372183) (lf 891813885987192854) (lf 52232641372183) (lf 52232641372183)) (lf 3522869)) (node (node (lf 1220629) (lf 864791188308705334) (lf 1220629) (lf 1220629)) (node (lf 12684992669) (lf 1130534358286712852) (lf 12684992669) (lf 12684992669)) (node (lf 15101296848) (lf 8781478938181588418608) (lf 15101296848) (lf 15101296848)) (lf 3359103)) (node (node (lf 1335331) (lf 954875276826345530) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 1130507972423172152) (lf 1630279) (lf 1630279)) (lf 9224435015574619766954) (lf 128652189499498)) (node (node (lf 1342130966025822242) (lf 9150539933640156676168) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 114912724082829) (lf 6789068428839538032652) (lf 114912724082829) (lf 114912724082829)) (lf 16577781975) (lf 112160387498060))) (node (node (node (lf 13490135177) (lf 963864886713696300) (lf 13490135177) (lf 13490135177)) (node (lf 34638307581975) (lf 1053967664647323748) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 792718200034033690) (lf 66526963769429) (lf 66526963769429)) (lf 3195211)) (node (node (lf 6641530511650192507012) (lf 8633941017687197483062) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35738356228145) (lf 1130507970409906202) (lf 35738356228145) (lf 35738356228145)) (node (lf 15772442787) (lf 882806687940509752) (lf 15772442787) (lf 15772442787)) (lf 819749699509993516)) (node (node (lf 55528894341157) (lf 1053968763756265530) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964805) (lf 1130534361642156102) (lf 48933166964805) (lf 48933166964805)) (lf 131407344877774) (lf 1116978479696379932)) (node (node (lf 97318390292621) (lf 109959619412040) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 7231862344203410636812) (lf 14966972619) (lf 14966972619)) (lf 1810621) (lf 1053962169773539418))) (node (node (node (lf 918828892453707914) (lf 9150404814656219037748) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 66524816023607) (lf 137997836271624) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853205) (lf 96762929217568) (lf 14832853205) (lf 14832853205)) (lf 3539291)) (node (node (lf 101165338624136) (lf 963870384271835190) (lf 101165338624136) (lf 101165338624136)) (node (lf 13624713411) (lf 138002265882656) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 891817185730150462) (lf 61029808136231) (lf 61029808136231)) (lf 100064887177270)) (node (node (lf 1368103) (lf 954868681635692608) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 6789149491433807593480) (lf 14027399365) (lf 14027399365)) (lf 2007267) (lf 1116991673835913268)) (node (node (lf 16040452267) (lf 963886876946251860) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 855760900920426508) (lf 1728595) (lf 1728595)) (lf 794689) (lf 10201579632)))) (node (node (node (node (lf 1204363) (lf 9150593952646429409308) (lf 1204363) (lf 1204363)) (node (lf 12148170915) (lf 9150593984532266614870) (lf 12148170915) (lf 12148170915)) (node (lf 117112149942421) (lf 8781478922788425629716) (lf 117112149942421) (lf 117112149942421)) (lf 3309863)) (node (node (lf 663585) (lf 9150593965840568942644) (lf 663585) (lf 663585)) (node (lf 136902151184537) (lf 1130500272888872972) (lf 136902151184537) (lf 136902151184537)) (node (lf 8265145767599913156766) (lf 882796792335859750) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3391859)) (node (node (lf 846763051944411276) (lf 954868679756480570) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125908377215173) (lf 1130517867088445482) (lf 125908377215173) (lf 125908377215173)) (lf 1876169) (lf 1008926172627337306)) (node (node (lf 1450149) (lf 1035933474928508992) (lf 1450149) (lf 1450149)) (node (lf 8634058124478226456714) (lf 891787498916200456) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 8121147495) (lf 1116998270905679936))) (node (node (node (lf 11074117765) (lf 1053936877918699564) (lf 11074117765) (lf 11074117765)) (node (lf 103916265447573) (lf 1117012562812010586) (lf 103916265447573) (lf 103916265447573)) (node (lf 122060220809414) (lf 999903577189629974) (lf 122060220809414) (lf 122060220809414)) (lf 3277113)) (node (node (lf 99516071190675) (lf 1026920777309962294) (lf 99516071190675) (lf 99516071190675)) (node (lf 69823350956091) (lf 138000520839190) (lf 69823350956091) (lf 69823350956091)) (node (lf 6778806339) (lf 8781505959779352690736) (lf 6778806339) (lf 6778806339)) (lf 10201686074)) (node (node (lf 3422871587) (lf 981902372551442490) (lf 3422871587) (lf 3422871587)) (node (lf 118211393167559) (lf 1130534360702631992) (lf 118211393167559) (lf 118211393167559)) (lf 15906726061) (lf 136348770959472)) (node (node (lf 1053937981860438154) (lf 1008916275210747976) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912724033677) (lf 76967961608204) (lf 114912724033677) (lf 114912724033677)) (lf 2039929) (lf 1035944472729141332))) (node (node (node (lf 1400971) (lf 1026915280557473836) (lf 1400971) (lf 1400971)) (node (lf 135802505339063) (lf 1117018060370149476) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232909840411) (lf 8191102050933888303130) (lf 52232909840411) (lf 52232909840411)) (lf 3457357)) (node (node (lf 7822230220957683957892) (lf 900819988549009462) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953509409) (lf 1130525562596212762) (lf 35737953509409) (lf 35737953509409)) (node (lf 195719848542244) (lf 8191246182614638837816) (lf 195719848542244) (lf 195719848542244)) (lf 1116987274916986924)) (node (node (lf 15369281699) (lf 136347495825466) (lf 15369281699) (lf 15369281699)) (node (lf 48933166964745) (lf 1130534361910591562) (lf 48933166964745) (lf 48933166964745)) (lf 1076488969238724782) (lf 963864888458526764)) (node (node (lf 6936768500368374268044) (lf 8043744298613848326220) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845519) (lf 7231889365801174908940) (lf 16040845519) (lf 16040845519)) (lf 8523604031) (lf 123155503775840))) (node (node (node (lf 1695883) (lf 8265006135112823734324) (lf 1695883) (lf 1695883)) (node (lf 106115288719541) (lf 1130494775062216712) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305037) (lf 891817184522125344) (lf 15101305037) (lf 15101305037)) (lf 3375461)) (node (node (lf 1270046982634954770) (lf 9150593966940080570422) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 14161600707) (lf 138004682096672) (lf 14161600707) (lf 14161600707)) (node (lf 15504007367) (lf 1071961172301512766) (lf 15504007367) (lf 15504007367)) (lf 119856096297018)) (node (node (lf 11745419427) (lf 963875881829974080) (lf 11745419427) (lf 11745419427)) (node (lf 1663051) (lf 747672310840082440) (lf 1663051) (lf 1663051)) (lf 2023651) (lf 963870386016665654)) (node (node (lf 1450033) (lf 1008922873220038740) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 6051225691885624573972) (lf 14430150867) (lf 14430150867)) (lf 3318163) (lf 819740902544556060)))) (node (node (node (node (lf 1597587) (lf 1035913683719208988) (lf 1597587) (lf 1597587)) (node (lf 819754100241744018) (lf 9150621006130030886998) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1098995421161226388) (lf 765696601867108374) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3309867)) (node (node (lf 1812111379) (lf 8634112153373526245428) (lf 1812111379) (lf 1812111379)) (node (lf 1414164371814629402) (lf 1130517865075179532) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1004422578034032798) (lf 7010591503803715354666) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3252619)) (node (node (lf 8117414155484147122316) (lf 1026926274868150330) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907840311429) (lf 1130507971886301232) (lf 125907840311429) (lf 125907840311429)) (lf 61030076604459) (lf 119856096591962)) (node (node (lf 12416589961) (lf 1053947874377547840) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921925) (lf 8191291192222633558024) (lf 44535388921925) (lf 44535388921925)) (lf 8523800663) (lf 963880281621315656))) (node (node (node (lf 13221798021) (lf 864785694911365164) (lf 13221798021) (lf 13221798021)) (node (lf 9002839869819446395028) (lf 1035951067114553440) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951430) (lf 1071964470836232214) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3473723)) (node (node (lf 99516339658901) (lf 1116992771199549494) (lf 99516339658901) (lf 99516339658901)) (node (lf 106115691372719) (lf 138003608223766) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504023779) (lf 7305766438277950718008) (lf 15504023779) (lf 15504023779)) (lf 136349643530360)) (node (node (lf 11476983971) (lf 1008926169741606970) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 1130525565012131902) (lf 127008023109831) (lf 127008023109831)) (lf 1067481769849749676) (lf 136348771008632)) (node (node (lf 26941055131685) (lf 9150611991234194735176) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 6789095450437302304780) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2056427) (lf 981902376712224854))) (node (node (node (lf 42334217805837) (lf 1035922480751755308) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925158) (lf 1117019159479058534) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066955) (lf 8191120065332397817882) (lf 122610245066955) (lf 122610245066955)) (lf 3473749)) (node (node (lf 1252047979033059346) (lf 918834387058524214) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 869299194305118384) (lf 138000118136864) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789637) (lf 8781587028970692018232) (lf 15369789637) (lf 15369789637)) (lf 100064886734902)) (node (node (lf 15369347237) (lf 8043681241621995257920) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852041) (lf 5460866824533992112136) (lf 48933703852041) (lf 48933703852041)) (lf 974931) (lf 819754098428919860)) (node (node (lf 8707709974640019669132) (lf 9150611993433217990732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 7231952416195958210572) (lf 62128917192781) (lf 62128917192781)) (lf 1040497) (lf 125354527031396))) (node (node (node (lf 1433759) (lf 864790092957876276) (lf 1433759) (lf 1433759)) (node (lf 136902151184567) (lf 1103483072902791176) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832738461) (lf 792723700276658212) (lf 14832738461) (lf 14832738461)) (lf 3539301)) (node (node (lf 711654513434574986) (lf 1026920779055136822) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1613893) (lf 1130496976098770982) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 8781541999571487998020) (lf 16577781959) (lf 16577781959)) (lf 1116998270033264704)) (node (node (lf 8486322024707295297670) (lf 8634058116775067467840) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1486237360156401730) (lf 828737104132898824) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 2056403) (lf 1116992773347541046)) (node (node (lf 106114751783085) (lf 8634112170965712289876) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698602707) (lf 8781343814799604269076) (lf 14698602707) (lf 14698602707)) (lf 3277079) (lf 8265006121918684200988))))) (node (node (node (node (node (lf 1138821) (lf 900805695837372444) (lf 1138821) (lf 1138821)) (node (lf 3691421747) (lf 1053958869493825620) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 1071938082556870676) (lf 1744981) (lf 1744981)) (lf 3440925)) (node (node (lf 270349) (lf 954862084565925940) (lf 270349) (lf 270349)) (node (lf 106115288703129) (lf 1130517864806744072) (lf 106115288703129) (lf 106115288703129)) (node (lf 69825364451415) (lf 7674674288259443916838) (lf 69825364451415) (lf 69825364451415)) (lf 3359083)) (node (node (lf 18143888236565) (lf 9150639002936354357302) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530236715013) (lf 1130525563401519142) (lf 55530236715013) (lf 55530236715013)) (node (lf 16711999717) (lf 936857580050448454) (lf 16711999717) (lf 16711999717)) (lf 1117004867103031372)) (node (node (lf 12416589991) (lf 8486511185782886891584) (lf 12416589991) (lf 12416589991)) (node (lf 129206375243971) (lf 855758701897170952) (lf 129206375243971) (lf 129206375243971)) (lf 9224480056518695862450) (lf 125354526933050))) (node (node (node (lf 2483101701) (lf 1116978477951549468) (lf 2483101701) (lf 2483101701)) (node (lf 1387139475112869924) (lf 1117010363788755030) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 52232775721031) (lf 828759092217905174) (lf 52232775721031) (lf 52232775721031)) (lf 3424565)) (node (node (lf 12013756563) (lf 1116991671688364084) (lf 12013756563) (lf 12013756563)) (node (lf 12953559197) (lf 1130500273425743892) (lf 12953559197) (lf 12953559197)) (node (lf 15101313244) (lf 7305739412282139934768) (lf 15101313244) (lf 15101313244)) (lf 3187075)) (node (node (lf 4362346525) (lf 105561572507706) (lf 4362346525) (lf 4362346525)) (node (lf 8412670170696942895236) (lf 138000521166896) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9224444023324234498250) (lf 1117018061242564708)) (node (node (lf 1400875) (lf 9150503904843137646664) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 6051198665889813790732) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16712130791) (lf 109961364357192))) (node (node (node (lf 1122313) (lf 9150539918246993887276) (lf 1122313) (lf 1122313)) (node (lf 34638441930775) (lf 8634112179761805312100) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769431) (lf 130849266401302) (lf 66526963769431) (lf 66526963769431)) (lf 3408201)) (node (node (lf 117108525670533) (lf 8265006136212335362102) (lf 117108525670533) (lf 117108525670533)) (node (lf 864796144030826654) (lf 1130496975293464602) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007363) (lf 7305793459875714990136) (lf 15504007363) (lf 15504007363)) (lf 85771236016156)) (node (node (lf 1351717) (lf 1117015860944044090) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 1130514570432561222) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 69826438324327) (lf 1026906487148806172)) (node (node (lf 1351106279510458380) (lf 1053952271484534856) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966989007) (lf 765688905285763084) (lf 14966989007) (lf 14966989007)) (lf 2007229) (lf 1117010365533585494))) (node (node (node (lf 774704907278172292) (lf 1116987274044571692) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1515577) (lf 1117021358905032810) (lf 1515577) (lf 1515577)) (node (lf 9224362949183415074970) (lf 999883785980543002) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391835)) (node (node (lf 12349284500) (lf 8486466144289054965814) (lf 12349284500) (lf 12349284500)) (node (lf 5033730115) (lf 138001460477984) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 7674728344649111994430) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1008906381418037302)) (node (node (lf 125906229502117) (lf 7822338327135587500096) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101460473106039078920) (lf 891787497707847688) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1666396739890462770) (lf 1035926880543096884)) (node (node (lf 16040468655) (lf 1117004866230616140) (lf 16040468655) (lf 16040468655)) (node (lf 114912791199944) (lf 8781478918390379118604) (lf 114912791199944) (lf 114912791199944)) (lf 991297) (lf 126454038773862)))) (node (node (node (node (lf 1204359) (lf 963856090620674076) (lf 1204359) (lf 1204359)) (node (lf 3959873587) (lf 981902374027870294) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 7231952420594004721684) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211559)) (node (node (lf 401417) (lf 963869284760207412) (lf 401417) (lf 401417)) (node (lf 136901614280857) (lf 137998104789004) (lf 136901614280857) (lf 136901614280857)) (node (lf 123710025162959) (lf 8781505954281794551846) (lf 123710025162959) (lf 123710025162959)) (lf 3285391)) (node (node (lf 1279039888305635348) (lf 1116992771602710582) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907840311491) (lf 1130507971483648042) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892553) (lf 999913472794493008) (lf 1892553) (lf 1892553)) (lf 1053959969877868630)) (node (node (lf 1368201) (lf 1008911878103760960) (lf 1368201) (lf 1368201)) (node (lf 129207314768067) (lf 8191237149027105013768) (lf 129207314768067) (lf 129207314768067)) (lf 2007221) (lf 10201579578))) (node (node (node (lf 11074084997) (lf 9150404810258172526636) (lf 11074084997) (lf 11074084997)) (node (lf 103915996995749) (lf 1053962168028708954) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038939215151174) (lf 936849882931986454) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3424567)) (node (node (lf 46732801187861) (lf 900819985864540214) (lf 46732801187861) (lf 46732801187861)) (node (lf 864795044384964764) (lf 137999044263958) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1859683) (lf 7231979457584931782704) (lf 1859683) (lf 1859683)) (lf 3383707)) (node (node (lf 2617548835) (lf 1053954470104891450) (lf 2617548835) (lf 2617548835)) (node (lf 47833655337027) (lf 1130517868027969592) (lf 47833655337027) (lf 47833655337027)) (lf 9224444022773874507946) (lf 1117021359777448042)) (node (node (lf 1342130966965346338) (lf 954873080621727816) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 112713566560397) (lf 7010429357724455305228) (lf 112713566560397) (lf 112713566560397)) (lf 16577781943) (lf 963886878691082324))) (node (node (node (lf 900803497552822404) (lf 8634058105779951190060) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 93696104730989123407855654) (lf 1053967665586847844) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426865737) (lf 828746997589868570) (lf 66526426865737) (lf 66526426865737)) (lf 3244363)) (node (node (lf 7822122132367603810436) (lf 864791191529979958) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35738356228129) (lf 1130512368456482842) (lf 35738356228129) (lf 35738356228129)) (node (lf 8634112179769926238370) (lf 8781532985775163473976) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1035922481624170540)) (node (node (lf 55528894275589) (lf 126452293746746) (lf 55528894275589) (lf 55528894275589)) (node (lf 40136939708425) (lf 1130517869235929162) (lf 40136939708425) (lf 40136939708425)) (lf 131407344877742) (lf 85772108546076)) (node (node (lf 130303739125901) (lf 1117002667207360584) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 738667310608580620) (lf 16040714443) (lf 16040714443)) (lf 1126034063100707004) (lf 1117012564556841050))) (node (node (node (lf 7527046286980775231620) (lf 819754096684089396) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 66524816023605) (lf 1130488177992351752) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832853197) (lf 891813885987192864) (lf 14832853197) (lf 14832853197)) (lf 3318163)) (node (node (lf 1269787) (lf 8634058111277509328950) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 138002668584992) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219142) (lf 8781541996272953114686) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 1116992772475125814)) (node (node (lf 161631833481250) (lf 9150539929242110165056) (lf 161631833481250) (lf 161631833481250)) (node (lf 114912455598217) (lf 7231871349203642138632) (lf 114912455598217) (lf 114912455598217)) (lf 2007251) (lf 98966248079412)) (node (node (lf 12819226791) (lf 9150566961834990714964) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 8781505939988143390732) (lf 5839167571) (lf 5839167571)) (lf 3195139) (lf 136349643423864)))) (node (node (node (node (lf 1335435) (lf 1008892086894460956) (lf 1335435) (lf 1335435)) (node (lf 12148170899) (lf 1008923972731666518) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 882786896731209748) (lf 121510330671253) (lf 121510330671253)) (lf 3195179)) (node (node (lf 663601) (lf 1008905281033994292) (lf 663601) (lf 663601)) (node (lf 16711622809) (lf 1130507969470382092) (lf 16711622809) (lf 16711622809)) (node (lf 1008928926708973726) (lf 891803991590617126) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3473779)) (node (node (lf 990878240020267148) (lf 963875879145439290) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111478853765) (lf 1130525563669954602) (lf 117111478853765) (lf 117111478853765)) (lf 2040009) (lf 1053962168901124186)) (node (node (lf 12416491657) (lf 1035933475868033088) (lf 12416491657) (lf 12416491657)) (node (lf 8634058123378647646346) (lf 8191246156226359771144) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8121147479) (lf 105563317846080))) (node (node (node (lf 13221601413) (lf 94566456180780) (lf 13221601413) (lf 13221601413)) (node (lf 103915996881045) (lf 1026943867859796064) (lf 103915996881045) (lf 103915996881045)) (node (lf 135254830145746) (lf 1071961172301299734) (lf 135254830145746) (lf 135254830145746)) (lf 3359035)) (node (node (lf 117108257235091) (lf 1035927976698921014) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823350956087) (lf 138001460477974) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181492323) (lf 7305793455477668479024) (lf 7181492323) (lf 7181492323)) (lf 125354527252580)) (node (node (lf 11476967587) (lf 1008923970718318650) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 1130512370872401982) (lf 127008023060679) (lf 127008023060679)) (lf 15906676941) (lf 9060728944)) (node (node (lf 1053936882281627786) (lf 9150593976835685220424) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306155323533) (lf 765688905285681164) (lf 130306155323533) (lf 130306155323533)) (lf 8120901689) (lf 116558434009172))) (node (node (node (lf 1663115) (lf 8634112148975479734316) (lf 1663115) (lf 1663115)) (node (lf 105015642841255) (lf 1053968764158951526) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224275530) (lf 6494019610548032061466) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3375445)) (node (node (lf 7822230220957885309060) (lf 900819989488533558) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115691421881) (lf 1130534358689366042) (lf 106115691421881) (lf 106115691421881)) (node (lf 1603336999258325028) (lf 8781541992974418231352) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 94567329153068)) (node (node (lf 99517413499043) (lf 8456634426) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933703852101) (lf 1130525566220091472) (lf 48933703852101) (lf 48933703852101)) (lf 7584210993) (lf 1026915283241828396)) (node (node (lf 8707709976289488486564) (lf 9150548943038434689100) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 7674611223571009454092) (lf 1712209) (lf 1712209)) (lf 69826438225983) (lf 1117015863091724384))) (node (node (node (lf 1302663) (lf 8633941016587685855284) (lf 1302663) (lf 1302663)) (node (lf 12416639157) (lf 1130496974085505032) (lf 12416639157) (lf 12416639157)) (node (lf 15101304989) (lf 104459510726688) (lf 15101304989) (lf 15101304989)) (lf 3391845)) (node (node (lf 1270064574820999186) (lf 1008906380545622070) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 15235342531) (lf 1130496975964553252) (lf 15235342531) (lf 15235342531)) (node (lf 15504007335) (lf 7674737355146901635140) (lf 15504007335) (lf 15504007335)) (lf 9329049658)) (node (node (lf 12282290339) (lf 8265123235300205346880) (lf 12282290339) (lf 12282290339)) (node (lf 50032947060803) (lf 7231952413996934955016) (lf 50032947060803) (lf 50032947060803)) (lf 2023635) (lf 1008906382290452534)) (node (node (lf 4362477613) (lf 1026937270790029396) (lf 4362477613) (lf 4362477613)) (node (lf 14698586323) (lf 6272586620770541846548) (lf 14698586323) (lf 14698586323)) (lf 3178773) (lf 864776894657544220)))) (node (node (node (node (lf 1597603) (lf 1053928082228723740) (lf 1597603) (lf 1597603)) (node (lf 1482805) (lf 1035945570495938646) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 999883785980035094) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3457325)) (node (node (lf 1812127763) (lf 1035926877858742324) (lf 1812127763) (lf 1812127763)) (node (lf 1414164371814563866) (lf 1130525561656688652) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690018337) (lf 7231952432688632627242) (lf 53332690018337) (lf 53332690018337)) (lf 3375481)) (node (node (lf 990895282651824268) (lf 1035933474257109050) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 125908377182341) (lf 1130511270421233712) (lf 125908377182341) (lf 125908377182341)) (lf 1630363545429098538) (lf 123154631360608)) (node (node (lf 1515697) (lf 1116998268758130752) (lf 1515697) (lf 1515697)) (node (lf 44535388921869) (lf 999873890375893000) (lf 44535388921869) (lf 44535388921869)) (lf 8523800631) (lf 1008916277895102536))) (node (node (node (lf 7231862348606289805445) (lf 900814490990870572) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 9002857884217955877012) (lf 1035951068054077536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 108857557303318) (lf 53332287348821) (lf 53332287348821)) (lf 3506491)) (node (node (lf 117108525703317) (lf 100064014319670) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115691372703) (lf 138004682096662) (lf 106115691372703) (lf 106115691372703)) (node (lf 15772459235) (lf 7674701319752812838968) (lf 15772459235) (lf 15772459235)) (lf 10201653374)) (node (node (lf 15235080355) (lf 1035947767908483130) (lf 15235080355) (lf 15235080355)) (node (lf 7896134315035445444742) (lf 1130534361105285182) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1957999) (lf 774704908015599644)) (node (node (lf 26941055131661) (lf 1026930674659786824) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 7010456379322219577356) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056411) (lf 1008923974476496982))) (node (node (node (lf 95118293049477) (lf 1053936878321745964) (lf 95118293049477) (lf 95118293049477)) (node (lf 1107989974287311026) (lf 126452293828710) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 122610245066907) (lf 8781415875692177211418) (lf 122610245066907) (lf 122610245066907)) (lf 3490133)) (node (node (lf 152837888065559) (lf 918834387998048310) (lf 152837888065559) (lf 152837888065559)) (node (lf 106115624304824) (lf 134701985955872) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369789605) (lf 999900278654959672) (lf 15369789605) (lf 15369789605)) (lf 918834388870463542)) (node (node (lf 12148056197) (lf 8265042170506912530496) (lf 12148056197) (lf 12148056197)) (node (lf 12101460473106039095364) (lf 630578720528236552) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 974899) (lf 864790094702706740)) (node (node (lf 8707709976289488437388) (lf 1035940071998275660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192777) (lf 7305739392490930634764) (lf 62128917192777) (lf 62128917192777)) (lf 1040481) (lf 1117018062114979940))) (node (node (node (lf 1695903) (lf 900818889037381684) (lf 1695903) (lf 1695903)) (node (lf 12416639129) (lf 1130504670667014152) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 7674674287159932289060) (lf 1826911) (lf 1826911)) (lf 3359079)) (node (node (lf 981871590655615114) (lf 8634112154473037873206) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 55530236715075) (lf 1130500274633703462) (lf 55530236715075) (lf 55530236715075)) (node (lf 15503777959) (lf 936856480538820676) (lf 15503777959) (lf 15503777959)) (lf 105562176995392)) (node (node (lf 11879637157) (lf 981890279399964736) (lf 11879637157) (lf 11879637157)) (node (lf 1486246156249423938) (lf 8781478916191355863048) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 2056371) (lf 100065759707190)) (node (node (lf 12953460911) (lf 1035944470044786772) (lf 12953460911) (lf 12953460911)) (node (lf 14430134467) (lf 738671705165398036) (lf 14430134467) (lf 14430134467)) (lf 3293463) (lf 864776897878818844))))) (node (node (node (node (node (lf 1204357) (lf 8634040082585348653084) (lf 1204357) (lf 1204357)) (node (lf 3959857203) (lf 1117009263874408532) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 6789167512429386874900) (lf 48933972254741) (lf 48933972254741)) (lf 3490077)) (node (node (lf 401421) (lf 9150539922645040398388) (lf 401421) (lf 401421)) (node (lf 136902151184565) (lf 1130525561388253192) (lf 136902151184565) (lf 136902151184565)) (node (lf 123710025195735) (lf 828753596807315494) (lf 123710025195735) (lf 123710025195735)) (lf 3391851)) (node (node (lf 18143888236557) (lf 1053942376819408950) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 1130534359494672422) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023753) (lf 8191291226307494019142) (lf 15504023753) (lf 15504023753)) (lf 116557561593940)) (node (node (lf 11879637129) (lf 8634085138372831739968) (lf 11879637129) (lf 11879637129)) (node (lf 129207314784459) (lf 7305793433487435923464) (lf 129207314784459) (lf 129207314784459)) (lf 2040053) (lf 128653061865530))) (node (node (node (lf 2483200005) (lf 819749694074175532) (lf 2483200005) (lf 2483200005)) (node (lf 1387139475112869908) (lf 1008926170815397978) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232775720983) (lf 855780690384781334) (lf 52232775720983) (lf 52232775720983)) (lf 3473717)) (node (node (lf 14161240211) (lf 98964503134260) (lf 14161240211) (lf 14161240211)) (node (lf 12685058221) (lf 1130507970007253012) (lf 12685058221) (lf 12685058221)) (node (lf 123709958095056) (lf 7674674293757002055728) (lf 123709958095056) (lf 123709958095056)) (lf 3219847)) (node (node (lf 53330676293661) (lf 1035937872303685690) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172895966150788) (lf 1130525564072607792) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9224444023324234498218) (lf 125353654730852)) (node (node (lf 58827831877675) (lf 918844283602698312) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920055308) (lf 6272559594774731063308) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 16712130775) (lf 954875281389813836))) (node (node (node (lf 10268778629) (lf 963864885774172204) (lf 10268778629) (lf 10268778629)) (node (lf 31339772698647) (lf 1035953266137808996) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882121) (lf 738675003700281370) (lf 66526426882121) (lf 66526426882121)) (lf 3457353)) (node (node (lf 117110136348821) (lf 8412580088802280210486) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015575691422) (lf 1130500273828397082) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504007331) (lf 7453367412465659838520) (lf 15504007331) (lf 15504007331)) (lf 1116978478823964700)) (node (node (lf 29140078338083) (lf 123153758814266) (lf 29140078338083) (lf 29140078338083)) (node (lf 1646665) (lf 1130517868967493702) (lf 1646665) (lf 1646665)) (lf 131407411994831) (lf 1035913686403563548)) (node (node (lf 1351104630041640972) (lf 1053952272424058952) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040730831) (lf 828739301008474124) (lf 16040730831) (lf 16040730831)) (lf 1941725) (lf 117657945751638))) (node (node (node (lf 918820095354028164) (lf 8633895980591412068404) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 35737953558581) (lf 136347898544240) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956382669815962) (lf 828753594659684384) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3440987)) (node (node (lf 101165338624136) (lf 963870383332311094) (lf 101165338624136) (lf 101165338624136)) (node (lf 5033746499) (lf 138001863180320) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 882809986475393086) (lf 1892455) (lf 1892455)) (lf 1026920779927552054)) (node (node (lf 125905692565637) (lf 8043735284817523802176) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512069) (lf 74772696449032) (lf 13490512069) (lf 13490512069)) (lf 2023669) (lf 1053941279052611636)) (node (node (lf 11745452199) (lf 963886876006727764) (lf 11745452199) (lf 11745452199)) (node (lf 123159329751240) (lf 7231979437793722482700) (lf 123159329751240) (lf 123159329751240)) (lf 925793) (lf 128653062029418)))) (node (node (node (node (lf 1335431) (lf 981870489130188828) (lf 1335431) (lf 1335431)) (node (lf 3959840787) (lf 9150566962934502342742) (lf 3959840787) (lf 3959840787)) (node (lf 1531272257522401300) (lf 7674674278363839266836) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3227943)) (node (node (lf 663561) (lf 981883682330198068) (lf 663561) (lf 663561)) (node (lf 12953526425) (lf 1130494775330652172) (lf 12953526425) (lf 12953526425)) (node (lf 123710025162911) (lf 7305793449980110340134) (lf 123710025162911) (lf 123710025162911)) (lf 3482023)) (node (node (lf 1279038238836817932) (lf 900825483422728250) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377182403) (lf 1130512369530224682) (lf 125908377182403) (lf 125908377182403)) (node (lf 16711983305) (lf 1071971067906162768) (lf 16711983305) (lf 16711983305)) (lf 1117010364661170262)) (node (node (lf 12416589989) (lf 1026926275673751616) (lf 12416589989) (lf 12416589989)) (node (lf 8043708269824413548682) (lf 8781532959386884407304) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023543) (lf 954868684320047168))) (node (node (node (lf 13221568645) (lf 819749698637578284) (lf 13221568645) (lf 13221568645)) (node (lf 103915996995733) (lf 1117012562409291866) (lf 103915996995733) (lf 103915996995733)) (node (lf 103367511432038939215151126) (lf 1071957873766367254) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178809)) (node (node (lf 10182836931262867980292) (lf 954863182198292534) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564735) (lf 16844587030) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 7305766433879904206896) (lf 6913040483) (lf 6913040483)) (lf 94568201674796)) (node (node (lf 2885984291) (lf 1053958868151468090) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 138001058037816) (lf 56630687899719) (lf 56630687899719)) (lf 15906726117) (lf 128652189614186)) (node (node (lf 129204227498147) (lf 963880278936961096) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510062301381) (lf 8781316788803793485836) (lf 121510062301381) (lf 121510062301381)) (lf 16577650871) (lf 1008922874964869204))) (node (node (node (lf 1155211) (lf 1008900882047959084) (lf 1155211) (lf 1155211)) (node (lf 105015777091763) (lf 1117018059967430756) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769417) (lf 738675007189975066) (lf 66526963769417) (lf 66526963769417)) (lf 3260747)) (node (node (lf 7822230220957885309074) (lf 9150449851752004452406) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35738356162593) (lf 1130514567479771162) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 7674737348549831868472) (lf 1876069) (lf 1876069)) (lf 1053936880133685292)) (node (node (lf 11611185315) (lf 128650377510970) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852103) (lf 138002265997386) (lf 48933703852103) (lf 48933703852103)) (lf 131407344681134) (lf 810742501127651372)) (node (node (lf 97318390243469) (lf 954875278705459276) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 6789167508031340363788) (lf 14966972615) (lf 14966972615)) (lf 8523800671) (lf 119856969007194))) (node (node (node (lf 1302667) (lf 1053941275965210676) (lf 1302667) (lf 1302667)) (node (lf 1405158271937331252) (lf 134699301470216) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 14832853149) (lf 101160975794208) (lf 14832853149) (lf 14832853149)) (lf 3514795)) (node (node (lf 50031738724379) (lf 981884782781349942) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 16845045792) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219110) (lf 909831584239665214) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 100064887291958)) (node (node (lf 161635054706722) (lf 954868682575216704) (lf 161635054706722) (lf 161635054706722)) (node (lf 13490495625) (lf 7305658325498614562824) (lf 13490495625) (lf 13490495625)) (lf 2007219) (lf 864791194214334518)) (node (node (lf 16040452263) (lf 1008922872280514644) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 8781532961585907662860) (lf 6107603027) (lf 6107603027)) (lf 3260675) (lf 774704901707366428)))) (node (node (node (node (lf 1597579) (lf 1026906484464451612) (lf 1597579) (lf 1597579)) (node (lf 12282388643) (lf 1026938370301657174) (lf 12282388643) (lf 12282388643)) (node (lf 1098999269653364932) (lf 891794095985967124) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3244331)) (node (node (lf 1204243) (lf 1026919678603984948) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 1130512367516958732) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926708908190) (lf 936839987864404006) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3506547)) (node (node (lf 990895282651873428) (lf 981890277923356730) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125908377247941) (lf 1130534359763107882) (lf 125908377247941) (lf 125908377247941)) (lf 136354878750920) (lf 119856096477274)) (node (node (lf 1515685) (lf 1053947873438023744) (lf 1515685) (lf 1515685)) (node (lf 8634058124478159274122) (lf 8781541966586139164680) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8121147447) (lf 918844285347528776))) (node (node (node (lf 11074183301) (lf 8633941012189639344172) (lf 11074183301) (lf 11074183301)) (node (lf 9002857885867424759972) (lf 9150612004428334268512) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135254360342726) (lf 891820483057057814) (lf 135254360342726) (lf 135254360342726)) (lf 3391803)) (node (node (lf 117108525670547) (lf 1053942375476838454) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823216705591) (lf 138002265882646) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913024067) (lf 882802289893998640) (lf 6913024067) (lf 6913024067)) (lf 128653062135914)) (node (node (lf 12013838499) (lf 117655261069370) (lf 12013838499) (lf 12013838499)) (node (lf 118211393151171) (lf 1130514569895690302) (lf 118211393151171) (lf 118211393151171)) (lf 15906676909) (lf 9329164400)) (node (node (lf 1053937981793255562) (lf 1008916276150272072) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121509793800333) (lf 6051225687487578062860) (lf 121509793800333) (lf 121509793800333)) (lf 1693419988264353848) (lf 1117009266021957716))) (node (node (node (lf 1155085) (lf 1035922479812231212) (lf 1155085) (lf 1155085)) (node (lf 135802505322663) (lf 9150639029324633423974) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224275482) (lf 6789167515727921758234) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391829)) (node (node (lf 47832446984211) (lf 7822338321638029361206) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115691421873) (lf 137999715434528) (lf 106115691421873) (lf 106115691421873)) (node (lf 1603336999258325028) (lf 7674755362948341383224) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 98965375549492)) (node (node (lf 12148121765) (lf 136347898544186) (lf 12148121765) (lf 12148121765)) (node (lf 44535120437257) (lf 1130534362313244752) (lf 44535120437257) (lf 44535120437257)) (lf 62129856716849) (lf 94568201453612)) (node (node (lf 8707655931444491223180) (lf 9150593979034708475980) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 765688908372852748) (lf 53331750395977) (lf 53331750395977)) (lf 14093884494345342271550) (lf 123155503890528))) (node (node (node (lf 1433735) (lf 864790092018352180) (lf 1433735) (lf 1433735)) (node (lf 12953526455) (lf 1103478674856214536) (lf 12953526455) (lf 12953526455)) (node (lf 14832804045) (lf 1071965570347876384) (lf 14832804045) (lf 14832804045)) (lf 3457381)) (node (node (lf 120407194837147) (lf 1026920778115612726) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161633475) (lf 1130500274499485732) (lf 14161633475) (lf 14161633475)) (node (lf 16040911047) (lf 891820484265033796) (lf 16040911047) (lf 16040911047)) (lf 136348770959418)) (node (node (lf 12282355879) (lf 8412697187890150195264) (lf 12282355879) (lf 12282355879)) (node (lf 58829979623499) (lf 7305739390291907379208) (lf 58829979623499) (lf 58829979623499)) (lf 2023603) (lf 1026920780799967286)) (node (node (lf 62126769446957) (lf 9150611997831264501844) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916739) (lf 6493947549655459119124) (lf 14295916739) (lf 14295916739)) (lf 3162391) (lf 85770363158556)))) (node (node (node (node (lf 7158066364012550996100) (lf 1053928083168247836) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339638579237) (lf 1053959969005453398) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653250196) (lf 96760244731926) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3522861)) (node (node (lf 10403094675) (lf 1035926878798266420) (lf 10403094675) (lf 10403094675)) (node (lf 1414162721943142426) (lf 1130534357749841932) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332689952801) (lf 855777393594843178) (lf 53332689952801) (lf 53332689952801)) (lf 3408249)) (node (node (lf 12819095707) (lf 1053947873035026490) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167502018) (lf 1130512369932877872) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1630361895557480490) (lf 1117015862219309152)) (node (node (lf 1450121) (lf 105561572900928) (lf 1450121) (lf 1450121)) (node (lf 42336231399437) (lf 1071931485487562760) (lf 42336231399437) (lf 42336231399437)) (lf 7986798679) (lf 1026930676404617288))) (node (node (node (lf 1122439) (lf 9150485875051465343020) (lf 1122439) (lf 1122439)) (node (lf 9002857885867424645268) (lf 1117015860944175200) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106603593) (lf 1071965570347876374) (lf 48934106603593) (lf 48934106603593)) (lf 3522875)) (node (node (lf 99516071190661) (lf 7379562420672666271798) (lf 99516071190661) (lf 99516071190661)) (node (lf 105565935550638) (lf 137999044313114) (lf 105565935550638) (lf 105565935550638)) (node (lf 15369789635) (lf 855785090176237624) (lf 15369789635) (lf 15369789635)) (lf 10201686142)) (node (node (lf 12013887651) (lf 1053962166686400570) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 1130514570298343492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129856929895) (lf 864776900563173404)) (node (node (lf 24741897609229) (lf 8634112164368642523208) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 7231817308207136849932) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056429) (lf 1035945572240769110))) (node (node (node (lf 112710479093893) (lf 1053936879261270060) (lf 112710479093893) (lf 112710479093893)) (node (lf 1107986675685277862) (lf 1117019159881777254) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956933029675210) (lf 828746999737548826) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3539285)) (node (node (lf 1252047979033059346) (lf 954863184077553718) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 106115624304816) (lf 138000520839200) (lf 106115624304816) (lf 106115624304816)) (node (lf 15906676933) (lf 1071957873766629432) (lf 15906676933) (lf 15906676933)) (lf 954863185889493046)) (node (node (lf 15369412773) (lf 900825486107148352) (lf 15369412773) (lf 15369412773)) (node (lf 12101424440460528091144) (lf 6789068426640514777096) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 811091) (lf 900818891721736244)) (node (node (lf 11879702699) (lf 1035940072937799756) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 7453313345080875483148) (lf 123709085573325) (lf 123709085573325)) (lf 1040449) (lf 125354527146084))) (node (node (node (lf 1695919) (lf 900818889976905780) (lf 1695919) (lf 1695919)) (node (lf 16711622839) (lf 1130507969201946632) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034775) (lf 7010528451209908797478) (lf 53332690034775) (lf 53332690034775)) (lf 3408231)) (node (node (lf 981870491076804746) (lf 1035927977370370102) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 46734412161093) (lf 1130507971215212582) (lf 46734412161093) (lf 46734412161093)) (node (lf 127008828350631) (lf 8191291225207982391364) (lf 127008828350631) (lf 127008828350631)) (lf 105562445430848)) (node (node (lf 12416508069) (lf 9150566950839874437184) (lf 12416508069) (lf 12416508069)) (node (lf 1486246157188948034) (lf 7231979435594699227144) (lf 1486246157188948034) (lf 1486246157188948034)) (lf 1859795) (lf 116558433779770)) (node (node (lf 12953460909) (lf 9150621005030519259220) (lf 12953460909) (lf 12953460909)) (node (lf 14430134419) (lf 765693303332274196) (lf 14430134419) (lf 14430134419)) (lf 3244315) (lf 9150449837458353291292))))) (node (node (node (node (node (lf 1335429) (lf 963856089681149980) (lf 1335429) (lf 1335429)) (node (lf 3557187619) (lf 116556689178708) (lf 3557187619) (lf 3557187619)) (node (lf 1531272257522516036) (lf 6789194534027151147028) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3522845)) (node (node (lf 663565) (lf 954862085505450036) (lf 663565) (lf 663565)) (node (lf 12416622745) (lf 1130534357481406472) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195727) (lf 7305766428382346068006) (lf 123710025195727) (lf 123710025195727)) (lf 3441003)) (node (node (lf 15944730714125) (lf 1116992771199991862) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853827) (lf 1130500274902138922) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892581) (lf 999907975236354118) (lf 1892581) (lf 1892581)) (lf 1117009265149542484)) (node (node (lf 1450151) (lf 1008911877164236864) (lf 1450151) (lf 1450151)) (node (lf 120410416439491) (lf 7674728314962298044424) (lf 120410416439491) (lf 120410416439491)) (lf 2007269) (lf 10201464890))) (node (node (node (lf 9463472261) (lf 7084369473998944649260) (lf 9463472261) (lf 9463472261)) (node (lf 1387137825643986964) (lf 9150593986731289870426) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106488855) (lf 855785088431357974) (lf 48934106488855) (lf 48934106488855)) (lf 3506485)) (node (node (lf 945853788618653843) (lf 1116991672091082804) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12685058205) (lf 1130514567077117972) (lf 12685058205) (lf 12685058205)) (node (lf 15101313232) (lf 828759094365454384) (lf 15101313232) (lf 15101313232)) (lf 3416479)) (node (node (lf 1297089473536073756) (lf 109959619084346) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 8412670172896167501956) (lf 1130534360165761072) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 9224444023324234301610) (lf 126452897923174)) (node (node (lf 1342104577746755618) (lf 954873079682203720) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 114912724082885) (lf 6493920523659648335884) (lf 114912724082885) (lf 114912724082885)) (lf 16712130743) (lf 1008918476918358092))) (node (node (node (lf 13490004101) (lf 9150548925446248644652) (lf 13490004101) (lf 13490004101)) (node (lf 65424767508503) (lf 1035953267077333092) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287332425) (lf 765696601867157530) (lf 53332287332425) (lf 53332287332425)) (lf 3490121)) (node (node (lf 117110136283269) (lf 8486367065097252634678) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581121) (lf 1130504671874973722) (lf 1581121) (lf 1581121)) (node (lf 15772442819) (lf 7674728341350577111096) (lf 15772442819) (lf 15772442819)) (lf 85771236130844)) (node (node (lf 29140078338053) (lf 125352782102586) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120453701) (lf 1130525565549002822) (lf 44535120453701) (lf 44535120453701)) (lf 131407411994799) (lf 85772108431388)) (node (node (lf 97318390292645) (lf 1117002666804641864) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 855760899175350284) (lf 13893198023) (lf 13893198023)) (lf 1941693) (lf 1008926173499752538))) (node (node (node (lf 918828891447050372) (lf 819754095744565300) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 66524279136309) (lf 1130480481410842632) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305051) (lf 891809487940616224) (lf 15101305051) (lf 15101305051)) (lf 3490139)) (node (node (lf 12349284488) (lf 9150548930943806783542) (lf 12349284488) (lf 12349284488)) (node (lf 13356277955) (lf 138001997414432) (lf 13356277955) (lf 13356277955)) (node (lf 61029808365607) (lf 7674737351848366751806) (lf 61029808365607) (lf 61029808365607)) (lf 1053942377691824182)) (node (node (lf 8412526040113556504708) (lf 8265096213702441074752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399367) (lf 74772696530952) (lf 14027399367) (lf 14027399367)) (lf 2056437) (lf 98966247964724)) (node (node (lf 12819226795) (lf 9150548947436481200212) (lf 12819226795) (lf 12819226795)) (node (lf 123159329734856) (lf 7305766414088694906892) (lf 123159329734856) (lf 123159329734856)) (lf 925761) (lf 136349643374704)))) (node (node (node (node (lf 1597575) (lf 1008892085954936860) (lf 1597575) (lf 1597575)) (node (lf 12282405043) (lf 1008923971792142422) (lf 12282405043) (lf 12282405043)) (node (lf 121510330785941) (lf 828743701202665492) (lf 121510330785941) (lf 121510330785941)) (lf 3260711)) (node (node (lf 401441) (lf 1008905280094470196) (lf 401441) (lf 401441)) (node (lf 16711688377) (lf 1130496974353940492) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926708973774) (lf 7674728331454972461094) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3359091)) (node (node (lf 86322065875085) (lf 918839882200645690) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747322053) (lf 1130514568553513002) (lf 117111747322053) (lf 117111747322053)) (lf 2040037) (lf 117657073336406)) (node (node (lf 11879620745) (lf 1026926276613275712) (lf 11879620745) (lf 11879620745)) (node (lf 8634004080183119200394) (lf 7674737322161552801800) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8523817079) (lf 105563317731392))) (node (node (node (lf 10000375941) (lf 864785690750566444) (lf 10000375941) (lf 10000375941)) (node (lf 99517816152213) (lf 119855224062042) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951430) (lf 891817184522125334) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3211577)) (node (node (lf 10182981046450943836164) (lf 981884780365168694) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738356244535) (lf 138000118136854) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 855780692129726512) (lf 7181475939) (lf 7181475939)) (lf 98966248185908)) (node (node (lf 2886000675) (lf 116556688949306) (lf 2886000675) (lf 2886000675)) (node (lf 118210990497987) (lf 1130525564609478712) (lf 118210990497987) (lf 118210990497987)) (lf 15906726093) (lf 136348502524016)) (node (node (lf 783720904639398026) (lf 963880279876485192) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323589) (lf 693631310174011404) (lf 130306155323589) (lf 130306155323589)) (lf 1117028512710705334) (lf 1026937273474383956))) (node (node (node (lf 1269899) (lf 1008900882987483180) (lf 1269899) (lf 1269899)) (node (lf 105015777091751) (lf 125352782200932) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 6272640667264605274138) (lf 1794139) (lf 1794139)) (lf 3391821)) (node (node (lf 7822230218758660702340) (lf 864791192469504054) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362592289) (lf 1130517866014703642) (lf 4362592289) (lf 4362592289)) (node (lf 195719848542276) (lf 891813887195267128) (lf 195719848542276) (lf 195719848542276)) (lf 94567329038380)) (node (node (lf 12148056227) (lf 128651317035066) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453641) (lf 1130525565817438282) (lf 44535120453641) (lf 44535120453641)) (lf 131407076245678) (lf 954857689203769388)) (node (node (lf 130303739076749) (lf 9150539935839179931724) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 7010528436916257636364) (lf 16040714439) (lf 16040714439)) (lf 8523735103) (lf 1035951069798908000))) (node (node (node (lf 1433739) (lf 98964502691892) (lf 1433739) (lf 1433739)) (node (lf 1405189058732695606) (lf 137997836353544) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 15101305045) (lf 882809985133166624) (lf 15101305045) (lf 15101305045)) (lf 3309923)) (node (node (lf 50031738707987) (lf 1008906379606097974) (lf 50031738707987) (lf 50031738707987)) (node (lf 13624729795) (lf 138003608223776) (lf 13624729795) (lf 13624729795)) (node (lf 13208400238163494748198) (lf 936853182003937342) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 119855827861562)) (node (node (lf 1324114369164140578) (lf 963875880890449984) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 936859236700815496) (lf 7674593206973476683784) (lf 936859236700815496) (lf 936859236700815496)) (lf 2056439) (lf 954863186761908278)) (node (node (lf 16040583343) (lf 9150593983432754987092) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 8781541968785162420236) (lf 6107619411) (lf 6107619411)) (lf 3293443) (lf 819740901605031964)))) (node (node (node (node (lf 1335443) (lf 1026906485403975708) (lf 1335443) (lf 1335443)) (node (lf 12282388627) (lf 1035945569556414550) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364884) (lf 936830092259754004) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3260715)) (node (node (lf 1543675923) (lf 1026919679543509044) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371814629418) (lf 1130514566540247052) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1008928926440472734) (lf 792726998811541546) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3539315)) (node (node (lf 990895282651873420) (lf 1008911876090232890) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 117111747289221) (lf 1130504673351368752) (lf 117111747289221) (lf 117111747289221)) (lf 1925227) (lf 1117012563684425818)) (node (node (lf 1351817) (lf 9150639008433912496192) (lf 1351817) (lf 1351817)) (node (lf 1679437) (lf 936823495189987336) (lf 1679437) (lf 1679437)) (lf 8523800679) (lf 954873082366558280))) (node (node (node (lf 13221666949) (lf 864785693971841068) (lf 13221666949) (lf 13221666949)) (node (lf 9002857885867424759956) (lf 1026943868799320160) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135254830145734) (lf 107758045659158) (lf 135254830145734) (lf 135254830145734)) (lf 3440955)) (node (node (lf 117110136283283) (lf 100063074795574) (lf 117110136283283) (lf 117110136283283)) (node (lf 1432213955031851062) (lf 138002668584982) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 106993846205060452603936802) (lf 891809489148756016) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 10201653360)) (node (node (lf 15235063971) (lf 117656200593466) (lf 15235063971) (lf 15235063971)) (node (lf 127008023044291) (lf 1130517868430622782) (lf 127008023044291) (lf 127008023044291)) (lf 15906480301) (lf 136348502573176)) (node (node (lf 1417261) (lf 1026930673720262728) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 6272586616372495335436) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 136905708437688) (lf 116558434123860))) (node (node (node (lf 3020005381) (lf 9150620983040286703660) (lf 3020005381) (lf 3020005381)) (node (lf 855785096552530086) (lf 1053968765098475622) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1558295504352788506) (lf 7010528444612839030810) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424597)) (node (node (lf 152835740327954) (lf 7896125297933001785398) (lf 152835740327954) (lf 152835740327954)) (node (lf 106115691389105) (lf 137999849668640) (lf 106115691389105) (lf 106115691389105)) (node (lf 195719848296484) (lf 936849883469054008) (lf 195719848296484) (lf 195719848296484)) (lf 1116991672963498036)) (node (node (lf 11611185285) (lf 7822320312737077985344) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 1130534363252768862) (lf 48933166948361) (lf 48933166948361)) (lf 974947) (lf 94568201568300)) (node (node (lf 8707709976289488486540) (lf 1026932872743518284) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418185) (lf 792710506137124876) (lf 62127843418185) (lf 62127843418185)) (lf 1040505) (lf 1035953268822163556))) (node (node (node (lf 1695879) (lf 9150449850652492824628) (lf 1695879) (lf 1695879)) (node (lf 106115288719513) (lf 1130500272620437512) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832803997) (lf 765702102512386084) (lf 14832803997) (lf 14832803997)) (lf 3506533)) (node (node (lf 120407060603027) (lf 9150611981338590085174) (lf 120407060603027) (lf 120407060603027)) (node (lf 8338874188302428700867) (lf 1130507971080994852) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911015) (lf 8191246189211708604484) (lf 16040911015) (lf 16040911015)) (lf 105562176880704)) (node (node (lf 15503646887) (lf 8486484164185122619456) (lf 15503646887) (lf 15503646887)) (node (lf 58829979607107) (lf 7674674271766769500168) (lf 58829979607107) (lf 58829979607107)) (lf 2056419) (lf 100065759592502)) (node (node (lf 11879702701) (lf 1026937271729553492) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 6789095454835348815892) (lf 14295916691) (lf 14295916691)) (lf 3227927) (lf 8043645193033766928412)))) (node (node (node (node (lf 1089541) (lf 1116978477548830748) (lf 1089541) (lf 1089541)) (node (lf 29140480991253) (lf 1117010363386036310) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 891803990382395414) (lf 1761367) (lf 1761367)) (lf 3375413)) (node (node (lf 12013707411) (lf 1053941276368257076) (lf 12013707411) (lf 12013707411)) (node (lf 12953559221) (lf 1130488178797658132) (lf 12953559221) (lf 12953559221)) (node (lf 6510338081) (lf 8781505956480817807402) (lf 6510338081) (lf 6510338081)) (lf 3449251)) (node (node (lf 14966579355) (lf 105560632983610) (lf 14966579355) (lf 14966579355)) (node (lf 7822338331541218279556) (lf 1130514568956166192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 131407411962059) (lf 123154631475296)) (node (node (lf 1515657) (lf 1116998269160849472) (lf 1515657) (lf 1515657)) (node (lf 44535388872717) (lf 5682263784414951669772) (lf 44535388872717) (lf 44535388872717)) (lf 7986798647) (lf 109961364242504))) (node (node (node (lf 1368199) (lf 900814491930394668) (lf 1368199) (lf 1368199)) (node (lf 1499191) (lf 123153758945376) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 114355115524118) (lf 66526426882133) (lf 66526426882133)) (lf 3211583)) (node (node (lf 117108257235077) (lf 7822284278442500816950) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565935550622) (lf 1130493676758532122) (lf 105565935550622) (lf 105565935550622)) (node (lf 15369789603) (lf 8191210153817619808312) (lf 15369789603) (lf 15369789603)) (lf 819740903416971292)) (node (node (lf 15235113123) (lf 119855223881786) (lf 15235113123) (lf 15235113123)) (node (lf 8486466154191170060422) (lf 138001863344196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 69826572574827) (lf 900805697582202908)) (node (node (lf 26941055082509) (lf 1035937872975020104) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 8191048000041778364428) (lf 14027448523) (lf 14027448523)) (lf 2056413) (lf 1053959970750283862))) (node (node (node (lf 112711552835717) (lf 1116987273641852972) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107989974287311014) (lf 1117021358502314090) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9224371956933029675162) (lf 8191183115727181119514) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3359063)) (node (node (lf 101165338624136) (lf 954863185017077814) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115624272048) (lf 134702522892320) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676901) (lf 8781650079365475319864) (lf 15906676901) (lf 15906676901)) (lf 963870385144250422)) (node (node (lf 15369281669) (lf 9150485886046581620800) (lf 15369281669) (lf 15369281669)) (node (lf 12101460469257547055112) (lf 7305577260705321746440) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 811059) (lf 963869286505037876)) (node (node (lf 11879702695) (lf 1117004865827897420) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573321) (lf 7674674273965792755724) (lf 123709085573321) (lf 123709085573321)) (lf 991345) (lf 126454038659174))) (node (node (node (lf 927837191354269830) (lf 918833287546896436) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 136901614297241) (lf 1130512367248523272) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825498701915) (lf 6789194543922755797030) (lf 69825498701915) (lf 69825498701915)) (lf 3424615)) (node (node (lf 981871590588432522) (lf 1035927978309894198) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55530505183301) (lf 1130514568285077542) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805189808295) (lf 999906875724726340) (lf 135805189808295) (lf 135805189808295)) (lf 981896878281670732)) (node (node (lf 11208532105) (lf 981890280339488832) (lf 11208532105) (lf 11208532105)) (node (lf 120410416455883) (lf 7305766411889671651336) (lf 120410416455883) (lf 120410416455883)) (lf 1859763) (lf 117657945423930)) (node (node (lf 105564995961004) (lf 1035944470984310868) (lf 105564995961004) (lf 105564995961004)) (node (lf 14698569923) (lf 828743699054985236) (lf 14698569923) (lf 14698569923)) (lf 3277083) (lf 864776898818342940))))))
set_option maxRecDepth 524288 in
private def p22517 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15bc2dc8df184b637c2439c57b0ade16e44398de51a82096c43248738b82159c2bd85b910e6232413982349be30b6c4644de98af616e455f8d410372228456281491496066c2878ac704ce298a316c2ad0b7218b415a82af1332379c2e0819b05b9379e2e082da9b33063416e462d855a0a6c158862c932f0a6c0db857b0ade265a316c29b036e15ec2b7862d132f096c2ec8d988c5b0a6c2dc862d1133232414785d7120518b62dc827504fa175c4cb429b8af615bc2dc890504b609d413e89990bc6298a106c5c10ace15ec2b785b905320a6c106820b040a02b448288a104e608dc11a862d1b9e096a316c62d1bce29aa316c57b0ade05fc12e40ad9bd202b444c8a6b0c5a37be0cc8193158a06e455f462d957a2b1c55580d70bea17e4351868b0c5a183c1368d7705a22b040c28ac49bdb061412e40ad836e2b2453e8ded15262acc0878aa501ae17d42fc86a30d1617cc30780ad1aee009457e817f15ed37b60de81bb15ee063c58c4de99bd237ae0448ae2815b013c2dd810f154a02b408080fd000a018a087c04f0b76027408780fc9bd322646f3c0891579379613a828110c922666f1811d1bc222641604de383de07846d54899823a373c2e085670af615bc2dc8d8503f60b5c162823704ba05dc44f854b113236762a080749b0b04742e08d9d03de36126f0c11d0b8207c46d581ef0bfd377e10582b5053137561e2854c9b9b2b0c28c8acc9a4f349c5354da99b9a07c42e08da91b9a37542bd856f04b937761e784f50aa1376e2dc854c9bb30f1403f4dd787a212526eac1f11ba736ac2e082e11ba30af40bb8d649b9f02746c94dcd9b9207bc2dc8dc31b9701ec2a64dc983e236aa54fc0d70136025c54f4dc78b7616e45878d431619371635586329b870b0413a82c49b7b01ec1624a95811e2ba21d4c5bb0b72014c6a18391152a0ea45a24dab9b3a36f46d54dc1932e175c4cc4dbf851a09ec15e4dbd811e022c0cf8a6e9b57212c6d54dbb95fe13a45a14a8d960235fc5464db989a2362e2b18d8b0ce136de018806282db04bc0b681a91b6b182c309c6a50c2536ce026802700c535fe1df8d7e9b2b023c6ca4db1825206d20b6c12f02d936be0488adc9aff01342dd85b91afd36b60448adc9b3b212c6ce8dab8b8215ec2b7825d1b530b8415e4da7802e06d26cec19f1b49212e4258da11b3a2a426d0c0851b41369656e808914ed2d1e6a18b469b472a3c0428b069b43023c5454d9f80a60efc03f4d9d81062b726ccc5b9116e20a40d289009b2b022c5374d918d3217da425c18103d617046c8884b15ea023c56a484b90962b74044818b14ed212e03a81eb009a0de45a0811d024201ec2e085bd03a606e402685bb0b72023c049884b15d635fc5744b41960e023c56c484b8b7616e428c884b011e2af42288aee86f316e46cc40758b8216f42dc807506f201345a08d7d03d636540e98d99827206d26cacd7d1b3a2bc2127c2d7049e0af26bec0751afa2c9c5788089150e36540fe82bc9b2b15ec2b7819904b9364616282c1049e0b825a0c37900ea073459381971b2119360f5825c8bff0b146c182c086f32bc40418a9c81e717042de85b903ae076c02881e7026606d203acaf11b2a01b4090811d16ae2aec56980750136020c0448091153a2a1c5aa802700ce0e5c1d483b116a22d0422882e301e60de42ff868b0c9936566ca8d9915e217042bd856f04ba07ac16082e11b3b02240c28a869b3716ec07dc04f01f501d603a8105009a2a726ccc5c1057a365e16281e105c101ce2bd856f007e09740394d9595e235f4593819901122a1a6c9c11d1ad936460458a869b1f05ac6c6c5f90d16183a6c5c6ab0d1d36261628d87830e09726c2c2c51b0709d41704d798b7201446bc4d818b820b826bfc3a9072135f60478af08be317ec097816b0be218426bdc3bf09491a1635386849af3079c0d84d77825e05aa6bac19105c101d60808103020a2aa454e802f00c501ce0398075058935ce6b48d7190c6176442f4d6f8eae17643aa4d6d8b7635ae02780fe9ad3175c2ef88609acf15e42b7833d067e0f3421942bf879a128215ec2bf00f20af26b2c5b903de154403d82c09ac7162418784750829356e6ad86329ac303b408546218d4e188213cc5a70b0a09e42db4d5f826a00726aec58907e211dc05d84169ab71aac30f4d5987da102232bc69f0cad355e333866d0c75198635586609aab10ac329865f8d56197a6a9c6030c471a7c3114d51802e00642654d218aee15a46904d4f8546172a6a6c1e7035d352e21e8d4987d6101a6a3c00500320c7a6a2c22f013e032221bc2ef086d350e02983c705de0e526a0c58b05020a7c11a4d3f8542172a69ec68b0bf134ee19e8d3989e213e42c1413780e201dc00e4135826a04dc2c14d3780820f1c19d4d3587a201fa699c471077134c62b8857d086534be23883bc9a5b0f0c1f24d2b8b72253a694c1e30a9d10de02983c7071910c621b85730861349e54084511509124e02982e91a4d123e249807b091d349e1d383bf071915ae29b85790ad6349623c82a90b95348e2bc856b1a430a8c23c85ca9a3f04e40d746738d4e19ca68ec4710b95346e2c0857304f634660bb825c87bf0f7c03f46a98d561aa268bc3f507ee007268ac13903ca05e2689c44107aa343a688c3d707b62752687c32d06b5) (q (ReplayFast.packedGroup 6 0x13d458e4873968e2d3a418c873011220c46be8deb011220c44368abd1b0221b455e807b00f216e46b2824515c20b5c6c389029b1b06d456c4d878a7636aa6c2c12115c51a4635386910ac536064188089057a08fc6b24d7d90da2af41248d658eca17e4345860f132d22662dd8899055e0acc49f48c18b7623044bf82b5122934ae03d80791bb52bde2eb892090db21b441885ff1586020457b4b199516043c5504af781d602b403d80790b7202240468aeb151635fc57b8ae8961302245774af78a32240a563c5191587022456c4abf81122bc2552c07b00f216e454fc4f70aa121b6439804310da02246ca8adc932f01e403685b91aee05ac6d88ad890db21b403c808901022a2c08781c915422b6404b8d771b1a035a481c54d15e122662dd88ed056222ba436c86d10e70224556486d823a09246f5486596320924558485b83c23792429c09b052a092407887651b2217f20e4c04d0b7207240d8483583c61532418c08915ad17fe02885fe8f0b175c52747658136035a331c11d03c20b0232ac1dd036917fe2dc85fe8c6b1a9c31a46338bae2872316c5d91331186602681cd1b6d17fe09c81e50369159e30c800106f319ac2f7424785ae0af2110c6a70cc505f6353865482db08141124127840a0a62056c0ad02da049c0be818395c6023c58c417d8b82060c2ff85670b8215ec2b785bd04c2096c0ba837902fa09d40e9862c8307159c2e0857b0ade16f4163862d0442098412d817506f2060a110c2c70b72091c1108d2a8bff0b742dc85fe8c5b16e4418885d056220d22ffc2471239159e2e085bd0b72014402681d70d99049e0b681271b522b120c1c17d03a505b6056857b0ade16e40c18de30ace05b46f4811d1b860b0412e81fd02ee216c2a58d9d10a505b605685670306378c2dc85ff057a07f46bc885b1586061c2dc8ac102da13942a0854b1af917fe2bd856f0bfe18ae0cd825c8bff370455e4567830615ec2b785b910ba07f415e819b1b0d092e0cd8258848f16e412382af056a2662123c5b9120a0ac446441838336060a0fac5e714c1060e2e082db0af615bc12d81830b72091c4648999056a07d455942478af615bc12d81830b72091c15882af1209091e2bd856f04b62acc0fa81910b722ca42e085670af615bc11a886504d616dc48141f5965209140c38afc830717042b3857b0ade16e4695883103fa07dc48e81830336096c45a82b315662ca4122826515fa21b40bd8234830716e44a68d2b057a0b0403d811d0a9a091c03a824b0a8205dc4a440ad8af615bc2dc80ad1a5607d46f181831bd204746e1825d02ee25344a4854b1b39060e0fa8183015a091c0c3824b95562b1c2bd856f0b722b0412e82451169091e2dc824683eb060c05681f484430acc45a41f59a5617042b3857b0ade16e40cd825b116a379c48e82b315662ca4132824510da2bf40c08234830702b4695857b0ade16e40c1822103ea2c642ff824b123917fe2e082dc84970acc45a818904c1088669585c10af615bc2dc82d904b6247445a82b31632088459441f58b7217044a681f505ba24720c1c5b90306091e6df8784830736ac2bd856f1b020af46e8825c824f378c2e0811d0bfd02b62bd856f015a378c12381271bd204746f0825d0582061c6c241278b72049c0c18905015a091c2bd856f04960972304c5df14c1092e0c38dd2824f06dc0568d791586091c0c1824b037206f45628a89157a049c33586111aee37045604127957a2aac026857b0ade17ec3048a9f005e018c08085db024e0b1c04482bd1bda29aa125c1b7015a35e4561824703062afc6f1857b0ade092c162829b83020972125caab0b7615ec2b785b902422b4455e824b11d609740bb82bb02f635946d5424b8906036c2fc868b0c1e35dc0448ac102fe29aa123c0ad1bc606dc6bc8dc3023a2af45618def113108361028222815b18b40568b19033618b40c18ac9036e1d944cb8b0a815b060c3168ac9156606dc3b28b0b0536083431986ab0c3e06e40dd8a93021e2a9404b80ad040a088c131899684430b4457141838c5a083431b869f0c5606dc11f820b10e637a455987651616092c57e81831652091c110418382fa060c57b81b91631092e11f8de9036e1d945858ab3048a2ca412581b9163206646f58a7c8ecb013c2dc8b0884972ca457b8193031a29f40458b18844308fc6f48afd049608840c08af68443098c11f8de9009e06dc2e085670af616e40a182351be235b403c81b1161606e40de8b191526061408780df154a08843b24df1847e37a402781b70b72005c0d98b0b0372061c58c4de99bc6379608e82c490e7082c11f862d041a18dc34f862b0c661aac30f81b70b722b246bc82bd15862aac439859b1bca09145638dbf05020b5c56281b904461d926f2cac9047e2af415e85c11582092c13182e11b83061444cc08914d521ce2e08de9028621cc131824505c205ec56048738b722b1c1118281114118b60db85b90c5a21cc15a872d11322b0c0d981391582092455548998b721cb40db8899161306cc0d8801700f235b244ccaaf0492090c57c8189161121ce15685c10af615bc2dc8899056221cc6f84899855a0a6a439c5b910e609d413e8dc090e716e444c8904841b15ec2b785b9041a0ab4316829d0416081414d82b110e637cc0be8de504c223226f9c5c10af6) (ReplayFast.packedGroup 6 0x2a2237fc56f0de215dc1948501129201cc05680230af615e4393864b04c210e40ee86ff157e14646dd8b4f156a174c54c47278ade15dc194850100e6008c5698ac115a22a2c2e984e900a20774393807e8c9716ec3254a8b80e635f24a4c18700e602344a4807d00e202b401185bb0b722a2c59f8ab701fe005c0da8d650a322b8c6a18a8f16892b8e17283c116852ade56783c11595252603e807100e602b401185bb0b720f0c4a483c9159e2d2c07f8519002e06d45884a8b8ade1bc42bb83290a02023403e80230af22a2c5478b5516022d4c27485d3156e10e454cc42914352a2e03986f100fa01c405680230b7615ec2b785b9151603fc1308017036a022437f8af10a322ba237fc56f0aee0ca42808b1312761bfa545c073015a2b4c6e6817b01022a2249ecabb127a2c1249fc519155d24f612480d692772c542748af88dff2c5457c8aaf0ba6092447f46f184960b92377c5bf0b7616f4027804d00a62a241dc86ff1599192e02780ff001601fa172c089011a2baa125c3c5106104b603980230b7616e45648b0b009e369c07f40738112022c56e824b011a0204044812d0046078455282c1058a2bac5748a8b05ae08fc026817b00e601fc56c83c1078a2b9c03a82e50c961a642fb87651559092e045808915ba061c0448ae3004616ec0968b3b052a1bc4377808d1656022c0408a99127601fc2bd856f049524ee2dd893f0b7224f42bd85770ade0f04280893b0a862c140cd82591b622cc259dc08b1b5a02040448b46849707ec1258898953316ec2bb856f0b722c8459b8b5515320a545a4893d127e2d4c28c8543169624ec6a183c916761402595cb2b078a20c46dbc08b1b592cae0468081011604b45908b3715320a540c38b370b7615ec2b78b01033609645958db1848222ba6cec2cd12292306130889991322302439c5bb0b7221ca6c2c27b04b1360614a8249115d1a4627586910cf928a62e984e914512cee59d8b4a969316ec14a85d3127d2cfe59f8b5507822d226b2cb1107822c3259fc3c5079e2d12549c3d1078a2d4a37fc39b0dfd0b961728d64926316ec49f8939090224c2406c105101919263528648849f01440ee807e83932a4c0bd8b0a825b008c09681c90112022c040808d15c62b7454581e10582013457582d70786093a584c2d704b91af635e85d70d712a960f08aa4924b16ec2dc83a980a60e52127c07300fd072609680230af615bc2dc82ad0112022c040808d15ba2d1c14a8a8b009a07241278b1d07522ba456b883104c22ab457883918492146445a424f87860f345a241c9811202040468a8b009a022c56e8b47052a008c02185bb0aee15bc2dc8329167e2c7441881c9049e14046bf839116020eac2748b0906de249258ec03f16392cfe09683c9167d072619485770ade16e4418850115d22bc456b851903912d1e56c817b15152a6654c817b16212cfe0468081011604b41e1894916962c8454c817b129e2c4259dc0530b7616e41ca800f163b077c03f4b0986a20d2c59f4ab9859a2472495c5b912552a7e1e683d116912a361e8854c92930f0c1e88b5492670f0c24c492b83da2a7a41ac3d1106316e441a437384922ae2096c12d16110726274894882f707740e4412d906204b40bd81df126505ee01f80530046022c046807f077e061c590412d825a20c41b98b1d151a022c040808d02f607844954a8d8b7616e403e856f1a8615dc2808295010202341d4824f0ba6252c2748a8c963b20c40118089011a2a965758a8f80a616ec2dc83bf154a0e52436c075167504b6418812d10da0774499c08b011a24ae58e8d7f164121b60468932825b20c402980230b72022c040808d025a06d4006807f077e2c840e48a9886e70dcc43681e301162c92436ca8f06e602345a9437390da0dcc0f18451125635fc58ec08b01022a42499c081025924ae0f1808b163d21b61b981e3011a022c59043738b7237546ed837308a216fc2b78579079e0f2c5a184391b223614214847f094a24ca1b9cb0906e624ac1e9886d03de02040bd4aa5801e01fa547c3c51bb524ae1b985bf0b7616f42dc883100a60f2c1c8839505d20ef402a886d03de02340bd486d90620f2c6ed483188a20b8a3e4c1ef0a990dce14a837315860f142dc856783d215321b9c4510b7e16ec2de85b905c6014c1e58391072a006c17483bd00aa023409681e903690b8e0448ae8804716e403c807b10da0204046802315122b3c6bf854d1b01093e54e8d7f16a905ee59c8b371526114458e412d96262a3c58884511afe2c3a011c08d0102022c04488310bfe010c2dd85b915ba2b645458aeb1afe2ba45528af10a32008c156824f168e114407387c8804702240408a8b011a2bac6bf8ae9106217fc56c8aa515e214642dd85b915c6008c14a82e3127a2b941b983b11255008e0448081151602345758d7f15d220c42ff8ad9154a2bc428c808b15ba2b8c14a8aad0136008c0bd8ad48047008c09685670355253e14a85b9129d364655c8451156936362dd85b916662ce46a184511669361e6e38451162536162bc847b0ade0ca421c85bb127e24dc22884291569360641885ff10da35f60568dcd15a5359628c837c901b16ec2e9845110192d1e6c28aee929f14642e7894e945717745154b1d9afe2cd2552caa5106104a603c806d0b7204a40978d8c9207))) (q (ReplayFast.packedGroup 6 0x7c0c280dc803f00342ff824b030a002c539829501350036006801f158a023c55e400d801a007c0c14123879a1402006c5c1003e0b74006800b0af615bc130819315ae2b745378af1155a092409182c9033e2b820c9c08f0af615bc1308afb164e2194167812282df14fc48f41238b9e233a02bc0831521008e00585b9150e29cc5378519052a2ae2006c01f0b72015c0f48dcb0b7201440f481b5001a01fc1e2802280af34ac00f8057152a2c7a080c5bb122a248c2df8b4f08fe128c48b4057803e015c57d808f15ad015e2e0801f05ba015c1e285bb0b7a040424a816f16820a5409781231b2a0b8c0478aed05ca0b240f98ae1034e185434c860d02d60acc419819303a50b961e285b9123a0dd448783b107c22b942a4890d069213d45734123803e015c08085c105ba0f142dd849502de2d0414a8add16460b8c172812310a62ac2172c3c50b7224741ba890f07620f8458d8549121a0d2448142e38af615bc460416f8b8216fc2de81d7022e368c6d08295001629dc56e8a91020a1fb43f981bd05962bd40c98b168203170400f82dd039205bc0808451011e2bba0b7c16f1649072600585bb14e629dc5378d27052a36720b7c4510203067c2e0857b0ade096416c889880af007c011c0231642023c5754023812636ba00fc01f004634ac6be817b1512020c55e402380ae002c01140578016015c0ce8a8080af015c0bd819d01e3002c53780d98106299a02bc57b0ade098406c805681bb002c2e085bf150e349c5428a6f169229cc0bd8117101a299a06ccd2b003d026e2df84a5001616ec6938a85150629bc24e893880af06740058a73052a0b9200fc00b0046007c2dc805103ba06d4006817b00ae021c010c19d0041021e1e0807e80af007c2dc805103ba06d4006817b00ae0674010808701230f0c03f40878ade15dc280800b0b7629c45438a7f1a4e28a45424057803e05ec2df857b0ade16f42bc824b0772021c1e883cf00ae2b445658ac9159a2b045678a89073609845558439049210a446b4057803e021c1e783d10b7a16fc0bd824b0772068c2dd856f0af2015c59a8b3703922ce4599839b08a22acc21c842913a1021e2dc81dd0a99015e125801f02f6015c5a58087152d015e41a856f0af609840bd824b0b7201440ee81b100ae11440fe889880af2d4c0438a9a8043002c541808714cd007e005857b0ade09840488d7d05c60e5400f8a7d166a2bf44368ab30a32036404d83290b7616e44758d8d079a126420f85f101b9007e2bd856f04c216ec2dc8295003e2bfc55a8b51025e026c12488bb116a174c2a18b4f02de0f3424c8611083e19ac2fd80dc803f15ec2b782610652007c1c88249129e2aea00fc2950b7616e436c88af116a1144010851906ee026c5828b57153e04bc24c841f01ba17e42fb868b0d3217b430b85fd0002069c078801f00ae06dc080806315390e5617180910af615bc130800b0aee16e4280839514fa2cd457e8b3310da2acc274851901b223ea1cac56f012215dc28082e31afa15ec1308295072a2bfc55a8b511b760924459439585c602446be857b0ade098414a819d05c90e464a78b0485cb002c2dc8a7114d20e4454342e3812235f42bd856f04c2002c2dd8a7316162be45578b1501360924171832905ca0f3424c841f01ba17e4345860f031e2bcc1b9c12b02d50b962dd8b131b0e174c47642e3962a15dc2b78b0d0a0224ec2e788fe812315ec2b78261001616fc2de81e3049602440568ac9159a29ac5608aab159e00f412482e3079e01fc02682e50ddd0b8e5608aab049215bc2bc8835159610e456884290ba223a2048c1e30b720b8c6ee857b0ade09842dd8579106a10e41ca8091166a2bf45998b39156610a422888e101b309140cc8b28812320d4418824b052a15e42b784390b7e12941b9809101b10dce2dd88af12620dcc581409188a22bbc0488a92872b15ec2b78261001616ec5388a6914fa349c6c042e38496078c2bd856f04c2002c2df85bb0b7a16e45398b0b161e2be4557803d04920b8c1e7807f009a1b9c37082e587720dd436d42e3955e16ec2b78579106a2c3421c8b1308521144470424f83f601fa06ccb4b01222ba2039c00b14de02445414023833a29f2005c0730016008c044808d154a36da039c00b00e602b406c85ff05ca0b8c6db824b1586146403a40d9801615ec2b780d91b6e04b63318b0910b503660448073157902be1e8892a804324fc55d400b9b6e01cc05680230b7616e4378800b159221b402780ff0032008428c8b35072a0efc1724021801604b40ee8b0a80171bc40118949001617fc0ef864b1516014c58e400b929201cc01185bb0b721bfc00580531a860e54565801901fd002e37f86f1129201cc05680230b7615ec2b7824f009e366c07f864b04c204040058019012a02740ee88730932107c49e87270a322bfc5a18ab5154e04bc1248021169a03642fa85f90d461a2c2f9860f015e05bc20284e5167a0d9419e47278e4e2c3a49ecabb162a2c1412485f1127921ce0ee85bb009e008c07f809500e602b455f87271b8e21cc57f8ab5025e174c12480d70bf21a2c30789090a7a05ba393c073158e02b2127c07300462b2c5458041049d1bfe4a485bb00461bfc24c83290ade15e421a46ff929201cc01185bb0b721bfc0298395003235b404082e51afe) (q (ReplayFast.packedGroup 6 0x1340278473022d1bf62f185d70df9185630a871c93a31724170499b8dea177c3794997820604145d549798b4a04a24a7c3f1046a10cc21a83cd0c2d252609e813f0b0524fe03382a900c9185e1738616927b02f40b7493b99920d5466b4939981a0d546054931879e043a0e3c1dd038e24ae09981ae923b00ac02549178bbe175c4e44915921e24542ec85dd1335245653285e7133d243e2ef85d70bc62672481c4af09a923ee020843091d70d641aa8c3691c300d406748d780a2079c03f48c1898616ac2c148b5879a043a3f6c3c70fd922be0d2853f193d22a60f082c491332264170428b851605ea3b2c46f0ec9226630684a890e712b4268486d883619c2432c4ad1b71216e23984a290a70304141817a906b11bc11a483187f20cf2069c09d01f103360698005019920361f982348fe70a4409447ed85de092a3b2c4a909460b8430682da864f157c26a431d863a002419347278a46088a37fc57f048d1bc624284a28ddf11a41f9833e8db30fcc0f946ab8b5a10e2353c5ad04b51a961f882368d470fc419f469f853e172a34cc29f02f51a5e18a82468d2b12ec0bf469388d60e14171468f8b5a10ca346c4bf097a0072345c0c504751a2605d833e8d0702ac0864681840a0a7233fc1fd05b119ee1f684568ceb013408b466f88d60b92336c03300c919ae3238c1a8ccf13040bf466388e6046a32dc65b196e0d5c659465b86960d4465a4655804e0192328c5370775193e05180f88c970fe4233848505c517d629685f48c8f03e407d80a505c5035e26480d68c8b132c2c1464188ee172a31ec2f305e2160a318c25f063d18a60678477022d18761f882348c37083c096461786ca092a30ac5e50e611846297833a8c1b0784048c121012117de09085f68c0f032c069809f025918162a7854d09820cea2fec3f11ac517ee12f83228bf30f442e845f783de34d22fac4bb067507560ea8d768be7081414b45f188ea0cfa136c3eb04d917be1e081008bdb006c19045eb8b0a172a2e8c1ef0a9d173e23a85ca88330b9c125426d872a187a0eac60f083209b20e8c1d50b8e07422b1c3650ac516de1d8806685db14c40eb425f85da0bac2c1425784ae15d412f4563808234ea295c0411acd021e02080868a531a7c33f45278d4e193a292c6410c79148e320862889cb190430e44e38c82181a25bc66d0ccd1276336865a88cb19b432344638cda1812230c68d0d11117e346868088bb1a3432844518d1a1912214c68d0ce90e563558394883b1aac341441b8d5619ea1c9c66b07251066345863087231a941c844178d2e158a20ac6950ac510163498562872b1a3c2b143938cde12da000c5ef00010e462f58000871f01446a6438d806a35121bcc053071901ae026806a80cf013403342398b1608e211dc58b04750dde029838e86d7014c1c943438b7214920bcc03f02f106d602881b4835f01440d741b180a206c21a0c0511a3d06ce02881b2867f162420b433d8b76117a19dc5b90a510ca62dd846085cb16ec23142e38b761172125c0410679012e01e804a80cb01340324063809a018a034c04d00d1091e2c384e2847b162420e42378b12106211ac589082907ce2c4841a833316e429341838b7214aa0bfc5b90a4505ee2c5823682df162c11e412d8b1608d2094c5850b6d03e602780f881fb013c07e41138b761192088c041067d043e02083408203010419d401f86e2007a04dc051013503fe1778d3681e300fc68a400b80162a0206cc00b14f5035e263801c815b14bc2e540978c4a0256346861a80e714cc2e540578226172408840258a6e074a011c0410685007e006857b0ade04b40068023057a00940068023048e16ec2dc801f00ae23ac0ce800b14d229ec1228a7080af007c056800d03c2008c1628121048e36442288b03165e2c4c12285f10ec9007e0ce801e804715bc2bd802304b900960fe8d7880470664012800d03c20b5c1608121001616ec2dc8d2700450096012817b033203c2012c199003f002c5398519003e2a1a011ca2b12f100360068ae9001a008c0478b1e801b008c0c1800d0046015c06e80eb0af615bc12d80ad0b820b642de80250bfe05fc0e9810100e6023c5708ad515b20b2412181b9104d01ce56e8b17160e090c0394025801a008c06e81970049015e011819f01b900962e082dd0af615bc13080eb015a22641bb8101004a015c56e8ad715aa092409489970c2219ac2f780851632025c06c405780ae043c06b40258202013c2dd80ff012a02740b78ad715aa2a84124812b004a07260b5819380020de4308416f8b76013c07f809d01af023c57d8aa315ea21940958d8f01ad0406556808f156103760058d9514ed035e04b80d681b3009400040af803200141b58322813716e432a4023801a06740114073859622a40d28826804703ac056800b150229bc00f8a870a3229cc0bd80d8803f092c039400d8016003400f818b14d5007e006801f0016062c53e401f8b82007c16e800d0bfe16e40118b1f15d22c3c16682951246247408080af02de2d4202bc08f00ad008e006801f0b820b740c585ff001629dc0e480af0045007e006800b01ba0034005809b003e00340c2819283bf0ccc21a41938bfe002c543894f14e5007e00681df0b722a34006800b003e03760c28a7c803f0034005801f01370614540401f801a) (ReplayFast.packedGroup 6 0x4e40f281b4957f22942eb88a29027175c4094abd8bae224a55dc5d710f11b7623986dc91f7165c47d46cd8b121b32380c4710e01214e14f8852801f00f46ca800e8d2b14b434a445b823e116a27bc2a509ed0d060f28340957300c40b34ab78b8a128255ac3d1156707a403f4ab182920712557c2f910692ab62c0825c9557048424a4aa788de0cfa552c59d0b26166452e4aa3937a270429e89c4937b150429f89bc88b7029422d4aa187e60cf254fc11f01a52a76262801c953713d437246ff854a1bfa2a5c52f098e0e0c0bf45498a9201f42a54a998066018a54bc02d06da012a54ac47902352a4e23a81f2950b0d1c5cc440787da101a537c301087a33d24a7c57d03e523ee2a084ea887316042ba8438915f22bc5ba8357198522be1a8834916e51ebe23d84a280ef0524114803f9452135a00fc5ad129d003e01e8da500ee00fc01e800f124a002e00f800a846308c42e5472d8afa15c421a472b8c4208a2393c5371a7d1c7e1c2817e8e3b052426b47198a6a172a389c5a704fe04a2388c51710e51c3e1f884348e1711b42e546ff8a6a058c37f812c8e1316b431e4705819e0324376c47704691bae013804a8dcf002400780150036345c11b46e5879e092a371c2e906f1116e22d8d6a8dc30c6c01a82468dbf128447d83de8dbb0aa408b8663013a35aa369c7610e8602ac3d746cd87e216b42c146cb8b4e09f409446c186021afe25784ce8ab315642ad8a848d6311cc25246af85fe133a03ac5b900ea07bc2a5466b8b8e171408b8115005e019a30ac03300d5154e2f2871c8a9b12bc26885178e4e19e227bc04d00a214d40b181d88923013402881fd02aa0742011c023031a01bc03682c50d62044e36d82de804706340118113092219ac27b81290d5e1b3428b807100de01b42d186cb0aa20b143698543056a30cc6608245191513de0c6866b0d6601bc03680510a9a1b7436081a5058a1b1c15a84f68a9b0634335897900e201bc036804f0a9a113c07681290d5e0b1424c86bf0aa6069438584830e59154e028804f18aa313c1208c568a9b06342a9854d034a185436ec1290d5f01c4037805300a215c42d186ae8c2b014c0278a950e25154e537846700a6013c549454d8cd601bc0368051058a13de63e8c21048a3262248c1130d66008c39a818d00e201bc03680510da21b1424884710e6213dc38b8a7f0e020b1439c854d115e1caa27bc6d10e621acc362806f00a2004c02780ed0c2a1cac0d28c5518320914627817909ee061c62d855318a51856029804d00a217d42978d3306760f842608514892301bc0368053009a0144027870300b212440d2872b0bea1b7430a87168dbb1c8c381806f00da013400a800314fe1c1c19282c50e720c1415a8be4892301bc036804d00a2124230ac0ed175e2ee412182c51775044e39a81130c291b2614f812c89232f345d98243058a2f3a089c18d12f2044c38485db0e1d044e08982a3031a01bc03682c505b5044e20f8023031a01c4037806d0026013c08984910d92168c0bc82c50dba1afc36f82b514de03b436346df997e30c41228c888dbb1b7438884810e311b7623e84830e3d1b6e0ce80e68d93063409446bf98be306c1228c508cd701bc009850902f1044e0c6841f025201c40368053009e15cc24b81128047008c37185db0dd9008e39a86eb031a01c40368053002a013c35986bf0dc2113c07689790dbe1b2423781290b46008c3768499090619ac631842718c11b2635986bf01da1b24029804d002a000c028804f0dba2a5c23886db00b22edc0d286e70bea1b941928704952f25e435986bf0d921bb4076844f00e201b40268051009e1b7c24c848318b22efc0d280590dce1c0436d46e1831a014c02786e1152b119c549c2e5152315cc09447358bae1cd2547c3e109511c0602980510bea013400a80030a5e1c02457c2b5115d1c161828bbc882b1054374c49d080d1ae624e84148d5f153c0c146ad97fe2fdc0828ba8831b0a3c35c818d0d5e1ba414686ac8e030eec1dc83e106451ba60fe82a104c6013402881d703a2171429b85310a6a050c2ef86e90e421ca43808595041612bc14086d5041a189430f8429072a13541f482f9060a08d43824a6b89a228a621486248d6b080c112418d831a1aba359c2a31451077e2d481de8d5f0a34358429588de1a8a0c6c28d050206341518628831b0a3c35c8a6b00220a340018281019206dc029804d00a2004c0278a73034a0a54547818d0d6a1abc2fa81670d6605245da4295851a0a040088003019229cc037806d009a0a524cbcbfb020a2e8a14ac295058a265a0c6c1bb037a0424624818d18892a3e026804f173e06ec0de8bf5031a2fc2546c1f1055a0b72545c4af09a129ce0288a73151604140838bfc951729cc0268051174a040c5e14a898bbe1c82229c37508a5158e2c283f10d46169435284350b7e158a53fc053009e11a453f4a8786ea1472542c40915070894540c5230cb918a602680110006013c314805694ff0fcc17246b9851a1ae237cc6f90bba1ce253ec29312f118e6230863894f70a444bc4a778852133a539c04d00a2013c5db8c4702122fca538c4610a3529be38c82b50dc11c6e2f085df0e35265e4cb8c01020e2f1a535c5d70d8d1cd62ef873494d3063c170469f8b161a7a533c3e5077128ae15182da9453)))) (q (q (ReplayFast.packedGroup 6 0x160a455c2b111552e8e17382128887110c5d14d6d94c606944aa4aeb8b5a2baa109c211042600726b3c2151acd16de01985b69acf085c00e44498f2e11243cd4a0d89022832464c8c90a86231a65ec5ad07fa085c2c14c6988ee345c00e80b5067d257e2d6825c8edb1db44af896b088e26223b6c76d089611244ad49ed997a329c1668c6c8f770b241658c688f731ee43e384830f751f363e6847d0f8924464f68a0f087a26c245fc911056a22fa23fc97d08fe262204fc09f0142160a6b2c5310b72172a473c58f11cd358e23c86509ab7100419e4d4d8b22286a6a2c5310b7211cc69f4d3b8f6e1e8c21e87c49a6f288422289c89a6b34d42f385dd0fd134d63c785d90f2534ae69587b4906f34d42ee85d9106d34d643085e7107134ce2ec87a29a571e8421e87c2807f00fc1114d278bbe242268fc4af0d5d34562c785931441330e2c78595121126562ef89948a3b068c28e4a198b2e2862660c5dd114d14761b8851c997f0b9c0884cb78b621822600c2031801313e627812c98bf0c1462f4cb58bb221f2659c9c90bba2572560c53d1581326642f81491145322e4e585d9138d31f663e8a3084fb09f44bc4c898bb2287a63ec5d91459239e2cc859b11cd318e23984a8952b12bc0a48203152931862ee85e7145d25ee4bf85d912f5317e18089a298b30fb41f789e698af0f7403f477588ee0cfa3b0c7750ec1145e28b84d0953b16a42c184c389862a72629c30903e531462b08454989f053c0ad801c98930ce42804c478b5a09ec12e4c378cc22eca561cac30bb617945274c338bb223ba618ca81081530865e1861e93430c1418089a0977f1ae42054a95872a19c4545405d80ba2a5220ac30108292bc65788bbf147d302e23b8c0a983703ac08a4c1988ca19da605c7f30ae61a22601c4770c39282e23f848114151ee623f84810f7107160a4871d038a139433c4c01829215325ffc40b15fa1afa5fecafd09ad2fde2878b06892b10cc21a83cd09292fd608a8117005e033a5f9c59d07d610525e7c5a108592f1e1fd85829787198422a443b8876111c4d68a7b0f3d2efe29e8a3a977b0f241bb4bbb85fa352a5dbc28d01d12ece1f68454975f001c00d831e975b0c2c1234bab8892112c3cd4b75897e0544123476d8eda259a4abca2707da27ba3b6c44d12ad1d6e3e987a1088e1ed23acc76d0eb21d6c134876894cf0f2424b48f1809a014c0388a669187230c478476d8eda2dd43c84ba9896614f428d4ba59b320b6a221c443089a1e625d1c79b088a1eea5cfc04f009a04625bac26b04ca1de23b6c26704d61db258acb15077523c6478826513112dce18a8b5785d20dda5a8c47716a1230e133826b11852d561e781008ab70ba41b545178ab6145a5a9ccfd1a0a0d2c5cc4b51817608f2406c46910192d3e18a8234969b157c1134b4b8b5613142c14b49805e018a508c48308fe28423bac2670ee9204601b83208d0f17a440845298b52160a276c2410d0e14a42764b47807200d40f946e986021b043748676968b0fac5064b4382f206825a0c5e1146d2cfe0548226957b272c2ed89b291232af44484a839506103259ec28d05c12cee259854315812ce61018222966f16ac12e4b3587f21aaa599c301081910be2d48333085d2cbe101826704450e8e02c83a2957b178455e4b2b8bae280a409c5e110252ca62918226964f080c1134a3594a2176c51a4b1f9452089a574cb1f0bc62ba2591c6770cf2148c24e8b23044d2c960ac81d2964715842054b21860a133a58fc8230bba1ff2448c8a70bb6224258ec621159904165fc8c03020a2eb258dc3bf06ed2c6617783c706ed2c5e23a83a7077e08d41fa83f307512c0e1508b02962b0ea41df83bc858701ec1614b1384ce23d2588c27504ad17ae15085ea961f2c3c2ee85d712f92c3e4bf85e314612c3658585d90bae2812585ca070bbe28224f8c9f10bb2176c4f649f1940e17944f84b09961217740f24b0992da178c5044b07960e2c242ec85d714792c265838a3f0bbe2902583c5db0bca17845324893960e223c2ec8892960f176c2f288a4960b2c144c5c5e10bc6175c4c54b05960a17742f48a40960b267c2ed898895772c142f18aba960b229c2ee887690e32c142f085e310e12c1644885e910ed26562f18994960707f40ed4b0187f600722f9cd5b0be52bfe2058afd893a19da57dc57d0ae210ba57cc69d0c4205f41128af58ac21022500c1fd02b2076a4fcc9f9140124e649c8b5c93f315044fc4af38a7e150c4df4af18a7e150c51c4aef8a7e150c4fd4aed81561d2a575c3fd0b052ba62eb87fe927724ec5bc4ae78c461992572c5650b952b8e2c2891495c32b844b685d912d12b862ee85e7140d2b7629e89fe95b3221c2ec888295830cb4275499d856224d24c3c9870bce17a45604987933a176c2ec8986933b26742f2898a95af24d42f3891295ab0c046a54ad38bce17a444749c390e2179443a41f58c5a17740fa49bd937a270a316c62d13292b461318128959f099435a4acd84ce1ad20b2c31902ca091a39bc81f01562812304c6090bb2175c52f46098c12298a397c72f0bb2177c39b472f8e66175c3974acb959617642f38878959722942ee88749593175c2ef88a4958f2afc562c5d90bbe229a561ca370bb228ca560ca3f0bba261a092c125021507962eb896a8273) (q (ReplayFast.packedGroup 6 0x95c2c0857b0ada15fc2198435079a048419b807f1afa07840228e4b034127b65068a408e4f12244f6471f8a5e1c7a2b2c5650ade1c9a728c01b035e06cc0f4854a9c9f0a94109823a9c9b0c5c5494e1d8b923872725c03500560392724c01900120322723c5c705b139161f08d2e9c8711f45104a25944a282c517425b8ae6160412d47198b0e1c625c8c44d06aa2e42720c2a301f12ac626084bb0a29041e1028149053a06945588107044d378e1f88b4e9bb3378c1604d818a6a091a345c2a70d152eae297817e974f06945dc4ba181d61a025cbc3850c212e260b080c7047509662bf857104b12d661d5855a85bb0a8c16e4b578a92153c1e5833a929714bc33349478a1224521b4c369190d246e25d82468eb70b9c3ad44ff87c611c41f244fd89fa13fc2c1491983c63762463c009009523164628b59174206740478ba6918b02245d048b388de07ca0c2c18505bd22c61d38b568eb70d9454d444d889a2e241a78cfa889b0d1c1a58b9688931d6c2248bab089a1eb2356c91b0d5920e6463894b055e23fa419c8f9131e0abc4a3482f905e231415a8918905f0acc15888b0904f231c15982b1116520964128827105e0ad441c4825904a20b4157883292d725ac3fe80ab10ed2bb657687b68e9b359c353473b8e9e1cec055874c93db11b46c0426b84d627b2192c039064938fe01b80d095db2bb43b548ab856622aa71ec8df125e0abc4b64e3b926e23a415789709c731a7c15180cc9c6f0fc42944d25818a0a9c23b8b9e988b0fac21f8408820b02ac0824a738a663112394c04d009e015c361872914e5311623a8315192d2fee188861c940314d4500418d80de01b4162818c85db013402882ec97e314dc69244918922008a1d2c0590749265e4cb8bf097832f04622810717f5025e04b88309c6b1cc42ec8738831b063471a47258bb21c9271ac67f0045063613a818c8e531b3c39481a50de5253e23a8315129e1a5a1bfc37f090e0b8a719c05100a617d2718c06503b123be2f085df11dd38be1e585d09c5b121425041318bae25c2095c12b0262088a715c5df100d38a62af82229c4f1d9c2ec876a9b17362c2674e2582921c42711c5d9141138860ce82e09c3f0ec43364e1d891a128a70dc1210945386605588089c2f03840cf80e29c2b09ec0724a51949a1f362ec8a508f5709d412c475f89161b7a3a0c75f0e8202ac3d547b98f721f343ea429d840a069414e46418b120aa432045ed800e17b2709c02f00d52d3e23a8b4e95d72bac00e4e1187e2383e2d684349c1b16242dd84690b95075e2e285c903ad36fe23b8dbe804f009c0334e0b87e21a3a6aac29508de352601b8234989735241f58d5497730ad410582968f930f443e4491b92362ee40838c4a8c3711dc0f9427384e6186a48dc1091771231e4c9891b056a231a704c1e90369381e1e0810e978b11d411e499d92de267451046c78d8e17643614bb9978a040c5dc46d18e461b440a486d69c0b005c0644e03802a0c82700c5d70bbe1fa26ffc5d70bbe20826fec2a3022d37ee4a481ae9bf311bc2514df78bae177c5104df592920e3a6f9c5cb075e0f8a6f8c28d01cd37be03d83e296af0efc5ab4ded8fd637ae2ec87e69bcb00146f24de984160a626f3c11f01f1379600c83209bbb006c00c8ddc9bc31d242ef87469bbb086412f4ddb87860f8a643c3a707c532066438c81049232e2643c2450486321a6e9c5130dd537461748bbc9b6314b46d84dcd851a19fe150867e9b971bac0d0466f870a19ba2abc4871af60b8a28bc5570a2d371e109801d016205ea6e1c3c906f137062c08575086536fe68b82349b770aec16f4271853e09c26dcc29f02ba09c26dbc38b05c5355e1fe84348c2f09dc16f427184e2186a2b3cd5708a906c627d8616812300f4048413f836206bc09f817e8a4314842b34db189760d0a550c4691541190e0be86429b5f15fc2b8825c9b5b08141ca4da980ca076a6d3c9490369064e095819306e528061508a009ac701846b14a8f88e22a3a344c4770d11059629b81648d2f14cc34b41bf88ce06fa6adc46d1ab5368e0f181fe9a9b11bc2544d2b8052012a658c67309ad327e055816c83f3076c0ec81f9036901e603c8dca8ceb013c33a4c97809a014c1dd4beb886a31642194aeb9ace2baa134c269119e099c43c41bb993e2fac0dd8cb0814f15cc2ba80a698e7242c4cf8265114d1eee51189cb087a2822135c7bb195e0b44639426984d209ac4354c798afe15c412d4c779a56175c69d4a198b1e2862331c2a30cc52f5e1f6840a9423048416048e18236045c04e88e0819f00dc0674a0d9422283451342f787f60bda5e3c5ad178d2f565528d4c979702ec251805708b60cfa418c1a5038106fe2428830837b0cb451141b98372325c5eb81bd18f106e65e581b9037e2f525e5cbcb037631da412c2b3056220926d0cda51b52003224bc3c3092d356e07b8d5a9b3b07740d84d9b83ba078c1a14d9983ba06ba6cac1a5052d04ce09981b2801f003c08b811b009e361c04e8dcf006e0034174801c9b230dac25e82e9048d363e03e81ae9b1b079c0da4d878036005c2dd8d6b1b2601ec492c92500190bd617a837894332a9450c4a6794ce0b926b6c1ef0aa131661e6824a968b35b443149eb98b22d144f54d8181ea0cf26bfcb79011231b26bec5ab1ace) (ReplayFast.packedGroup 6 0x22841e581e512d60aa415282a10b92170c2e0840d12e61fe44c4898304fe259c1f680ab08fe143c4c0447f895a144c4ad830114ee102a206c96b05420aa447688a107960a942e485c30b8211fc4be87f712ee09fc4b2849b12ea10342898958881b12b40558447060229dc206449b88fe25ac15083cb0a1e25f223fc2a110de17942e085c30b920a8415282a9114211fc13f896888ff23b415482a10bca11fc3fd85e501563564329865d0cc2138c48f80ed1ac2127c5d9447f8bca23b415482a108fe25e413187fb123e03b43c68c9f093630dc30f447f88060f2c0f2896b05520a9415089210ffa1db43c880ed08fe2ecc332862310ee098c27848ed83ca0a9415089c3054a0794569427f92fe09fc2d283f10c3a2a044768ddd124d25fe1f886a30c3a2a044768e49124f0d9462c48ed8b4a23361f8843288ff11fc4cf48a185421424437c1e516090496746812514811dae35189ee8cd3179c407460387e208d470882991c1513c602480e687970a840f2898a85330b9c62c40fb87e21a8c70880b305ce08d2052c8ab124d028e07e80a5003216b405180fb00f6047c355811d1d26092a134c0031c05079615482a50542079414c82690bc613c21bcc3cb06f113c605482951576177450480ab104509a613481e50cd20abc105829912d60aa415284f119820994112861f1b8a31cc6f444f18bc60792134c1e504d20a642ee85e312150a6613481e512d60aa415285c909e21dac45d86030532128a301c0a9052a3a7214cc47b10d608143f888ed01da25e4131816d0c06187c6e282cf05311dae278897904c607944b582a9054a19a4149876b055e21bc0b6861f1b8a37a42f38e7c90df02a414a8aec8fff1234347472d809a074215fc5c907820afa134c26903ca13c42f387e88cd3079427885e712a513c62ee81e583ca17042e185c905420a94154896b09e22452281cc590e5913c674c82f9052a02a46aa83f10b4a25e4540826306ca0b9c2198c590a0613c473b88a1013e0804064827f043212a44a484930c221ffc112866910f11ffe0fa862508521afc4c785d9131907960f28e968f1b03b464f8d531cfd1cf62a3866683cb25ac15482a5054211ec0f2897b0f1a1cf43c987ff0bb2247a3ffc3ed01da115433286230ffe175c3c847ff92f2098c64f86698bb221d20f2c1e504d309fc150891483cb25ac23d82a9054a0a841348a7d03c9159e07683ed184205b2292c0ed07da159a0f2c2a9054219a457481e50a4a2c3a334c2a115ed14961f680ed08aa19a42928ddf119909a646787ff124621e44bf896d1cea0fb407684550cca188c35a826312f209a22b3c5671bd119360378d670c991fd643787f5015624ba74ec86b0fe202ac46f4c738bba31ca466c5d711993a6e0a6815700391d366a38e3e8c9b16b4326874c858301bc1604e7787e238dc2788e769d330fc441a4c5198c225fa301c10b0c061804311866118a2089274bc5c909453a563da874901561da24b5c2a11d2a245243bc96b02da21da74ace950b4a0fe424284329d2b0a844c34e938b86170427e82609d23098c4bc4e8f830e04e40e84a818b4a10d2419ca81044d20be41788329d1b0ac40934e8b8bc2177c5074e5f9cbe0b92051c0a301f9394e47385a112150efe5068a30816702cc05f801c86d30efc1b44e378b1238da2abc4670aad15a62b48e528acb11c42b24b89854a2e22629c47518a50dfe233837e8a430f2c2904d5f84ee36ea2c7c5b10b1d35561f88d5499e711bc11e4bd5842e09720fcc2a103f1003e2e0800e979711cc5e5458f8b1e2f525a5c21516952ace0bf833b079e2aca643c0351abd2e4623884a8971f00cc17483ab06412e1e1df8c86970b0b542e54aad8ae62ab2226cb85089a0d441a68349170d2e165c88b8506ae0d4c5c74b8599e60d645c24b91972233d2729c5710afe15dc7294d13818602d42614c199832344a450c46f1cc9227e450889e9d1329dc56a489988e60a8c44c8a2a9d0f0c1c11a4c1b8152306a742c17716213a0e2d187f2914317644504e81823a03ea53bca770cb12e465c88d02964b14d415081fd164939fe055810a9a1f0f6c6874a2989a228a47364e7d945e03b44104c73946203b44114a5594aa29642a18a5e94ab14fc2a08a5484d309a46394e7b94ba299429e8a629cf30f141f24e778b5210d273ac96d01561ffa739c33b02fe39c60f4854e9cdf11d411a48b1890a192c45884a68a5312e42944e6d840a089a735c1a103d707ac0bc4e69853e0a14733c12d081f15d409442318b0a15cc2bc840f046204a2732c3f10d4608d401b83211cc70b9c21a491b8a5a246a730c3f90d252d360a486730c422d342684e29829219cc3108d519c52134213fc27f12f1273613b82e08bf317e46a849a19342269c17f89cc8e5f16c458345f98e5e14242fc4dd78e2624526a8c12103de17dc02782c11bfa1acc2368dd6974739242658d51000e032220bc4ad0b3a105a01fc205007d01060208ba29cbf03e407e811f05c5040631e81008ec7001c00b80ca8e8b1d143d880ab0ec5397614186c89cb310dc72c836e9cb70abc15a89609cb30efc1bc4ba9822e00bc08a4b01834a2ea2050c0a1160106160c28b109caf09ec0ba86398572095a28dc48b094e0f0421842978a3618e414b4e55805e0192729c63d0221392e2d4817704ba))) (q (ReplayFast.packedGroup 6 0x114e1f684528c9f193c08e80d302f5372e2d483330e1d371e2c084348ec708443b14dbf8aba1352098c5e3026136e6105899691c7164c2ca88e29b6f12146fc4a8381562a0a6cfcc250ddd360629b85ce9afb0c341088a269acf12346fc439d8b120e726b0c0b30d45354e03c82c49a9f00cc3314d4b840a20ca6a4c4671cbd26e664f80ab1372189a4ebc2fd13ad26362ee898c96272c4c44a4d3185521c6248fc5e3123d027e04f80ca9a2f0ff45f540eb81d60a72689c3f7190d33562d88b0c998b11cc6a74c5b834a03b462d4cc1958e36e448a4cbd83fa24fa645c5351a7d321e0af81510039183617082db0946183425447c786161f1a642c3d1094131ce1f887fe88d318742348c73086532062c385b9097632f2639c121092931a613b8c5f8576095a5f5c5ad17d5315e2d683f1183d313e25e850294ef0c1c53b4c3788ce172a618c00500cd2a8655083c9184930be151846d01ea2ea65d480671bf9309e09f8198984b0fcc2348c239cbe02741724c2193de160a60fc5890b0616fc19f4bd9976600725e5c02903e52f1e01781da9783007c0ec4a27818e289a5dac475176a0cfc11a830901652ed623a83f513de02cc18b823c9767352419f4b419aaa0c8474c4b358f8a10fc3db4ac184f62b0258dc3df09512c3e04e80fc957b37644924a9d890a2cd21cfc39f02d9289e05b801c8f0b119c25484a309120f7a1c3c5df0f090dfe24382e306fe1ac41c383891635267e15d807e90670fac055883308111f1e51387c693030a3444c4765851a1d92085c2950152042a086c3ed186205b2085c10b0106043225bc0ab00ed10c625b8430921b0aa40308479022d230e2ed89b0917b07f46e58b02893f0a0424f48ab922e322a44cc6b31132216a2a3c5450a8e01fa052c0a5117a029472d890c814b029415788ab11a521be4cf86668d6f0a3416f439f81da30821cec3f115390e6e2c0883482c327bc19f4153854a07cc35b83f707ea05840a9801c87330e741cf839b07322f621cfccc5073e2f721cecbdf19aa0e74663445b88b61ac23aecd6b1bf907961548980817715f42c081e480af11dc5e58689017621bc25484a300660ec422d80568e7f1d7439f47638ec608ea3fbc8c3157900f601e87f68d5f00f435743ff807a0ffa3e3c03d0f8d1eb601e87ac81f700f407d4af7807a321a575c03d1d3502ce01e80b28c9b00f43264ab3807a2aca574c03d1a25226601e889895a700f472740a1807a0282261c03d09852a7601e8a9c958300f47254abb807a367a48cc03d12312ad601e8d7c8d1b00f4346424f807a093a54cc03d1b7d2a0601e8dc694ef00f46344213807a084a520c03d18ad289e01e8d6691af00f446b4765807a1d922fbc03d0bed183601e860c80ff00f403f43df807a0f7a00ec03d003927be01e8d1693ab1a1433e475d81561d724e1c3050f2926e624e8c44933f03fc2804997834a0a5a323c6470651262e6f786b09187177c46149898a6e17aa4c1c523082d1ae625986b8930314dc03081d892ff03b402c810c8dc30c6c37081f292fb01ac30a8031123525de4d48c5f137125d601e83ff1b6e007206bc583007a035a4b9c03d189d25ae2e38e3892d30c24737496789662b024b2c28312b70a7c16d49578a66255a4acc52f12af11c434f4943999e32142748cdc927f0a8c17046b78d6e08ea08ac531068500f601e81148def0c042568e88807b1bdc01e8df08db3160455346bb88d21b6235bc58103e5045635b85d90d75015e08a893f00ad249e15480610a6e076a490c58102f51cce1f5859d095a0c046c546f78dee177437b85e70e6523ee256832d099e21b447d46fb990230ba120cc81185e090460f46f78dee1bea476c0a904791bde2ec86f6820f19c433c8dc509ca148c08348c38bc226c2450c29f05c1214e06088530b022a9c2ba87f3160d21de0bf833b03d237ea437c477047904262eb8b408207265c5e0810902062ed20fcc17f03f1170e2e182e08ba7174c67747fd80b223123fdc5d7138d1fe637e86f88fef345c0f947c7978e2baa3d6c0b3046d1e463c882cb059a308a3c8cc2705a23092200c5d70bbe27821ffc40107fe00722aaccdd0aaa329a3c6c96f0f031774510476d85420b823b5c4bb0e7a39ca1dac3b50cd90b3e25d82ce8e8f11143e041a9946628542408a4e825f04bc0d446af80a22ad2327c11d0c9d1a1e03d83e48b9f16242e745038a0634c2334c5d90fdd195e3a380ab0ecd194641185d9103d190e50f86378bb2288a2f4c5131229138e2338487065112de3f685a90865127e152815502dd126e22187a088ff295473d43b787722a641db440d80c214dc58a43cb887a352c321835a859f05646c0427f895a1aba0f2c1010a0104965a7857d0d2d007e15481e50796103413f868703ca0f2c4b5827f081a23b445082a10b9211fc4a18a2701da0494461801f13de255c05582cf0c6e18ec32b8463096e102c341867b05f20e7402a83710ca22752167c0ed1d1a2902092c5c9024a0b3c054876a859f289c076816d0c3e189c6e28463024e0b3c6b04125944e03b40558c9f0c3e189c6e28463024911fe2f4840c84ff10342f4896b03ca0aa415288a1081a23b413f8a7d0f8d09fe2e085c30b9209fc23f8a7d0f0111fe334847f14fa1eb223fc0ed1d221e3464f862708c6020c341440d91da) (q (ReplayFast.packedGroup 6 0xf6c3d44637888618da3e4c921046d1ef623a83ba850711bc69f4095812a0a0414147b183fa0b823d0c05307060a1a3b1c15d0a29181e2ec89e48bdf2db41a48b6a847714c45814095853e025414082e0812b0a0411d8095053e07f40c882710ec62eb4364816f123615d42bf8d990c0e00243d885ef1cd214522f7c49103f61424455844d030e1e842f789591bdd1ec607f8b5503051e861f386871cf22aec4a547999262060a3c1c44d0fed1dfe3bf8b6f06ae323a3bfc35906a62daa3becb5706851c665c58a85172507a60f481ae83ab075412288eb187d18b65b88c9106aa32520eac1d501022f441aa8bd285370a6c5b84095858e086c3168e77012913e60dc8d68853732441a58c9285070a7c710423b8506039a100c0910945025638c809504c613e436482010efa0a6c28387a10fce1f0c3da87e10b3a0fac11d429b8efa1c6414d45ef923217bc280477d812a098c4508095033a098c07344f98e32057427c829b98ee22ac14d87e68ee3083c59b44f9832204de14f8b3c820313e431e813702011dbe0f78d528ea717944da40b1954602c23a8c5d913490b6673582d88e9f00dc01c816e8e33025414f82631d0d1c361e184a28dff17644f1464f923a012c063816e8c6f1f4c22087c2816f11d414f8dfb1cde0cfc18480b7150225ca30cc5330b9d168e14f8d748a7f179450942858bca23ca0fcca0b1449058e50785db1441032e513817a812b0a7c04a816318ee39a414281290aea168c69d817b0a9200d406580190222065c0fc8af3185a334c213879883f307e451f8b7a83f314fc5778543087a285a0b1c16311560a040fc44c38bb2242a0fcc1f902c6377c283829a893f16ac68c429b85361ed221dcea3199107e63f3816383f234cc0b144158bb2234a0fcc1f902c50a6e14d83eb0dd20ed62ec87dc853717643e2423b896614f474741f98a12143c142829b093e07e411d87c5076a1dc415a877e83f30a6c3db876f0efa0ad410581f8876b1ef43a887710efe12cc29e8db884770fac3748ab50ea61f5c3c189d5160107e61428509093e1ec43a784b30a7a265a0b1c79f0f82058c3d941c38b322cea0b1c3eb0a1e1ba43ec40b195e6272204ac43b0c9e22ac4b2829f05060b840f081d90c9e02540fc81c31c4610f43868a23101214fc30c8b31016202f44ab80650d1a274c5f1816300b2211a0e1c283053e0b844b2864f012a07e40f081d903e22cb46ef8cdd12ae12e429f8e231046288c30c80a9017a058c0e141f9961a0ed421e8636812b259414f828305c207840ec864f103e287c5028a650c320fac21e8599015202c405e8b2d1bbe102432c8653085202546e28415047629320ecc7c91baa129a0b1c06505060a7c37f853502c607e45d78e0903b1070e1f584090cb202542ec89e310c62d1402c81c2876b2c341da86e90f990ed61f5863684771cc4261829f05060b8453281f103f2217c11d8271028620c44a8423b90be241c5d3895083f30a0c14f86ff0a6a058c11d8719063e0ba41da8baf03f110561808415120608040a18e5c8c9f0a7c141864e887710ec583491187aa277a20ac4af082910ee141829f1cd23a0c2a48a6908762bc466e8b7b12223a9451fc35706a2332c65f8cd288773a0c2a485e5053e0a0c7348a691d0628fc4e489a715e610ec66e4a3f85062de40c88a3e96f3111c22089e4947f2de40458ca6944b283c51f84831449282e5058e4314493a962ec89b49b7b01f46de4e8f865a1a42316c62d113d377e23f8e8e8c9f39a45348dde8c3305bc32786190d593a8e5bc834b199d3a861808bfd15a918b63168e970c110e6e1cd86c89d2f0a1414f8e879aea39a25d6ce8702dd127e14f81fd093e055473f8606937b26f44e243cb87ae0bf41e5429b850a09c410785a705351c2e2dd870a916322c474c4ab58fb2259c3eb44f79182130c55a423b854a08ec27b81630dfe04b405e8e9695a7014402681d88477058c29b823b15a615fc5d64ad382c613dc11d8ad30afe059274fc3f11cdd3a7600f8e0c8e1714d42c3870a9d37279422289a69d2f0c2c1094e9388de2fea725ce4b0f3d3a4606180b50d19232646488ce8caf195c3d94e8f8a923372746ce991609394e6d5800c85e304441788234950316045404c4f8972313a51ac5931ca51bc623386f092d717044b54109821228d24acc5b912b137d624684a6801f16fc0074c5387ea314a04dc5c10b7a076c04d81d89af30a4c071418584ea06126b1cd791be9259e2ce89668a3b079428e8d629d130bec25884ce9d0f00dc30349858bc2261205dc573017539fe01780291d1e068273ec1fd05020a9417041f783b607640fb81b4954330941bb807b01a62a823d2c30105fe1e926f4cde9106939ee22587b6966b175c59a492986020bfc4944e779c02243c14f8b3d1ceb06746f84e5b94821292727c5d70fd1392e22587b29c73175c701ce03135e10fc4d54e03888a112c4f44a818422289c7268212850f0a1c1098a809bf70a0414f858107ee0fd44b94de986260c1c51389ef154d02762398663013a37f2540ca81002e25ca033c1cd00cd377e14380e6885f0fe4242842e988b02ac6224ddd854207f459e4da98a7e291a45bc203116d0c3e18783bc91c727bc47180c9003a0c1c01e48e3867e3a1c0594839800e05346d44827904e20e22c8c59111c5) (ReplayFast.packedGroup 6 0x104115815b02ba053c157809f057a0a942e085c70b1601ac060891512f20a7c0cb8133845a0a2c1b340c18bf604cc18e4081808205740588233055e0a0428a8a91154d010627d81dd09f625e415780410a1e027c05882bd054a0a9c01b80c1053e018c040819d01721b62040c29f057a020405cc1710bce176405c41718f1a10f45704081970602045f440c1818234d2020c4fb03ba0abc0b88549050213ec4bc850f013e02c415e82a5054e1724118829f008236cc2548e070316067436c81bb069233ac37d82871191010604f80b1054a0abc27d850f050225e4118829f02e20af40208e07045a07fc2f4422d99c22df41a88ce483ff15241458301025a33c20b8c4fb02e20776207823882e30a0427d89790a1e0abc04f80b1057a0a9415385c90b8e08b4118829f02e236cc0ee83bb092107766d987ed033a1b640dd8349195a02145f341bb97ca020c637417192f20a7c15e804102e206ec0cc8341027e07740d041bb83760f142648e7282e305c40ff8571025107fe1a1834103fe068214fc82f104e0ac437b861082e3147c0b881ba8463171c118883482e314845ab817102810a2e1ab834916fd0a1e6388cad05a232e20f6c4c10e7a24ac19d4133864615c4099406b878e07b4263806a83ff366c0ff40418082043c088807d00360a7a0f6c7ed078e0bcc19a8e72817325c44c7896d0dee264a058c0b10cce02e407141bb9b460a7c0f681a082f701f4161416f895a13ac43684d0825b04b457789f882ab131c099ce51070504b65038add140502c605881551cce13ea05ec7790efe27d2058c09f0ea2199c140812d017a05ec0b7809f055e13ec4bc8e670a2604a40a18133032215d414580a900c617a42a482bd050e2b8441b81f5151619c433b8dc5093a107405881ba883b0c0456a8bff15ae15846ca4287904a209c15880a510e619c42d181f5083a10f456b8b01133902f60bd816f0f421c0405e8287029e131c0f4412d813e04b43a8c50f122904b604f812d0bd317a452785e7131d17a62ec898c825b027c2f482af0cce0a040bd809f057a0c7427d89791cce04a40cb81910aea0a2c0548ae1025a1d445be808b19551d464d08301060a1d42096c0a5025a10f4308ce3b0bb22672158ce3d117e0ac415988ac855f027c4a3417b818205ea0b7c15b127904b615780a4817b16e40b7812d017a16042ba857f0ee107a6297861103d205fa3bfc2fd060227623bcc2ff0602273a065cd1101951dc62c587a10a5e21da3a4c3e10a5e34ba372c09f0bd11b665f48085195d19ae2f385dd1391199e04f8d348a3333b464e851919e102b62dc80ac8b9f16ec61b42af905e209c2d184ad099e09fc180892911aa0abc4b145a38cee12745998ae082f71b640bd44fb813e24521e3c24b0dca1fb403e8c26876716e42e7436797060d2c674429f83fe2d0a140c09f130d01ae0878d8f00d5027e011828109e2027a0d7c1af0ef9027e140809f053e35d40b7427387163522108c3c70305027e14088a10322199c14f80230502162c6a082730b0215ec2ba857f042206346f4811d013e011c1b3829f04e6008c140850b0b450d9e011858b1a82199c2c0821105020a7c139818d1bd215ec08e851303f60d9c16d82ad0f0a38043a484fb0f961de43da85250f110d9e6a085750b02008c21a833100fe0d9c6fa411d927e07f4515893f08e63314454811d0242045c33583b309490dbe0cb836e8ec711fc03a474f8b7215240c88daa87070e0c30846e38a7a36a2364ca6706791a7e1828a0488fb176c3f143bf941a27b41df847d1445199e011864f8a262c1a1b3c57506ce371a31ec1d103b614c46d3462d8c7a10d2246c9d713e508be00c8d1680470a7c14082e103220a04450864f03f618b401182810d9208bc2468dc08c9f0a044ad46378a322f8a124cc2b19760924641462d85022c1c4bc80228b471b240d0821103d60b7a29cc77f0c59126e2dc82dd1b4a1dbc6e4449189520f666ed84a287af1f6418087b280830f5c020834b06aa339a1ebcce316fa0d3c67043d58dc639ca1cdc5b9098238da184c01906450b1611a85c5048d08be13882c480473a5c01141d5987e23ac5b2402380460a04080c899160d032e4e389a307b226ca05bc08d1a15008e1408022812b1e7c3ca83d90f3501065bf83471701008e04a8853053e193c0118095053e162c05b874f1d2e168c13886c902de12442ba8041082635f41708515156216e40c385010a8a37cc2548b06818f0f543e883d70f4d02de01180951d2e031c13886c9123612442c088ab0a2a02dc41a823507ce171422680ff09ea199a063ce97012a0a7c2c5815d02b6053c0c881d50a2a12440658dfb00321f2405b8835045e0f9c080878280d703fc3cc4023812a0a7c73e806b08de126c13886c902de008c2bd8211018e1a7c065839b061235f429c439b812a01ac24d839a8987130c48344fb8f861f2c24187ea83ab14540c0877080d70a7c04a849b0d9208440b780c71cfa09c401180cb0af601ac6be8413061214e434f406b893639a404a885304261b242c08e6f07ce08d42e2857f048e22ac2268211053e05bc0638e7d00d606cc163821b0a2a13ec316893b03aa2d6c0418b668937126c74b87628937025442985091cee37b2109c6370935040607f8da1020102c605889bc8197084c06543d587aa))))) (q (q (q (ReplayFast.packedGroup 6 0x11a61f8846886530ca44ba451f80fa1daa28cc5c503ed0e8622583a086ff2c3410d830509ae19e4291851881831acc239837f01810a0e2c485b90a620a0a28cc20d0fea08a2162c817112e27dc1d087dd08960b144dd44fb860a135a248c44b16190ca602780530651110e2ef8656887f1c34254440f87e21eb219ac46f0c050c7e1f78dac819f033c48742e98afa3a4430d40cf8a22033a162c27709e10afe6318ddb10b509366cf86ef101a0ba455041ff87e2382c7088c59189e0c3416240cf819e1cba0dfc2bb05b5033e13980cf057e06fc0ff82770db507fe1268491019e06fc02081ff063e110c13a850713a20d9a18fc041019e07fc24881bf063e141c20341ff8922033c0ff81bf1abe10fc19a8e11081e2c646cf443f84ee141c21f44918b622c1c0df80cf057e27342e4849089f311dc061811a89d730c404e44bf88e60a8c5d444938bae16c424942739bf2376c6a640cf9c02033c13986da8943171424844938bbe2b1c58683a11041117e2ef872888b30e0c35d40cf8a0e033c126c24d037d112613a82de819f38040ff81bf04e6033c2d88b07087f357c2378df91a9a180c1e1841d07123744406441d9bf235346cf8932881f0fc42d6849486cf0fc41b386a2881b36440064407852a0fc41b3ce4917d5033e067872e84e709d40df425184ea0682067c1bf019e093613a893e813b11cc04e875c819f06fc06785c71b05033e06781ff037e091c2bf8571097e093415081d3027236343d5424d819e01a40ff8247097e0d9a067c1bf0082161c6a38273054611cc49f82dd139a2fd41268251019e364c6a7863084e706fc13981ff0c2a2ebc1b3c1b309f1037e13a80de83ff1cbc48d81ff08de0c441b383f30aae0f8c25443678a5a141c1b3891a83ff06fc0ff83fb83fa09ce13a876c83ff14b42dc8587198a12ec48d8e33037e14442838baf04ea07d40ff81af04e607ec01681a087ab098c44c411d854604720dfc5b1160e06fc42d8c63078614441f143c783fa36aa1d9c2a90e150e86055855915f216d21bbc5df0b622c344558ac708960dda1c4c4a305be048424c43839c922a820dfc90f008216c40df853516062c9428381fd0caa03c40d0828d0a220e0c066838907ce11242ef865716c2023460b43898706243c0df8535160619540fe8507164a03c428881a1051a098c15080410b0e173c2ef86571c96330c2da869d0c4205f41c486b5044a2bd446e4389910635644464383921e06fc39781fd0a0e14d415085870506173c2dc8d910a92394a0dfc511037d0dde2eb83771042242434e80ab163908660208ac8837f08640df85b106eb335422588aa843306fc02085df0bae281c4f08821121222944e482fd0406099c54141bf8b622c1c2ef82190a2206fc4878383080201a42d885d7115635a430485b3104228bc222805906ea28843f48e99051a156c5ee438387e61bbc2ab880d16e6309210cc5b1160e100402085df19860ddc48781bf0a22141c10c43778bae16d448482671149086610c8db719861a74350845f06ee201c410880110322cec40d4377843236dc2d885d7115635a456389091442296c02c837704ce0cb430a8cbf1c020a345ed4219998616c42eb8d690c1210045638a2f1042242402c826706ea16d434e852704320e821bbc62108de23b4566421987a635320dfc72f0432141c288852d1236243c2c383771a8e0e0c2e78467037e38b46f78e408707144410c891b0a0e0e241bbcdb706ed08662d88b070b62144448d8e33121e010410c838307661d3463b8273005a2eda1d9cd9f06d235321c1c50706ee1d3470b8c768433141c2d885af0a2214b448d84bb0b7201042c38383175e351c1d98467035e086403e858307c61dac22c84a48767141c288891b07060e265d7852d097607fa1c1c90f0a0e16c42d7852d123612ec2dc858706ee0fcc43b83890706098c1d98db11c5e34a416f43b39292358c6cc82de8707141c2c885b50d3a149c2d8891b06ee161c2dc85af0a5a12ec1f9887706e20be42eb85df1ad210041d1882086ef14b41b3c46f061a12ec1ea83670d2a124c6e184a086cf0f1464243358bc2177c745844513610c7e2ef87470f3d0bce2f085df11de099c44742d1870a1c7c2358e7307a201ec32342739a8e2ebc18f83ff04e5029630880a5065a209a161c3850e3e39cc1e283b6857f175c73d87a2855f112c20340d78b72035a12fc25f00cd0a961528582854f004c00a84ca854b05044f7412f9aee36d4097429f898221ba033c1350c8900c601880668517177c4a6428987ce335a140c3710be908e623c840c846700cc0fb404180821b2c27d42318b3a05ba116ca41172106f60de89ca8457308c1bb8bbd00f6034c19e416f865a05ba05ec0bd12ed07fe0d7807d07a907d60b98175035d077634f89de818f0fec31640a1814210ca04ac0c7012906ee2ec8e9b087e112c4d6417987a239ca0b8c5df123d057629783b28083010414484fa82b70c1457f8b20829f00dc017874881831c9c03f40b980fa05e2058c79713861e7204fc02d00950106372809f0082020665985d900d7179c4b04041855e027c05882bd054a01040a7815d02b602040358549036614544bc829f01820c8c17481f501721462060c09f01620abc020815d01020a0428a8979053e0af40cb8133057e043a035c0810162) (q (ReplayFast.packedGroup 6 0x1aee0d28ca085d3136417446af8bb2201a039c47900e519365d781ae8717205c1c588968c971504525438b815627da08ec531071605e408e45479c2603a2108c4c10a8e01fc1088500878303b4093418592aa17644a840bd878202f40c28dec8c370a843d8454d8a9a121a30bcb1f10e514fe2ec853e88fb11f43e745a79c92314a2a9c5c705c10ca62a983288b3b123c1df83e70196084c685455381860c4c30d45458a8e3122203c041080e0a546aa810301910f76297838107ba0eda0aec2830546057421441bf854606fa214c93f145607ec15d842906ed101e44c864d080d05be0a4816e89c71f143d187b70dee1f8a24fc301088d121e48a83c18b4e2b4217fc59d0d8221b459d423185fe306413f418f8be20c8411b4103842e127a05ec0bd00a6013400880030026013c0208185099a063c11887130d66377436b86f50d8a1b440b38103040a02a40688c251452089c6fc87170aba187c23d80ed178508c60c782310b4e1fca118c185017a1cc405e81850aa5063e05e81850e261be205ec615031e06141318dd7017a08c419cc0410b46226434f423184c606140c786151bae02f46ee871309e206140208231158e22ac35d81490c963a846444231941227f450289a90a8208c205ec0bd053f05dc63485ab1cae0ce205ec713161a02f4238809081f311c412784990c2e129415c8a40817b16ac0bb8bd518d213342858713008202f444c80f90d86121c4f5829f158e22ac30486af1c322ffa14fc4c10a8a140414f83cd07822ada243c467090e35ec27146c398d2093c30b82b900fd041e0a48106846327f444288430462279a35dc83d108e1bdc42b46af87d610f43744693829220ca337c4ad1451192e4e58ea11445191e37b8a128c2b15344c34231829208c22cbcd8d04ad120641f814910f9111e2238597065a120462545b3898e140a0c7c263031e11bc0488dd6831f063c2a6c279160d032e0658a3d1222271a22fc9491c61047e349871f172e19bc08f86ae837b06f452e418f8e262c120c2c54d03da06140c785b3099a000c009804102ce1acc13980110c2a0344380845e8c2b01043598a7f0bbe1334001801302ce013c36786d50e2a1b0c379814901da31322a6c71b0309063e37e81859c02098c487854d0e5e02442e4847105c209cc0c780e68123128c2548e5701ce02440c245e9951e11c45c88e030c1a0f7472b8e1d00fd0ce668d83388b2b2c344108a211a96254a2b6c03502cd1536487826311321cba28bc21502e6257a27cc57b0ada2fc225fc05b09f10b060bb82571a361ffc1608ac0867310d419c807e86eb0144396404780b6055c0238313018600ea12ec21502e60972194ca7715310bce0e98139034107b630a890e83130174487417982f205fa02ec04100b904762368d5b065101760a7811d07aa017208ec2f300b902ee6cb82da80bb0dd42c4814f03da1cbc02e8c63075e0ec40078cc480bb0dd4397814f0b1207b402b82a3151e017405d8cc5009603640cd849a817712fc1ba872f029e07b42c485bd023a3a64151815d151e06240cd82dd1b7a1dbc05d8834897f1cbc0f68a8f099a17a202ec0c300b90f860fe845a86eb0dd4397437f8ade2b921bac14f03da11e41ba80610a6e0a8c6ee88e116050dd60f6814f0b620dfc63183e106e90dfe564837f0d3a38a46b4437f8bae16d42ca837f1059116e1518b3c857f05b460d812683db16c45838615029e11cc15f81ed03f612fc22d8377023e128a22dc4bf0d6630bc06083df08b50afe15f814e89d7047c4c5442987e603021bbc4bf09d635aa0f6c14f05462cf4700414f8082175c133890f0082175c0a785df1bba1fa20a7cac9029e175c2ef8909180221820a7c5b10c120ddc0a781ed054205720a7c72f06ee2b2465b85d703da35a42978e2902920dfc2ef869d12a616d401f82f91d322f1469b814f00c639121bfc1490a2d0dde39785df198607b4547837683db01040f642af86020aba0f6c1ed0801041e0838a8a83db243c2eb81ed04cf2b241338d2683db175c56481ed0e5d0bd610288b683db0dfc23782730286177c2d889090e6a080c59c87110a9a189452d86090852393c14184d71bf235343b282f90786171c11a880d05ea07b21bfc273028616c41bf42ab803e0aaa316ce5503ed12de182840a84e7243c06fc72f1c02033c139826309e20e1c316827304c6380432384b701be3774067831d0bae177c2008d69104226840a480591791037e6ee8e130caa037a25bc62d04e22b22058c7a501610b1632587ed153909ce3168e0104e2033c13a82730c8e0b12139c62d1c0209d4278862d1c02377413882730b6212dc563464d88de3a646b38d550d460c1c06480110c9a2c6a162c5d705891a7e13a80e301ce08bc02280d08d2b0a34278462d8c5a3804333c28d0c8f35346fc83c301ce18c602483e28c5b010431680cf0c6218b410c82671c0237742ef88dd11b21fbc41483050c8b02ac0a48b230e3918c62ef8b128c5b033c1c38e010432377425bc5df0bae281c4f0882110c20c1425b46159bba38022f4c5b10a29173e1ef84a68b5f0cfc5d982351bca03222d1c27b09e1147e296851e8b23107c51a45618b9225aa2acc3f512d107862dd85b91a86003409081e114220b5c2bd856f1b11149e2dc8dd900f60af40bb8d6d030e212a290c0351cfd) (ReplayFast.packedGroup 6 0x161c13a808d18ee03342b0889900b604040c08073019d040613a81770a1e002c6ef84bb0a5a07d2046c08702021b04046410182ee021c13a80cb08de030403a8087020200ea0bac383161e06d2080ce4904ea032c23780c10682143c0bb8187030236ec18a80d302020c6c20884dd09b20b0c082c22b0369040648d84590369032e28782750016084c360809381960a2201dc0870a22021c2878275001600ec63b8c0f0126040422140938a1e31dc0bb817502e609d40058e951132377c25d852d035e016e02d81fd02b2249a01dc173010e024c237803b020a048e4a780ce807709d4043809308de03040bb807504ea021c049846f018205cc0c3844904a6095423785870302253c034803b09b20c6c610403b807600f2082c15f02c1024e28782750016084c36086ef021202360c080ce810f09d40828123043a06ec04381050246023415c82bb07be067413a8513001624fc0ec827500163a5460380931819096e13a800b180e36cc100c085118906ee1008b10811b09d40828899010e0414091820116220aec15c83df04ea144c00581bb08862d740468c0c8377002c28581ba8403048c082808704ea080410ec899019908060bb82750a26002c44c81bb03b3110c59a8c0e83773a543f087b50f121f6c3b487c307d608144c1816c824709d408280870246095c15c81ba824704140438175024606ee15d82c68247061c13a8899024619fc5a481730ada05dc0ba846f0a2636ec72383df00fe034c1a0830f04b631e42ab877d01be06d2091c46f154e33cc2b983f7062609744714109891e0efc66d41058c9e021a05ec2750cfd021e043819d010e041413a80bd05720b842e482010951021e0828275021216ac12e80bd0c360e3c0bb82bb057209e40dd824f042236bc09181d9094e021c280412387a2048a0dfcdff0ca106ee13a861b0b5609740bb800b05c224fc0d081671572001401a8e410d5a3782084c2790a29041613c8104817b09e41098275001602f43758be1010631b2082ce850a2902f613c821304ea002c6bf406f8cae2bb42a0874480db012c54b8bca8017010424381bb00da141c005806d0a1202f4544872280db098c084806d0672168c19a406d801606fc71981090d6609e40368053083a1cd4008800301a201c40378551009a013c36b87390e0e295408286c4837f04246ee800b0d6609e40018013017a1c8c0b380df151e1452084cbf704f204220ddc00b0376143c35e41bb801602f439287208017010400541b588fe15246b88651030a182462d8c7c82cb0ab4006415d8b0e01ca07dc0fb16a504762218e9481f71c641a7835519ed03e672486e6808b03ec0ac85110a6a07f4500805f01f222f404881a10a2e1a3402240f9964a05cc0ba81b50b0e16e425d82cf02ca1f1a07bce11065e02ca048c5ad17a9002e048800b1bba375a048c0f70a22024207bc54d0016098c048850f01f211cc07b40f98016024407c850f04c6245407dc535054207f45928a010cfe20e433682cf1b1903e62a680910a1e098c005847101ef2454060c53502b2161c59288bd0bfe34fa048c0bd076a1f6202dc159019e14d428381fd164a280445e859d1b76016c0b9817508da0ffc36481b501ee12ec08e801c8017002c487815c80170f2c30a8263001622642d18517053e03ec34f400b88521444214861504c60574048893f037e07ec00580cf06ee057c0a883ff0181002e12781fb0546161c0398a410d620f240c3819d0015024630a83cb02ba098c214809101f238e40678143012216c466085d70bbe165207cc61507960574131809101f206ec2f440f98c2a0f2c21482630a0e03e40ae80910b1e16c466085d70bbe2c342ca86091042296c51083eb188a087435c4429817a0e1c0ae43cb9c0205721bec75f00fd0b1e2378b1a84df12ec326891a808b14cc022801d0616065c123415d82ba121a07dc46f01f5057630a826304de057428880a3913225e4283833506723a5406680a30ca20b1c03488c4858f35c402c82c58dfe277a051c8990a0e0cd419c80cd12f23a542c384710a660b140aa847f0a922aa42e580a317f231f432880ed030905562388533113212ec64083dd02aa39cc5ba83a709510576137826312f210a203ac2a31456143c0ae80748587032400b863884df09bc288826f0a2602f41318a4d09e202f41da426f8c2a0b1c131823f0b4e1c4c137862f0c9218642c3850701220df416183a38b7214b4662437d8e26024428386bb0796271c42f8a1f1146207c5328a5913be28144a88599065a0bf421e8bbb040a312c5f98659090612cc25a845d06fa0e8a1e5c5d91396288c50489e3037a0f2a35dc71301f20b0e23f82c308fe229c5118a5d1412255453181bd154a0fac10284b30d210b0e50c85d910be287c4518a5914be28144a884b3034a0fac1028a71080903e6299847109760f7416181f518d203e230cc5a70e2610a605e8a50812311bc0484075885211fc03a86188b4f1b0c28787eb0a1e37aa18ac50f0a0e14cc18a85a716ea0444367847f0a9206cc35d85d91396288c52e8b45065a328235dc9c710be287c52c895114be0cb435d46cf8a660c545ba84bb0c711b0e05e8279076a29322a3cdb30a8d18e60fa8639035d118625d877c821302f4084431988c22c020aac155003a321c18c891a8d8315640928d13169d))) (q (ReplayFast.packedGroup 6 0x100c0da81290aea02a434c858d0a1225e410180ab0a26143c071874300de0bac2568690850b09bc44c8285015625e43574285825215d4054869912f20a22137c1290aea02a434c889304de25e405585d9100e0ed43e0426f8bb209bc05582850a26143c1da81d9101e127c40a42858806144c1bb850f0fa20f5c223426f825215d40548699112506d61428279036a09bc16380ab0cd10b1e1dc828504f20b1a0dac899076a0a1413c81b4877304a42b980a904f22a9c14285db186509be13c81290aea02a434c826f050b04a42ba80a90d3209e4435857312120ee43f880ab11be2a9c14243b984f21dec1dac2a31c42039a024ce01121e0a346fb84451c02039c0248916849b26046fc8d4d12660ce458b824c875305b418743a391fa0cb447243a19516227a062cd2501890e6600b8011176a032a1c7c04d176a19521c1c78b0bb21e1a1bbc3250f45049609280ce81631b4c1a280b0852311cc6984255852209521b7c2a9097d0d5626085b2869f11c41ee41818b6206021a0c27b0a2d0ce64c0841c86533a6423443258bb2076218ec3a113e10c6e37b89f0862b0fc4194424184c60902187c9450bb2250207ac2a301ea02ea08fc11f10550c2634b80ce85871f9429e87e284ff2b5457e827e83030b0c0c042eb838e1d14196874085c312f412342db8b0e14a208fc11f11ed0b562ac8bd885a316641f58bbe852f0694105859f096614f458084ed052d0b3e0208866858f176446e42c3801601743b0429f89c61f72144c5d9111106060208180809f013c3bb41e58b0e322a08cc4790552018408c81e482cf004c028800300a6059c298833a8503179c484426f8bb2219a12ec44f0751096e237831c8423010406441f598ca02245b4819d011e31fa04bc0970419046608c81a31741071e39f8796804314d42bc85b90ade15dc2bd85bb0b82141c0ac85490146054c0068b59074e00840ed41538af615bc1e38dab057a149c315400f8a6a161c154847900c22fc42b584f906fe15dc00781590145031623b80c502a5042e231810a82ab161c1d1411d83460a0422b40df94b2176452e40a38b0e091c2de858280e3246c2838548809f1d9c132878e808b17dc02685f88077010c073401584ea01042dc81f505720aec00a804f007625e4022824f0916047403885cf0a2901c60fa82bb009e01042dc801500760114127811d04ea07f444c82d5057214b428880a3012611840e380de808b01042dc8015009e00ec0fa82b904ea24fc2038071097614b42888507008a1df40aa892b04dd01c613a861b00e104762d6811c80e301042dc8015009e00ec2d681f505760ae403f8071023b13040bb854480e309d40fa82b90576005402780410b7200ec49f840700e201fc4bc80cd023a1454108834104b60682108c48b0dbe0cc42e28afb0ef901c603f848b0b5a25e449580710a2a0f7c36f833106de11c435582eb064901c60bb8210809f1acc0018041002a0044064804d009e09d400586ad0d8d00560fa82b904ea01043898ddd04ba004c00180530d6638cc0b38289002a309c29782731c690056719807100a6013400a800300a2002c69486050a1614bc19083e304e60e64381428980e2014c02885530c0a309a12ecddd03ea0aec15c827504ba0a242a989d10952309c1e2807e851309746ee81f505760ae4144891914820f7c2508c26851307d415d824f04ba377415c8289184e0f44253428984ea07d416a85c50c1909760fa82bb04ba09d44e882b9157612a212ec1f505760ae41278abb0792129a0fac2750cfe0b6c2e38275162231e474281f484b309d43534081810222aa119ca730d810206040823303b2008c65a425593a212a2119c263046625e40dd42338a1207642f281d9083e08cc6998263010207647528c0b025215cc23788351a9a37e41e180e704a706741c48b871b3d08ce0ec823303b2020412982030b420fac2ec802313821e8c2878ddd13761204432425380161052119c5d9135508ae09088d683b327240ec87fa843b0694109c5f302d907664e488c30a1e26dc4e4866b12ba008c365887b11a2080c2cd879f14f61fcc74181bb0ae626fc6ee883b0292219443983eb0cf2269c2918b3f154d06ee4d785d9135906d62ed8772836700e411941af809a014c1dc418180161d620bac52f05a1057e2fa851f1255054605580ed1cda2b9c33d411f8292047a091c3eb082d024e2c38092823f0104434410989ea24c2082ce030f7504061f5815a81a726dc2ec89ba8197001418440c193de08da049c5331a3902363d9843d0f8101d6463811080e722bc21d406d8f461f8c19687c480b70f142a7403b810e144413a800b00b601cc01d889900d900ee13a8073010e016c01d8aad011a11bc0918d2b00e90236270883480eb161c13a81a1019e14cc34b8b8504b101ce5fb808680db03340ec405b84ea021c01d8aad00e6002c287805b18ee22640668e95181d016e13a808700762ab4039805b08de01b2039c50f04ea002c1098507012604246ef84bb023d016e13a80870076032c287846f01822ab42838075062a016c0a8815f0322136c26f84e11b7600f406982c31c9206cc082405b84ea141c03a850f08de2ab40d081fb00b601cc6ce817480e712ec29681af0dc2381202dc46f0b0e2ab445984dd170a095a01dc18b010e144401d80870a1e) (q (ReplayFast.packedGroup 6 0x28cc0da89f280db0be402d809500de04a42c6850912f209e4256806d1212186c4148b4d02921c74514867d0cf2148c11382070e3a19e4272814911ca12b428981d90746070c277816b0c16184c0d581c5010a0702036c203012a12b417c806f00da2c7c269406d80b6080c04a84ad05f201bc4bc81490c362114430875505a221040da85db1099016e2ec851300da01cc3ea89790a12016c65f806d00e60ddc04a81290ae60f6c3e2832d0882340c1f38687074e125c1d682e30f72341a039c0af033a01b40398203012a01bc094856f0bca02e42a985eb109e143c04040b9833a2742057c5e500e6016c0368979025201bc04a82030ea615bc28482790172143c51b80e90c2e05242098143109e0a840fe89890bda0b62041c3991bc9020651b81490c2d01b64bc850900b632fc03781290ae62264040806d033a020c0e381b50d6e0954090893313a2143c05783691cbd020e69580f080db020444c89790a12016c65f8073043601bc13c80e701e200dc064801700da30ec6678243048a33a40f58c928103226402d821b0a1e02040da80e7019600b40688d78810304a42b885730436016c287889912f2142469d846f0b5e159425184a9170e0ebc0bc874b07061d5c3ee81070fc901ce287897904f223a402d82f9012a23e425684cf0cee119428988d300e623cc2208d0e80e7025413c88f9095a016c17c84cf0ce2106c094858d12f223a428988d3065a13bc0b48967120a01cc13c82530ef501ce04a827911f212b40378073145222ea039c143029206840fe882c80b70254094857312f209e402d85d911d2143c47c80730a26234a039c07311e620d437b88de80e708c446d86f71cde237a02dc5e50a26086c03980e50bb2016c040809500de04a42b9850912f202c405c88990106033403a8d3b01e301b460a4083833a226404080950a1225e413c81c704a6377445a826f1b66020c1968a1d10920a5c49b408398ea020c5f740e584361424094809500e6016c04082030ae625e42a0853d016202e444c80e504060b0c2878dd30f6e1f7469d874b0f8a065c11d8833029235ba072c50912f2143c30d8253025a2874525881d10ba10f434940b994260c6c2878a36816306740ad405b8102025403781290ae614244bc827900b602c42a080f10222381c05c8019001214e412281d5022a08dc0728d3a81e302040588081021203c40c381230265061e6f8806c826702045b18b5f048604cc0f58007002e37c43824123830e022c32d4109848a13a461d8b6306ae30d2078c29b0bde0d5c1a88c8c80b7020428489790212113402d81ef03c60b7a058c0b101e23424680834b173903c60788cf906a22e32078c34906ae2e52058ce07017214e41228c3918860d4c62040738a1225e405880f1024601cc703893112762dec1ab8cca824704a42b980950a1e01bc2c6897901a606ec25685d9040609b2078c0b104f214240948571012a143c101821b00de16342b989790a8203c40fa84e7024606ec136c9b5106a26ac13686b4824701bc09485730a1225e403981111c0e00640048939022b039c38240f18a8214ec07880b900e6034c55181151c4a20fa05cc111021e006c05c40b1825215cc28480950a1e01bc4bc819d02b60a1405885410a7a048c50e89c514961bdc09642858a1209e4137c2df1b7a17420adc9d10469048e287820300de089404a854112f21894291845102b6034c0dd81231355056e04a818b03ea13a42a0853b033a010c4bc815b1a76094c51b864713e1094e0ce817504aa071c1e1863082b715541b040b1982232a4695861b08b636cc0428be2812b025428480b10509025604a815b036b11bc0948573106a22644bc8d4d1be2144c21f825282b714240da40958a12056c4fd815b0a1202546ee87de812b056c04a806f0a1225e450b885507d61f7c14489db0a1e29140a4826e8513142413c88fd012a04a42c6817514a6143c54a8a4482b7143c04a806f02521634284897904f2176450d88ff13fe291c1f582030fc6056c2578a5702ea277413781491bba21620bac97901ce226409485710a1215942388175069e06741c4415b82b6362c4ee8301151e2702142ca3b0bb228e204ac041012909be1828bfd096d02c62ed80b0812b142404a41c789461b6c4e84095838e2272037c06f0152038a037c09500de04a42ba80a90d3214243a2889908f9071e2ec889a836b1f8c2ec87de812b02a4094857300de14245538095147602c62f28a5a812b02a4094857300de142455385d90bb628e2037c97900de06d409480a90ae60254553853f02c5025630389e880df06d4054806f025215d434c857315b22a9c449406f836a02a4094857300de02542f889f0812b02a44bc8509025215cc0da851300de038c1f389f10dde08dc2478cbf06ee0cb404a87b91a0901be2878513025215d405486990ae62264553806f04de195c0e386d3016223ec576406f815204a42b98aa71132143c28985750d321634284856501c601bc0e386d302de1cea137c51301d206744e883d904a906d60da826f01560a144bc880b076a1f12142c40304de02ac0da81290aea02a434c850912f2144c2878285076a0a7a142c40310061bdc1c5426f836a04a42ba80a90d3225e444585130a1e21f437b8896836b06d4094857501521a640718e26836b0a141f5826f1132) (ReplayFast.packedGroup 6 0x1e40a940af8b7a07f40ed86eb01b900ce057802f0142000c2d6801f07e2162446080b70b8a14dc0f98321006602440fe80bd057218f205bc01f005e09f405b81d303fa0a5458240b7815e000c36684f307e216245a580390b5a3634130402f815e0284017853707e2000c2de858911822d0413e8b06815f028413e8514805f00e400f802f016e02bc70880c300061b3401c80a109960fc42c48d388187000c05786cd016e131428140b7800602bc2d68589018d02be04083f1015d020600f8ad30142000c2d683f1086a1a3c17383cd18b20c8404085bb03c224940e981e715560484116408187e2162436684f715d20202057c5bf046900be003802f03ed02862888159000602841f882db03fd02862df8bfb07e208d4186850707e214ac707405381020322004c4cb00ce001c22f400384fa000c3528053015e028400440af8006085401c801f07e235740738235071e065c28c40a18072014c29081fd1229014e13a80031d1900260018217041e0fc438240038006085410b8009009a02ba004c003042e083c01c83f100121ffc14a88b10dba03246ee85a304f60b0419a40098006085c10a85ad07e20024731801c8013014c01c820f042a085c0048003003e014413485a30c52032435185c503ae06440fb4053842a00e400f853502b207da004c3f10bfa11d429b88f105a9000e10a80390006007c1f8853700be393401a81f680070024001801f07e22ecc2e284770366103c352838d0c5900e601c8215042e02dc0508053003a0bbc70840a18142007c2c480c308263592061c531007215fc19d8051016e085410b801d1c160bdc19b8178816f02842988037005e355405b85fd08ea1ef41de838107c902de0508039006e00d4298857f005e02dc5e0802900120fc40618e5902fe383c19983311ce1030e01c80a1006e15fc05f80b71aaa00a40048377019610dc06140cb87ce14c40bf8a9b08990286298801f1c1a384401c80a10afe0fc47268531086e05fc3ad86a48187370c21c40c186860de419d40b78a623a72058c5310b721902050c039042a085c00f853101622b4c00e80a10072085400f853101622b4c06040b1807215fc02080b7016102e618386a4816f38cc0b340b1807208540608039042a085c057c01d014316b41f88e62812b088c4494039812a0fc401c86a50b721b3426385ad0b1210d41aa833101060c4c2b187f901ad00e604a85b90d9a131c25d801f07e21a940508039031e020c05740a1812a1a941f885310b5a007c2c48ad30142020c18980d681430e6c11780a0815f07f41768aea8143025429885ad003e0fc42c48ad301ae09d40fe823b006627440f94095812216b402085b90d9a132426380a103fa007c1f8858905da02cc06b80c30129028605a8081012209642d68328812b14c417685b91c922bdc5e380c8812309f448a408181060202046c275020502060408041019a104c10b8041019a16241b385ad1aae0ff400c810304ea0044002801701420f340bb826102422af469c40838b5a0d946ab408184f602440028017002216b46ab80a1079a06c2039cca319720b34635406f847a00b40b0406d91ce1644511405b851e016a032c06f00d9018e1f886a5086a0a64219402580c6019400f802480df39240668c59119901b638780cc80b7010402d8893012a016c039850d00da225c25689791116389c03781b5151e221c080888080db1764036407380da176402d8e270a1e016c43e889300b6225c4bc888b012a06d437b8ad880db0104036805b1c4d01b6020851300b6143c44a8073113e2294036809503b20bfc44981b5110501ce02d80730082143c44a4073808201cc02d889280e70254256806d00b601bc0da81751106040443f406d80b625e4020888880b725e402d80810106144c287806d03b228544f2830100e622646ee88070c8a2112039c97900b6058c036c0830102016c04a81290b1a1424289850f03b201b4039843d13e2039c6ee8253108204b40b7406d8a26020c040850912f2023403688b5038e27c2036c05b0106143c04689f3012a144c0ec832d010201b4284827919ea26844f880e702ea0674137812d1a11023604a805b0a260764196850f011a080c041808100de1ccc058848d015e3054561889901ce071c6ee8471169206740cb82df10a210fc11581b8815f016c2878a4f0a2602042848979116a071c05740b1810201b402d850912f233d445a81c7035233fa046c08300da016c04a81290ae214244bc82791212239446e85130a1e076447a83a3087a0c0413f82ff19ea236448087ed12622eaa041c06d00b604a42b989790106144c0ec4083906a203424781f91cde0d1405883e7010602dc5cd408381060d5c1a98b98810733f41ac8b8a810301b402d821b025215cc28489790a2607640408835046e39bc40686ed01620f9c0fc848f1c92044407d408180b6144c0ec8979011a016c28981d90a1e01b410d806f0102226406680ca8103016c28981d90a1e01b410d806f025215cc284897904f2020405c808301970f5c60940b98a26076445a8d2d089a06746e98d2b04023022041c0cd08da03d419e408183b207e424783d719fd01b6036805b04360254037850912f2144c2878cbf01a62854527832d0fb2020c0398c15010202be2ed8a32810322640da8e3e80e725e450a8441087a)))) (q (q (ReplayFast.packedGroup 6 0x1fc34e86350c421a6c08c816d0056050425585710122201407687bf0142049a015c173047e068c340809901da20141958193033e07d200ec18900fe1a7433986bf02fa0374035808f055e03fc02e8b2b00fe1a842288537000611d46298049003a0d8c1e981ae804b062403f869d02fa0374035808f055e03fc10c86210ce6017429b8025028600ac0a68a8b041a00f4496402580ba03c403080fd031208fc03f869d0c42086406e806b01fe1bac13d819d011e009409c81f5025603bc0248115044a082402f411584f607d4035823f1992045462e40ef827209ec1a0859680bf332417d8303039100960c480dd0dd609ec02e806100be01fc34e806b04321884339823f036e0094024818b03ea04ac0778c9b180a315408ac2fb060602640e440ef825e35dc35f860b1d120c0c3098391034e03bc62e40f18432086c06e806b022a11e4238847501e1045602e80dd01fe14dc581818900fe1a740be806b011e0abc2d88b1518a62c2201ec475192e00f207fc5b1122a16e402e80f70e5d033e0fe82a105e502ce217808e815b0a8c23c80ac80bb01746b440af85c6023a02ec90f00ba002c03f869d1c520862048c593063d01166a883a080630bf4035400f88e603fc1f080af03ca003c1d980b3012200c437580cf039a369424d8dc9057201146ea86b0819f02bc28780af001e033c08a40b3815e0ecc007847303ca03fc289811d0a0a033c3b180b2823b0564057c3fb015e32f4147811587c237b2084c43d00d503e613188991229022e180808a81b310f406c40f78a6e11c407b4007800e03e200fc01f01e9041e0a4822882072e4412d84a8820304044b74083841a05b40a18082820317644b840898112359207fc0891a8903ee04482a4815b022405640f9811217ea07bc0891a7d03d604485ca81bb144c06e40f380b6261a06eca8f160d024e06e80cf01e6024c1848a7305d1024e48780dd01e60394020806b0546033c23c85330b62175c2ef8ac7160e2c340ae837f1a42348c661844b12a615ec05185b501261a72079c0dd024a0394020806b0b62124424940f18b62224418e881281d311ac04740e58082175c133408d811235141508537011a2fc4030890d1b0e373c5d281f681c30c0403540a1855a3612047cc6112f6028404740d9951e01aa04dc3051b7e12da047c05b145a175c04d4089811e067c04440d386a601aa047c0d30b862b8a045c50b00d50226044808b011e29b2044c0d314ea022456d40d3833a036406940dd83120e1a06cc19b01cd034e0cd819d01a629e40448ade81af090c5e740d38b16161c2c280d1830237b2065c0cb0a8614f452740cd94861b8c52240cb8c962922035c1d9064a01ac02d88aa819303fc55984c10ad100c601083b305220b7401880b2818f293440f8c991065030e5268abf12a2326433740bf9cea116a039c28700e60b241658c66817b13a466840938c4205b405484790c6a0a8c04986630756059415f402188e200840f240b98bae24ba03fc90f0b622c1c70082770172039c39a851b0316395c62f807e8173177c0058d15009216d205bcdc50cc203b408e8680816714d42dc8021081902be02e83868143176404d409d971227ba04dca2f0136177c518409b80b63142043c0410006021a048c4731bfa13ac04e408d80c2198a041c0a9023102062ec899080f30fdc1f983f5001a0dbc00e40678572267a01cc3a9112500ce1738810805f3a64583400d803614c4264800c80270144060400d835a0302004c46f160d000e01c800301420024009802f0bfa00cc18380670b760dac006850b0e9d019e0178039000602840048013006616b41f885890a16097a019c61d0d4a300c2df86cd1b9600ca017c009032a019c00480a107e211dc5a385890b5a000c0098079026a00e4017825f0d9a0a9c54c4067805e004c00480a1000600e42d683f10b120204033825f008203e2040c19500f3002c48e80d8805f00240ab802f003e36041f880030b1200bc46085ad0012004c050801f064201e40f9808115ee19d41084079802611dc03c821101030234048407987e2000c2c4802f1182028419086a4805f002c0048197032a0362009c0a100060fc47088e0b079a004c017833700f216ec2df81e1124a2aac11a80f316820ec45c840799c220fc42c484fd188d00be7058e11079a1624301824b0b7e1c22009ce0b1c220f346ae80090142000c01c85ad07e216242fe81df065e019c2bb81e1124a307c72a80f28013028400180390b5a0fc42c4802f00f202040ef800900260d0407b407980f200bc6ae80030b5a007c1f885890d4a08d405f85c50b7e2b4c71880c7129202ca040c079005e384405085ed1bca09a417380b3003a00b4070407987e217f429b8e9f0be20c5c040401380260134153809b0b0500be0178090806701045d140098bfa028400180390b5a007c1f885890d4602e43528c570eea17142df831301062b4c1ce8008805f00bc2fe80a1000600e42d6801f07e2162401980790d9a02bc35180b90eea171400440af807201e401780030066028436682a704e22e8c18a813b18060db40fe825080f300bc2fe80390b5a007c1f885bd0b7616fc56982350ab6003415d82b906fa1252019c50b005f00bc05080390016007c1f880330b7a16fc0f9807903b606740cd80d880f302bc5c7800d1bb2) (q (ReplayFast.packedGroup 6 0x3f470b8d4d1bf22a7c41a8b870195008e04182b5004603a406087af003f01b400c85d9158e04241f582f50052102404c86530d5237142ea8bb9174e14ec0d180b0800301b402280351616082c1f58095122a03a40208695003e042420488330ca619740a48147028a371432f83950a4610b421586b501aa037407a80d7000236541c9411d8c4e127425b8b0c820f14440024093829229ac0834025800a024c5148024802b0ab407480150c1235cc10e8082823706fc6b98059011103ee0fd824f091603ea08cc01f0156006a08ac4530c1103fe06184a281fb016c04a40e98152016c70b8094817b02f466f4017818e03a40f480cb015e005c6f340fb88e2396a035c35d00d503de1ad806a81eb0cac03540f1868e01aa077c34d00d503961a8806a81c70d5c03540df869201aa06ec32d00d5033e2278498819b113c6b5408f867a023a065c2e5011d031e1c2808e818b122404740c3890a023a060c467011d02e61fc808e80a716ec0474037806e014a027c00b009d02c66d88608814b01ac30880a5056229bc41740a796462f5c26a865d0abe2ca2002c00514a1028600280c2813b00142614099800a031a04ac0051bd901b6002806c8127001408f4091800a037a044c0050589021e00281bc810700140c2407f800a326203cc0050e6d01be00281dc80c3001423f405f800a1b4202ec0050dad01460028a1e809700144ef4049800a207a023c00510bd01160028862807b00145324039800a278a01ac00512a900b60028a22805700144854029800a2542012c0051171007e00288a6803b0014483401b800a208a00cc0050c85004e299830b05c1004606580cc801b0fcc04740058e5e00346a6800d000a0044119838680230034008846f07b100462888010801b07b439785d70bbe004400c801302860864006890910c20bd44a98b2f0c3e371400d890f14c2365404b82ad03e21adc3f4401b8022254c00c80130286335410c800d02be0dc44878155104205444dc808f0de2288200cc219001a01fc34e86210bbe254c0b680a90fd209ec07140138a22024a008c005070d003e730808e801b002c0724005800a002c0c4400580ba16c4002800f003a15f42c083f507e6062403f869d0ce6188400882730286135c26882f90abe00640098531001a0304028809d13de00d41118cf310e1004e0c4807f0d3a19cc002801104e6050c268855f0c42010400940198082062403f869d0ce600140088273028613442af8621001e017400c8283012900660c4807f0d3a19cc002801104e6050c00d401384460e82008c18900fe1a74339800f003a001402e82a908ee004c014801109ae0be406283a10e5602a45cf8025039e046a008c05d001e0624266814300321bf40a1801f0056062403f869d0d0a19cc007801d07e6023c2c0857d0af215cc008805d095e347c543806b0346011c4f7817301f500ae00e800f00ba00140098994803f01741f0801e8053017400e85790c82003a012c01d0b02003c345805d000a004c0c4807f0d3a19cc54584d707420be439585e301522d446798985003f0624007805d099a021a009c3f307ea15f4298801300f10036406800c803b003c002805d099a007413981890032003c002801d04e611dc02e82a900fe1a743398089001e26543978aaf0d7d00760a1801d00ba003c0588143001e053c03f869d0ce6135c17c8835029e01fc34e867309a2157c310804101290076020818900fe1a74339801b8c42011200cc1fd06ea0f84043400f8312335403f869d0ce6001402e85b1121e004427d814304e6003c583401188020016002846b0b76017429b801f0032004407f863280330044002846b0b76086410d818900fe1a74342867300ba14dc25786bf15160be40a1851d0bc603d415082ab020100462eb800500ba00442dd85e30bc20c3c07b89228023062403f869d0c4208640b680a901ba01ac0be8ad5000a11ac02e85370b7603d415086ef15c1001607f8219031201fc34e82210c6a188434d823f072e017404780110106001404883ef095e12c42eb85e3103a03b40938457056e0dec324863e800b08640c4807f0d3a1884008863500ba020c0478005000638ac0c4821900fe1a7431a80ed024e0ab42eb818900ba000c3e2818900ba000c6e68130800b062403f869d0c420864008816d015200140be80dd00d6023c15785d71c2a1eda008c219031201fc34e801901521cac0a180ff00ba004400180050a6e178c00d891304ea033a00dc01b003202a40c48011043201fc34e86730d7e0be4257872b003a39ba00dc0ff051500660c4807f0d3a03fc339801b0032004407f8a93051612bc0c4805d000600742ef8934803b15e41f482190436062403f869d0c421a6c02e8593072a087c2f0803901ee05c200cc18900fe1a7407f867315160a2a002c0ff031201fc34e862104320014054816d00220374339801900370be435f828a803311d4014804b04f608d40c58aac8023062403f869d02fa0374035808f055e02e2002c0dd0036001402580110312037407f801b003201742668005064608e413d818b17aa095c74080a68023006c008801708ea01ba00dc043011e0374035818900fe1a84228869d0ce60174266802505f200b435f8cb1003a006c191800300920d7c10c814b01fe0374035818900ba0a2c0b982150286) (ReplayFast.packedGroup 6 0x2b8400484a9000d00460008513000214240008cd7005600440118b768023004c015818b03ea065c63d8011047e00a4087817b04910046000802b000600b40178cd906e6183c69e803100f600a465f8cc70a1e06740088ca5004e02145ef4029800229f40144031821e107c06d8c2a805f0f3c2a74027809a00a43f6802f022215a42a580c90306072c013402f94fa0002016c001005201f453e810e80230044070812c80570004666850f0026335c06f8cc70206261a014ccd70052333407280df16ee027c6634029800200340148b7712f201d2014c001001a335c011c0e3198e25e465f40038012000c65f82f08043004c565401f8252000200ec01315c1006e2cf853d0966037434840198a26000200bc50f000100565b1824316fd004e02d8000801f07d44a180bd084a108c614400d8a120002004c00100b611bc4c3400781e60002002c121019d000648a8001001e2c1c00980090002003c0068b07000a03f441a8d4d130202c433383a7000d004e07e80031bf20314126400f80022c1c237800300ba03f400e8112800b00142888016800b000400282330a29001600080fd0cce2c1a000c04100022b1400740018106003c2ec801b043624545838b0d037e00bc0048d730002004c00280170292022c053401381da0fb410280450c02187c329897f0d06089c205803900aa050c17c84710a66004a000c00f122a2c1c00c85d9001235cc005802b0036086c01781bf161a08140608015016200b40368001020a0fac23d8833081212940a181490cb20f4c002845108ba00dc01c853300d2141c17c808701ed006600785d90036086c48a8093161a2c1c0df802f1ae6327c3138463093a0084044897f002a00641f5801f023a00fa010c471006a00b4251847b0ace030a00ece1b0049003e5838031161a2454074847100822afc01980210a66011c014800f02aa0a8c0ae8d211a4618241bf857b00a606941ea810d04260be41568ba50145003e48a8533005200840238041157e11c40748b0d0092003c0058a8f003a03b402286010c3e194c3418e6d17ae01540a182f900270eec009891b087e097200ec915003a011c586803d01fe008a007c53300520084023847101d205b430f8dc5006a0144022800f0172030c30480eb011d01166e283ed01da02dc022403581d205b4313849d07d6036420440338062010448a8b0d006600a401a8051000a2afc102804b01a2002434a81090131012e1f580e902da189c24e8a8f01c2102a01ac005157e03a404682a301f202b4023807f005218240d28097151a084a019c00500822afc48a80e9161a00a4019885b01f2030c0868a8f01c100ce48a8471002e00cc05980c300c500ce48a8b0d08e200a402083ed0f5e01240768abf01d211541cf86650016188c00480328063010448a8009012a245458380590abe157455f805f01d22c3402580350286089c313849d08161a540184035957e24542838091096618240aa891b0a2225f43a6803480b3017c583806f0286245407e805d008e2afc0258b0d1132151c024803500b21444018874d1236141c038806117d901be55f806f040a00a2037c04b161a011c55f805f122a2c1c074803d044e187c313866108c601bc028801500520fb44bf8dad037e17340aa811480df0fac2cc839480bf24540748b0d00960014037809300822afc03f805f16460c9a049c009122901e608480dd199d01a6123891b095612e430484050632024200fc0ab003d018e05c8431015d003e25d85b9018e003c2fa81e902f204f4031406788ca189a032c0c71ce5018e05c82da80bf0c141138b230c4e127404d405d851a03f201fc107006100de01883a4805f04645854015818203fa004cddd01f9000e01b802f001200fc48a800307ce11bc00b85a91cc9000e001802f0129000e23a802f122a000c58384a31ace37740c680fb002a1ada01bcd4d006d00266f1802f007e002458384a90a360f8a004c02f001100fe01780371d26142c00b8914806700cc0024037805e2c1a019c07f157e2c9c00e402f8066144c284802e8067143c2d285130e1e00fc01b8032807f29f428980410b4a300c2848064806f0fc42d284330ab2169438785130a123162017c5a500c5000e001850f0006382c70883cd005e0c4428384188007010413e800904fa1a8c01b80b5000624541518b071d3231cc6fc8c63018616dc0668116806f1a8c01f80370c3900fe001800b0c3a384417c82e7007e0d046b0403f800a266c02f803f00b9011614e8608806b012c02480790ffa011a00dc01b160d009601284a28037006c48a4025887e033a00fc3eb0815005e07e8ddd0082024407480a10082024400b8ac68037260407e401781d2001407e8ddd095a005c0498d72802f03f46ee8005095a03a4005802501fa377407482030bb2185c0a48044802b17dc090801707860f2402080bf00362cf416b80150175006e03e85c70b920b4c09f8199076e36f430480690236002c5e6863717b9005e09080671152116c09088a9026e0ab423d801701862b1c04e81bf010603b41e085250c76042c586401788f60ab409088a9026e033c04e8017003600b40008d4d001a0ce441a83a70ccd005e04e80b11ae603a401a801f161900560058015158d001e02984c1002e07a428385730b02003400340b18d2a03f201ac00d0182))) (q (ReplayFast.packedGroup 4 0x39c70f8197033a07441158072802b009c0098015004303743c0401580820084004801f0ae60cfc054823505f2004c0028acf0c4a177422887e9007601aa009c005000600340208031005e00d40098027003e381c01f857301ba333c084801d0072002411a833f01ce0be405480430d6a019c035401380820124006802f0062001400180271c0e013406e80e7008600f400a4005804e006400083d3002e00340288007094e12a445a80090182004c6de800480a3005c1e98103000d0056120818b0029013e084801c809b00fc47282651111004e009804d19d233bc0788ce4809b013467380df19c5013606980ef19c1012e02280e68027004c05240498026013a023c0131a6900063658000808b0a4c000403f8026040201ec013057900e6009878e806f004c3c94035802621d2019c01310f100c60098990805f004c465402d8026233a015c013131d00a600989988023004c4c9400b8bba296a001c0130006002c020801104ca2b2a005c0030022002c14085dd0005008e297806480070004284800112f2004c00180190046004400581010052340c06e8013010100a60098931116a043c6868d0b02f6174a001c0010026006401189930a1e263c013810101ba340c65f800319f60384570402792f20002011c019000225e400981010212) (q (ReplayFast.packedGroup 3 0x1042ec802d0066080c00a801b1b7a0f141e18241001d006e27f83e3004a008a00ac549005214f400d8d09084230f2009c00b0012039c2ec80368017179c004c0410026002c0248027009a0024027803d04d6067402540098082002c0248007003e15cc013804d000a000c0068e070026002402b823501ce067470f803d04d601cc21387911762021460e400b800e003400a800b0025005601380130042009c0028003001a381c00a802f0026333c0278a21056600f465c402f91ca01e446e4015803e15cc0028003001a009c7038013002e002411a833f094610fc17c80a9002a23d416788e500ee037441487770d12) (ReplayFast.packedGroup 2 0x47008a00640008027000e002c01f8009000a000c00b8041003e15cc2c6800f00f613fc25180c507de00342ec802b005a00cc25682031b160be407082350039003e005803f001a0374007400d8016002400685d90021003e009818b000a000c00f8571001600fc0068e070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22517 : (runProg 6 (evenMask 217) (s22517,get4 s22517 0) p22517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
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
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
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
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h8 h12 h15 h64 h75 h80 h84 h93 h108 h116 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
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
  have good : Claims4 f s22517 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4999 u120 120),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1235,(R Z5783 u120 120),Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z7073 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3451⟩,⟨⟨(R u8 (R u7 Z335 7) 8),(R Z5372 u127 127),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R u84 Z1431 84),Z6008,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2407,Z7590,Z2407,Z2407⟩,Z3789⟩,⟨⟨Z652,(R Z5503 u120 120),Z652,Z652⟩,⟨Z1726,Z6432,Z1726,Z1726⟩,⟨Z2665,(R Z7814 u108 108),Z2665,Z2665⟩,(R Z4544 u120 120)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5632,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1900,Z6851,Z1900,Z1900⟩,(R u121 Z2963 121),(R (R Z4819 u12 12) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5055 u120 120) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1302,(R (R Z5815 u120 120) u127 127),Z1302,Z1302⟩,⟨Z2193,(R Z7229 u75 75),Z2193,Z2193⟩,Z3564⟩,⟨⟨(R u65 Z422 65),(R Z5414 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),(R Z6112 u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2501 u108 108) u128 128),Z7672,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3862⟩,⟨⟨(R u71 Z751 71),(R Z5519 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1761,Z6516,Z1761,Z1761⟩,Z2761,(R Z4684 u120 120)⟩,⟨⟨(R u84 Z1017 84),(R Z5660 u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6886 u80 80),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z3034 57),(R Z4847 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5274 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1346,(R Z5852 u127 127),Z1346,Z1346⟩,⟨Z2247,(R Z7286 u75 75),Z2247,Z2247⟩,Z3620⟩,⟨⟨Z482,Z5435,Z482,Z482⟩,⟨(R (R Z1603 u93 93) u127 127),Z6244,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u121 Z2544 121),Z7740,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4108⟩,⟨⟨Z859,(R (R Z5569 u93 93) u120 120),Z859,Z859⟩,⟨Z1816,Z6628,Z1816,Z1816⟩,Z2830,(R Z4742 u12 12)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5701 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R Z6932 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3199 126),(R (R Z4873 u12 12) u120 120)⟩⟩,⟨⟨⟨Z293,(R (R Z5311 u120 120) u127 127),Z293,Z293⟩,⟨(R Z1393 u75 75),(R (R Z5870 u120 120) u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2345,Z7380,Z2345,Z2345⟩,Z3733⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),Z5473,(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6312 u80 80),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u116 Z2602 116),Z7769,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4340⟩,⟨⟨Z907,(R Z5597 u127 127),Z907,Z907⟩,⟨(R Z1843 u52 52),(R Z6744 u108 108),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u57 Z2947 57),(R Z4793 u12 12)⟩,⟨⟨(R u71 Z1163 71),(R (R Z5751 u120 120) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2067,(R Z6997 u108 108),Z2067,Z2067⟩,(R u64 (R u62 Z3276 62) 64),(R Z4896 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5027,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1245 57),(R Z5788 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7124 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3473⟩,⟨⟨(R u8 (R u7 Z339 7) 8),(R Z5387 u120 120),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R u84 Z1435 84),Z6040,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2431,Z7602,Z2431,Z2431⟩,Z3806⟩,⟨⟨Z663,(R (R Z5507 u120 120) u127 127),Z663,Z663⟩,⟨Z1743,Z6456,Z1743,Z1743⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7829 u108 108),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z4596⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5636,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1911,(R Z6859 u108 108),Z1911,Z1911⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4824 u12 12) u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5219 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5831 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2207,(R Z7250 u75 75),Z2207,Z2207⟩,Z3570⟩,⟨⟨Z440,(R Z5418 u93 93),Z440,Z440⟩,⟨(R u126 Z1546 126),Z6168,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),Z7696,(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩,Z3880⟩,⟨⟨Z811,(R Z5532 u93 93),Z811,Z811⟩,⟨Z1765,Z6536,Z1765,Z1765⟩,Z2770,(R Z4712 u120 120)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5670,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z1954,Z6891,Z1954,Z1954⟩,(R u121 Z3058 121),(R (R Z4856 u12 12) u120 120)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5284 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1358,(R Z5857 u120 120),Z1358,Z1358⟩,⟨Z2254,(R Z7296 u80 80),Z2254,Z2254⟩,Z3663⟩,⟨⟨Z487,Z5439,Z487,Z487⟩,⟨Z1611,Z6260,Z1611,Z1611⟩,⟨(R u121 Z2551 121),(R Z7744 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4196⟩,⟨⟨Z882,(R Z5577 u93 93),Z882,Z882⟩,⟨Z1820,Z6652,Z1820,Z1820⟩,(R (R Z2872 u120 120) u127 127),(R Z4749 u12 12)⟩,⟨⟨Z1105,(R (R Z5706 u120 120) u127 127),Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z6951,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3209 126),(R Z4879 u12 12)⟩⟩,⟨⟨⟨(R Z297 u72 72),Z5325,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1401,(R Z5964 u75 75),Z1401,Z1401⟩,⟨(R u126 Z2380 126),(R (R Z7440 u80 80) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3741⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5480 u127 127),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u65 Z1692 65),(R Z6328 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,(R Z7778 u108 108),Z2632,Z2632⟩,(R Z4360 u120 120)⟩,⟨⟨Z917,(R Z5614 u120 120),Z917,Z917⟩,⟨(R u116 Z1856 116),Z6808,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u121 Z2951 121),(R Z4797 u12 12)⟩,⟨⟨(R u71 Z1171 71),(R Z5760 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R Z7005 u108 108),Z2083,Z2083⟩,(R u64 (R u62 Z3280 62) 64),(R (R (R Z4902 u12 12) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5040,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1270 121),Z5800,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2171,Z7136,Z2171,Z2171⟩,Z3505⟩,⟨⟨(R u8 (R u7 Z343 7) 8),Z5401,(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨Z1439,Z6060,Z1439,Z1439⟩,⟨Z2449,(R Z7608 u108 108),Z2449,Z2449⟩,Z3835⟩,⟨⟨(R Z699 u80 80),(R Z5511 u93 93),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1752,Z6476,Z1752,Z1752⟩,(R u116 (R u84 Z2708 84) 116),Z4624⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5644 u120 120),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1921,(R Z6865 u108 108),Z1921,Z1921⟩,(R u57 Z3020 57),(R Z4836 u12 12)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5231 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1326,(R Z5837 u127 127),Z1326,Z1326⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z7262 u75 75),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,Z3585⟩,⟨⟨Z469,(R Z5425 u93 93),Z469,Z469⟩,⟨Z1557,(R Z6192 u75 75),Z1557,Z1557⟩,⟨(R u57 Z2515 57),Z7704,(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R (R Z3996 u12 12) u93 93)⟩,⟨⟨(R u1 Z825 1),(R Z5551 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1796,Z6568,Z1796,Z1796⟩,(R u126 Z2807 126),(R Z4724 u120 120)⟩,⟨⟨(R Z1073 u93 93),(R Z5690 u120 120),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1963,(R (R Z6902 u75 75) u80 80),Z1963,Z1963⟩,Z3071,(R Z4863 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5300 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1374,(R Z5862 u127 127),Z1374,Z1374⟩,⟨Z2310,Z7329,Z2310,Z2310⟩,Z3675⟩,⟨⟨Z491,(R Z5451 u120 120),Z491,Z491⟩,⟨Z1623,Z6284,Z1623,Z1623⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7751,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z4248⟩,⟨⟨(R u84 Z894 84),(R (R Z5584 u93 93) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1827,Z6672,Z1827,Z1827⟩,(R Z2877 u127 127),(R Z4775 u12 12)⟩,⟨⟨Z1123,Z5717,Z1123,Z1123⟩,⟨(R u71 Z2023 71),Z6974,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u64 Z3221 64),(R (R Z4886 u12 12) u120 120)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5345,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1421,Z5980,Z1421,Z1421⟩,⟨(R u126 Z2388 126),(R Z7454 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3775⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z5492,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u65 Z1700 65),(R Z6348 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2642 116),(R Z7793 u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4392 u93 93)⟩,⟨⟨(R u84 Z944 84),(R Z5624 u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1871,(R Z6814 u108 108),Z1871,Z1871⟩,(R u121 Z2955 121),(R Z4804 u12 12)⟩,⟨⟨Z1182,(R Z5773 u127 127),Z1182,Z1182⟩,⟨(R u121 Z2112 121),Z7054,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3326,(R Z4965 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5048 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1282 u93 93),Z5809,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2186 u108 108),(R Z7176 u75 75),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3524⟩,⟨⟨(R u1 Z392 1),Z5408,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6084,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2453 u127 127),Z7643,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3854⟩,⟨⟨Z703,(R Z5515 u93 93),Z703,Z703⟩,⟨Z1757,Z6500,Z1757,Z1757⟩,Z2735,(R Z4648 u127 127)⟩,⟨⟨(R u84 Z1013 84),(R Z5649 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1925,Z6875,Z1925,Z1925⟩,(R u57 Z3030 57),(R Z4840 u12 12)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5246 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1338,(R Z5844 u120 120),Z1338,Z1338⟩,⟨(R Z2241 u75 75),(R Z7271 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3594⟩,⟨⟨Z478,(R Z5429 u93 93),Z478,Z478⟩,⟨Z1584,(R Z6224 u75 75),Z1584,Z1584⟩,⟨(R u121 Z2535 121),Z7734,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4044 u12 12)⟩,⟨⟨(R u65 Z849 65),(R Z5559 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1808,Z6592,Z1808,Z1808⟩,(R Z2821 u120 120),(R Z4732 u127 127)⟩,⟨⟨Z1077,Z5696,Z1077,Z1077⟩,⟨Z1974,Z6922,Z1974,Z1974⟩,(R u126 (R u121 Z3155 121) 126),(R Z4868 u12 12)⟩⟩,⟨⟨⟨Z267,(R Z5306 u127 127),Z267,Z267⟩,⟨Z1389,(R Z5866 u120 120),Z1389,Z1389⟩,⟨Z2332,Z7340,Z2332,Z2332⟩,Z3712⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z5461 u120 120),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R Z1654 u128 128),(R Z6304 u80 80),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2589 116),Z7762,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4316 u93 93)⟩,⟨⟨(R u84 Z903 84),Z5590,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1836,Z6713,Z1836,Z1836⟩,(R u57 Z2940 57),(R Z4784 u12 12)⟩,⟨⟨Z1127,Z5741,Z1127,Z1127⟩,⟨Z2044,Z6993,Z2044,Z2044⟩,(R u64 (R u62 Z3266 62) 64),(R (R Z4891 u12 12) u120 120)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5351 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1427,Z5990,Z1427,Z1427⟩,⟨(R u126 Z2394 126),(R Z7518 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3783⟩,⟨⟨(R Z646 u93 93),(R Z5498 u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1712,Z6404,Z1712,Z1712⟩,⟨(R u116 Z2647 116),Z7802,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4464⟩,⟨⟨Z969,Z5628,Z969,Z969⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z6844 u108 108),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,(R u121 Z2959 121),(R Z4811 u12 12)⟩,⟨⟨Z1210,Z5779,Z1210,Z1210⟩,⟨(R u121 Z2121 121),Z7067,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3427,Z4984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5001 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1239 57),(R Z5785 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,(R Z7081 u80 80),Z2136,Z2136⟩,Z3454⟩,⟨⟨(R u8 (R u7 Z336 7) 8),(R Z5379 u120 120),(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨Z1432,Z6012,Z1432,Z1432⟩,⟨Z2413,Z7592,Z2413,Z2413⟩,Z3801⟩,⟨⟨Z653,Z5504,Z653,Z653⟩,⟨Z1728,Z6440,Z1728,Z1728⟩,⟨(R u116 Z2694 116),(R Z7823 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4548⟩,⟨⟨(R u84 Z1001 84),Z5633,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1903,(R Z6852 u108 108),Z1903,Z1903⟩,(R u121 Z2964 121),(R (R Z4820 u12 12) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5056 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5816 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2194,(R Z7238 u75 75),Z2194,Z2194⟩,Z3566⟩,⟨⟨(R u65 Z430 65),(R Z5415 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1542 126),Z6128,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z7690,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,Z3866⟩,⟨⟨(R u8 Z772 8),(R (R Z5520 u93 93) u127 127),(R u8 Z772 8),(R u8 Z772 8)⟩,⟨Z1762,(R Z6520 u108 108),Z1762,Z1762⟩,Z2766,Z4688⟩,⟨⟨Z1023,Z5661,Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),Z6887,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z3046 121),(R (R Z4848 u12 12) u127 127)⟩⟩,⟨⟨⟨Z141,Z5275,Z141,Z141⟩,⟨Z1347,Z5853,Z1347,Z1347⟩,⟨Z2248,(R (R Z7289 u75 75) u108 108),Z2248,Z2248⟩,Z3653⟩,⟨⟨Z484,Z5436,Z484,Z484⟩,⟨(R Z1604 u127 127),Z6248,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2547 121),Z7741,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4112 u120 120)⟩,⟨⟨Z864,(R Z5570 u93 93),Z864,Z864⟩,⟨Z1817,Z6632,Z1817,Z1817⟩,Z2836,(R Z4745 u12 12)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5702 u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),(R Z6934 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3206 126),(R Z4874 u12 12)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z5312 u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1394,(R Z5871 u127 127),Z1394,Z1394⟩,⟨Z2346,(R Z7392 u108 108),Z2346,Z2346⟩,Z3735⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),Z5476,(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨(R u1 Z1666 1),(R Z6316 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,Z7771,Z2611,Z2611⟩,Z4344⟩,⟨⟨Z908,Z5598,Z908,Z908⟩,⟨(R Z1844 u52 52),(R Z6757 u75 75),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4794 u12 12)⟩,⟨⟨(R u71 Z1165 71),(R Z5752 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2079 u72 72) u120 120),Z7000,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,(R u64 (R u62 Z3277 62) 64),(R (R Z4897 u12 12) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5028 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 Z1248 57),(R Z5793 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7129,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3500⟩,⟨⟨(R u8 (R u7 Z340 7) 8),(R Z5389 u127 127),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨Z1436,(R Z6044 u80 80),Z1436,Z1436⟩,⟨Z2432,Z7604,Z2432,Z2432⟩,Z3823⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5508 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1744,Z6460,Z1744,Z1744⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7843 u108 108),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z4608⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5637 u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1914,Z6860,Z1914,Z1914⟩,(R u126 (R u121 Z2998 121) 126),(R (R (R Z4825 u12 12) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5220,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1319,(R Z5834 u127 127),Z1319,Z1319⟩,⟨Z2210,(R Z7252 u75 75),Z2210,Z2210⟩,Z3575⟩,⟨⟨Z459,(R Z5419 u93 93),Z459,Z459⟩,⟨(R Z1547 u93 93),(R Z6172 u75 75),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2507,Z7697,Z2507,Z2507⟩,Z3881⟩,⟨⟨(R u1 Z814 1),(R Z5538 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1767,Z6552,Z1767,Z1767⟩,Z2771,Z4716⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5671 u127 127),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z1957,Z6892,Z1957,Z1957⟩,(R u121 Z3059 121),(R Z4859 u12 12)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5288,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1363,(R Z5859 u127 127),Z1363,Z1363⟩,⟨Z2256,(R Z7297 u80 80),Z2256,Z2256⟩,Z3665⟩,⟨⟨Z488,(R Z5440 u120 120),Z488,Z488⟩,⟨Z1612,Z6268,Z1612,Z1612⟩,⟨Z2556,Z7747,Z2556,Z2556⟩,Z4236⟩,⟨⟨Z884,(R (R Z5580 u93 93) u127 127),Z884,Z884⟩,⟨Z1822,Z6656,Z1822,Z1822⟩,(R (R Z2873 u120 120) u127 127),(R (R Z4750 u12 12) u127 127)⟩,⟨⟨Z1112,(R Z5707 u127 127),Z1112,Z1112⟩,⟨(R u71 Z2019 71),(R Z6955 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u126 Z3210 126) u128 128),(R Z4881 u12 12)⟩⟩,⟨⟨⟨Z298,(R Z5326 u127 127),Z298,Z298⟩,⟨Z1407,Z5968,Z1407,Z1407⟩,⟨(R u126 Z2382 126),(R Z7446 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3756⟩,⟨⟨Z599,Z5484,Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z6332 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2634 u52 52),Z7781,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4364⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z5615,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1857,Z6810,Z1857,Z1857⟩,(R u121 Z2952 121),(R (R Z4798 u12 12) u127 127)⟩,⟨⟨(R u71 Z1172 71),Z5766,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),Z7008,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3319,(R (R Z4903 u12 12) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5041 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1271 121),(R Z5801 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2180,(R Z7148 u108 108),Z2180,Z2180⟩,Z3519⟩,⟨⟨(R u8 (R u7 Z344 7) 8),(R Z5402 u127 127),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R u84 Z1440 84),Z6068,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2450 u127 127),(R Z7614 u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3839⟩,⟨⟨(R Z700 u80 80),(R Z5512 u93 93),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1753,Z6484,Z1753,Z1753⟩,(R u116 (R u84 Z2712 84) 116),Z4636⟩,⟨⟨(R u84 Z1010 84),(R Z5646 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1922,Z6866,Z1922,Z1922⟩,(R u57 Z3021 57),(R (R Z4837 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5234 u93 93) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1331,(R Z5840 u120 120),Z1331,Z1331⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z7264 u75 75),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,Z3589⟩,⟨⟨Z470,(R Z5426 u93 93),Z470,Z470⟩,⟨Z1560,(R Z6200 u75 75),Z1560,Z1560⟩,⟨(R u57 Z2518 57),Z7705,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4028 u12 12)⟩,⟨⟨(R u65 Z843 65),(R Z5552 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,Z6576,Z1799,Z1799⟩,(R u126 Z2815 126),(R (R Z4726 u120 120) u127 127)⟩,⟨⟨(R Z1074 u93 93),Z5691,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1966,(R Z6905 u75 75),Z1966,Z1966⟩,(R u64 Z3090 64),(R (R Z4865 u12 12) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5303,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1378,(R Z5863 u120 120),Z1378,Z1378⟩,⟨(R (R Z2316 u46 46) u61 61),Z7332,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3707⟩,⟨⟨Z492,(R Z5453 u127 127),Z492,Z492⟩,⟨Z1633,Z6292,Z1633,Z1633⟩,⟨(R (R Z2584 u52 52) u58 58),Z7753,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z4252 u127 127)⟩,⟨⟨Z895,(R (R (R Z5585 u93 93) u120 120) u127 127),Z895,Z895⟩,⟨Z1829,Z6680,Z1829,Z1829⟩,(R u64 Z2887 64),(R Z4778 u12 12)⟩,⟨⟨Z1124,Z5723,Z1124,Z1124⟩,⟨Z2030,Z6977,Z2030,Z2030⟩,Z3231,(R Z4887 u12 12)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5348,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1422 84),Z5984,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2390 126),(R (R Z7457 u80 80) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3776⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5493 u127 127),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u65 Z1701 65),Z6356,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2643 116),Z7798,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R (R Z4412 u93 93) u120 120)⟩,⟨⟨(R u84 Z945 84),Z5625,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1876,Z6840,Z1876,Z1876⟩,(R u121 Z2956 121),(R Z4806 u12 12)⟩,⟨⟨(R u8 Z1196 8),(R Z5776 u120 120),(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨(R u121 Z2115 121),Z7056,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3412,(R Z4966 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5051 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1288,(R Z5810 u127 127),Z1288,Z1288⟩,⟨Z2187,(R Z7185 u75 75),Z2187,Z2187⟩,Z3531⟩,⟨⟨(R u1 Z398 1),(R Z5409 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6092,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2461,Z7644,Z2461,Z2461⟩,Z3858⟩,⟨⟨(R Z704 u80 80),(R Z5516 u93 93),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1758,Z6504,Z1758,Z1758⟩,(R (R Z2741 u54 54) u61 61),(R Z4664 u120 120)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z5650 u120 120),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1928,(R Z6878 u108 108),Z1928,Z1928⟩,(R u57 Z3031 57),(R Z4842 u12 12)⟩⟩,⟨⟨⟨Z87,(R Z5255 u120 120),Z87,Z87⟩,⟨Z1339,(R Z5846 u127 127),Z1339,Z1339⟩,⟨Z2243,(R (R Z7274 u75 75) u108 108),Z2243,Z2243⟩,Z3595⟩,⟨⟨Z479,(R (R Z5430 u93 93) u127 127),Z479,Z479⟩,⟨Z1585,(R Z6232 u75 75),Z1585,Z1585⟩,⟨(R u121 Z2538 121),Z7736,(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R (R Z4046 u12 12) u127 127)⟩,⟨⟨(R u65 Z853 65),(R Z5561 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1813,Z6600,Z1813,Z1813⟩,Z2825,(R Z4734 u12 12)⟩,⟨⟨Z1079,(R Z5697 u127 127),Z1079,Z1079⟩,⟨Z1975,Z6923,Z1975,Z1975⟩,(R u126 (R u121 Z3156 121) 126),(R Z4869 u12 12)⟩⟩,⟨⟨⟨Z290,(R Z5307 u120 120),Z290,Z290⟩,⟨(R Z1390 u75 75),(R (R Z5867 u120 120) u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2334,Z7342,Z2334,Z2334⟩,Z3713⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R Z5463 u127 127),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6306 u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2590 116),(R Z7763 u108 108),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z4328⟩,⟨⟨(R u84 Z904 84),Z5591,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1839 u52 52),(R Z6727 u108 108),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u57 Z2941 57),(R Z4786 u12 12)⟩,⟨⟨Z1128,(R Z5744 u120 120),Z1128,Z1128⟩,⟨Z2047,Z6994,Z2047,Z2047⟩,(R u64 (R u62 Z3267 62) 64),(R Z4892 u12 12)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5360 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1428 84),Z5992,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2401,Z7526,Z2401,Z2401⟩,Z3784⟩,⟨⟨(R Z649 u93 93),Z5499,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1715,Z6408,Z1715,Z1715⟩,⟨(R u116 Z2649 116),(R Z7808 u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4466 u127 127)⟩,⟨⟨(R u84 Z997 84),(R Z5629 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1894 u5 5) u39 39),Z6847,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,(R u121 Z2960 121),(R (R Z4812 u12 12) u127 127)⟩,⟨⟨(R u84 Z1213 84),(R Z5780 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2123 121),(R Z7068 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3428,(R Z4988 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5025,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1242 57),(R Z5786 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,Z7108,Z2151,Z2151⟩,Z3456⟩,⟨⟨(R u8 (R u7 Z337 7) 8),Z5380,(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1433,Z6020,Z1433,Z1433⟩,⟨Z2428,(R Z7593 u108 108),Z2428,Z2428⟩,Z3803⟩,⟨⟨Z654,(R Z5505 u127 127),Z654,Z654⟩,⟨Z1729,Z6448,Z1729,Z1729⟩,⟨(R u116 Z2695 116),Z7824,(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R Z4580 u120 120)⟩,⟨⟨(R u84 Z1002 84),Z5634,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1905,Z6856,Z1905,Z1905⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4822 u12 12) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5208 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5820 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2196,(R Z7239 u75 75),Z2196,Z2196⟩,Z3568⟩,⟨⟨(R u65 Z431 65),(R (R Z5416 u120 120) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1544 126),Z6136,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2504 u80 80) u128 128),Z7692,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3868⟩,⟨⟨Z774,(R Z5527 u93 93),Z774,Z774⟩,⟨Z1763,Z6524,Z1763,Z1763⟩,Z2767,(R Z4692 u127 127)⟩,⟨⟨Z1032,(R Z5662 u127 127),Z1032,Z1032⟩,⟨(R (R Z1950 u46 46) u54 54),Z6889,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z3047 121),(R Z4849 u12 12)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5282 u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1349,(R Z5854 u120 120),Z1349,Z1349⟩,⟨Z2250,(R Z7293 u80 80),Z2250,Z2250⟩,Z3656⟩,⟨⟨Z485,Z5437,Z485,Z485⟩,⟨(R (R Z1605 u93 93) u127 127),Z6252,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2548 121),Z7742,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4116⟩,⟨⟨Z869,(R (R Z5571 u93 93) u127 127),Z869,Z869⟩,⟨Z1818,Z6636,Z1818,Z1818⟩,Z2863,(R Z4746 u12 12)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5704 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),(R Z6936 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3207 126),(R (R Z4875 u12 12) u127 127)⟩⟩,⟨⟨⟨(R Z295 u72 72),Z5323,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1395,(R (R Z5872 u120 120) u127 127),Z1395,Z1395⟩,⟨Z2347,(R Z7413 u80 80),Z2347,Z2347⟩,Z3737⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z5478 u120 120),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R u1 Z1672 1),(R Z6320 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R Z7772 u108 108),Z2613,Z2613⟩,Z4348⟩,⟨⟨Z909,Z5609,Z909,Z909⟩,⟨(R u116 Z1847 116),(R (R Z6760 u75 75) u108 108),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u121 Z2949 121),(R Z4795 u12 12)⟩,⟨⟨(R u71 Z1167 71),(R Z5758 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2081 u72 72) u120 120),Z7001,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,(R u64 (R u62 Z3278 62) 64),(R (R Z4900 u12 12) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5035 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 Z1254 57),Z5794,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7132,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3501⟩,⟨⟨(R u8 (R u7 Z341 7) 8),(R Z5394 u120 120),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R u84 Z1437 84),Z6052,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2434,Z7605,Z2434,Z2434⟩,Z3830⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5509 u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1746,Z6468,Z1746,Z1746⟩,⟨(R u116 Z2706 116),(R Z7845 u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z4616⟩,⟨⟨(R u84 Z1007 84),(R Z5640 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1919,Z6862,Z1919,Z1919⟩,Z3018,(R Z4828 u12 12)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5221 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1320,(R Z5835 u120 120),Z1320,Z1320⟩,⟨Z2212,(R Z7256 u75 75),Z2212,Z2212⟩,Z3581⟩,⟨⟨(R Z461 u12 12),(R Z5421 u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1553,(R (R Z6176 u75 75) u80 80),Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z7698,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z3984 u12 12)⟩,⟨⟨(R u1 Z817 1),(R Z5547 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,(R Z6556 u108 108),Z1773,Z1773⟩,(R u126 Z2803 126),(R Z4720 u127 127)⟩,⟨⟨Z1056,(R Z5677 u120 120),Z1056,Z1056⟩,⟨Z1961,Z6900,Z1961,Z1961⟩,(R u121 Z3060 121),(R Z4861 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5295 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1368,(R Z5860 u120 120),Z1368,Z1368⟩,⟨Z2259,(R Z7316 u108 108),Z2259,Z2259⟩,Z3666⟩,⟨⟨Z489,Z5441,Z489,Z489⟩,⟨Z1614,Z6272,Z1614,Z1614⟩,⟨Z2560,Z7749,Z2560,Z2560⟩,Z4240⟩,⟨⟨(R u84 Z891 84),(R (R Z5581 u93 93) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1823,(R Z6660 u108 108),Z1823,Z1823⟩,(R (R Z2875 u120 120) u127 127),(R Z4768 u12 12)⟩,⟨⟨Z1114,(R Z5714 u120 120),Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z6972,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u64 Z3217 64),(R (R Z4882 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5336 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5970 u80 80),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u126 Z2384 126),(R (R Z7449 u80 80) u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3763⟩,⟨⟨Z609,(R Z5487 u127 127),Z609,Z609⟩,⟨(R u65 Z1695 65),(R (R Z6336 u80 80) u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2635 u52 52),(R Z7783 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4368 u127 127)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5616 u127 127),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u116 Z1860 116),Z6811,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2953 121),(R Z4800 u12 12)⟩,⟨⟨(R u71 Z1174 71),(R Z5771 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),Z7015,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3323,(R Z4923 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5044 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1276 121),(R Z5804 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2183 u108 108),(R Z7154 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3521⟩,⟨⟨Z387,(R Z5405 u120 120),Z387,Z387⟩,⟨Z1461,Z6076,Z1461,Z1461⟩,⟨(R Z2451 u127 127),(R Z7623 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3840⟩,⟨⟨(R Z701 u80 80),(R Z5513 u93 93),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1755,Z6492,Z1755,Z1755⟩,(R (R u116 Z2713 116) u120 120),(R Z4640 u120 120)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5647 u120 120),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1923,Z6868,Z1923,Z1923⟩,(R u57 Z3022 57),(R Z4838 u12 12)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5243,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1336,Z5841,Z1336,Z1336⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z7265 u75 75),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,Z3591⟩,⟨⟨Z473,(R Z5427 u93 93),Z473,Z473⟩,⟨Z1566,(R Z6212 u75 75),Z1566,Z1566⟩,⟨(R u57 Z2521 57),(R Z7708 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R Z4036 u12 12)⟩,⟨⟨(R u65 Z845 65),(R (R Z5556 u93 93) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1802,Z6580,Z1802,Z1802⟩,(R u126 Z2816 126),(R (R Z4728 u120 120) u127 127)⟩,⟨⟨(R Z1075 u93 93),(R Z5692 u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1968,Z6918,Z1968,Z1968⟩,(R (R Z3095 u52 52) u58 58),(R Z4866 u12 12)⟩⟩,⟨⟨⟨Z247,(R Z5304 u120 120),Z247,Z247⟩,⟨Z1385,Z5864,Z1385,Z1385⟩,⟨(R (R Z2318 u46 46) u61 61),Z7333,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3708⟩,⟨⟨Z509,Z5454,Z509,Z509⟩,⟨Z1634,(R Z6296 u80 80),Z1634,Z1634⟩,⟨(R (R Z2585 u54 54) u58 58),Z7754,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4304 u120 120)⟩,⟨⟨(R u84 Z901 84),(R (R Z5586 u93 93) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1831,Z6688,Z1831,Z1831⟩,Z2888,(R (R Z4781 u12 12) u120 120)⟩,⟨⟨Z1125,Z5736,Z1125,Z1125⟩,⟨Z2041,(R Z6978 u108 108),Z2041,Z2041⟩,(R Z3237 u61 61),(R (R Z4888 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5349 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1425 84),Z5986,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2391 126),(R Z7473 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3780⟩,⟨⟨Z629,(R Z5496 u120 120),Z629,Z629⟩,⟨(R u65 Z1703 65),Z6360,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2645 116),(R Z7799 u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4416 u93 93)⟩,⟨⟨(R u84 Z948 84),Z5626,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1879,Z6841,Z1879,Z1879⟩,(R u121 Z2957 121),(R Z4807 u12 12)⟩,⟨⟨Z1197,Z5777,Z1197,Z1197⟩,⟨(R u121 Z2117 121),Z7057,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3422,(R (R Z4978 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5053 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1290,(R Z5813 u127 127),Z1290,Z1290⟩,⟨(R Z2188 u108 108),(R (R Z7191 u75 75) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3534⟩,⟨⟨(R u65 Z418 65),(R Z5411 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6100,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2463,(R Z7656 u108 108),Z2463,Z2463⟩,Z3859⟩,⟨⟨(R u71 Z745 71),(R Z5517 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1759,Z6508,Z1759,Z1759⟩,(R (R Z2744 u54 54) u61 61),Z4668⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5651 u120 120) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1931,(R Z6880 u108 108),Z1931,Z1931⟩,(R u57 Z3032 57),(R Z4843 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5256,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1340,(R Z5850 u120 120),Z1340,Z1340⟩,⟨Z2244,(R Z7277 u75 75),Z2244,Z2244⟩,Z3596⟩,⟨⟨Z480,Z5431,Z480,Z480⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6236 u80 80),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 Z2541 121),(R Z7737 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4048 u12 12) u127 127)⟩,⟨⟨(R u65 Z854 65),(R Z5562 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,Z6608,Z1814,Z1814⟩,Z2826,(R Z4738 u12 12)⟩,⟨⟨Z1082,Z5698,Z1082,Z1082⟩,⟨Z1976,Z6924,Z1976,Z1976⟩,(R u126 Z3197 126),(R Z4871 u12 12)⟩⟩,⟨⟨⟨Z291,(R Z5309 u127 127),Z291,Z291⟩,⟨(R Z1391 u75 75),(R Z5868 u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2342,(R Z7358 u108 108),Z2342,Z2342⟩,Z3715⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5470 u120 120),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6308 u80 80),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u116 Z2598 116),(R Z7765 u108 108),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4332⟩,⟨⟨(R u84 Z905 84),(R Z5595 u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1841 u52 52),Z6738,(R Z1841 u52 52),(R Z1841 u52 52)⟩,(R u57 Z2945 57),(R Z4787 u12 12)⟩,⟨⟨(R u71 Z1158 71),(R Z5746 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,Z6995,Z2058,Z2058⟩,(R u64 (R u62 Z3268 62) 64),(R (R Z4893 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5362 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1429 84),Z5996,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2402,Z7569,Z2402,Z2402⟩,Z3786⟩,⟨⟨(R Z650 u93 93),(R Z5500 u120 120),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1723,Z6416,Z1723,Z1723⟩,⟨Z2655,Z7809,Z2655,Z2655⟩,(R Z4468 u127 127)⟩,⟨⟨(R u84 Z998 84),Z5630,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1897 u5 5) u39 39),Z6848,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,(R u121 Z2961 121),(R (R Z4816 u12 12) u93 93)⟩,⟨⟨(R u84 Z1219 84),Z5781,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2125 121),(R Z7070 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3445,Z4989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5026 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1244 57),(R (R Z5787 u120 120) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7118,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3458⟩,⟨⟨(R u8 (R u7 Z338 7) 8),(R Z5381 u127 127),(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨(R u84 Z1434 84),Z6028,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2429,Z7598,Z2429,Z2429⟩,Z3805⟩,⟨⟨Z657,(R Z5506 u120 120),Z657,Z657⟩,⟨Z1740,Z6452,Z1740,Z1740⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7827 u108 108),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z4584⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5635 u120 120),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1908,Z6858,Z1908,Z1908⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R Z4823 u12 12) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5209,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5821,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2198,(R Z7248 u75 75),Z2198,Z2198⟩,Z3569⟩,⟨⟨(R Z436 u75 75),(R Z5417 u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u126 Z1545 126),Z6148,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),(R Z7693 u108 108),(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,Z3875⟩,⟨⟨(R (R Z781 u12 12) u15 15),(R (R Z5531 u93 93) u127 127),(R (R Z781 u12 12) u15 15),(R (R Z781 u12 12) u15 15)⟩,⟨Z1764,Z6532,Z1764,Z1764⟩,Z2769,(R Z4706 u127 127)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5669 u120 120),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z1951,Z6890,Z1951,Z1951⟩,(R u121 Z3048 121),(R Z4852 u12 12)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5283,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1351,(R Z5856 u127 127),Z1351,Z1351⟩,⟨Z2253,(R Z7295 u80 80),Z2253,Z2253⟩,Z3658⟩,⟨⟨Z486,Z5438,Z486,Z486⟩,⟨Z1606,Z6256,Z1606,Z1606⟩,⟨(R u121 Z2550 121),Z7743,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4120 u127 127)⟩,⟨⟨Z881,(R (R Z5576 u93 93) u127 127),Z881,Z881⟩,⟨Z1819,Z6644,Z1819,Z1819⟩,Z2864,(R (R Z4748 u12 12) u120 120)⟩,⟨⟨Z1103,(R Z5705 u120 120),Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R Z6937 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3208 126),(R Z4876 u12 12)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R Z5324 u120 120),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1398,Z5956,Z1398,Z1398⟩,⟨(R u126 Z2377 126),(R Z7437 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3739⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),Z5479,(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨(R u65 Z1689 65),(R Z6324 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2626,Z7777,Z2626,Z2626⟩,Z4356⟩,⟨⟨Z915,Z5610,Z915,Z915⟩,⟨(R u116 Z1850 116),(R (R Z6789 u80 80) u108 108),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u121 Z2950 121),(R (R Z4796 u12 12) u120 120)⟩,⟨⟨(R u71 Z1169 71),Z5759,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2082 u72 72) u120 120),Z7002,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u64 (R u62 Z3279 62) 64),(R (R Z4901 u12 12) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5039 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1265 121),(R Z5799 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2169,(R Z7133 u108 108),Z2169,Z2169⟩,Z3503⟩,⟨⟨(R u8 (R u7 Z342 7) 8),(R Z5400 u120 120),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R u84 Z1438 84),Z6056,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2448 u127 127),Z7607,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3833⟩,⟨⟨Z683,(R Z5510 u93 93),Z683,Z683⟩,⟨Z1749,Z6472,Z1749,Z1749⟩,(R u116 (R u84 Z2707 84) 116),(R Z4620 u127 127)⟩,⟨⟨(R u84 Z1008 84),(R Z5642 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1920,Z6864,Z1920,Z1920⟩,(R u57 Z3019 57),(R (R Z4835 u12 12) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5222 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1322,(R (R Z5836 u120 120) u127 127),Z1322,Z1322⟩,⟨(R Z2236 u108 108),(R Z7258 u75 75),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3582⟩,⟨⟨(R Z462 u12 12),(R Z5423 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1554,(R Z6188 u75 75),Z1554,Z1554⟩,⟨(R u57 Z2512 57),(R Z7701 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z3988 u12 12)⟩,⟨⟨(R u1 Z823 1),(R (R Z5550 u93 93) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1793,Z6560,Z1793,Z1793⟩,(R u126 Z2806 126),(R Z4722 u120 120)⟩,⟨⟨(R Z1070 u93 93),(R Z5679 u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1962,(R Z6901 u75 75),Z1962,Z1962⟩,(R Z3069 u127 127),(R Z4862 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5297 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1372,(R (R Z5861 u120 120) u127 127),Z1372,Z1372⟩,⟨Z2295,Z7320,Z2295,Z2295⟩,Z3672⟩,⟨⟨Z490,(R Z5442 u127 127),Z490,Z490⟩,⟨(R u64 Z1616 64),Z6276,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7750 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R Z4244 u120 120)⟩,⟨⟨(R u84 Z892 84),(R (R Z5583 u93 93) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1825,Z6664,Z1825,Z1825⟩,(R (R Z2876 u120 120) u127 127),(R Z4774 u12 12)⟩,⟨⟨Z1121,Z5715,Z1121,Z1121⟩,⟨(R u71 Z2022 71),Z6973,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u64 Z3220 64),(R Z4884 u12 12)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5339 u93 93) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5972 u80 80),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R u126 Z2386 126),(R Z7453 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3773⟩,⟨⟨Z618,(R Z5491 u120 120),Z618,Z618⟩,⟨(R u65 Z1698 65),(R Z6340 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2637 u52 52),(R Z7787 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4390 u93 93)⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5622 u120 120),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R Z1866 u108 108),Z6813,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u121 Z2954 121),(R Z4803 u12 12)⟩,⟨⟨(R u71 Z1175 71),Z5772,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),Z7021,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3325,(R Z4963 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5046 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1277 121),(R Z5808 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2185 u108 108),(R Z7163 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3522⟩,⟨⟨(R u1 Z389 1),(R Z5407 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6080,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2452 u127 127),(R Z7639 u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3841⟩,⟨⟨(R Z702 u80 80),(R Z5514 u93 93),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1756,Z6496,Z1756,Z1756⟩,Z2719,Z4644⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z5648,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1924,(R Z6874 u108 108),Z1924,Z1924⟩,(R u57 Z3029 57),(R Z4839 u12 12)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5244 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1337,(R Z5842 u127 127),Z1337,Z1337⟩,⟨(R (R Z2240 u75 75) u108 108),(R (R Z7268 u75 75) u108 108),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,Z3593⟩,⟨⟨Z476,(R (R Z5428 u93 93) u120 120),Z476,Z476⟩,⟨(R (R Z1578 u15 15) u23 23),(R Z6216 u75 75),(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨Z2530,(R Z7714 u108 108),Z2530,Z2530⟩,(R (R Z4038 u12 12) u120 120)⟩,⟨⟨(R u65 Z847 65),(R (R Z5558 u93 93) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1805,Z6584,Z1805,Z1805⟩,(R u126 Z2818 126),(R Z4730 u127 127)⟩,⟨⟨Z1076,(R Z5695 u120 120),Z1076,Z1076⟩,⟨Z1971,Z6920,Z1971,Z1971⟩,(R (R Z3120 u108 108) u128 128),(R (R Z4867 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u8 Z259 8),Z5305,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R Z1388 u75 75),(R Z5865 u127 127),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7334,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3710⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z5455,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1637,(R Z6300 u80 80),Z1637,Z1637⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7759 u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z4308⟩,⟨⟨(R u84 Z902 84),Z5588,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1833,Z6708,Z1833,Z1833⟩,(R u57 Z2939 57),(R (R Z4783 u12 12) u127 127)⟩,⟨⟨Z1126,(R Z5740 u120 120),Z1126,Z1126⟩,⟨Z2042,(R Z6988 u108 108),Z2042,Z2042⟩,(R u64 (R u62 Z3265 62) 64),(R Z4889 u12 12)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5350,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1426,Z5988,Z1426,Z1426⟩,⟨(R u126 Z2393 126),(R Z7508 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3782⟩,⟨⟨Z632,Z5497,Z632,Z632⟩,⟨Z1706,Z6368,Z1706,Z1706⟩,⟨(R u116 Z2646 116),Z7800,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4458 u120 120)⟩,⟨⟨(R u84 Z952 84),Z5627,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1888,Z6843,Z1888,Z1888⟩,(R u121 Z2958 121),(R (R Z4810 u12 12) u120 120)⟩,⟨⟨(R u84 Z1209 84),(R Z5778 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2119 121),Z7058,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3425,Z4983⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5054 u120 120),Z35,Z35⟩,⟨Z1296,(R Z5814 u120 120),Z1296,Z1296⟩,⟨Z2189,(R Z7220 u75 75),Z2189,Z2189⟩,Z3563⟩,⟨⟨(R u65 Z421 65),(R Z5412 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1539 126),Z6108,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u64 Z2464 64),Z7659,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3861⟩,⟨⟨(R u71 Z746 71),(R (R Z5518 u93 93) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1760,Z6512,Z1760,Z1760⟩,Z2757,(R Z4672 u127 127)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z5652 u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1937,Z6885,Z1937,Z1937⟩,(R u57 Z3033 57),(R (R Z4846 u12 12) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5257 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1341,(R (R Z5851 u120 120) u127 127),Z1341,Z1341⟩,⟨Z2245,(R (R Z7283 u75 75) u108 108),Z2245,Z2245⟩,Z3608⟩,⟨⟨Z481,Z5433,Z481,Z481⟩,⟨(R (R Z1602 u93 93) u127 127),Z6240,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u121 Z2542 121),Z7738,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4064⟩,⟨⟨(R u65 Z856 65),(R (R Z5565 u93 93) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1815,(R Z6616 u108 108),Z1815,Z1815⟩,Z2827,(R Z4739 u12 12)⟩,⟨⟨Z1088,(R Z5699 u120 120),Z1088,Z1088⟩,⟨(R u71 Z2007 71),Z6929,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3198 126),(R Z4872 u12 12)⟩⟩,⟨⟨⟨Z292,(R Z5310 u120 120),Z292,Z292⟩,⟨(R Z1392 u75 75),(R Z5869 u120 120),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2344,Z7359,Z2344,Z2344⟩,Z3716⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R Z5472 u127 127),(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6310 u80 80),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2599 116),Z7767,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z4336⟩,⟨⟨(R u84 Z906 84),Z5596,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1842 u52 52),Z6741,(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u57 Z2946 57),(R Z4790 u12 12)⟩,⟨⟨(R u71 Z1161 71),(R Z5750 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2061,Z6996,Z2061,Z2061⟩,(R u64 (R u62 Z3275 62) 64),(R (R Z4895 u12 12) u120 120)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),(R Z5370 u120 120),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1430,Z6004,Z1430,Z1430⟩,⟨Z2404,Z7578,Z2404,Z2404⟩,Z3787⟩,⟨⟨(R Z651 u93 93),(R Z5502 u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1724,Z6428,Z1724,Z1724⟩,⟨Z2659,(R Z7812 u108 108),Z2659,Z2659⟩,Z4524⟩,⟨⟨(R u84 Z999 84),(R Z5631 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1899,Z6849,Z1899,Z1899⟩,(R u121 Z2962 121),(R (R Z4817 u12 12) u93 93)⟩,⟨⟨(R (R Z1232 u72 72) u120 120),(R Z5782 u127 127),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R u121 Z2126 121),(R Z7072 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3446,(R Z4990 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22517 ok22517)
