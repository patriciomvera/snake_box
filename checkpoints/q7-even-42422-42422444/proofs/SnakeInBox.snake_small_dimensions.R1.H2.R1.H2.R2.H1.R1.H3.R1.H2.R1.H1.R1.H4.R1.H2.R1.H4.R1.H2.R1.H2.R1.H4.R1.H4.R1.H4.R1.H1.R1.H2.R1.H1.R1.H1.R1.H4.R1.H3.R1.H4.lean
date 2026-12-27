import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s43638 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8121147479) (lf 6272631663363885400096) (lf 90117)) (node (lf 15944730714125) (lf 1116978478555529244) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 810733699665920028) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 1117021358502264904) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 684626317392527492) (lf 3277079) (lf 7969903260431649685546) (lf 684626317392527492)) (node (lf 15235063971) (lf 100060390408203) (lf 15235063971) (lf 15235063971)) (node (lf 13758931139) (lf 918828887084433452) (lf 13758931139) (lf 13758931139)) (node (lf 193520556769360) (lf 855760902866583564) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 9731940489) (lf 3195211) (lf 9731940489) (lf 9731940489)) (node (lf 90067113590792198824411146) (lf 963886877818667092) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 8855355988668131672116) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266164902) (lf 7674701293364533772296) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 100615582834835) (lf 3424627) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849709) (lf 7895981166252251250712) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080987069898670224) (lf 8486511180285328752694) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13503521126143398363182) (lf 7969885229540465754124) (lf 13503521126143398363182) (lf 13503521126143398363182)))) (node (node (node (lf 1138823) (lf 8121147497) (lf 8560262115688654241824) (lf 1138823)) (node (lf 990879889489084556) (lf 981879286095626284) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4094124077) (lf 8633913981795782049820) (lf 4094124077) (lf 4094124077)) (node (lf 136904298930329) (lf 9150639015030982262860) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 81000834017453136398098442) (lf 3162407) (lf 7674737355146901635140) (lf 81000834017453136398098442)) (node (lf 12148056227) (lf 1116992772206690358) (lf 12148056227) (lf 12148056227)) (node (lf 127008023109831) (lf 8855392013067104190508) (lf 127008023109831) (lf 127008023109831)) (node (lf 6913024067) (lf 972862190162477082) (lf 6913024067) (lf 6913024067))) (node (node (lf 12013707411) (lf 3424597) (lf 12013707411) (lf 12013707411)) (node (lf 26941055131685) (lf 1080981567642140758) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 8634058110177997701172) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145191) (lf 6124985642184786214924) (lf 16175145191) (lf 16175145191))) (node (node (lf 48930482233367) (lf 3473789) (lf 48930482233367) (lf 48930482233367)) (node (lf 12282388643) (lf 7527091320773662916632) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 8265060181606887161914) (lf 1744981) (lf 1744981)) (node (lf 16040911023) (lf 8781397857995132813332) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 2483200005) (lf 16577847487) (lf 7010528451209908797478) (lf 2483200005)) (node (lf 1302683) (lf 837768496066019380) (lf 1302683) (lf 1302683)) (node (lf 12819325087) (lf 8855473069064303984668) (lf 12819325087) (lf 12819325087)) (node (lf 14698569931) (lf 8486484176279750525014) (lf 14698569931) (lf 14698569931))) (node (node (lf 647185) (lf 3244337) (lf 7969930299621600002122) (lf 647185)) (node (lf 88859811120685952352403462) (lf 116557292929096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 7527091336166825705524) (lf 48933703852101) (lf 48933703852101)) (node (lf 129757943185604) (lf 972891876976427088) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 86321931657363) (lf 3408225) (lf 86321931657363) (lf 86321931657363)) (node (lf 130304007577741) (lf 1053965465221333003) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 8264979114614571089974) (lf 7449731143) (lf 7449731143)) (node (lf 131407411765419) (lf 6125012663782550487052) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 88520954912905) (lf 83571943997464) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148048020) (lf 1053925882802536472) (lf 12148048020) (lf 12148048020)) (node (lf 1761367) (lf 8855473085556978401338) (lf 1761367) (lf 1761367)) (node (lf 132507191877809) (lf 8781442895090918227990) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 188423) (lf 3227913) (lf 7010555475006696325162) (lf 188423)) (node (lf 123705863938193) (lf 1008905281637974068) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033746499) (lf 6863008545114027376684) (lf 5033746499) (lf 5033746499)) (node (lf 1843419) (lf 9150666044325327929434) (lf 1843419) (lf 1843419))) (node (node (lf 1433735) (lf 3408193) (lf 1433735) (lf 1433735)) (node (lf 15637815461) (lf 136348770959432) (lf 15637815461) (lf 15637815461)) (node (lf 99740291179273090748661770) (lf 9150422829054728552500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608643239) (lf 7969714090555602108424) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 6641530511650192507012) (lf 3457387) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 1117021358502264843) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 7896161326730020814902) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726093) (lf 7453232280287582666764) (lf 15906726093) (lf 15906726093))) (node (node (lf 85232590957989897410068490) (lf 1116976279800709144) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1107989974220161190) (lf 8486511163792654336024) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16577650839) (lf 1080980466318344264) (lf 16577650839) (lf 16577650839)) (node (lf 1007715) (lf 6272640667264605274138) (lf 1007715) (lf 1007715))))) (node (node (node (node (lf 155659) (lf 7986667575) (lf 7969759139746015428640) (lf 155659)) (node (lf 10478020865789331144716) (lf 810742500255236140) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 94905178115550791936065562) (lf 8633886960198017777692) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287234073) (lf 8855392030659290234956) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 352267) (lf 3277083) (lf 7305766433879904206896) (lf 352267)) (node (lf 12013887651) (lf 954863185889493046) (lf 12013887651) (lf 12013887651)) (node (lf 13758931077) (lf 1053936877918814252) (lf 13758931077) (lf 13758931077)) (node (lf 1585320401054597152) (lf 972854493581082636) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 10805715081) (lf 3375437) (lf 10805715081) (lf 10805715081)) (node (lf 129204361732267) (lf 1008922874092453972) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388872717) (lf 8265096207105371308084) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454243913) (lf 7969876220142187741192) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 118209782161559) (lf 3375481) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030833297) (lf 6862999526919656341528) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107603027) (lf 8634112154473037873206) (lf 6107603027) (lf 6107603027)) (node (lf 132507192090831) (lf 8781559983183671934988) (lf 132507192090831) (lf 132507192090831)))) (node (node (node (lf 1204363) (lf 16712122584) (lf 8560054952304818077732) (lf 1204363)) (node (lf 2214846491) (lf 1035922481624170540) (lf 2214846491) (lf 2214846491)) (node (lf 499741) (lf 1035913683047874588) (lf 499741) (lf 499741)) (node (lf 1117012018962530456) (lf 8486466160781729382484) (lf 1117012018962530456) (lf 1117012018962530456))) (node (node (lf 95118293049477) (lf 3309863) (lf 7969903274725300846660) (lf 95118293049477)) (node (lf 12148056197) (lf 918836587893719098) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575865442438) (lf 8265123224305089069100) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1859779) (lf 972867687720615972) (lf 1859779) (lf 1859779))) (node (node (lf 14161207443) (lf 3359063) (lf 14161207443) (lf 14161207443)) (node (lf 24741897609229) (lf 1008926169741606923) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 8634085131775761973300) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2040041) (lf 7231790286609372577804) (lf 2040041) (lf 2040041))) (node (node (lf 2214797333) (lf 98965106622475) (lf 2214797333) (lf 2214797333)) (node (lf 6863008549520194945170) (lf 8486322012608304431128) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12544308436063486509076) (lf 7896161328929044070458) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 62129856913489) (lf 7674755343157132083220) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 8781442903887011250214) (lf 10000343173)) (node (lf 1318945) (lf 918833289090400308) (lf 1318945) (lf 1318945)) (node (lf 516145) (lf 6715425585324827770924) (lf 516145) (lf 516145)) (node (lf 15101305051) (lf 9150593984532266614870) (lf 15101305051) (lf 15101305051))) (node (node (lf 647199) (lf 3473717) (lf 8781623070961850581072) (lf 647199)) (node (lf 15503581351) (lf 119856096297032) (lf 15503581351) (lf 15503581351)) (node (lf 48933166948361) (lf 8264961099116549947444) (lf 48933166948361) (lf 48933166948361)) (node (lf 129757942939812) (lf 1071975466825269336) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 117108525670547) (lf 3514795) (lf 117108525670547) (lf 117108525670547)) (node (lf 1062946280693907596) (lf 1117015860944044043) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040730831) (lf 963870381587365942) (lf 16040730831) (lf 16040730831)) (node (lf 1071986469458493610) (lf 7453178237092054122508) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 720660063086346376) (lf 954846692946640920) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691307031) (lf 8265060162915189489688) (lf 3691307031) (lf 3691307031)) (node (lf 12618104419557713788950) (lf 9150666026733141884986) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1085498367919587504) (lf 8560145016600784257046) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1237127) (lf 3195149) (lf 8560081977201117233194) (lf 1237127)) (node (lf 1008894837821505688) (lf 1035926879670681652) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 15235326147) (lf 7896026213243641315372) (lf 15235326147) (lf 15235326147)) (node (lf 15101255839) (lf 9150666047623862812768) (lf 15101255839) (lf 15101255839))) (node (node (lf 1695919) (lf 3195205) (lf 1695919) (lf 1695919)) (node (lf 127555161342116) (lf 1008918473160097803) (lf 127555161342116) (lf 127555161342116)) (node (lf 129206509478091) (lf 981883680853655604) (lf 129206509478091) (lf 129206509478091)) (node (lf 128108608413863) (lf 7969741112153366380552) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7822230220957683957892) (lf 3244399) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819243183) (lf 1117024658312331376) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 8634031089679745056822) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175177901) (lf 7453250294686092181516) (lf 16175177901) (lf 16175177901))) (node (node (lf 120407060603027) (lf 819740903416971292) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653868811560468630) (lf 8855473066865280729112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 1053959967663112264) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023651) (lf 7453250302382673575962) (lf 2023651) (lf 2023651))))) (node (node (node (node (lf 548883) (lf 16712130743) (lf 7674701306558673305632) (lf 548883)) (node (lf 86322065875085) (lf 94567328710700) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816351084699) (lf 819740898920677404) (lf 102816351084699) (lf 102816351084699)) (node (lf 136903762043093) (lf 8855419052257054507084) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 1400971) (lf 3440925) (lf 8781541988576371720240) (lf 1400971)) (node (lf 29140078338053) (lf 1008906381418037302) (lf 29140078338053) (lf 29140078338053)) (node (lf 56630687899719) (lf 7896125292435443646508) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101272273) (lf 972858891627593748) (lf 15101272273) (lf 15101272273))) (node (node (lf 14027071633) (lf 3490125) (lf 14027071633) (lf 14027071633)) (node (lf 129205167055019) (lf 1080980468130512980) (lf 129205167055019) (lf 129205167055019)) (node (lf 12249124497688531337228) (lf 9150539922645040398388) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1621357445551800392) (lf 7674755336560062316552) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 7895918115861830975622) (lf 3473785) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3691421747) (lf 7896017195049270280216) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 9150639002936354357302) (lf 14295916739) (lf 14295916739)) (node (lf 132507192058031) (lf 6272586620770541846548) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 1597587) (lf 1007707) (lf 8781442902787499622436) (lf 1597587)) (node (lf 4228112411) (lf 1080958477897957420) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 9150503880653881835548) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 9150566961834990714964) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 6346382602072256233604) (lf 3309867) (lf 7674755370644922777670) (lf 6346382602072256233604)) (node (lf 12148121765) (lf 1035930175722176523) (lf 12148121765) (lf 12148121765)) (node (lf 57729259987013) (lf 9150593961442522431532) (lf 57729259987013) (lf 57729259987013)) (node (lf 15504007331) (lf 936845487368699952) (lf 15504007331) (lf 15504007331))) (node (node (lf 1220629) (lf 3359067) (lf 1220629) (lf 1220629)) (node (lf 90673421238059478307651596) (lf 1053962166686400523) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 8855473082258443518004) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 109412288176133265261609034) (lf 7969660049559096819724) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5972959257) (lf 702645114081869848) (lf 5972959257) (lf 5972959257)) (node (lf 4094074917) (lf 8264979098121896673304) (lf 4094074917) (lf 4094074917)) (node (lf 121510599237781) (lf 8265105217603160948794) (lf 121510599237781) (lf 121510599237781)) (node (lf 13577312605488510992464) (lf 8560009908611962896406) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 11074117765) (lf 3260675) (lf 8560145025396877279270) (lf 11074117765)) (node (lf 6509830173) (lf 954862082686615563) (lf 6509830173) (lf 6509830173)) (node (lf 499745) (lf 7822230229749414133804) (lf 499745) (lf 499745)) (node (lf 15101305045) (lf 9150639020528540401750) (lf 15101305045) (lf 15101305045))) (node (node (lf 1187975) (lf 3440955) (lf 1187975) (lf 1187975)) (node (lf 8486322024707295297670) (lf 126452897726536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 9150404814656219037748) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029942616103) (lf 7969624018563054534664) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 117108525703317) (lf 3457383) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 1080990361923141643) (lf 3288719403) (lf 3288719403)) (node (lf 1695943) (lf 1053942375476953142) (lf 1695943) (lf 1695943)) (node (lf 7584194667) (lf 7010483400919983849484) (lf 7584194667) (lf 7584194667))) (node (node (lf 972865490711134344) (lf 981868290979348504) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015642841255) (lf 8265096191712208519192) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564384967) (lf 1008918473160097864) (lf 14564384967) (lf 14564384967)) (node (lf 974965) (lf 8560181045397803286550) (lf 974965) (lf 974965)))) (node (node (node (lf 40133852209157) (lf 3244303) (lf 7674701312056231444522) (lf 40133852209157)) (node (lf 1335331) (lf 1080962875676033076) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 8855256905078282829868) (lf 14161633475) (lf 14161633475)) (node (lf 14698602655) (lf 9150666053121420951658) (lf 14698602655) (lf 14698602655))) (node (node (lf 3288473613) (lf 3227975) (lf 3288473613) (lf 3288473613)) (node (lf 1400875) (lf 1053954470104891403) (lf 1400875) (lf 1400875)) (node (lf 129206509461699) (lf 1080962874132201524) (lf 129206509461699) (lf 129206509461699)) (node (lf 135805726941383) (lf 7453250292487068925960) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 47830836387863) (lf 3375473) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452267) (lf 702645109585575960) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353741) (lf 8265105215404137693238) (lf 132506252353741) (lf 132506252353741)) (node (lf 1957999) (lf 7453277316283856453644) (lf 1957999) (lf 1957999))) (node (node (lf 6862900449933387776138) (lf 954848892238331932) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 450585) (lf 6641602571436743295004) (lf 450585) (lf 450585)) (node (lf 66526963769431) (lf 1080983764853276744) (lf 66526963769431) (lf 66526963769431)) (node (lf 1859763) (lf 7969786158045244817434) (lf 1859763) (lf 1859763))))) (node (node (node (node (lf 1138821) (lf 16577781975) (lf 7969885240535582031904) (lf 1138821)) (node (lf 121506840682637) (lf 954857684640038923) (lf 121506840682637) (lf 121506840682637)) (node (lf 102816283967642) (lf 8633895967397272535068) (lf 102816283967642) (lf 102816283967642)) (node (lf 136903762043033) (lf 9150593979034708475980) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 42333143932933) (lf 3178785) (lf 7969885257028256448574) (lf 42333143932933)) (node (lf 1315079681447600132) (lf 1053942377423388726) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 98531217821735768226848774) (lf 8855355984270085161004) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709622460577) (lf 855768599447978010) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1543675923) (lf 3293521) (lf 1543675923) (lf 1543675923)) (node (lf 8633913991695816810634) (lf 981902372551442443) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 121509793849541) (lf 8634040095779488186420) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175145191) (lf 5534689831825006821388) (lf 16175145191) (lf 16175145191))) (node (node (lf 1253401) (lf 3375485) (lf 1253401) (lf 1253401)) (node (lf 12550840499) (lf 8633886957998994522136) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 1080966172667084858) (lf 14430134419) (lf 14430134419)) (node (lf 131407411994799) (lf 6272613642368306118676) (lf 131407411994799) (lf 131407411994799)))) (node (node (node (lf 872488965) (lf 1711434936395595836) (lf 7969885242734605287460) (lf 872488965)) (node (lf 12819112095) (lf 819754097288069172) (lf 12819112095) (lf 12819112095)) (node (lf 11732412989545260630046) (lf 9150566931048665137180) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12765696388194831515674) (lf 9150621005030519259220) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 7527046286980775231620) (lf 3506477) (lf 7969930297422576746566) (lf 7527046286980775231620)) (node (lf 10846928735012479320070) (lf 1116994971229945914) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453641) (lf 8855491092258906521644) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638225061) (lf 972886379418288198) (lf 15638225061) (lf 15638225061))) (node (node (lf 46732801155093) (lf 3490139) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318390292621) (lf 1117012562409111563) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 9150666023434607001652) (lf 5436465223) (lf 5436465223)) (node (lf 131407546245323) (lf 7231799293808627335180) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 119307280507029) (lf 810731505138958360) (lf 119307280507029) (lf 119307280507029)) (node (lf 99517816152213) (lf 963853888912949272) (lf 99517816152213) (lf 99517816152213)) (node (lf 990910679573217428) (lf 8634058113476532584506) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13577312604388730732592) (lf 7305676347593705472022) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 8560181054193896308774) (lf 13221798021)) (node (lf 88521357631641) (lf 963869285632622644) (lf 88521357631641) (lf 88521357631641)) (node (lf 1597507) (lf 8486313016404165951532) (lf 1597507) (lf 1597507)) (node (lf 14832803997) (lf 8855446081551400173658) (lf 14832803997) (lf 14832803997))) (node (node (lf 1302667) (lf 3244351) (lf 1302667) (lf 1302667)) (node (lf 11879637129) (lf 131950724382792) (lf 11879637129) (lf 11879637129)) (node (lf 1663051) (lf 8264979113515059462196) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 7969669054559328321544) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 99516339626117) (lf 3342697) (lf 99516339626117) (lf 99516339626117)) (node (lf 3154468903) (lf 1117019160754192486) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434569) (lf 8486421108292781178934) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584194605) (lf 7010501415318493364236) (lf 7584194605) (lf 7584194605))) (node (node (lf 50031738740763) (lf 1053925885017407512) (lf 50031738740763) (lf 50031738740763)) (node (lf 135802505322663) (lf 8855401009271242670104) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134423) (lf 981901273039798344) (lf 14430134423) (lf 14430134423)) (node (lf 1007735) (lf 7010483408616565243930) (lf 1007735) (lf 1007735)))) (node (node (node (lf 9740205143286557491204) (lf 3277077) (lf 7969885246033140170794) (lf 9740205143286557491204)) (node (lf 6644129827) (lf 1116991671687872523) (lf 6644129827) (lf 6644129827)) (node (lf 46734412161093) (lf 7822257251347178405932) (lf 46734412161093) (lf 46734412161093)) (node (lf 1761439) (lf 720652914045222924) (lf 1761439) (lf 1761439))) (node (node (lf 5435957257) (lf 3408201) (lf 5435957257) (lf 5435957257)) (node (lf 58826892337187) (lf 1117004866834595916) (lf 58826892337187) (lf 58826892337187)) (node (lf 8634058124478226456714) (lf 8043699249423435006004) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9076870068535266394310) (lf 7969786148149640167432) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 84023517546404981246148614) (lf 3482023) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1450033) (lf 6715389545532692463640) (lf 1450033) (lf 1450033)) (node (lf 1080987069898670284) (lf 9150548930943806783542) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 61030076833839) (lf 7674701295563557027852) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 8043618172539877081226) (lf 1035913683047514123) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 991285) (lf 7822194192156302082076) (lf 991285) (lf 991285)) (node (lf 66526426882073) (lf 1117015860944044104) (lf 66526426882073) (lf 66526426882073)) (node (lf 958549) (lf 7674755346455666966554) (lf 958549) (lf 958549)))))) (node (node (node (node (node (lf 155653) (lf 8121147447) (lf 8560036935707285307424) (lf 155653)) (node (lf 18143888187405) (lf 1116978477548142603) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550665770) (lf 7822230220953321111580) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 48933972287513) (lf 1117024657037197384) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 1138699) (lf 3293463) (lf 7969930282029413957674) (lf 1138699)) (node (lf 11476983971) (lf 918834384642424843) (lf 11476983971) (lf 11476983971)) (node (lf 14295802051) (lf 954857684640268332) (lf 14295802051) (lf 14295802051)) (node (lf 193520556769312) (lf 891789700288266252) (lf 193520556769312) (lf 193520556769312))) (node (node (lf 10805715085) (lf 3244363) (lf 10805715085) (lf 10805715085)) (node (lf 90068884478223274941366282) (lf 981901273039798283) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 9150503893848021368884) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870067985174806694) (lf 7969849198544423469064) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 118207768879251) (lf 3473779) (lf 118207768879251) (lf 118207768879251)) (node (lf 16174686383) (lf 8264916047727113371672) (lf 16174686383) (lf 16174686383)) (node (lf 1080987069898653840) (lf 8634085132875273601078) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 13503516619794991923246) (lf 7674755338759085572108) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 1204359) (lf 8121032793) (lf 7010528450110397169700) (lf 1204359)) (node (lf 990878240020267148) (lf 1008900880973791243) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094124061) (lf 9150422815860589019164) (lf 4094124061) (lf 4094124061)) (node (lf 1117015867454570708) (lf 9150666036628746534988) (lf 1117015867454570708) (lf 1117015867454570708))) (node (node (lf 95118293082253) (lf 3211559) (lf 7969885260326791331908) (lf 95118293082253)) (node (lf 12148121765) (lf 1116992771199516683) (lf 12148121765) (lf 12148121765)) (node (lf 963883583311200390) (lf 9150539918246993887276) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 6913024035) (lf 792721503199559712) (lf 6913024035) (lf 6913024035))) (node (node (lf 14161191059) (lf 3473749) (lf 14161191059) (lf 14161191059)) (node (lf 26941055131661) (lf 1117010364392734806) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 8855419039062914973748) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712016103) (lf 6272559594774731063308) (lf 16712016103) (lf 16712016103))) (node (node (lf 1677910025) (lf 3506557) (lf 1677910025) (lf 1677910025)) (node (lf 12282388627) (lf 7822239225953552613400) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486623812) (lf 8633995063081749282874) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8855513644349823500462) (lf 7305676346494193844244) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 4630683653) (lf 2023615) (lf 7305676356389798494246) (lf 4630683653)) (node (lf 12819095703) (lf 98965106786356) (lf 12819095703) (lf 12819095703)) (node (lf 12819292335) (lf 9150620974244193681436) (lf 12819292335) (lf 12819292335)) (node (lf 14698569883) (lf 8855419057754612645974) (lf 14698569883) (lf 14698569883))) (node (node (lf 253963) (lf 3309873) (lf 8560226109981379395658) (lf 253963)) (node (lf 12282290339) (lf 116557561364552) (lf 12282290339) (lf 12282290339)) (node (lf 57729796874309) (lf 7822239241346715402292) (lf 57729796874309) (lf 57729796874309)) (node (lf 129757943185572) (lf 1044949470611832912) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 99516071190675) (lf 3440993) (lf 99516071190675) (lf 99516071190675)) (node (lf 130303739076749) (lf 1053965467436007520) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448523) (lf 8633913996089433210934) (lf 14027448523) (lf 14027448523)) (node (lf 129207851638955) (lf 6272586616372495335436) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 119307817394325) (lf 83572212432920) (lf 119307817394325) (lf 119307817394325)) (node (lf 1499191) (lf 1080947480969412632) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 9150620990736868098106) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057660081) (lf 7231979443291280621590) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 319495) (lf 3260681) (lf 7305703380186586021930) (lf 319495)) (node (lf 123705863905425) (lf 1008905279020367883) (lf 123705863905425) (lf 123705863905425)) (node (lf 13356277955) (lf 819749695013699628) (lf 13356277955) (lf 13356277955)) (node (lf 15101288607) (lf 9150621011627589025888) (lf 15101288607) (lf 15101288607))) (node (node (lf 1695879) (lf 3522881) (lf 1695879) (lf 1695879)) (node (lf 15637717129) (lf 954875280517398604) (lf 15637717129) (lf 15637717129)) (node (lf 99740291233317385855918090) (lf 918833285130944564) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407277777095) (lf 7969732104954111623176) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7822122132367603810436) (lf 3506539) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 1117021359777448042) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192777) (lf 8043735279319965663286) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906726061) (lf 6494019602851450667020) (lf 15906726061) (lf 15906726061))) (node (node (lf 102815008792731) (lf 774704907143184412) (lf 102815008792731) (lf 102815008792731)) (node (lf 1107989974220161174) (lf 8634085116382599184408) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076770979996205891734) (lf 1117009263874179144) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007699) (lf 6494019610548032061466) (lf 1007699) (lf 1007699))))) (node (node (node (node (lf 286731) (lf 2040055) (lf 7453277327278972731424) (lf 286731)) (node (lf 10478020867438799912972) (lf 819749699509993516) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 105015911276715) (lf 8855247889082935050268) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769369) (lf 9150539935839179931724) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 614411) (lf 3293467) (lf 7453340386469849055280) (lf 614411)) (node (lf 15235113123) (lf 963870384875814966) (lf 15235113123) (lf 15235113123)) (node (lf 14295801989) (lf 1080958476085690412) (lf 14295801989) (lf 14295801989)) (node (lf 15101305049) (lf 1044912087619141644) (lf 15101305049) (lf 15101305049))) (node (node (lf 11879456905) (lf 3391821) (lf 11879456905) (lf 11879456905)) (node (lf 102815948431523) (lf 1035944469373550603) (lf 102815948431523) (lf 102815948431523)) (node (lf 12249124497688531386436) (lf 8486457135990288580660) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 66527500755017) (lf 7674737322161552801800) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 118209782145171) (lf 3408249) (lf 118209782145171) (lf 118209782145171)) (node (lf 16174686353) (lf 810731500642664472) (lf 16174686353) (lf 16174686353)) (node (lf 6107619411) (lf 8855473083357955145782) (lf 6107619411) (lf 6107619411)) (node (lf 132507192090799) (lf 7969930265536739541004) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 1335435) (lf 136905708339416) (lf 7010555471708161441828) (lf 1335435)) (node (lf 2214846487) (lf 1053936877918584843) (lf 2214846487) (lf 2214846487)) (node (lf 4094074925) (lf 1053928081825792028) (lf 4094074925) (lf 4094074925)) (node (lf 1117015867454570648) (lf 8634040113371674230868) (lf 1117015867454570648) (lf 1117015867454570648))) (node (node (lf 112710479093893) (lf 3326247) (lf 7969930296323065118788) (lf 112710479093893)) (node (lf 1482917) (lf 954865384912748602) (lf 1482917) (lf 1482917)) (node (lf 8486466157489704943750) (lf 9150566939844758159404) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859747) (lf 972868787232243750) (lf 1859747) (lf 1859747))) (node (node (lf 12013756563) (lf 3408215) (lf 12013756563) (lf 12013756563)) (node (lf 59926403964941) (lf 1008926172627337306) (lf 59926403964941) (lf 59926403964941)) (node (lf 8117504253868195217548) (lf 8855446060660679245876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925227) (lf 7305577262904345001996) (lf 1925227) (lf 1925227))) (node (node (lf 48930482233365) (lf 9060286475) (lf 48930482233365) (lf 48930482233365)) (node (lf 1482805) (lf 8633895965198249279512) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 8265096210403906191418) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856913457) (lf 7969930269934786052116) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 7231979452087373643814) (lf 11074084997)) (node (lf 6509830175) (lf 918833285130780683) (lf 6509830175) (lf 6509830175)) (node (lf 516129) (lf 6862999537914772619308) (lf 516129) (lf 516129)) (node (lf 14832853205) (lf 8855473100950141190230) (lf 14832853205) (lf 14832853205))) (node (node (lf 647215) (lf 3522869) (lf 647215) (lf 647215)) (node (lf 15503646887) (lf 123154362794056) (lf 15503646887) (lf 15503646887)) (node (lf 57729259970569) (lf 8486322028001467220020) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 5460866824533992112136) (lf 1892455) (lf 1892455))) (node (node (lf 117110136283283) (lf 3359079) (lf 117110136283283) (lf 117110136283283)) (node (lf 1062944631225090188) (lf 1117015862219309152) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893198023) (lf 981884780365283382) (lf 13893198023) (lf 13893198023)) (node (lf 1062978719843958954) (lf 7969687071156861091852) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7969714099905612644488) (lf 954846689523597323) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638307680295) (lf 8855355973274968883224) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511405016791359471638) (lf 954875276826345544) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1085498367919390896) (lf 7453367393773962166294) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1368199) (lf 3244301) (lf 8781442906086034505770) (lf 1368199)) (node (lf 1008894837821505680) (lf 1053941277911760948) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13624729795) (lf 8043600165833586163756) (lf 13624729795) (lf 13624729795)) (node (lf 1843407) (lf 8855491124144743727206) (lf 1843407) (lf 1843407))) (node (node (lf 7600842271574581133446) (lf 3227973) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 127554490237064) (lf 1008918476045942860) (lf 127554490237064) (lf 127554490237064)) (node (lf 120410282221763) (lf 1008905279020531764) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407143526599) (lf 6494019600652427411464) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7822230220957885309060) (lf 3285391) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040468655) (lf 6346382606463792283672) (lf 16040468655) (lf 16040468655)) (node (lf 101553901283135817486237712) (lf 8855392018564662329398) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1941709) (lf 7969759128750899150860) (lf 1941709) (lf 1941709))) (node (node (lf 120409073885339) (lf 837755301926486044) (lf 120409073885339) (lf 120409073885339)) (node (lf 450613) (lf 9150620972045170425880) (lf 450613) (lf 450613)) (node (lf 66526426882133) (lf 1080981565829988424) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023635) (lf 8781415875692177211418) (lf 2023635) (lf 2023635))))) (node (node (node (node (lf 548899) (lf 2023655) (lf 7969849211738563002400) (lf 548899)) (node (lf 121506572230805) (lf 918828891043889196) (lf 121506572230805) (lf 121506572230805)) (node (lf 104466155454634) (lf 7822239228152575868956) (lf 104466155454634) (lf 104466155454634)) (node (lf 119311441764505) (lf 9150566957436944203852) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 1663115) (lf 3473693) (lf 8781560002974881234992) (lf 1663115)) (node (lf 1315079681447600162) (lf 1035927978913873974) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 98530627489893313900199942) (lf 8265060173910305767468) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101272225) (lf 720658412006014998) (lf 15101272225) (lf 15101272225))) (node (node (lf 14027202705) (lf 3178833) (lf 14027202705) (lf 14027202705)) (node (lf 129205167022243) (lf 1117009264881107028) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724082885) (lf 8043744285419708792884) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621361843598311496) (lf 7969930263337716285448) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 7896026202252887867526) (lf 3506553) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3959857203) (lf 8043591147639215128600) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 9150666024534118629430) (lf 14295916691) (lf 14295916691)) (node (lf 16175194319) (lf 7010456383720266088468) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 1597603) (lf 1007675) (lf 7674701308757696561188) (lf 1597603)) (node (lf 4228112407) (lf 1116987274648551468) (lf 4228112407) (lf 4228112407)) (node (lf 4228341815) (lf 9150539909450900865052) (lf 4228341815) (lf 4228341815)) (node (lf 1558312547387064394) (lf 8634085149367948017748) (lf 1558312547387064394) (lf 1558312547387064394))) (node (node (lf 7526974222789667537028) (lf 3375405) (lf 7969903275824812474438) (lf 7526974222789667537028)) (node (lf 11611185285) (lf 1035930178205564986) (lf 11611185285) (lf 11611185285)) (node (lf 40136939708425) (lf 8634112148975479734316) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772442819) (lf 936845487771353136) (lf 15772442819) (lf 15772442819))) (node (node (lf 46732801122323) (lf 3391835) (lf 46732801122323) (lf 46732801122323)) (node (lf 90673421238057828838834188) (lf 1053962168901124186) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898083468) (lf 9150620987438333214772) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 109412288176133265261609002) (lf 8559955859918876213260) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 5972893705) (lf 774702701744422923) (lf 5972893705) (lf 5972893705)) (node (lf 4094074901) (lf 9150422813661565763608) (lf 4094074901) (lf 4094074901)) (node (lf 119311307415701) (lf 8855401027962940342330) (lf 119311307415701) (lf 119311307415701)) (node (lf 13577312605488510992432) (lf 7969741119849947774998) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 13221601413) (lf 3293443) (lf 7969876236634862157862) (lf 13221601413)) (node (lf 6509830169) (lf 954862086377865268) (lf 6509830169) (lf 6509830169)) (node (lf 4094042145) (lf 7896017206044386557996) (lf 4094042145) (lf 4094042145)) (node (lf 15101305037) (lf 9150666042126304673878) (lf 15101305037) (lf 15101305037))) (node (node (lf 1302673) (lf 3473723) (lf 1302673) (lf 1302673)) (node (lf 11879637157) (lf 126450682888203) (lf 11879637157) (lf 11879637157)) (node (lf 57730333745161) (lf 837768491569725492) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273252903) (lf 5903633718300100444168) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 99516071190661) (lf 3178857) (lf 99516071190661) (lf 99516071190661)) (node (lf 3288719399) (lf 1080990363735162982) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 1080963973643829302) (lf 16040714439) (lf 16040714439)) (node (lf 7315742797) (lf 7453205258689818394636) (lf 7315742797) (lf 7315742797))) (node (node (lf 972865490711117960) (lf 1008889888475185176) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015642841239) (lf 9150539907251877609496) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384919) (lf 1080976068271767624) (lf 14564384919) (lf 14564384919)) (node (lf 958563) (lf 7674755344256643710998) (lf 958563) (lf 958563)))) (node (node (node (lf 9739988966106397196292) (lf 3260687) (lf 8560145027595900534826) (lf 9739988966106397196292)) (node (lf 2617548835) (lf 1080962874132037643) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 9150404810258172526636) (lf 15235375299) (lf 15235375299)) (node (lf 1794255) (lf 936823497136144392) (lf 1794255) (lf 1794255))) (node (node (lf 5435957261) (lf 3260743) (lf 5435957261) (lf 5435957261)) (node (lf 32438747504683) (lf 1053954472319729740) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314768067) (lf 1116991671688036404) (lf 129207314768067) (lf 129207314768067)) (node (lf 135805726941351) (lf 7674611221371986198536) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 47832447000599) (lf 3408241) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226791) (lf 8633778871607937433624) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556881) (lf 8486466144289054965814) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856929895) (lf 7969786150348663422988) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 8043492070650799079562) (lf 963856091493089308) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 991287) (lf 6715389547731715719196) (lf 991287) (lf 991287)) (node (lf 53332287348761) (lf 1117012562409111624) (lf 53332287348761) (lf 53332287348761)) (node (lf 1728691) (lf 8781442897289941483546) (lf 1728691) (lf 1728691))))) (node (node (node (node (lf 1204357) (lf 16577781943) (lf 7674755349754201849888) (lf 1204357)) (node (lf 121506572181645) (lf 954857688331354156) (lf 121506572181645) (lf 121506572181645)) (node (lf 855786745484361882) (lf 8855256896282189807644) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136904298930389) (lf 8855473095452583051340) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 42334217805837) (lf 3195173) (lf 7969903271426765963326) (lf 42334217805837)) (node (lf 11611185315) (lf 1053942377691824182) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768159698950) (lf 9150503889449974857772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1013430876934635680) (lf 891797396467007514) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1812127763) (lf 3342673) (lf 1812127763) (lf 1812127763)) (node (lf 8633913990596238000266) (lf 1008923973335646294) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 112713566560397) (lf 8855401024664405458996) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712016103) (lf 5682263784414951669772) (lf 16712016103) (lf 16712016103))) (node (node (lf 18143619768341) (lf 3391869) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148170915) (lf 8855247886883911794712) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 1116994970222919738) (lf 14698569923) (lf 14698569923)) (node (lf 16040943823) (lf 7010483405318030360596) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 2483101701) (lf 1941725) (lf 7969930278730879074340) (lf 2483101701)) (node (lf 1319071) (lf 819754091852234763) (lf 1319071) (lf 1319071)) (node (lf 105015911309471) (lf 8486511165991677591580) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832853195) (lf 9150639019429028773972) (lf 14832853195) (lf 14832853195))) (node (node (lf 139275) (lf 3522861) (lf 8560226107782356140102) (lf 139275)) (node (lf 10847144907794593103878) (lf 1116994970222805003) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745223) (lf 9150638997438796218412) (lf 57730333745223) (lf 57730333745223)) (node (lf 15235326117) (lf 936859781019861066) (lf 15235326117) (lf 15235326117))) (node (node (lf 46732801187861) (lf 3539291) (lf 46732801187861) (lf 46732801187861)) (node (lf 95119232770189) (lf 1117012563684425818) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 837769591081353270) (lf 7449747535) (lf 7449747535)) (node (lf 131407546245291) (lf 7453160222693544607756) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 88520954929289) (lf 819738704125280280) (lf 88520954929289) (lf 88520954929289)) (node (lf 12148162724) (lf 981868287690866712) (lf 12148162724) (lf 12148162724)) (node (lf 972894631594852500) (lf 9150566947541339553850) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507192107185) (lf 7453250300183650320406) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 8560199068592405823526) (lf 7231862348606289805445)) (node (lf 123705863954589) (lf 981883683873701940) (lf 123705863954589) (lf 123705863954589)) (node (lf 4765294659) (lf 8633886968994110799916) (lf 4765294659) (lf 4765294659)) (node (lf 14832738461) (lf 9150593986731289870426) (lf 14832738461) (lf 14832738461))) (node (node (lf 1433739) (lf 3277119) (lf 1433739) (lf 1433739)) (node (lf 15637815463) (lf 136347495497735) (lf 15637815463) (lf 15637815463)) (node (lf 58829174317131) (lf 8486340042399976734772) (lf 58829174317131) (lf 58829174317131)) (node (lf 108203214755541699262988326) (lf 7010456377123196321800) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 117108525670533) (lf 3359083) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228243499) (lf 1080992560946429963) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192783) (lf 8633995060882726027318) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315497005) (lf 7969732107153134878732) (lf 7315497005) (lf 7315497005))) (node (node (lf 50031738707987) (lf 1080947482781679640) (lf 50031738707987) (lf 50031738707987)) (node (lf 135802505322647) (lf 9150548914451132366872) (lf 135802505322647) (lf 135802505322647)) (node (lf 118211661586583) (lf 1008922871206674504) (lf 118211661586583) (lf 118211661586583)) (node (lf 974947) (lf 7453205266386399789082) (lf 974947) (lf 974947)))) (node (node (node (lf 9740205143287027277830) (lf 3162391) (lf 8560181056392919564330) (lf 9740205143287027277830)) (node (lf 11208532131) (lf 1116991672963498036) (lf 11208532131) (lf 11208532131)) (node (lf 46734143692805) (lf 8633913990591875072044) (lf 46734143692805) (lf 46734143692805)) (node (lf 1008926177661403294) (lf 720652914447876108) (lf 1008926177661403294) (lf 1008926177661403294))) (node (node (lf 3288604689) (lf 3457353) (lf 3288604689) (lf 3288604689)) (node (lf 58827831877675) (lf 1117004865827602443) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058123378647646346) (lf 8265060178308352278580) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9076870068535266394278) (lf 8781442887394336833544) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 84023517546408279848181766) (lf 3506545) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 7583703085) (lf 774702703623634968) (lf 7583703085) (lf 7583703085)) (node (lf 1008921229322190992) (lf 8265123229802647207990) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13503521126143666995246) (lf 8560145011103226118156) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1286173) (lf 1035913685531148316) (lf 1286173) (lf 1286173)) (node (lf 8120606745) (lf 9150359765465805717532) (lf 8120606745) (lf 8120606745)) (node (lf 53332287332425) (lf 1053968763756265544) (lf 53332287332425) (lf 53332287332425)) (node (lf 958517) (lf 7969903251635556663322) (lf 958517) (lf 958517)))))) (node (node (node (node (node (lf 286725) (lf 7986798679) (lf 6494019613846566944800) (lf 286725)) (node (lf 10478020867438799962132) (lf 1116978478823964700) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 94905178124558541550665754) (lf 8264952078723155656732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426865689) (lf 7896161338824648720460) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 106507) (lf 3195163) (lf 8560226092389193351210) (lf 106507)) (node (lf 12013854883) (lf 918834388870463542) (lf 12013854883) (lf 12013854883)) (node (lf 14295867589) (lf 1008900880974020652) (lf 14295867589) (lf 14295867589)) (node (lf 193520556703776) (lf 936825696159399948) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 11879456909) (lf 3293515) (lf 11879456909) (lf 11879456909)) (node (lf 90068884532267569981440010) (lf 981901276328181844) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 7896161325630509187124) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 7305793433487435923464) (lf 1908841) (lf 1908841))) (node (node (lf 100615985504407) (lf 3506547) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879686289) (lf 9150359763266782461976) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 8855446061760190873654) (lf 1728595) (lf 1728595)) (node (lf 132507192090855) (lf 7969903243938975268876) (lf 132507192090855) (lf 132507192090855)))) (node (node (node (lf 1335431) (lf 13872496543863466164312) (lf 7305676355290286866468) (lf 1335431)) (node (lf 990879889489035404) (lf 1008900883859898412) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 499765) (lf 918820090991411228) (lf 499765) (lf 499765)) (node (lf 1008925627905638552) (lf 8043744303011894837332) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 112710479126669) (lf 3227943) (lf 8560181070686570725444) (lf 112710479126669)) (node (lf 11611185285) (lf 1116992772475125814) (lf 11611185285) (lf 11611185285)) (node (lf 1035941177349128326) (lf 8855401020266358947884) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892579) (lf 972865488294707232) (lf 1892579) (lf 1892579))) (node (node (lf 10403111059) (lf 3490133) (lf 10403111059) (lf 10403111059)) (node (lf 59926672416811) (lf 1117010363385823243) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510062301325) (lf 9150566944242804670516) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712081641) (lf 6493920523659648335884) (lf 16712081641) (lf 16712081641))) (node (node (lf 48929945346057) (lf 3539325) (lf 48929945346057) (lf 48929945346057)) (node (lf 12550824099) (lf 7896026202248525037592) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486623764) (lf 8855355991966666555450) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1974385) (lf 7453250299084138692628) (lf 1974385) (lf 1974385)))) (node (node (node (lf 4630814725) (lf 1958079) (lf 7453250308979743342630) (lf 4630814725)) (node (lf 1302679) (lf 98960878764043) (lf 1302679) (lf 1302679)) (node (lf 12819292319) (lf 9150638988642703196188) (lf 12819292319) (lf 12819292319)) (node (lf 14698504347) (lf 9150566962934502342742) (lf 14698504347) (lf 14698504347))) (node (node (lf 385035) (lf 3326257) (lf 8781695125257353756746) (lf 385035)) (node (lf 15503515811) (lf 117656804573256) (lf 15503515811) (lf 15503515811)) (node (lf 44535120437257) (lf 7896026217641687826484) (lf 44535120437257) (lf 44535120437257)) (node (lf 127558517031076) (lf 1044949471014486096) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 117108257235091) (lf 3473761) (lf 117108257235091) (lf 117108257235091)) (node (lf 792728653582860428) (lf 1080987065200279648) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448519) (lf 9150422830154240180278) (lf 14027448519) (lf 14027448519)) (node (lf 1071986469458690250) (lf 7010456379322219577356) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 119307280490633) (lf 918817891967762443) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309031) (lf 1116976278525247512) (lf 4228309031) (lf 4228309031)) (node (lf 47834326425623) (lf 8855491099955487916090) (lf 47834326425623) (lf 47834326425623)) (node (lf 132506789224625) (lf 7305766419586253045782) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 581639) (lf 3293449) (lf 7453277332776530870314) (lf 581639)) (node (lf 725166411895472272) (lf 1008905281906409524) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 13624713411) (lf 7527091331768779194412) (lf 13624713411) (lf 13624713411)) (node (lf 15101255887) (lf 8855491120846208843872) (lf 15101255887) (lf 15101255887))) (node (node (lf 1433759) (lf 3547567) (lf 1433759) (lf 1433759)) (node (lf 15637815433) (lf 981896874993221643) (lf 15637815433) (lf 15637815433)) (node (lf 99740291233317385788735498) (lf 954862082686779444) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407277777063) (lf 6272640657369000624136) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7822230220957885309074) (lf 3539307) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879702699) (lf 1117024658043895920) (lf 11879702699) (lf 11879702699)) (node (lf 62127843385361) (lf 8265096208204882935862) (lf 62127843385361) (lf 62127843385361)) (node (lf 1974509) (lf 7010528436916257636364) (lf 1974509) (lf 1974509))) (node (node (lf 120407194837147) (lf 810733703893778460) (lf 120407194837147) (lf 120407194837147)) (node (lf 1107986125593821334) (lf 8855446045267516456984) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777753) (lf 981902372551442504) (lf 1777753) (lf 1777753)) (node (lf 811091) (lf 7010528444612839030810) (lf 811091) (lf 811091))))) (node (node (node (node (lf 548875) (lf 16712130791) (lf 7969786161343779700768) (lf 548875)) (node (lf 88521223397517) (lf 837764098019508268) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276699) (lf 9150395794262824747036) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426767385) (lf 8855401037858544992332) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 1155211) (lf 3375389) (lf 7969849220534656024624) (lf 1155211)) (node (lf 8338730055520019054755) (lf 981884783653765174) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 954875284410613892) (lf 1116987273641525292) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15101305041) (lf 855765300913094676) (lf 15101305041) (lf 15101305041))) (node (node (lf 14026940553) (lf 3440973) (lf 14026940553) (lf 14026940553)) (node (lf 129204227498147) (lf 1035944471856726100) (lf 129204227498147) (lf 129204227498147)) (node (lf 12249124497688531386380) (lf 8634031088580233429044) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 66528037642313) (lf 7969885227341442498568) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 118209782210711) (lf 3424633) (lf 118209782210711) (lf 118209782210711)) (node (lf 1080961229026328720) (lf 7527082313574408159256) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430150867) (lf 9150620988537844842550) (lf 14430150867) (lf 14430150867)) (node (lf 16175194343) (lf 8560226075896518934540) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1597579) (lf 16712007896) (lf 7969786163542802956324) (lf 1597579)) (node (lf 4228128799) (lf 1053936880133685292) (lf 4228128799) (lf 4228128799)) (node (lf 4094074909) (lf 1080949679992668188) (lf 4094074909) (lf 4094074909)) (node (lf 1117015867454554264) (lf 8855401042256591503444) (lf 1117015867454554264) (lf 1117015867454554264))) (node (node (lf 112711552835717) (lf 3162411) (lf 8560226106682844512324) (lf 112711552835717)) (node (lf 1351813) (lf 981886982677020730) (lf 1351813) (lf 1351813)) (node (lf 44535120453701) (lf 8634085127377715462188) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772475619) (lf 936842188833816618) (lf 15772475619) (lf 15772475619))) (node (node (lf 14161240211) (lf 3424599) (lf 14161240211) (lf 14161240211)) (node (lf 26941055082509) (lf 1035947767908483083) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 9150593965840568942644) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 59930564976683) (lf 7453151215494289850380) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 2214797321) (lf 126452897726475) (lf 2214797321) (lf 2214797321)) (node (lf 3557187621) (lf 8855256894083166552088) (lf 3557187621) (lf 3557187621)) (node (lf 117112149942421) (lf 8855392020763685584954) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856716849) (lf 7674566193072293806102) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 13221568645) (lf 3195139) (lf 7305766428382346068006) (lf 13221568645)) (node (lf 2214830105) (lf 918833289358835764) (lf 2214830105) (lf 2214830105)) (node (lf 4228259873) (lf 810742495758942252) (lf 4228259873) (lf 4228259873)) (node (lf 14832853197) (lf 9150621006130030886998) (lf 14832853197) (lf 14832853197))) (node (node (lf 81605370723245044590002182) (lf 3359035) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 127005875298467) (lf 123151745351691) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333810761) (lf 8633895980591412068404) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029942616163) (lf 6272523563778688778248) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 86321931657349) (lf 3408231) (lf 86321931657349) (lf 86321931657349)) (node (lf 1062946280693858444) (lf 1053968763756265483) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695947) (lf 1008906378532159542) (lf 1695947) (lf 1695947)) (node (lf 1071985919098699946) (lf 8781343810401557757964) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 972865490711134356) (lf 963853892201398296) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 34638307581975) (lf 9150503878454858579992) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419557713690646) (lf 963882476215304264) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1085498367650955440) (lf 7674728322658879438870) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1630343) (lf 3162383) (lf 7305766430581369323562) (lf 1630343)) (node (lf 1008894837821472912) (lf 1053941275965161483) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14161600707) (lf 8264961094718503436332) (lf 14161600707) (lf 14161600707)) (node (lf 1843359) (lf 9150639029324633423974) (lf 1843359) (lf 1843359))) (node (node (lf 1187857) (lf 3162439) (lf 1187857) (lf 1187857)) (node (lf 127555161342088) (lf 1035940071326973963) (lf 127555161342088) (lf 127555161342088)) (node (lf 129206375243971) (lf 1035926877187407924) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407143526567) (lf 7010528434717234380808) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1237015) (lf 3309935) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 6641530511643681980440) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298454544) (lf 9150539923744552026166) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1941677) (lf 8560054939110678544396) (lf 1941677) (lf 1941677))) (node (node (lf 102815008776339) (lf 85771235688476) (lf 102815008776339) (lf 102815008776339)) (node (lf 3691421721) (lf 9150638986443679940632) (lf 3691421721) (lf 3691421721)) (node (lf 48934106603545) (lf 1117010363385823304) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023603) (lf 7010555466210603302938) (lf 2023603) (lf 2023603))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2023639) (lf 7674728328156437577760) (lf 77978150488493595035746308)) (node (lf 121506572230797) (lf 918828887084204043) (lf 121506572230797) (lf 121506572230797)) (node (lf 104466155454618) (lf 8264961085922410414108) (lf 104466155454618) (lf 104466155454618)) (node (lf 136904298930391) (lf 8634085144969901506636) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 1155085) (lf 3490077) (lf 7969930285327948841008) (lf 1155085)) (node (lf 1315075282931302404) (lf 1035927976698888203) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 98531217785703672605851654) (lf 8486421102795223040044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101206689) (lf 909809595953266710) (lf 15101206689) (lf 15101206689))) (node (node (lf 7674638256168252833928) (lf 3211601) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 6862972516324592599178) (lf 1117009263874179083) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323595) (lf 8265105214304626065460) (lf 130306155323595) (lf 130306155323595)) (node (lf 13282196226605860044872) (lf 8560226073697495678984) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 7896026205551489900678) (lf 3187075) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3959873587) (lf 8264952076524132401176) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 918836583665827898) (lf 14698602707) (lf 14698602707)) (node (lf 16175194287) (lf 7453178241490100633620) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 7158066364012550996100) (lf 1007725) (lf 7969849213937586257956) (lf 7158066364012550996100)) (node (lf 10805829787) (lf 1116987273641295883) (lf 10805829787) (lf 10805829787)) (node (lf 4228341807) (lf 8855401011470265925660) (lf 4228341807) (lf 4228341807)) (node (lf 1558312547387064346) (lf 9150593983432754987092) (lf 1558312547387064346) (lf 1558312547387064346))) (node (node (lf 7527046280383705464964) (lf 3391789) (lf 8560199086184591867974) (lf 7527046280383705464964)) (node (lf 12148056197) (lf 1053944576715079738) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852103) (lf 8855473077860397006892) (lf 48933703852103) (lf 48933703852103)) (node (lf 15772442787) (lf 972881981371777086) (lf 15772442787) (lf 15772442787))) (node (node (lf 29139004497941) (lf 3440987) (lf 29139004497941) (lf 29139004497941)) (node (lf 90673421238059478307602444) (lf 1080983766665396314) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1695823) (lf 8855491096656953032756) (lf 1695823) (lf 1695823)) (node (lf 109412288176133265261412394) (lf 8781316788803793485836) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 88520954929301) (lf 774702708119928856) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557072917) (lf 918817891968155672) (lf 3557072917) (lf 3557072917)) (node (lf 121510330671253) (lf 9150548933142830039098) (lf 121510330671253) (lf 121510330671253)) (node (lf 13577312605488510795824) (lf 6494019608349008805910) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 7453376409769309945894) (lf 11074183301)) (node (lf 6509830161) (lf 963869285364187188) (lf 6509830161) (lf 6509830161)) (node (lf 401441) (lf 8043591158634331406380) (lf 401441) (lf 401441)) (node (lf 15101304989) (lf 8486511200076538052698) (lf 15101304989) (lf 15101304989))) (node (node (lf 1433745) (lf 3506491) (lf 1433745) (lf 1433745)) (node (lf 11208532105) (lf 126453166161992) (lf 11208532105) (lf 11208532105)) (node (lf 99135754527527676485877828) (lf 7822257255745224917044) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 61029808136231) (lf 7010438362724686807048) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 117108257235077) (lf 3228009) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228259887) (lf 1117019160485757030) (lf 4228259887) (lf 4228259887)) (node (lf 1958095) (lf 1116992771199664182) (lf 1958095) (lf 1958095)) (node (lf 7315742765) (lf 7674566187574735667212) (lf 7315742765) (lf 7315742765))) (node (node (lf 1269787) (lf 1008889888743620632) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 8265105198911463276568) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 1117004865827602504) (lf 119311441649815) (lf 119311441649815)) (node (lf 958547) (lf 7969930271034297679894) (lf 958547) (lf 958547)))) (node (node (node (lf 79791760533807327459983364) (lf 3293455) (lf 7453376411968333201450) (lf 79791760533807327459983364)) (node (lf 2885984291) (lf 1080962875944468532) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 837764093523214380) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1794207) (lf 972852294557827080) (lf 1794207) (lf 1794207))) (node (node (lf 2214731785) (lf 3293511) (lf 2214731785) (lf 2214731785)) (node (lf 58827026571307) (lf 1080976068271767563) (lf 58827026571307) (lf 58827026571307)) (node (lf 8043708269824413548682) (lf 7822338320538517733428) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407143297191) (lf 8781415865796572561416) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 84022336846697872777953286) (lf 3441009) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452263) (lf 9150287705672744402968) (lf 16040452263) (lf 16040452263)) (node (lf 132505178579089) (lf 8634040096878999814198) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856897103) (lf 8560081960708442816524) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 8043618172539944263818) (lf 981870490002604060) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120623129) (lf 6862963500321660567580) (lf 8120623129) (lf 8120623129)) (node (lf 66526426882121) (lf 1053965465221333064) (lf 66526426882121) (lf 66526426882121)) (node (lf 135255098540210) (lf 7453340374375221149722) (lf 135255098540210) (lf 135255098540210))))) (node (node (node (node (lf 1335429) (lf 16577650871) (lf 7969903254934091546656) (lf 1335429)) (node (lf 720662262378037388) (lf 963864887586111532) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 499771) (lf 9150404801462079504412) (lf 499771) (lf 499771)) (node (lf 123709622493337) (lf 9150621000632472748108) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 80999653353768227677749252) (lf 3227941) (lf 7969930293024530235454) (lf 80999653353768227677749252)) (node (lf 1351843) (lf 1080963975456096310) (lf 1351843) (lf 1351843)) (node (lf 127007486173379) (lf 7896161321232462676012) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859683) (lf 909811794976522266) (lf 1859683) (lf 1859683))) (node (node (lf 10134659219) (lf 3375445) (lf 10134659219) (lf 10134659219)) (node (lf 8633913991695749628042) (lf 1008923973604081750) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886871693) (lf 9150548929844295155764) (lf 130305886871693) (lf 130305886871693)) (node (lf 1908967) (lf 5903624713299868942348) (lf 1908967) (lf 1908967))) (node (node (lf 18143619768329) (lf 3416479) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170899) (lf 9150395792063801491480) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 7822338323837052616762) (lf 14698569875) (lf 14698569875)) (node (lf 16040943791) (lf 7453205263087864905748) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 4630585349) (lf 1933532) (lf 8560226089090658467876) (lf 4630585349)) (node (lf 10671579287) (lf 819754097556504628) (lf 10671579287) (lf 10671579287)) (node (lf 12819325111) (lf 8855446047466539712540) (lf 12819325111) (lf 12819325111)) (node (lf 14832853147) (lf 9150666041026793046100) (lf 14832853147) (lf 14832853147))) (node (node (lf 253969) (lf 3178801) (lf 8560262136579375169606) (lf 253969)) (node (lf 10847144912192639614982) (lf 1116994971498381370) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964745) (lf 9150666019036560490540) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709701) (lf 972888578441543754) (lf 15906709701) (lf 15906709701))) (node (node (lf 46732801122309) (lf 3318163) (lf 46732801122309) (lf 46732801122309)) (node (lf 130303739125901) (lf 1035951066443415563) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214727) (lf 7822257256844736544822) (lf 5302214727) (lf 5302214727)) (node (lf 131407411962059) (lf 7674521151578461880332) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 119307817394327) (lf 819738704393715736) (lf 119307817394327) (lf 119307817394327)) (node (lf 12148162708) (lf 1008889885857742872) (lf 12148162708) (lf 12148162708)) (node (lf 990909030104334484) (lf 8486511182484352008250) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192074449) (lf 7010555464011580047382) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1105927) (lf 3178761) (lf 8781559997477323096102) (lf 1105927)) (node (lf 88521223381137) (lf 981883680853491723) (lf 88521223381137) (lf 88521223381137)) (node (lf 5033730115) (lf 8855247897879028072492) (lf 5033730115) (lf 5033730115)) (node (lf 8265136760400524181660) (lf 9150621008329054142554) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 1695883) (lf 3309887) (lf 1695883) (lf 1695883)) (node (lf 15637733513) (lf 136348502523976) (lf 15637733513) (lf 15637733513)) (node (lf 58829979623499) (lf 8633913994989921583156) (lf 58829979623499) (lf 58829979623499)) (node (lf 108203214782563847118569510) (lf 7305604282303086018568) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 117110136348821) (lf 3391851) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 1080992562758418538) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 8855355989767643299894) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177963) (lf 8560027917512914272268) (lf 16175177963) (lf 16175177963))) (node (node (lf 85231410240267290920763402) (lf 1116976279532273688) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135801968320663) (lf 8265123213309972791320) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577650887) (lf 1035944469373550664) (lf 16577650887) (lf 16577650887)) (node (lf 974931) (lf 7969714100451206758426) (lf 974931) (lf 974931)))) (node (node (node (lf 10268778629) (lf 3211543) (lf 8781541985277836836906) (lf 10268778629)) (node (lf 11476967587) (lf 837769595577647158) (lf 11476967587) (lf 11476967587)) (node (lf 11953832472922519257092) (lf 8855274919476792344620) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1843297) (lf 792710508083281932) (lf 1843297) (lf 1843297))) (node (node (lf 5436088337) (lf 3490121) (lf 5436088337) (lf 5436088337)) (node (lf 58827831894059) (lf 1117004867103031372) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058124478159274122) (lf 8486421107193269551156) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8781695141208057757862) (lf 7305766411889671651336) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 84023517546408279781031942) (lf 3359091) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11216124826914795126800) (lf 7527046284777389129752) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1080978823360118928) (lf 8634058111277509328950) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 110620845065368920025317422) (lf 7969876222341210996748) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 18143888236565) (lf 1053928084040663068) (lf 18143888236565) (lf 18143888236565)) (node (lf 991257) (lf 6715425576528734748700) (lf 991257) (lf 991257)) (node (lf 66526963769429) (lf 1117019159478976584) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023543) (lf 7969930273233320935450) (lf 2023543) (lf 2023543)))))) (node (node (node (node (node (lf 548869) (lf 7986798647) (lf 7453250305681208459296) (lf 548869)) (node (lf 10478020867438799962124) (lf 810742494416699403) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 94905178124558541550600218) (lf 8486313007608072929308) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526963769417) (lf 8265096220299510841420) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 221195) (lf 3244315) (lf 8560262121186212380714) (lf 221195)) (node (lf 15235080355) (lf 954863185621057590) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289221) (lf 1035922479140896812) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401054597152) (lf 936825696562053132) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 14026940557) (lf 3342667) (lf 14026940557) (lf 14026940557)) (node (lf 102816082665643) (lf 1008922873824018516) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928820162629) (lf 8043735278220454035508) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642343) (lf 7674728314962298044424) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 118208171548823) (lf 3252619) (lf 118208171548823) (lf 118208171548823)) (node (lf 16174686381) (lf 6715425574329711493144) (lf 16174686381) (lf 16174686381)) (node (lf 5839167571) (lf 9150593966940080570422) (lf 5839167571) (lf 5839167571)) (node (lf 16175194347) (lf 8560199054298754662412) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 1597575) (lf 16712122600) (lf 7969759141945038684196) (lf 1597575)) (node (lf 1302559) (lf 1035922479140667403) (lf 1302559) (lf 1302559)) (node (lf 499757) (lf 1008892084880998428) (lf 499757) (lf 499757)) (node (lf 9150593986187843240088) (lf 8265105231896812109908) (lf 9150593986187843240088) (lf 9150593986187843240088))) (node (node (lf 112711552868493) (lf 3260711) (lf 7674755369545411149892) (lf 112711552868493)) (node (lf 1417381) (lf 102263910105146) (lf 1417381) (lf 1417381)) (node (lf 1035945575395639430) (lf 9150548925446248644652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925347) (lf 972865488697360416) (lf 1925347) (lf 1925347))) (node (node (lf 12013723795) (lf 3539285) (lf 12013723795) (lf 12013723795)) (node (lf 33538124898341) (lf 1117010364661170262) (lf 33538124898341) (lf 33538124898341)) (node (lf 121509793800333) (lf 8486511179185817124916) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974505) (lf 7010429357724455305228) (lf 1974505) (lf 1974505))) (node (node (lf 5972893719) (lf 3383707) (lf 5972893719) (lf 5972893719)) (node (lf 12550824083) (lf 8264961083723387158552) (lf 12550824083) (lf 12550824083)) (node (lf 12544308434414017740820) (lf 9150503897146556252218) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 62129856946257) (lf 7969885233938512265236) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 9463472261) (lf 16510730430) (lf 8781415882289246978086) (lf 9463472261)) (node (lf 1564831) (lf 98965375221812) (lf 1564831) (lf 1564831)) (node (lf 860289795624386718) (lf 9150666010240467468316) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 990912328639266970) (lf 8855446079352376918102) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 385055) (lf 3424565) (lf 8560262142076933308496) (lf 385055)) (node (lf 12282355879) (lf 119852807815179) (lf 12282355879) (lf 12282355879)) (node (lf 57730333745221) (lf 8043600170231632674868) (lf 57730333745221) (lf 57730333745221)) (node (lf 129757540286628) (lf 1044953869060997208) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 99516339626131) (lf 3490145) (lf 99516339626131) (lf 99516339626131)) (node (lf 1062946280693907620) (lf 1117015861950873696) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1712335) (lf 954863182198407222) (lf 1712335) (lf 1712335)) (node (lf 1071986469458690218) (lf 7305604284502109274124) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 119307817394313) (lf 918817896196046872) (lf 119307817394313) (lf 119307817394313)) (node (lf 4228309015) (lf 7896125281440327368728) (lf 4228309015) (lf 4228309015)) (node (lf 12618104419557713788998) (lf 9150639005135377612858) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1085498367919587536) (lf 7969849206241004863510) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1122439) (lf 3326217) (lf 7969786166841337839658) (lf 1122439)) (node (lf 8264866511433774596240) (lf 1035926879402246196) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14161584323) (lf 7822239236948668891180) (lf 14161584323) (lf 14161584323)) (node (lf 1843415) (lf 9150639026026098540640) (lf 1843415) (lf 1843415))) (node (node (lf 1695903) (lf 3178821) (lf 1695903) (lf 1695903)) (node (lf 96768164659336) (lf 981896878281670732) (lf 96768164659336) (lf 96768164659336)) (node (lf 113813212455107) (lf 963869282075738164) (lf 113813212455107) (lf 113813212455107)) (node (lf 135805324288199) (lf 7010510420318724866056) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7822230218758660702340) (lf 3162479) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702695) (lf 1117024657037197323) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192721) (lf 8486457137089800208438) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177933) (lf 7305676342096147333132) (lf 16175177933) (lf 16175177933))) (node (node (lf 102814874558611) (lf 810733704162213916) (lf 102814874558611) (lf 102814874558611)) (node (lf 1107989974220062870) (lf 9150593950447406153752) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287348821) (lf 1008923970718318664) (lf 53332287348821) (lf 53332287348821)) (node (lf 111830139851395718072385586) (lf 7305676349792728727578) (lf 111830139851395718072385586) (lf 111830139851395718072385586))))) (node (node (node (node (lf 286739) (lf 16712130775) (lf 8781442900588476366880) (lf 286739)) (node (lf 121506840682651) (lf 94562832187403) (lf 121506840682651) (lf 121506840682651)) (node (lf 105015911211163) (lf 6863008536317934354460) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622509781) (lf 9150548943038434689100) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 1269899) (lf 3391773) (lf 7969885249331675054128) (lf 1269899)) (node (lf 1351717) (lf 1008906381149601846) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 7822338316140471222316) (lf 1630279) (lf 1630279)) (node (lf 15101304993) (lf 936830094608564244) (lf 15101304993) (lf 15101304993))) (node (node (lf 11879587985) (lf 3457357) (lf 11879587985) (lf 11879587985)) (node (lf 129205167038635) (lf 1053958870366240852) (lf 129205167038635) (lf 129205167038635)) (node (lf 12249124496039062568972) (lf 8855392017465150701620) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1621361844068098150) (lf 8560181037701221892104) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 6715326495144419672198) (lf 3449251) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466419) (lf 7822230218754297856024) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 8855491097756464660534) (lf 14698586323) (lf 14698586323)) (node (lf 132507192058063) (lf 5903651739295679725588) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 1335443) (lf 1007723) (lf 8560081973902582349860) (lf 1335443)) (node (lf 2080595991) (lf 1080958476085461003) (lf 2080595991) (lf 2080595991)) (node (lf 4094009373) (lf 1116978477548503068) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 9150548947436481200212) (lf 1794139) (lf 1794139))) (node (node (lf 112711552966797) (lf 3195179) (lf 8560262135479863541828) (lf 112711552966797)) (node (lf 99517413499013) (lf 1008908580441292858) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964805) (lf 8855446056262632734764) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007363) (lf 972870985852846122) (lf 15504007363) (lf 15504007363))) (node (node (lf 7748434236364146507923) (lf 3490135) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 90673421238059478307651620) (lf 1035947770391609434) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132620) (lf 8634112153373526245428) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 61030076604459) (lf 7674512144379207122956) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 48930482233353) (lf 136348770959367) (lf 48930482233353) (lf 48930482233353)) (node (lf 3557187605) (lf 9150404799263056248856) (lf 3557187605) (lf 3557187605)) (node (lf 121510599237829) (lf 9150539925943575281722) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129454063665) (lf 7969714098252183502870) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 7969849215037097885734) (lf 10000375941)) (node (lf 53328528777241) (lf 954862086109429812) (lf 53328528777241) (lf 53328528777241)) (node (lf 499761) (lf 7527082324569524437036) (lf 499761) (lf 499761)) (node (lf 14832853149) (lf 8855491115348650704982) (lf 14832853149) (lf 14832853149))) (node (node (lf 1187979) (lf 3391803) (lf 1187979) (lf 1187979)) (node (lf 127005875364007) (lf 123154631229512) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852041) (lf 8855256909476329340980) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029942616135) (lf 7010393326728413020168) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 99516339658901) (lf 3424615) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 1053968765970890854) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 1035927976699035702) (lf 16040714443) (lf 16040714443)) (node (lf 1941613) (lf 6272613637970259607564) (lf 1941613) (lf 1941613))) (node (node (lf 972861642219094152) (lf 981868287690473483) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 65425170161703) (lf 7896161310237346398232) (lf 65425170161703) (lf 65425170161703)) (node (lf 12618104419007622332438) (lf 981896874993221704) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1085497268139327664) (lf 7969876227838769135638) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 1122313) (lf 3211535) (lf 7453340383171314171946) (lf 1122313)) (node (lf 1008894837687255184) (lf 1053941278180196404) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15235342531) (lf 8633895976193365557292) (lf 15235342531) (lf 15235342531)) (node (lf 1794263) (lf 9150666050922397696102) (lf 1794263) (lf 1794263))) (node (node (lf 1140957193) (lf 3211591) (lf 1140957193) (lf 1140957193)) (node (lf 127555161325704) (lf 1035940073810214988) (lf 127555161325704) (lf 127555161325704)) (node (lf 129207314784459) (lf 1053941275965325364) (lf 129207314784459) (lf 129207314784459)) (node (lf 127008828350631) (lf 7305676339897124077576) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 30238650343447) (lf 3342703) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226795) (lf 6715317487938654404632) (lf 12819226795) (lf 12819226795)) (node (lf 132505178595533) (lf 8043744286519220420662) (lf 132505178595533) (lf 132505178595533)) (node (lf 15906480301) (lf 7010555458514021908492) (lf 15906480301) (lf 15906480301))) (node (node (lf 120409073868947) (lf 918820095219302428) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120623157) (lf 9150666008041444212760) (lf 8120623157) (lf 8120623157)) (node (lf 53332287348809) (lf 1008926169741606984) (lf 53332287348809) (lf 53332287348809)) (node (lf 1859795) (lf 7453277323980437848090) (lf 1859795) (lf 1859795))))) (node (node (node (node (lf 1106053) (lf 2023607) (lf 7969876233336327274528) (lf 1106053)) (node (lf 121506840682645) (lf 918828891312324652) (lf 121506840682645) (lf 121506840682645)) (node (lf 104466155389082) (lf 8486322014807327686684) (lf 104466155389082) (lf 104466155389082)) (node (lf 123709622509721) (lf 8855446073854818779212) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 42334217707533) (lf 3522845) (lf 8560226095687728234544) (lf 42334217707533)) (node (lf 1315079680977813508) (lf 1035927979182309430) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 98531217821732469624815622) (lf 8633995055385167888428) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890961617) (lf 972859991139221526) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1204243) (lf 3244369) (lf 1204243) (lf 1204243)) (node (lf 8633859947400709554314) (lf 1117009265149542484) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082829) (lf 8486466143189543338036) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621361844068098120) (lf 8560262102494514708488) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 7896026205551422750854) (lf 3219847) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282405043) (lf 8486313005409049673752) (lf 12282405043) (lf 12282405043)) (node (lf 14430134467) (lf 1035930175722291258) (lf 14430134467) (lf 14430134467)) (node (lf 16040943847) (lf 7969687075554907602964) (lf 16040943847) (lf 16040943847)))) (node (node (node (lf 1089541) (lf 892989) (lf 8560145024297365651492) (lf 1089541)) (node (lf 10805829783) (lf 1116987274916986924) (lf 10805829783) (lf 10805829783)) (node (lf 4228341791) (lf 9150548916650155622428) (lf 4228341791) (lf 4228341791)) (node (lf 1558312547386998810) (lf 8855473099850629562452) (lf 1558312547386998810) (lf 1558312547386998810))) (node (node (lf 7527046286980976582794) (lf 3457325) (lf 8781560015069509140550) (lf 7527046286980976582794)) (node (lf 1368103) (lf 1080966174479351866) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 9150620983040286703660) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638225093) (lf 936857581996605510) (lf 15638225093) (lf 15638225093))) (node (node (lf 46731190542357) (lf 3473755) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318390292645) (lf 1117012563415990362) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 9150639001836842729524) (lf 5436465227) (lf 5436465227)) (node (lf 109412288167125515646877738) (lf 6272568601973985820684) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 84122774184073) (lf 810731504870522904) (lf 84122774184073) (lf 84122774184073)) (node (lf 93091568025196665124454420) (lf 954846689523990552) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 990910679573217476) (lf 8265123232001670463546) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13577312605488242360368) (lf 7010528442413815775254) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 7969885243834116915238) (lf 13221666949)) (node (lf 87046200935750735069642768) (lf 963869282075574283) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1441185969645944864) (lf 8264952087519248678956) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 14832804045) (lf 8634085152666482901082) (lf 14832804045) (lf 14832804045))) (node (node (lf 1695889) (lf 3522875) (lf 1695889) (lf 1695889)) (node (lf 15637733541) (lf 128652189450312) (lf 15637733541) (lf 15637733541)) (node (lf 99135754527527676485861384) (lf 7896044232040197341236) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108203214782563847118798918) (lf 7674521149379438624776) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 117110136316053) (lf 3309929) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449485359) (lf 1117019159478976523) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 8265060179407863906358) (lf 1712209) (lf 1712209)) (node (lf 7584194637) (lf 7969714092754625363980) (lf 7584194637) (lf 7584194637))) (node (node (lf 50031738724379) (lf 1053925882802143243) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642742935) (lf 8486466127796380549144) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134471) (lf 963886874261880904) (lf 14430134471) (lf 14430134471)) (node (lf 958515) (lf 6272613645666841002010) (lf 958515) (lf 958515)))) (node (node (node (lf 9740205138888510980100) (lf 3326223) (lf 7674737340853250474026) (lf 9740205138888510980100)) (node (lf 2886000675) (lf 1116991672695062580) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 7527109346167288709164) (lf 1613893) (lf 1613893)) (node (lf 1761487) (lf 666609718516678668) (lf 1761487) (lf 1761487))) (node (node (lf 3288473609) (lf 3342663) (lf 3288473609) (lf 3288473609)) (node (lf 32438613270563) (lf 1080976070084001868) (lf 32438613270563) (lf 32438613270563)) (node (lf 8634004080183119200394) (lf 7896125296833490157620) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 135805189808295) (lf 7010555456314998652936) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 84023517438318590189256710) (lf 3457393) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040583343) (lf 6641602569237720039448) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353681) (lf 8855401025763917086774) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856897071) (lf 8781442889593360089100) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 8043618171440365453450) (lf 1008892087766876188) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 434201) (lf 774704902646890524) (lf 434201) (lf 434201)) (node (lf 48934106505241) (lf 1080987063388209224) (lf 48934106505241) (lf 48934106505241)) (node (lf 991349) (lf 7969849208440028119066) (lf 991349) (lf 991349))))) (node (node (node (node (lf 1597573) (lf 2039929) (lf 7969930276531855818784) (lf 1597573)) (node (lf 990879889489084564) (lf 981879282806915083) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4094124085) (lf 837755297430192156) (lf 4094124085) (lf 4094124085)) (node (lf 136903762026649) (lf 8855491109851092566092) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 81000833945388945089052676) (lf 3309861) (lf 8560262132181328658494) (lf 81000833945388945089052676)) (node (lf 11611185315) (lf 1116992771199516679) (lf 11611185315) (lf 11611185315)) (node (lf 127008023044291) (lf 8265096202707324796972) (lf 127008023044291) (lf 127008023044291)) (node (lf 7181492323) (lf 909811795379175450) (lf 7181492323) (lf 7181492323))) (node (node (lf 10403094675) (lf 3391829) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 1080981567373705302) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 8265123228703135580212) (lf 121510062301381) (lf 121510062301381)) (node (lf 136905372803303) (lf 6051198665889813790732) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2214797335) (lf 3441021) (lf 2214797335) (lf 2214797335)) (node (lf 12550856883) (lf 819738699897421848) (lf 12550856883) (lf 12550856883)) (node (lf 8043744303020015894674) (lf 7896125300132025040954) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040911055) (lf 7969714097152671875092) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 2483134469) (lf 2023663) (lf 8560262117887677497380) (lf 2483134469)) (node (lf 12819095707) (lf 837768495797583924) (lf 12819095707) (lf 12819095707)) (node (lf 12819325103) (lf 9150593952646429409308) (lf 12819325103) (lf 12819325103)) (node (lf 121510733373595) (lf 8265123247394833252438) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 385041) (lf 3211569) (lf 8781695123058330501190) (lf 385041)) (node (lf 10847144912193109417990) (lf 112159514787912) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259986953) (lf 819754093060210740) (lf 57729259986953) (lf 57729259986953)) (node (lf 15637979301) (lf 972891876573773904) (lf 15637979301) (lf 15637979301))) (node (node (lf 83417800140907063963435012) (lf 3375457) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318390243469) (lf 1035951068926492768) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 8043618185729653817398) (lf 7449731147) (lf 7449731147)) (node (lf 131407411962027) (lf 5903651734897633214476) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 119307280507017) (lf 837753102903230488) (lf 119307280507017) (lf 119307280507017)) (node (lf 99517749035156) (lf 1035911484024619032) (lf 99517749035156) (lf 99517749035156)) (node (lf 990910679573102740) (lf 9150593969139103825978) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 132507192074417) (lf 8560081966206000955414) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 73735) (lf 3211529) (lf 7969930279830390702118) (lf 73735)) (node (lf 123705863938201) (lf 981883684142137396) (lf 123705863938201) (lf 123705863938201)) (node (lf 6644342851) (lf 9150395803058917769260) (lf 6644342851) (lf 6644342851)) (node (lf 15101288663) (lf 9150639022727563657306) (lf 15101288663) (lf 15101288663))) (node (node (lf 1302663) (lf 3350935) (lf 1302663) (lf 1302663)) (node (lf 11879620745) (lf 136347495497739) (lf 11879620745) (lf 11879620745)) (node (lf 99739700883462732043010058) (lf 8855274923874838855732) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108608643271) (lf 7674566185375712411656) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 117110136283269) (lf 3441003) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228243495) (lf 1117021359509012586) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 9150503894947532996662) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941739) (lf 6272640659568023879692) (lf 1941739) (lf 1941739))) (node (node (lf 85232590831888008332066826) (lf 1116976278524854283) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855784546461073558) (lf 9150566928849641881624) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14430036119) (lf 1053958868151468104) (lf 14430036119) (lf 14430036119)) (node (lf 974899) (lf 7453223280784909303834) (lf 974899) (lf 974899)))) (node (node (node (lf 10268844169) (lf 3227927) (lf 7674755355251759988778) (lf 10268844169)) (node (lf 12013838499) (lf 100064618414134) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 9150422824656682041388) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332287299617) (lf 792710508485935116) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 5436219409) (lf 3162443) (lf 5436219409) (lf 5436219409)) (node (lf 58827831861283) (lf 963886874261880843) (lf 58827831861283) (lf 58827831861283)) (node (lf 1679437) (lf 8633995059783214399540) (lf 1679437) (lf 1679437)) (node (lf 9076843046387410583718) (lf 7453340364479616499720) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 87421443301523) (lf 3391859) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702701) (lf 7822194189957278826520) (lf 11879702701) (lf 11879702701)) (node (lf 8855446076609906966672) (lf 9150566945342316298294) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13503521126143666798638) (lf 7453376395475658784780) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 18143888236557) (lf 1080949681804935196) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 6862999529118679597084) (lf 1531963) (lf 1531963)) (node (lf 53332287332377) (lf 1080992560946430024) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147495) (lf 8560262112390119358490) (lf 8121147495) (lf 8121147495)))))))
set_option maxRecDepth 524288 in
private def p43638 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c27c523b878a0b0291cc05f019a21b44ca885d00ee00148e251e3871203aa478c0cd23c605da438c0cd10da21c44ca898710ba23c403a8007092513f604984fca46f01ac1b380eaa46708c40439232a46b0f348e75233823648c61e6920091cf239c23e522181ee14f4910522d8a6e017c230922ca45f017c916c4b9092948a691480cca457244c2b551c9a3920332914c87110c201da43bc8770199489e02f819d02ed489639784e4a44711943605221897e213e02f884ea43f21b406651c5a38a0aea90ec1a3239d25fe4ce897f0fcd486e02f803b00e547b60ce80f506a6473e02f91e1127a22a415c800f000a473a8f0c05f10ca220c8f648dba3c20afa44cc96b11b5213600a80cd11322132458c93d1161486603482450ba60642475c98711d523de46f88f6911724f4445486f90de03328e9c401019a474c0ee521786d61f1a435c86110d50c062008300a42b162c31a521381120c02467c99d119d214e49e8852a42320e44c5899d1335216e42d8924a41f160c3414933933a24ca4c6c98f131921d643a80cc923f267448f520d829e0ef2905c2c707c1482616583e09333266441c52078a9203aa42bc10110ad22be0668899115d22b64ca88aca40b09dc36a82c0a407261c4524861930e2182900c061019a478c0be51ff81fe0332466c9a7119947f6088869904d922fe45788bf06f921a64cb8868917b22f41be50f98fce20e487c897c933f267c41c51f38112018c13b91f30606228c8fdc997115d47868f088a4a3bb018c8f948a1854e0d1a42bc08d008e02c242ac8f7019a215c43b484b914222a4425885510ba23d48ee51f990e20332427c0cd10da21c4425884f10ba23c48eed1dd00ed47de4c388f0a3eb22a449e88f4a3e709dc15d51f1834646fa8a4c049229147be08d91de90ff018407b81a3019a21b4438884b109e217443f91ed80e6000c0ba48bf932e22fa8f5c09323d3150c07551e7a3c603328efd1df019947964c3887ea3c721fc8f0c98710e1477e439914702e9230e42a88c2a3bb001c24a487b932a21ea8edc061007603d40ce91bf80e603348df885c911325ac44451d988ee1b1a8e5d1cb1141475e11781748103019c04051d5932a2282442c997110923b64ca88eca3a7221444cc99710dd095e425889904ad47268e4887483eb023c0fa51d1823a063a440c88112d6229a8e7c17500e6473643d91cb932a21728e1c091238544fe049913ea3930ae48e3c855115125764ce895ca38b22a4066885510e9470e1b7831883f3023c0fc51c184ee0ae20fcc12503f122f606688bd237f265443651bd8e52209a4bbc7b310b321644bb51bb85560eea8dcc08f03f146de3c68846a36b181c2b1870d22c546ce32b85b6a36318444144287850a0a1c3fa485b90b6264a8d7c5630d0146b60c483e4a3571ffc3858824a353075c10251a78e9e20f28d2c14f233d468e088826aa343201424885c6a33f0e5c1de518f90721a148c7899aa33b2044414519b84fe00d28ccc80f0c3220a28cbc15d0b7146561cc83bca3271a048c8c91f231f26744a0518d84ba054410f518b8b1a184c463c65902a216e2140c8390502231a8c4c39902ae0ef28c3c64d107926064c087e6a30b2244490c98f124124c649889a71119460e4058846a30304ac3fa471f8e3e45fe4068826a2fb24e44a488d4a2f724748bcc9a7126145de2e3891d1253269c4945175882a105c1d28316a2e7263c46351718cb602941308220a2df0a2c1b88316a2db20242f981730b9145ae1b78314a2d30db418b51678cae1dac2428528a2cb1d8432684ef0a51458e41286810b0726344c789428af315e406b8582a2c31b048afc83b0b6d45763fc85e90b0e168a8adc01b006212328acc4150832024413e836f062d455e2ef85d7025d44662359118a2ab024c2a5846b09f9454e08e8160a2a3454478984b71e1945467878f1509763c2a8a7c37d229b22844ca88bc9e1f133425a8f0ea29701b42528819094545260338109038202028a3c96b11011b9e25286df8dbe1b9c3fa514587320eea8a1c0dd01c600d2140c98f133d09fe13f82810fe94506036854b094544fe2a684fca27b1f1c3e7913b86d644e62aa80eaa26f048c2cf51358ca614ba899c23b0cf544c6406882aa25f2054724512d8062119c234816907721fd2895c10900ce071c0405129838618b2893c11d02c54496329853284df034406f826a84d309bc0698268a247202c41451218d2a447e2a38580a23b0394135511b821e0e3288cc0930a9613d288bc2ab0d91442e0498465221544562a2911380da118c25251118a8a1602887c0670a8a1292886c067021a0202885c5130a8613d2884c5450945441e1dd9105856a0a861508034a2071dbc880c65b107943fe41884dd0ea643f631990fb907224c487cc9a7133143de39d90f586e20c62879c283062943c6418875309ba1cd2877c32f21db20e445b8979134143ae3b790e98ca620f2873c83109ba18e2872c6f521ad438e091812d043d438609681f2a1bf16442c98034a1bb43743aa82ab1a69437615382ab18b9436e3ac837b0f71436641983950866107420150d785060db416850d59062162c31950d38bde157486550d18eae142a6b8d0d11a92181c6b850d18be217d46a650cf86f61d6419748258fee2092866c55f0ac63862865c49109a9) (q (ReplayFast.packedGroup 6 0x2241ad91d2915f02241ad8401115d4bd68e582baa5e7481424652f18a8a1292977c1670cb20882976c58d0b6d25b64b689350c654bae139921b23960ae2974c55309494b9e1cb83baa5cb196c934428185020eda971c069048603aa970c69504d94b7e42e91d52599086610c883ca5bb09140c752db8ec21d2a96cc76122014b5e1e49242a5ab1e943be52d38d4e1b02968c75d259f1e1c3a452cd878a490a92cc06924b14b2e3e1883ca5931a54135421b843620f2963c247088d4b1632b883ca587217c44d8294a583100411881dca57f1da41a552bd86d2091c92752bb8ece440289cc24722714ae60b1816b02420eea95bc6ad0e954ad608580808f131e2407552b38ece20f2958c11d032d4abe42c897ca4d7090c034926aa55b064401884a2a557006c040528da51a100a954c46309454a9e1a986d10f561df294fc551253d4a3e201928f11a94a961e491d72547220415f52a18f5a1dfa94fc5df09514a762a884a2a5370f248eb52998726100a94bc6570b714a563b59134a527177c25152918a8a15ea947c9390c654a364668998a517118c2e884a2a513118c246522b929221dc42e88f724554a1e3b58528a50b133c03d522b80ee001c249514f86a61b443d5914f057521e64a4922a8543051c150401590f20052941c46309554a062ef8196a4ff218403b527d8aa6444a93dc655107944e61bb9138a4f3090c93bc11d031d49d64718838a4e70ddc938c55301d522fe1a888bf0605494e921888123ad48ce49787e6a45f21ec8eb522787fe111a912c1070a4602d2910c7630691487e0258872a40b11a423387f486870d0c41e51f380e647348eb51ed9336251c34051db822215ea8e2c911133545462c484790b450f9e025808087bf0f7c3f683e6a25b47d424a50d180c6471246dc06311b51b9e03686e6a19f015c8964f0f81164882425c0651095269e11591da914b018c452430181120c024d2c08b2449268e1af923293430194902499d8e0a45424cbc06d24a526561159226931f08ac8f649878a7248ba4c2c35923e526062678f0e80ef017c03b407380be01ca03cc05f00f101d602f807480f7017c03d4735905e1cd239bc82f0e6d1cce41787328e6320bc3984637906218da319c8310c65077604381dc8573018c15c430381120c0a0efc08703bd078604381e0892f019424b449580ca125204ec0850139138604584e089270194249449b80ca126a24cc06509310af603182bc8583018c16042bb80c60aea15fc063057d05f6030817c82ef01840bb417980c205e20bdc06102f505d6030817489bf022c26f44e38116138a04fc085013d028604280a092f3158486843b78ff60eda2d4c7f90b51169e3fc85a68b4b1fe42d2430581120c12272c08b09c9100e41984028c7320c431c4635906218d2204c8330811101e4198406880b20cc20245a38ff2168a4b7c427219d25b64c78980929f263c4a7492d931e24b24b3c99d1309242e4ce890a916b267445a488f933a223a4aac98712a922764c3889c9293265490f4849932a212247fc99512cd23964ca88fe91c7239447148d791ca235a465c8e5119522ee47288ba912f239444b49479292251a49cc949127124be4a4892e924b252449249119292244247ec94911f922564a4889492c325e44b0495192f22542487c979121d23ee4bc88fa90a3269c428495b934e256a4a5c9a71295237e46f896e92b3237c4ac491b91be246a49ec93d12d9255e49e8956913f24f444f48e9932e23a244dc997113520e64d288389337268c41c4985933620e24c1c9a110711f9e4c287e692fb260c3f3485192fa1f9a00ac851002921264248014a487018c92151d7823601848eb518d8cb2463290ac831242946c640791b0a2df02448b75169812245a28b5c09122d544260369108a223043488851218222448227ac09309e902e604680b8816b023405a50e580d6439227bc09309ed13ee04984fa85a301ac168431d81220c7218ac09106290c5e04883168633024418c50f3812243ca18dc091063543de04890f6894b01b4252418f80d2063a0cac0690329065e03481968167023405940b1811a02c205bc08d016d064e0348192832301a40c850e1811e43820f9c08f03e507c604781f083ef023c0fb44a780da129a254c06d0951128e03684a2a28311ac8a0526f809a44aa86bc06b21ad49b60238101010149ae1bb9206a4d31dac41e51d18d5211d20dac23700d206d48e852678d6600d2932c761107922de4bc88b6a4c71a9c3a5526180d208dc0dd818ea43b1dbc1a34f9d9f3a07fc0fe8f2c9f3b3d4c1008f9ca3ff008c01884a4a38308ec3498266920f1a4c13444ab80da12aa46ec93d11b922a607b921c9117222c45448d98792473a452c35f046210048e08439114a261c46c486d91be241a429c01510a622a212bc0fb011647fc33f825710d9497e0478241249d49761c9841f21f1496e62a83f91955496611b80eaa4af060409748af915e0c1287ac09121e94956026910c8c6318c487c523b80c648ea439c1090101033643980cca3ff14dc8ff5253822649462a280eaa49f044c4b5c54701d521e64b58878a49b017c8df524b8f5a15aa924c1070449491e0449200a48b23b442e522588c2489246dc8db0199490e1ac91c0a483044c91e523f91de24064cb8900a47b02441b280ea89f3) (ReplayFast.packedGroup 6 0x50640cb918b281e02340479421036a088c41d9389154a2c5c3fc8433083a0e54419809301220fac53d83c1077a0a8c3f88a370e964a345b15421805203640c79419032e0234047821d029e4e24a0fcaa5283b0fac53d541b90b61692a0cc08d011e06e40de821c922b24544cf5417a716168aa0ac83112cd3e4e7c982031e89504e0fe81ff1e4d50461008f56a81f00a406c818f032e503c8cc8abca81f0fcc53e540da39a05d2a05c053016950263ed87e50b8d501e0c4858d0b6e178ca02c55122254a363aa82fb2519500e466840285130a2414587f4a80302241a88874a7ff14f4230849b247f48fc272457f822615fa9fec53f08c21b5424d53fb8daa12629fcc11b11e14fde0a983c0834b06940bd53f5847e103c0f853f3821e4fc611c80eaa7df043c9f6c23b01d54fae2a984a8a7d31f142a2857ca7cf0d9419b93e584fa0c529f1c23910d5465e32a860f0b1a465a9f0c5030a023ca29efc85913213e267c48492a7bb3cc40d28f18a7b71d343b084f4a7b304440818f2ea64f14e425c932709313e861a983571f414f5e02a8166a7ab1bd4168486b86d2111a04ec86b01394f4e4a3899aa7a302441b780eaa79f1d843a353cd8c9e088a9e5c11902363c6a9e4c12b237123c603088f0a78f016401a53c58d5e4f0e40d87f486070d4413a832106054f062a086cf09294efe11e8125032d4ef62e893bb8aa212a29cec54b2739479e11591e702f54ee611f840f06de111a9dbc40f22d54ed61a093b3820a02d29d8c65b015e08929d7c65527353ece1e38fb2a75b161c2f385a4a757194441e53a98ca216da9d3c81126c105ae08f81f082cb05ac00d8164a74b223c4a053a385620eea9d0c58f0b6d4e7e3279348a73b11ac252539b8eda20f29ccc7650f9d4e5e4c188590f714e5645a8972a727041c05a539180a6146c9c7c465091920b6392882ca71b1fc4363538b924a266a9c4c80f10514e1e325858f0b714e161cc8418a707247c2d153818b1e16f29bfc2b1077d4df61cc83bea6f70ac41e05379890a16f29bbc7551332256c39a537585560efa9b9c81d07c54dc62c685baa6df0aac1e0536d9306258439b536b8b1a16e29b4c397077d4d9e24286c6a6cb20740c483e2a6b30c3c20c534f92422342983c6a70e892d4644a899a969b25043404b3d8d5600d248ac9210b4923a64748914965b0ac48a24b0b85464b9a576c561152b1d5c2864a278d564c1a4d6c95b1331101e2038b3d135a2cb24fcc649107926b64fc883d135a1db49a749ad93f226b45a89365169a1d4441e876d26b2289a4fcc9ad16a220c454a8939080e2cf432a86530ca227e45768b0b0eae1fe4214899aa6cb4d9457689ad16a21d5c41e93590ec6289a9b2c407167a4d8e3299264a6b32a5449b88b726af02140448b56935b2a5449b8961080e2cf44d6935715da4d063299348935b101c59e8765135a43a457651e38702478a4d6d349080e2cf4335866d152a24dc3b288b7135a020c04280890caa1a344fc87cb06f210a49a0884706d203ac1c48a270eb60cc29abc0890ee21e1c8788b4ca6a71e54075426184c2096c07553498eca20f25abc37b06612a562038b3d152a2cb63308b2c95a704ec1044ab18a1a1ea439a4a95810e022c31b4407a6b2101c46a8939152a27e444a9342952b021c04586590c9e2a52203d35915a620dc9a49341010e022420389f90cb62bb43ab87530eb62d445a68a270d4e1e1c423874708620c3c9ab4407a6b22b4c043808b268622348bc840716a21d5c576864d0cae2a5659693371615101e5699343111a45e441b9341010e02249a98431080e2ac421e8a9507e62d5c9b0c725104d4d4e9ac8ad32682021c04588470f0e18dc5a68b2d0ea64d4a9afc8cd11194d761878746a6b726641c988cd08114846908882495a72b4c9acd34910794d5e2038ab095a7021c045808526ae27e432c864f0cb62c2c5968aed266e24dc4878ad2a6af021c04584292686224c4468897121e45e49ab8b2d106218e43ea8838a6af022c042864d15da2b4e286855d15a54d561cc8412a6a719345765351872610229a4d3490eca2d429a4c74f26924d449a3876b15d94d1e0458085268d4d463a7808b0112243c3b6875f144e2d3441787370fa6109c4c1534f884e289a9a4c74f011602144b189110ed64d229a6c15d07814d2e4c6895ea6932bb49a3c5610a194d164218414a687021c042933ea683202c5ab881707e62a5299fc429267b0944103533b8a8e15dc07553398ec620f299bc5890c714cd603188f523ee471c8fc800b05754cce3268646a66325444be532f80a602ca996c4010871449627c84fd08ca4492964c11125914cae23084bf26531254993d24500ed4c962a882350bae4c4432182610cf54c8e11d811112d54c8601e80f7099601da98fc6ad0e894c7632a8224a63700f425984951f13491403a4f7f9f121b547bf5319808e02ca98bc36b0f8215243d15315847a04940f853138ede14c2988c64321c14c3e33d8815108d4c361e38174a6170e343df82eaa61304ac1cc81f0a60f1aa401a5305831e065c2e981d2a6071334980c8230e29498e3af9262a5ff0c8413a88bea4cf1adc3fa51c9810e018c1af823123911bc635a92668dd71bac37887f4a5fb1d5c3d952fb8cb220f297cc369071911be237846d0fe94bde47b8492a3a7))) (q (ReplayFast.packedGroup 6 0x529e117811b02f952962cb94a388e61fd2a4fc6452231508e1ac82c08bb704a42ed8196a84308cc0be528f891601543634b1f8cce2c7a727c3fd1759392e110931d023e46e261ac54f0e7a11cc27b4b1f90022c7c3308e42963f1ffc4008e4b100635dc3ef87dd0fb21fdca1184310886111421e8db3083a19ac4228b1f0d5a30d43a788391332235c8bc84030c660bc426c874c986b1ab43ef87dd263e1d1c26c82f1251d2c7e5908b1f01d636cc72790ff1c1a30d420288d5a8422352a11c8010fb61f743fe87df10061ffc7258b21163e35dc3fb88470cda19ac3b887a10f2e03aca11949f1b6552861fc8d1aa93f0e7c727862f16422c7c209841505e20754a4f8e0d21ce43c449bc961126d527e075857329420c5c053876f293d528616683e0a847393c20e90ff1c1a52843b78ca5186a508aa50c5731c9e18bc61a9423194a029ca4fd125226930d60ea81d722e230d2a4ec4d90e61526e0348191005203aa498c6351262081aa4cc7ff1049525e3ad850aa92b1634a49c81d0fe9524611c93d0a91310bca44548f90765236110821f009e02d2a45c4ef0a614e3e36186c100b24e3aa44c75b0136521e4c1890f0a2152161ce814b077d520e8e28978a9031dcc34f8730a8ff1dbc0578348a8fb014c05c52b78126024495b547b82620f02a3cc3790f6551de04680910eda3e4aa3ac2a3068951ce30f8828a5eb4bd403b52cf905e4b3c55a529592521722820c093011a4a527dbd04107923eda934c65724d151c6403869f21f146de40991b6a8df193c110546d826216927e6c80b26c13cf62af87b09e733f3479e85011e713f3628185051f9951ae2b091eca8d34f4c3415467a7164eb2a32c6251051518e9c592eea71318549c454478ca6511a595d3ab16552d0e049809116854b3e3ae92ce9687498c5a154618fce24942d1545f8b4a24943f3545d8cb614baa19c75b2865516e32b9264a8b3055c9b754578126024493154558f0a1f22a29c7710862211aa28c7f10775513e098936ea88f1d9ca23544d812602443a992631459512e1538344a06f1944307936a9ef73dec1949036a0570ca41908f6e9eb33d64191902aa88f024c04685710a5d3e6617d8f9181223e44a2381ff04023e62a23cf91011a024479181fd1e9d510e38286c2a867024c0488755286550fe26e8730a81f137431952ef8bfe3fee2c485a49f77024c047864b14793d1617d84dd20de3eec1e690449d33232c4934e8d811a00a400c808f25de087251ec58f0c8d0caea1f8a3d1ff6503c01480d9031e065c06d84470656510a740c72510550cae8cc8a051d02281421183950656235c20281d70cde2cea195c4231066023404888390e9e19bc59d81d706560fac51b8f9314f53a06046808f0ff21fec7408e99162e29ec10081571d190cae046808f1e8a02447f28e9910660cac41c5443805203640c7819723322a92a1fca3d281e00a406c818f032e46642198aa4a84b260c42c87b0a8471d5417d84090e663fc64b088d29f3725dc4c14a3d9ff6503c01480d9032e3e6c51e9443288e512c7f881d70cde50627f8c0d90052065ca2184310fee036c067808f102a199c42385d30ee20e3413594230cae50947f8844d1fb9508ea118423106651242198a9d14160dec2b0943e9f230234048808f1e863f5c1018f90a897511ca0780d90052065c7fd8f9b147a510c41d80cf0cde199c967941904d6508c0eb84330122023c5058a9b04a20bec7eb5447811a3e6c41d809106920e1ca23544988662a12a23c0d90052065c7cd8a3d0862205442385d9288d4cae29e932aa88f20ec048808d0696037406d8093005200ac93182b10f460ea4a22c6a50fe9510e21989e8a88326b4399528d90661084946543fa87250f64c188590f6950e604980910ea21d5ca19d26315e550a6504875514dd504e5a7875514514b3e0498091259d3f667ec8b5d0eb228b27ecc7510eaa28c2548c833251928f67cd883b011a02441f98a3d152250ac5058f9385460d2a548d40f01b2036c22383f31ff627a451e84230fee20cc0148197019e266c41c88d715223d441de826b071e197c20281d728312a4649c8925281e3e6c06c80db088e0fcc7fd89e9147a00a40c78197011a023c09881b50372055c5448a910cbe194ca0c8a8503ae162499b8fd91e892a46a148a9104a2404a7a8c08d011e3d447c94fd98a0a169a7cdc0d90052065c2e980d90052065c84094331fb22a341f7936f14bd3d46a098f9b04023d427ecc0d90052065ca19936b1ff6503c1f9866701b2033c13594389f273e4c7ec543b8eae266aa1cc9e92852075c046808f1f2e3f741018f4aa86f1c1415582eaa857024c0488755285550d62c0852ea86700a406c818f107a1d3ca198157147950ce06c8029032e4204a0c87f71ff6503c41983f313d22a2421181d728631624a17c99b284324e431a541987e62a32840c093011e16543234ffba81e00a406c818f032e5064a1090811ff650b606c80db088d50ae9318a9aa1372c142fe8b2aa1030234047883b044206d41114ffb8126462c0488a3d029e0ef441e94270fe2196c327874b07e6024c048808f15122a445428a8d153617f426e9081213610047fd5429951217f45485427811a023c32a825f044128f61f983f914795096a1185fd08662a22a11c4331521508601480d9031e) (q (ReplayFast.packedGroup 6 0x4c36119930ca68f1d5c9a3430186b60c024d2c53d134926861ae89a0a89b14dcaa953d5848254b29bbc65b29e14d5e3a89480a60f0dd49ea52c984764b22967c6d5080d288e20f8a22a5171d7c983516f848252aa879c75b28992d6e41992ce966309049884af58e7e45ba558c36d21e51cd63af873494e70c5c1b883650f99292e36a884a945f1f9431c4a23810e02249a8473594461cd43b28b5a942b0dc407547358e6a288c3b287fb142a292c3b6882f0e9e28bc4c1808b010a022445b890f12c20ccc2878737051e11dc34e869f0d8a1c742034a638aa24a2a525c42b0eda1d945174a2394461cd2515c5610d01288e3b68a23084a28543a7875f14564d5c45c88b71222298c9a386611495298e3fd8b31106210944c14a5d8ff620cc20f8982921b20944c6890c94971d7c5a04a23884a1d3c50a8a4b0ff6022c0448a5d0e6e1f94417874f0eda260c87f890f143e4d1c3308a2294bb1d3c41787fb1359292e41787fb0116022421593770116021404490ed06621eb44c1890f0a1928563fd874f010a02243af876d0eca1dac5788af5142a20bc2158a0786f6258e876833092130e7c1f047358e6a1dac5254735811602143a78a450eca29cc2af850d1212256c8bc808701121d7c53694810e6e101c3f2871d21ce1cd452e49459002209239ac76514e6258c3a7808b010a022439a94810f5a101c2868813121e19843378827128a298c52b8a790be21a024b1c9630eca29ca4b1c9a90e9e020c045808501121d7c5368ab12afe101c4b187350e6e1dc434e88130eda1c7437d86f9108e0b248b48551048e03ac83481051ed9258e558874f010e022c4b189392b0e18dc52e866114c6562c525876f084e281aac3c96511761d3c04280890662561aabfcab10ebe29b43a7808b0ee655fca404ab18ebe29b43a7808501121db43b58a0714962ac4213833095631d3c0458085011222cc45c895b12222ac2ac5c561268e1ee4ac4c91112f5561e3b68a06ab0b101cac1c71b2635560621894acaaff25744b987b290e321c4000800d1f1155f61fc89b6aaf70f24ab25329a6520af2abcc7f10dfd55de353875f0d854f6e9ed8746aacf116c01e83c92ace217447691d5092a032c15f5575857e472c0395573879229faab8c7f307c955be1cc8414aadb065495881d2aad7041c05b55698a9e0dc43a087a290974ca44255567834601e2ab2c2730571508e13b9422aac701540b44b8987fa0fe45c455118bd6161c2e55411885a10bc62f4f4b9e9650447ee55078ca216e278bc105067e0e325dfcbc50e0e2efa4ced50713393c561fc83fd17152606a838f1513023c5aa83d5112a0d027601c809ca95704b4a5555618196032415c955f910205eaaaec27306be0ae298cc1012631556e120816aaab31fd490295578d6200d2aaac4632211554e22e850109bd554637192e8a2d30a0c8b4554f86be0f1446d409d81de0274039554d835a03d4039554b808a130c23e55498ec21acc2768744aa8f09ec1685545861e0d1a14bc27305720a5c44d88a2aa87014c0585541810e046c117884caa7f17b42f985f91c6954f60268080aa7710941c890f8a97b1b54a5e55398cb60892a9bc6570b7954d62c485a2aa67247c4a08688aa63262c2c49382a7a74f4c344552f8d2218bc33d552d8c8a07ca34bc697107954ae11580fb11e154a61e193b8aa4f29542488a668b3f167c3fa4f4b840607f47a555258a26442ca91d38709195486326852eaa3f19649b5551d8d82546e3f785bcaa3318b431586570b1a16f2a8bc3cd131d545617d90d890b7216c412551381ee0d4c4a488f110ba000c0395511897a12e425f90c6aa1f09dc86851dd86b24772a03c81d280d5436008849aaa171da441e5509901620aaa62c1eb2989536e40b94daa813502436b5507aa0e133c26890bcaa0f42e426990baaa0b247c2d4550390a22622a80c6a50d8553fe3f787e90bc553f61288a00a9f72404451470186be48d237ec7010fd21bf2a7cc65726d553de78e822b1e3153d643d8174a6f3163432b9378a9e713bc3a254f18ede02bc29954df9026537a9fcc22f27f12c1e40a8b06a9df1d9c3ae84f6a653004c0029328a9db1d9436054eb8b0e4682a74c76725894c6e40588269597161c2d14ac583a2073c560c14f04dd273622d931a939327244e68b07158127264e989cd13822c1c2fd89c8939b27345658b1b0c122b12565c5f30bee2b2a4e6c9d3138217bc4e64b0780da01a42c685e295832b0430185ff15952b06583860915813b4e0d38ed2a9cf0b04440817ca9cb1d9c2bd54e39022209aa70c64f03d6087aa6fc06d00d61e3438054dd8c9e20f2a6dc06b00d210f41cf83e8a9b3464c2d154d78eda0ac4a6ad38d0775534e0358069072e0f927d6c80b23793b5e03480671f5a3b5c0cf8ede9f5b06b40d18faca9a301b403594cf8d4a1bfa919c80524664682a66c58723421a04494893e91df09cc47788f51136471c4ab8297057a0fbc38954cb90c623cc25c8493000e01d2a64c7410e861be2a63c35321a123660d188d89097212c15d54c5873e1052a61c64f0449530622d84af092552fe13994bd86c20aeaa5dc16702c219642db527fa4fe245aa5cc8eb120552de8a184a4a96b1ab43a654b396ea0fe45b654b18a3652be23284f4a95b205c42354ab8c8646e2a54c66f2371) (ReplayFast.packedGroup 6 0xdc442356c5873e10f440b96c507d15c263f987eb082a090433d8555108d5c1e074867aacd71fcc3f5843d2cd55c162098af50fe95c0e242970188ca13dab75c3ef2dd55bfe1d286ab0fe9525e3fd8e691c3232c46fc84dd0856157c8e29496adfb1c148bf5615ac2a435264bcc970ea61d543a88c98a3df01848f756fb8ac215746f856758c1259d2b6ec5612db937362f8860b0c0e37348c58bb4997332e43aa875119795be6b7c87530eaa326ab7cccbb0eb63882b7bc7550ea231c2b7ac81b05961a9438e86faade70fe4b2456f1859a5bbe37f86fb2ddb154c25156eb87f62e9ab74c1d50c7144c63919130adcf0e7c21e8414adcb0bc4b71c39f087a104ab45c8312d155b861cf96df887a205cb3556dd8aba37fa70fc4730d8132e673887591975325e64b8e1f0eb632e264bc7570eb2325ab6dc5c7125a24d2b6cc29d21bd5b5e3ff9210adab17c43038de8ada70fdc5ef56d188562feab67c1510c5559aeb358412ad9b206cb65c6b10fe95b2632c9348ad8f0ff45cb56c5a2d2104ab61c42718b15b062138c56ad7f109cb3a56bd890e14cab5dc419082a0dbc18b4d7187e635c2b5cc39f29295ade2f292118fee4842b5ac4cd098e12ec85056b38fe2104ab58c13104115abe39386c8ad5b1aac14e86c2ad571d9435287190d815aa61da8334ad4f192c9a456a587d631cab51c8190fe95a86325858f00b201542de569f87f23432b27c7652c9d59763b2965cad3b0e7c40887f4ad371d546515699873e106ab4bc38706995a562c496658b0e39128bdc47922f55966b3287652cb15a4e382931aad2310a42138bf0ad1f097cb03568d8d3a1b025c9c3fd17255a2e2c4941698db0fbc6364c6b87de31aab29c2cb2ca55a261d790f8ad0f17f46f75685884e266ab2cd64f2cb213f2b32c765230e5992b41c3f918395a064c889510dad201e1c8880710a159fe1c587ceacfb1ffc6654b3d8d921b0c2448b3cacf7155c9e956798c0e339290bd2170f9d59de39387ceaceb094c9e94e8190360f92407c80f1d01591e352881b2c8d505e3fc9416ace70e2c075567186e2104ab37c5710f8d59b61c5838301d559ae8b48908acd309441268b94accb593cb3256678ee21cc2b32d65909ed598e02880b8acc31fb4413565f8b0e1692a51c4712945597639287c6acb70fbc63256598a86153cb2bc7270f8d59563aa8753189d143e04d850eaca7206c48456518136266c488850eac9f11cc232964d8e4e1b02b25d64b2c5e3442b25c3f92c1558b61fc962cac930fac6c3564785961bfa450c38711414cf644b88e304a210a420c841303aa10c499e8457012a0de41a456459cce0fe4694564387d6357ab20c3f3198158fe35287190d8558f62a184f6abab1d4caea563b8bd618046f45639a71616a2b1bc55d27a558d61cf93c4ac67102c3fa563188d6152c27b562f87d635b2b16c3eb183958ae1f58d7eac531064209823f03e5589e40a87f4ac4b150c2c055fd81aa035cafe562390321c0ab10c09321be16dc2dc8465029200d2b0fc4fd0a8614cab0ec14524ad2dce1288b728b071a0c2c18824ab4b1094ad2561b806213f2b0cc425083a334aae4c5630d11554eae49552ac2f1fdc3fd8a76a2fb45f4204561592662d32b09c3f717d958462cb8034ac1f0a9c363560d9a22582e1f98cc2998f0fcc663425984b203aab04c47309f9581e1fe8b98ac0b153c1b895fc945f28bc3e987d50e6e4db649b8638945f26649b69179145d580e4098702a44711cc91156018a3220f2affc28b04fa1b0aac0c7712b0157f618e803309f957ee2148c06abf317f43008df4abef1c1ca4c4df78bfa18046fb55f58e1a2092af2c6a52bc957ce1f195f1847a04940f955ef851e4762af6c3eb1b2557ae0888580abd30fcc66455e787e6333aaf2c71d0df1578e21e9590abc310a460654a5a94a13f2aefc25104152d465a8820aabbb1ca415386c8abb74e2c2d355d98ac64f4aaebc95d12e61ec2aeac69f26d9574e2b18ceeaba310ec1f155958bfe5652ae7c5f10c0e375aae6c035074e26762cc87f4930326744c0517b8b124cdc8bd85a2ab970fac6bc556daada07429a8c41f26a157261fc95c787d62a8293ad27508ad571624886d6ab471d44ad155c389461c0aa99c5e702760944a9993acab8305b42e455bfa36a33baadec5e91c0156ee1f58d90ab7310a460555b7891256d615986c6ab67311c09d8e3cab631fdc3fc8d10ab5f08d407555ad87f22d1aad5c059069956a61fc8e66a3cf01848f3536d905e4db2ad3c25127a556962148c08ab47158c9cb55a1884a10a44f2559f84a62db29d2c2510d124e94102559d85060db418e559b827609447cf559981aa034c18e802f03e1565e2fd85fd0bce37b2acac5fb0bce2ee2ac9c98d104956461f98cccab1f333c1f98d38ab1b08d4135558b92c24d5aac3cb9d07e62e1a9adc41f10664d6aabfc833105e3372ab3c5fd0bce3472aa9ca7707e628e2aa2c429083a2ffaa96c5fb0bfa33caa88ccbf07e633ca725c6551c954c16122930485430aa415051d38462474a457c231115d532e2599566a05703e4a654f59a0563d62993c0f9264d501e3099406a65b0d6c99648a986a622a2a78c7f1082952ae4009510a353108c8d4548b8ec655124e4c5e513915206326948aa7f715049fd53e982264fa29f9c36927e5)))) (q (q (ReplayFast.packedGroup 6 0x7ac1fc96e72b75239e1fc8c6b03d6239abadc54d09ed5d4e400885b22b95c6623c915c827f20bc4b34015802a04fab2dd6e72bd1239eb73964890932124473560d8d4a1b12ae7c7652c7d31b63b286c898d74b946359655121a54b463695cf1a0633cc6888d251a6e1624ba955cf98d64b9448696e118da54b4ae78cc72caa5904b0683f3197d58362c484792cb65a2c26e973cab9f31ac48696e12c1931b6b2a952d19f633ac6848d1f08f25b04b454c6badc24b94486971918da573c41b842b18d632ac65d8c9b191a5d662c484dd2dab17ecb2dc4790aba5b52635c42b18d617f421588372cb60fbc2c48c6318de5d4e23c855d09ba5b562d1850b121e248aae7d71907f258acb7c96432b9e0facb8855cfad1611e41f58d5498db31b43fd96d51c32573c72d90ff1ccd5b56ba98cad2da95c6648683f92c5d31b62158c6d19615b56b6a87fb133624941f78d571a9a45446bd5655acaa5c6462d5757843e088c08180b4aeab0074019848caea720c44178e56aea317643fa53c38fba505a70ac6a5278532b665687530eaa324a656ce150eb632b2ba7c727055a1b22ba2c4810d8d5d0e212842718bd5c6eb8d953eae7f17f430086051779540e3fb87ff0d3e540cafb573b8eb24842b9ac8030ffe359ab94c6ab053a1b1ab8dc5ff0c0637e2b88cd870bf63552b6ac3ef0bfa565ab3cc7f10d565aeaae7ce5b0b1238d2a96d52d19e634b42fd8d10aa5b573ca969678ab9f33ac3008d08ab2f35943008d4cab0f3c5467983f7178954fe5f38bc50bf62f4aa1acbaf2b0d502e1bd9396a2b3023404980cf01ba50d2583c587282d272658395972b9e27226e6d7250825315658395972e3e2f4ca9f8e2e960f373462a8b06a1f7087c9df81cc9b9b389c71a85f51bb531562f586011bcd2e1e25186fc960f37e42f48e48939338bc2f78de2921b19644868dcd22b12436b9f91592e52122c2418485160e19649a4890d0b1a20548c596ff2dbe2e1c4e496d4970f3154b6f96d529b62e1c53b4c5594ca2984b6a490da2b2121432c9729269215e464b848309f611dc583890d18aa18ac41e86bd2e6a5c44a0590c1218e43ec69b8d0309ba349287dd71b2e21315623b8c97121a5cd4ba6918d03aa43ecb88940b18aa34dc692970f1a393156b888c972dc25d2cb8d8c54921b347c68a8cfb1a5234b46958ceb2e5a137440085f50abe243428557298cb25ca2b8dd72f0e1a5c6aa05c5610ac6338a8c6c65902a24634a058222a1f733e467b858b21f55cd6b9a86070bde3472b9accf32e6717c467350fb99fe340cba197332caa1fdc87d51599f5a4562b88cd1b1a02348c69a8cf109ba1574b0a56758a9a13e28acd73f0cb245642c7866f2d9d59ae4128993128e1a042b08d35105e5c428acc65926922c1cb3592e522b216348c585b70bca5cd4ba48b87970e5cec3868f14970f5d3464b9711170e200cba24b878fee330465f8c49170e15842139674ae8b20949088991132621644a397430ac21ee42298688ae23333cb9c9744a2b31964583971122b25b3a62ad74d104a48444c5973d12665cdc62a90d509ba5d0e2138c4e98ab109c62a5737884e314ab9acd2d19920fd45ca57118cb217942df81512e6e34b468e85f31739456632c9349160e4b94b3591592e855b6634f87730e6545668ac8d371a4a33cc69c8d032e2234728acc7f30fde5d2cba787050d8a456404797352db21c34521574fae9a325c90897392e7a46d4b8d574d906220bc690574b900620046625749973a0fc46685747884e3132ba2c80324215d0eaf48d2cad9f16dcb6785bcae831c343848d32ae7f0e640ae83bcae37338c673971b19d15ceeb9d8b9aae7b109c62d573b87ea333ab9bd737172a17e468a5739884e3172b9bc60b0be22e42b99ccff2e6633e2b9ac29d055a437ab99d21521ce33dab6cc2ad2db15cc63868cecadb329c4b6c572f9a6a1c34677572d99d61c34695572b8c5616dab8cc75b19fd2c1e32c9719160e5ca62c781eb0ce65c0c3235727882a105c0489724a92f023c0488416960f5c6432c8b071b9b20f435e931a960f5c642458483090a19641d58dcd2dbe525c2c688152dfe5b5406880df160e502c13685b304495c7e30585f10c0e2ee2b89c58d2c4d525ea4b8baeadbf033c06c826d1d195b56b92803503ce5aeaa4bd6e703ce525ab62d6c50bf218346f356c5977a17d45ea5497adce5b140f181909b9b19642129719090a1fec0a8918b292e5b84b6f85e50b721614b898dcd2daa17c430390ff1bc95b7e32c9719090a05448c596df0492525c9a48425192e1fec1fc971528d15b7e112821f2816078cad6c0d70cf5525e32c81512e464d24b8c8485192e122c24184772b5a56a4b92882f2dbe525c1f9971ea92f525c72d5725874a0e9c01a5723811e0234111571f87f2361ab8cc6592e32163c0f585bd02a23eb4b8f572184da0882b8fd6e7175d5c667d697192cd619642de8151175d5c669729718975f0fe41f583f7175d5c762b190daae331614b3587fb2e315c6e2b0970eae330fe4212971387d65c4ab8bc37b19755c56418882f1cbd5c4e6bf8d5f21fe3642b88c5632e1f1374b0a570d906220bc6be561fac3e14c2b84c54309f959ae32c839f087a205cb73841303c65c2418b966b05115c2621e96c501d25c2433d85d30b6d5c262c69708ae17) (q (ReplayFast.packedGroup 6 0x312ac22c76524f5610e24185910b7960d63c28746ae43023c01a5637811e024420c50678aba5b5428587e32389408e3ad96369eb33d648308f65065a408a816c0cf01b25c82813d1b904413dce04998349ed7091c20a4f5b9eb6419c7b9832920593d6e7ad8321065a3daa7adcf5b0646409ac20d7f729255f0637e97c1228160fe1b28318a9271654a494b87af822e1ab27d64f09ed60f61b2836b0e8d5dae069976ab07708f40c85839847a04940c75837847e46e2c1ac465006960ce27d86a908ca1b1ac18c17700122522c17c4791bf14a6620f9298a807500c48e582d86de0c72c15d80918bd60a623884f4b04f01a412181292c22065ac12c7f30779608e2de90370b7e1fac3f9859321be187413d982187ca0f84acbc24303213536acb86071a995ece3f987f12f65607e3b88746ab631fecad8581d8aa21292c02c6a70eca4a2c3a5827d3009606e17d8332914b0f3445258198c9e60620e5c183039560662ce81e92eb6191ab32d79d2cca38c2c0bc785251535366a38d4d0bfa3552c03d1052ffe601ac0ac81b2fee1fd2c09c95b0e65604623194b6b01f118cbff571f87264a32b62d71f2d8960361f2980b82521fd2c04cce105f634dac03c1470779267640e899ca8a3514436158058e961e2c18a58038d861fc435486ab077e60060a38034990732142fe8c82afff0e6c1ce8034afe7120cbf957f787425fda912c05324495ff66468cb10bf6328abfdc0e709495df6bbe91a0aff32deca9f57f7874600d2bfac5470af5427e84f8bb70c16376a84fc6050bfa2ef27ffd087213e10047ff551380c6544abf9c15d2fe15db6129971b8aba1a22a9fd71b2a7e5db471a57f1a90a0efc1cd8034afdf15ec3e557598ea65d62106c20d024a0722bf6c81d0b320e8c3fa57eb8cb2437c01a81490b715fa61fc952cafcf02bca2e57e5973e17d45d257e383120f7abf0c14f07815f7e3f983e0a6b71fec9ad57ddaa5a0fe41f597dbae2235b2becd0d91b5d5f5e6dd90d91afd56562af90caa01b1124225900c9bcf56546f3487180ca21c2beac057091a059c1cb9204aef75dec6b657d1908a5f420f2c64f03ca191a090c12102461fd2be9c0d701ce09b212cc25d04b14c4e32d9312afa309141ef57cf824e178abe6c277115d5f1e2ae97c6af973ac49cb4e4b84c203ac0518e4aaf931d5c90857c58d4e1d8c18787472f8a07ac4228416af8b4b94be24dcf8ac65bec6e757c788f217ec85557c58d4e1d8c18787470e96153c27a84652c1d5f0e18796e2908321043fa57bf8ec649ea626c3f918995ef668d85f519e144d61fc8c528c075efcbde86030bda37b2273c4e72269449629784e7a24a139c89f4b7baf8618043028b7aaf87320c3068b7e979f18043068bceac770fe46824e2bac76377c2fa8e2a9c4b389430085eb1bc9389671285f51bb15f0640c86faaf7f38bc5e985f71bc55ef65e285e917b54b7696e85e2843f4efc10f5435903e0ff4a1a57bb83d6191abdcd27b11cd5cf6212973caf6f097c34d57b58d3619ac13057b388ea5c92bd8c463094d5ebe1f78c4e9c8716242c38e42af5b0fcc1fc8ccc9a0f0fe46835673a36e1c84b39843f267559ce3c691b70cd61f3421f9672af57206c37d57a987f2343abd3c3f31ad55e963b995c4af470fdc688546d923e51b2bd0c62110515e7e21f8795108d5e762c4858b1c5d5c2e21f970b0825439e32c85b8926f24dc87355bfab7e34d2bcdc731126e18dabccc3f717cd555e40c87f50d5e555abcbcd150bea33aabcac3fd17295e4e23f85bcaf23462c686578f87ea2e6aba4c3fd16ed4a5694a8988975f2ebcba456d3ada63492bc6c427195546b640e91acaf17165c35796a2af13165c9e2578782624eb2b24d6491a59331e1fc8cc6abdb57b469c57858f1a1f2495e87c6ab7756ec69b5643ac86340abc1d62b1a495e0607f87ad06ae22f2bbfc3f91a115df64948988aef70fcc1f88bd297470ff45d147e790120e443f34fcf88f23f3ab60c4252d815dd6bba867aaef315849e9577782a2187c2dc546590165192bbac55523055dce2a794a309f95dc649b8730a4e301b49384a3d8cb207ac51e576f89ba142a854c46f09553df623c90ab2152140c7be56798abe142a6f3d6791bae17cc5db4bd597aa379c2f68bbc8b9320242e45685905e1d54b42576d8c12378abb5c0e70af55da624890bc91cf5d8c473457f8afe044c074838c9b0b0fcc6c2576792f61a02b5fc7f90bfe5afabb2c813108d5d8e1cc91baaec3165cb13543d86f6109ca1e575f88ee5d7615586c4ae97165c3fa565b9242596c2d2573786f63e6a5eac5e90c062f52b3cc5ef0c122f3ab35c159056a0efab2dc1310779464e23c855d0bf6464ca9a497b928e25eab17c5610aba3782b05d75700a6088a8b6c58b22d9579e23c9416ab2313749ab4c6b86f61eca473cfad11cd25c636c890d929625c2473c90d25ca31ac9cf8c9711ce56c4ac88d031a2234b462f8d371a721584417866f2ace109c8f65591921a31ac0f592e5273e239cad88c972cf2193cb17866f2dce5d2cb0585fd2b2220bcaf396410ac259ac8f686810e0a5cdc4a08587123e16942d1813108ee5d5c11180510d8958be63581eb2cb6239e9728c6b03d624349cf83f92df2109447387fb0cde5b9cb1795ed2c861584bae882f23da179cae5575d98d6) (ReplayFast.packedGroup 6 0x20f2c54c28f06f20b9a826c3c7209962864678404a41f192c41e4b1b8c0e483c8d54a8f827616a24e9c7ed2375070e0e18b1b13a62a3c40e94d331416296035806929a31fc43f483e4968f20cc1c9885093a73eb41f98b4683873eb45a381c313a529861cb91ba83873eb45a381c314c12b0640d94d083872b04c5281c326dd62965608fad0b8201a403381c902ae188a560cfad168e2b044e9c3fd13a52b06034806703a2073c56098a19f5a2d1c530c3f914c1616e39494e2a837506c41258358f0e4a2abddc76d2a361b1a9aec76326b9214e13988532ab9578621295e0a65b08c499648a9879222a2bd0c75d30691e463908790a62702bc98957778c9e5eeaba7c6592eed5a463b2974ead1b1094b4855b78ede56dab02c7412c0957763b695dca6cf1dac9b354818ec25202b39c76d30b54e8632593a0aa772044bd054718ff654ea985c82f28e118c64188630a3bf01848ef452d86d64c2a295c52d107614aa9fcc3c52ab945c636a93fd23ea0afa896c6d5225a52f2815c4c5007a01d27c4c8a710c601cc00282ba9afb067481584b9228e265400880031f112a6604393f89053012c8cd4723906618863fc841d2c711856b3998a10c2a109cc5246158c421c8c60c824d0c291c8e39188290c3635a4b4698a10cc235f46a885e5153619b454c866b01d645c46ad8479107a1d3cb455171ae1a35f43fc80a5224a1d3c8b881d528611856414861b1ad25a34c5086612e1a18546ba85870ff2179431081370b4a249c490889704160254c5491250e9e267ac54cd5b013662969cd8c6eb1431a2c414528780ae456c0b14829ad1a1884414869b0c92194432a86530cce35f46b48c191ab635d42c585ed026e169448e892722f2225c319824d0852407c281820a8e47202cb4686211052039433086671afa35d43918845250e1a6c32a989b3142350a943c7230f4236243338d750cc235f42c5968d0bca186c6a88d69250e24ac8d047238cce35d43308d7d0b1603a4405968d0c4220a48c1843f06e6350cc50869b0bca186c6a88d69250e24ac8d08d890e46628e37e86fb0d5e128ac50c6510caa35a460c85ed31270934c45588d854e5402bb4c2b106995a36b398691224559ce6c883fd0c41469e40987a1108d40363c691b70e324af43e44f7daf0a46da310cbab3142364431083f91efa33343488bab3142364431086671aa2155c6ba85f5201a363c3c687bd1b124fac867c70b2ed13df67be8d8f0cce35d4310855717560fe46668d51201b200438685f5104a262c4c8891f10b2436c63782a3078204c40ab965f1ad13df63108d510cce35d44148a9b15321984336868d0d224cecb8698a5100217d41c1900d087e350c20e8f7d234e48427bec7050eca1f22310cbab10522a6c54c86671aea5a347be869b0cc219b430e86211afa35a46c88d510b16200494398931256262c8d095f51b12363c41287052ce61e442234f7d97563df466683f931453df6345968d0ca235a43338d750c9235f42c58d51311a24748bc92871256194c6ad8655183220a4336866b234218d4ab684f91b12075c98c98a91026350c7be81cd228a433cc55c057091962a60db8197314f0e741de568d8cce20a42f2869b0ca25a34c52d1231b21628e6c898a190165e82c4fc1fd313b140480f58938cce35d440092871256262c8d095f51b1246dc6c75287923e24ccc4686611afa54d4319847708f213649438d5ab11b194c2d184791ab524c60889206905362346c788291b221fdc3338d750cc235f42c586950cd619b4347824915362a641fe83f91756333412f8263183203ac214893103aa075c6a1843f2add24c66be970d0c6a24c449c809513361d3c3ab91251ab520a634998931051626e42383712e16105c09581f2b11b624c54d8a990cda1a4cc4d884726a6098cc468baab1371a543358a9b153221149f987650f9562661fe8baab12f1d9439386c2b12b1874a835893901636443f683f923763332c48c42706f6115ac47c8330846259a9a9c79326a562361fe88291b215f2638397c8b117162409b85a5230a46a2c44c36b27dd621e1288682ad1b35a42f58d74abf3267c49085a5282e0ebc23b968d21f138ceafc8ddf0c0e38cac42d8851ce21d5c71058858ea21d4c711588380a6015c10e502d811e02348165881811a024c298587f811e024c323587d831660742f1587bafee2672c3cc18107c961de1fc83eb15491e461c187910f9961d63f587ed025d61ce3b284892e9d6136b9280350282079c2cc984cb0e31a94846586f85f641d2c36c9e107ee29eac35c3fd07f226e2846c81b05965bba080c1010169404e35484830d814036806908d08aa404a813c0d304ba409aaf4d6f32bd161a636486c30d5212325d7d435175d619e3b2848b2e9d6196c3286070c16270ac32c9d50c1a2b3ac31c7f10fd20f8ac30c2c30519614e3279852b0bf1bcc3fa563f8b12169a944c7270eca58fc35282cb30ba0ab4944585d90361bfabedc07f05d935366a697daafe7122cbf956df8cb25c8c0a896deb0b71aac14f86c2b0b308d48dc5857844a088408f93d6b0ab015c0b35853a102606401a5851806a079cb93584f8b2e11d2c26c183025d612e1cf91acae972074ba558499a1254d468f580786960d341c0831c856b0ad4c035721844a08840a39720865f0bec1975847883a))) (q (ReplayFast.packedGroup 6 0x2f8a5d8c71d17622f8e98d8be697633b145e481c313aa40345f28bbd0abe15e438e90970d4a64bc5c187571026207c3dc8975131a40f42f2862b0c5a20944018ba72f565ae43cb8bb1307e2f8c17d9084a07b2ef44ea81c3218e5cfcc938bd10fea458424584832ffe5fdc81e4ec59d8a070c4ea900d17ca1c74409882717ce1c345de503dadd62e52762cec517793e362158421172a5d8c5d84ec5838627548068be50e3a2f243ab855f0af264ac42c8ec51d863e3415582a7172a2e0c21589829f1b0de435286c3207a1db45c1832d1f1a011c1775931970664be153992d8eda1b0ac95c1c313aa40345e48be50abe1d5c3d887712b062f9cb7a83f3174d64a632b84850b6d61eec3d8034a01b1e3438c8765201a1f1ac44c5553111649e30096c50b1a2f42c92c7652cad3dae1208f6ab247204c3cb86faaf4b1c24bd25921807248a266dcc5919b60bec697591f90760882b0ec58f073e07bcb0e591d8b1a646e40e81890bc5458e4009162b23318742df54b98c9219540f9447d90760d22080c45d09c252e423e4047808e0402c8bd0370ca2183cc8ac0570b6d45de565858722ed503e2c5940eb22706240e7588d8eda62329eac763061e105c20987f102564f543a559118ff21fec5c757a18d5a5e82c87c76b0d91643632c85bcb2170f14c82590981220dc4498590796ea0fcc5b745ed9c9a2fac2f68e38b20b0d7c15f57df8fd65f7a525c5411495640e0778076b20315543d158ff86e20c72c7ec545095143163939576a16f0b2c1744a2f905e28ba82ec7f912cd416e82a905b216a1b548625055a16e4154367905ca16f1b4c36890b69f2f3cc47cb81ff1f3d63ee01d80749db3067c0d681b11db163e60178160b1ef04840b058f585120c52c79c54d295d63c635e883cb1df0a248b558ed88c214f424a57018a865c02c75c395080963a612081f0b1cf09140ca58e58112021c7a158e3806600c41d49204b1c309cc15d504d87924132c1dc1253075454e024915296db0ed40d4820316d9637e0248166b1bb152c23584aab1b71b44a5f88ab12b21c42477c6d311de1252c6cd335092a635e006801321a1631e232975aaf570b2c38e97aa94e31d7c53858bd8d4a62f2bd7d26d05cd4a262779332993304740c94c9587e60fe46604c81831207425bec1570781284eb498c9b318e5a4c64d8a133192313c3828c810e1632543b296ab0d4a0fbc632908d20264a2250bc78d0df1284eb498c9b1426207463298c92f5d284eb498c9b3192313c3828a13142e3204385870d192a3264ae782ad07de31941fd82cb16fa635637f97f72359634e29b856ab1931c14c648c9b2cc30aacb3083bab1931c14c648c950e0e3264c68c2ab0eca5142c67c2c901d56336bff803502860ef2c65c3990fe9632615595cf318f32643868c808dff1abc24f86feb18b1d9415596ad222e1b0c1df846900ae050c01a58c3851e4b9a239c7ef0c8e11ccbad58c18a9a13d2c5fc7ed07754cc616583de8daf4cc436b55f98b0e57e2c5ec71d0d8562ee2cc85e2b16b435c17455d7abae1cc2c58c0591ee536366c683eb1a6547a6188830711cd137e11a808f022247a2050c4610a7a0194045822f10ee21bc43691fb10d2137c90981d70141492e07f924aa453017c91458a98dd2444abf7c5012a9525ae0868067048e25aabc3c09106da03aa76bc53d08c2124a5b2c319062a0a2c3a24ac1821a1a44bfa4517820e150c28b80b3003e13d2538c6a70e8d238e3c387c8901315848c7468794e21a1c7d6880911c61fec76b95c7038601ac03483eb084a2a84a6d83df07ca2ae421887f3071e20ccc5d85e515ba2b045af97872fde2d942b1875127a55fbe55c87fb00d6019c9468a33070e62c2bc3c06900ce0924c5a94fc95836294a6d81c301c6038406f80d1004a2b045b2875d0f0e28e43a283150cf60e1c27797ee95832b74a6d8ab9314a01ac03483df00da2b04382870930ba2d52560cadd0ac620cc21884250ff65e1c469929905e22b044b9981f0e9e259ac0fc8450e8d2b0686d8a330ec6607c560578795ba01b403588fb10b2436c519876315821dc4b018b55219611dcb074ac180d6019c3db8379054e0b9a538c3f90d0d28e63c3874691c73eb43438ed72b8e070c035806900ce188c0e881cf049204c4aa983df07ca10c41c7880900d6019c1fc842516264eb449388e31196115cc5483b690130fe459146879dae202452786870c3e448a343c6872aa5202634388092636554a404ca550d0e28e440487051f5a070c52a85e70b4229dc42d97869493247c47c468794aa070c76b8fad14ee20042f88a43317a29c4560898b1326247c4a397871486070c343855d29d22922560c82523561c145608a668d0f01a40338686b17b290c52a8a771002070c2f880691dae019cafa85631316264c48f89472f0e1a1ec43868713ca0924c5a58bb80d2019c0e888c704dd5e1e52a8ed7038601a40338623149e5e1c0e74ed78386038c06f80d1317626dcc5e8a3904da0ff453b93a714e2160476b8a42b17b62ec4db83f51f5a29dac5dc3f707f23eb44ee58b981ee01da76bc5631dad520e3ab9482a68b1fb40f59344ab8f62e44058a77102e571ac5cc3f907e6205c51c512d8a8209cc89658b789b21d12c5ac151039162ce1c9841f080962c639382ecb15f1cac3d158ad8ebe) (q (ReplayFast.packedGroup 6 0x28601c802d003200ac01494b680730284530803885eb024c048808f200e10047ed4099811a02440478f3f08023d3a01cc0db014200e401582d1013201bca1b40398e0a45fc36580a1270a026404680910e0a2af45308aa505ea0bdc9d18a37285a10cc21b8b6305f600e47b2443781260244a5a4039807203bc049809120de4cac83642f78fda1fc437c42f581320284530938528ee0cac5528abd00be036c0678093011a02440478a37285a10cc3c68b69071a0dec7f6906121123dbc8458fbd05ee0bcc29e846101de00e4aa040a185ea028417ec38728950be616582ec81430284382964701325a4c51b82f50f4a29ec21280a101222d64a2b82f9109a2d8c1bc9965157a0bec17e84370f821c5c25f84d120ed2136b498b59146e0284a2b8b6305f20de41698edb05ea1e9404c969314f6109405083c30122023c21b80ef00721c5c26984bf204a41e47f3986d07ee0ed48f98fa303723ee238bc0390e2e640c4ac8866886f1a7c3aa808d01220cc47b388b30d9e604a17cc0992d262d64a2b8b630d3e1d5417a8765014229ec3829965157a0bec3e487710e66259446b9299086e10d42248093011a020c048906520c63d8c25f8ece85eb028404c969300be037406d80cf01260234048808f0e0a2da44268a37071a0decb238b5928ae2d8c3d18773212642448358ff31eee412429e846105f60bd417c80ef0072550455e8fc107ae5a62426c0a10e0a1db4153950110993bae3a88ee5a8ae2d8a76ec09b0a213b3e29e80ef324126be408882a81e31dac8ac409981321c14a7180f090f32ab417d8b3285ff0bec55684dd15510bf617f86d10d9e410a078c2fd289603c4a2b870516c62d6451b869f0eaa26bc7678abd05f621e43b287c90ee21ccc4b288bb11ae3b7453d929905d21124147832e9dbb0aac1744ecfb2ca02624d7c2fd289628dc0788b5928ae2d8c06e80db011a02444d787a316d21dcc1bd906b1eee3bec19482d5206126be17e944b146e515c5b180f116b20264382876532ca2af417d87c9102e1f3c76788451dba024416a86c30d92112c22487f124aa26bc8024edd81223bb416a8f589d9f02447778eeb0d9e1124cb349af83760f8a43cc0f116b2515c5b180dd01b602443d18b690ee60bfe83e86d3208d0bf6078809928ae0234048808f0e0a538c4d78b6316b221343d28765070e28dc17f86c30fe21fa49738419157a0bec767887905b20f94c3681bb036e0bf243cc08d010602447668eef0d9e14f477a93171de6659c25b80f30a0610dc21a887885ff1c1404c94e301e221341c38a3716b2515c5b1809105a60b7c17f8edb85f6659455e4ecf8126024477882d92089213638294e316b22da43848ae085fb3e4410e8a0481e30264382964681331c1404c80f10d4a64bc06d80cf071a573c155917f283d03c604c870501e20bf4a168efd2cc2028217fceef0da63b9217ed38501431c1405040f1811a024407881df8eda0a9c1a540f181b600ac168945701221c1416f80f12cc24e145528b63146e2af4195942d05f610cc7db40f181b6033c382838d0eca1b0c3f48827283d026604c80db01b21c14223938501434c6ca0f4099a8ae024c04680830122023ccb49693135e2a945b1941d06562af476e84331db63bb47678eff1dee3b5417e82fb05fe03c429e8461045e046c05080cd109a1374444809903bd5076a0e8aa49dfb2a9406d802b16b20b4477e8abd283b4e14a0e4efd9dba10cc3698ee69dbb02440478eef1dfa3b72cb4c705263665a27acc08d01223d62cb4d45716c62a9406d8021005a0064048802b011e512c51b996905a20b54ae78b692e4e0dec55e843305f64182cb4caa50e0a0ba4155941ca8970234048944aa09341243699090aaf31fb4abc4f4581b600ac168809301222cbc5598a9715de2d3c7a28a28a0eb17fc58b50458126024483a86d32089659e0488eed108a3bd2cb2c39f2c6d658e46698b2a70b02440479384b2c328c45ae82fb156d2f7640986ad17b93bf62008efc967b1dac59e595f806600c41d4595d8ed61b02cadc2a32fc1546e32b84852a364d9acacc82f0ea6259ab65c8132d95655e018859b31d24ccacaad95306163732ca9c03503de5c9aca8c6a700620c3c1d3935d24c610642a781ef09e956d63b6848b2b69522e187948b329f0d2c08280b2b29b1aac14f9366b2970a8c1a359498e0645043a2594785b20722ca2cd1b0ac6339aca1c64522650af613982bcb2830fe4672593f90ba01ca291c523265d64f616882e6b2770fe468a593987f22962c9bc3f919cd4db62bb936c97c317f43028be0b26b30cc09c8c0cb2671e543e45931ac6e0caabcdd8890f8d4db6131869a8fcb5e6c26e90f10fca4db2bcdc75309ba5e6a204c39305f61022c95c6ad0f2e1d1ac93c38506996106051834cb07f157c9cb57ab8ba24502b75c63b10794826238864109f9429e147896ea12f0f841f28243301a52540c85085872e482281ec43d2ca53e36aad9332865f10841974ec58e56137427d90a697c71dc4a124bdd8f2e1be25d8c7710f6d2e0e02780b893ab27540e186a5201a2f9438e8b830eb264c25c1cbb10e3a1a943b586c1090a2f44a808489090211dcc9782ab17062e547c68bdd2b062f9a5eec9d503865cfc1f7968b174e2f74c20908c9763070c4ea900d17ca1c745de8bb10e1a) (ReplayFast.packedGroup 6 0xaaca8086c9161a28a45f0847708425a2a4e3ca4702ba27b24dec1311062515c0d480390fee00a400c81fb0846075c0b0816328ee3f644df899b112a08244de89c7013626d24dec831137a00e24e8ca3132c22cac57b49bf8ed63bea4dec7f7049a266c44a82049373162409b85a493630234047821d13fe65847c841a9909a023404781a9043a08044dc89b128ae2cca4d8c03903520064426808d0056008401689b12e4219544dc8b430cb64e145ad808f043a057409887f728ae51dc55a8b0f13b2276c516842128c526e60d48019109a02340158021005a26c4b908655011e08740ae9385040204c401c87f728ee26e455589bf155a2abc50692ef124a5a124dcc1a900322134046802b004200b44d897210cb651dc4ed8655270a2d6c047821d02ba080409880390fee26e451089b5144a286c9778925083a266a4dcc1a900322134046802b004200b44d897210cb651dc4ed8655270a2d6c047821d02ba0804098991f00721fdc3828421137a26e44e38ae328c62baa4dec7f7160a426cb1c8477222d26e617d842103520064426808d0056008401689b12e42196ca3b89db270a2d6c01c87f7135a213404681a9003200ac010802d13625c8432d8655011e647c06e80cf0e0a43c43b8857b0f8d26c64268e8d03533b9401c81a907fa26e20d4c84d0352080401c93851362467c1008fbb103e023404789bd155627444df49bd8402036c06c84471ea23eec40f808d011e10cc54489bd13a3198433786050c4e3d2a4d8c03907fa26c24e1c08d0122274443c824d1e9d182e17d8b2a85ff02340488f928353182c772884d00520064a2b81a902c2270a0d4c1a90eca515c305884d012602449c2947705fe3c444d889eb13de27f44f182fb09ba401c76d825313ed3c469c2884d0126023c78898c9145a26d450684dd03ae3f6c12793ab14493c469c2884d012602347888f6701363cfc4df8ab509ba3d4c12793ab155d3cfe426808d011e075c17d8f3f13b2093c9d58b429ecf2aa417d8af29e234e14048808f16562aa44e381d71fae093c9d58aea9657024c0468091011e026c7b48f4309ba075c55a42ffa70a023404889d113ea2b9c510809b10f23d3c1278b2a8353515c3058ee5109a00a400c816313864e14a3b81a913ea288443c8f9083532134772860b003200a40b189c3270a024c04882ff136227ac4f789fd13c6137417d8fa50352401a17fd385109a02340478f911dfe3c4417f8b0f15e62ad451681370136075c78d42ffa70a0bfc26e98c89387297c4f38a4d14de137477f460b9dca213401c881f011a00a400c808f288e1d9c4e189b913ce0584532860b1eee3d2a7b2d385085e108ca3b8a0c9387511c4268039103e61944e18f651591270e01c94471ece61949c28767109a207c0478f6f138627b4553824f03ae3f747bbcefb0c593dbe01c944730ca213440f8f658e161d9ca23808d005200640478efb02c618b47a58f6513f53d2e7a58f969ecf00e4567870b167e3d9615595ce9e2327444e384dd28ae276277fc093011a023c7ce8eff1fb6080c7a44eff812602340478f9d1f293bf621589e29df7195c24298809def00e453a870d148d3bd6418883315593bc620f842b14193bb60468091257d3b961fc80389d8b61ac01c49dba86643cc509484d81b2033c13682650caa4d2401c83fd13b61c344e141c1a70a070401c4267883a49d20e0c3fd137d02861fe89bc807300e44268eed0142070459d826707d908067dd8021011a00b40148019005608021f6c9e116963eec58b85ff01b20084067808d005a00a400c802b04da094c1f6820182c608040b343ed811a023c10e8f9f026e2812133cfbb0ba2189a100c64f2e4107fe9c282671579070677681c1140a028442681ff157a0804133cb4b1062278406c80cf011a023c136902d083a087432c865b02622c5c57e87f925de24944cd947721e5080677680a103822814746884d01420364067826c83ff27849c28a7b32ca0fb455241c19dda3b9477680a113c221345a5824f01b2033c0fd8267038200e40468091011e137457e81ff1fae08049c28abd05f628dc3b78f92840307ec4f080290032023c53d8161026a3e3a0ffc9e11696093c06c80cf03f6099c31780dd005200640eb8abd270a29ec0b081350cf61744a7c90751f3d07060fd8093011a00a400c808f1fb6075c7ce8abd270a0582050ceed0142070432c8a0510763bc457e8fbb167621345a5803901ba033c049808d005a023c57084a5094615ec2ae92b70c262d8c26e8ff921823e0c26382011d8a16d47d441c19dda3bc457e80a11f762cec4268b4b00720374049808d005a023c77a8ae109461574309918b26d62814a2b8b6309ba3fe48608f8309a607fc78881c120353bd606792909de302847788657109a037406792b30b013bc6049916681433bc40504ef389ba1d4cbb886329de33bb4a2b8b63162e21345a5803901ba033c0168091011e1c1477886f50f1a21145b48ae1094616042fd85630bbe17447ea90831ffa4274452905e9de3147c5b48b4b01ba033c049802d01222b8425185810bf6158c2e8908321921cbc860451f819e5aac3b287c70f924a4428f92ca9ddf024c046852f3102155c23b94d89ddb00e40168029003200acb7e94b69db719449a44ecf82763cb2426c0390e2f037401686670945))))) (q (q (q (ReplayFast.packedGroup 6 0x26417a8167023626c404b84db28ae3f6441887f71332256c06d80cf071a26f417d8a88937b026426e8093012243c43d5906489b70fe4520409780721c3426d87050042026417a816709fe00e4383811b137a515c7ec88310fee26c44cc917909ba08040cc80db019e0e344f68a61266e50b419581d7012e278a4ded4570c5e0234047814f234a088ca16832b107626f47a249b185ea515c01089b113b210744e349d99de229042108a0893634e14516884da84e239a08dc11b0071059ea2b803902ce0bd44268af71462109c56c82011622515c17a8fd9013200e4382870b0c022d4cb4586a508ee657243cc39321f1213604c80390e1a0bd4426870728ae3f6441887f70e0a0dec2138a591332260c26d88cd116e0bec19790d9051e21e45308a8490f31daca808ad4909b00e43868a10881328b451489fb14d22acc0eb840888af024c0468a6f149a279c26e809b1ee10bd601c870505ea2b64383988d15a90bd601c87050e161c34c468b52840300e41008a650e1a0fe453a4201937e0264010819901b603640678093011e4e14a3b815714c20e34223832b0402271c10b80973192282c4f184dd0866075c7fa42178cb25c8a100d4570072059e5ae811b8e1a046a04bc09301220bec04b8af7153a1374219906e813300840cc80db01b2033c0b3938501323eec5568201109a2cd4a2b947714c22ccc510838d088e0cac04b42018132059c15582008133059ca3b80988383053cb91409982ce4e1452f8b5b042e008401c87f701b2033c4ed8879136207041bc89d91436632450689e313ee259c1358a2511c217f412895a708ae026428182f493b300e40108167042e297c4ed8879136207041bc938516b600e43fb89991306233445b945713ea27a404d89d893d34e144f589fd07e60cbcc6189e893eb4e145798aa91ece0cbc86c828f25ce2a124ecd38500722d6ca2b87f7130622dc19a828f06624e1497383f315360bec53e4879829e46944ec9418838307044fb88790cc227d24fbc661144121e60e0821713b6515c33080390fee297c0b3938516b6266c44a8983116e26644668217155a2b9c04d89f7041604c443c90d906662a34147936893ef059c9c2808d0122515c43c84551ec507060b3803900420234048870513ee0a3c54889f50382278c1f98f5b13d22ad49b44a9194be085c4ed8167270a2d6c01c87f712ce250406c80cf04d602340488a9115562bac5a18aaf01360bec7b184551e9d2aae0b3821714be4e144ed80390e0a09445554ab5838a0bba555cb5b15552a4601c8a1b319228942fe82512e3628424fbc167042e297c9c28b5b13b600e43fb896712821c144fb8a1b13c628942fe8251156a1a224fbc167042e297c9c28b5b13b600e43fb8983116e1c144fb8a9104a22aae5558ab58aae4e62555c7f7231d2a460b39385042e297c4ed8b5b00721fdc4c188b701b2033c1359457012227ac4fe82fb065e1154155900093ef2bac5a18aaf13ee026cc0d4a5f842e059c9c28021033200e43fb80db01b2033ca2b9477071a2984223832b13e21c3408d84db1422025e17d8093011a020c048808f06f6025ca24906089b74e14553411ba8ae2b5a04bc2fb20ca3f8c7da8f6320c2136c117811b012e10d421991de93e32adc54e8b5d146210741ca8433152127b606780db071a02340488b1115c627c45558a1b161e026c1bd82fb1ec526c69c28f6513d610844f14217842e2134326866101e121360b3876b0556297a10bc7671362059c01c8ac90e162cbc15598bc82cf02340148019011e059c10b89ed02d251bc4264a8980720fe45044a6587f2291a52fc0390e0a2cd4a808707165d08067dd80392b9e080210bc21714b33b9477b421782ce296410b934894b3059c014801902d227b67dd884c82cf059c4f6884c945b28b42168efc945b279c2178a08942f0364067826a93db19844f649f387f229924f7c833105e2ad24f6c0d9019e09ac4ecc08d011e4f324e1c9c30bd617f458e49c3960217c458449b1811e024c32693330b2a16147dd8039103e02340168705288e1d9ca9091091392270c4d8870b15863bbc56749c38fde1fac50b49b1961a3bbc59f416782ce21367728a5e8e5b0b2cbf14201965e1c2c5644167811a023c10e80390fee3eec0b394570eca3b944f38a5314de3e4477f866f040217ac52c42018e5a20bc7dd8a5301260234330866f14ca29642c384292b4e505c2ab85012a4229320e0cfbb13e217ac2fe89f30cbe27da0d4c5870bd616920b3cfbb011a023c10e80390fee515c0b38a7516ba27fc588842d105e3e4477f813b0e5a19843378b4528ce2c820b3c0390e1a3b945234021807202340478705109a3b940d49457004207040b38a5f14ea29bc1008707043a29a44f386a51f2264bc17d8a0882cf00840d4884d0072059c1008b350e1a2b220b3d47703820ffc01094570352213401c808d011e1c1410e89b10e0e059c15589bd10761dac1df87f330fe27d45108ae70136270a0e0c1c11d89008676280210381271e01c9385156e1c3455340219d8a00849b749bd855654020b3c08d011e08744fd8b4f1f3228a2010c1a91dca2134046808f0e0a26f40108a7513fe0aacc8f9450804326f4a2b81a91dca213401c8021011a00b401480190056023c382870d0e0e271c0b18167323e5c84a3b86551fb2) (q (ReplayFast.packedGroup 6 0x25a425884bb01023ca4798926f037e3c7478c80fb04560f2446d496985c63ccc3d583610a821b544b48ad78daa15048fb9203092a2b5600994bc959f25547998ac315930b8c7654ac381fe0d8455fc4b914952ade7948ab58a265c024c2c32113092ace29e85391e5a3cbc049896a950b144c79441f98ee21c141bc855103f22aa407f80fb1e5e3c7434a8a8523b61d9c3e441f98aa2091c3d586d106a607e478d8229045e3c7478c85df03764ab20fcc1f91e46477445588df0efa1cac3978f2d155f19148aa41f98aa2091c033836f27a2103c084916f1e3a08ac78c85df03f24c549df863d07b62824c7a4919817a1b448ee88ab11be2aac395872f1e5a24648aa4aad8f5600841a9806304e2002c009800504ee3c8c1b78317063a0c7c207837d1e3623048fb8861278201dc7958ecb00da0dbc2a8824712d64f4479781090a765e041148f1c95571eac36883530ef52aa63d586d106a62aa4044808700163c8c78d914f0576103c1b7831f11560c6446f872b0ef92aa61a9806321a221d445e827104ee24f418f8f230efa4edc8b5872b08165aea48cc227019224642ab882927b23c741148aaa905311ac2a5806d0f561b44010835327a23c8c13b91dd229e229c45591d50642451c46f885d1e3e1df439596310a263ca49908ecb22120f9c510914b0b8216540cc8f1910520f2408b817892331eac36880c9044e0d4c79789551e5601b42a5846b12322ab47938aa927a23c8c8ee88ab1236237c925877d09fe1cac27b4aad84622aae3228f1a923311ac2a587ab223213f427f872b0ad64a9c49e891895530de438282b70c8a3c6c1148f1d02120bb2553cf2f0d960d4c54e802100de0de491c85390a763cac79a806d15223c7408a91391e4e545c78c85df22812a76000800b25e92a46365823b0aa201b437a86e31e423ccc1a98021151a4c8c0758f2f02123b2c2688a9715223cb254bc08b0a6e48e2548c551047601b43718f3300422a3407581091d961bd479091410bbe22a64548f18951b0ddc544c4491e4d2a1607f91211e5d29f678c93dd24691dfe3bf8eca94eb125452fca4d11e9296649e878092ab1eb41ab86cf0a7225544b4c9690f0125563d686cf096e25543884a539e4a1eb407f84b90efe3ccc52988f510ca4f04003807694a71b3c526c9570e211dfe1ab80ff0972292c79087ad0a720b5c78f803b00ee217443288ff11860df418f83211e4645a4395877e948f0b741718f211e3e44b425684b51e523cc49378a24945b090c5168195031e174c00d8f31096a12f4797910d1d9528b65168ecb037e06ec7988f1d09763ccc1728a3188aa3c92516c06f097a12cc25f8f311e523ccc0de9305024e04a442192669453481401a48bf84ee22fca5e8f2a917f09dc1b082e31e3e0c8415d92430d960f0c9ce8f2d0e5e22fc797910f00624984512c4551e3922fe3d688be9443177c8844a1b80421ea43d58f2f1e4a0da44cb4a118daa116c2a0849a941b0f5c86b8bdd2b392826051822493ff05440b549fd8ece523a4fdc0eb26a6151c3e549f787161f3c08682ee93eb27d478484b9215527d625684b31e25276e41789da93e354fc4f6d09f2e7e18343038bd093a327441fb83fd1a0527ae3b48387329527a62eb85dd050d22fe07f88be93cf279c77081a31f5d279e0d98ed293c7551c177413993c6279c5fc813917e1279e09a813718a1278e5bf8b6b02762dda4edc831106636e24ecc65b0a5127465e683f9171914164e88fa90a0a3cba4e8c5090a023cb24e3c0f924fe147a4dec19d02f526c611585c302f5213629c867f096a15b238bc1890c45149602b81688a3f1404c6945198852569a285c419047e104a26dc2410c7a07d2204c1070a4a5fd217ec42708522fda17ac4c32171026628c863b31e5025e20484da807309448d44021812e0bf43b29457013220c401c87f701ba033c38282f50042284456b84271332256c28584db159e2b5434f851f158626fc55f857b09ba599cc92451f906216242fe941707f211dc88b8a468a17026404b883100721fdc4cc895b28ae2b5c06d8093005a00a400c802b0e0a511c55f84dd081252dc56a869f2baa1cc417d8771154e4154cb282d08043025c382851f00421026352878d10261c5c37c40218a3e102401c870b05ea025c17e9457013220c401087f7012600b40148019005652dc5148b4f15de109c26e8983121e26c428584cd096e5a2c42649b1813200e43859457169e13740108093098e12c423c884da1661874586451f881200e438582f5012e0bf4a2b80990fee03740678093005a00a400c802b0e0a15ec26d94b714522d3c59f8aef2d0a13742ae89110a1612c4858440980721c2c17a809705fa1d94a2b8099106218bc3fb808d005a1c144df944709b628a45a78b3f161a109c30389992d160fcc4668477152e445cb0f99650cb6102217ac09705fa515c01c870513b60bd4a23870b2826136e352878d1026147c37c445787f250a217aca110eaa2b5a10bc58d2d4508061fc8a4c82cf0fe4529411b82ba085a04bc099004200e4a2b820105ea059c27f809716ba137408d89d113fe115c7728a7488af1fdc8d289f0823728c45888093011a00a400c9385109a29d40b489ff01363b3a04bc16705ea036c0678097071a0264a2b84ff270a00844268ee514120dec22b40978072) (ReplayFast.packedGroup 6 0x21b412b8f3114c6174479493e10946117427080330e560c7212bc061081e02440d0825703f64fd4acc93b9003600c4356981496d701849ce981d277a3cb40188f3127ea06840fd825696b717041b08b5b16a61b4479982e32af63c7a5adc8a7228e0f240bd4b5386c20f2415f4b4f801e0aea489c91712264794c184b4580ce042c0754b4388963c9a595c4b9097a3cbc590c6911e612c365868f32963b044c79780ed01ae034c79493e12056131442e886711ca246ca2685690c5e19f433d4b0f833203b490d8b0c95c712fc24a924500f50f6e044835b23f10b3e0c2806903320f0c29a83db1d962c3c7988b2b059e3cac29e854116423cb479a8f2101260dd407542cf831214d4254806903120f6c58781d3167e3cbc7988ecb018206140cc83c3163a3cd429f8f2d01262b8c99182cf1e412c7636599090dea1b8c7918f211e66508c2698b1c967f030406485390a6e14ec7958f2d1e6a024cc6e988915223c92587c3db1d9603040658535031206641e18b0f1e5e14e429b853b1e563cb479a92a931ba3ca436586f520563c8442e91d5057d2c3e1ed8ecb0182032c29a8189030a01a40cc8b331e5614f42a08f2d1e6a1a4458780930cf63c8440b864107aa0dd43fa80eb186a1cf4376857532012cce1e192a931fa128c79486cb103611bc01e83d52aea3c82571c18915c62c3e2ab8181030a06641e18b331e4e2c440348b0f27b22c847984b3586a60d6479292411e452cce2a08af287b706240dd8b331e5e2c4479383d307b62cd4795854115660ddc79a4b3588de4422599c18916652cae0c48b2b03a604347978b338a7214dc7958b2fa2823cb2595c0c101924f6408785390a6e14ec7928f2b1e5a3cd454898dc964303040658535097a14f42a08f2d1e6a024c07583711e4609dc15c8b1da39601ea588c44b1e392c3e0de9218950348149e3496b80d6486c0398f1f006e09ec01e8035240a3ca242ad26f1e52071c3498b0f1e5604248e08b111e5e12b429c845b00ca019c89583e70032006c78f9219008a3c64799804b05ca0b7479a8f251e4244e428f80ff12d60f2479383df09262a04119885496232b0495d911e961f4ef42e895830c552c3635f8f1e837f089c11582291e323c6c0df85d3024a0642584c7ad15e52c1636a8af3908a3cd24d8c8451e4d25ae1a98a7491e706fc79848e994a61dfe2aa8f34834f04249ec8ecb15de00ec52f401180764caa006c77f1e42069c008800d069e02fc06380cb06a20d541ab817b1e463c9c79a91470506218c90d8ecb11d23cbc25a8ed709323cb4365874105a210f4ace401180d623cc47b914710ce529c4d8817902f63c6c78e8003017a08cc04780731e4e3b2c1b9810905ba25ac89c8f33135e3cba006c77f1e42069c0068ecb01ee12f490d885d10f605e40bd80110192124a006c1a715e614e425a80ff092600348f38f1d05ba17b47994af39e5e23a42a08f3506ea2acc54448e98bca5304794804d05ba3ccc25d8ed709263cb422c95248eff069c1a983c90efe09ccab28f352ac2229c45591d5228e23dc42e94a7136205e40bd8f1b1e3a004400180bd0466023c24980731e4e2bbc765837712d63cba025c77111d22bcc78c82e51e4a012c0cc8a750eff0d5c2a086d507920afc45388ab228e23dca86817880970424a9e8f2908b6012c886877f1e5d012e084953d1e5223a40258f1f14ea2c0650886d511ea471ca5f4af39e6a23a408481bb2a7a3ca45798f2f05c6443478f801b05ca0b749308f251e423e841e18a1123ea5592579cb011e6a04240dd953d1e52116c3bf48e9821217044748f1903762c14a9e845b1e5123a62e188e91e620b942a38f2515e63cba582c2370376064400d910d1e5e1dfc580c2e51e4929d616e8f208a3f17042aa88e91e3208dc28f48e98b8204242e18f31038e49bc34991c12266189432c93808a3f04240dd819130760654a4d801b1e360f0c1b5837706e20dd48868f251e4e3c8c7908f2f01fe09dc8e4404588b62bbc29c8021135e011479280ff0f5e29d43698f2106ea2c042a78f2d0a3e23a4bf74b018212019c9f64a5f81f201da477c3551e4d01162f68f3124de3ca422d8aef0a720b7c78f804511de0b6479049af8bda3cc49378f2908b626ba2f6c5ed1e52116c58249af9e6a1ea452f45ed804204240338b05001a004c2308f2d0bda2c042a789af0da63c841ba93ec935f042457780670a7212642e085c31e3208dc0dd983b2936622489c8f1b06ea3c9479382311e4203fca6345ed960a118479685e50e0a2bbc29c848f1e6a25543678f2510462c2424c85c10b863c6411b81bb31ce064404c89af05b204a42dc86fd0bd92c263d486cf11ea255c9814b0595de2c1479a86cf27821ea447a895726012c160848aef0a722c0424a84930da617042e18f211e320dd411b81bb0aaa526a580c0210212019c47a91c70aaa08ec075834f06e20dd47918f2104ee1b4c15d4af3a4de3ca422d89550efe3cca577c4b9096a12b47658a479e6249bc794477f948e1dfa575c32106f9297e3678f290962297c9e04ae7830a0f8a571d1411e5528a6044950e8c870164113822d045608a47938f191e36151c34885d300d2023c092867b277e210c32183d304fe28a256cc2bf11b64754000993e92d30d8436a85410ee20adc247804b05c6043479986fd080e))) (q (ReplayFast.packedGroup 6 0x3ccc25b81991e320f0c16c8ecb01f20724087807b10ba21ec8eb8f1b0a3e17b61698f1e8a3f3b2c1b3802100d60724ad781c78076134452f886512ae155479a87a90d9e1c42006c55705ba0b6c16b86e51d963c9478f803b038e3cac25c853914be217445688ed10f623944748f2506ea1e8c39583031e46435cab483c31e5a118476b84e50c5e003478c823987ae2a22006c5c11e4a3b2c03581a3001a475c7988f1b04825e1c33d86930229071e01d86e50aae154c88981c71e521cac2628a5f10ba22b447283031e4655a479685050a6e1174270423585b63c920e3c3750aa61e8a0ddc2d905ba3c944aa8f328213024c89c40ff9e4a0b94799404b878e3c62006c5c30019011602580451e4e0b6452c404b90aa03fc0258f330042019c0dd8f2f02123c8c1b893228213012c79980ff03763cbc2a480210212019c0e3836b0a3e3c920e3cf210a92071c49841bb81fe3c840258f330042042403385ed1e56154c5678f23037603ac0e3d259047208d478c8f27114a3c6a0ddc0ff06ee0dac52c8f2681ff3c840258f330042019c79a86d1038e49bc0268f310e1e06640dd8f19079203fc5a984cd0976229c7978f2b228e4454aaa854508c620645c385c10fde1fc40bc81172ab103fe0258f33038e49bc79888231e423cd436880ff1e3e52fc45589590e251c3e026887281ff071c9378f3100963ccc7908f350da20d8416f8f250f5603fa0e3c04b1e663c8479a86d106c23ca453a81c71e62131c4d782df1e4a03fe411871512a6475447f990b057603fc7938aad0e562aaa0e3cf3514ea3ca40258f331e421b4408481c715663c7c4d794bf0962130c4558f2b1e5e25642a286990e1e15ec40f95189567071c90f4a759e52012c7998f210da21eac79282df1e3e52fc455895914ea215642a8f3094eb131c523c8230e2526bec6d8f1e8a3f012c79980210212019c5b58a8d01d5012e4d78f2b0096147a4d7ca751de2147e5598f268097012c79a80451e42155428f404586e608e4084806705aa0b7478f8f3300423bec0758f2b135e152479780450bda291a4d7c02100ce26bc9918f2e9df7019c084823900420dcc2a880ea9def4a8c0bd4ef18aa2147a770d39d1e593b4e2658ecf894a118c7944b6b84722a22567c5530212019c048837127d92ace1728a5988923c9228fc10905c63c7c13982b700ce08e4a488f2306b20b94792834514b20c8415c88a3114e47ec8a3921307fe2b3c795804b1e6a0ddc55980eb0a3e023c00c942d143a3c6c040818916d52b3e033810929223c8c1718f1f05ca3c941ac8273056e08e452c82b9114647ec1818acf1e6a1cbc796871d27392b3e1bb95510aa600b40754aaf80421b4c3688f2b24e63cd252cc3c302123c841e48f1924c206ec95540ff81f63c7407f8f2f017e03b403391dd057e0aec791827301223c7c1e283c91e4e3c64a48926b0a8a3cd44b48f2a930b10040f0489b9e6a1eb429d80ff0d960d3c07485c111363c640308233118a3c841b68f2314b25002462c23300c20f3446291f92402480c00782c0918b002400594e6917b1eb407f834f06e60dbc7908f23159e3c7c8ee914d15d5226e24f92928f330d3c1b383691e423c9c13b83cd05822204a5341f99e6a03a406a853b0a8214fc7978f2b1e5a127c0fc86ad2f424f6c32f858083f319bc8aa41a59e3208bc78d80c90d96170413b8f31034a3c9c1b48f2506ee3cd440c80e901c2036c2f1849f0f322abc796872f130a3c7c13f803502561b9c79981f91232134c76541a5869e035411983cd0582229c8a3817b034a06640408eca8f330bc43cc8a7090bf1b2c798834f009a01647658f1f27ba03e426798fb10ba475442f8f2306da6384790485f9e3e1b2c76282c91e410d6e04486f51e5601943728f3301da035c06980d5019e0d6c765810d02122d147978f1d1e4a14e43d78351064222f41be88c5123606fc4268f3086b709d437a8f2b0dca3ccc076803b097e01dc42e885f06b6226c792832105290d6e0898f2f06b614e429d8f2b0dea3cd21adc10f1e3a044c79780ed00761b2c0448ed31e564c9c2e08ee106b63b3a777c3d7032e3b96093980a9dc3017c4d389491e3208a41168f1b1e4e0f5c9df4ed382263cbc01d86e91e66134452f86cb10ba21948ea89571d8a3c8437a86e91e6a3ccc26887a90e213b1613a835905753a360898f2f0a6e14e429d8f2d1e563cd423585df2dd936e68e58076937b042c765803b021e3c740898f2f01da0354115819d1b723c8476285370a723a347968f2b05a263741e185c100e647344de4ec581da042c765810f1e3a36e4790819d045600ec04480d701aa3b4c7958ec505a20f0c03989a710ba0d6c43d8f2702f60f441ec85c121513b4e0878f1d02163b2c0ce822b0112017c0898f2f01da12e4c7d885d10c225241ed8ecf86ba2bcc7934ec58066035c2524e8d8a6e14e47968f2b13d263726dcc22b06b22362628c199033a30d60c78f1897f30d44190922724252f86476887b17c20f0c1eb8f19034605ea5f0d0e521ae3cac36586e509322e3625f8f3296d7529c78c4257881e01b4123855127a203b412b8f2502163b2c5b58b7f91b23c825b5c3851561095e207916f0aa2091c9e882571e5a450432295fd0bba46e43a1918084af2dac207916f0aa2091c9e880ed06de0184045853710ee) (q (ReplayFast.packedGroup 6 0x3c7c765803b034647ca2b6c35b1f263e84796899d1e6a0d8c2b68f26933b00c401793070dea1cf41d1899c8adb00a41a7802314ea3e84796854b01d60d6c7c98031003600bc1ae83570ada3c8c792874327e626bc16886e90dee0e1418a95cd232a4c6c77781c9175d26be7d08f2d0a960d6c1ae8f230e8600c41d189ae933b26744394fa5881e3c6a7d1c023005204349284fa19f2613640188fa11e6a1bd49744fa186b63e763b8928a86b73e4c1a78023005229d41ad8f3506ba0d5c7918f2522d20cdc78f82db070a0b6479980eb1d96215479781c71f3315447954f97887a3c9a1adc55506b523be1d1812507ae10521adcf93069e008c014802f14ea03ac477831d1e460d447928f9506b617b27cac38b0f4523be014834f004629d40758f930062006c01797251f2a1bb416887a3071610f44778f248ddb1bb4c2f4f95806200a4011801b2e4a04b442284149f273c841af8f919e4e0d845794f8f86c21dfa7bbc3611e6a29d42a48b349ee306cc79845db8d621b2c3b88033005e29d407c8f711e32065c0c785db094220640cc828904fe0a1c5c38f231e3e3c841728ecb1f1e3b127b8c6cb1ee20b147904f719ee203e4138802b004a29d41b08f770112022c7918f2d06ca09f42a58f1f168a03ac765810f1e3a0aec0ce8f8fa3aa217490d4f7786c2018429d80f904e247e490183c905813dc60158025045608cc78e8f270aa24fca7b7c53b0a8214fc7978f2b1e5a024c4cb4f679e3e0b5c7994f5194ea0b6c79980211ea248dc0878f1d108a2d0a7b2cf1d14ea05b4115930d02ea072479383c3088e465498d8bae87b708cc430806101f20f6c791809110ba29d4004894906be0d547908f2505b23b2c16982db1e3e3ccc7a892371ec7112c0878f1c9ea3154c0e38f2a9e9f00ec2f64ed78a760d8c8fc4dd19e464b7c793484d80423cca07fc0f91e423cac13994bd1156246c0228f1d109a1eb43d480fe96b70dac9034ac19156475447b885d092a001c03c4a99837a47f24b4c2e505b21bf2489cf33038e3c7a25dc4bb11d70b6c79044bb85ca3b2c365853901f2019453a86d51e6a15541b587a3108a1cac79384bb247a03ac791808f04ee22bc78d44bb86be01a478c823311b110362a3810d09763cc4348858111d61f1420648eb8a8e043425d8f310d2216040338a751e66008407588eb07063c92475cf3311d6151c08684bb1e621a442c08ac10ece0de43e448eb80ce151c0868a75004212ec798869126a6160225dc54704ae3cac0228f1d0cfe3ccc25d88eb1e4a244c48bc8451419244e7998f2b1e6a1b3c7928067021a29d401080eb12265e1c16a82c91e460d1478f8321190d244e7958f351e4a3c844b482e891d7019c7998021008a3c7495e8b4284af095c799867f85ca10367848f2484af095c2358f2d08c63ca422c802d0aa2011478e806714ea1034797852b0a0a03e429b84c3176a19fc9de81bf0d9623ac0859237168a48f4790834f14523c8a475cf2f0e0a019c79287af0892374c79387cd00fe44e233fcf2f098603e438280451e3a3cc433f8dd10ad2245c475954b1e3e0b7c79287af1ba63b5c34d440d84ae11b401880451e3a29d42068f19253e177c0cb93c508960f4c793440d84ae118c53a846b081a043400f8081008a05b40e6440d8aa217443488ac10cf644443b3864d0a61095e2a880451e3a019c53a981d094617042e885df1e623c6412b8f210dea1ba479a8f33004215b42068f2f021a633a206c53b081915b653a834f06ae3d42206c22b00c203e433f87a9099a244c2b642578aa2128c2ef8f190bae1704c0e86cb14ea2d6c7978f4f01f2095c79986e30dce3cd41b08a99118a3c6c793840d025652a212bcf4f16b63cbc2a880451e3a29d40108257069e0d4c7a8cb451e49095ec0e86cb0aa2128c2e085df1e3208ac7a58f2701f228a454c8f2304ae3c6a7a7c0451e3a154425185df1e3208ac2e0981d0d96032c1e48ef69e970f34aaf990496b7011478e85510946177c78c822b0b826074365806714ea04345ad8f352aa221147998f2700420f34075817b06e2220c7918f45a38e508a5adc0451e3a3c641158b5a9e7f133c2628b6b9e62298c79440fd8b82128a07cc0f901fa2daa788cecb1e1301145124eff85c23c7a77ec44d1e393bee3e085809de30a2418e4ed790761f3a07dc0e701a6160207bc0fb01ee2dae78e80451d9528c65188f1c96a73ca488a8f2a959f12a47954ab380763c7a557c1a31e312ab62a0853f1e565eac7964a75848e29d24a9c9531e392aae42e887b261929d65a1823b1e3929661e38f26941b113479349af933a128a4a9c44d1e4924669548f28905301b401080eb27a20d3c1b983691e463c84792808904ee2abc15d80f7298e22ac48c88df099613449538f291e5e1cbc79688292215229632093db241121ce2a984aa8e2b0d7479a83511e4a0d6c4de4243897e032c05f834f00d6008423087150d96435c16895471e4600bc78f835100763c9403b885d11da124c2e082431e3226f489c42438486065a38ac0bf10e61c547924873897e1184065849511ee219c24780bf00421c141a8932b00f63c8c01b828321ae1bcc37681a31e322834c13963290ab008405f834f022648dc4cb85490a863cac79a8f2d0d9e0b64765871585a6004478f470f87ae3c640d18ae28a3f) (ReplayFast.packedGroup 6 0x2d14076810f1e5e3b2c78e819d045605d48ef9147010e00044318f1b00ea04ac09684d10dce3cca1e7c5371e6a3cb437a899d1f29012e092804a87970b4425583c30b82529a180c887240609dc093c3cd0571049601883cb1e6a049c09288731e55049618083cb1e6a0dd479083771e4e0dc479192cd06020f2c79a83751e42018c0928f1b06ee3c9c1b88f23080209dc1b58f2501ee0f74074808706b6045c01888a3240647ec44291f9060a078429e872b115d049e18083cb1e6a0dd479083711e4609dc1b58f2501ee0ddc79380e9024a3c6c094812706b61b2c3758f2b079e222c15d43cb86020f2c792836906ca0d9c7938f231e4222fc45189850d960f14a114985917e228c18083cb1e4a0d9c79083691e4e0d9479189851e560f144d04985860203a48ff48bf824a3c6c18083cb1e4a0da479383651e4610041b38f2104ee0f74074835b022e00c48fd8885060a0784395872f115f18bc27e8f2c87970c041e58f2106e62a22414c4d31e611b7e91c92290d9618c601e8ece879700c41e5853b0a823cbc5108f2a8797018c07b83dd0602049478d80870252049c1ad803110ea471c1e58f2707ba049478d8087060203a401892931ee10f2e07b80e901aa0dbc5548f231e6609dc45f94bd1d960f2c79543dd860203a406a81251e3604a4093835b0062008c0148a75017a032411482311e3a3c9c89c804527e60dcc79a8ecb1e4a3c841e58f2b14962b0c25e8f2f15323cc21e5ca751052177c79986df09550c0601883cb06024a4c79543018c623cd4014802314ea0f2c07580ed06023c9c1ee8f21024a3c6c1ad86d50a8222ba479c72b0f0522be4798f1d045222ba479c0ed008a4f64458caef14963b2a457c08711b663641e18a2c8c630c044d843cb9ea214d41ee8f21024a3c6c1ad83cb04523c742aa85510a8e011479a8f2b1e5e3b2c36a8aef10950f2e29a83dd1e42018c0928f1b010e0d6c00d887523f2471c8fb85551e6a0f2c2a585431e563cbc36a8ad50c6122263b796008c6314d406b8495130e12d476588f301010f2e0928f1b010e0d6c29a83dd1e42018c2aa8f3523f247dc06b83011e4e006c79685510a8e3cac79786d508c248b424a8ecb145a06040404301971a15547d78889171a3d9c0928f1b08620f747908129024e00bc18086cb0dd63cac1e783cb1e450f3e118835b022e00c413b8401145247740f0853d114618bc79691fb09fa1cac18243cb8f2e2c42180c029004629d40758faf11122e347b381251e3608c421883dd1e4204a40938117006200bc7d483011e5a3edc588913f1e4618bc4c2430180622e347b381251e36021c1ad823107ba3c840318127025200a40118a7501d63ea443a88b11f5e22644448431022e00bc73b8fb516223c8c41f82770802474c99683010fea22bc0f0842f079e0f2c34e87550c613ed6031872b107e1fd439f8fb49f6f018c39587411f6b5f347914fa990e63cac29c8f2f1f5214f47964fa99f5215d43c3975a90e7177c4394faf971a3d9c0928f1b04620f747908063010e04a4093835b019a3ebc29c85371e563cb42ef86eb31b93ebe5c681251e3608c4043835b07ba3c840318f67019a00a40118a750a6a03ac79793d9249e254a7d4c7a31f431cf47c9c83f0fe93d9e011802914ea03b407c80eb0a923cba5c6c023005229d42b68f35024a3c6c11883dd1e42018c043835b171a3d9c43a91f9238e47dc7c985c10bbe3cac36a849b002648ea7c9c3dd1e42049478d808704623d9c01884a71ee33cac36a954e9ecf049c09285410a7e3cac796915731b92e364098129024e5112588c41506390f76011802914ea0f742b6c0ed01f22e3407543dd87ba3cac0928f1b0ada0f5c7938231010e0d6c5888f2f0a7211242258f251e3a0b4c16c8aef1e3e3b2c01d92289623049478d856d07ae3c9c1ee8f2b1ece3cd4011802914ea24c45884f678462021c1ad8023005229d43778f2f171a03ac427d3d9022628c2377c54103763b2c52984b905b6213c3678f3287bb15b4093812907ba1fd40c580310dde129a2b6c129024e00bc168856d1e561bde37786f70fe915b60948127005e0b443768f35091e15b44b48ecb1ea215342a38f2d1e5e00445294f5181f22e362a38f2e92d3123c0228969146115b60948127005e0b443768f35004600a453a80eb0ada3b2c0dd810d1e5d15b6014802314ea03ac0768129024e00bc16886ed1e6a150403286cb024a3c6c043835b0ada2e3442791bf097e00ec7b34bdd85ae3c7a5c6c029004629d407582291e3a4f644d7d3ef14a515b653a8199032a174c7b8435b869e0d6c4d78f35005e3e4c2b6879705a1215679793d9021a3c74765819d097e01ea2b6c3a3078626bc79a856d1e560d6c7c980c7017e045c42a8f2506a20d547918f270e7e0f5c1ec87f51e3204b478d8b8d1d960b7416a9576971b068c0ba91f3228e00ec4318ae39e3e01ec16b8b8c90ab29d416982d905b63c7c7658f331ea2215479749af8ada3cac7c980cb017e0d3c017877106c60d5c7938f25135e3cb4230801107ae3c6416c82db1d963ccc0d186cf15c5004679582d105a61b2c4b482db1e3e3b2c0088f32935f0d5c792856d06b63e4c1a7802f135e0b4416d8bdc935f0d6c1ae8f230e860d5c79283631e4e3e4c05f83c307460f5c1ec87f51e3204b478d82d305b2)))) (q (q (ReplayFast.packedGroup 6 0x49478c835b0b82170c798801102e2095c79a81bb1d96067478e869309363cb404586ee84af04940258f1b025a04ac01786ed05a2211412b401185ee05dc0258f1b025a04ac0928f1906b6045c01780111d96011478e822b03763cd437681e105a20f0c8ef41bb81fa06ec795401181fa3cac0928f190b863cc42e082f702ee012c78d835b022e00bc2008301045608cc78e8f270d26126c796884509ca035c79a869305ee012c78d812d025603f47958125005e29d442187f500220b44529826d05b6147a008cf3501fa3cac23082f702ee00bc36586e11e661c3c4aa80111e49139607e8f2b108a3cd40118029135d126e2a69942880303f479584b900963c6c0188a750116000479680750a9a191427a88670cf613fc48d867d0ad10c0603091df10ee49341e188f7000e0b44365898685ef05dc0258f1b01fa3cac0928f1900c20d6c011802914ea3cbc99185471e3a03ac115810d1d96067417b85c10b863cc4348867b0c8a3cb40458949249a217401e803b10aa2c3479442f780963c6c07e8f2b024a3c641ad811711e221c404584b31e5a3ca4322910a85830b6c7994257902e0f8a0f0c04b1e3600c4017808901163c8c0f08f2c833f067c47842358daa07720f0c54f0e820c740f784fc83bb4cd4c6b849a8097077411a8f3500963c840928f19045e0d6c0148a7506d63d9c0f08b4511b23b2a0f0c2350efd07760928f1900963c841e48f2503ba3c9c11a8af283bb078407b82351e6a012c79081251e3208bc04380fd1e5601841ad802f14ea095c43789a30582077448085c10b863c8c1ff8f310aaa0c7439587411e5a1184272862f0cf61a4c77e425781fa3cac0928f19004600a453a85350a7203ac797810d27b23b2ca8b8f1c83c303dc11a8f3500963c840928f19045e03f4795835b022e00c4074837706e23c9c79183cd08020c0416081e10a7a18bc796879d09f908d60258f21024a3c6411780fd1e560d6c36a854105ee15b479280f7046a0f3412b8f268adb0bdc07480fd1e56012c79086d5024a3c64117811714ea0d941b48f231e4e1e6420083cd0b82170c4d082351e62228c07c88851e5e54bc0f042f782ee049478c804b1e420f2411ac0fd1e5615040928f19045e0d6c043804b1e421b5446d4177804600a453a856c8097008c0148a75009603e407b8f2f1e4a0d9c927404b82ee049478c804b06da0dcc1b38f231e4e3c941e382c0809708d479a8087024a3c64117835b03aa012c0bb80fd1e56045c0178a7505a20f0c1d186ef240204bc79785c10b86167479885470d2219ea11ac12503aa012cc3a802f06ea0b441d18179908a0f8a0bbc0fd1e56008c0148a750a8214e479a8f2f06ea24c49278a3080970754025837302f2049478c822f010e03f4795806106b608d479a817712d2150416b8ecb12923c7c42e81a3243508d6422804a82f303f409280f71ece3c9416d8176809705e4799804b01ee08d2025c1791e6608d40928f190d963c9c0bc8f330dca3cd4025806101fa3cac2a0822f06b6021c43a893d05823c8c0ee83ff11e656720eec0fd1e56049478c8087045e045c1ad92010b863cc48ef819900c221bc442844d03ba3c740fd8906858303f479581251e32021c117811706b648042e18f3123be0664030886f110a4b040fd844d120e3c720bccf2703aa03f47958125004600a453a870502ee0dd40bc85350a7203ac79793d902263c745068f2482f3049407e81d50e0a05dc1ba8f670d963c6411780871e5601841ad8023005229d443a88771292237447b885d009615540758855096e12542308f2d265a10e479183ff0e8256720bbd87505ee1be43f7812e81fb05e407e804b1e4d03f60928f1900c203f416081771e4220a478d822f06b6021c3748f330dea3cd416486cb004600a453a8a1b111522be2a28f2e91171e042a888df01d603b443b4829825604b437b425786d20dbc7928f2301ee28a20bbc1251e320f240bc40fd82ee03f412b8eca82ef03f476580451e3a04940cf8f1881fb049478c81a301fa0304064853505821b2c0928f1906b6045c018807b094617040bb91471f123c8437a86e91e6a3ccc556882881fb00c429a81170192049478c885d10f603f40bb456b9e4e4f4479143dd824a3c64011802914ea0f72160c031058212921eed2bd02263c9c91b83cd1e410f3e01e80f9138e15ac79684ff293d0b060bc83c3024a3c6401780e905a206861e48f2082f315440928f1906b600c400d8a75094612942e086cb03423cbc0bc8ecb008a3e8c0868f1d010208ac16481991dee3c820bcc031094617441608f2501ee00c425286cb094604941ad8f3127ba05e48a388631f123c843748f3309a601ea160c1a11e5e00c425284a3004600a453a83dd0226265c5ad923d03f1068601884a50d96128c0928f1906b603e42e88f3103423b2c445817927ba133c7928883228e0f3c8e388631e4201d400282c08343011412b81a11e39222e01884a30ba23cc40928179228e4f742678863110f03dc03d4881b1523cca1e7c02914ea0f741b39237132e3dbc1e78f2e8dd71bac03b4873b1721bae00282b882f3049478c81170b8217449ee81788dcf2a7446d43dd824a3c6408b803107ba0d9c1b483651e423c9c79184a3094a170436594211102508a1eec1251e320d6c08b8031004600a453a80eb132e) (q (ReplayFast.packedGroup 6 0x73c4158bc48adb0d4c07b801114ea2184901807b10e606649ee83c3031d15a62ab835301ee017c3658a97153a3cb44a48aa70a763ccc3718f348a3f3ca401e84cf1612271c77044e59e3208cc53e449590ce246c42e88e50a6e444c79493e1007a271c22e924b09c21e94c578f34880312f42648b5287bb445479443038d4e1b1a180c03b06ae03dc52580771e42217403588ad14ea0d5c1818a4b1e465e1c790419f833e3c942ab8f3306020d6e9ec8a2486033c943de854914ea0c0454683dd01d60244791835b1e421b94a2b87a287bb3cc4033806900da3b2c0e793dd1e5612f44e0435b9e622a3407b87bd0a920f748ea885d08aa3c74022835a87bb477492186cb078a0f243d18f271e32515c971435b9d9606cc03d84c9097a3ca479584632aa10c063de85490b023c9434c8a2485ef22a4765419f9e661ef42a48113033e1b2c17286e50dc63b2c7908f2b0afa160459084bd03660bdc79485131e5a14f4230849511ee219c03c82e115650bde01e845b14ea06cca6580791e32217403488ed022e03f424a41e98afa194c2c0419f9e66152408993170f7a067c2be85810ec21a5a0cfcf332246067c033806900d63b2c78c81cf27ba3c844ee83c905c226ec9b4957c833f4c5c53a9457022d05f6034806f01ee3c9407c8f2f01da29d401080bd16b6265c0be8f351e5623d436784bf12ae067c5238f30833f03d478e80f91e5e29d454c40c1804203dc79280f91e5e29d403780bd132e3cac25f80c1017e3c64557924f00d63c8436983c915820afa05ececb01ea3c7407b8f2501f23cbc06080ed002229d4074836b06ce0d9479a8f211e461b448ee88ab11ee02f479584bf00c24fec560846108b617040cc8f2d1e52064428993dd0d3215ea05ececb01ee3c941b38f2106d63cd436883651e464774455895901ea3c7405e81e1037a067a0f0c01114ea06ee2ef8190817b3c6407b8f2506ce3c841b58f350da20d9479191dd23aa2174453914706d23c9c07c8f2f017a068c7a5930d0b82000c03c84cb2aaa3ca20cfcf311046134c389417d94ea03b407c8f2f004203dc7928b5b1e6a265c0758f2b0a8601842308f2c82ef2934432412d8ec60d32092d1b91e35018625f93c080973b2c06080c90196018407e8a750096045e1b5924e81fb00440158019005a024c0108f2d1e6614f479586e3296d01860358b7e80973c7448b8f24802300c407e8f2b00963c6c095812d002214d42a0853d1e6a3cb43228fa109f900460258f1b024a3c641ad8117004600a453a81bb02fa004479a81e10aaa03ac0308f2f27b2497c0868f1d1e4a3b2c0ce952a80c305f40088f3503c205dc0dd81251e320d6c08b80611e3a08ac0cf406181fa3cac57780111e6a011476581251e320d6c03081bb02fa05dc0f08257245500460be802300963c6c0f48f2524be3cbc07e8f2b00223c8436a81770376049478c835b03ba08ac78e8045116107a607e8f2b00223c8436a817d02ee06ec0928f1906b6008c01481dd04563c7402293231d962b0c797417d8376004479080fd1e56049478c835b03d205f417b8f350daa2314793836906de3c9479188bd23ba3cbc45588f727fa2844796910b1e5105f607481bb00223c8407e8f2b024a3c6408b80bd01f203dc7978f2507ba0dac1b2817d1e6a3c8c44186d51e890bde0dd80111e42049478c835b022e0ddc1b88f271e4608cc1e6924683d306ec0088f2100963c6c0928f1906b6045c3228f2d011607a417b8f3506ee3c9c119923085ef07a40258f1b0c8a3cb431781bb00223c8407e8f2b024a3c641ad86d5118a4ffc793872f06de3c8a0f4c0e90376049478c8117017a03e407b8f2f1e4a0f741b5836502fa3cd4791887d12020bda0ddc0111e4203f479581251e3229d42e085c31e6206ec07c80f702ee3cbc79280e90d220f741b583650cf63cd479186d5284653ec17b41bb81fa3cac0928f190b863cc42e080111e42012c78d835b004600a40dd822b04663c747938045108a3b2c79a81e926463cbc5778a4a83d31a4c06a80e9226607a4ac641bb824a3c640088f21079206ec793830115e506ee07e8f2b024a3c640088f2100c20d6c1e681bb06023cd40f091f910c2480c20086d309223cccaae86eb15923c7a200c35b0022236c790430180223c8407e8f2b06b61b5446d80fd1e56004479086d50ee2012c78d80310112022c2038f231e5a153432284fd0e86580a0ddc0111e42012c78d80fd1e5600c407481bb0112022c7918f2d06e2191427e8f350e861b54b0184068377004479081251e3201841ad91f9240606ec79a837124863c8a0ddc0fd1e560d6c36a82be802300441b38f2506e63c9c0dd8efc85ef012c78d80fd1e5618bc32289a51e5906ee008836d1e4602241ad83671e4a03dc0928f1900c20dcc793823310ee21b41ba8f3501d2012c78d80fd1e5606ec2e085c31e621a4c24d91331e5a18bc4d241bb808a3b2c00883671e4a03dc0928f1906e63c9c119836d1e4602241ba80e901aa012c78d835b022e29d4478819927ba470434981e9261d00460258f1b025a04ac0928f1906b6045c0178177002206ec79a86ed03c20b441e1920104af08cc4d841bb80220bdc0bb80fd1e56049478c81bb1d9635f478e81bb1d9603f479580230052294c16982db12264fba008c2f702ee012c78d80fd1e56) (ReplayFast.packedGroup 6 0x3ccc37492f0817b0034797806b00c229d42a3978701d63c8c010819f1e6a1cbc05e8021033e3cd4799854700c20114765858116560c045ee40bd80423ccc79180f70f4a4bfc5ee400d80d6018453a800d1e66008407585511e5625543bf400d817a3cac030837905ae3c7c0228ecb0076045c43288c314a63cd407b800d0f4a03d40608f2281eb0d4457540c180d601841bc80451d9629d44749786817b011476586e902f5018607a8f2f1e4a030403680bd00c23ccc53a82e105b63c7c79080f910ba475476294bf1e463cd42a9923c81f30114765803b01f2004453a8a5f2436133c0cc81a305823cc207acf2500c23ccc3e280c10a8a067c79a8a7500da48f4791835d03d24fa427f80bd107a14542908f2d1e5214fc397845d09c2241449e87828183018479988eb00c23ccc06087c502ee3cac0228ecb01ea3cb40df8f2909663cac0308f3302ee03043e280f51e5a06fc794845b033e0b3479a41bf8a2615f207acf2b00c203040cf8f351e661f140bb80451d9611840df80f51e3a071c166d12d1dfd071e0228ecb097a160434c8f30837f0184060819f1e6a0d8479585411e661f140bb80bd008a3b2c4258b2b0b0103060bb8f2b00c23ccc0228ecb14ea3cbc07c84b9038e3c8c04892371e4206fc06041c7838e3cb47958f2f00c23ccc47580bd008a3b2c91688f5238e47720e3cf2b1e5e14e40228ecb097203e40bb80bd14ea024c91b8f21038e03041668f22818302f40228ecb14ea0d9491e838d00d20cdc78c8f1f07920302166c3591095071e0bb8a75012648dc7908f2f1e56018479981bf8f7e06fc79a41779e5602f40308176837f0d840228ecb01f22afa0bbc0e901c6037479980451d9629d417082db1e3e3c8401d85551e6a52fc8ea885d022e493c79741178972297a05ec0611e66011476580bd1e420b8478f81171e561b5479a819f0a5a3cbc18f81be822f05dc0308f330d96045c79793e9222a4e740e341178aa2045a15ec557098a14144e3845d14be1dcc42e88e509c1045e0228ecb00c23ccc1708f1f007602f479086cb14ea444c79484c514be21748ea93f91e4e0da408b4177808a3b2c0308f3305c23c7c05e8f21057a03a40bb8f2f059a0e3418f85511e5606fe25c81be859b1efc79a86d51f310b061e58f18857b02f479086cb00c23ccc53a82bd0f7e0e0c79a81170daa3caa15ec2bd1e5e20ec0228ecb00c23ccc1708f1f007602f479086cb14ea0b04795806d222648f4794834b098a0e3452f83691ba10b0615e8f2f00c212ec79942bd80c23ccc3e281e883c3314478e41c78ed614c20dfc27300764b0c52f417d913e219208bc06d022e03aa0bbc6cb14ea067c79a86d51e5615144cb8117805a129205ec2c100c301147658a750042018436580bd1e4201ac34b82d31e3e05dc79586cf1e6a045c0e34177808a3b2c0bd88ae817b01840108a750da21b4c79a8f2b06d649c2030c061008a3b2c0368f2b097e2b44030806d00d601a438295791d0202f2060c2bd007636e205ec06100da01ac0228ecb1e5612fc79080692ae63c62030c1bf1e6a008438280451d9629d40be80611e421bf41b0840d247a03ac79180bd06d2477479391d510ba030403d819903c23c649ee8233079a2ab437340c1808a3b2c26584d316d501e65318f3080c305f40df8f3500420114765801114ea48dc0bb8f2b097e0b3479785431e5a118403088f710ce0b2c1698f1f0076170c03c80c1092b06640c742cd81f2170c2f6417786ce00840088a75132e12747978177006e450c16685da82ef01147658367004229d44cb8f2f09a21ea40bb8a5e82fb00840228ecb14ea1254790869706ce0b4c78f817d0b863cac4cb817b1e5d170e0228ecb00764cac7968543038f071c7974495837e3cd401080451d9629d41b0840d247a03ac79180bd23ba475442e84951e5615041a74495808a3b2c76980451d9618c403b440d86c20114765853502fa3e641a7c4bf109505f60228ecb02fa03020dfc02114ea44ea0d8ceef1e4d018e2ef8f18808b3c247928a750cfe3ccc01080451e3a018c5a28369168503fea6191b880c73d447848f2505b23c8433f8f33004229d40d88b451f1e19fc799802114ea3c2479281b1168a1dfc33f8f33004229d47848f2503622d1429a82d91e42018c16f8f1f008a3c7436894bf24060d3c8fc8547037e154479780ff1e610d3e7998f210da21dc404584071e5a152c37e41b19e123c9416c8f210cfe3ccc0228f1d069e0dac1b483651e6a3c9c79186d1045a28a429d8aad03623cba1e5c5d5032106c620681b11e6107c60f88f1a86db3cac79085551e6a2b0c788417b8aa205ec34b82db109905ee9de8f31099e1544035805f14ea3c9424a84ab0b82177c4f48f1927ba221c42e886710c221ec48d836d05a20f2c1e18f1b02f6023c064823301d63c9c2e18b091e660f3cc548f2886db03e41b9836d06ea3c9c7918f350466022476b449588c63ca401e846b1e5a4ef479884cf0aa203e403b89c70f5a3cd41ba84948d2f29d491b806f821e3c740d682d31e3e043c03780110d2e435c79189bd260a3c6234bc2c1021e3c7434b8f1907ae2d0a34bc0ed02263cbc26882d31e3e01ec42e887b021e3c741e189bd23ae3c8c78d844b05063c9c1c293b68b873c94382806f0bca03540d9882313c6112479383d707b2))) (q (q (ReplayFast.packedGroup 6 0xd54357881b03623c82006c01114ea06440038045001a4f640e9400d802229d40c88007008a00340308f24801b003479a88451511003679880631e4a0d5c0064063808a004453a8191000e018608781d2801b011476584cf002229d40cb8191059e066400380ed01ae1eb403d885d11fe205c22487811e4e1b2c1e990a8800f001c7958551000e3cac0068f2101fa018478c82331e4e29d403693d11e4603dc42e91d525ad018603180bd1e5e03040038f2b00da01840068f2106a60114765801114ea065c1e180f710ba475492182b9057e3c8c00286cb0122637494180eb1e5a3ca41b882bd1e6903de03180bd1e5e001c79580451d9603e448c4063817a3cbc0038f2b00da01147658061001a3c8407b8a7500c63c9c9e88f2302de1b2c8ee91d510ba05c42ea8f3103664a120b8c0451d96003479080bd1e5e29d40038f2b00da018c79393d11e4605bc36591dd23aa217407c8f2901fa3c641178f1b011e175c2e880eb10be06920b7c0631e4e02f479780071e56011476580610ba23cc4889851e8213177c795406381fa001c795823300c503f605e8f2f0182001c795806d00c200347908353008a3b2c07b8a7501fa3c8c0848f29007a131407c922910ba022c00591d51e5a0ae42a593d1078a3c9a084c0071e56118c07e8f23012202f479780071e5601b40308a75021212949e880eb09463c9c1b8889a8213001c7cc40fd817a3cbc06080071e5601840068f2106a6011476580f700be0224514940123f21b2c49e886101f23ca4231939d25d23cb479a872f254103e601e84c514bd02f606080071e5601b4030800d1e420d4c0228ecb01ee017c53a8545017a067c01080eb06e23c8c04480f923f228a443086cb26420f7207cc0bd000e3cac036854514ea067c01080eb06ee03e205ec0071e56151403680451d9601840068f2101ee29d407e80f927a23c8c08486cb222a3ca401e80bd12062184901807302de490a05ec0071e56151408486cb094a1164c7e80bd1e5a3cd453a806d01fa03e49e88f230e5e030427084ff2522177c34a94f6824b08ac78e4109817a3cb479a80071e56151453a806d01fa03e49e88f230e5e00347908277018201841a9801123ba228c45591fb1202237c182877d07fe1e942be84ff09c618bc0ec812481fb02f4796808b000e3cac2a280c100da01840068f2106a603dc53a8109145203f42b5410980c20034790835301ee02f4796808b008a3b2c02f80c1000e3cac2a286df14ea1b2c88a98fd08023ca4798803d0baa46fc78c8199033a47f478e40fd818201840068f2106a6011476580f700be004453a90d111b600141e183cd237e125478c40f99e4e08cc1168f191e3a4a7c8db9120817b001c795939d0d9600340038f2b00c202f479380c11e420d4c07b91410b82231403140f5808a06cc76540bd800e3cac2a2806d008a3b2c030800d1e4229d49e88f23273a1b2c05e91dd1e52475401e885d31721324bd58f308183001c79580c11e5e03e407e8f350a7e3b82060c061001a3c841a980f7008a3b2c06080f509ca3c9c0038f2b00da14ec29b8f3502123cb207eca75000e3cac03680f91e6a14fc79691eb0a6a01840068f2106a603dc0228ecb018203d42728f2727a207e48a040f980c20034790835301ee011476580c101ea139479380071e5601b407e913881eb2ab479a80c11e3203240038f2b00c203dc0228a630ba23ca407a8f2f00962a449f540f5808a3b2c01e80c9000e3cac030800d1e4214dc2628a5f1e5a21742b498dc8183001c795801114ea06ec0038f2b002229d41679280800f004453a80c1019203e400385c103220b3c0cb40c1801a3c840608f2f02ee01841a980451d9603dc0088a75109612f479880f5078605c478c85d3032d05c607a800d034105be1e1801114ea06640b78c3481eb071c0608f2f008a3b2c03080f7001a3c841a98177069e067c79a884b09663ca415f88ab11be077407a91711e5a150c55a81bf0e564b5207ac199002229d42e0817101e907760068f2101823cbc0bb80451d9601841a982bf1156237c0e380f7069e067c79a884b09663ca425e8f3125d63c7c3218f1d22421e943c041bd837a06420e3c00d1e420304797817700c20d4c0228ecb01ee004453a80f9000e17040cb81910786066456c41778daa05da003c0f900d2071c29e80071e59071e0608f2f00c20034790835301ee077411a81778da6067c79a400781823cbc2a380451d9629d48f5800709662cac542857a800f03047978061001a3c841a980451d9603dc5258f35033e0dc43698f2323ba22ac8ea88f710ba125c00398b881f301840068f21008a0bda060c48f00c200347908353008a3b2c07b8a7515860db425c85391e6a0304791809106e203ac0348f1904ae26ac02f894923f248a4915885d2406001403d8173057103060068f21008a3b2c0308ac31e6a26c40068f2104ee022429c80451d9612e4030835301ee017c0088a75018225248fc922b10ba480c2e0807b057206641e680f583223c62060c539008a3b2c25c8061001a3c841a980f7002229d41198f1901820ae445591d510ba62e403d8007033206442e092f6818300341e28f20801b00341b98f270892018205ec1bf2f422ad2006c06b14ea003479791eb1e5a030405e8f2a81830034797806b14ea1514075802d0042) (ReplayFast.packedGroup 6 0x1c0228ecb1e5e4f640898f1d131e3c92030c0070096213c797404b80263cac0228ecb0a763cd437a817a806f001c29d835a8027003478c8007008a14e42a08f2f27b2003e0258f348013003478c80451d96068c0068f19006e049401b800900263c84030800f00de0f4403880751e5501de096959c80eb001c9ec80451d96294c5794071800e4f640068f19045e3c6c0228ecb02f64c9437b406f800e4f6401b807110ca255c42e88ad001a3c641178f1b0012004c7908061001e3c9406a80451d9629d49dc8f2300be3c7caa382d70d963ccc3d784d10e21017e13a8bf8806f00240098f2100c2003c792800d1e32001c07680451d96017c8df8037000600f401d91df1e523c7c1e1807480c3004453a80890116021c7918f2d1e360a0c20793b72b3a46e43b1863f1079004e0068f1900263c7c139806110ba47541e482b880c3004c78f80451d9600ec0068f19000e03b40d1807280270114765800d1e32068c0098f250012003478c8007008a3b2c030806f04563c749ec807110ba219c8ea891b00ee3cac5618af280ef001c0068f1904563c749ec822f1e36002406b80d1019e01147658011264a01dc03c8f2916120f3a03cc05908c600d4138827f05761774365928280ef001c0068f1904563c749ec80451e7e3b2a038c007001a3c641158f1d27b203b40228ecb205601ec7948aef099e01e4795406f80263c940068f19000e03b406b80451d96017c4a491f9237e544c42e9203000a170403d82bb09221b2c5674061801a3c6400380ed008a3b2c044808701863c8c78d9529239d004e0068f19000e03b40228ecb021e3c7411588d8801f003478c8007021e3c7411581131e5e03b406b80451d96017c4a491bf10ba000c01e807b11e23ca425c85c125523caa004c00d1e32001c07680451d963c9c119800f1e4a043c78e819d00121c047904009801a3c640228ecb000e003c792810f1e3a067479380ed05a63c7c01d89a700e60024555400f800e03b40228ecb00be003478c8f27046601848fc920323ca252442e801301ae018c794806f1e420f3438088db10e6049c05e86cb00e2003c08b94211e561704941406f8026003478c8f2704660114765805f000e03b4030894910ba018c794806f006e00ec78f807584f6001c06a80d1019e0114765801105a21b2c01a8f7308c63cb416b8f2b1e1e3cca037c00d1e323c9c11980451d96017c00380ed00c247c2031c0451d9600f4031406180263c9c0068f19000e03440228ecb00220224045800100123c8c79680611e3e09f4c588f2900c6217443d81a32619018e00380ed008a3b2c0088a7501f201cc9ec81e080c33c9c0228ecb001a3c640d180451d9600240068f190466001c07683c70181004e0068f191e4e08cc00380ed01a2011476580110786004c790806f0112022c0048f231e5a0a0c03a8f2931623c7c03093d91e3a0674060406180220224791828301163cb400380d131623c7c0438f1b001200041e1800d1e3208cc07680451d96155c030811501824f74031885d10f650842e086930935018e0228ecb000e03b406b8077034e018a060c175239a486a03ac06f001200041e1800d1e3208cc00380ed008a3b2c0608f250226043c7978f1d098a0674a068074818301bc004800d1e3208cc00380c127b23bf2060c3c3001a3c640228ecb018221ec0d1817481830114765885d01f102f60038f2f27b2044c4a9406f801a3c6411980451d960f0c030887f1e49018e79584d11101018603780068027003415b83de801b001c0228ecb0026043c78e81ad00c602f479080c1001a0d7c7cb400d817a3c8403091d500c60f0c9218f23000e004c060800d103a03d40878f1d01da0114765805f0572002c4a4890904523e9207ac0071d1a004a060c0bd1e4201848ea80630786490c7918007002603b40228ecb27ce3c7c975955d1f2102f60318007002601be0228ecb059601ba031c0070026043c02280112609018642e80070026043c78e81131e5e003407680451d96018479885d51e5612e40d6807a80c3133c0d7807a802700340848f2500c23c841a9800d0b82018c42e88ed23aa02f406081770576004c24b40c1801a1704031885d11da02f479280611e420d4c0228ecb000e03b45258f3523aa3cbc29c849300260ae41e289b0817b00340228ecb097a174c7984063808a3b2c006800701da174c79884bd01ea01ea030cf2500c229d40088239031d018600681090332001c07680451d96018442e921b15c50186476800d031200342e0800701aa011400885d90bc24c1414393d915de0b4429c86cb093100360088a75032e0184792800d04723c82006c0611e4a0034795801114ea065c0c882cf03320f0c00380ed008a3b2c02f82b706a6018c36a81771e6a3cbc08a84b9037a097403d856d10ba475415c800b108a205c8fc8f27121208c40f8406380c23c941a980451d960034795801114ea065c0c882cf03320f0c00380ed139a0afc1a78f2923aa3ccc42e8b0e80c30034795801114ea065c0c882cf03320f0c00380ed008a3b2c0898f2f0972018479383d71e4201ec42e91d5160a4ca2030cf63000d00360088a75032e06441678199000e035c0228ecb001a06f49548061022a2c745974061802229d40c88199032e001c07680d701a20114765811316663c9488498fd166a)) (q (ReplayFast.packedGroup 6 0x247cb8c8cff2cba1a2c348876514d629bc39287cf0cc219b49a9810522490f462fa9210879f199c4a28d188213042485c43cd98b610842178cdd11ce30221e5d58f07070fac1fc8d9286e7152477d436d885e026c876833486cb205cc1043618d5a1ac418e435f8e4e64ba1aec4ef1f1a16740b18057009e52021adc35b0bea2f3a1adc35b0bf218146eb435b976e17ac5dc4359af361f3a1abcde717aa376c5e885f71c4d0d5635296a286a7178c08e92dc86a30c4c146434f8726107c1db43378eca1b0a196c37305a10c8e0eb8423049a10cc8d4935f31d50c8626e89370e610c0e3af8302860b31a465393a719490c062f791ec85ef20bcad142cf900a24a44a59408859b109c20e8bf4858301b4c0742bf8ff258e215ecf391f950aee23784a2857300740178162855f0dcc96342a5820602da13dc2fb0179048e091961084ef17d42489681235509d632881570b721fcc2c88593220a0efa139c30f32a25f14b1442718e663fc4201425d8d824b4c354961e84af289c15880788487013c059423988de129a11ac2b1018f20ec0638233a71a0efa116d7ff0fe908ae165881b0e3a0ab4c6a4229abd2592210fce130eb632aa0fccdcf2df638420f8d9451a2907a63a5834b0a9e52c20f0cd5507d633ca0eec76129e50766019831506360dc4aa441c78bfa48420dfc76913f906f651386c483771d8c187834a836715843d841b1a97220f20d7c769054a5a5a0d6c787108d069e2c68591211906961c19932833f06141cf95d0833b1e2c3c4417baffe0efa0bac6c502df1fc41df412d890e54da093c127100635ec3ff8e55100238fc16583f907fa347c09689d4824f049c3338801100635bc3ff96f51c8104b61cb91ac824f1dc40b78175025a1e34093817b1cae067c3a888031af606941bd8ca9161606720d2c8031af610f46db841d0fb21fdc7cd419f82de05d4096878d024e05ec72b8751100635ec3b887d90fb61fdc0cf81a50f6625cc42c895d0e660bc49aa8db7083a260a0d2cb0b06f632a20cfc12d02f6067a0d0c76f0699067e68f88011c7e200c6bd83fb0e5a27520cec3f91a3d05ee3338845100620046b787fd07f2421468941778abe5092096c8010ffe04b20bac8010ffe05d4093878d025905d63868def0e1a20043338de482e304dc48a416f90021ffc3cb812d9caa199c7204127963e3962092c031003e058208cccbd1962158464d400980123dd47ae83211ed9045e24886dc821327d42628f0c81ff39e473d8b5081fb19ac9b680ea81f334bc3838d3481ef3b644f340f58e4e6312065c58d32510326309936a818f120c24585b52fe10306217875b2ca102f63a896d880f71dcc38487b080f31db436340758ee229c2039c6592d9d01c610f81c880df1d8c187874a80c7057cb50937c80c313bc96d405f855e057c1df404b849a0dec805900f0e5e4012022c107016100f641887f9286100de3b797e680271fc43f483e080231db415398bc801f0ddc9f8400d82320f344294009801241a4194902e80130cb41919028800f0dac3e0838c8007003478c803d14b2004c790800d1e320114765800f1e3a0674001800701da03540088a7500120b4c78f803b0e2a01cc791885d050621ec01b82db27963d92004c03d0786004c790800d1e320114765800f1e3a067400180cb000e03b4792811506ae0d440048f351e463cac0cf90d704861c1436586f31e5a2734a648ab6807b004c790800d1e320114765800f1e3a0674001800701da004453a803d1e4a04541ab835106aa002479a8f231e4e3cac0cf8283097e01ec01b885d245e3c6a01ec0131e42000c0068f19000e00f479187150bd900f601e8f2700263c840068f19008a3b2c0078f1d033a001c076801114ea0a0c01b8f1b1e9e47ca01ec00702263cbc0098f21001a3c640228ecb001e3c740ce80030196031c07683631e9e3cd4039885d07b653d201bc40f27ea4edc8dc864f1411004e0078003002229d41af83591e4e3c8c0098f1b081e03fc9fa4013801a3c641e48003000e03447bb8f2f008a3b2c0078f1d033a03b494d91f3228e00f401d88631e523c7c03d86bf09a23cca007c003000e043c79283551e4e0d5c579400980060d5479383511e460d5c79a83531e42032c063800d1e32001c07680d7019e011476580110dea43941e883d92152068c2e0896b17c22172001c00d1e32001c07680451d960024064800300964f62001c009008a01bc0038115001e3cb478e80131e56003478c8ecb006e3c84001885d10f647548a0939d0b821b2c5a78994801f003478c80450a7e003a001cf1d006e3c840068f19008a3b2c0ce806f000e0454030800900263cac076807300c6000c79491152aaa1b2c2e08f89228e265201bc06f1e4a018400480131e56017c78f827b260e00dc79a405f801a3c640228ecb033a01bc7928061000e03b406a8a752436217445680711e46113402f8f2680e32194461885d11fe01bc79280610012004c795800701da435c87286cb0dd23cd479987ab06fa0c7c8b4872b0ef501be00480c9001a3c6400380ed008a3b2c0898f2f0097012c5bf4061801203240068f19000e03b40228ecb07860184790806f021e3c740ce91ce80df00241e180611e4201bc2ab80131e5603240068f19000e03b406880451d96045459f91cf0ba24f72037c00d1e32) (ReplayFast.packedGroup 6 0x13047854267a142133c78241098212428a11cc7e90fe208e2125c25316e508ae4198266837f055c06440f9845634d43b280f9045634d47d6849d1a6d03e67d68d370496346440080f91a5217c40df8582849706fc7d68d3701f234a41798cef0c0e0fcc66683cd19fe5c6c4a1898d04950f361158d35079a29bc53584450cee59b421e957f088603ac2288c5b0ed21032228cfad1a6e03e46948607045634d40df87f7204633fc3b3840d8aea59da1e6cfad1a6e1074af18cdc85e703e4694822b1a6a46dc6978fad1a6e06fc58d8cee84ab4f0c0e341bf81f234a41298b99037e34341288c0902a233bc1e68d19045634d43b282f31f5a34dc5358a6f201a34bc12a8991131223ec494849b081a643423b848521a633fa206c585234106fe1e68fad1a6e16840df43cd879a247c1158d3505e603e469482511812094c5cc918b1a1a33bc3378d212a6a11e495d8cfe87af1a0431983cf8aae13644ec43cd85e608ac69a8a6b14de262c12a83ce85e703e469482511812094c5cc8fad1a6e17c42fe97911a3109561258fad1a6e1c2c677424b845634d47d68d3714d629bca4c83ce845709541e6824b045609241798458849703e4694824b045708ac22843cd9f5a34dc07c8d2907ae34342fe855b04561a0212acfad1a6e03e469483d71a1a17f42b3825504561a22179c4e51a5e03e4694822b08a20944604801109c610347d68d3701f234a41eb8d0d0bfa1fdc62d83cd11ce1d64908883919ba1f7c46b843505e6100a115c4e51a5e10347d68d3701f234a41eb8d0d0bfa29ac53789411286247c4c683f3104a33343ee880107fa168c68c8b990e3a11dc115960c88b313946978fad1a6e0fcc38e845888a33eb469b80f91a520f5c68685fd08a11166536845909ca34bc2068ccd11b60b2c801445989ca34bc07c8d2904a6125422c8cff0eae0044271840d01f23eb469b87f718b60f34a05445997321dac2728d2f1f5a34dc5358a6f07e6116466644e59f5a34dc07c8d2919de1ffc8da44e3881a3eb469b80f91a520f5c68685fd0fb21f8cba6957f283620940988993128e114407c8d2904920944a708c08881b1e947d6840c87af1e947d68d372e5e3eb469b87f701f234a42718d1907ae2e64309918b1812569412880cb19fe1d5c2b0866f2e9a463a1ebcfad07ad138e27284e319fd139607c8d291f5a34dc2f88801104a264c4a384e518123eb469b88251326251c4c8885901f234a424a90db0d12316c1248253276205445cc44e581f234a47d68d370be2094422844e39f5a34dc40080f91a5217c44128993128e28aa270c64f2735134e3b692fa89a3440c47344cb92ce158c5a644c58d46212225dc1731fa911764cc88cd31d51146ae98688837f343468c8587100203e469485fd037e1a0c4a08943123e26344968acb104a171c2588cee837f346440080f91a5256fc07c8d2904a2302422882491a3220046868a6b14de12ec22e80e901ae06fc3a7935313f6493cc9241bf81ae03e469485fd14d629bc33985472e9a3484908803d0e0a07540df913c8977114412483f3199a0ff45cc8d191a1a034c0c284c5102e067cabf8241037e12ea262cccd0e9e1114c31883d0cb60d7cb2a44bb900203e469485fd2422127624d8cee88bb3464400881f01f20ff41f98b99199a188c22e449b94d629bc382870b1efa34ba24ac0f92ba634a222ec0f91a52346422e8cef092a1c1439088251a5e26244c984911252251c2e398870b0a161c60488c71a19125640b84950f1a0b2cc51449599de346469784a9219d117607c8d290bde33ba0d9c757036503e607c8d370e5203e498d8d3688031fe448a40fd8a3a5d6a07cca6b14de19b433583fd07e62e6466684012d1e03e422180eb00fe03f4686861d07bb05440e940fd81fa34d4335866d14d6100453783f3199a125433080f90886392c62d875907fa2e64075807f2d1e117469086671a32162c400974d0fee17ac48a89670262262c1ee81d281f310041f98ccd07fa2e643308d210cce34642c588010cd603f4a56877109365f7c1ef816d093a469c07c84a31a1a17ac94a882489471874463449d81fa19ac1f98ccd08021254330866d14d629bc7258c5b01fa34d43ac84012d1e195422e86671a322004330974d0fee259ca1e898b0aae0f7434d449b858e0b2c3d14495902e0e7c21e970b295a594c3d1440187e6333440b8661092a100224cd5f1082910063308d211812199c68c858b100203f469a8cdd03ae18d449a8cef131a100224bc817092b5b9c1cf843d2be5124e0eb942e88bb03f4b9e841d07e6337466688172dc610f442383072ca6640222dc6a526cd1166352871d317a0b2c40d86c104561204b7741718ff205c2206d72f1a6d10062fa95f487bb03f469a85e52bea33ba1edc60122a1003e2a4800e87b310a44cf43d787fa34da1e9c61922610f3e8068d2e81fb03f4346934881fb1d94b2b83cf01fa17941e98d370eca29ac53786610cce19b43c693531a423464697858b07b20f5a1e7c3d31a6e1d945358a6f0ca2195432986490d161a3c6868c0919fe34842c486671a3217ac336935307b20f3c4c5891f12662b2c0d490d5313e18d21ecc7052cfd03f65378a6b0d3608ec1e98d370f2a03f4b0343d7879e5df467743d3a7121c7c68c882d0c3634342c38cef0d22179469791a11256)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ae42f484331fee40d44428f03209e3f1c01d80be80bb01ac03383f311da29fc5458a870bea0bac0d4870510b5009600a806900ce005c5628fad01be0344034806704da03dc4ee83f31375005e40b94d2802b3eb4036806b00d2241caa98267002a005c01286872b8e178a012c06700d23eb453b83fd136e07440e7866704be568452a85f5100226dc12f89e5049204c4034806b29b6205c51f83e50cc20e3c52d891323521c14ac98890802f0054034806b1f5a554c1ef843100ce0fdc1fc89dd039e0744098824929b6005c55c825f0cc2280459b91a903ae658c44640159f5a554c2f28fad120e01b4035806900ce0f7cc52802514ee0ff44db801503861a1c2e1866f149e211452d960314ce46ac58d898b0492247c47f81c8802b26dc7d68a7729b628fc20e8833135201ac034881707ca0e3c1ef84310bca585c02e86670c3a295452788010b0e244c38288251316233c48f897f080a100c13c80150cc2296a00ac5870b4606a422f847b03ae076c00a4913947e01a403583df086262941e1806d00ce617417582ed14ce549c9f3870b235641ec7e890591316494cc5040259f5a241c1fb83f913ba005c3338b23004a01a40358027908a0f7a012c61d1626161cc5285e500da01ac03480672c062d5434991a1039251b449540179f5a536c1fc8ab907ee27740358069102e0f941c783df08626294483961701c603840368027004a070c34385c30cde005c5898845166e464c57c9103062a28cc9ed928d16bd241e56e83f91485240e036806b00d2240a482c3c92095240e8268fc4920301ac03480671dce0f2476a48ff82623fea47bc69f04e1214e035806910a6414247ac5870a6923ce3a887730f6123c635686a18f2e580a262c6a1098923b64008803151523ae0ab937a91d310842118bf691cb1d143a5837131e9237e1b7868e91bb23746ca85611b3123762ae85631b49236e3b584850cae5472457c42d115d235632c85be918f1d5c79e42a1887a06b2011c0310046467c15092e680ef01dc1a248c5811e56ba461c09b000522fe10e88e7237122f624684b18ed6540217ac4b105e922c685790bd095a431a457ca8f02761a62456c08501163d22455c08723dd22a6320854d3051229e40e85e329fe1fcc45048a3a1be16f2450d74b30f5226e7d88fc9089a3efa445c6310b75221e0fa812e807b108c01e459d8fea166e2ce859b006914266c984331b910af679c82bd1e7614247e94885892217a484c48838d3e1dcc7794525aac614943634881902251ca43fc7630d4e583a43ecd2d069e36fa43dc423083e303243bc07f04c6045243ac87110e70fe434b487197de0fdc69c486d9c06219e1fc8cf090cb0fe469348638ec61ad4186874690c30c3c910485f9562470c1f0473183de167409745078d661ad431845018a0e1404398485dabee4d2c05e48558c0217f4642485387923f22427c41f17e92136c4488469097044c2c048498b825b146fc85f3178920b641d97b68a5f194c2b887cf0a5e04143ef4829861e29c2411d6c517b637b43048e48901b45bcaad84db0b711f7e29795430a511a062c581d7064113562f4915d14921352167c2cf127e1a023edc75713311f1618686b530c11efe03f82e68f5f0c3414647ad8886469a3d5c2bb0e051ea6c9487ef26cd1e662f7858b24651e2e1d192568f131ad414645ff849e17fcc45403d83ae00f23c1c72128a909be2b087b882d31d4c15f4017802e008c033806904de07240e8861302d1139639084e48f03207ca96477f8f2e4c7a3bec705325d1dee35387f48e5b158c28c47258bf2148c1a646ff8dfe308a38fd31906891c663a887531a011c56018801f02d11c4e0c5812e8de72e243794711b03a53fa387c1d70b122354c75470194820fe455e46ff827636ba37bd68317f91bd68ad8524826f16349d441358dea64d409b81351a211bd65e98b7502762e72379cce107ee2eca377d7991a591bae21998ea840741744a087f908f215742fd82bf0d12080ca4346e984a251a2373d4b30dce0ff460646e787ee52ca372c5710f9d1b863538729325d1b7e64a96428dbb39a41288c468da72dc41298c268da34c6417346cfa1ae0b441ba8a708d631fb42f146a3854e5aba34cce99076d1a5e1fe8b9a8d2b1a24348d191151d1a3e3f687f31de11a363f887ed0fe60a24ace98ff0df519fec7486468c8704ac0fb463f8b165b6ca074631828a055401a4605a92e45d2301c75918d5003e088800e89a34b6426845f98eca59da04bc719012d17b62759956865f1d54197423b84764b822f0c11b2dbd139627291b686e7044c1b945dd8ede461a204c68d0811001e08980068bb7195cbc945d9836e454a2eac6ad3245170e309991c8b43206437f45838eba28e22b6c75f25a515ae04298e48ad31634c8b45678e525982291c1070a45152e32898228a8b456cbea453f8ffe5f2229cc43f313514de3fc90668a6b1fe4a30452d87466032290c769300d147e3ac943c8a2b10a49d24505901a570a106c11f04191396a6f9784897b1964b10449d885a2b4a24dd86b30d90d6e1ad8602892b1db4450445987425b32228c7450e96154c50a410382064cba206ccc72f050f3602a919a85e705840b28057274102fe0d183c923e602fc95242678fd655c2084c10913ea12f425a84af1e0d042608482670992) (q (ReplayFast.packedGroup 6 0x4141c6406380c6103c94440638ec213bc4228748801b3eb40318849105e003470080650cc238ca032c065105e00340318ddf1092240c3f186611bea03341cc965b2692250c327988718550336006894480cb20bc0068e0100c6212448180651026033433086730c4607bc105848f2bc907be03180cd10921984311882f001a19cc03288130d9638044818845041607bc75e86452ade2512105c82f1d720aec1cc819083df20bc418846131da14f491f40cd9092003403286a512061654b13839912890196006882f1bfe38040318ddf1092240c6fd95f70e0e264c1058947026219846fa98870d0630ac12494e0801b003403188490083198433789c8801b1a9c3af8063109200343c3928b03ba1c9c9c7400d909200344098797251619bc8a095e4801b07bc353875f00c62124481824b0cde19d49dd8eb900ca0bcc75a80cd107e62b4209864f0c9a18f431d915b2eaa140cb738ea12ade3af429286bf032e1b3c04384611d223aa474b8eab00820032066c0150496240c42482f31d6a19bc9dd8eb900ca19d433981ef28ae1a9c419928b14e23b240ee864506260c441b185410af23a840758ec1010e08c40768ed7019a2b5c44c8eab08720f0c1684413802a515c353875f0d8e0a74156859d2e4a13ccbd942f38ebe2114b75928a849707bc03188490cde188a0f7c6611091018e125882f03de2f042f98063232a240a125c8490c9662b20f7c0150496240c42480630b1e07bc7dd864b0b7a122cc21875f270e17943ec82f3104a1c1448c96ad32a50bce00a890310923eec03193870c3e07bc32598430b1e16f424586a72e4a1fd440b918903c1092e0318849127e4e1c30f82f3049637b2179c9031092018c8c4893f326e092e00a8989125221247dd858f0c96018c2de848b1206610cb9281ef270e17943f187d904960c4c01a95c10e61092e00a890310923eec031864b3086163c2de848b2e4a104a0f7c06310924e1c30f8903105e38041fc919501f106461fc80f880c7141c40594731092240c17985b30322018c02a83030495064642485070cc212f417986111206192c33a880b1f76163c42187f5032207bc0a5864704961d0c48c841a849720bc369419184d2240c41781910de22f046f4824b1d2605cc6a8893d887a618a421c3a70732058225ec0150a0e2124330880b1f76163c481882f03d6057451e814902b6134425e87f52e4a13cc369cbc10be70fdc07c44bd8c963eec378847285e70054424864b0b1e240c2db805705e607ac51e84bd08ca0e9442142f39092192c2c785b700ae240c33785070cc2202c7dd85f30da6191c0f782f30de2632a369c0150c96163c2db8fbb08ca5c943bd45f384d220bc5e08de91bea092c2f98ea68a0f2124330801512a6252428388490c963eec2c789030c5616dc02b84652e4a1b4c0f5884309791b4e28389490c56208c1348ea7127a1b4a4a9c9490a0e21243258fbb0b1e240c41797770c8e198413481ef0c56208c75382f30732018c12586f112961fd2378c0150de1092e1258df4929319bc424450782ae2124325858f128a2524323801510923eec0ab89450a0e240c2c7894912a61fd4208926292a725244a5c83f2515252600a88491f76055448184f30c625c9418984139232104a4a2c82f01f20fe47004843802a5c9c20c8843051124fe3099386927b09441268bbc926f005488349199f5a246248dd88723224eb248cc903087a240c22f97632a2121264188fad109237ca48bc79d108d245635998c0909320c448183f907fa0fcc6748bbb1a960e6490684969047212441148e385e201d238ac75d11c5140e481875f2aee15b441e920f00b2193c326863d0c76272431193d50af251f4246956f1d7a3b0474487150a063a446718dcb02763092489c2e30391240e4198903102e202c69d83f31b35240e419890319a646f46cd83f314c234ea483c68912f6436a482c64f3159240e41983f91f5a366a480c64d24c923fec2c822491db10a4a174891906243f2442c47f2365214e00a815930011baeafa870d27be231a358c45f2a22053c343c4bf178a0fc46aa44bf87e60ff45cf445f87560fe40f042799dca0642136c69f2f49082e3ec87e32835076e2c3840083870ac43b6945083431dac87441718fe61ac207bc753287d034606883be81c716240b840e18c964e0206fc7730c0503463f985bc817f02d410e406d8ee603e2035c831133d01a605781a080cf1d54985405d905e540a012c41d0dd5005e0ae9825321900567d68015004a179400b805d00d20fcc53f80e101a201ac03382ab05d60b9c38e8727071a2a4ca6b937b235611dc5be81311316541454340699f5a005c02e8025002a038c07080df01a22a8456e9763088e2ae42198903120212fc25984b910a601a403684911646185c35f81c30e4e5f84a7e858104d64042036c71d16a901a60358069120a3f0a00bc0170029009600a80171f5a01a4033805d004a074202ec05d07e60ff44dd405d95420fc44ee40258492009400a806900ce073c12f81570cce04c400a806d05560172036c06d026200547d68add1646280458984290b0e17a42d293a3123a249c51988cd112e082c1558fad1542038406f9145088e2ae421990d9065240d2036c131002a3eb407080df00da01ac034806707324c241dc844700ba2a8456e8b231626) (ReplayFast.packedGroup 6 0x19e433b850314122b0433380eb2732155c0bc8b1b08ee03e4a96882f0cde2d4415396550b42267c8f68921309116862d096c296a31d944fb4b3596a22cd21f4c8171482211c1ba83e896cb19e433b850313ee03aa2bbca090aee4e625afc59916252b8e3b58ae28b431c2c5374179902e008438287650cf219dca76969114121fc44f287c9031605e2281c4430a050f36597960d079a0b2c2d04b2f89062cba5adc48532b922f635297ed00421c1416585a1169a583445e804d05d52d4e5a987072e6105d615581748d8b008438286c516b616da4ded4930d5626f25adc59116ab164c5a644a3894601ca5a9cd310e1633c25a8c7510eb232ca5a7c81d00421c14353875f2aee15b4591992f2d5a2d344fa89fb08ce0e7c47248a788c6229a436c86d0e0e1c342a0486d903e21b43858b36969b0ab414e80349687255c595417d82fa0a6259fc76d2ed11b1636286c90fde457a0bac0210e0a1b140ba8b3d8d521aac5474b3787f234c259ace6b0eaa32d253ec48114f9279e352881b00421c14b06848b09065bc44f343cd80421c14360883b07992cce1ea81ce965f1a9424589e696430fe45904b2b8c626252591c6a72fd92c861fe8b8e963f36a42f88daa963b06041f282d50242073a58dc7052d5a00841cb82ab222e1b0c1df86a9151e62aa589c81d30f92c3e128971a961b16ac3fa4b09aed6468a582c0210e0a1b24361848b13c916be2d7883c95f32be438583f9172d2be61fc8b8a95d700843828aea95e7008438289e513f653b2577c131057d2bae01a89e5090253b2571c0210e0a1b2424089a095bb15bc9cc4ad98d5618c256bc61301952b5635487108adf15d42b780ea95a7035c073826a958b2a743b38ac50a5d2b464199416959f1094b614ac987f2336a562c7712939118601087050eba1182561c42d02761002230c78708c12b063828767034a008433c8677141203ac2ba87ce90a31b344284abf87f25b1a55cc3f91a2d2ade2a68aae95672d943a44aaf8b1e192c556c67f023e191a555c58f0fe9279e4ab89e6830b06141ef4aa9888603aa4b5c96b0f8d2a3e0af8a8e954f195c55085b90b6e11fc3184aa18cae16444ab8631090e16fa48cc39f12310b3621482cc89cf1d9c372810509cd2a763b3966e953364542dc43cd879a16f254bc6fb0dfa1abc94e46e988521ba2549d83b29e10f7612f83dc83ef047c0fb4a9187f234aa1b6c75b06d92a3e0a58034951b0e8cc3c4a8b8eae01aa544c43d29892a1e3d0879f01d52a163ab97789503255488d4a7f8a5a608234cc58702761a642d24a7d934a228253bc9a50fe929d62128cbe94df1094ba34a6d801a30446a38a6b88524172533cc29085e321a209c4131b95137e32d84de94c746243434a5fad0e376213ac61d04e91b963b386e4826f183c09b4a5b8ece461a52cc0af0cb60882358c6b1078118f632d863c94ab0e54529c2fb148d293e144831a949b0e7c1208414949757c41f44a4984a203fe04d80fe897b1e1c3ae84bd035928fe51f91b6948f13742c581d722fa18e2521c7870f8d140e3ca94ac897b140c25e4a41b202211a51fc2472e0e111a51ec37f070a03aa4aac0d5223907864aa81e0947319dc0754a33a02e627480e4a318cda46e247fc8ff0445226633c91b884c35c8c075826124922262516c1510cb2097c30e82250d36489446a4a298f2e43d2513d7fb24ed289617592b505d1288617582e9009a4ad250dc32f1c01285620e842718e901c6171807094230574c1241a78fde069a506c2e9168a0baa3d5c7ef0fe61eaa44cc655113102de08280b69147026c7ab4015802a228a462c0151189229e00a88a68b3b00542ce459b802a166a450c0151141222e00a888a879b00541e6484d802a2132318c0150c61114600a8450801f00540074359802a0d62504c0152cd909d600a8274846b005411a41bd802a06f20bdc01502f5095e00a825681eb005407a4123802a048a500c0152aad031e00a80c693fb0054c6a422d802a08b20cec015033927ee00a8a8093eb0054c5849e9802a65524f3c0153029279600a8a2693bb0054ae649d5802a40324e6c0151b9924c600a8930938f0054c6649c1802a4d4a4dec01530a526ee00a985093730054c264259802a09624dbc015300526c600a8f728a9700542a542b5802a0ad24d7c0152fd526ae00a97fe93530054bf949a7802a5fc24d2c0152fed268e00a97249343005459e499d802a52424cac01527a1263e00a93f2930f00548f14261802a09824c2c015267525ae00a92bc92d3005489e4959802a4412075c01501d500d600a803492af005486f495587f254424a9c2e10f952526212842918012516359976092335b9cc1d83e2922b0e7c21e936492071bc49ae4899802a5ed2424c42519e5210e1b781ac8e634ec49bb82492cf5137e00a80af27624ddc98984df04451b4e1f98d488d971fb43f8839b035a45ac2c146bf863a63fc1b788468c7b02bc989822309b25ba231dc1d71372187e9a798ea8be71dbc057834a8a830fe4676453d85961752283c0af0445140e1b78b65115263ba25ed2d1122a160a230c7150f8e10e600a92bd2959104eb178dda86c70fe467143118d5a1e5c3a642f390261e5c42342bb88321fc4c0f424b861e5acc037420b89164a3c2de41ef817251f40288302819b1fccbbb4065b07a))) (q (ReplayFast.packedGroup 6 0x6ba575c4252a89278e4f182ec83db0e9c22081ed0835299e401967c94c71ffc5c746fd9ace29ac60b416b82d60ef215ac2b50df92836bf0886d077e0564091835290db1fcc1ce92dc8dfb0eec1e0815913551286213841d18c1123e2128427308d0fd621784231895070e1fc8c4882eb1c1425081c302ea2eb457786fd0942207c2478b9707e9123e5d68aef161a05d4531848f0e0e2bac5d68aef09422cac6e98aef094205d45d682ab0e0a46ec5c687f1141a5d7c5c3448f82ea2bbc5d68b0d001a12843fb8dfb190e299c41c88d710d90fd61fa848e90db1bf415591452a2a21b2577c4a10e0a070c5d681750e1a1c2c2508aef001e362c5cb83f517d12bbe3868bad0e1605d42508aef171a38da577c70d175a1c2c0ba8cb51882128459a8b2b1c3610bc155860108f22bba595c2ab16562b8a5d6c4a10e0a63425cdcd510eaa318a5ccc9eb05460e1cc5a4b8f9002200c6b94b5187e63562595c39d23752c760c18ad48e4b1da41c386a3054e1c92531cc290e0e30b2436c86d0e0e365a37ec00f1a9e1c1c6a944a18dfa1282506cddd0e0e378237ec70b02ea003c17ec3f907e6332a162c1a505a105d600886fd058a003c40f82fd14c605d24d3caaf270d1bf625082c580220b12358c76f2589131e213842518b90c661f98e4e858b1bf426382c52ec62d42162c2fd0d6205d635280210e0a0aac0ba848b0906269c4d58a8f058a0a3487a8a0d06311ac637e8b51098f0bf4007870d0dfa131c0108275103e0f2a266c6a516b5131e008870505fa1a945ad86fd0e1a1fdc58e84c70bea183426686071c8e2f946578e651c2e462c3584b1d8dfa1c340078d85103e1bf4386800f163a5d8c1e54b1d8e0a0bf43528b5b0dfa1c340108b1d16fe2cac5c782ab135205d25cbc2ab2fc12e3e386800f0fee0fcc6388d5d1836094481146b18d6230f25c6c02102ea4dbc5b9d1bb16e3120c1cd8a8e96a31c340078b5107de5e3a5a8cccf07f62eb252fc6130b1a195c44288e98c6203222bbc0210e0a15da358c82f29110bf6008800f05fa1ac41f98d468d630bf437e870d001e5e9a17ecb5105560bf45b98b51001e207c35842fd96a20aac5b982fd0dfa2c340068b510e0a5834a80883b0ed65d548ad88e90fee267c49087052c1a11dc1e08131057e169c2c48b7091d311dc8a283bb07821fcc098805713622ab452f88e9171a31d252fc00d0fee267c15f89212c7e297a5c6c8e9085e307a5c3cdff001a1fdc21780c115de13742f58df71be2197c6f54b7396a20aac38286fd16a20eac3868b730c02583423b8b86971719845184b8795de45145bfc41d084e31f25b9c74f21ba5402577d14507822c7457744b1855612c25b8c6670cc238925b5c81f16a70fcc6a64b5189422cae37e800f103e1c341e54b1d906620bc6e24b1b905e080a586cb0d1bfe1d546454b0d8ea21d646444af3aa6a348a560c7e30b4528360748b8693cf0fe4b2a499787f2331234cc42d0d311e3e324867e8dfb00844ea46bb885e10ac5ff44a1801e0cde40f81e082f31e3c25086fc801f003c19b8ac0804f120c4d7400fadea21143528817004e05e4007881f0e0a1aec14e8021055a255c59791610c5619b413c933090db37043858d988d770cdc007817913ce2b0219bca61004e00844ea8a0c8373091433d402794c2003c0bc881f00421c1419b8997055a0a744ab86bb20261aa4241883b22c2610c0dc802710d91aee156829d12ae205c5a689a50c622cac35d4997801e05e44f38a61103e21b419bc81700421c143b29867066e265c80996ad134a2bcc4ab86310d7706043fa83e3025e1aec222843d01c201cc0fa4af98d762c32007c705001e14f42309577055621b2007ca61001d2bae385870719152b9e419882f18f5123e5df8bc2801f123c0078a0d87fa2be2112c04704491c7e38f82ee801f003c4cb848f10d9265e33680210e0a140c33585778aee03aa410c48132b9003e247881f02f2188c007886c879b1ffc71442d5870a01fc177400f902e00843828765079a0cdc156882113ca0604546986305a60b549cc800f03a1208619b82ad0eca0f343c987052d5a205c01094ed141a2bac4fd88212fa2265a506c3a31639265e3c980210e0a270450497da90430b4c16a83d52732476c0e843378eca0f343c98503102e0084382833713ee1fc407585cd888a2b9a247ca610d4a205c58d866d02f2123c13c80278596009cb7a448fadea1e843cf8021163619b40758705102e0b2ca67848f002227543528179207a098c03f8a0d0a5a0be41478b4d06f23c5c4cb846308d614ac33086c1192e28c44ed883b323e1a6cab185e5039205b4b4687f71042259c41c892b117617341fc80f918a60cbc66b4b1b82f200844ea80110e0a205c16594cf091e40f458d86a50a5a2d3423186c10e9e5bd442283df02da207c4e487f710420fe4abf972d16a25ce43868a6e96a347b44b381f11256173258dc705102e0b2c0bc84392c1922f653892630e331e6c27a45a18242058a22cc71901f110e635294cf08c65bba1e6c0210e0a1f1c21c87c882f305e440b85a1079a2b020bcc5a100421c143b286790cee140cc338a09202603ac4d29399292a04340bc86bb05dd0f362c680210e0a1a9422c97ed079916862d088bd15830fe45308b528b4322f45a783f9103e1fdc01087050eca) (q (ReplayFast.packedGroup 6 0x207c3fb8269097e50d4004819516d6262c42a89ed05562adc3168ba90e4e40824f6cb6b105e2e8443644bf87e602844178175286a00245cc81951326251c25f8429063221b225fcb6f182a306c4f684be95cf21b42148ae6832b52645d140a180ba199ca1a800907e605d4050819511ce12845d4d6f7105e21b690883fd0ffe2ea20cad43500ba207c43640a187e650d441781751732239c25087270eca0aacc4b87f1032a282ca1580a0973350d40048b9897470ff45d44b9b884a109c62443198ea20c62536c48b090652145dc45118abe144251cc751242121b63b682ff02360aac31694d5056a0eec23187ed10d926de2b188f28dfb1dacc5e43e58ee606ca164c6791471017602e83f3313101761648175103e18a41f9943507ca298c412899112a2216402e86fd158a2f0418c83fd04da2ea237ec2ab02ea298c412898b123e1c9c4db989708ee5ec43f890bd177629b45cd86fd0eaa2b2c6344b9b9ac212446b34a6d973629b202ed43507ca0fcc1648b9900ba2e8a5ccc72717312fc61518bdd8ed20e1c4da4bc19a9e318c06f8d5297771d949a4966b0cb661a25d2c7531ab92b166bb8d7301be31a202ec31907fa4e8c5d28ba9071e161c02e46fd8fee2dac5d5895d105e29ac37e81c70d3e2b1460a4bab905e259c5d0c7550ea631921b3c36705a12c46588841a96ff0aac5bc49b78eca445a0cad66b136d02fe0ca93bf1932034c11b80be96f31c9c6364855905e21544b3824d0eaa2de25bdc429083a303a5b5c429084e2fca5a3c69f100d1faeb3487ea85930b2408d9434967b1dcc46349b5868e0d3486b97ae859326d45318175104a26444a8898b07e60b2457387f707fa10a45d58b79105e1d544b342c995ce50d49bd815f286a4e8c1cc881f0d0e1fdc1fe8429174a2eac5d4995904da2e8418c838705912b9e40f83fd320d2b56248907a956f4d9c4df8b3d2a35017ea42825700f21fc402f49c7938e5a32526c6a515a910ee21d8a4c94431fec5a343dd8c3a0f72238c54d08e128762f89162934320844d046bb88421aea01dc03b2a991a8e3b686a289c720bc2714097812e275211dc11104752856018981890431aa441048ad810e22b246fc40b11bd176e2c885da892720cc2494a11905e510212ac5fd04a907a60f48746860320c418049fd903a27f213bc70b04ed22963a895d68a73039429c453788f214da190c753064109763b5825c80f71d4403d447188e22292506c7632915201e3fd880694030bf46c64217842e5ff211ad4770469095ea3b825693d3525c4f449cda92e2732136c80504d927b612995c8936b0024a1a4855982a094c5b747ebab3e3012193c55f21b5085e64188550c0e327a055d36f00ae4ae2004c0ab00120044bb18b97059902ae004881f07ca004405583270bca085c16687eb084e5fe23f5c15d2a3d085e1cc89ed0d4a085a193c009002202ac3f588e702ea046c40f862d142a1c7435282ab0962573cbae903f2eaa2dfc2bc831b218e421c2b1855f064e324a08dc15d14226434155811a8fd700441f28009059a26d43f540ab80220f940048a010156465c50640ab940200441f28009059a4e141cc80ab141b109c5bd4a0185560024008976307ca0b348cb8a0102ea4b9c2508803104a262c48f871d0d4a5d7423b947b0b512806213841d18f126d69c28bf125cd26a638e960c92ef057450890e687cb00240089763059a25dc40d83970596467c1f083e5028e565a4bbc3f30941046e08d89a889631c74258489b8ed61b0a3f5c42708520fcc5f947ab8fd61eaa3cfc76f014e649a004c011001116b63b782a326f64e8c1cd85ad257202b6056868d869a13dc1a545ad8be601a427bc37f06390b26151921d2b3a4e8c15182e724da0204a3a80d50d1d09965578ab709ed00260ba871d0d4a0aacbae950108ee1dac5308009172e2df48a298bf078251f457398ab005a118c38e94cf059257943b881312a021d3cae7817504ca1dc409881750f3e199c2d685e5038a0bbc1bc87f7130625dc5fa45ad8cda03ac03f82632ad909963fb898316d60afc42c921117ea200c5ee87b28013204c38e82ab2a0229843b5874f0d4a5d740ba881f237645141e0839b073a1a345e0805714420b240048163315600b4231826506b62eea132ca0d0cce18b2004d5010e9e573c0ba84831402002401a80cf0719064e3fa92050b5a62aa004d4850906122c0c98035011a033c06c942d023600241328a0b136a226c50e4a018d4a05d4241848b042e199c33789ab13b6619405049598fe6164c2c88959077d02ae2c690370ad2052c500405b8156016a5fac7f7133e484449087dd100616946b54bf1872e206c16583e503165e244ac4be982ae6094c4a412d8fe6176c0964be182360ad423f801697bb0dec6334bd5951e25641e04bd1893e21b2050d21110060282096c39b151e04b44d54bcf8aae4e5a5ddcbbb242123164d588c4978320cc41783f31a85226e0b9889a977f19844ed4ae7906620bc5738e8b1842026c6d14bbb9002200c1fe8ba4938f239c247463d88ee18f249bc41d084a337a462c9c7005e24da111c2232fa6231219fc33f27652ee64d58936976f0aa49fb4bad88ee0afa1fac3f517e210845ff4b8f905e076a5c6ccc90bfa330a5c3c5fd0bd6345259ace430b452cae21295fa95df567417441af8152) (ReplayFast.packedGroup 6 0x32e40bd98848a5f4ef423a42b1a9ae16cc02f40aba9ae0ac405544a18abe1282290c70909fb157c273c47909a9128623c848d892213521e8ca090bf107864f289a52929041ea8d89bf090a195c3b598432c3e014400a994d0162035c08384fd22cd05a640b82cb0f1a1c8454b405d900217c4908400980120fcc30a83f30012065460c8429153601740ba87f71b0607840b4817b18de03d4bb18d511b1e350c1bd85630eb2095e419939683c30fcc00481951832360c1288a9b00ba05d46ad816904ae31bc0f08d690bfa03d46c796dd120d0786128825718de1d6c214817502ae0f446ba880103c10f463fb893f1aa25c34303902284af05d44758d690bfa095ca4c80111b11095e4c989472e3635420f0c5f1231248444198d42832b002402e8b972f5905a600497ac818311dc060400982d2199c0f083d1105e0fcc02e81750fee095c5fc819516d6282c2468967242225cc00484e6891b01740f083d1091a05a20cac1e117f2095c1e88169105e0fcc02e81750fee0ac40bd94d707820eec8a284772eaa456c09881530fe62dec4d8878f032a12844cd9211124a3894b1f84e79ac217d46a34195832a02cc290425784ae07861e88169105e0fcc0ba881f03c2265cb2588010bd6139c42a8b8d14ea511c29744e787a2207cb2583f3132e161c2f5880102d201740f0882f02ea097c42d8b9b09ce29d6b7b921089cf511c273485ba76204c4a0d41e187a20fcc0ba881f132e592c36f88010bd6216c0f043d182d201745f481690cce0f42250c75117490f461f9881f00ba05a430e854f09422e8453a8bf7105e05d44cb880107a1128640f805d02d20fcc53a8bf702ea265c2508b8c94eb462c5cc437586ea211a004c5eb00122b12250c5f503c1070e4df951b26ce05140aa89e482d305a41f9805d103e070c0968d4d14ea01740b481c302f60fcc250882f02ea282c9088b510ffe00246c04a0b8eaa5bdc50580f496a31dac4178255242211dc3ee8401026208ce155823294eb01740b481c302f60fcc250812d105e05d463383e50eaa2fd490841c382d20fcc4178175103e2d441148b9f2c9629d45c68ba30eaa070a5d1d21104aa1ffc23b82fd0d4a1c74cae4b8d903e20bc5d4801107960bf43a896d694eb207c11483f3138e2ea400883cb14ea0bf4afb856327be01ea5a8c16907e620bc02e8175103e2b5c5a88229132e20042f892110eaa1d441e58ba903852d46242865717ee271c0a8931326ee610c070970882d30fcc40f8ba31a9a05a21f2c81f1a9905a61f28ba307e620bc0ba87f7171a05a45d0899b242224943ee8b511aca355c5ff85a296a305d41f98ba307ca2e344178169174248443ff8bfd17fe00245a84bff905e05d49088bf50ffe11e41f980091a9d05a60ba83f317460f945c6882f0562535c1e0847702622ffc6b281691aad2ffea6b847728ee20bc1f9805d17fa1d443a980f51ab92ff60ba921104aa2fd60049734971b20bc40f8229192a592c3a9825508f207821f2c3f300ba0f94250c4a116d62cb45bd44a1b2b612821f2cba307e605d44e38bf5171a325400883e505fa25d44c69498971b10945c64bf5884a33225d1c05d02ea2fd4a2c8ba297f300245314ba3905e207c1148c950ea62e8c3fb899f131a207ca4c82fd012e51ac1e543e5903e2ea400883cb07ca0bf25fac3f300ba05d45fb918b0cb20544250934900be2fd25fbcb6b11d62152250c8e709412fd62128cc5199233046678561143904b64df815702592fce2fe8688978311e4006463d9ff654d4098863c90db0244046834a84af2e5c02e417ba8ee0ac40bd81530286095c240886c82f70ac43b783bf02f61fc4ba2417b856251dc1df817b0fe256da5ddcffb2a6a04c423b823282d74c240b541bf8cae06fa5dcc563132221644794bab8c2616348d94ba980220a9c1c384950e4e62d25d3c2a700f12e8e30381e0973f207c11485fd2c952e1e08181d293732794bb04349938e484210ec76d0cee19e440a979f170e0acc14f898704b203ac4dc80a30d525d8410e841106912e1e7768987308203aa550c7f1073a0e6c3638481091200d246fc7ed31fe237c4234a9d953a18042fa8d04953b339c2f58ce491bb33dc2fa8ce28dcb1d5462e41af8eca1c9c0d798688cc736846d28c7711ba436a2b8cb871a0a17c468443d187a207822a7c76b137e1214c9497291541123615580f516f200640169447091914be3b28727104214bc54e86e50a9e282433184fc81eb03d415587f1312d08d624280e080bf08d4a3b82b100be4dfcc21848b1355139e3b587270ae2198433684e712d1216e42d97189733195412f81510c3a43ea02ec3f307fa01745cc8b9f0c0e199c5d34b9987e60ff4bf2805c95cf10942138b76825b04b41de445b851e116a436c9ab077519c631692dc897f36742b08daa8713120c4d54319aa364d9c0a4c15b0292279201bd377136200da0cac76901aa0e24347834680bb0fcc02e989881430044153876d136901761f98175105e028418c805d2dee50d4004886c80bb017405084bf063219c41f981750fee50d4004819516d62eac4c546718eca1c9c2b894470a5e1b9454e8821242e0e2c2a780eb0ce213f2436cb6b10d90c665cc831902ea0fcca1a8009014220bc5734b6f93564e8a4f6d479068d2156214842517f912fe05083f302ea)))) (q (q (ReplayFast.packedGroup 6 0x4c4abb87050d4e319c23b90c5103e26d45bd8379147a49ec4f8867114c620944c58991123e21640f284138fbe16a43db87b308261d5c2b18e06976b4dec3de4b3597922ed23efcb352f4d1ef653087bc8163587c0278045016214a406b96088f7b0024a2b8c150f7a120415a800928ae30543de84810912231466541978f361e74862875f28ae498c86b87df01a601fc0cb8ccc8fbf1f7c075866d0b01333664f81d09997002460a87bd09120aac55b8b7a8f7b0aac8a287bc9987120c5474cc187125c4a2cfd2050b3d32d63f987ed11ca1984c79412380ae1a9ca2b975522b6048c6254a6d8d4e1d7ca2b82b50776119423387ed11c91ef61558009182a515c53687bc996720fcc6087448f7b0aac0048c152eaa456c3de83bf00ae2ffc4d88ac5862a1e7494547bd80120aac60a975522b61a9c3f987ed158a312a23ac59b08e91bc616982d70f91076637881d90069001e3de800705dd254e3c3875d12a64f94657c0d52fe932a601988c4994b205c221920a993f446c17342a9855248425ebc8170de21fd484b82c312ad13de9b184f685531ffc40083fd17ad04060228528816b158c0804071a41a5f84154814f2fc2097c0388bb7016910be40987970d5a5d9458f86670cda1c0c223914106de0c42179c8130f2e1ab421b8b1f056a1c0c019846b085e45ac17944f78cb6070427b4c139ac634f460981d70c712c7e3cb8813055e211a2fecb1f0bd617f46d84c93906220cc1f98d3e991763bc4234c89902a19bc25e425384a6093461f4c8787e22e12642c427194512be21384ae9907380463dcdd509ba37ca63cc7f918d90a36353828d17fd31d62138cb698df2fac7318e6f196e38742b096be98db109cb9b4c6b9c76328c6d795151ad931a604d896298cf4e7493e874482e705cc5f7474d884e1d32267c4cf1da1318e9f598fd0f8d3186393986882df0aac0b7989686cf3dec83940818e4e5ab44fb808106cd309602692552cfe02021c4c48b07112f76155871d2aed24fe1f88d5e91ff5894298446f848a4ac219fc46f228642a2154c2a9054619541ce83b90cbe5d5c14cc93f11fd02d698e833f016a011c14c4a978caa62b249fc0b501a646e2024c367144a3094024446988d238f40ed8e5280e319540a797e104be01c2458c3f11b211d3620e8c7e86531c8419446219c7624fc6d7429981aa278a149c7f3152d00161498005053111a620e8dc88383070481643298546656c5ee4037806600c42348329054600dc1b9806889ef0ad4260c6b303b307643a6436b86d60e3225bcd6d0c4235120ffc1ff1675086e10d834a85eb042417182f4896b01fc13181d0895f10a45fd42f585ea5ad425790ad096a429217ac8b105ea42ac25b90a2895f130425790ba88eb13cc23a40b3976e0a8c0bd876d18b64e8c1cd87ed0fe613dc0594c5bb29e0d1a628c1d718652ef624f88c486cf0bbc1b382ea86531d8496d8bf90e8905f651b82fb157900ee2bc80b9007600fe8668bbc807740448198f7920e23c0401d803f065205f2625c3030ebe26c44724c0198021d84472495392a61f1a5eacfbb0cfe2f52615c3f11b2508de07280d3185505ce6c981731ca5063e11b818e988331046184c49a13a3c0c25c90988a5f59d42974bd18fda2f42620cda71abe0c8c7094c3d8fe21fcc5b88822984b03541684345809249b408580d506890e661cc89ab03b2309233fc0310c9613cc33f4c3581ca034c1c64c2db07249e420a4c2b871a64f2614d6950801309e41888331b7530963f8874d1355270e4e18b171696179c5934681986638c46d78e0b0d0238ba387ce3d1b26311c730870f1b911d3627692da885f1acc3a640e398862fac71c8e5d085e038a2ffc561272d0f9e6238e3d1cc237245f785ff1cd101261f3808100920f021a2c345069a1d8c7784c2188de178a60fc4ed24c5306ec5589a8983344a40da85e285832b141604c178eaa48420c7c1b5314e063a267c4cf1f15302634d811325962fa62a3857c88a31a9c3af8450944f1fbc3f887e90d5229341df8a2706a52f9690f8be8897715e425d4bc59df2425425c908e89772f146f68d55177a12ea5e1c0a50b012ef67018dd50ac237e25dacbc3176a15845de44cf899e12e47c04bc998122f942af8bc8982b0aac1814c11a2824fac94548238b6e20ec36345f78bee208a607c651273530262ae8563179517deb6285f6980b195c2984c01812613b44624bff860626c49314bfda19a388c71e97c71cd112b682b9053095a417a371d1410dc64a2a5fcc37106292fde3a3874901261bc25fac79714e12fa68a483c09753015c2d04ba59dc640ec25c9038878b2e941e483c51f8d2e967d9904e97473ba482b84b920bd2e869f58474973f38ec23c8e20973338ac72895bd1c752e36531921081671db405941638062007c0b14b7ba5720f025b5cacb19492d463b5848129a91b5e34f87730dad02ce1e08153228a05ec59f8347016603547784ac580ae01641e04a9b8ac623aa397c5512551182685f90b50e5e41ea2fbc5f70c1217bc5ed45f797ce17dc7244a978fe211d253ace2f02e635b2505c2fb1421093e6198bd31c6a36bc12784231d4a57624cbcbdb1c92093c61b493f85f6328a483c55d1c4523aebb387b890b70eec1de8055224d21561b587a28c77108c31d478f921e157c23c8edc8be3) (q (ReplayFast.packedGroup 6 0xcc18d815f037a1c1409182e50e1e0fc48668237042e0decbe542379eb63afc5fd872d1961057e0198597192e15e407f881508c6178c0db81228297054c15581c51952048a07fcb8302620b34134862d13e2058c94380ff09f6094c5198c4082472054168823705ce19dc42a886b108d031e003866f02320794196858d0556031c0a5815f13ca3304b138823135659d42e88292818f031c1df83890b7904660038119102a0aac60a81230781046600386a7182a515c66040d18cce001e2b3828d000e02cc068936f000e055c0a982ab0eca3182068ca6108ea079414696f9059a001c9b7815702a604c44e4862305560344c5f8271077653543f987f1073620ec556846f2eba0b4426c98dd0e0a04647118e3d1c0614dc73441198af25be44f083f1219a12b4855903b1d7e3f5485c8119179217145804271adf2278423b92f3096e0afc1c78e3b1c7236bc3108e3d0d3e1dcc219827081a35be416689e114aa30a40688de288eb29840f2828d2df20b34003936f02ae27840a18153026219841968a55055627944e9860b2eba1c141dd83f1071e03445cc852f0ee61822068d6f9059a27840688c29173e38e43b984748c175be416689e108ee4bcc068838f1732182434f87730d021fe4b4a95da8c1318246e1428d800e4dbc0a9828d16160a8c9d187630fda316c18487230ace182a391d2c70359182e3eb800726de055c0f2828d0ec64e8c3f8839b0286054c17f803509e22c2c1518c5b21ae0bc41c7813113923054abb86d108ee26c43828379147a4a2c33a877116e61c8c6d38d5f0866182a391c1e50e46309c3de875712e630a425b88cf2fb11f5e14687632746001c9b787f10736050c0a982ff006a13c458582a318b6435c368866d14791ef697e87228c17182c6ea47239cc2364c6e48e3d17764d3c86c460b9c16369c707940322b90a36530800726de050c0ab815305561a9c60a8b3f2eaa119c3678c4b0fda0a32304cc431c9a397470e8a53196d14be23a87f90bd231b465344759c721a7c34043f19bfa32346f18e010ee631e219fc4750069012e3a587450f3a4f92003ca610ace4dbc48b81e50096001c62a862707e22fc4b7c833e87e3189c62a81e5310a02ac19fc26902620b345c180ff16ea0fc449f82531145001e9b780070096245c2c782650296057c3258aaf006626c4b9540ff84d22922025c661000f159c07f81310096205c48b8b0b072e217c00381e5067e0aac304862718aa5be416689db07ce30a453a86211d5d0cfe0f2891700962c2c19680ff102e0e5c0a5815f06ca0b0c19f8a8f12ae528c90291d0865b2d8c5028abd146e2bf43058b3a81ff467c025c007122e4dbc196946518aa04c40f282ab01560b340258b832df21ef45bc80ff08ee2f4c3918bb2865b4dbc00389170ace0794098832302be052c15589e50c56625c61e832d310a4e8c5b98b8301fe1ef2003c2ab000e02ac297816f0c134a1c5bc452f922e001c9b78a610095034616689db176a30a43eb8e3b1c6238bc7058daf18661884523404b82c613ec09882cd03ca159cc428a5519321a3c1ad8a74800f0aac2b3891703ca19449cd804b0e4e05bc3b2989716f2619cc5f96ad184a318c0a59833160a1f7c4f285b315c226045b18b59164e001c2488608809729841558567122e079402581310296057c19189e523761fcc5b88c3d0a5e26aa025c6510556159c0f283bf308603443f987ed09f60e2452795070d26012a48bd36f122e254a562c8bd08ca498a48bd1bb073a0e6c3f98bd50ace46ec1cb839b03ca245c098832316dd245e8dd839b0fda4dec48b8ac51179254e0b18b3e8b0712f44a98582979320e420088d718d5012e06780db071a012a347c7f90d1e2f4a5daca75190a31d4bc684270b52326c65d892309ba562a53ad715185226647188e3b1c1638e44ad95908d1f1fe47188e3b14ea382c26e8e9486eb0e1c3b489eb0e2a0694347432d97de2f345f58bdb17be2fb42c5888285a30b44196837496eb321c63940ff988209a41f8825301fd160e3f4858294932e145e68b7514922f9a1f8c3f1183929567388e231b26394c65e8c471cc229546e4436788660d9a5bdc03501b650b452049e1906620bc6e3417386b618a47118e031c7a05cc7e747cba1ea470c423404b81b6037450289e1146e2d8c5b487a30095145e3c387cb0a2e1d125b9c429083a308a5b7cc1519864a1a59fd8ab18290466a128c6d02312b162418c14936b30ac5f74917862a45ac48b47dfa2d62bd4423473b8e76322a146cc15051a62acbaa846515890c8e50289e1157a2a941918b3a8f7b31fc5c28c7317f60c8c655470f8a121c3a3dbc01f003a1e743cd831509ea1d2a3a4c36f0e331d1c3a486b309e9088e3ad87591c4507963de8b0b054600243b198bd03c900de1bf830d04460564429954909da00dc98942238cb6088ca9c44f189e21e6c3a244138ec6316c3a58747003e1c620f2c7bd161600243b182ff182a0794240848916dd07963de82a316160024abb87050ec6305423b90c505fe2ed402b83bb16e60e6c1ce86cf13624a2c3b8879b03ca2e5c3688379147a19d433c881f14c6104c33689c8882704c4412898b1322247c42c866d08251b4615186d1167d07963de8b0b001230541518bb507760e6c02b839d13624a2c3cd87710fda1fcc3b182ff16e6) (ReplayFast.packedGroup 6 0x3fe5ee800480e3298403884b1000901c60028011000a19ac0f2874d085e5be433084f901fe0aac5cb89a902360f04c73847702621a3c03840ff83ca0014217832d01fe09d408cc1e5065a5be43a6800510260aac8dd89a908ee0b041e095e502621dc403887f90fa61a0471d40ff83ca0014217832d10260aac35289a901ea2ea49b740f5800a0aac8dd8389135103be4098721236e1e3415786fa81c722c45f640db963e175205fc61b233902ae3ac8c6c800b159c00240818ac61232023c5952c4d00de62a899b185224bc6b68bd31c5e38d48b68e30800f1d443b98a10800b5d8c0238005000e00dc05f8a61000a001c95d80ab006e199c32d81c103ca32e43a689e1008e0aac5cb876b010227c43168131144e1b1c23b82bf2ef502ae0238007000a00dc05580bfb2b616b2055ca61000e02ac0a7813103ca1d3401b80052576011c0d08357136a2dd4077977a81570014003865b2e460206155876b15420efa01bc007000a4d8c27b865b03820a8ccad879f015e01a401b85f2808f00145f08007800a001c3b3804705464e8c4f583870bba1fb43f8839b0d7e145c1a64049902e1732023ca61000a001c0408815009202fc023814303ca0aac07a872715c60234a168aa5146e0d9c55e4081808e02fc0a18007000a02040558623139203d404781e5055603d43938ae3012250b47ff8abc817f05bc0034047808e001a055c00729d20012040c00726820012023c0050ece0aacc398080800f001c002817b0546001455b80aa800f2984003403d940a2c5c55e803d1675001e0238007000a4dbc0a980bf000e4dbc002804703ca309c0a98131037e199c40a82cd05561dac8dd87f30fe21b1c6008b5108ee32e407180f1019e036ca168aa5146e0e342198f5881e336bc6df8d9b0bf60afa05fc64d0bda4204462404794c2011a050c59f0d8d015e6d78db5275a36fa023c007059a00140f282ab025a1dac9b7813102a6050c023864d00ae32e44f08661139203c44f286c708ee0afc25b8daf1c7238f471d862108660e543b988f680af1934353866109de07743118196808f001c9b78131000a04b416681e5184e028402389c9185211a46d78c331c6238d46f181d70ac61452023c007000a04b4050876b05560794329804702a6050c57180570d8e62044f2405783ee04c416684772f6203fc02b8071984e267c41c892111ae31acb4a85a680af0b3423b805700e25ec40fb80ff026202fa07fc7f91b5e38e47178e311bc612446288e9a817f309c4cf899b107231b4490893911ae1dc49458a7109b20bc4beb979d0b4e5f6460940a183ca0b342f88c1508ee01c43ac8057988e394c6e485091c7a364c73080571c0501c61668c7318fe2fec6468ca3194e32ac2198057a2ba075c30f4047800a1dac155937504661fcc3f687f107360e74240848918962dea003c2ab25ce00140f282ab156e011c40a86870142278433389f10cde001c1f3807100ad02861558ab7182a1a9ca2b84810912168407183be808f00141558ab70ed6079431480a1136a011c3438b7507da1d6400285ed05562adc0f282690c520d6c16680bf13c2038c1df8131049e03be4f087590ff226644ad81db1c9a36d413d8e5081c71dac3f889ab018f122436340bf85562adc60a835d09120e641df404783ca26d4134862906b60aac1668c27000e1d643438047049e04c4b4a83bf282e1fc48ec40a183420012038c7592ef6038c3fc87090ee631b202bcc451b8e397c71d989317d901263e588430e45001ebfc8006808f09a44da82cd184e001c3ac8c29049d001e6398c7f17f6328c5c28cab086618ea002d763000a001c0238b0b05464e8c9bd995b00ae1fcc3f6839b068a237c16882e704360d041bf8a41088e4f8c11f991e808f159c53082ab00e2001c1dd87f1312e01240f2934d07361fb41e0814702b204c4bf0874d000a27c4138866f0d8e20ec168812311322f94023404987761fc4c4b81e5000e5f844da934d0c4e0f040ac80bf18aa00141dd87f30fda293c1cd813113c21d34b7c8579009212ec1388bfd0e0a3afc8559083284a2e7c310877318dd01c653082ab000e19549a481e5000a001c9a683bb0caa1fb41e08159028e2e2c1cd82d1008e1a4c33380710476063c93d89e12df228948a493bb0e0a1af408483f102e500160028815000e028458582a32746656c3b182ff0ace001c9a680ff000a0e743f98c15058219c2050c0a1000d011e41e8047044102861558a6d1829001607f8007000a1d74a6e80570d96160c1dd405796164e8c1948374800b03fc063800703ca0eac2b382ab14c21d7c60a86a7172e3044a2b8c550c5626d41e083bb315615e427880572eaa119c8ad8a6d19321fb43678bff063e028425d8345067228f42678ba3174a433411380051faa3c4c44f83c9034603bc8f040ff952e001a023c047276a0b9a063c11b000f5d8c00340b39c5e38e42488de2800f001c33780ff018e001c08c80b3015504669bd813127460a8c58581e523622df419182b1187903fe06393a30fe20a8c58580070826435c184876305fe1b44068c3850591031e003866f000e031c0f28c891f9a0cb440a82ab02de2dfc3b28727312e015cb5687f119864bca063c56714c2001c337936f17060aac0f282cd01a2046464b89e1018e15e4003832d01fe054c0a1814b118a))) (q (q (ReplayFast.packedGroup 6 0x7e6565822680830104006414b8af220c44198ec103f236da020ce751d7212e4760403b808200ec138814b0cde1e7c004875f0d4e0c0c2429457000a207c0f483092fba19a433280ea829700241818041090a052c138c0090ebe1a9c1818041317a4314240803b2b6e121423b9457000a04ac1384233861e07a2095c4ef03ba018418680350b364ccc0958f9282970014068c3f91539011e2cc828c8083011c0a5881f00820024181803b020e052cbaa800522b60ea43af9457158a0c24119881525e6014c068834c84670c0c8ad80a10ebe1a9c119801f196508ce181915b2eaa26c44a5404780120c0c01d8047020f283402981ba808f041c0a580092aee0c0c35380052eaa456c1d4804704661b8c58f86a084670024353810702960c0cbaa800522b60ea402380090d4e00ec1af8009029600145758107103e0a6431185790465041e01d800906062b141878009020e001413a423b9b3a2b2c6cf414b8076002418186a72b6a28340a5823b0cde19846b8423b8bca120c00486a72b6a1d7ca2b88bd020e0c346338957006a08ec6b8828d902a5f3cb13423baa0e32cc090414b8076002435395b5141a0a3411d8b1f0cde052a11dc1c1000a00241818477218a0a3414c866f04750a8e12080ea85331d7c4fc428d8076002435395b5141a0a34083c75f0d4e041a149c78731824a2a146c0050076002435395b5141a09d6575881f218a0bf41e58c95192614fa01dc0092aee1c7401d423f9032277201dc0092aee1c9c01d4227847e383201dc03b044e1fb43f9800500120c0c23b875f0d4e515c40f8275090212244d188e521d213bc5a9827084eb00ec002881f051a00ec002968d00120c0c23b881f05fa0f2cb258c952bee14fc4c587e3270500ee00482270fe61fb4353875f0606122ca2b84831346239426c881f26ce11dc00281c1007609d43378a631ae220944c583cb192a08a4485897884eb1fcc3f686a70ebe239445e84f501d263d2113c275044e001440f828dac9618042f597dd0cce1b4a13ac22700121a9cb898d7104a71d7c9d54227844e002418184770ebe1a9c0028275051a50d4138825309de077403095210f36435c42587bf0b010a3613a8227000a002418184770d4e0704146823b94c608ea146d6270b2a09c213ac22700120c0c23b80050cc209c640f82fd0796592c20695312bed094e3af83030d4e215c032851b05ce435c931424f9582259a121c1230eb22b2c648423f82461d6c5b541bf8ebe0c0c353975522b606fc3ce87b7062a2ffa11dc8251316264448588590012207c11483cb192a08de4bc81b3046b13647ce4227800a002418186a726ce5a343af881f275615e4113823385fa08a41e58c950ac23b0429f422780121d7c2d7421ba5164e441a641ff98b6090c06a831c83ef292c20a41e5a9261aa44de41c18e0a55dc0ba41bf94e24a2c18a80e9295d046e08d8c770eae31f20dec0a30591068e18681e8832f20cc76084bf1b5902863af86a70141063e23c917682f720041e6417393ca16720b7d457028d05ae06995ac82c70a94ab5869a82bf184c9b8415dad3638ea0acc6ad3291054e3ad85872da9053e65d8ca7171e328a0a5c6a70ebe204c3cb9948828f1e743cd80ea82870bec096d28d28a62842091c1231c121d6c65041238eb21d5c647411b8eb61d646d241199ce2388c7308e691c7a5d64701410790261e5c58f877f22321c0a07fc1d70fc903d614486be81e30bc4077c4d924c5038e638875b1ab901c634f81d70641015e0eb858b064100f611a810680771fc43af8cb5060500de089857a80674b241ac40298e0a15b40ba40238446326c3ab8cbc802f1d6c3ac8bca800b0aac8a280052b06298400b866f00522e5c0028011000a005c019802300524dbc0ab81e5006e32e401e81e5000a005c019802300524dbc0ab8b73184e1c3c0028017103200a401b80570fe6054c4d5849f149e0ee40f280231972055c0988b73075612c44d495e5183211dc3d0884501e20b2403f803b0866353425b4057800a054c00b978b118900de0a98017000a1ab43cb8b1f086e2ef4b014029802e19bc0f28017000a00cc01b805703fe0ad4014978a80af00dc9b78163000a0aac2588c1a806f07949b7813102ba0c8c07a40338cce005a014c62d17a1008e39091b70cee19e422380d5034a53943c84017800a560c5308005002200a45cb81e5000a00a403880170c9e070415a86af01de0bcc65c89e10e9a007c40980330b3a008c62a977b26de04c41dc8005175a26a2014c005002200a4002801726de050c0a991bb0fe60e6c1dc98bd135220ec4d88aac8053008c002801700e2079431383ed005203bc33984e50cea1fbc357883b29de05ac323402983ca01c4011977b0ff22dd41348c550c4e2dcc4da80ff0eb22784071899f12424dbc09882b900ae076c18d82fb132e4022011c0171f7603d200bca6100462e5c0028011002e03fc00284b10231005e011815726f600a45f0920d002e19645db839d05324632014c02302ae046c00288130d5a1e5c21b8b1f077a6524b01895910760b042de4023800a048c01b839705963a041b280290046216a01bc00503ca00dc008874c806f07940388005147e26d409180ff01c61d44bbd87f9184e513c01b412380e2048c3158976824703fc08dc00503ca0044258832d01e9) (ReplayFast.packedGroup 6 0x164c3fa411b8bea18341fc8b9080f7005c01d80050382207c149807b02360f941ba818d02962bac0b98227242105ce1fc957e8297205c1cf843d32ca0f8c0b9849882370a4c03d8005002e00ec0e087f728ae0c0c35383c90916120c0c68227134a20944c588cf102e2aac3fa8ac50b56255c178828306260c9c1f08aeb029610c44b3811b25320a3203dc293002e00ec00281c106a2187415c845904ca2efc57583e5031a1fdc233898312c221641fc80f92f7a01ec46e4467977e09d222cc2b90526111c01d42b984a6005a149c017007600140e08375031a1164113846715d60a4cb53817b0e4a279c9084293802e00eca2b83030916120c4d282930d4e0ae2233c01700760dd422c881f07e9089e1fc822688b33b6c00b43e9887a0e7c40b864b155611ccc1d986282e70e7c0b94279902e0e7c21e83e9152609e2223c817073e10f4a569671148110be21e89e9092d104ea1c8af687f71fd456c85b887eb205c1cf9965087a52b421d85550cf605ce2c7961d15565bfc0b986a909160e721f8c817087a24620ffc04f03fd0fb6392968c8793515c1818b2307190e769d080e10c6218aa1bac61306e90d5e2c6861311150d46328940706ad0c9e16187ae846f2f645c08327178d01061618350802f00ec00281c1046e010400b80d107ca06341ce8aeb06890e761f2818d2dc60bc41a295a5165621741e4427595d6484200bc725002d010611b80170076001413a85e500820e74590404184ea00143008041027109d600282370076005c39283e507da2bac0e086670cde09d21f6c66f092d010611b8017007600140208f1487cb0fe422c42b18fee093c4c588250fb24f0a11bc005046e03440028237031a005c1f290c5060611dc0e087f707da20944c5899111f60f9c1fc82b087db001411b818d002e0f948628aeb060611dc0e082ab8fee20944c5891f049e2b2c1fc8d1b0eae33da11bc005002e0f94862830308ee070433783ed046e199c1fc82ab2932342a1f6c0050cce04e211bcaeb08ee08dc3fb968b049e262c41287d904aa049a127c91f049d08de11b8925132652641fc8d310eae33f211bc4770cde0fe411b43e781a20f9c1fc8ce51a1e33d4aca8d0a87cf38b43ab8e0487cb041c18143cd8b0e28821cec66f03121db452680792eaa1bd4c898497079901063b6832d00f21b0cbaa86f5073a01041e6d3190d190f2621295b887371c9c5b2427187f22e520e9c6011e29005e00b80052d1a07040e98c9704e204e413a866f031a0d1690882cd905e064213ac7f702f6266c49292110ffe0fe413a8c0719da1cb41664271ad1a1984333817b031a034413841d3802e0014b4681c1103e073c0df89c90c4606340e992110e4e3b1a0e9c00513cd06fe33c8677037d073e336866b037f1d946308727068a0064504418d90021ffc55c417b87f25d3209cc81f2fd101060c48617039d005e40f839b000a05ec86286a706061d7cb46803b0382319cbaa915b0af227c431680170272110c21e8315037e2ffc337804d00820aa209cc0052d1a0e6c0bd881f218a005c31689f10af2059413481ef007607040c682a91d4e3a247548b6d1d21005e40f862d13e215e40b2828d07f62cd400b8138831b205c0f786a70606515cabb875f0cde06fc1cf87f525e60ee402697df05b604549b9818d028d05ee01d81d302f50b763539457062a167456241d3860610f42219755062a2114538417b903e0e6c01d8817035a0c0c23b81ef0d4e55dc3af80052d1a319c37a975522b615e41de89c90c4605ec16e87f3189601340e98b3312aa327a16ec4770076205c0bd9755000a4bcc65283e1009a0c5416d8f5b189a2f142248c4882f700ec00281c1073e24243fa82dd0b0a01041df9211282e05ea1dfc3f905190ef69b2839f077719bc0df43b991521d121ced84b0c2e0b74c89439b832a00ec181915b073e205c3338661014105263f7814932190d6e64b835b12cd0e6634f8a0a872f16342418b13071b122c0f0c48303c109964d393872742119413243758b1a170c0c4981d149a120c4114367824214921b2c6c70d920b6c009435d83a61c5c0e4435b87ea1aec216884e86b31c7485b4357a06e15a42c6860f024a2c4c0b0434585de61a402686c8868306240e7991b009a6042196c1890c2e2932172c39f29250b0616e81ce8573205c555413982723eaa15ac81d2ea24dca11bc2c105c9065633081be807708dc0ca803a846f00ec19682b9060611dc3af82b5000a070440f90c507ca325411483cb317a08dca4c8a00857300ec15c832d8ebe4bea15cc1c1000a0ad401d90c507de0ae418184771006209448282aa856b00ec0ca8a970075038e15a80e2865354b41554323932221644c5891f0cc608dc6d58acb1b610aae4c5891f30920aac11b82e4864319642458483135e00d42d981e72c15009eada802686370a340358d2284871d5c12142ff9b5a2b2c6d942f38cb201e40a497ba85cb2bcc68742cd9a1233ec6758479309108de4c888591316242c11b42c18eae0aaa146c28d18ba1d6c68042b9800a1e0215ac7590eae31920cbc8330bfa065a158cc03311e3352155ccf52a6a33e20e5c1cb00690a663c38a70851b1d5c3ac8c4e84eb03e46878c0b1a0234ac58d8cf080f701ec674959119d901ee2fa855f00f6345a138cc972421089ebcb86072e65)) (q (ReplayFast.packedGroup 6 0xfc9cb42dd85963a02082c3a105b9004e082806525f2004a0f8d4a107f207c486d8c52877b0fe46938c592e3a34c2112c65104be054411283dc8777166438940a78ae6029c1c28876876714ac100436b902e140c0d68a43088a15ba1b2c03512ae0d421acc76325f50d461d18181028a0124443434987f233f2196c62306ba2c2456984a905e90ca623f954909da2e820c2c44503090c9e21e8908844300bc1d082c33041047e057865b2762047c11043238ec203a42748ab30ec213a42a489d88637586c8dc43138a8657aa08fc11f30a90c46419841f12cd0c264188b8c85ff187434d424b90620f62031c4ef00de092c3f7806283e700c40f9427784ee605c3c286ad05a65f0216ec2c3235907fe0ff868c857319b40a394ad0cd62aa20acc8170f2e0b2c0ac42ab8c5e4462149c3f907e6331213bc75d0f0509d61cf8aaa84e3026c26e8f8684c30e4c34c42438b1e19fa11dd45708a108de0188b5e832b462c0ca422f8fde11c20fcc591110907a63ab946a83cb195413041e1906223b20e7c83112d907364188798837f108c24941af8ec607a20cbc6a516390656ba784a282f708bc4554149900209da09bc77f0e760c42085c95d0e6501eecaf94a2802f005c008803a80ef1804ba9404d87f20c6a01dc017003200ea020c60108f20ac200cd5cf0e3a0d6416596f505d6042c1b54017802e00642698019002e00ec00281c1103e010424d8abf0ffe01dc03d83031e2a013408d88251322254442c817a809b005c00c881f000a010424d807b02920c0c01d8077077e2afc3ff81c1026e09c409b96b9138e013204cc3f92f2901ee40f803b002e00640208005093601dc0e08f1500f6026413881e10235026678a8abf0ffe20944c8895110b202640bdc3f907fa21cc11b826d01f1026655f87ff0916207c24d8483134a0efc0f081e5138e05ec908407b800a006440f803b0936099203bc76530ce2de439396ad0a062d9424189af0c5619b414940418032005c00281c1231605440c680410606038446a89e7145a05ec2f283488083006400b918b000a010451682268083001400c8017231606340e0804113ce28b44e388e7009b05cc90840418032005c01d80410cb20544c21848b28ae26943538817194a1fd415c82c305b9006603d8005039e013403d8019002e00ec00280d100ee04e203dc019060600140e0881f0fee01ec59089d1157e2de43ff83e5104a262c48f8f1508f2093c2d483b301f21a5c3b986ea80f700641818017007601ec3b680790d921fc43f486ab194a0d4418e827504860d1c16d8a8c80f700641818017000a07044f3807b138e239c0b992110fba1ffc1fc8ced19fa579c685407b809a001400c830300760704223819480ef06241968617096a1994363857d105901365bc8019800a00640e78019002e00ec00280d1009a04e200cc07b08ee005c00281c1103e006459089d1157e3c540d787ff104a262c4c8891f10b216a403b83e505620ecc07c8b3d0d2d01de002801908ee005c03d81af03822afc3ff882500ee138440f83f9065101de03d97bf002d0066baa801700f61db423b803b000a070400c81bf035e0f94189817304ea1a3404a80a3064e063403b8825126e58644c5890b123e14440fc401980f61db423b8017007600140e0881f0d4e5f1404c81bf0af200640c68623104a262c4c8890b123e21640cb8077106e08ea03bc18d00ee48420cbc7e30b46065a03bc18d104a264447d82ab07cd0066abb876d0d4e5f14a2b975522b619bc0f4830900ee60dc00c89b1108a4a2a00cc677003106fe00b93af00f7001403d89e708ee005c01d81c1037e07344e388e7027205cc90887ff0562074e1fc8d0a839b073406881cf009b097c02641958cce06520e6d6e1091e05cc4f3847706ca097c050804daeaa185c0c48c81039a0134c55802d114d073e0e98b20837f01ec00b800503821d94bdc81cf037e04e40cac48f02e6279c050c18d242101ee0ca8005218a028423b81c1077604e4247818d104a262c48f807b242220cc19182fe832b02840ca436596420efc15840a1903e0d9400290c50d4e1d7c23b81c122b604e40508b2113a22afc1df8f1529320ac44c58991098e242c42c81228143005c01d839f102e2a2421e83bd01410d9654b801686a301e4354876d2e5210f4cb289bb01520d941a6432785920c8622182c72fc50c4e40b843d2dc647a452041bd8906122c7dd89a5142a2794555401980320964c414077afc60b6c0de80768573164c40b8aab07c260dc8c640998d4e1d7c40b850305321e1c0d68745087a0264454939b31e90a4e3358279930a0f420f0c483091616343078b1303c109d6015808d0d19079e1cf81e702820604871812e84871db403c86ab13ca02a43464041a8ae0c0c241848b134a1a9cbe28041064108ee49b81f9024658620fcc41d0475048e46396790ee262da03dc123048607e200bc03b000a070440f87f7002e01ec373849b04ea09c4132827907ca2afc3ff949913160a0cc47866f07d22e22141c17b2422125c57542798076005c03d8005103e126c132827504e207043b287270e4a0fb45b289e70c563b1c1544271800a3c54306860704e109d6002881f00f6126c00b803b03820d440c68f15023619b4132866102f63b6c1f2827904e9099640b83030d4e122c24189a517ae) (ReplayFast.packedGroup 6 0x18c446d40df8d4e037c38e8b5a81bf2b5c00a40138ed61a9c608806109de13a48478ab106e6004ca2e407580ea037c3fb800f0132097408283f918ae0e3469389150642336418a883301561dc43b98a7101f10976b60800f044e0fe468a8c5710021d64afa9211132220c441984e310b2347c66c875f0d4e205c301839f0fea1dc427483b8802b1a9c242865703865ca41568957002a0ca431840df80ea616c69686ef04ba0e3473180df106624546df438d8e3a006416582ad13f9037e6588d2d08561d643fd87a512ce25cc377825d020a0dec38480df272e02acad4803f0ee2245419086a7062a4f3a12eccb10eb210ac3fd838d0c46272471a825d207a5bd400c8a2917ea36fc14795a9066b0e4c25d425d86f6392412e85870eb210ac731870909220ff4af383351c310ff64178eb9182256a219ac37b0eb210ac3fd9417272e02ac23b85570ee64594ad4425d8b0e1d6421587fb1cb620c4b45883903b62b0caf3847711760ed461f8e19066a196c3b5809504ba14cc3828bce871b205c724838d106220cc4178e5b1b7e56a42c7839f0ef50e363fd87a5071a398c38e96f5099a1dc401f851e871b1d6421587fb0f4a20e445d896712e625341bd870904da180c9cb95a90ee200fc35393cf0806070a193c3f917250bde0a88957308600542dc89a515f10b9638e86a51042423212bc4eb0201085e7178e3b1c7207c6384840480eb1e94c2d8075042e1d643a8819103e22c8c1fc83fd16ee0b9414641f18ea206443a78607001e158c0ac818d104a264c4a38689001e181c412899110b2158c3ac87a507f207c422a828d1762095a10bc607001e1fdc2b182170fb21ffc15a8acf08910ad681e96f5091e2f8a10bc607001e158c4128991132621644a387b908aa1a2209bc2cb11e2154409b40758ac61e94c2d9743102e01d481e871d0d4a5bd400c82cb0a7a61743b88a29053a0ab42968cb913c200d424f88210af2085c15a87fb30563ab215ac9e10f4a32e42b1896712e61ed428f8ca7142611542f78a84842f3b0ca124075b0b6158c3d280750eb2008c65c84a3196e085c38482b5194e2c8c172c915020a0b3e2608035169a122418142b58922095c3b882ce84af1a9c94581dd09b2585492d4075b0b6158c40b974300ea5d046998c5f06f6436c4b9897512ba253c12b827512ce1f443e995b1056a0c9c48a96b9056e1a9c36c877309590ad6ad8858d18be1e94670827b01f22c8c1e48289071a0ab42b681d905c215e47584275906220cc2718d2519c21a9c1724257b0b601d462f85632e82436c4ba892d1a66095c68e87d50bde468203ad85b102e5d0c3d287fb00ea1c242438cb704ea2d3c48a83211cda370c1c9928d0862290213ac7fb0ac639341808e5d04ea2a246219533029638e213ac5630ff617bc6e1883323d901d63fd985b0ac6205cba18075090e32dc1bd939705ee20c44198e6d1cba370c3538a89073e24546218aab1c9a54cc71c40758ff6616c2b1974304ae01d41cf843d064e245415b848d0ee612b435382b480eb1fecba1856300ea27849cb94250ee65c5a03ac7fb2e86158c03a866f0ff6309ca054075ae86128c63f8105064220cc18a80752849095ec2d974304ae5b842b184ed13c21dccb8b939684af616c2b188172e861a9c608827504ae0e7c21e832707c61fd415b848d0ee24a2c32081b8891b50943d887e10fb225c20dcd28b0a9a06e212bc563091a17bc1bd82571b6913b62b194250f621f8441987d912ea36d44a795c4891b0dec54d4275ae86158c65385ef0602124492d844910663ae463f82750c4511262b1848d272d100e17890a6842f179410b81f983f21ea45aa9928864b0e4c22483250806234449694ea89d31a9c0ee43fb8b1e4e8454c8483134a0fea272c2392f621b0202cc39f00b1090e2c7864b0ebe1a9c55582430416269202cc6c10d86016445044cf890212244d244bf891616ac2418a76897b2e646e38c451ca2098471d44bb85f620cc8778449251906763ae819d0f8d08ae1bc822a89735044b6844b7994604ec5fd44b1988e06fc73044a791fe15e21d0c66707e10b76165800505ba4f5cc6f82ea858704942ed429b87420a6a144c3a1058609fc1448788891b1154aec41378596205c0ac88f10f2e1d8c8a087ab026d056e1fb84872b0e124431585f70dde195c0ad81f904d21b9c253825120310fde68e83f717b5121e5f583f71a65056e0fc89af090e056c2df417985961c840bc86790f1a140c50482c90f9a043424644adac2603e2251cb8507ee317a24cd7a317a50b761d1811d05b9125e2128a7a88eb17a423a442d90f633842168c228927124c62f842119c1124e215841f18fd123639082f8880b10144db4323a9020c8c5e1916488ff36d4be18e5080a3161c0ed8ac302621cc4621404580a20112234c5872d12076a0a6ce3508d2378a02dc14d00b511d62c388050a6911c6359871088df109469644698e5a30ca233c425089e34b41378d0288b310946994451884a34e2221c833105e3724be18e70884723cc202c90d04d90fb669695671a210c9e40b832687d345cc43e403f807e39a44838e0287cf0a2462d429b85361f12080c65702023012150c817054212f21f2ce0f092238721a0c1050b1a184c0af823706810f8672e8e1d1c9a157418043dd9b7634941c9840487a3))))) (q (q (q (ReplayFast.packedGroup 6 0x27543b2872709ca004cb56805b138e181c007985b157e18ac85e849100fa0aa200ac0130c0e003c3fb807510e6131c00a838d122a01340b9814f00ba5ea40e389830ffe21641de405d829e21cc48a8173001e1fdc8c5866f15ae0a0c1ad87ff12e60ef2026c105122a0c8418a86a716461d7c9318a71273a170c167803b271e0b5c025c8452fc5005602596e1102e012c21e839f07c605b403a8013207a003c30394a1100220944c48929132221644c680152f5252ac24883bc8097004c03a94a1098e003c0258173029e0172025c013001e181c03a94a1100220944c5891f131a21ccc2d81370d4e1d7c60880150c465ea403b81a908ee04c42b6830305c6012c17a831306b900563af84c710e61fdc0c580150099056e3b287272d5a61cc410803482b31d9439396ad218a2c8cc0289f50ad9053e0c883f90dc901f60c88755226900ce019862b03f100ce12e86ab16b5004e03a985b002639a465887650a06275473187272d5a00cc377805b0cf219dc5b28189122a399c0758a09051e36fc3aa869f00fe17e43e482fb12621dc439981c912be04c41f440338026616c03a8e6913aa398c72488050a0634b4658842b0ff61d9439396ad0dde016c18b8e67105e1d5434f80332d4e01f2019c9d51cc6399c34f8755105e1d9439396ad1c921244402842b0ff600cc03ece3502ba11a2019ce5b1cce27543b284e5202609741fa8e1909f636fc26e986e802701d4c2d8033002634e433787650e4e27546998d1d09ca17bcb538d110c460b92009c0330cde004c9cf80130a065a9c3b287272d5a016c18b88170ce605a4254985b02a201f41cf843d033e0f8c50480eb030217e403f89f72ac627ec2ba832c80fb5d0c3b28623139227849a4864d2df201f40a78e2f186e056c707414fadf227843fd89671282053c70e8b0f1885053e4f087fb0922201483c95f90c4101f625b814e80b7205c0d68299087a45aa009c66f00ea616c3fd8cbd085601f471e85fb1ca6161c0098cb91ce220bc02d81db1b922a24ad940139ca6188c71e85fb197a205c3af86a702b239bc6088491032a2a246e48013007e15e485c4013982217ec2488eb90b0e10ac191801308ee0c94a0b4195ab660d9c7d3407d8cde163c03a985b102e01f47298871007e008c2f7818b1ce220bc9e986dd037a06520c5c64b0b1e205c3af86a702b20a24555820b18220e8c1cf89a5067e1194472415b8eb6080a0a8c9f10c5a062a0a0cca3194e2fec1308c7e80fb163c3b581f9090a18acb9480e1032a0e740aa8256806701d4c2d80331a721c9c3b296ad028254b42f798672026347401a89a500f9050628189d50eca1c9c69281411a22054433c8677141217e438a856f01f25d6468141519a2234cc68e862309ca0b920a0c9d51a66205c3b287272d5a3494c33901312ae00d44d287f500fa1a9c68e80f9100a124431f8d0304ba056a02dc39308561fec3aa8401076a12ea01cc13b1ff6461401c40338ff6616c02d803302ba05440a096d282bb17943b287270a0627c44e486790cee062450480eb0bf21f2403f893103a100cec2d805b2e861d9439396ad0a0627543fd803319565b4c72e814102ba245433c8677062a36ec50482990f92397c3b88755073105767188e5d0eca1fec722862309ca20142488eb9217a57e423087551cbd0506ba187650e4e5ab44ea881730ce404c12e8957006a18c44d282a1043e06041a0878b07c65c541fa899903aa10c446683dc8067616c03a805b2e861d9439396ad0a061fec418815103b200cc0ae89150cf219dc5b28315141203ac12c828f055a0a642fc807f0aea0d74b7c8131028200d44f29761071e0a020aec7650e4e27543fd83c32cca188c272815d06a20c148c98e0f06d60ee43aa8e5086a3464c1728cb71c3a0dac1a883b882bb20c471c8e2f100a12442e390bd125611840ae896680671c9c28180330cf219dc50480eb269217e42ba865c806720c43b289d50786599431184e500660f3c61b830515861d6c3aa8e0f06d639421e7c83123260b9465b8c431c3a2b0c1b583518eaa39b2172c805092253348bb84c3217900ce71c8c331c5e09442488033203107663b287272d5a140c4ea985b0c5a062c0ec86790cee08dc5b28a0927ae0ab45a685f90e2a1f244109393126222fa0ecc48709461d9428183f709ca0fc424886f3062a0a6483c82fb0959062e24c82690dce0594acd41518eca1c9cb5689d5102e619c8098957006a26943fa869d00fa05441fa96c906a105463fd848707ee0fc40e683930de501f640b86790cee062c50483e3108a1f2202dd85b00ea1fec65e8e61085620c4438805b0bca17ec2f78e3d1ca6153c8c5803f00461b748c7405b906232f421587fb02a238f42c4822305ca24541908105062a016c01195e71c45016e6e48105197a0f3c65c8b23183e07645a6807d0912016a1e7c3930b1220c421587fb2d16100423b83b5097639c45918c1f169a0c0a1dcc58910625a2c8f6889108ee0f3a172ce532326388c3b5832905ca39ba194c589100a4684248892b125a45dc499894308ee0f5a111ce3d0dba56cc7fd891f12821a0a0a8ccbd065219640a8918b3086394c2c58223234239bc1b9c71d30e1088e418892b125a24cc4b389430e9e088c24283d6865320c465e86dd188e408c711876b01be32e4374425d9042) (q (ReplayFast.packedGroup 6 0x161c2f4847915a10566c2d8159001a37543ed895b02b9058e12f86550cda0e7c21e96e1082a079c3af81b082bb32346cd827b315a38020acc0230e1205646538e0f06f6157c9cb88310cc239120acc0230279044632a8ca31c5e38e46f18e0b0e12157c86d8975129e09b4c568e3a817f00cc009985b2b625d0c05f81a1004605640888ca71bda383c61b870908f2157c86d95891db905666fe8cb700ba3874621878f124504462c3880502220dec09e800d1baa30bc4cf836d0276248414783ad0b4e43e423b869f0606380209ec4910e1203b427e8137906219847094111991a326c2488520817f56c4ba18ca31c72378c3ac837b0e1202fc6d781a1106660fc70540bf887a1984a568e310ee220c4055405b8026616c01984a310e25d0c02d40b993a2128c3738165026a02e202dc3f70932121c3ac95b12b0e1984b69883101d900ce00980bf006605a4393876530ce5ab4272901316860fdcac384870922128c39387652d5a205c336866b00b6140c1d087cb095a15dc37982fb20f500ce00980bf006633cc62f8d39002a0dec088881b05961c74b7a80190d4a10e45ad81a72dde1dc4147856d1a064ea4b1a80f90abe187437987b5272a0cba088c013017e00cc62f8d3906f6005468e8cf32e8634ccba081110c3a07e468182250abe303486d809b12e625d445a890b129e0cc4286826d05e2136493180f88223004c05f80331a3a34cc6798d392e82317c0d08d030abe436c4ba894f04da094c2564033802602fcba1803310360b2c38e80190d4a10e40d396ef051e0ab470a856d0a964ea4b1a838f0262187437983b710e2128c25688c905f622dc4b740338ff6004c05f97430ca20f0c40b803303321874516866103f2058c01193bb0222394c7018e6f1cc22014248858b00d612c44968dc90b9e0e7c21e816d07c504460119743026e310c72e8831022104deba18137027a329c6f68e4506f61c24418983e827b5d0c09e800d191a30bc6f988390136162c44188bb16ae22440788e00827b5d0c24887090abe04f41bd939710623a0c04d8c38827b157c384974324b620c42c58883284a224411a8cba826f37547078c3119360f947098709100a0dec418858b272e02ac4cc81e10ab215943bb892902f6173a019c7fb002602fc4388487002602fc251837b2b0e1c243ac881704425d0c01986a70ebe09940c5828f055a5b4c4ab88310fea02ac87783a30ee20bc45fb40578ee61a7c02b41118046260c4878dfd196e39bc70e837b0abe60fc76e84770d8903b62f48999125253aa05cc09b000601d642b80b72cc60bba02ecdfd1c9a38e4b8c8e1c80b30a3c181404d906207a200acc5f0eb234e2009c04d002a004c1fc8cea809b0054007801330b60134281805d0cee19e40bc8a0901d601642fc89c7001a561c62685410322044408687ff0eaa5adc640405d809a01744e3801513aa06340078013001a089c6268c170321013600a8013026e01d4c2d85410ffe219c62687592b0e2454190818903320134537800d0b82003c3fb83c312ce48444b985e5027219bc0fc8a4d2e26462c1a08155072e190cb3a857906c602e416488ad0ac206cc15e80ed231e1dd43bb91e6826f205c00a800f0fee004c09e903d05961c74352813702e65bbc586886710420d8c2b082b4827b004c00a818d001e0034433822714de5cec62640158026616c6fc801330b6005409e87270eca01645b297432b0e32346798e01051e24543fd8755066a366a09ec01330b633cc3fd80150026616c646800d02d210ac6fe805d1c021d5434f898312c204ccb708d9a82671d543fd839305f64a34ac08732802b004cc2d8cf330b6004c00a87fb191a380c3ac842b00ea37f4ac38105122a366c1bd81331c021dcc1cc41339c0632343ac800d169e2c8c16783d080eb004cc2d838d2b0d0056009985b002a33ca019c759095a0fc43b9869f14161bca00ac7fb0026616c6468e03001a1d64215958706f620e400a88bb1bfa40f400c81371b360a3c50d40159c0632341bd842b0eb2003456d8adf1bda1fec01989c91bc6076c00a83b51b365b948774033801a380c64687fb102e00cc6cd839f087a0f8cb70875f01be062c01f81b90ee2147a019cc8d08561fec0068e030eb2260c4b089991bda20141bd839304f638043af80df031600fc6f993970a3e162c42840158b0e179c402837b085620cc188846903b6505c4b9813d026613142b0826f0d9a147a009c0150026003c03a80992d822a4439387652d5a140c04b805b006619dc33c8189122a282407581730bf21f2403f89310ade074465685e524221ffc4324033802a004c03a8a910eca1c9cb56805b2dc2004c00a993b013201d454880970eca1c9c27282272d5a016c2818317001e616c0198623217a421c03ec491159101663b287272d5a1a9c02c815880bb205c3c381ad05324a2c222843d31de1534320867a802b004c00a850313aa1c9c3b296ad00b6271c02e86770cf2282407585f90aea04348ed89e7059a181c007807d1902184c90887ff03a601041a4407dadae2afa02ec0150eca1c9cb56805b2dc200544ea87650e4e1394009818d2d5a140c02d8317138e181c007985b02e601740198623217a421c564849100fa06440e38da905f63272019c7650e4e5ab440b98672d4e404c01983650076196417b405d802a) (ReplayFast.packedGroup 6 0xa6c353887f2aee56dc267848102561fd401a913702520b041334051b0b6009c31189c9002600441538051002e15e401f81111c4638f47348e6f1c065f1c24897b12171044631182a7002e00fc4e485791d821db40088111310a032c70e8dfd1c72116423c8b068223188c1538017007e27242bc8ec12b621db400886a7182221fcabb90b908ee1c140598acb12462494487885902220f943ab812282233754424943a80a30444400800f00a2616c01386231392004c3b68011054e0f0c08d847710fe1b1c34e82392f52219c412847b132225441fc8d3101f20524248877920720a5c36d411b801e5ea403b886682230144c2d80270c462724ad880130eda00441538e3d1a7239a47378e030886161c4028491102e046c738869f02961b1c11c81112071052e24884772f6211d41d69038823700447378e03092238f469c876d0d4e304443f95b7032a120409583291cc10146c2d8027139201440078801104a262c48f86232b62004c3b68011054e006408d814b03a6161c2d181a908ee04c4363869d0fe2329426f8b2b068a20d43a8897f075e03e20a5c00f100220944c889511316247c3b68011054e052c2c385a3035211dc09886c70fe208e465284df029e00340c889491471053e248826d20720ed407c414bb28209b4b4f41358d4e56dc0954051b0b6009c4e495b100261db400882a7003204d40658e6d1c72398c6998459105e1d442c3941708ee0142065c623139256c440280cb0d8e1a7411c81510922052c75c8e351a5a399c237814e82a356c40068cf31bc62124700814f8ea211a20a5c8052b62124410b81f11d7240e42c380f902230ed41d6945e8197188c4e484772f6204f4384849102223ae471a8e6708de161c065413d9bc638042c38751001a2124a0b41118922044410b41358c46046e153829b0d4e21fcabb95b7090200d40c0881702420b0454641118ac61352013d85b0026004415380190386005c01f81111c1e394c6f68d1d1c9a1d5c38487fb084a009c09e8e50804f205c14d86a710fe5f0c08d95b50906009c12183648223004c00c985b054e070c00b803f0af200440888d391cd2110c73784511c061fec24885ef102e04d4c4283010a32398462381bd05e504d60088c11023642e2088c013054e00640e1801730b600440888dfd1cc634cc22c8e1d0bde205c3fd875707c2192c1fd811b1cda052c41787050891046e153887f023655da088d85b0032004c15381c3002e00fc088988502961c1409a8d2d1cce11bc3fd813d905e04f20a5c817054e070c3b69673325e404c36486310fde1fc4245804913ca0604546878b30c610f4c16814b0d1a0d1c16c820c82970b5413599470e3d04d600982a70032070c00b985b0222621401f8705026a17bc0068cf3109238043fd813d8ee6509209ac70530b6004c15380190386005c0888817310a00fc2bc8011026a1adc24584832f62046c4d2903b2172064c2488fab076a33ca09ac76d054e5ca440b876d09a6052c35f834706f223aa08dc8170d6e12fa088c29b0d4e21fcada848312ae269440b87f481971d44a0b401980260a9c00c801730b60044ac3806b10ea27441fb855f0e121244088887f019611dc26a8498822321d44e887090abe108c25640cb80260a9c132401983420062035cabf090d006600982a70032005cc2d8011007e15e431585f72b0e0fdc43886ef090e07c424884ad182242e200cc0130eda0a9c00c80af00d2205c1f882210d1a1a9cabb887f05b6133c53f40198032004c1538017002209a42bc985b0c5627442fb958710e25784243803f0eae1c2475f901f1d821154c1f40198026004400c862b0bee1b9cac381f9007602640c688732bea2c842b18993128e09445f9403b82ca09a4377813502a21fac7cf401990221ca4aee882b090a1892009c0130cce0062019c491031d006600980330032032c1df80130cc2004c33688170032032c01d82ad00d604f412f811105961c74b7a86a5207a2a3421c8a87146201fc360991f276a0be2088c0cb0032004c035813d145a0344007818d02c6123c08883f9023648420a0c1910ea2053a09ec06b0032004c0658017055a0a7407f8661077e0344b46800f02220fe408d9211100233dc0208ce6823720c4006804119f10446683883124222004b1d40ff8ca218745a18957090616da035c0130cce004c00c811101fe207c01988730eb2003c3fb9587019627442af842700d61f6415a818c80d7003c3fb8825131a01ac33083268223046c78a40ff87f25d22065c1a1002502fe32882fe81730e8c1dd40198032199c009405b8c1e032a00cc013003200ce336866b0a0609e200cc0330026616cad8974300b6206c165871d2dea006435294cf0ee20a3c156829d0aa614b401a882108da118c9e296350d8215b41c7883b0cda2a1c05c826300fe0be41bc8c09276a19842f29665204e02fc6928c0d18be340c67080f9301203fa05fc9e10046050425e80bf1ca638f434c8c46817f02fc28f80ab282e12ec2618d9a817f30cc1b68e0a81731eb433682dd017218a40f2405b8066004cc2d805b19e6616c6998d11002a347469c95b12e86068409e405b8066004cc2d805b1c06616c7378e53092238f42f488050342063c711405b80b600cc009985b2b625d0c05f865525ca008c088816302b237f47268e1d1b86))) (q (ReplayFast.packedGroup 6 0x2c5a02bc02101260234068818d14ca64e40b388251316264448f88fb2e320804329876b208214c42ab847721960fe45344049801e54eca2b80211f7626fca13804932ca015c0c68a65327217d4141405796d22d8c5ac8b2716762bf45028057157901ae0358169001e4e9ca2b8091092a1c9c04a99651386037401684ab0042024431190bd210e0264532807d327102660be8b62812b003c06e80d91f7619ea03bc7fb2e3d01ae02e800f005a0dcc04a800f28ae616c01080dd019e024c046858100d62994c9c816700ee11dc23c83b2812b003c0168373001e3eec0109457137e012444099651dea1784575806b044e0282035cb5916c62c9c5b48b4b03e22b82034ceeb16d10176002800f30b6126a024d43908261d4c5ae400f800a003a01dc563299900e63b686a713ca1ae40564027aeaa1db4355829f0d8d006613f83e680271d44561400f8026003c3b48019054e0e6a007c0190cce004c01382a7002e440c0098019004e0a9c00b80390022003c01d8915004e004c00c82a7002e003c008803900760dd409c8049166e52644c5888f152204143b6868d012a19bc1fc8c0b1a46337c0eb933e8093009c0098019054e005c008800f007200ec1ba8139103e0124bbf9645105e1d4448a8105054e005c01c876d0022003c3fb8aeb0d1a484441c80950cde1ffc09388971876349c6de81d709390126013801300320a9c00b8011001e00e401d8375027204143b6891506422bac0b9831d068e0de40248751032101263fb9211272e1ffc2b18540807702644398f15157e06443038bb9235500e614d803a804f004c00c82a700221db40139199020a0dd4ad880390092621401f805d122a0c8433780510d1a0c744f080a9068e61a41bc8705272e046202ec011054e0dd408291990eda2454190868d063a07fc98c834718b60d741c2805304d61b2416d8184809300640098011054e009c1ba9199007256c45a786a710fe04a401f847700925f1433781af184e0bc402e80690eae39a47018e3d23263982034ce191a0637547058da71c2617eca9a891d123e23344a0929908961a2202ec47700ba380c71e8e612d1617ec734405d8eda50949cb877106f2086a024c477007e1db43538c6706ea1bd4083804900ba39a43ab8e1880bb01743ab8d391c06311c71e85fb0d222c3a02ecd031baa382c61885fb04a21a52024c03f0af21a9c3b680491cd234b46fc8e35187e38646df805d14d629744b9890f024501260248e030886388c62382031c79012601f85792b620174a1280490ee2179494588a93235017641982750dfe3a3a024d5b1272e11549e94039a206041401d919900220a9c1ba95b10eda578401c8e691cc637e473387730e1220bc3a8869f12ce28444b982f113d900e61538105007606243b680390d8e1b24a6882db058e0d1c48a831c80734664af081050076004415383752b6211dc2678481091200d411b85e5122a19bc02489e103ea02e4098805d00721d4469c82231cc100e671d80f9188a397c01c8dc680bb0afc0a68e3c80771a9c43f95b714f9009e0098019004e1db400882a7103a15e4c2d88710dde561c03589d1007e1c243ab803b2b6212644f8862d2f8e40ec76085451f560ed45ce84492eda25ec233403b90e20f24256869f0ee6229426e920f2da5009e009801900220a9c3cf985b24d227c4316803b046e01a42f9802713420dfc16d97d3133a49641ef40278cb602bc3b7811f30ae4ddc3cf84a680330064009835f0d561a8c3b48387054e0d3402986a9006a431439382e9092a5674477893c8033004c1538027003243ac00b40198032004c013953b002201747298d391cde380c2218805181e38f42c385e9013a39c434f84471b920e4c5108475123a11e42d28e23220656ca04ed53b1ca6380c71e85e9002239bc248880510fe11dc8bb405d813a0064013953b023656c4009876d00220a9c053988500ba04446f68e511a3a383c384882f0ee610940bb405dab6239b422c805d022f20bc9c54111aa766214ad8844713c201444cf8999129e256c0888b990cc209b463d935682236214ad8805113c2267c4a78805022211dc363869d0cc20544b32826d21f203e41c98dc682230144c4295b1027a1c2409b40a7804e43ac009409d80260064013953b02520a9cabb870510fe11dc395811b2b62066418f8111022e37b47178d1d08fe0ae441980a71c1e1d5c2af824f057e521c47c813b013a135a088c87f0d4e0a9c2f2881702220ae4330915b070a01fc25a859f07aa0b9a08bc0130032009ca9d8129054e55dc382887f08ee046c0088149022e387471c97c30eae161c5688dc2822f004ca9d81292b622014be182b9070a01fc17382b7026e1d5c6ea8e0b09222b2c26a89230f4e254408b4137826e00345838de2826f12440a5858709aa157c09b94168297382c6d79595106623f44cd4149814e0ae2095c063046504a6be180508237004c607802680a310742128ce0804f616c02880272942394a013c11b001e0144c2d80270c4627240098011003204a40c8818d105e1d4441292111322216455c8773089e1eca094c2a70222005a08dc05130b6009c31189c92b62004c15380191c5e37b468e8e490ac6046c2bc8e0f20763b043ab8479076a0ec415f411b9c9200447268709084a0444728882f0ea21122088c817054e) (q (ReplayFast.packedGroup 6 0x494c0e4165844e059211cc11d0e22048211bc5e92cbd076e0ed82338bd20442114c98f1099089e2c6835280bb460c3a4805c83d71d6426540cd83d60332111c08d154e4c62058ca5b0cae0b0c01e84852cb202c494781008443124485c421f801e1bda10dc00f2c550186a2b8060842f1ab4238420d801e0a4a0d8c4270361082e3ad850e840b1c244db4201801e0bf20fcc00f192907de0078cc683eb003cb7940ad8d4a02b20f3c75d148507960ac8d3883b3003c20641d38ff2093a0d1c7630345071e2cb8c20837b003cbee41b98eae09ba0d9c7532edd06c63ac8b56835f1d5c2ff41a794e20bc44b740f78d3e03da0cfc00f045106560ca8fad1a5906764b788e30c0506561f9800f1991064e21e839f2e0a4c44b7341918ff610ac3ac899a80df657c4a2406180de01820c5c4a5280a1aa405c4189831636fc00281888317003c394818a825f462c2c68031028a060c09787ed303a62ea097c4db025d06361d48157071216ea0c4c00f0311062e6a0800519b20fbc98d8dbe831333641f78d40830b16242c38d250cde34720c0c34f001e3512036c06d1a71051e0a3890282ff4d9c00b417d8af23a1a0b3c76513f2059a0bdce01092239420b9c009081a1b7c26e95ba82cf1d943938167268259d40bd98450e4a19b40d2950900ea05f42fc8173130905f69a081672cea05ecc2287250e4e01d4335866d2a1205cc504417b8eca1a2c41e4179873e07da0bbc13319a105ce04e8021146e28145b18afd04e22cea0b7c6a90d8d05ae1f5800f1b2105a600786de82cf4d0439398350eca1a9c9d5938e819b033420c412d872a04b20b1c9011afd03b61c88699115e11e4076415da636029a0acc81f0299053e015814e82a30a9c030406f8d4e01bc14f82b332a213cc01a414f854e005a0a6c00f0795052e61b8491185d05262c4863c8283003c6b283eb000a342209ec40f3059039e2329523223101ae2b883ec80bb202c96388468073003c002964a80571db41538039321e20f4293834b05e255dcb39868d091264bc3f4802b1042440c3928011000a017441381372bc210bcaf695b1000e56ea02ed577013900e6035805d0d4e1aac3f486bf054e032c881872500221db409e803914820dfc1a340398d4e00441bb87a301ce00e209ec06b00ba1a9c35587e90d7e032c423824700731aac3f482a70eda21b401c921d05b62a3443540dd8bd253aa035c06b0e520174353876d107a1934b8a82a70342001406581c32b62440caf080110fd21fc4392970b148210f408897dd079608a426587512b75032e39480a680d70174353809c80bb0a9c3b6807900ba01aa003c69f000d0286ad98d3880d720f4293834c80bb0a9c8818725027a01ac0d0805d26ce03749458385054e0dfc3948011000a0b24050406b854e1db40358011054e04f402e928b26ce1ca48818725000a068433c80a18eda003c1e58a0102520024065406b90da28f202ec00f108a0e141bf91030e4a004402e816f320101761538079090204f416d837f08ee4d9cadb87290e0a440c3928011000a036407386790f4601ac931830d034200d431189c901420f1402e8a63104a262c48f840d2a6a592a050c17f014104f6153888900f104e63289918826f003c0028a0081df0bc40778638826b1fec1884133983a04ec6b6412b801e592a094c00f0526572c68e41278b163bca08fc01d31f1046e25c94111819044600281111f5a0466007845e8223003c65f83f31f5a33ca083c00f0222354a030c76d0d4e5f141878303046601840834111800a0fac678410581da001467340ed801e35241f78fad1bd90346352871d1136005a049c0930eca034491180ed09f613d406b80e7033903b6076876524461a9cbad40ed8eca483c9c740d18eca03442b685430d4e52bcb53938e81a358f455a8e1e81731d94b2640ad8e3664b2053c0050143003c5d7409d801e002204cc00f140101761c3800519a201746aa4095a6b21fc4037407d9d460a9473e404ba1b6012c4b7406980c61a9c414830f2b6e307c4e689a326b2142c870884080bb2a940358d930d4e1df43b68d7f106210943fd887f08ee01746af875712ce266c4b989110245017643f82a7090a0174034406b90fe120409a40698ed61a9c0958d45090a35b423b8d7f2a6a247449388cd112e01a48808c1c80d3107c09d81d7040a112cc59405d9ada3554b8885e90cce35e202bc4270eb243bc055804b851e510a024c16b2fe90106a5184f4805b05ac88f402b890a643a007c00500ba0124333802b012e00ac0079199031200b40079457012212544e387270eca0084025813914ca059c22b80410562080423b995d16f2618ca6888450de1012ead8800f28ae024424a89c714f62d8c5ac8a37105e1a7c3aa898312c265940998700805700ac165804b2de900ae0079199005a515c06e80cf011a00ac2c0996513de015c4f98a6502ce1c0420e80690e9e0504153868c80d30084049808d04aa010423b83b280af003c8cc945732ca27bc01695b100422da45a58069092e2b8458b85fb089100b6016981d0b8501260248169001e024402e806b2a76012424a872728ae01f4cb2805701ba00b4255802101222d645938ae101322b5203ec06b1db60126007802d06e6003c02e806b2a76515c024996513de56c402b8b59164e01a424b8ae101da) (ReplayFast.packedGroup 6 0x2fc09c98950a46442c59888ac800720c4043808b00061f5431c400b944603d2000c00100160252001c427010a0224001400b80020fac07a400182060002001c759140d000689180050002196406b40018bca003c002808d00060004045801d001618642688027005e287c5818b19158e054c572402f810e022c41880e701ba24e43fd8425133600bc3ad8a1922f6283a017c3eb1505009e043808b16520504566917b15d1002e043808b13662b9c4e79911139620c499b84d1127227143ad899a800f1cdc3e988388007001c00180011016002c01391830082003c01740418112021c7f2856b0e7206b439e821900ca3f5c2268fe2805f001403d856b005e03f4a6e402faee6657c89f4027800e0004001800b0ad6153440580050106091c013802f0cde59d4a52913f014a2aa4caf402f800e0004001800b0ad6009c42282470a9a202c002867b0c9e00bc239851d29b900be11787f5001e02240438feb32be0abc7f08505080e637436a8fe6804f000c00080070016211404480871fd6202c0028027005e1cd43a3402f810e022435686b5080e63747f386d51fc2003c168402780161534002866f0e6a4b6438c400b8a9a202c043808515621f2c3a187412306091cc77899511521904052867b1e823d342eb9623259e3d1a003c0030a9a202c322824127920c6c96c8040800700140008003000e002c000880b000a021c04580891fd21f2c1b780270e6a2aca013c08b010e02247f48001001645ac145880b0f96000c87b8787043201947ed84551fdd002e0008087011602248c1800b1fd22fe487b87292bfd002e0008003000a001e10a80d68007202c045808501123da445687cb0006460c8b790f715ea2392001c085011602247b488ad001e4ee2000c003011a000404380850112001c1208247115a3d0cb029182800f023400180012206001c2a69675318219ec007806e800f202c045808501123da445691b9279245bc01787f5000e001435f87350e7e003c02e4007810a022c0448f6901d215542a88361000e101a001c4d100020214045800b01123da4185830f115a04f40f183070006023440580272eea0f4c5204027810a022c0448f6906160c3c456813d03c6020ca858213043a5dd2005c08d0015000e046800300175f14b3a4003800202140058003011a022c0448f69115a103c18781e3115a021c045808501120014bba91830ee21cd441e820f1ea6009c4e789c50fca275a013c08b010a066c0d58f3b0ba63e12005c08d0002022c042808900163da44568411081e0c3c18381e30426542c013880b2eea5e2c5204027801600044568213011602140448f690616020c42980d680170234000854d0176030c0628085011213e427a98290376218418786b32d3a0b4c16f856b1d9a60e47af88d91e6d001e7bf812f1ec10006043808b011202bc08c800510160004003864f29ba4ce419e8fe92eb60484a5140078002046405784d3004e1b84405808701160224b3a86bf1fd1000608c80a3015202bc18f80bb001600040628083010e022c044814702ba59d47f48e9d1d3e0cf419d833904323f7c0568fef1fb6101c14a889d11820df4229800715e22d04065934682bb028c33a94dd067a19cc20b843f01d5051e9ac830f074e105c2208146825f003c86b4121801e657a08cc211042a20f41a183c10e69040e002873524f503d60028a7881bb039c49a892d14ae291452880dd2b09039e043808b266e435457f40d78e6a20f2065c911287502560078aa2811b001439a94dc80a700140f24047801e0cda018c69f255e081200ec1990196057200dc11919e5006600c8359006100668d880a70b1a2054018801d011a011c33780950036003c0378613003208e4029409584fe1ad40d1405380de00141d48095042e589a00cc6130036003c018808d0ec620542c680c9252e0064a2b8052808f007400d800f0062023403791b10ec620543cb8437263e1ab443180350242029c3098a5f01ce011a00ec00f011a00c403791b1003a1e5c21b886306ae029a00ed1b1014e003c01891b1011a01bc00e971300361d8c40a80050b1a184c5d5815f003208e41d4401d8d5a1ad4053861306ae0cac388401b8062003c0468005003a006c1d4858d0d4e589a037c00500dd0236018945b011a03568d8918b014d02363378031061e1d8c33b93d5108a1c62029c12f031900c68d8801f813a134c002800f283e03d4337801f070a205429c82c8803f029c07a81030cde00c400f80530cf20b2421f830703e5014e053861301ea040c55380310cde035c27c80530206007c0c180350906177c0b24053814e00c407a8103003e184c40a858d0bc6014c23189a313ba0d5438840538b1a029c30988150bc603d408180d701aa00c42db888b08fa071c24f840b0316290200fc6130b1a007c54c8357107656aa018c08d014e184c07a810300a620540e58031032e27720e5c76d011a040c029803513ca120cb074053811a007c0298356820720542c696fe81eb029c40a858d0eda03d400e8ad7003103d6007861301ea077c046876d102a1634553810302be0a9c0ff4103811a184c5538223102a0014c718053020618c40e540f5902a163407a418d8c26163401a818d137107ce4e681f3082d02560c195f1006a26c404a832a83ff07fc00e83e682cb1aa4c27412582ca)))) (q (q (ReplayFast.packedGroup 6 0xc01980b30102202c05c8e71105e018402fc5dd00bd02e60018a5b006502ce040880b102604dc34f8a5b1ce1018601b80130722000c01980810152202c40a87fd0fd202cc72880611ce102ce01b80130722000c019880b102604dc05480052b6220543fe87e901661d5452d8e53197a23d423b8ba681670e44985858714b6394a030c8f508ee02e2009c003006602043178037101602a400295b1102e35b405d801314b6364a009c80b102604dc34f882f102a205c6bc85870ffa1d44009934524ba3512019c003006e202c409813701520014ad88817102a1fa40198d6d1b0e35e46af80611b2602fcc978c7301661f8434f802f1b2102fe38284a11aa902ce2b08757102a202c40b8d790b0e1ff402f9533183a4d146a2883310f101864058817102a35e43f4842501720d7c04484772df2364408b8aca80670fac01b40319c7607c46f1402d88f20442001c80b102604dc05488150fd259940168003225e38bc7228e0f020a11e4bac85a31ca2248c3af8089121e216472987570e12048a001c02d1016204c09b80a9102e1ff40018d6d1abe00cc6aa4003817e00b440588152cca02a40188e311c16202c4098137102a1ff46f180b30006468431f84d9125a38ecc1a8943145638f2018c0bf005a202c409813700c20444709855d0922139c3848e61011200c2030c80b006e02fc1c8802d102a5994409813701520014ad887fd00c2030c34f8e211c0205ec0c740c3839a320c0e74061817e1d7c4058813026e018408840bf806e00b440588152cca204c09b80a90ffa050472d8e19017e1a7c73380890c4630446fc8579007e088205fc831072260bc29a402d805a0444018c80b102a5c54b328037102604dc05480052b62205c3fe87e9006202fc05c803908ee168c48e8929234235e45a38e5080635c54b328709006239246c38e6709220e4436b4031ae2a59940618d791ca20e4401840c38ac607c4a668e3a817f39c47348d931ca6398434f8391039900b64058813026e20543b0802d0112394c73081071cd201863f4800309b20182016c80b102a204c05480bf02821e943118de3016630442b1802d217102fe4058815000a04a440580a9102604dc057803b022102063f4883f03b900de002880b006e079468888151a3a065440981370fd202fcc9782a70eda1c143638cf308ee020205fc80b006e00140f28d11102a34742c38813026e02a4ad887e918be0054ba180bf01f2138c036869f282e266428f80ab08ee256c280870532ba340a05fc37b1a3a065409b95b10c46304467987090922158c75c9396806f202c0028d1101521fa405f80b908ee00da05fc7e906bd02ee0b18d90802735e46c88c1d0b0e004a057c80b015b00140cf40a9902a202c4e440a58eae2022051d26311cd025640283cc811b1c9c24a8387054e2bba034c7270eda02341af87f10fd21aa4b1b808b012658dca85876d0e4e01a4b3981671ed621144c3867b27322b7400c84090cba0d3415989ba80bb0174120896881271f244b58846811b13843924049800a3eb40954037800a0224007800902ce271c07c8c5f105e1d540c294168043022c07589c10f920da442340078eca483c0448167000e003c00494e9009219dcb278037019e00845708b3b16c62d2c57e857b09ba157439390c2809318444074037800e275400787650e4e0694164838b0f9e04344f140078eca483c0b380070eca1c9c3e794e90091001e3938765241e1d94a748167011600dc3e3878d1f9a022404e8137000a1dc4003800f0119022e3c9808a811b067c094817300060762003c1051c021a7c003408b8a8e1f1a044c787306a1a9c39380b9324a144c0494087818e005a000c00110dd02160e480a6810723348bc81d701de4d42017c5610eb2109c28f8983005e1dc445b828f034d01ee0d08d5e80df1d541c9814280d31e541c087c880cb207c031c00503b1018641f874480bf202c0028493268a046a02ec547054501060b39884805f15843ab83032aee11dc3829483046a5092013cd03181a026c62f40079baa37cc0938e008003003c013800107f2001a013c3f300010076030827280171d4409f4007800a28ea000cfad0001000e86a858b100a12442f796da8003000c0038b670002280c0428089001628d40d8802f1171002e00e8b610006001c5b3808b010a009c449888d121e23340058abb00c6198457d8aed1691009e0018001004e280a00ec003000e2d9c0008a03085220bc3a8801d133600be44a8027a68619845a4401d800e2d9c04580890002280c2148751010e02143fc87d30ff62c5439b8a7912ca017c44b96b08007001c5b38001140610a4043808b01122ce40018a35003a2d843a88a2e8007021404481b1000645e4459401d8002280c0438085167210a40138207049a277c9a18b4904920824098802f003a2c52017c0011406021c2148831000e2d9c041808b0ff24cdc49d917911ae1f6c0058afb00d22aea013c00716ce021c04580850112224c44688b722f206c499b8639146a2c542c580191649001e0008a03010e022c0b38b49268622348bc80070c6e2ce2003c0011406059c5a493431126258444b84290116022452d8afb0eca009c5b0882f0ea6001a013cafb111a23340058abb1126243c45b8001140610a40458085011201843538a350eb60cccaf7820a803b) (q (ReplayFast.packedGroup 6 0x147e6808db0ee03fa044c28705a101be7e6806f01120272037c08d000a01bc3aa812d801202ba037c147011a025c09b869f0e5600140288007001a56c403780dd015e04bc096406f800e002404b8137000a56c4006869f00dd051e0028146811b1cac046414780da037a0a1c0970eca1c9cb5682c4828319bc020413f8882000c010406d87d602fa004c00900d902ee00480ba804f0024013413d801205da09cc009030104ce004813280a30024028412f801260aa00ac0090029048e00484928237002408d4121801210b208cc0092b65045e00484ae807f002401f40238012008a087c0090db90426004979c820f0024ba1410580125782081c009282104060048afc81ff002453d40fd80122a7a07cc009140903d60048b6881df00246bc40ed80123472075c0091abd039e0048d0281c7002471140e18012311a06fc00919c103760048cd081b7002468840d7801232f2068c009146d032e0048d86818f00246d340c5801231fa061c0091b9102fe0048d448173002463940b58012364a059c009184502c60048ca6815f002462f40a980123032050c43d295a19b4330839f102e105429c817921c21bb4520409d801200140b580f88133163c020408786f6015a004c00f00110206070804080f7195cb5e406d801e5a92032d7590221018630992ec80630424088401d9f5a001409440178cc20102009c64d0081002600e800928ae1a9c3af806100ca005c009829d0062207c07f80a680cb4d8c030c00500c2200c08883ef032a46d40324061800a207c08880610c0e067a030c0130ebe515c40f806100cf037c05340618d4e05fc1538065000a018440f811101c6067c5cd80670fb246d2033c7f708910196002815880c3001440f81110e1a01840a64063a9ba0102030c175000a1c140e081110e1609dc100405f8906122c4d2400190d20002023c7090221010e2af8110807b01a4b2c87650162121401e8155020101067d680628077080c088403789920442019c3c70b9100a6087826a802700a400983f9000a022440f819514ce07948da804680630ab40434029801a02743cb928b17ea10dc352800f2bca034438e82ad08d6450406d827d047d007600780890011006e002814c8027004c0078a970011004e0d08005029e5a34330881f0fee04ac0fb81f902ce0534545892107b6011a006c01d029e00740018661001a001400980290092205c40988151016059c3af81e5051a0264383801b000a49ecb46401d9016003400288130092000c0098137102a3474681816703ca33ccba084a0803704a40fb85eb061100361fc802900360c0c23b880b000619840098167102a5994409813700920014ad887ed001a4ebc00e80312bc204ec2d3891d124200cc6dd8da715163722019c0830435003640980130052000c330801b060655dc382881508ee202c3af81672cca04dc02480052b62008cba1927b006204ec2d38923124a216400698f3251500364058771133620c40068e61118e384a00dc00302ce004c405828f00521d7c40a8813026e012440b8033003649ec018401b800a04a40a6801b02d217a407680be8067000c0b3801310160a9c011866100521d7c40a9665102604dc02480052b6215b423b927b006204ec2d3892104960762018cc37188e30c40a58521185d00a640b80090006059c0248661000a202c40b8813102a04dcb329715005239c40f28d931ca61a7c403891d0062388cb8c81068063202c00181670cc22054729800503ca012440981372cca205c6c98807123a029cad887e7125e0e443fe87e90ed6041c2f4849108ea08dc2e58477026202840b6995d0d8e097c4894029800619844059715000a00a40188033006e43ac62f40378006202c40a86612cca204c09b8817000a00dc8758c72806f1a7cad887fd072225fc4a690eb194e09b46464033901600ac65d40318006205c00280310c2a0fac07c40319016000c3308029102a59944098137000a56c440b87fd00821984b8a8033006e35fc6af8425006100de34f971528e100ce3b98661000a349462f8d03275e03dcaf089ac8053000c330880b2e2a204c09b8167000a56c418f80291a4a01b407c81a11a0603dc4ad97430fb500a6001866110165c544098137000a56c440b842b005218546bf807b00631dcc07b895b0fb500a621580030cc2202c40a9665102604dc02480052b620e4400980671c423944700817b0a41004e0d08003901600e4002880b102602a400180310052262c00988172b621fa40198195006e00ec3ab81d31782259a01dc00503f100de01d80372c8100ee3828707325e2b3a01bc99110b2113c0dc403387f2000a018c003102e00c2009c003102e004c018c00910160014044814c8027001440588130152000c014898b123e205c0048081002611dca9a81f6805357dc04c4013815e205c0018009010213fc39580a9000a20543fe8029104a262c48f8933041a06a456580430026287486a855b0169004e03280038152001440595b1102620543fe8137006e000c019808100260e440308031007620bc34f805f1c92161c4be8df912a209b202fc80b102604dc3b98751105e205405981050ac61c2402f94248167202c40981370722161c02f930a807704dc7338e5100763802018c061000600cc040880b102604dc40a8141006238ba030c80b0072) (ReplayFast.packedGroup 6 0x47400789bf156e1dac24281c300b64d9c18c830324ee279401e804f01f601ea01ad1b1014d00c6007832b023a00c424589e52e2600c4242800f0656008c2458483023a279401b9277036e00d414298f105d500de3f6800f036a1634069823d030e054c00c948c8063008c8d88061014d008e007858d107619642da85b101ae008c411816f0fe21fa435586a500620cac3188a8f024900c60078c2d2c6e0d5a011c0d7023a16d441d800f00aa008c36087f132622792011c0d70cb2015400781b5023a036441885b10b6a195c32891b10b1a1c141538b83000a046c2ec94bb0e4e1c741708187007e15e40118137022a01bc01880370556043c11d80690ee6027206bc019236216c452680030cae008c32c8b8301b220ec2da86c70ca215e401f86c11062045c053815700de067c171899b03a2251c1248684806f041c2bc806f202a3b7c01b93d3033d03361d5814c817f204c09b4067815e0ffc0d08066817b014400e8106810f1d7c0314083820a024c054402f800a56c40b68167020a20ec066883107d602a40738085017a02bc032917906f618d40df90ff18d2075406f809d05e20aec20b402d83de1fec007814d033e001c1f5800904a200bc0ad837b1cf62a0473f400d8ca203340328083005a00341f5800f02a202fa006c0831076001435381670ca200341b3816d03de021c07180e10232230c06b408782ce001408286512b62021a055c0470155021e06688310d4e224426c926325160bc43b880091076021a041c0cd1062001432895b102da059c082808503ca0194057802706f6258c0788890805b001432895b1019a05b40b3802d015201940df402d800a059c32880cd025605a42c480070276020c48e802d2c7d05b6002816b829a1d5c0b4408b811606520b3c65b000a05a4002800302ce1d5c0a64167800a05ac0b380e902da058e016816282db1964095416b8caa067a0b3c83b00c60014028408b811607920b2d38501fd0576069825b03c6523a093c01d000a04b2051c063003a1d7c473406380c6007400180a32202008a051c01d24f6239c05182f1024e136497d800500064a2c3b8873f2b6220c40a68087025900be05c80b5005e032a051c12709b2007493d80a2824f0074002810725f6019400295b1112101a6418803f284a0532032c589007100be01780ea803b5f145968069013a1db493d815d2206067c0a68169002204dc34f877300ca049c09580190039058e09f968a82bb03a49cd415b8172026c07540c5818a026c063415983ca010c0734153845a63da0a7c831002d04860148eb32ad639fa042c00303ca021407380a9003e037c41980bd22f204840498195002e199c0eb921501d9052e06c80991456179440685b7318e0102042c01f01be20cc090801521d620e446b80a9311e25040ca8085028203b40a19886810b007c06f80a903ae00940424111896604420a3c4910221050e2f78110827f17ec08840418c8e0102086c4ef0081042e33a804081ef197c02040e98c9e010206cc64b00810336324804081435f0c05040bd88521f6a052c4292bbd025e419845c803f007c87580972a5a007c87581950006079405280890152025cad8801f21d6065400181e502a2138c00a8518814b440c00f40978d62007a049c2510149007e00f803b802204da00fc76d01ce000c0f2815109c6027400a801f2b62036c049819500ca010404b9357017a136417880cd0152041401d409782a20274073800303ca007c3b695b1012606544ae8973040a0442049c00303ca054404e877309c6198493d804101ee256c08287da803f000c0f28151013a1db400f93ab01da06540f881108113158c0884015800607943ab80e700560052033c11103ca037c2108833032a019cad8952d03d5019e044876101fe019a044c08903ca02743b98137063e04bc00a80df084220cc04995b11332233404b409383ca0c7c09780df0126025e86c80848127234c45b845b12dd022618f812f013a00540f280df084220cc0ca80892b62266c4a381112a5a46ba044c1110ac60224a1287b10fa6042c4b9408d8dfa04da045c56101cd022638284cd2e81021600780dc80ff08940534029800630d400280a9004e094405b80290afe3d52037c7fb004e3a1202ec13b00430eac095400787d6087a001c7270006003c037400380d2059c00180d90126079c002979f00fe022c3e7800726c202340a98b44800f059c04981e711ce01fc04587cf000e285c1144007812601fc3e7838b012e036402e87f301120e9c0b381e711ce00149b082eb000e0214122808d0041001e00280072ac501fe413809303ce01740a9809701b21fcc044979f000a023407487cd138201fc04b89e281d3024c0f3809d0ece001404b81370f762824339854d0aa201040a7905a80bb024c0f380e914e65e7c06c81670eca001c2fc838b028e04fc02e841a81d31d94b56407f80fe029a06cc1670126079c4738817087a52b421d81928127003c0a180928007001c001409380d203a406c810d0f861f0404987ed1ed5043638a80e9029604320a9c44101ca0904302414b8ece039406c96ad02b60c5c0f6410d81d2059cbb540e982ce0434074979f102a19ec52d8cae821b04340a5811305d9052e0a5856f02ce5fd20a7c4dd02d104360b3814b0ade0434bfa414bb2ca001498d808c828f))) (q (q (ReplayFast.packedGroup 6 0x2f43fd8983116e259c4b9800d004a04dc881876b0d4a0fac06580b901120bec0254025875602f43fd88331332256c006827b0d3e025488181410161007e036801d803a00469728010803b001406e8433017a56c441980091332025c46681d521b20bc400e800d14b251fc124822a803b000c033800c802b04ec00340098006002402980090199004e086928b0d4e1d2c1b880130d8e00d429893e500c60112004c039005600543ac8008802b001400a4019800a06f2006c00d003e013c00e80190cfa001400883ff00a220cc01c80030af2009c07681430052009426c9141005a2504515402d8ac2006433e890b12ce25e475f8eb708ee04443158081038a39ca012c01d001a001400883ff00a219f400f804f0032009c0768029013203640a180ff000615e42b088330082042c0ea8a2b03d225044a187d10faa3afc467892d0c5600942e389ff01ba051c040805f026e5b2c597402982861584026970f0b1658543e8809d145613643af89430efe24b409b81470b8d009e006867d000615e400f804f0ac2007400c800500220ffc028883300721fec09a943b128225cc49c8027035e1ed438280470ee204dc40986a50df21bec8a0928b013a5674016802909ba435483f82fb016100b600c867d01321cbc039814a804f001400883ff00a20034419804f0ff6007400c801f0252050c22a8a84803b004400295b107fe0144006801f02d204ac419813f03d100360018005029a007400680ad000a05a49d7809d004e00ea014c6a50eda0ffc028883313060a9c48786c708ee010c0d94027802e1374002801107fe014441980390ee64d5c4b08a5d130602a43ea8070803b0034002819f000a04b4013809d002e004417d8039000a297403b8961086200748788168804f005c00883ff000a048c04e803901ce04bc26e8a2f03ae02a4053801700220ffc0028123044a56c403290fe803b1dc43b980bf108d00360568003001a62b2008c005003a005c0cf801f005a007400b803d0072001400880a30236009c4c188b713362254014804f0012001c04d802e804f00f400e80170146004400287fb004e02a200ec03f000a0124054803d014600140738011003a01fcad84049807e01240028006809300f4043809d024e10ac05187fb0022013c87f807f00c900fe007803e8053000c00281e50106039a013c67d03f6000c00287fb015e0794013808b06f60944014807c807f0014008810303f600f4018802d0072000c01f80af03ca039c076802706f6162c024815900aa02dcab58eb080ab000c0028e7d00de044c5f44049800a000c0f2837b18d20bc444890ff09b2012201fc0050022040c016803900061fec1f580eb0172056c05a837b032231a448882f1007e136426e8049a4c6027201fc043152900be1bd96a9014900b6418882f013a00b407498ac805b0044417809d03de00b400880b3018a000c06180c71062005c0178188805b20c400b80a30022000c002802d015e0794013819501160dec090402f8ac205f2016c82f013a20c400b80a30022000c002802c803b028c00b8031000a03b42c58087013a041c87f4011807200fc00e80c7000a014406f87fb00060274417802f0312260c42c80c30ac2004409b804711e500be00280df0ff6000c061882f002e13743ed895b26ae00ea00ec09d005e003c00c8005003e0074094401f8006006a00ec005003e007421287fb007220bcb16899b12720fac075940f000a005c049819e805f003c01c809d005e20bc00e8017015a001400f84250ff6266c492804900ba001a024c005003e01249d683eb028203ba017c02f0072013c0568005003e10940b1812a805f1db4017404f800a05a2017c003003a028404e8039107a00bc26e8005003e10943fd882f133624e433381090c6500be00180e3005e03aa01fc151007b001406f800f00d900e6001816c806f001406d40318062021c33388e68063000c01880cd004500d6009810d0a5100c6011800900460eac003801900721d6433383ab028220c403281bd158500be329802e8047001400c80db01520054ad8866702820654418813f0dd100668d88023003203240534019a362008c32c9379014e184c0af801926322e1a00cc005004646c481b937900061964053815f08ee036441880190079008e8d880a70b1a46c4011803100aa462c56b814500c2120c001829d054e2d344d891432cc6034404780cf28ae040407c80f50afa010404e809b008613747c14031800600c40e18034806346c406a8031004600dc053861302ae01840b8810502d605a40a68477090660742a898bd0e3a0044021875f00ea0274b81882f007a03dc25a84dd036615f475d91c4807b05a40a6804302d604142bc819f00de020ca4380070136002201bd1b10062029c3098a4d2e2500c68d8800f006200dc01e80192316018c043927702ba239a01ec0310046003c01e815500c2120c01f94570d4e016a01fc00f006200f40aa8037023a008c8d8809d009e1aac4f2808f007d013e011800f006200f4030848302aa013c047805b93465c4a027d1b1013a008c0078031007a055401b811d007e0e94b89403f905e018424191b10b1a23a44d88091020203e402084dd007e03443b68c5a807f05943fd80c0807b0474c1c927924ee55bc072811f02c2122c1818b110fe201e430240378062) (ReplayFast.packedGroup 4 0x3b42c38015002e247c5359415029e01ac2d184770025005e00087f9010a008c0768587015e23844959891001e005c09e4011800210a4004802301da00440ca806b123500460a781da80170004004809d105e0014082801101b6008c07681db013a00240008005002202a408280db2b62021401180ed0b0e02bc005892b11c2003c09e80153122005e1198032802b0014128819503fa078400b4011800a04ac00280110b0e16240a08128802300040028015000a002404e882f0002041420080110cce0062008c00502520014004809d105e000408281da8003003c00083ff0021000600e8003070600741d5812b003a1fec1d580bd0012007c4198983116e26644ad800d004a000401483eb01720bec013896e8053440c0064027851e09ec0464001803a1fec1d580bd001220cc41c88cb130622dc4cc88cd12ce25cc00684ff02ce07ec04e876107d603f401382f126b64a640ea8231086a00a401580b906f60a444b186a70096015c079809f0a760002015c0090ff60eac05e8833133624944cc9179001a052487581bc80530d3c4b781310a0e02e2013c00d0ec220cc1d580bd0ff6260c45b896712e664ac09b8027220602e4023819c804f1fec14785f3017229c43b880aa804b0074006802507d602ea012c0170012007c419801d0756)) (q (ReplayFast.packedGroup 2 0xeac00387fb00161cac007800d07d602ec41883d922e6109441c81330ec204e41db838f00260c3c875933d03e9004e005872b001e003400283eb01760004099801100120eac4188589084a10040188233025100460108005806e000400880050151004600284290ff2002c0008009010a004400687610046) (ReplayFast.packedGroup 1 0xfad000249a400640018006006c0088001000a1fec1d5800b0e560024006800f07d6001c09980bb10620f64490963f08ee01640048001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43638 : (runProg 6 (evenMask 217) (s43638,get4 s43638 0) p43638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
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
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h84 h94 h96 h100 h111 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u47 := (R u111 Z2401 111)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s43638 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 Z3021 57),Z7399,(R u1 Z4 1)⟩,⟨Z657,Z4114,Z657,Z657⟩,⟨Z1461,(R Z4940 u100 100),Z1461,Z1461⟩,⟨Z2256,(R Z5703 u100 100),Z2256,Z2256⟩⟩,⟨⟨(R Z189 u100 100),Z3427,Z7674,(R Z189 u100 100)⟩,⟨(R u65 Z847 65),(R Z4323 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u114 Z1744 114),(R Z5247 u100 100),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6065,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z3663,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1044,Z4556,Z1044,Z1044⟩,⟨Z1925,Z5370,Z1925,Z1925⟩,⟨Z2664,Z6851,Z2664,Z2664⟩⟩,⟨⟨Z522,Z3837,Z522,Z522⟩,⟨Z1212,Z4775,Z1212,Z1212⟩,⟨(R Z2081 u100 100),Z5489,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2850 u63 63),Z7018,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u28 Z3080 28),Z7484,(R u65 Z24 65)⟩,⟨(R Z702 u94 94),Z4224,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u62 Z1509 62),Z4975,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2287,Z5748,Z2287,Z2287⟩⟩,⟨⟨Z271,Z3498,Z7798,Z271⟩,⟨(R u114 Z899 114),Z4362,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1808,Z5274,Z1808,Z1808⟩,⟨(R u57 Z2521 57),Z6279,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u65 Z421 65),Z3710,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1077,Z4612,Z1077,Z1077⟩,⟨Z1962,Z5393,Z1962,Z1962⟩,⟨(R u84 Z2699 84),Z6888,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z553,Z3877,Z553,Z553⟩,⟨(R u121 Z1276 121),Z4802,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,Z5535,Z2136,Z2136⟩,⟨(R u127 Z2869 127),Z7106,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3255 127),Z7569,(R u1 Z43 1)⟩,⟨(R u111 (R u71 Z746 71) 111),Z4260,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u127 Z1595 127),Z5048,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u111 Z2332 111),Z5791,(R u111 Z2332 111),(R u111 Z2332 111)⟩⟩,⟨⟨(R u7 Z306 7),Z3547,Z7833,(R u7 Z306 7)⟩,⟨Z943,(R Z4474 u100 100),Z943,Z943⟩,⟨Z1829,Z5316,Z1829,Z1829⟩,⟨(R (R u114 Z2607 114) u122 122),Z6675,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨Z467,Z3759,Z467,Z467⟩,⟨Z1118,Z4659,Z1118,Z1118⟩,⟨(R u7 Z1996 7),Z5424,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2761,Z6919,Z2761,Z2761⟩⟩,⟨⟨Z583,(R Z4002 u100 100),Z583,Z583⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z4845 u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2189,Z5578,Z2189,Z2189⟩,⟨Z2914,Z7247,Z2914,Z2914⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3353,Z7634,(R u7 (R u1 Z99 1) 7)⟩,⟨Z799,Z4286,Z799,Z799⟩,⟨(R u1 Z1672 1),Z5208,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 (R u111 Z2430 111) 127),Z5835,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩⟩,⟨⟨(R u71 Z328 71),Z3615,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1009 84),(R Z4508 u100 100),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1894,Z5338,Z1894,Z1894⟩,⟨Z2643,Z6789,Z2643,Z2643⟩⟩,⟨⟨Z487,Z3806,Z487,Z487⟩,⟨(R u7 Z1148 7),Z4715,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,Z5464,Z2044,Z2044⟩,⟨(R u126 Z2806 126),Z6965,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z625,Z4044,Z625,Z625⟩,⟨(R Z1389 u92 92),Z4884,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u111 Z2234 111),(R Z5669 u100 100),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z2942 57),Z7320,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u57 Z3034 57),Z7430,(R u1 Z12 1)⟩,⟨(R Z677 u46 46),Z4192,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1472,Z4948,Z1472,Z1472⟩,⟨Z2260,Z5714,Z2260,Z2260⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3446,Z7698,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z854 65),Z4332,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u114 Z1757 114),(R Z5254 u100 100),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6087,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z3671,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1053,Z4564,Z1053,Z1053⟩,⟨Z1937,Z5375,Z1937,Z1937⟩,⟨Z2672,Z6859,Z2672,Z2672⟩⟩,⟨⟨Z529,Z3858,Z529,Z529⟩,⟨Z1224,Z4785,Z1224,Z1224⟩,⟨(R u57 Z2089 57),Z5499,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2854,Z7026,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z3120 u92 92) u122 122) u128 128),Z7510,(R u65 Z28 65)⟩,⟨(R u7 Z707 7),Z4236,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R Z4997 u100 100),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R Z2292 u100 100),Z5756,(R Z2292 u100 100),(R Z2292 u100 100)⟩⟩,⟨⟨Z290,Z3505,Z7804,Z290⟩,⟨(R u84 Z904 84),Z4380,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1816 u100 100),Z5285,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6387,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3716,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1082,Z4623,Z1082,Z1082⟩,⟨Z1971,Z5399,Z1971,Z1971⟩,⟨(R u114 (R u84 Z2707 84) 114),Z6893,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨(R u28 Z558 28),Z3911,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1282,Z4808,Z1282,Z1282⟩,⟨(R Z2162 u46 46),Z5542,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2884,Z7158,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,Z7587,(R u65 Z63 65)⟩,⟨Z758,Z4270,Z758,Z758⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5193,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u126 Z2377 126),Z5800,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u7 Z315 7),Z3568,Z7845,(R u7 Z315 7)⟩,⟨(R u84 Z950 84),(R Z4484 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1833,Z5320,Z1833,Z1833⟩,⟨(R (R u114 Z2612 114) u122 122),Z6699,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨Z473,Z3763,Z473,Z473⟩,⟨(R Z1126 u94 94),Z4667,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2013 71),(R Z5445 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2769 u125 125),Z6926,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z593 u92 92),Z4010,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1349 28),Z4852,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2212 u47 47),Z5584,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z2926 u128 128),Z7263,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3373,Z7641,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z807 u96 96),Z4296,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u65 Z1695 65),Z5213,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u111 Z2434 111),Z5850,(R u111 Z2434 111),(R u111 Z2434 111)⟩⟩,⟨⟨(R u71 Z332 71),Z3633,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u84 Z1018 84) u92 92),Z4527,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1900,(R Z5355 u100 100),Z1900,Z1900⟩,⟨Z2649,Z6814,Z2649,Z2649⟩⟩,⟨⟨Z491,Z3821,Z491,Z491⟩,⟨(R u71 Z1163 71),Z4724,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,Z5469,Z2052,Z2052⟩,⟨(R u126 Z2813 126),Z6976,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z632,Z4064,Z632,Z632⟩,⟨Z1393,Z4895,Z1393,Z1393⟩,⟨Z2244,(R Z5676 u100 100),Z2244,Z2244⟩,⟨(R u121 Z2955 121),Z7337,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z3048 121),Z7456,(R u1 Z16 1)⟩,⟨Z683,(R Z4208 u100 100),Z683,Z683⟩,⟨Z1490,(R Z4954 u100 100),Z1490,Z1490⟩,⟨Z2271,Z5729,Z2271,Z2271⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3454,Z7717,(R u71 (R u65 Z232 65) 71)⟩,⟨Z881,Z4344,Z881,Z881⟩,⟨Z1773,Z5259,Z1773,Z1773⟩,⟨(R u111 Z2485 111),Z6155,(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨(R u71 Z369 71),Z3677,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1064,Z4580,Z1064,Z1064⟩,⟨(R Z1950 u46 46),Z5380,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2689 u20 20) u50 50),Z6869,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩⟩,⟨⟨Z541,Z3862,Z541,Z541⟩,⟨(R u57 Z1239 57),Z4790,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),Z5504,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2858,Z7056,Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u62 (R u57 Z3130 57) 62),Z7521,(R u65 Z32 65)⟩,⟨(R u7 Z719 7),Z4244,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,Z5010,Z1553,Z1553⟩,⟨Z2313,Z5766,Z2313,Z2313⟩⟩,⟨⟨Z294,Z3524,Z7818,Z294⟩,⟨(R u114 Z908 114),Z4403,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1821,Z5296,Z1821,Z1821⟩,⟨(R u121 Z2548 121),Z6513,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z440,Z3733,Z440,Z440⟩,⟨Z1100,Z4635,Z1100,Z1100⟩,⟨Z1975,Z5409,Z1975,Z1975⟩,⟨Z2740,Z6897,Z2740,Z2740⟩⟩,⟨⟨(R u28 Z565 28),Z3976,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1299 28),Z4819,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2175,Z5552,Z2175,Z2175⟩,⟨(R Z2899 u64 64),Z7200,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3323,Z7603,(R u65 Z67 65)⟩,⟨(R u32 Z774 32),Z4275,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5198,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R u126 Z2386 126),Z5812,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 Z319 71),Z3593,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z969,(R Z4494 u100 100),Z969,Z969⟩,⟨Z1837,Z5325,Z1837,Z1837⟩,⟨Z2620,Z6727,Z2620,Z2620⟩⟩,⟨⟨Z479,Z3789,Z479,Z479⟩,⟨(R u7 Z1132 7),Z4699,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5450 u100 100),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u62 Z2774 62),Z6937,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R Z597 u92 92),Z4020,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1378,Z4861,Z1378,Z1378⟩,⟨(R u111 Z2220 111),(R Z5656 u100 100),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2933 57),Z7276,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩⟩,⟨⟨⟨Z156,Z3385,Z7655,Z156⟩,⟨Z811,Z4302,Z811,Z811⟩,⟨(R u65 Z1703 65),Z5219,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u111 Z2440 111),Z5869,(R u111 Z2440 111),(R u111 Z2440 111)⟩⟩,⟨⟨(R u7 Z337 7),Z3645,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1023,Z4539,Z1023,Z1023⟩,⟨Z1909,(R Z5360 u100 100),Z1909,Z1909⟩,⟨Z2656,Z6823,Z2656,Z2656⟩⟩,⟨⟨Z500,Z3826,Z500,Z500⟩,⟨(R u71 Z1171 71),(R Z4739 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2070,Z5474,Z2070,Z2070⟩,⟨Z2825,Z6986,Z2825,Z2825⟩⟩,⟨⟨Z646,Z4084,Z646,Z646⟩,⟨(R u32 (R u28 Z1400 28) 32),Z4921,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2248,(R Z5684 u100 100),Z2248,Z2248⟩,⟨(R u121 Z2962 121),Z7349,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 Z3058 121),Z7470,(R u65 Z20 65)⟩,⟨Z693,Z4215,Z693,Z693⟩,⟨(R (R Z1498 u94 94) u125 125),Z4962,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2278,Z5736,Z2278,Z2278⟩⟩,⟨⟨Z265,Z3469,Z7778,Z265⟩,⟨(R (R Z890 u20 20) u50 50),Z4354,(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨Z1790,Z5265,Z1790,Z1790⟩,⟨Z2498,Z6257,Z2498,Z2498⟩⟩,⟨⟨(R u1 Z389 1),Z3694,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1073,Z4591,Z1073,Z1073⟩,⟨Z1955,Z5386,Z1955,Z1955⟩,⟨(R u114 Z2693 114),Z6884,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z546,Z3873,Z546,Z546⟩,⟨(R u121 Z1268 121),Z4795,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),(R Z5529 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2864,Z7070,Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u62 (R Z3194 u46 46) 62) u64 64),Z7548,(R u1 Z36 1)⟩,⟨(R u71 Z739 71),Z4254,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1579 u63 63),Z5034,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2320 u46 46),Z5781,(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨Z298,Z3533,Z7823,Z298⟩,⟨(R Z938 u20 20),Z4414,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1825,Z5307,Z1825,Z1825⟩,⟨(R u114 Z2590 114),Z6639,(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨Z456,Z3739,Z456,Z456⟩,⟨Z1105,Z4643,Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z5415,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2748,Z6909,Z2748,Z2748⟩⟩,⟨⟨Z576,Z3988,Z576,Z576⟩,⟨Z1322,(R Z4840 u100 100),Z1322,Z1322⟩,⟨(R Z2185 u122 122),Z5562,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2904 u64 64),Z7231,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3335,Z7616,(R u65 Z71 65)⟩,⟨Z785,Z4280,Z785,Z785⟩,⟨Z1659,Z5203,Z1659,Z1659⟩,⟨(R u126 Z2393 126),Z5820,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 Z324 71),Z3609,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1002 84),(R Z4504 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1871,Z5333,Z1871,Z1871⟩,⟨Z2635,Z6760,Z2635,Z2635⟩⟩,⟨⟨Z483,Z3800,Z483,Z483⟩,⟨(R u7 Z1141 7),Z4704,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2036,Z5459,Z2036,Z2036⟩,⟨(R u62 Z2787 62),Z6950,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z615,Z4036,Z615,Z615⟩,⟨Z1385,Z4873,Z1385,Z1385⟩,⟨(R u111 Z2228 111),(R Z5664 u100 100),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z2938 57),Z7298,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3417,Z7669,(R Z165 u20 20)⟩,⟨(R u1 Z830 1),Z4307,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1723,Z5225,Z1723,Z1723⟩,⟨(R u127 (R u111 Z2446 111) 127),Z6041,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩⟩,⟨⟨(R u7 Z341 7),Z3653,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1030,Z4546,Z1030,Z1030⟩,⟨Z1921,Z5365,Z1921,Z1921⟩,⟨Z2660,Z6835,Z2660,Z2660⟩⟩,⟨⟨Z517,Z3830,Z517,Z517⟩,⟨Z1182,Z4769,Z1182,Z1182⟩,⟨(R Z2077 u100 100),Z5479,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2838,Z7004,Z2838,Z2838⟩⟩,⟨⟨Z651,Z4103,Z651,Z651⟩,⟨(R u32 (R u28 Z1407 28) 32),Z4927,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2252,(R Z5691 u100 100),Z2252,Z2252⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7383,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z3022 57),Z7421,(R u1 Z5 1)⟩,⟨Z663,Z4115,Z663,Z663⟩,⟨Z1469,Z4942,Z1469,Z1469⟩,⟨Z2257,(R Z5705 u100 100),Z2257,Z2257⟩⟩,⟨⟨Z194,Z3428,Z7678,Z194⟩,⟨(R u65 Z849 65),Z4327,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u114 Z1746 114),(R Z5248 u100 100),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6075,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z3665,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1046,Z4559,Z1046,Z1046⟩,⟨Z1928,Z5371,Z1928,Z1928⟩,⟨Z2665,Z6852,Z2665,Z2665⟩⟩,⟨⟨Z523,Z3839,Z523,Z523⟩,⟨(R u84 Z1215 84),Z4777,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2082 u100 100),Z5490,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R Z2851 u63 63),Z7022,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u28 Z3091 28),Z7503,(R u65 Z25 65)⟩,⟨(R Z703 u94 94),Z4227,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u62 Z1510 62),Z4977,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2289 u100 100),Z5750,(R Z2289 u100 100),(R Z2289 u100 100)⟩⟩,⟨⟨Z287,Z3500,Z7799,Z287⟩,⟨(R u84 Z901 84),Z4363,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1813 u100 100),Z5275,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u57 Z2522 57),Z6305,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u65 Z422 65),Z3712,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1079,Z4614,Z1079,Z1079⟩,⟨Z1963,Z5394,Z1963,Z1963⟩,⟨(R u84 Z2701 84),Z6889,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u28 Z554 28),Z3878,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1277 121),Z4803,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2157 u46 46),Z5538,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2874,Z7111,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 (R u111 Z3256 111) 127),Z7571,(R u1 Z44 1)⟩,⟨(R u71 Z748 71),(R Z4266 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1597 127),Z5049,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u111 Z2334 111),Z5793,(R u111 Z2334 111),(R u111 Z2334 111)⟩⟩,⟨⟨(R u7 Z308 7),Z3550,Z7835,(R u7 Z308 7)⟩,⟨(R u84 Z945 84),(R Z4476 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1830,Z5317,Z1830,Z1830⟩,⟨(R (R u114 Z2608 114) u122 122),Z6681,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨Z469,Z3760,Z469,Z469⟩,⟨Z1121,Z4660,Z1121,Z1121⟩,⟨(R u71 Z2007 71),Z5427,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2764,Z6920,Z2764,Z2764⟩⟩,⟨⟨Z585,(R Z4004 u100 100),Z585,Z585⟩,⟨Z1341,(R Z4846 u100 100),Z1341,Z1341⟩,⟨Z2198,Z5579,Z2198,Z2198⟩,⟨Z2920,Z7257,Z2920,Z2920⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3355,Z7636,(R u7 (R u1 Z100 1) 7)⟩,⟨Z802,Z4287,Z802,Z802⟩,⟨(R u65 Z1689 65),(R Z5210 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2431 111),Z5845,(R u111 Z2431 111),(R u111 Z2431 111)⟩⟩,⟨⟨(R u71 Z329 71),Z3619,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1012 84),Z4516,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1895,(R Z5352 u100 100),Z1895,Z1895⟩,⟨Z2645,Z6802,Z2645,Z2645⟩⟩,⟨⟨Z488,Z3808,Z488,Z488⟩,⟨(R u7 Z1149 7),Z4716,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2047,Z5465,Z2047,Z2047⟩,⟨(R u126 Z2807 126),Z6971,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z628,Z4056,Z628,Z628⟩,⟨(R Z1390 u92 92),Z4885,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2239,(R Z5670 u100 100),Z2239,Z2239⟩,⟨(R u57 Z2943 57),Z7332,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u127 (R u121 Z3045 121) 127),Z7438,(R u1 Z13 1)⟩,⟨(R Z678 u46 46),Z4196,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1484,Z4949,Z1484,Z1484⟩,⟨Z2261,Z5715,Z2261,Z2261⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3447,Z7699,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z856 65),Z4334,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u114 Z1758 114),(R Z5255 u100 100),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u111 Z2481 111),Z6095,(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨(R u71 Z366 71),Z3672,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1054,Z4571,Z1054,Z1054⟩,⟨(R Z1945 u46 46),Z5377,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2674,Z6864,Z2674,Z2674⟩⟩,⟨⟨Z535,Z3859,Z535,Z535⟩,⟨(R u84 Z1227 84),(R Z4787 u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2095 57),Z5500,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2855,Z7027,Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3121 u92 92) u122 122),Z7513,(R u65 Z29 65)⟩,⟨(R u7 Z710 7),Z4239,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1518 62),(R Z4998 u100 100),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2293 u100 100),Z5757,(R Z2293 u100 100),(R Z2293 u100 100)⟩⟩,⟨⟨Z291,Z3506,Z7808,Z291⟩,⟨(R u114 (R u84 Z905 84) 114),Z4384,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1817,Z5290,Z1817,Z1817⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6435,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3718,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1086,Z4624,Z1086,Z1086⟩,⟨Z1972,Z5400,Z1972,Z1972⟩,⟨Z2719,Z6894,Z2719,Z2719⟩⟩,⟨⟨Z559,(R Z3927 u100 100),Z559,Z559⟩,⟨Z1288,Z4809,Z1288,Z1288⟩,⟨Z2164,Z5544,Z2164,Z2164⟩,⟨Z2885,Z7163,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,Z7597,(R u65 Z64 65)⟩,⟨(R u32 Z768 32),Z4271,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5194,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u126 Z2380 126),Z5808,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 Z316 7),Z3570,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z952 84),(R Z4486 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1834,Z5322,Z1834,Z1834⟩,⟨Z2613,Z6713,Z2613,Z2613⟩⟩,⟨⟨Z476,Z3784,Z476,Z476⟩,⟨(R Z1127 u94 94),Z4668,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2016 71),(R Z5446 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2770 u125 125),Z6928,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z594,Z4011,Z594,Z594⟩,⟨Z1352,Z4856,Z1352,Z1352⟩,⟨Z2213,(R Z5653 u100 100),Z2213,Z2213⟩,⟨(R Z2928 u128 128),Z7266,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3375,Z7642,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z808 u96 96),Z4298,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1698 65),Z5214,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 (R u111 Z2435 111) 127),Z5863,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩⟩,⟨⟨(R u71 Z333 71),Z3635,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4528,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1902,(R Z5356 u100 100),Z1902,Z1902⟩,⟨Z2651,Z6818,Z2651,Z2651⟩⟩,⟨⟨Z492,Z3823,Z492,Z492⟩,⟨(R u71 Z1165 71),Z4734,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2053,Z5470,Z2053,Z2053⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6978,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨Z635,Z4068,Z635,Z635⟩,⟨(R u32 (R u28 Z1395 28) 32),Z4896,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2245,(R Z5677 u100 100),Z2245,Z2245⟩,⟨(R u121 Z2956 121),Z7342,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u127 (R u121 Z3055 121) 127),Z7457,(R u1 Z17 1)⟩,⟨Z685,Z4210,Z685,Z685⟩,⟨(R (R Z1495 u94 94) u125 125),Z4956,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2272,Z5730,Z2272,Z2272⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3455,Z7722,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z886 u20 20) u50 50),Z4350,(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨Z1787,Z5261,Z1787,Z1787⟩,⟨(R u111 Z2487 111),Z6175,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R u71 Z370 71),Z3689,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1067,Z4582,Z1067,Z1067⟩,⟨Z1951,Z5382,Z1951,Z1951⟩,⟨(R (R Z2690 u20 20) u50 50),Z6874,(R (R Z2690 u20 20) u50 50),(R (R Z2690 u20 20) u50 50)⟩⟩,⟨⟨Z543,Z3863,Z543,Z543⟩,⟨(R u57 Z1242 57),Z4791,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),Z5506,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 Z2859 127),Z7059,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u62 (R u57 Z3131 57) 62),Z7534,(R u65 Z33 65)⟩,⟨(R u7 Z722 7),Z4246,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u32 Z1554 32),Z5019,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2316 u46 46) u47 47),Z5770,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩⟩,⟨⟨Z295,Z3527,Z7819,Z295⟩,⟨(R u114 Z909 114),Z4404,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1822,Z5303,Z1822,Z1822⟩,⟨(R u121 Z2550 121),Z6515,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z450,Z3735,Z450,Z450⟩,⟨Z1101,Z4636,Z1101,Z1101⟩,⟨Z1976,Z5410,Z1976,Z1976⟩,⟨Z2741,Z6899,Z2741,Z2741⟩⟩,⟨⟨(R u28 Z566 28),Z3983,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1300 28),Z4824,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2177,Z5556,Z2177,Z2177⟩,⟨(R Z2900 u64 64),Z7223,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3325,Z7608,(R u65 Z68 65)⟩,⟨(R u32 Z777 32),Z4276,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1620 32),Z5199,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u126 Z2388 126),Z5814,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 Z320 71),Z3594,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z997 84),(R Z4495 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1838,(R Z5328 u100 100),Z1838,Z1838⟩,⟨Z2623,Z6749,Z2623,Z2623⟩⟩,⟨⟨Z480,Z3793,Z480,Z480⟩,⟨(R u7 Z1135 7),Z4700,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),(R Z5451 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2780 62),Z6940,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z598 u92 92),Z4022,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1379,Z4866,Z1379,Z1379⟩,⟨(R u111 Z2222 111),(R Z5660 u100 100),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2935 57),Z7278,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3386,Z7658,(R Z162 u20 20)⟩,⟨(R u1 Z814 1),Z4303,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),Z5220,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 (R u111 Z2441 111) 127),Z6009,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩⟩,⟨⟨(R u7 Z338 7),Z3647,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1025,Z4540,Z1025,Z1025⟩,⟨Z1914,(R Z5361 u100 100),Z1914,Z1914⟩,⟨Z2657,Z6824,Z2657,Z2657⟩⟩,⟨⟨Z503,Z3827,Z503,Z503⟩,⟨(R u71 Z1172 71),Z4747,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2071,Z5476,Z2071,Z2071⟩,⟨Z2826,Z6988,Z2826,Z2826⟩⟩,⟨⟨Z647,Z4088,Z647,Z647⟩,⟨(R u32 (R u28 Z1401 28) 32),Z4922,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2249,(R Z5685 u100 100),Z2249,Z2249⟩,⟨(R u121 Z2963 121),Z7352,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3059 121),Z7474,(R u65 Z21 65)⟩,⟨Z696,Z4216,Z696,Z696⟩,⟨(R Z1499 u125 125),Z4963,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2280,Z5744,Z2280,Z2280⟩⟩,⟨⟨Z267,Z3489,Z7783,Z267⟩,⟨(R u84 Z891 84),Z4356,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1791,Z5266,Z1791,Z1791⟩,⟨(R Z2506 u128 128),Z6265,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z3696,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1074,Z4594,Z1074,Z1074⟩,⟨Z1957,Z5387,Z1957,Z1957⟩,⟨(R u114 Z2694 114),Z6885,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z547,Z3874,Z547,Z547⟩,⟨(R u121 Z1270 121),Z4796,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),(R Z5530 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 Z2865 127),Z7073,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 Z3207 126),Z7557,(R u1 Z38 1)⟩,⟨(R u111 (R u71 Z740 71) 111),Z4255,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1591,Z5037,Z1591,Z1591⟩,⟨(R u111 Z2323 111),Z5784,(R u111 Z2323 111),(R u111 Z2323 111)⟩⟩,⟨⟨(R u7 Z302 7),Z3534,Z7825,(R u7 Z302 7)⟩,⟨(R Z940 u20 20),Z4415,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1826,Z5308,Z1826,Z1826⟩,⟨(R u114 Z2596 114),Z6653,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨Z459,Z3741,Z459,Z459⟩,⟨Z1108,Z4644,Z1108,Z1108⟩,⟨(R u7 Z1987 7),(R Z5419 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2749,Z6911,Z2749,Z2749⟩⟩,⟨⟨Z577,Z3990,Z577,Z577⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z4841 u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R Z2186 u122 122),Z5564,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2908,Z7232,Z2908,Z2908⟩⟩⟩,⟨⟨⟨Z87,Z3337,Z7621,Z87⟩,⟨Z788,Z4282,Z788,Z788⟩,⟨(R u1 Z1663 1),Z5204,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2394 126),Z5821,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 Z325 71),Z3610,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1003 84),(R Z4505 u100 100),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1874,Z5335,Z1874,Z1874⟩,⟨Z2637,Z6770,Z2637,Z2637⟩⟩,⟨⟨Z484,Z3801,Z484,Z484⟩,⟨(R u7 Z1143 7),Z4711,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2038,Z5460,Z2038,Z2038⟩,⟨(R u62 Z2792 62),Z6955,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z618,Z4040,Z618,Z618⟩,⟨Z1386,Z4874,Z1386,Z1386⟩,⟨Z2230,(R Z5665 u100 100),Z2230,Z2230⟩,⟨(R u57 Z2939 57),Z7301,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3422,Z7671,(R Z166 u20 20)⟩,⟨(R u65 Z840 65),Z4308,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1727,Z5231,Z1727,Z1727⟩,⟨(R u111 Z2449 111),Z6043,(R u111 Z2449 111),(R u111 Z2449 111)⟩⟩,⟨⟨(R u7 Z342 7),Z3656,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1032,Z4547,Z1032,Z1032⟩,⟨Z1922,Z5366,Z1922,Z1922⟩,⟨Z2661,Z6838,Z2661,Z2661⟩⟩,⟨⟨Z518,Z3831,Z518,Z518⟩,⟨(R u32 Z1197 32),(R Z4772 u100 100),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2078 u100 100),Z5481,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z2847 u63 63),Z7007,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z652,Z4104,Z652,Z652⟩,⟨(R u28 Z1410 28),Z4935,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2253,(R Z5698 u100 100),Z2253,Z2253⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7384,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z3032 57),Z7423,(R u1 Z6 1)⟩,⟨(R Z675 u46 46),Z4116,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1470,Z4945,Z1470,Z1470⟩,⟨Z2258,Z5708,Z2258,Z2258⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3443,Z7680,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z851 65),Z4328,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u114 Z1755 114),(R Z5251 u100 100),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6081,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z3668,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1049,Z4560,Z1049,Z1049⟩,⟨Z1931,Z5373,Z1931,Z1931⟩,⟨Z2666,Z6856,Z2666,Z2666⟩⟩,⟨⟨Z525,Z3840,Z525,Z525⟩,⟨(R u84 Z1220 84),Z4782,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2083,Z5491,Z2083,Z2083⟩,⟨Z2852,Z7023,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3092 u64 64),Z7505,(R u65 Z26 65)⟩,⟨(R Z704 u94 94),Z4228,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u62 (R u32 Z1513 32) 62),(R Z4991 u100 100),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R Z2290 u100 100),Z5753,(R Z2290 u100 100),(R Z2290 u100 100)⟩⟩,⟨⟨Z288,Z3501,Z7801,Z288⟩,⟨(R u84 Z902 84),Z4364,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1814 u100 100),Z5282,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6333,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3713,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1080,Z4615,Z1080,Z1080⟩,⟨Z1965,Z5395,Z1965,Z1965⟩,⟨(R u114 Z2703 114),Z6890,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z555,Z3879,Z555,Z555⟩,⟨(R u121 Z1279 121),Z4804,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2159 u46 46),Z5539,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2878,Z7112,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 (R u111 Z3257 111) 127),Z7572,(R u1 Z45 1)⟩,⟨(R u111 (R u71 Z749 71) 111),(R Z4267 u100 100),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u127 Z1598 127),Z5052,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u111 Z2336 111),Z5794,(R u111 Z2336 111),(R u111 Z2336 111)⟩⟩,⟨⟨(R u7 Z309 7),Z3551,Z7842,(R u7 Z309 7)⟩,⟨(R u84 Z947 84),(R Z4478 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1831,Z5318,Z1831,Z1831⟩,⟨(R (R u114 Z2610 114) u122 122),Z6683,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨Z470,Z3761,Z470,Z470⟩,⟨(R Z1123 u94 94),Z4664,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2010 71),Z5429,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2766 u125 125),Z6923,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z587,Z4007,Z587,Z587⟩,⟨(R u28 Z1346 28),(R Z4847 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2204,Z5581,Z2204,Z2204⟩,⟨Z2923,Z7258,Z2923,Z2923⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3357,Z7637,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z805 u96 96),Z4288,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u65 Z1692 65),Z5211,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2432 111),Z5847,(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨(R u71 Z330 71),Z3620,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1015 84),Z4523,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1897,(R Z5353 u100 100),Z1897,Z1897⟩,⟨Z2646,Z6806,Z2646,Z2646⟩⟩,⟨⟨Z489,Z3809,Z489,Z489⟩,⟨(R u71 Z1158 71),Z4722,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2049,Z5466,Z2049,Z2049⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6973,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨Z629,Z4058,Z629,Z629⟩,⟨(R Z1391 u92 92),Z4886,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2242,(R Z5672 u100 100),Z2242,Z2242⟩,⟨(R u57 Z2945 57),Z7334,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u121 Z3046 121),Z7440,(R u1 Z14 1)⟩,⟨Z680,Z4200,Z680,Z680⟩,⟨Z1485,Z4950,Z1485,Z1485⟩,⟨Z2262,Z5722,Z2262,Z2262⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3451,Z7701,(R u71 (R u65 Z221 65) 71)⟩,⟨Z859,Z4340,Z859,Z859⟩,⟨(R Z1760 u100 100),(R Z5256 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u111 Z2482 111),Z6133,(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨(R u71 Z367 71),Z3674,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1056,Z4572,Z1056,Z1056⟩,⟨(R Z1948 u46 46),Z5378,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2683,Z6865,Z2683,Z2683⟩⟩,⟨⟨Z538,Z3860,Z538,Z538⟩,⟨(R Z1232 u96 96),Z4788,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2112 121),Z5501,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 Z2856 127),Z7029,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3123 u92 92) u122 122) u128 128),Z7518,(R u65 Z30 65)⟩,⟨(R u7 Z713 7),Z4240,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 Z1519 62),(R Z4999 u100 100),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2294 u100 100),Z5758,(R Z2294 u100 100),(R Z2294 u100 100)⟩⟩,⟨⟨Z292,Z3517,Z7810,Z292⟩,⟨(R u114 (R u84 Z906 84) 114),Z4392,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1819,Z5294,Z1819,Z1819⟩,⟨(R u121 Z2544 121),Z6473,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3719,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1088,Z4631,Z1088,Z1088⟩,⟨Z1973,Z5401,Z1973,Z1973⟩,⟨Z2729,Z6895,Z2729,Z2729⟩⟩,⟨⟨(R u28 Z563 28),Z3955,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1290 28),Z4810,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2171,Z5548,Z2171,Z2171⟩,⟨Z2888,Z7197,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,Z7598,(R u65 Z65 65)⟩,⟨(R u32 Z770 32),Z4272,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 Z1614 32),(R Z5196 u100 100),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u126 Z2382 126),Z5809,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 Z317 7),Z3589,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z958,(R Z4487 u100 100),Z958,Z958⟩,⟨Z1835,Z5323,Z1835,Z1835⟩,⟨Z2614,Z6719,Z2614,Z2614⟩⟩,⟨⟨Z477,Z3786,Z477,Z477⟩,⟨(R Z1128 u94 94),Z4695,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5447 u100 100),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R Z2771 u125 125),Z6931,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z595 u92 92),Z4014,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1358,Z4857,Z1358,Z1358⟩,⟨(R Z2214 u47 47),(R Z5654 u100 100),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z2929 u128 128),Z7267,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3382,Z7653,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z809 u96 96),Z4299,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u65 Z1700 65),Z5215,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 (R u111 Z2437 111) 127),Z5864,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩⟩,⟨⟨Z334,Z3642,Z334,Z334⟩,⟨(R (R u84 Z1021 84) u92 92),Z4535,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1903,(R Z5358 u100 100),Z1903,Z1903⟩,⟨Z2652,Z6820,Z2652,Z2652⟩⟩,⟨⟨Z493,Z3824,Z493,Z493⟩,⟨(R u71 Z1167 71),Z4735,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2055,Z5471,Z2055,Z2055⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6980,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z637,(R Z4076 u100 100),Z637,Z637⟩,⟨(R u28 Z1397 28),Z4899,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2246,(R Z5678 u100 100),Z2246,Z2246⟩,⟨(R u121 Z2957 121),Z7344,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R u121 Z3056 121) 127),Z7463,(R u1 Z18 1)⟩,⟨Z687,Z4211,Z687,Z687⟩,⟨(R (R Z1496 u94 94) u125 125),Z4959,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2274,Z5734,Z2274,Z2274⟩⟩,⟨⟨Z247,Z3456,Z7723,Z247⟩,⟨(R (R Z887 u20 20) u50 50),Z4351,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1788,Z5263,Z1788,Z1788⟩,⟨(R u111 Z2489 111),Z6209,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨Z386,Z3690,Z386,Z386⟩,⟨Z1070,Z4583,Z1070,Z1070⟩,⟨Z1953,Z5383,Z1953,Z1953⟩,⟨(R Z2691 u20 20),Z6876,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z544,Z3866,Z544,Z544⟩,⟨(R u57 Z1248 57),Z4792,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),(R Z5521 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 Z2860 127),Z7062,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u62 Z3181 62),Z7535,(R u65 Z34 65)⟩,⟨(R u71 Z733 71),Z4247,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u32 Z1555 32),Z5026,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2318 u46 46) u47 47),Z5772,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩⟩,⟨⟨Z296,Z3528,Z7821,Z296⟩,⟨(R u114 Z910 114),Z4408,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1823,Z5304,Z1823,Z1823⟩,⟨(R u121 Z2551 121),Z6587,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z452,Z3737,Z452,Z452⟩,⟨Z1102,Z4640,Z1102,Z1102⟩,⟨Z1977,Z5412,Z1977,Z1977⟩,⟨Z2743,Z6900,Z2743,Z2743⟩⟩,⟨⟨Z573,Z3984,Z573,Z573⟩,⟨(R u28 Z1302 28),(R Z4838 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2180,Z5557,Z2180,Z2180⟩,⟨(R Z2902 u64 64),Z7227,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3326,Z7612,(R u65 Z69 65)⟩,⟨(R u32 Z778 32),Z4278,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5200,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u126 Z2390 126),Z5818,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 Z321 71),Z3595,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z999 84),(R Z4496 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1839,Z5330,Z1839,Z1839⟩,⟨Z2632,Z6755,Z2632,Z2632⟩⟩,⟨⟨Z481,Z3795,Z481,Z481⟩,⟨(R u7 Z1137 7),Z4702,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5452 u100 100),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u62 Z2781 62),Z6941,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z599,Z4024,Z599,Z599⟩,⟨Z1381,Z4869,Z1381,Z1381⟩,⟨Z2224,(R Z5661 u100 100),Z2224,Z2224⟩,⟨(R u57 Z2936 57),Z7283,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩⟩,⟨⟨⟨Z163,Z3388,Z7667,Z163⟩,⟨(R u1 Z817 1),Z4304,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,(R Z5223 u100 100),Z1706,Z1706⟩,⟨(R u127 (R u111 Z2443 111) 127),Z6015,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩⟩,⟨⟨(R u7 Z339 7),Z3649,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1027,Z4543,Z1027,Z1027⟩,⟨Z1919,Z5363,Z1919,Z1919⟩,⟨Z2658,Z6828,Z2658,Z2658⟩⟩,⟨⟨Z514,Z3828,Z514,Z514⟩,⟨(R u71 Z1174 71),Z4749,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2072,Z5477,Z2072,Z2072⟩,⟨Z2831,Z6990,Z2831,Z2831⟩⟩,⟨⟨Z649,Z4092,Z649,Z649⟩,⟨(R u28 Z1404 28),Z4923,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2250,(R Z5689 u100 100),Z2250,Z2250⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7364,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z3060 121),Z7475,(R u65 Z22 65)⟩,⟨(R Z699 u94 94),Z4220,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z4964,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2281,Z5745,Z2281,Z2281⟩⟩,⟨⟨Z268,Z3491,Z7787,Z268⟩,⟨(R u114 (R u84 Z894 84) 114),Z4360,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1803,Z5268,Z1803,Z1803⟩,⟨Z2507,Z6269,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z415 65),Z3707,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1075,Z4596,Z1075,Z1075⟩,⟨Z1960,Z5388,Z1960,Z1960⟩,⟨(R u114 (R u84 Z2696 84) 114),Z6886,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨Z551,Z3875,Z551,Z551⟩,⟨(R u121 Z1271 121),Z4797,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),Z5532,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 Z2866 127),Z7076,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7559,(R u1 Z39 1)⟩,⟨(R u71 Z742 71),Z4256,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1592 127),Z5039,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u111 Z2325 111),Z5786,(R u111 Z2325 111),(R u111 Z2325 111)⟩⟩,⟨⟨(R u7 Z304 7),Z3545,Z7828,(R u7 Z304 7)⟩,⟨(R Z941 u20 20),Z4416,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1827,Z5310,Z1827,Z1827⟩,⟨(R u114 Z2598 114),Z6659,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨Z460,Z3756,Z460,Z460⟩,⟨Z1112,Z4655,Z1112,Z1112⟩,⟨(R u7 Z1990 7),Z5421,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2757,Z6912,Z2757,Z2757⟩⟩,⟨⟨Z579,Z3992,Z579,Z579⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z4842 u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R Z2187 u122 122),Z5567,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2910,Z7239,Z2910,Z2910⟩⟩⟩,⟨⟨⟨Z88,Z3351,Z7622,Z88⟩,⟨Z795,Z4283,Z795,Z795⟩,⟨(R u1 Z1666 1),Z5205,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2396,Z5830,Z2396,Z2396⟩⟩,⟨⟨(R u71 Z326 71),Z3611,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1006 84),(R Z4506 u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1879,Z5336,Z1879,Z1879⟩,⟨Z2638,Z6772,Z2638,Z2638⟩⟩,⟨⟨Z485,Z3803,Z485,Z485⟩,⟨(R u7 Z1145 7),Z4712,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,Z5461,Z2041,Z2041⟩,⟨(R u126 Z2800 126),Z6957,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z620,Z4042,Z620,Z620⟩,⟨Z1387,Z4876,Z1387,Z1387⟩,⟨(R u111 Z2232 111),(R Z5667 u100 100),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z2940 57),Z7303,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3424,Z7672,(R u84 Z181 84)⟩,⟨(R u65 Z843 65),Z4316,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1735 u50 50),Z5232,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2454,Z6057,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z343 7),Z3658,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1038,Z4548,Z1038,Z1038⟩,⟨Z1923,Z5368,Z1923,Z1923⟩,⟨Z2662,Z6849,Z2662,Z2662⟩⟩,⟨⟨Z519,Z3833,Z519,Z519⟩,⟨(R Z1205 u20 20),Z4773,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2079 u100 100),Z5484,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2848,Z7012,Z2848,Z2848⟩⟩,⟨⟨Z653,Z4108,Z653,Z653⟩,⟨(R u32 (R u28 Z1413 28) 32),Z4937,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2254,(R Z5700 u100 100),Z2254,Z2254⟩,⟨Z3018,Z7388,Z3018,Z3018⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z3033 57),Z7428,(R u1 Z7 1)⟩,⟨(R Z676 u46 46),Z4191,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1471,Z4947,Z1471,Z1471⟩,⟨Z2259,Z5710,Z2259,Z2259⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3445,Z7683,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z853 65),Z4330,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1756,(R Z5253 u100 100),Z1756,Z1756⟩,⟨(R (R Z2479 u47 47) u64 64),Z6083,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z3670,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1051,Z4562,Z1051,Z1051⟩,⟨Z1936,Z5374,Z1936,Z1936⟩,⟨Z2671,Z6858,Z2671,Z2671⟩⟩,⟨⟨Z526,Z3854,Z526,Z526⟩,⟨(R u84 Z1221 84),Z4784,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2086 57),Z5492,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 Z2853 127),Z7025,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3119 u92 92) u122 122) u128 128),Z7508,(R u65 Z27 65)⟩,⟨Z705,Z4235,Z705,Z705⟩,⟨(R u62 (R u32 Z1515 32) 62),(R Z4995 u100 100),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2291,Z5754,Z2291,Z2291⟩⟩,⟨⟨Z289,Z3503,Z7803,Z289⟩,⟨(R u114 (R u84 Z903 84) 114),(R Z4376 u100 100),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R Z1815 u100 100),Z5283,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6335,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z3715,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1081,Z4616,Z1081,Z1081⟩,⟨Z1968,Z5398,Z1968,Z1968⟩,⟨(R u114 (R u84 Z2705 84) 114),Z6892,(R u114 (R u84 Z2705 84) 114),(R u114 (R u84 Z2705 84) 114)⟩⟩,⟨⟨(R u28 Z556 28),Z3881,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u121 Z1280 121),Z4806,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2161 u46 46),Z5540,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2881,Z7154,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7577,(R u65 Z62 65)⟩,⟨(R u111 (R u71 Z751 71) 111),(R Z4268 u100 100),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R Z1600 u96 96),Z5054,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2346 u125 125),Z5799,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z3566,Z7844,(R u7 Z314 7)⟩,⟨(R u84 Z948 84),(R Z4483 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1832,Z5319,Z1832,Z1832⟩,⟨(R (R u114 Z2611 114) u122 122),Z6695,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨Z472,Z3762,Z472,Z472⟩,⟨(R Z1124 u94 94),Z4666,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z5444 u100 100),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R Z2767 u125 125),Z6925,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z590,Z4008,Z590,Z590⟩,⟨(R u28 Z1347 28),Z4850,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2210 u47 47),Z5582,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z2925 u128 128),Z7261,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3359,Z7639,(R u71 (R u65 Z115 65) 71)⟩,⟨Z806,Z4294,Z806,Z806⟩,⟨(R u65 Z1694 65),Z5212,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 (R u111 Z2433 111) 127),Z5848,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩⟩,⟨⟨(R u71 Z331 71),Z3632,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4524,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1898,(R Z5354 u100 100),Z1898,Z1898⟩,⟨Z2647,Z6809,Z2647,Z2647⟩⟩,⟨⟨Z490,Z3818,Z490,Z490⟩,⟨(R u71 Z1161 71),Z4723,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2050,Z5468,Z2050,Z2050⟩,⟨(R u126 Z2812 126),Z6975,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z631,Z4060,Z631,Z631⟩,⟨(R Z1392 u92 92),Z4887,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2243,(R Z5673 u100 100),Z2243,Z2243⟩,⟨(R u57 Z2948 57),Z7336,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3047 121),Z7443,(R u1 Z15 1)⟩,⟨Z682,(R Z4207 u100 100),Z682,Z682⟩,⟨Z1487,Z4952,Z1487,Z1487⟩,⟨Z2269,Z5723,Z2269,Z2269⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3452,Z7714,(R u71 (R u65 Z231 65) 71)⟩,⟨Z864,Z4342,Z864,Z864⟩,⟨Z1765,Z5258,Z1765,Z1765⟩,⟨(R u111 Z2484 111),Z6151,(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨(R u71 Z368 71),Z3675,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1058,Z4576,Z1058,Z1058⟩,⟨(R Z1949 u46 46),Z5379,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2688 u20 20) u50 50),Z6867,(R (R Z2688 u20 20) u50 50),(R (R Z2688 u20 20) u50 50)⟩⟩,⟨⟨Z540,Z3861,Z540,Z540⟩,⟨Z1235,Z4789,Z1235,Z1235⟩,⟨(R u121 Z2115 121),Z5503,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2857,Z7053,Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u62 (R u57 Z3129 57) 62),Z7520,(R u65 Z31 65)⟩,⟨(R u7 Z716 7),Z4243,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1520 62),(R Z5000 u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2295,Z5759,Z2295,Z2295⟩⟩,⟨⟨Z293,Z3519,Z7813,Z293⟩,⟨Z907,Z4396,Z907,Z907⟩,⟨Z1820,Z5295,Z1820,Z1820⟩,⟨(R u121 Z2547 121),Z6477,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z436,Z3722,Z436,Z436⟩,⟨Z1098,Z4632,Z1098,Z1098⟩,⟨Z1974,Z5408,Z1974,Z1974⟩,⟨Z2735,Z6896,Z2735,Z2735⟩⟩,⟨⟨Z564,Z3966,Z564,Z564⟩,⟨(R u28 Z1291 28),Z4811,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2173,Z5549,Z2173,Z2173⟩,⟨Z2897,Z7198,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3322,Z7601,(R u65 Z66 65)⟩,⟨Z771,Z4274,Z771,Z771⟩,⟨(R u32 (R u28 Z1617 28) 32),Z5197,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R u126 Z2384 126),Z5811,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u71 Z318 71),Z3591,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z961,(R Z4488 u100 100),Z961,Z961⟩,⟨Z1836,Z5324,Z1836,Z1836⟩,⟨Z2619,Z6722,Z2619,Z2619⟩⟩,⟨⟨Z478,Z3787,Z478,Z478⟩,⟨Z1129,Z4696,Z1129,Z1129⟩,⟨(R u71 Z2019 71),(R Z5449 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2772,Z6934,Z2772,Z2772⟩⟩,⟨⟨(R Z596 u92 92),Z4019,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1359,Z4859,Z1359,Z1359⟩,⟨(R Z2215 u47 47),(R Z5655 u100 100),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z2930 u128 128),Z7268,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3384,Z7654,Z141⟩,⟨(R Z810 u96 96),Z4300,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u65 Z1701 65),Z5218,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z5866,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩⟩,⟨⟨(R u7 Z335 7),Z3644,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4536,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1905,(R Z5359 u100 100),Z1905,Z1905⟩,⟨Z2655,Z6822,Z2655,Z2655⟩⟩,⟨⟨Z499,Z3825,Z499,Z499⟩,⟨(R u71 Z1169 71),Z4736,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2059,Z5473,Z2059,Z2059⟩,⟨(R u126 Z2818 126),Z6983,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z644,Z4080,Z644,Z644⟩,⟨(R u28 Z1398 28),Z4901,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2247,(R Z5680 u100 100),Z2247,Z2247⟩,⟨(R u121 Z2961 121),Z7347,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R u121 Z3057 121) 127),Z7464,(R u65 Z19 65)⟩,⟨Z691,Z4212,Z691,Z691⟩,⟨(R (R Z1497 u94 94) u125 125),Z4961,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2275,Z5735,Z2275,Z2275⟩⟩,⟨⟨Z263,Z3458,Z7725,Z263⟩,⟨(R (R Z888 u20 20) u50 50),Z4352,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1789,Z5264,Z1789,Z1789⟩,⟨Z2491,Z6219,Z2491,Z2491⟩⟩,⟨⟨Z387,Z3691,Z387,Z387⟩,⟨Z1072,Z4584,Z1072,Z1072⟩,⟨Z1954,Z5385,Z1954,Z1954⟩,⟨(R (R Z2692 u20 20) u50 50),Z6879,(R (R Z2692 u20 20) u50 50),(R (R Z2692 u20 20) u50 50)⟩⟩,⟨⟨Z545,Z3868,Z545,Z545⟩,⟨(R u121 Z1265 121),Z4794,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2123 121),(R Z5527 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 Z2862 127),Z7064,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩⟩,⟨⟨⟨Z35,(R u62 Z3192 62),Z7537,Z35⟩,⟨(R u71 Z736 71),Z4248,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u32 Z1556 32),Z5027,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2319 u46 46) u47 47),Z5780,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩⟩,⟨⟨Z297,Z3531,Z7822,Z297⟩,⟨Z917,Z4412,Z917,Z917⟩,⟨Z1824,Z5305,Z1824,Z1824⟩,⟨(R u114 Z2589 114),Z6633,(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨Z453,Z3738,Z453,Z453⟩,⟨Z1103,Z4642,Z1103,Z1103⟩,⟨(R u7 Z1981 7),Z5413,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2744,Z6905,Z2744,Z2744⟩⟩,⟨⟨Z574,Z3986,Z574,Z574⟩,⟨Z1313,(R Z4839 u100 100),Z1313,Z1313⟩,⟨(R Z2183 u122 122),Z5559,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2903 u64 64),Z7229,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3328,Z7614,(R u65 Z70 65)⟩,⟨Z780,Z4279,Z780,Z780⟩,⟨(R (R u32 Z1630 32) u64 64),Z5201,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u126 Z2391 126),Z5819,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z322 71),Z3596,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1000 84),(R Z4500 u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1844,Z5331,Z1844,Z1844⟩,⟨Z2634,Z6759,Z2634,Z2634⟩⟩,⟨⟨Z482,Z3799,Z482,Z482⟩,⟨(R u7 Z1139 7),Z4703,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z5457,Z2030,Z2030⟩,⟨(R u62 Z2786 62),Z6942,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z609,Z4035,Z609,Z609⟩,⟨Z1384,Z4871,Z1384,Z1384⟩,⟨(R u111 Z2226 111),(R Z5663 u100 100),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z2937 57),Z7295,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3390,Z7668,(R Z164 u20 20)⟩,⟨(R u1 Z823 1),Z4306,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,Z5224,Z1712,Z1712⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6029,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩⟩,⟨⟨(R u7 Z340 7),Z3651,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1028,Z4544,Z1028,Z1028⟩,⟨Z1920,Z5364,Z1920,Z1920⟩,⟨Z2659,Z6830,Z2659,Z2659⟩⟩,⟨⟨Z515,Z3829,Z515,Z515⟩,⟨(R u71 Z1175 71),Z4768,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2076,Z5478,Z2076,Z2076⟩,⟨Z2832,Z6991,Z2832,Z2832⟩⟩,⟨⟨Z650,Z4096,Z650,Z650⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z4925 u100 100),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2251,(R Z5690 u100 100),Z2251,Z2251⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7366,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3071,Z7479,(R u65 Z23 65)⟩,⟨(R Z701 u94 94),Z4223,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u62 Z1507 62),(R Z4967 u100 100),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2284,Z5747,Z2284,Z2284⟩⟩,⟨⟨Z269,Z3495,Z7792,Z269⟩,⟨(R u114 Z897 114),Z4361,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1805,Z5270,Z1805,Z1805⟩,⟨(R u57 Z2518 57),Z6271,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u65 Z418 65),Z3708,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1076,Z4610,Z1076,Z1076⟩,⟨Z1961,Z5390,Z1961,Z1961⟩,⟨Z2697,Z6887,Z2697,Z2697⟩⟩,⟨⟨(R u28 Z552 28),Z3876,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1274 121),(R Z4801 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2131,Z5533,Z2131,Z2131⟩,⟨(R u127 Z2868 127),Z7078,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 (R u111 Z3254 111) 127),Z7562,(R u1 Z41 1)⟩,⟨(R u71 Z745 71),Z4258,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1594 127),Z5040,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2330,Z5789,Z2330,Z2330⟩⟩,⟨⟨(R u7 Z305 7),Z3546,Z7832,(R u7 Z305 7)⟩,⟨(R Z942 u20 20),(R Z4472 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1828,(R Z5315 u100 100),Z1828,Z1828⟩,⟨(R u114 Z2602 114),Z6673,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z461,Z3758,Z461,Z461⟩,⟨Z1114,Z4656,Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z5423,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2758,Z6917,Z2758,Z2758⟩⟩,⟨⟨Z581,Z3996,Z581,Z581⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z4844 u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2188 u122 122),Z5570,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2911,Z7246,Z2911,Z2911⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3352,Z7623,(R u7 (R u1 Z89 1) 7)⟩,⟨Z797,Z4284,Z797,Z797⟩,⟨(R u1 Z1669 1),Z5206,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u111 Z2428 111),Z5833,(R u111 Z2428 111),(R u111 Z2428 111)⟩⟩,⟨⟨(R u71 Z327 71),Z3613,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1008 84),(R Z4507 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1893,Z5337,Z1893,Z1893⟩,⟨Z2642,Z6788,Z2642,Z2642⟩⟩,⟨⟨Z486,Z3805,Z486,Z486⟩,⟨(R u7 Z1146 7),Z4714,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2042,Z5462,Z2042,Z2042⟩,⟨(R u126 (R u114 Z2803 114) 126),Z6959,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨Z621,Z4043,Z621,Z621⟩,⟨(R Z1388 u92 92),Z4881,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u111 Z2233 111),(R Z5668 u100 100),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z2941 57),Z7314,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3425,Z7673,(R u84 Z184 84)⟩,⟨(R u65 Z845 65),(R Z4322 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,Z5233,Z1743,Z1743⟩,⟨Z2472,Z6059,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z344 7),Z3661,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1041,Z4555,Z1041,Z1041⟩,⟨Z1924,Z5369,Z1924,Z1924⟩,⟨Z2663,Z6850,Z2663,Z2663⟩⟩,⟨⟨Z520,Z3835,Z520,Z520⟩,⟨(R u84 Z1209 84),Z4774,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2080,Z5486,Z2080,Z2080⟩,⟨(R Z2849 u63 63),Z7016,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z654,Z4112,Z654,Z654⟩,⟨Z1447,Z4938,Z1447,Z1447⟩,⟨Z2255,(R Z5702 u100 100),Z2255,Z2255⟩,⟨(R u57 Z3020 57),Z7393,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43638 ok43638)
