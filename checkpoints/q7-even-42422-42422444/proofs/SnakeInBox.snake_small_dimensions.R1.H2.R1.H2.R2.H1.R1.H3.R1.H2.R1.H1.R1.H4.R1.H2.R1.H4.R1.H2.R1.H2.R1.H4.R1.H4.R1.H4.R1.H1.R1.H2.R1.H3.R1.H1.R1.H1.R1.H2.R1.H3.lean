import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s29237 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 90117) (lf 90117)) (node (lf 55528894308389) (lf 123156577386536) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377182341) (lf 8855392030659290234956) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 7305766427282834440228) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 92919873962120) (lf 9371999926323713490988) (lf 92919873962120) (lf 92919873962120)) (node (lf 16040845519) (lf 9150621006130030886998) (lf 16040845519) (lf 16040845519)) (lf 9372026984762366017742)) (node (node (lf 46732801155093) (lf 1008906378532012056) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124826914795094032) (lf 918834385582129206) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526426865689) (lf 5534689829625983565832) (lf 66526426865689) (lf 66526426865689)) (lf 2105565)) (node (node (lf 85837127663781805736230924) (lf 8633850931400998748188) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 105015911211163) (lf 9371999934020294885434) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144036915261587614) (lf 8191075026037589147668) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3195173))) (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 9150395803058917769260) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630405) (lf 9150621000632472748108) (lf 1630405) (lf 1630405)) (node (lf 7584194667) (lf 882798992432857130) (lf 7584194667) (lf 7584194667))) (node (node (lf 647185) (lf 12214255627) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 125356405981236) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 1117019159478976602) (lf 6107603027) (lf 6107603027)) (lf 16175194289)) (node (node (lf 47832447000599) (lf 737304) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482915) (lf 9150548930943806783542) (lf 1482915) (lf 1482915)) (node (lf 104576584825608357357961242) (lf 7010510420318724866056) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 140754603065534)) (node (node (lf 6375612447) (lf 117658213859356) (lf 6375612447) (lf 6375612447)) (node (lf 1564735) (lf 123159530176596) (lf 1564735) (lf 1564735)) (node (lf 15101272225) (lf 7969714098252183502870) (lf 15101272225) (lf 15101272225)) (lf 3211569))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (node (lf 6715398561535624495238) (lf 123156845821996) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129206375243971) (lf 1117009263874228308) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175177901) (lf 8781623061066245931070) (lf 16175177901) (lf 16175177901))) (node (node (lf 927837191354318982) (lf 1008892084880637976) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 103915460010125) (lf 8634040095779488186420) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311307415701) (lf 9371999954911015813216) (lf 119311307415701) (lf 119311307415701)) (lf 8523817079)) (node (node (lf 2214797335) (lf 1035944469373550616) (lf 2214797335) (lf 2214797335)) (node (lf 103366241058964) (lf 112162668904506) (lf 103366241058964) (lf 103366241058964)) (node (lf 15101305037) (lf 7010429357724455305228) (lf 15101305037) (lf 15101305037)) (lf 3318163)) (node (node (lf 14966841503) (lf 9371864809538799108124) (lf 14966841503) (lf 14966841503)) (node (lf 1144019321196232862) (lf 15301640282) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 107598678076773038304034852) (lf 7969741122048971030554) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3522875))) (node (node (node (lf 1630343) (lf 3473785) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 9150539918246993887276) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854107422429315212) (lf 9371999948313946046548) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507192090855)) (node (node (lf 1319057) (lf 1026915279751708696) (lf 1319057) (lf 1319057)) (node (lf 7449600047) (lf 102266795671606) (lf 7449600047) (lf 7449600047)) (node (lf 122609976533143) (lf 9372026982006338224234) (lf 122609976533143) (lf 122609976533143)) (lf 2097401)) (node (node (lf 50031738724379) (lf 1026943867054456856) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120623145) (lf 7896161328929044070458) (lf 8120623145) (lf 8120623145)) (node (lf 69825364451407) (lf 7969786150348663422988) (lf 69825364451407) (lf 69825364451407)) (lf 3326223)) (node (node (lf 123156108132508) (lf 9150666010240467468316) (lf 123156108132508) (lf 123156108132508)) (node (lf 11953940561512599404548) (lf 139653278580836) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15973802150) (lf 8191210140623480274976) (lf 15973802150) (lf 15973802150)) (lf 3342663)))) (node (node (node (node (lf 155659) (lf 3539291) (lf 155659) (lf 155659)) (node (lf 95119098552483) (lf 131952670539816) (lf 95119098552483) (lf 95119098552483)) (node (lf 12027736546106338197510) (lf 1008918473160212556) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076604459) (lf 792724800862027814) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552868493) (lf 1105944) (lf 112711552868493) (lf 112711552868493)) (node (lf 58827831877675) (lf 100067638165556) (lf 58827831877675) (lf 58827831877675)) (node (lf 1974479) (lf 9150666042126304673878) (lf 1974479) (lf 1974479)) (lf 9372026984762097385646)) (node (node (lf 117108525670547) (lf 1080963973643681816) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318390276241) (lf 8855355989767643299894) (lf 97318390276241) (lf 97318390276241)) (node (lf 136903762043093) (lf 5682272789415183171592) (lf 136903762043093) (lf 136903762043093)) (lf 1810621)) (node (node (lf 121506840682645) (lf 810733700873879580) (lf 121506840682645) (lf 121506840682645)) (node (lf 4094124077) (lf 116561923440716) (lf 4094124077) (lf 4094124077)) (node (lf 12986944728738600517664) (lf 7969786154746709934100) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3162407))) (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 8855256905078282829868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630345) (lf 9371999943915899535436) (lf 1630345) (lf 1630345)) (node (lf 7584194661) (lf 972874283515314224) (lf 7584194661) (lf 7584194661))) (node (node (lf 647215) (lf 15435874315) (lf 647215) (lf 647215)) (node (lf 33538124898341) (lf 136351522422836) (lf 33538124898341) (lf 33538124898341)) (node (lf 5839151123) (lf 1117024657037197402) (lf 5839151123) (lf 5839151123)) (lf 974965)) (node (node (lf 84023517546408279848181766) (lf 15704342552) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1499283) (lf 8634085132875273601078) (lf 1499283) (lf 1499283)) (node (lf 1810525) (lf 7969849198544423469064) (lf 1810525) (lf 1810525)) (lf 17249067249)) (node (node (lf 4228112407) (lf 126454307012636) (lf 4228112407) (lf 4228112407)) (node (lf 11732412989545260630046) (lf 131955623329876) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913040483) (lf 7010501420816051503126) (lf 6913040483) (lf 6913040483)) (lf 3424565))) (node (node (node (lf 13221601413) (lf 3457393) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 131952938975276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128656686547147) (lf 8855446078252865290324) (lf 128656686547147) (lf 128656686547147)) (node (lf 8855504637150434525356) (lf 909834883848290372) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3288473613) (lf 819747494782369816) (lf 3288473613) (lf 3288473613)) (node (lf 8707709974640019669132) (lf 1053941275965472820) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 120960574849172) (lf 9371981942711529554020) (lf 120960574849172) (lf 120960574849172)) (lf 8523800679)) (node (node (lf 5972893719) (lf 1144030862041055256) (lf 5972893719) (lf 5972893719)) (node (lf 3691307031) (lf 123157785346106) (lf 3691307031) (lf 3691307031)) (node (lf 14832738461) (lf 7969660049559096819724) (lf 14832738461) (lf 14832738461)) (lf 3211529)) (node (node (lf 53328528793629) (lf 8486457122796149047324) (lf 53328528793629) (lf 53328528793629)) (node (lf 4765294659) (lf 16643981402) (lf 4765294659) (lf 4765294659)) (node (lf 129757741613220) (lf 8191210137324945391642) (lf 129757741613220) (lf 129757741613220)) (lf 3277119))) (node (node (node (lf 9740061023700435124228) (lf 3375485) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727112224777) (lf 1026915279752085548) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731147) (lf 1026938369496268886) (lf 7449731147) (lf 7449731147)) (lf 140203907735783)) (node (node (lf 1812111379) (lf 837768490630152216) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 112162400469046) (lf 16040468655) (lf 16040468655)) (node (lf 118761685827734) (lf 720652914447876108) (lf 118761685827734) (lf 118761685827734)) (lf 1040507)) (node (node (lf 86871888846994) (lf 1144037459110920216) (lf 86871888846994) (lf 86871888846994)) (node (lf 8120606745) (lf 9150539925943575281722) (lf 8120606745) (lf 8120606745)) (node (lf 123710025162959) (lf 8191210129628363997196) (lf 123710025162959) (lf 123710025162959)) (lf 3277079)) (node (node (lf 2617548835) (lf 8412490009113151242280) (lf 2617548835) (lf 2617548835)) (node (lf 15369543875) (lf 139653412798566) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243941) (lf 7969903254934091546656) (lf 62129454243941) (lf 62129454243941)) (lf 3490125)))) (node (node (node (node (lf 548883) (lf 3408225) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 9371909852132142661672) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893165251) (lf 8486511192379956658252) (lf 13893165251) (lf 13893165251)) (node (lf 109412288167125515646877738) (lf 891803992664358950) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 112711552966797) (lf 810733703893778460) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204361732267) (lf 102266661453876) (lf 129204361732267) (lf 129204361732267)) (node (lf 16175079629) (lf 1035951066443415642) (lf 16175079629) (lf 16175079629)) (lf 1657386792662171752)) (node (node (lf 117110136348821) (lf 918836583665713176) (lf 117110136348821) (lf 117110136348821)) (node (lf 797232803100295312) (lf 954863182601158710) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 15101272277) (lf 675614717875765256) (lf 15101272277) (lf 15101272277)) (lf 14093884496544902529118)) (node (node (lf 8117414157133615939732) (lf 8264961085922410414108) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4094009373) (lf 125358016593996) (lf 4094009373) (lf 4094009373)) (node (lf 15101321433) (lf 8781505944386189901844) (lf 15101321433) (lf 15101321433)) (lf 3309863))) (node (node (node (lf 4630585349) (lf 3342697) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 8412553061706957799468) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564237449) (lf 963886874530332756) (lf 14564237449) (lf 14564237449)) (node (lf 7315693613) (lf 882809987549134910) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433745) (lf 16644104312) (lf 1433745) (lf 1433745)) (node (lf 26941055082509) (lf 8633995059783214399540) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972369477) (lf 9150612004428334268512) (lf 48933972369477) (lf 48933972369477)) (lf 1007715)) (node (node (lf 819742003734659206) (lf 112156226453528) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094074917) (lf 9150611981338590085174) (lf 4094074917) (lf 4094074917)) (node (lf 6241869853) (lf 972852293282758664) (lf 6241869853) (lf 6241869853)) (lf 17248952545)) (node (node (lf 10805829783) (lf 139648446742556) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309471) (lf 123159664394326) (lf 105015911309471) (lf 105015911309471)) (node (lf 57731139264581) (lf 8191210135125922136086) (lf 57731139264581) (lf 57731139264581)) (lf 3227961))) (node (node (node (lf 7231862348606289805445) (lf 3424627) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241189) (lf 8412634126500250615852) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710733) (lf 8855464092651374805076) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826572574823) (lf 972888577166475338) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9731940489) (lf 1026913080728420376) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 8855446060660679245876) (lf 3288719399) (lf 3288719399)) (node (lf 52232775720983) (lf 9150666049822886068324) (lf 52232775720983) (lf 52232775720983)) (lf 7986798647)) (node (node (lf 5972893717) (lf 1035945568885194776) (lf 5972893717) (lf 5972893717)) (node (lf 12819292327) (lf 131953878499386) (lf 12819292327) (lf 12819292327)) (node (lf 53332690034767) (lf 7010456379322219577356) (lf 53332690034767) (lf 53332690034767)) (lf 3326217)) (node (node (lf 53328528777233) (lf 9150593952646429409308) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624713411) (lf 128657893703776) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 7969903251635556663322) (lf 61029942616103) (lf 61029942616103)) (lf 3178821))) (node (node (node (lf 11342585993) (lf 3473789) (lf 11342585993) (lf 11342585993)) (node (lf 7046766601) (lf 8855446056262632734764) (lf 7046766601) (lf 7046766601)) (node (lf 1695947) (lf 1117010363385856086) (lf 1695947) (lf 1695947)) (lf 140203907735727)) (node (node (lf 1220755) (lf 98962086723608) (lf 1220755) (lf 1220755)) (node (lf 12819226791) (lf 123157516910646) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348821) (lf 909809595953266710) (lf 53332287348821) (lf 53332287348821)) (lf 1007709)) (node (node (lf 1286173) (lf 1080990361923141656) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 1053944574500356154) (lf 1531963) (lf 1531963)) (node (lf 140202833862815) (lf 5903633724897170210836) (lf 140202833862815) (lf 140202833862815)) (lf 3440925)) (node (node (lf 11476967587) (lf 6863008542915004121128) (lf 11476967587) (lf 11476967587)) (node (lf 14295867589) (lf 136355548954736) (lf 14295867589) (lf 14295867589)) (node (lf 66527500754985) (lf 6494001601647080685604) (lf 66527500754985) (lf 66527500754985)) (lf 3473749)))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 98967589650476) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503843527) (lf 9371954907919625748556) (lf 15503843527) (lf 15503843527)) (node (lf 1071986469458493610) (lf 7305766430581369323562) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 918828892453732493) (lf 12080701492) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1053937981860438178) (lf 116560312827956) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1974417) (lf 1144037459110920282) (lf 1974417) (lf 1974417)) (lf 16175194349)) (node (node (lf 954862087519248530) (lf 1116994970222805016) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1080961229026295952) (lf 9150539923744552026166) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 51133398212635) (lf 720650714149552136) (lf 51133398212635) (lf 51133398212635)) (lf 141304358887647)) (node (node (lf 1302559) (lf 8855274910680699322396) (lf 1302559) (lf 1302559)) (node (lf 12685107357) (lf 136353133035596) (lf 12685107357) (lf 12685107357)) (node (lf 15101305049) (lf 972858890352525332) (lf 15101305049) (lf 15101305049)) (lf 3244331))) (node (node (node (lf 4630683653) (lf 3457387) (lf 4630683653) (lf 4630683653)) (node (lf 127004935774371) (lf 112161729380396) (lf 127004935774371) (lf 127004935774371)) (node (lf 58829979623499) (lf 1008922871206723668) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726093) (lf 891817186803892286) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695879) (lf 837755296490422296) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 8412670159695316156468) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726248130400632852) (lf 9150621011627589025888) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 991349)) (node (node (lf 7896026205551422750854) (lf 1117004865827602456) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058213) (lf 8855491097756464660534) (lf 12685058213) (lf 12685058213)) (node (lf 6241820749) (lf 6051198665889813790732) (lf 6241820749) (lf 6241820749)) (lf 3195139)) (node (node (lf 12819095707) (lf 8412634117704157593628) (lf 12819095707) (lf 12819095707)) (node (lf 140200551833759) (lf 131955757547606) (lf 140200551833759) (lf 140200551833759)) (node (lf 59930162274341) (lf 1071939182069088278) (lf 59930162274341) (lf 59930162274341)) (lf 3391803))) (node (node (node (lf 581639) (lf 3375481) (lf 581639) (lf 581639)) (node (lf 2751782921) (lf 9371864818334892130348) (lf 2751782921) (lf 2751782921)) (node (lf 13758980293) (lf 9150621005030519259220) (lf 13758980293) (lf 13758980293)) (lf 110621361578709332567834670)) (node (node (lf 10805715081) (lf 11543085080) (lf 10805715081) (lf 10805715081)) (node (lf 4228243499) (lf 9150639001836842729524) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151126) (lf 9150666050922397696102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121147481)) (node (node (lf 5972893705) (lf 123151745499160) (lf 5972893705) (lf 5972893705)) (node (lf 3691421737) (lf 7896125300132025040954) (lf 3691421737) (lf 3691421737)) (node (lf 69825498701911) (lf 7010501415318493364236) (lf 69825498701911) (lf 69825498701911)) (lf 3211535)) (node (node (lf 10625756950164884619280) (lf 9150611967044938924060) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55530505150531) (lf 126459138850916) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214782563847118798918) (lf 7969759139746015428640) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211591))) (node (node (node (lf 352267) (lf 3383707) (lf 352267) (lf 352267)) (node (lf 97318121808009) (lf 9150611975841031946284) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893198023) (lf 9150593984532266614870) (lf 13893198023) (lf 13893198023)) (lf 140203773485263)) (node (node (lf 1220629) (lf 837769590141796376) (lf 1220629) (lf 1220629)) (node (lf 62125695672361) (lf 131953610063926) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287348761) (lf 999903578733396030) (lf 53332287348761) (lf 53332287348761)) (lf 892989)) (node (node (lf 18143888187405) (lf 1117024657037197336) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751533025091626) (lf 8855464078357723643962) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1008928926440472734) (lf 7010456383720266088468) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3244321)) (node (node (lf 1400995) (lf 112161460944936) (lf 1400995) (lf 1400995)) (node (lf 14295801989) (lf 8265096220299510841420) (lf 14295801989) (lf 14295801989)) (node (lf 66528037642281) (lf 7010555471708161441828) (lf 66528037642281) (lf 66528037642281)) (lf 3408215))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 125355600674856) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 9150539935839179931724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930565173291) (lf 7969849213937586257956) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 81000834017446539126980612) (lf 85770966892568) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768366002312) (lf 9150666019036560490540) (lf 96768366002312) (lf 96768366002312)) (node (lf 1695949) (lf 9371981935014948159574) (lf 1695949) (lf 1695949)) (lf 9372026984762366017710)) (node (node (lf 46732801187861) (lf 1026920777309929496) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524526761) (lf 8265060179407863906358) (lf 97318524526761) (lf 97318524526761)) (node (lf 66526963769369) (lf 5903624711100845686792) (lf 66526963769369) (lf 66526963769369)) (lf 2105533)) (node (node (lf 86322065875085) (lf 8855211860285916020764) (lf 86322065875085) (lf 86322065875085)) (node (lf 855787295844155546) (lf 9150666026733141884986) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1843297) (lf 7969732111551181389844) (lf 1843297) (lf 1843297)) (lf 3227941))) (node (node (node (lf 1597587) (lf 3506533) (lf 1597587) (lf 1597587)) (node (lf 125906229436549) (lf 100067101294636) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564253893) (lf 9371981929517390020684) (lf 14564253893) (lf 14564253893)) (node (lf 7315742821) (lf 972870984980430890) (lf 7315742821) (lf 7315742821))) (node (node (lf 253963) (lf 14227767303) (lf 253963) (lf 253963)) (node (lf 26941055131685) (lf 126455917625396) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933395) (lf 1144040757645852762) (lf 5704933395) (lf 5704933395)) (lf 16175177905)) (node (node (lf 84022336846697872777953286) (lf 15033171992) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482899) (lf 9371909859828724056118) (lf 1482899) (lf 1482899)) (node (lf 104576584825608357357895706) (lf 747672311913824264) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 140754602934462)) (node (node (lf 2080595991) (lf 10469720092) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705591) (lf 125358553464916) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345441441) (lf 8191075027137100775446) (lf 141302345441441) (lf 141302345441441)) (lf 3244337))) (node (node (node (lf 13221568645) (lf 3375473) (lf 13221568645) (lf 13221568645)) (node (lf 8486285992611741450374) (lf 125355869110316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129206509461699) (lf 1144030862041104468) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906676941) (lf 999903577860980798) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187857) (lf 1053928081825431576) (lf 1187857) (lf 1187857)) (node (lf 6936768500368374268044) (lf 9150548929844295155764) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120960776315076) (lf 9150666047623862812768) (lf 120960776315076) (lf 120960776315076)) (lf 8121147495)) (node (node (lf 48930482233367) (lf 1053958868151468056) (lf 48930482233367) (lf 48930482233367)) (node (lf 1499191) (lf 116560715481146) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 7231790286609372577804) (lf 15101304989) (lf 15101304989)) (lf 3482023)) (node (node (lf 8191210140627843104918) (lf 954848888949997596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1144019320927797406) (lf 15435874394) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15839568068) (lf 7969759136447480545306) (lf 15839568068) (lf 15839568068)) (lf 3277117))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 963864884297777196) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 9150666041026793046100) (lf 1695823) (lf 1695823)) (lf 140203907735787)) (node (node (lf 1450129) (lf 1080958476085461016) (lf 1450129) (lf 1450129)) (node (lf 11879702699) (lf 7527109351664846848054) (lf 11879702699) (lf 11879702699)) (node (lf 122060287959238) (lf 9372063010803357253738) (lf 122060287959238) (lf 122060287959238)) (lf 17181909208)) (node (node (lf 85231410240267290920763402) (lf 1035951066443415576) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120623129) (lf 954865381624414266) (lf 8120623129) (lf 8120623129)) (node (lf 69825364451359) (lf 7231979437793722482700) (lf 69825364451359) (lf 69825364451359)) (lf 3195157)) (node (node (lf 123156108132496) (lf 9372062967922403770396) (lf 123156108132496) (lf 123156108132496)) (node (lf 11953940565910645915652) (lf 128658296356966) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503769766) (lf 855771897110446112) (lf 15503769766) (lf 15503769766)) (lf 3195211)))) (node (node (node (node (lf 286731) (lf 3277151) (lf 286731) (lf 286731)) (node (lf 99517145063587) (lf 136350717116456) (lf 99517145063587) (lf 99517145063587)) (node (lf 12027736550504384708614) (lf 1053954470105006156) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 109412288176133265261609034) (lf 7231979452087373643814) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 95118293049477) (lf 196619) (lf 95118293049477) (lf 95118293049477)) (node (lf 90067113590792198824411146) (lf 7896026217641687826484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1843405) (lf 9372026971011221946454) (lf 1843405) (lf 1843405)) (lf 9372022478413690945710)) (node (node (lf 117110136283283) (lf 1116992771199516696) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030833321) (lf 9150503894947532996662) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101272279) (lf 5903633718300100444168) (lf 15101272279) (lf 15101272279)) (lf 140753327849660)) (node (node (lf 121506572181645) (lf 100066027552796) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094124061) (lf 117661435084876) (lf 4094124061) (lf 4094124061)) (node (lf 1585320401457348640) (lf 7231979442191768993812) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3211559))) (node (node (node (lf 872488965) (lf 3178857) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 9150404810258172526636) (lf 1368103) (lf 1368103)) (node (lf 14564253833) (lf 9150666036628746534988) (lf 14564253833) (lf 14564253833)) (node (lf 7584194637) (lf 7305793463174249873470) (lf 7584194637) (lf 7584194637))) (node (node (lf 81605370723245044590002182) (lf 15704342535) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 139650057355316) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586627) (lf 1144046255204073562) (lf 6107586627) (lf 6107586627)) (lf 1007735)) (node (node (lf 84023517546408279781031942) (lf 16107044888) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1532067) (lf 8486529194683838267446) (lf 1532067) (lf 1532067)) (node (lf 6510321755) (lf 8191210127429340741640) (lf 6510321755) (lf 6510321755)) (lf 17249067233)) (node (node (lf 6375596055) (lf 128653330300956) (lf 6375596055) (lf 6375596055)) (node (lf 11732696719070832541726) (lf 136353669906516) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 7181475939) (lf 7969741119849947774998) (lf 7181475939) (lf 7181475939)) (lf 3473717))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 1384489) (lf 136350985551916) (lf 1384489) (lf 1384489)) (node (lf 128656552321218) (lf 9150593983432754987092) (lf 128656552321218) (lf 128656552321218)) (node (lf 1957999) (lf 1071964470836527172) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 11274616856) (lf 2214731785) (lf 2214731785)) (node (lf 8707709976289488437388) (lf 1116991671688183860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 990910679573102740) (lf 8855491123045232099428) (lf 990910679573102740) (lf 990910679573102740)) (lf 8523800663)) (node (node (lf 18143619751945) (lf 117653784674328) (lf 18143619751945) (lf 18143619751945)) (node (lf 7986405399) (lf 125356808634426) (lf 7986405399) (lf 7986405399)) (node (lf 1008927826794610844) (lf 8191020978444014092300) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3227913)) (node (node (lf 53328528793625) (lf 8855392004271011168284) (lf 53328528793625) (lf 53328528793625)) (node (lf 5033730115) (lf 17046683738) (lf 5033730115) (lf 5033730115)) (node (lf 129757741613220) (lf 855768598575562778) (lf 129757741613220) (lf 129757741613220)) (lf 3309887))) (node (node (node (lf 9740061028098481635332) (lf 3391869) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288670217) (lf 1080958476085837868) (lf 3288670217) (lf 3288670217)) (node (lf 6375989319) (lf 1035945568885227606) (lf 6375989319) (lf 6375989319)) (lf 132507192058063)) (node (node (lf 1812127763) (lf 12080021528) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 116560447045686) (lf 11745452199) (lf 11745452199)) (node (lf 999917878962077846) (lf 882782501033508876) (lf 999917878962077846) (lf 999917878962077846)) (lf 1007723)) (node (node (lf 102265185861787) (lf 1053967664244621336) (lf 102265185861787) (lf 102265185861787)) (node (lf 8120508441) (lf 963872580879171642) (lf 8120508441) (lf 8120508441)) (node (lf 140202833862871) (lf 855760901994168332) (lf 140202833862871) (lf 140202833862871)) (lf 3293463)) (node (node (lf 2885984291) (lf 8486276985408123666472) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 131957099724906) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755045) (lf 972865487422292000) (lf 66527500755045) (lf 66527500755045)) (lf 3375445)))) (node (node (node (node (lf 548899) (lf 3440993) (lf 548899) (lf 548899)) (node (lf 95119098552453) (lf 9371954888128416448552) (lf 95119098552453) (lf 95119098552453)) (node (lf 14430036163) (lf 8634085144969901506636) (lf 14430036163) (lf 14430036163)) (node (lf 131407411765419) (lf 7010555475006696325162) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 774704907479523460) (lf 954848891969896476) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 129204227498147) (lf 7822257255745224917044) (lf 129204227498147) (lf 129204227498147)) (node (lf 15101173905) (lf 1053965465221333082) (lf 15101173905) (lf 15101173905)) (lf 13577312605488510992432)) (node (node (lf 117110136283269) (lf 954865381221548056) (lf 117110136283269) (lf 117110136283269)) (node (lf 1080961229026328744) (lf 8265096208204882935862) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16711885013) (lf 7969687068957837836296) (lf 16711885013) (lf 16711885013)) (lf 14093884496544902529086)) (node (node (lf 8117414157133615939724) (lf 102265050841116) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11658617006051033448476) (lf 126457528238156) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 123710025179297) (lf 7969876226739257507860) (lf 123710025179297) (lf 123710025179297)) (lf 3326247))) (node (node (node (lf 2483134469) (lf 3359083) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952419553286) (lf 8633913990591875072044) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1777801) (lf 8265105231896812109908) (lf 1777801) (lf 1777801)) (node (lf 7315497005) (lf 8781532989073698357310) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695889) (lf 16643981323) (lf 1695889) (lf 1695889)) (node (lf 90673421238059478307651620) (lf 8855355988668131672116) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 46734814781461) (lf 9371972933313251541088) (lf 46734814781461) (lf 46734814781461)) (lf 1007699)) (node (node (lf 963857191810515078) (lf 1026932871938015256) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094074901) (lf 8855473083357955145782) (lf 4094074901) (lf 4094074901)) (node (lf 6510321749) (lf 5534689831825006821388) (lf 6510321749) (lf 6510321749)) (lf 1157564758855909600)) (node (node (lf 12819112095) (lf 7822338307344378200092) (lf 12819112095) (lf 12819112095)) (node (lf 140200551866551) (lf 125358687682646) (lf 140200551866551) (lf 140200551866551)) (node (lf 57731139264549) (lf 855766399552307222) (lf 57731139264549) (lf 57731139264549)) (lf 3277113))) (node (node (node (lf 73735) (lf 3473779) (lf 73735) (lf 73735)) (node (lf 3288670247) (lf 8633995055385167888428) (lf 3288670247) (lf 3288670247)) (node (lf 12249124504285601153092) (lf 9150611997831264501844) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129856897103) (lf 999917871512141912) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10805715085) (lf 1080956277062172696) (lf 10805715085) (lf 10805715085)) (node (lf 4228259887) (lf 9150593965840568942644) (lf 4228259887) (lf 4228259887)) (node (lf 48934106488855) (lf 9372026978707803340900) (lf 48934106488855) (lf 48934106488855)) (lf 7986667575)) (node (node (lf 2214797321) (lf 1080981565829988376) (lf 2214797321) (lf 2214797321)) (node (lf 12282290327) (lf 136351925076026) (lf 12282290327) (lf 12282290327)) (node (lf 69825498701915) (lf 7969687071156861091852) (lf 69825498701915) (lf 69825498701915)) (lf 3178765)) (node (node (lf 53328528744465) (lf 8486529180390187106332) (lf 53328528744465) (lf 53328528744465)) (node (lf 13624729795) (lf 131956428636256) (lf 13624729795) (lf 13624729795)) (node (lf 65427989127239) (lf 8781623041275036631066) (lf 65427989127239) (lf 65427989127239)) (lf 3195205))) (node (node (node (lf 756683911430455428) (lf 3506557) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318121824421) (lf 9150593961442522431532) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695943) (lf 8412724221582542372950) (lf 1695943) (lf 1695943)) (lf 140203773485287)) (node (node (lf 10403111059) (lf 1008905279020367896) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 125356540198966) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882133) (lf 855771897982861344) (lf 66526426882133) (lf 66526426882133)) (lf 1007677)) (node (node (lf 18143888236565) (lf 1117019159478976536) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638710399019) (lf 1116994970223067194) (lf 34638710399019) (lf 34638710399019)) (node (lf 140202699579599) (lf 7010438369321756573716) (lf 140202699579599) (lf 140202699579599)) (lf 3490077)) (node (node (lf 1351843) (lf 100066832859176) (lf 1351843) (lf 1351843)) (node (lf 15369609413) (lf 139654083887216) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642341) (lf 7010510435711887654948) (lf 66528037642341) (lf 66528037642341)) (lf 3490133)))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 1597573) (lf 1597573)) (node (lf 125905424130181) (lf 7527082324569524437036) (lf 125905424130181) (lf 125905424130181)) (node (lf 15503909063) (lf 8634103159368411021388) (lf 15503909063) (lf 15503909063)) (node (lf 129758144315562) (lf 8191210146121038413866) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 918828892453707908) (lf 954862086109429812) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1053944579064430763) (lf 117659824472116) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16175079569) (lf 1080989262411497562) (lf 16175079569) (lf 16175079569)) (lf 132507192107185)) (node (node (lf 954862087049461892) (lf 13690830872) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1080961228892078224) (lf 963870381855916086) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232909840411) (lf 6125057697579801018376) (lf 52232909840411) (lf 52232909840411)) (lf 141304358887615)) (node (node (lf 2214846491) (lf 9150422815860589019164) (lf 2214846491) (lf 2214846491)) (node (lf 12685058221) (lf 139651667968076) (lf 12685058221) (lf 12685058221)) (node (lf 123709890961569) (lf 8781623037976501747732) (lf 123709890961569) (lf 123709890961569)) (lf 3309867))) (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (node (lf 100617059377319) (lf 116559775957036) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291179273090748661770) (lf 1026937269984641108) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726061) (lf 8781541996272953114686) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433759) (lf 10469212184) (lf 1433759) (lf 1433759)) (node (lf 103915460059277) (lf 9150539922645040398388) (lf 103915460059277) (lf 103915460059277)) (node (lf 102762974726246480931749908) (lf 9371981940512506298464) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 958565)) (node (node (lf 18143619768341) (lf 963886874261880856) (lf 18143619768341) (lf 18143619768341)) (node (lf 12685058197) (lf 9150666024534118629430) (lf 12685058197) (lf 12685058197)) (node (lf 6241820701) (lf 6124985642184786214924) (lf 6241820701) (lf 6241820701)) (lf 3227907)) (node (node (lf 14966579355) (lf 8486421093999130017820) (lf 14966579355) (lf 14966579355)) (node (lf 860289795624386718) (lf 136353804124246) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 107598678076773038304280644) (lf 7010483408616565243930) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440955))) (node (node (node (lf 1122439) (lf 3408249) (lf 1122439) (lf 1122439)) (node (lf 7046766631) (lf 8265096202707324796972) (lf 7046766631) (lf 7046766631)) (node (lf 15906480331) (lf 9371981933915436531796) (lf 15906480331) (lf 15906480331)) (lf 110620845065368920025317422)) (node (node (lf 11879456905) (lf 954857684640038936) (lf 11879456905) (lf 11879456905)) (node (lf 7449468971) (lf 9371999930721760002100) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038389123694614) (lf 9372026979807314968678) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8121032793)) (node (node (lf 1269787) (lf 128649974726680) (lf 1269787) (lf 1269787)) (node (lf 3691421721) (lf 918836584605384762) (lf 3691421721) (lf 3691421721)) (node (lf 69825498701903) (lf 7969732107153134878732) (lf 69825498701903) (lf 69825498701903)) (lf 3244303)) (node (node (lf 123705863954589) (lf 8855473069064303984668) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042086981) (lf 128658162139236) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 7969786161343779700768) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227975))) (node (node (node (lf 614411) (lf 3408255) (lf 614411) (lf 614411)) (node (lf 792726454291169416) (lf 9150620983040286703660) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14966972619) (lf 9371954913417183887446) (lf 14966972619) (lf 14966972619)) (lf 140203773485231)) (node (node (lf 15944596496403) (lf 12214255640) (lf 15944596496403) (lf 15944596496403)) (node (lf 62125695672337) (lf 136351656640566) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526426882073) (lf 1071961172771455038) (lf 66526426882073) (lf 66526426882073)) (lf 761917)) (node (node (lf 33537319477269) (lf 1144050653250650136) (lf 33537319477269) (lf 33537319477269)) (node (lf 11585104751533025091610) (lf 9150611983537613340730) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1144037465621446814) (lf 7969687075554907602964) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3277089)) (node (node (lf 1351717) (lf 116559507521576) (lf 1351717) (lf 1351717)) (node (lf 15369543813) (lf 8412670172889455689804) (lf 15369543813) (lf 15369543813)) (node (lf 13282160193960349040680) (lf 7969786163542802956324) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3424599))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 286725) (lf 286725)) (node (lf 88253503491431971867082756) (lf 126455112319016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 9371900864724097204300) (lf 1630279) (lf 1630279)) (node (lf 59930564976683) (lf 8191210142822503530532) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 81000834017453136196747268) (lf 98965106622488) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 96768365985928) (lf 9372026947921477763116) (lf 96768365985928) (lf 96768365985928)) (node (lf 15101190349) (lf 9150639020528540401750) (lf 15101190349) (lf 15101190349)) (lf 8855513644349823500462)) (node (node (lf 83417800140907063963435012) (lf 1035927976698888216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030849709) (lf 8486421108292781178934) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709622509781) (lf 7010429355525432049672) (lf 123709622509781) (lf 123709622509781)) (lf 1941725)) (node (node (lf 121506572230805) (lf 9150359765465805717532) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548349) (lf 9372026955618059157562) (lf 1548349) (lf 1548349)) (node (lf 53332690018337) (lf 7969741118750436147220) (lf 53332690018337) (lf 53332690018337)) (lf 3260709))) (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 8412535047308448284716) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13356277897) (lf 8855491109851092566092) (lf 13356277897) (lf 13356277897)) (node (lf 7315742797) (lf 8781650071668893925418) (lf 7315742797) (lf 7315742797))) (node (node (lf 385055) (lf 14227767307) (lf 385055) (lf 385055)) (node (lf 33538393350187) (lf 128654940913716) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107619411) (lf 1117021358502264922) (lf 6107619411) (lf 6107619411)) (lf 17248952497)) (node (node (lf 84023517438318590189256710) (lf 15301640216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1532087) (lf 1008906378532306998) (lf 1532087) (lf 1532087)) (node (lf 104576584816600607743361050) (lf 7010555456314998652936) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 140203706269886)) (node (node (lf 4228112411) (lf 123155772080156) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705583) (lf 126458065109076) (lf 69823216705583) (lf 69823216705583)) (node (lf 17248821409) (lf 720658410730946582) (lf 17248821409) (lf 17248821409)) (lf 3260721))) (node (node (node (lf 10000375941) (lf 3408241) (lf 10000375941) (lf 10000375941)) (node (lf 8486322021408760414342) (lf 126455380754476) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 113263389532354) (lf 8486511196778003169364) (lf 113263389532354) (lf 113263389532354)) (node (lf 15906676909) (lf 8781650082664010203198) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140957193) (lf 1116978477548142616) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488486564) (lf 9371909858729212428340) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 120960776315028) (lf 9372026976508780085344) (lf 120960776315028) (lf 120960776315028)) (lf 8121147479)) (node (node (lf 1677910025) (lf 1080980466318344216) (lf 1677910025) (lf 1677910025)) (node (lf 4228309031) (lf 117660227125306) (lf 4228309031) (lf 4228309031)) (node (lf 14832804045) (lf 7305577262904345001996) (lf 14832804045) (lf 14832804045)) (lf 3514795)) (node (node (lf 1318945) (lf 8265096193911231774748) (lf 1318945) (lf 1318945)) (node (lf 9371806279240076607646) (lf 15704342618) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15839568036) (lf 7969786158045244817434) (lf 15839568036) (lf 15839568036)) (lf 3162431))) (node (node (node (lf 79790579942186610048679940) (lf 3187075) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2751766537) (lf 8265105209906579554348) (lf 2751766537) (lf 2751766537)) (node (lf 5302214727) (lf 9372026969911710318676) (lf 5302214727) (lf 5302214727)) (lf 132507192090831)) (node (node (lf 1204243) (lf 1116987273641295896) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 8412553067204515938358) (lf 11879702695) (lf 11879702695)) (node (lf 999917878962077846) (lf 9372063014101892137072) (lf 999917878962077846) (lf 999917878962077846)) (lf 2040024)) (node (node (lf 85232590957989897410068490) (lf 1080987063388209176) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3557105689) (lf 8265096210403906191418) (lf 3557105689) (lf 3557105689)) (node (lf 69825364418639) (lf 7305766414088694906892) (lf 69825364418639) (lf 69825364418639)) (lf 3162391)) (node (node (lf 123156108116112) (lf 6715389554328785485864) (lf 123156108116112) (lf 123156108116112)) (node (lf 13758931139) (lf 131956831289446) (lf 13758931139) (lf 13758931139)) (node (lf 130857387475110) (lf 8781505950983259668512) (lf 130857387475110) (lf 130857387475110)) (lf 3391821)))) (node (node (node (node (lf 548875) (lf 3318163) (lf 548875) (lf 548875)) (node (lf 125905424130211) (lf 139649252048936) (lf 125905424130211) (lf 125905424130211)) (node (lf 12027736550504854511622) (lf 1117004865827717196) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 109412288176133265261609002) (lf 7969849215037097885734) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 112710479093893) (lf 116557292929048) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884478223274941366282) (lf 8264961099116549947444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1974477) (lf 9372062999808240975958) (lf 1974477) (lf 1974477)) (lf 1974385)) (node (node (lf 99516339626117) (lf 1144014369366392856) (lf 99516339626117) (lf 99516339626117)) (node (lf 132503030833297) (lf 9371864823832450269238) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930391) (lf 7010438362724686807048) (lf 136904298930391) (lf 136904298930391)) (lf 2089087)) (node (node (lf 6936696433977169445004) (lf 7527091322972686172188) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094074925) (lf 13690945612) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401323098144) (lf 7969849205141493235732) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3227943))) (node (node (node (lf 1409359877) (lf 3228009) (lf 1409359877) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 9371765739143089799212) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1777861) (lf 9372026965513663807564) (lf 1777861) (lf 1777861)) (node (lf 7584194605) (lf 7969876249829001691198) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187975) (lf 15704342539) (lf 1187975) (lf 1187975)) (node (lf 33538124898317) (lf 918833286070501428) (lf 33538124898317) (lf 33538124898317)) (node (lf 6107586579) (lf 1144050653250650202) (lf 6107586579) (lf 6107586579)) (lf 974947)) (node (node (lf 118209782145171) (lf 16643981336) (lf 118209782145171) (lf 118209782145171)) (node (lf 1532051) (lf 8634103147273783115830) (lf 1532051) (lf 1532051)) (node (lf 6241869909) (lf 855758702970912776) (lf 6241869909) (lf 6241869909)) (lf 17249018097)) (node (node (lf 6375858207) (lf 131951865233436) (lf 6375858207) (lf 6375858207)) (node (lf 11732696719070564040734) (lf 139652204838996) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7181492323) (lf 747680008495218710) (lf 7181492323) (lf 7181492323)) (lf 3522869))) (node (node (node (lf 13221666949) (lf 3359091) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663461) (lf 139649520484396) (lf 26940786663461) (lf 26940786663461)) (node (lf 128656686538946) (lf 9371954912317672259668) (lf 128656686538946) (lf 128656686538946)) (node (lf 62129856929895) (lf 972886378143219782) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473609) (lf 963862685005709336) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 1144013269855060020) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 9150639028225121796196) (lf 1761367) (lf 1761367)) (lf 8523800631)) (node (node (lf 2214797333) (lf 1008923970718318616) (lf 2214797333) (lf 2214797333)) (node (lf 34638307581975) (lf 126456320278586) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 666609717644263436) (lf 1826911) (lf 1826911)) (lf 3260681)) (node (node (lf 18143888220177) (lf 9150539909450900865052) (lf 18143888220177) (lf 18143888220177)) (node (lf 5033746499) (lf 125359358771296) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 7969885237237047148570) (lf 1892455) (lf 1892455)) (lf 3350935))) (node (node (node (lf 9740061028098951421958) (lf 3416479) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 7046832169) (lf 8412724198492798189612) (lf 7046832169) (lf 7046832169)) (node (lf 7449731143) (lf 1053959967663145046) (lf 7449731143) (lf 7449731143)) (lf 132507192058031)) (node (node (lf 10134659219) (lf 954862082686615576) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 117659958689846) (lf 12819226795) (lf 12819226795)) (node (lf 122060220711062) (lf 720658411603361814) (lf 122060220711062) (lf 122060220711062)) (lf 1007707)) (node (node (lf 102265051635858) (lf 1080989262411497496) (lf 102265051635858) (lf 102265051635858)) (node (lf 1405189058061565992) (lf 1008908577555562554) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 123710025162911) (lf 8781505939988143390732) (lf 123710025162911) (lf 123710025162911)) (lf 3326231)) (node (node (lf 2886000675) (lf 8633850937998068514856) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 136355146301546) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498665) (lf 8781623044573571514400) (lf 57731273498665) (lf 57731273498665)) (lf 3391829)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 9150611973642008690728) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503777987) (lf 8855446073854818779212) (lf 15503777987) (lf 15503777987)) (node (lf 130857723322570) (lf 7969786166841337839658) (lf 130857723322570) (lf 130857723322570))) (node (node (lf 918820095555379332) (lf 11275395112) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 129205167038635) (lf 9150422829054728552500) (lf 129205167038635) (lf 129205167038635)) (node (lf 1974497) (lf 1080987063388209242) (lf 1974497) (lf 1974497)) (lf 1657386792662171696)) (node (node (lf 810733704834072708) (lf 102260621656088) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8855234388183685070992) (lf 8486457137089800208438) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711950553) (lf 7010483398720960593928) (lf 16711950553) (lf 16711950553)) (lf 14093884496544902398014)) (node (node (lf 8117414155484147122316) (lf 7822257242551085383708) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685107381) (lf 128656551526476) (lf 12685107381) (lf 12685107381)) (node (lf 17248821471) (lf 7969885233938512265236) (lf 17248821471) (lf 17248821471)) (lf 3162411))) (node (node (node (lf 4630618117) (lf 3391851) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 8855274919476792344620) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118760544960648) (lf 9150548947436481200212) (lf 118760544960648) (lf 118760544960648)) (node (lf 16175177963) (lf 7453376422963449479230) (lf 16175177963) (lf 16175177963))) (node (node (lf 1302663) (lf 774704900767711256) (lf 1302663) (lf 1302663)) (node (lf 90673421238057828838834188) (lf 9150503893848021368884) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933972254741) (lf 8634112177562782056544) (lf 48933972254741) (lf 48933972254741)) (lf 811091)) (node (node (lf 963870385950048390) (lf 1053954470104891416) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3557072917) (lf 9150620988537844842550) (lf 3557072917) (lf 3557072917)) (node (lf 6510321741) (lf 5682263784414951669772) (lf 6510321741) (lf 6510321741)) (lf 3162371)) (node (node (lf 14966595743) (lf 918820091930968092) (lf 14966595743) (lf 14966595743)) (node (lf 140200551866527) (lf 126458199326806) (lf 140200551866527) (lf 140200551866527)) (node (lf 59930162520101) (lf 8781505945485701529622) (lf 59930162520101) (lf 59930162520101)) (lf 3309881))) (node (node (node (lf 188423) (lf 3506547) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 8855355984270085161004) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124504285601153036) (lf 8634112170965712289876) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129856897071) (lf 1071975465952804952) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879456909) (lf 819749693805658136) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 9371954894725486215220) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 9372063007504822370404) (lf 52232641372183) (lf 52232641372183)) (lf 2039929)) (node (node (lf 48930482233353) (lf 1117010363385823256) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642742935) (lf 139650460008506) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034719) (lf 7010483400919983849484) (lf 53332690034719) (lf 53332690034719)) (lf 3244301)) (node (node (lf 10625473221738958618640) (lf 8634103132980131954716) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 111063963566275) (lf 136354475212896) (lf 111063963566275) (lf 111063963566275)) (node (lf 57731273252903) (lf 7969732118148251156512) (lf 57731273252903) (lf 57731273252903)) (lf 3293509))) (node (node (node (lf 106507) (lf 3539325) (lf 106507) (lf 106507)) (node (lf 92919941079177) (lf 8634103141776224976940) (lf 92919941079177) (lf 92919941079177)) (node (lf 1827023) (lf 8486511197877514797142) (lf 1827023) (lf 1827023)) (lf 131407411994831)) (node (node (lf 1237139) (lf 1080962874132037656) (lf 1237139) (lf 1237139)) (node (lf 16040583343) (lf 126456051843126) (lf 16040583343) (lf 16040583343)) (node (lf 48934106603545) (lf 855771898385514528) (lf 48934106603545) (lf 48934106603545)) (lf 958525)) (node (node (lf 18143888236557) (lf 1080992560946429976) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064422427) (lf 1144016568389943354) (lf 33539064422427) (lf 33539064422427)) (node (lf 140202699579551) (lf 7969669061156398088212) (lf 140202699579551) (lf 140202699579551)) (lf 3522845)) (node (node (lf 11476983971) (lf 8633895973994342301736) (lf 11476983971) (lf 11476983971)) (node (lf 13758931077) (lf 139654620758136) (lf 13758931077) (lf 13758931077)) (node (lf 62129454227497) (lf 747687705076613156) (lf 62129454227497) (lf 62129454227497)) (lf 3539285)))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 8633886968994110799916) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044291) (lf 8855464088253328293964) (lf 127008023044291) (lf 127008023044291)) (node (lf 130857655943338) (lf 855777394668585002) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 253969) (lf 12214255623) (lf 253969) (lf 253969)) (node (lf 1053944578930204834) (lf 12080332852) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1080987069697327248) (lf 1117018059967332442) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 17248952559)) (node (node (lf 954862087519248516) (lf 14227767320) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1499317) (lf 8265105215404137693238) (lf 1499317) (lf 1499317)) (node (lf 50033349713947) (lf 738665112659066888) (lf 50033349713947) (lf 50033349713947)) (lf 140203773386943)) (node (node (lf 2214846487) (lf 112160655638556) (lf 2214846487) (lf 2214846487)) (node (lf 12685058205) (lf 117661971955796) (lf 12685058205) (lf 12685058205)) (node (lf 15101304993) (lf 7969687076654419230742) (lf 15101304993) (lf 15101304993)) (lf 3522861))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 127005338443943) (lf 117659287601196) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291233317385788735498) (lf 1053958868151517268) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177957) (lf 8191327250706466537534) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695903) (lf 954848888546885656) (lf 1695903) (lf 1695903)) (node (lf 103915728511117) (lf 963869282344288308) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762974726248130400518164) (lf 8855491120846208843872) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 958549)) (node (node (lf 1677910037) (lf 116554273030168) (lf 1677910037) (lf 1677910037)) (node (lf 12148056213) (lf 9372026953419035902006) (lf 12148056213) (lf 12148056213)) (node (lf 6241755165) (lf 6272559594774731063308) (lf 6241755165) (lf 6241755165)) (lf 3252619)) (node (node (lf 12819095703) (lf 8855355975473992138780) (lf 12819095703) (lf 12819095703)) (node (lf 1144019321196298414) (lf 139652339056726) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 107598678076773038304280612) (lf 7969714100451206758426) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473723))) (node (node (node (lf 1237127) (lf 3424633) (lf 1237127) (lf 1237127)) (node (lf 57727112241161) (lf 8412670155297269645356) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980237) (lf 8855491114249139077204) (lf 13758980237) (lf 13758980237)) (lf 110621361578709332567638062)) (node (node (lf 1187977) (lf 94564040146968) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 9150666023434607001652) (lf 4228243495) (lf 4228243495)) (node (lf 122610110881943) (lf 9372063008604333998182) (lf 122610110881943) (lf 122610110881943)) (lf 13872496543863466164312)) (node (node (lf 32437673631771) (lf 136347495645208) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120623157) (lf 8265060181606887161914) (lf 8120623157) (lf 8120623157)) (node (lf 69825498701855) (lf 7969759128750899150860) (lf 69825498701855) (lf 69825498701855)) (lf 3260687)) (node (node (lf 123705863938193) (lf 9150620974244193681436) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505150469) (lf 131956697071716) (lf 55530505150469) (lf 55530505150469)) (node (lf 131407143297191) (lf 7231979448788838760480) (lf 131407143297191) (lf 131407143297191)) (lf 3260743))) (node (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 96768366002340) (lf 8855491092258906521644) (lf 96768366002340) (lf 96768366002340)) (node (lf 16040714443) (lf 9150611998930776129622) (lf 16040714443) (lf 16040714443)) (lf 140203773452495)) (node (node (lf 29139004497941) (lf 954863182198259736) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215841098488869093392) (lf 139650191573046) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769429) (lf 118755511042136) (lf 66526963769429) (lf 66526963769429)) (lf 14020074998952721350716)) (node (node (lf 85837127663781805736280084) (lf 94568469331996) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11585104750433446215706) (lf 9150620990736868098106) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1144037465621381278) (lf 7010483405318030360596) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3293473)) (node (node (lf 55528357404707) (lf 117659019165736) (lf 55528357404707) (lf 55528357404707)) (node (lf 125908377247941) (lf 8486457149184428113996) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282196222757368004648) (lf 792723701350400036) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3490135))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 548869) (lf 548869)) (node (lf 88255274378863047984037892) (lf 128654135607336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027664488512300269574) (lf 8265105227498765598796) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61030076801099) (lf 855774096133701668) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 95118293082253) (lf 196615) (lf 95118293082253) (lf 95118293082253)) (node (lf 1400875) (lf 9372062976718496792620) (lf 1400875) (lf 1400875)) (node (lf 1843407) (lf 9371999949413457674326) (lf 1843407) (lf 1843407)) (lf 9372026984762365821102)) (node (node (lf 99516339626131) (lf 1053942375476805656) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849705) (lf 8633995060882726027318) (lf 132503030849705) (lf 132503030849705)) (node (lf 14564384981) (lf 7969660047360073564168) (lf 14564384981) (lf 14564384981)) (lf 1941693)) (node (node (lf 88521223348365) (lf 98966515908636) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124085) (lf 9372062984415078187066) (lf 4094124085) (lf 4094124085)) (node (lf 1585320401457348696) (lf 7969759133148945661972) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309861))) (node (node (node (lf 873787397950718084) (lf 3424615) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 8633895976193365557292) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1777863) (lf 9150639015030982262860) (lf 1777863) (lf 1777863)) (node (lf 7315742765) (lf 855780693203468336) (lf 7315742765) (lf 7315742765))) (node (node (lf 647199) (lf 737287) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 131953475846196) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151171) (lf 1144042956669141082) (lf 5839151171) (lf 5839151171)) (lf 1153054011731837104)) (node (node (lf 84023517546404981246148614) (lf 15435874328) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499299) (lf 1035927976699183158) (lf 1499299) (lf 1499299)) (node (lf 104576584825607806998102042) (lf 792708308187611144) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 17249067257)) (node (node (lf 6375596059) (lf 125354795368476) (lf 6375596059) (lf 6375596059)) (node (lf 69823216672815) (lf 128657088397396) (lf 69823216672815) (lf 69823216672815)) (node (lf 9445746397716005191840) (lf 6125057705276382412822) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3309873))) (node (node (node (lf 11074117765) (lf 3441009) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707362447494) (lf 128654404042796) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1053955576194228418) (lf 8634085149367948017748) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 15906480301) (lf 1071961172301643838) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731789) (lf 1144000075715018776) (lf 2214731789) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 1008905279020679220) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 118761551593620) (lf 9372063005305799114848) (lf 118761551593620) (lf 118761551593620)) (lf 8121147447)) (node (node (lf 48929945346057) (lf 1117009263874179096) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228309015) (lf 12482986042) (lf 4228309015) (lf 4228309015)) (node (lf 14832803997) (lf 7453151215494289850380) (lf 14832803997) (lf 14832803997)) (lf 3178761)) (node (node (lf 18144022470681) (lf 8412670146501176623132) (lf 18144022470681) (lf 18144022470681)) (node (lf 1597507) (lf 16107044954) (lf 1597507) (lf 1597507)) (node (lf 15369535652) (lf 7969849208440028119066) (lf 15369535652) (lf 15369535652)) (lf 3244351))) (node (node (node (lf 9739988966106397196292) (lf 3219847) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7046766629) (lf 9371909854331165917228) (lf 7046766629) (lf 7046766629)) (node (lf 6375989323) (lf 9372062998708729348180) (lf 6375989323) (lf 6375989323)) (lf 132507192090799)) (node (node (lf 1543675923) (lf 1144008871808172056) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 9371783759039157452854) (lf 12819243183) (lf 12819243183)) (node (lf 122060287959190) (lf 720652914045222924) (lf 122060287959190) (lf 122060287959190)) (lf 17181909208)) (node (node (lf 837756402579759250) (lf 1117015860944044056) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120606761) (lf 8412670162993851039802) (lf 8120606761) (lf 8120606761)) (node (lf 105785658228184424395685918) (lf 7969849200743446724620) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3227927)) (node (node (lf 1335331) (lf 94569274638376) (lf 1335331) (lf 1335331)) (node (lf 14295802051) (lf 136354877866086) (lf 14295802051) (lf 14295802051)) (node (lf 130857387475110) (lf 7969876233336327274528) (lf 130857387475110) (lf 130857387475110)) (lf 3457357)))) (node (node (node (node (lf 286739) (lf 3375457) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 8265105207707556298792) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 1144026463994593356) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 109412288176133265261412394) (lf 855775195645329446) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112711552835717) (lf 126452897726488) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884532267569981440010) (lf 8855256909476329340980) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679505) (lf 1026943867054456922) (lf 1679505) (lf 1679505)) (lf 62129856913457)) (node (node (lf 117108525670533) (lf 12482723864) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030800529) (lf 7896161326730020814902) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711885015) (lf 7969669054559328321544) (lf 16711885015) (lf 16711885015)) (lf 69826438225983)) (node (node (lf 8117288054694580748428) (lf 7822239228152575868956) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4094074909) (lf 123158993305676) (lf 4094074909) (lf 4094074909)) (node (lf 15101321437) (lf 855765300040679444) (lf 15101321437) (lf 15101321437)) (lf 3260711))) (node (node (node (lf 2483101701) (lf 3309929) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 102266124582956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613961) (lf 9372062994310682837068) (lf 1613961) (lf 1613961)) (node (lf 7315693645) (lf 8191237178713918963774) (lf 7315693645) (lf 7315693645))) (node (node (lf 1302673) (lf 16643981319) (lf 1302673) (lf 1302673)) (node (lf 33538393350181) (lf 8265060178308352278580) (lf 33538393350181) (lf 33538393350181)) (node (lf 1744981) (lf 8855464099248444571744) (lf 1744981) (lf 1744981)) (lf 974931)) (node (node (lf 118209782210711) (lf 17046683672) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482805) (lf 8855464076158700388406) (lf 1482805) (lf 1482805)) (node (lf 6241869901) (lf 8781505937789120135176) (lf 6241869901) (lf 6241869901)) (lf 17249018081)) (node (node (lf 10805829787) (lf 136349911810076) (lf 10805829787) (lf 10805829787)) (node (lf 96114251522628260181950494) (lf 14362034262) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1876069) (lf 7969849206241004863510) (lf 1876069) (lf 1876069)) (lf 3424567))) (node (node (node (lf 13221798021) (lf 3391859) (lf 13221798021) (lf 13221798021)) (node (lf 2751782949) (lf 8265060173910305767468) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 8634103163766457532500) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 1071965570348154950) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288604689) (lf 1008898681950502936) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 8634085131775761973300) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721031) (lf 9371999957110039068772) (lf 52232775721031) (lf 52232775721031)) (lf 7986798679)) (node (node (lf 1677893641) (lf 1026938369496236056) (lf 1677893641) (lf 1677893641)) (node (lf 11437512784544503480342) (lf 128655343566906) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332690034775) (lf 8781316788803793485836) (lf 53332690034775) (lf 53332690034775)) (lf 3293449)) (node (node (lf 53328528777241) (lf 9371900838335818137628) (lf 53328528777241) (lf 53328528777241)) (node (lf 13356277955) (lf 126458870415456) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 891797395594592282) (lf 61029942616135) (lf 61029942616135)) (lf 3547567))) (node (node (node (lf 11342520453) (lf 3441021) (lf 11342520453) (lf 11342520453)) (node (lf 57727649128457) (lf 8634085127377715462188) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449862223) (lf 1080981565830021206) (lf 7449862223) (lf 7449862223)) (lf 140203907735759)) (node (node (lf 10403094675) (lf 963869282075574296) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 12214550582) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 720658412006014998) (lf 1777753) (lf 1777753)) (lf 1007675)) (node (node (lf 102265185853586) (lf 1117018059967332376) (lf 102265185853586) (lf 102265185853586)) (node (lf 1405189058061467672) (lf 1026922976333479994) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 140202833862863) (lf 972854492306014220) (lf 140202833862863) (lf 140202833862863)) (lf 3195163)) (node (node (lf 11208532131) (lf 98967321215016) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 139653681234026) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642343) (lf 1071944679627227168) (lf 66528037642343) (lf 66528037642343)) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 99517145063557) (lf 9371999924124690235432) (lf 99517145063557) (lf 99517145063557)) (node (lf 14430101703) (lf 9150593979034708475980) (lf 14430101703) (lf 14430101703)) (node (lf 130857723322538) (lf 7231979454286396899370) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 918828891648401540) (lf 1116987273641295879) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 837765199746654370) (lf 112162266251316) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1843345) (lf 1117015860944044122) (lf 1843345) (lf 1843345)) (lf 1657386792527921200)) (node (node (lf 954848892909928580) (lf 1053944574500093976) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1080961229026328720) (lf 8634031089679745056822) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1117015867454570708) (lf 7969714090555602108424) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 14093884496544365527102)) (node (node (lf 8117414157133615890572) (lf 8633913981795782049820) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685107373) (lf 131955086458956) (lf 12685107373) (lf 12685107373)) (node (lf 15101321377) (lf 7969903248337021779988) (lf 15101321377) (lf 15101321377)) (lf 3195179))) (node (node (node (lf 2483200005) (lf 3441003) (lf 2483200005) (lf 2483200005)) (node (lf 100616656707747) (lf 9150422824656682041388) (lf 100616656707747) (lf 100616656707747)) (node (lf 1663051) (lf 9371909876321398472788) (lf 1663051) (lf 1663051)) (node (lf 15906726117) (lf 8191246185913173721150) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433735) (lf 819740897712504856) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 954862083089530932) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632900) (lf 8855473106447699329120) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 13651140118578578866258)) (node (node (lf 963870386419851398) (lf 1080976068271767576) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11363716799950764670996) (lf 9371981917422762115126) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 6510321693) (lf 5903624713299868942348) (lf 6510321693) (lf 6510321693)) (lf 3187075)) (node (node (lf 10671579287) (lf 8265060165114212745244) (lf 10671579287) (lf 10671579287)) (node (lf 140200551833775) (lf 128657222615126) (lf 140200551833775) (lf 140200551833775)) (node (lf 57731139018789) (lf 972859989864153110) (lf 57731139018789) (lf 57731139018789)) (lf 3359035))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (node (lf 57727649128487) (lf 9150503889449974857772) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939107644646129676) (lf 8855473099850629562452) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826438324327) (lf 1071978764487688286) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187981) (lf 837764092583575576) (lf 1187981) (lf 1187981)) (node (lf 3154468903) (lf 8855473082258443518004) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151174) (lf 9150639029324633423974) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121147497)) (node (node (lf 5972959257) (lf 1144031961552699416) (lf 5972959257) (lf 5972959257)) (node (lf 104465886920854) (lf 7822338323837052616762) (lf 104465886920854) (lf 104465886920854)) (node (lf 53332690001999) (lf 7969714092754625363980) (lf 53332690001999) (lf 53332690001999)) (lf 3162383)) (node (node (lf 10625756950164884652048) (lf 8855464061865049227292) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1613893) (lf 139653010145376) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 7969741125347505913888) (lf 61029808136231) (lf 61029808136231)) (lf 3162439))) (node (node (node (lf 221195) (lf 3359103) (lf 221195) (lf 221195)) (node (lf 97318121824393) (lf 8855464070661142249516) (lf 97318121824393) (lf 97318121824393)) (node (lf 1958095) (lf 8855446079352376918102) (lf 1958095) (lf 1958095)) (lf 131407411994799)) (node (node (lf 1269907) (lf 1116991671687872536) (lf 1269907) (lf 1269907)) (node (lf 1450033) (lf 128655075131446) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 855777395541000234) (lf 66526963769431) (lf 66526963769431)) (lf 893021)) (node (node (lf 15944730714125) (lf 1117021358502264856) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 8486529196882861523002) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144037465621446862) (lf 8191029990041315360788) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3178785)) (node (node (lf 1368227) (lf 102265856147496) (lf 1368227) (lf 1368227)) (node (lf 15369674949) (lf 954875277229064268) (lf 15369674949) (lf 15369674949)) (node (lf 66527500738601) (lf 7969759141945038684196) (lf 66527500738601) (lf 66527500738601)) (lf 3359063)))) (node (node (node (node (lf 1335431) (lf 3424613) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 8855247897879028072492) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 9150611993433217990732) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 8781505956480817807402) (lf 1941613) (lf 1941613))) (node (node (lf 385041) (lf 12214919222) (lf 385041) (lf 385041)) (node (lf 1053944579064422562) (lf 123157382692916) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5839167571) (lf 1144039658134208602) (lf 5839167571) (lf 5839167571)) (lf 141303419363505)) (node (node (lf 1237015) (lf 14362001432) (lf 1237015) (lf 1237015)) (node (lf 1532085) (lf 8486466144289054965814) (lf 1532085) (lf 1532085)) (node (lf 104576584825608357357961290) (lf 6494001586253917896712) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 140754603065566)) (node (node (lf 4228128799) (lf 116558702215196) (lf 4228128799) (lf 4228128799)) (node (lf 12684992669) (lf 14227816532) (lf 12684992669) (lf 12684992669)) (node (lf 17248821465) (lf 7010483406417541988374) (lf 17248821465) (lf 17248821465)) (lf 3178801))) (node (node (node (lf 10000343173) (lf 3309935) (lf 10000343173) (lf 10000343173)) (node (lf 127005875314855) (lf 11543461932) (lf 127005875314855) (lf 127005875314855)) (node (lf 113813212455107) (lf 1080980466318393428) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177933) (lf 972881980096708670) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695919) (lf 85767946993688) (lf 1695919) (lf 1695919)) (node (lf 130304007577741) (lf 8265105214304626065460) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510599237781) (lf 9150639026026098540640) (lf 121510599237781) (lf 121510599237781)) (lf 958517)) (node (node (lf 18143619768329) (lf 1008922871206674456) (lf 18143619768329) (lf 18143619768329)) (node (lf 103915996881045) (lf 9372062982216054931510) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101305045) (lf 6493920523659648335884) (lf 15101305045) (lf 15101305045)) (lf 3293443)) (node (node (lf 14966579351) (lf 9150503880653881835548) (lf 14966579351) (lf 14966579351)) (node (lf 1144019321196298398) (lf 15033172058) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 107598678076771388835266596) (lf 7969732114849716273178) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506491))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 3288670245) (lf 8855392013067104190508) (lf 3288670245) (lf 3288670245)) (node (lf 13758931085) (lf 9150639019429028773972) (lf 13758931085) (lf 13758931085)) (lf 110621361578709332299202606)) (node (node (lf 11879587985) (lf 1008900880973791256) (lf 11879587985) (lf 11879587985)) (node (lf 7449468967) (lf 9372062981116543303732) (lf 7449468967) (lf 7449468967)) (node (lf 119311441649815) (lf 9150666053121420951658) (lf 119311441649815) (lf 119311441649815)) (lf 17181909208)) (node (node (lf 32437539397651) (lf 139646433181720) (lf 32437539397651) (lf 32437539397651)) (node (lf 3691323417) (lf 8855355991966666555450) (lf 3691323417) (lf 3691323417)) (node (lf 69825364451415) (lf 7010555458514021908492) (lf 69825364451415) (lf 69825364451415)) (lf 3293455)) (node (node (lf 88521290514576) (lf 9150638988642703196188) (lf 88521290514576) (lf 88521290514576)) (node (lf 11953868503918561476612) (lf 136354743648356) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15973802182) (lf 7969849211738563002400) (lf 15973802182) (lf 15973802182)) (lf 3293511))) (node (node (node (lf 42334217805837) (lf 3473791) (lf 42334217805837) (lf 42334217805837)) (node (lf 792726454291169416) (lf 9150638997438796218412) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040714439) (lf 9371972927815693402198) (lf 16040714439) (lf 16040714439)) (lf 140203773452463)) (node (node (lf 46731190542357) (lf 963870381587218456) (lf 46731190542357) (lf 46731190542357)) (node (lf 91882494582086001678942224) (lf 7822338321638029361206) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287332377) (lf 5460866824533992112136) (lf 53332287332377) (lf 53332287332377)) (lf 2105581)) (node (node (lf 85837127663780156267462668) (lf 8412490002516081475612) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819325099) (lf 9150639005135377612858) (lf 12819325099) (lf 12819325099)) (node (lf 9371954918370892693662) (lf 7969714097152671875092) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3178789)) (node (node (lf 55528894275619) (lf 11275026472) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747289221) (lf 8634031101774372962380) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282196226605860044840) (lf 7231979450987862016036) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p29237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbd47994f299e520192772c05d1dc9063e399870a831b063c384818c9f2b0e6c32382c49f27143c36f4f9185a63d6606782fc8f430d143c647978f421e5a7a6c1a500ae0d347a64f558b26078220fc061083d3b5612a8ed48f9720343e54ed5819a3d623c6c2dd00ae06947aa878d1da9298e1a48ee28f8f0b740d283771daa0ebc3c6c78d10ae1f1a3c8c55914c51cfe00a873f0f213e3e01184029d2f010474b4f8d95223e2e1b4890e9f1306c40604f87804a100a7c2c41b09d1147628e85191ce11d763048377169d02ae3ae80aa9f07038c7c0c47301813dfe071875388ea0302041c75301051d9e23f80c08eb7036c060475780a602ac02987570eb6219442b87470ece0194091824b068609027beceeb0e8d3dee26685809ef3035c0494f479e8e07623e4c7c901553dde16b8ed49eeb038c7b947e390ce1f8a7b9c2e301813dc602980ab0eae21943a38069000a3b5a77fc04901293a3e0718f6c8fb702ac77f812480cf02ac3ab875b10ca215c3a387db00ce001c20347d79d1e1f5a7b7c35507893db602f82e501813da60d280771ed1011e023809a9ed70d347714f6981d60d34792448f891e03027b3c47108993d9601580829ebb03342328f5c9ec70bbc14f47618ec202aa7b0c70f075d3d7e029813f02493d76137873d80a61cf27a4c13f1e913d6e3ab80aa80db014c0364ed79dae08ba7acc1451dc53d5e7488300909f21b442786b69eab0ddc1d44ecd9d9a01b27a9c13f019609541688ee29e17014c0334efd80a600c40334ee9815e02ec387865f0d1a0c62771c0530fc220343c8822d001e001477147e180a61d3c3b58f0a8f933bf4119479b907a1f2239cc01501563ba439c4763901a1e6a3acc7cd0fc11d4e3a980aa820b1d64055402d805a014c065817300ce1d8c0824f299e5207527a8c053018a02040338f4f8e961d527a6c0eb02453d2e29584a50a9e1482424c05f10910a2e03c828a8f7321b43dc4f4980a6032c0ce81d502463d1e78187789e8b07d4175829e8e7f203439f4f4385ca09027a0c6fd10b621b44354f3f8a16169a79ec41b09d91d163a287f290930b94424480190da200242ec85f10b91d7e3af80aa9e771ff440b88808fdb21b43f647158d96156438a4f3981de05ba79bc3a306f53cd622f809690ef21e443b8eba8ec71d8c43387489e6711dc0604f31890215f23a0c0d10e8101ce02d80dd00e53cbe14680ab1dd21e5a3cac8650f293cb62c884e89e57215c3c64f298ef21d2e42b874a9e4f04fc0ea4f2580aa02ac77f812a8f6f21e43db4f2381c216840f14ecf9d9e0bfa738c6b70dfa39c44264f219e3a1c5278fc6b91d763c7637e8e7110ed3c6e730881a9dbb16f435b8edd10353c66104827c9e23219c3cb4efd9dfa1e3277cc0571e211d4e3ab88650ea51e2602480968e8300f404947378f121e4439b87410e8e1f7c77c4f178eb602aa39ec0ab0eae1d6c39b873d0e8e1f6c77ccef900d13c5642b87da9e271e4440687de9e2307b41174f0f879a13542074f0d828a3bd2785c0650006048a3d0c8670f413c260d983c09e0f00fc0394f0588e2030277dcefb01553c0e42b87669e03033c7684eff8ece3bf642b875a9df71d7474581228f4f1d043d34ef9800e10223b2c8650ec93bde02a802f019604fc77ac0651d9b02ac76687469de70bb41e04edf9dbe1e22778c1a302453bbe43287889ddb016c039476f90ce1dba764c0af1d913bae43287d69dd3219c3ac4ee783aa02ac76687769dcb03b409847698ed220f43c74ee382460194770c7651dbf21943a34edd90f2213276dc7410f213b6643d883590da20d276bc79101561d043af4ed583da08b2769c0f302dd3b4617e8ecf81561e7c766c8650ead3b2e02f82f1109307bc12047438e862122764c0b107813b1e36087131cc7398c36e43bf81b201ca1dec3bf01760ef2762c7290cd21c82761c3f10a8a130a371c5090dc53b0628986de8e8b1d144314ebf8a6e073c2c44ebd82c205f275dc6c11d5d3ae60e083c1017e15fa75bc72d0dbd3ad62c486bd093e204c3f784b89d671b3438a4eb182221312757c6e90e29214642886b68ee31dc43f7c85f0fdd3ab640388170f7d3aae3f587ff90f21ffa3fbc8790fed3aa61c1832b05311ea642f87a89d4f1b4c27c812109b13a9617682969d470bac14c4ea1894212b43e8c3df002a1f4443287349d3f1ba438886911d3b21dc43c88429d37170c38284c29d331c9c3704e9780b6036c13c80728b3b0f4c2ce4e9588f20f4c2264e9381da0452373c72f0dcd3a463c48e8f90ca1e7a3e2c8650f893a363ee8e8b907a1da2744c6bb0b823a1e37e881f10be21ba742c48101813a0e2a9858a83cb03b408b41e183ca02bc0f04e8194960e5c5a945158a2a1b9a73fc0df062d169617486888b3b11e422245958b4a1674385458f8b2a163c385457b8432172a272c42109c915de2bd80bd0aed39f60da85971cf711d42be4e7988e2111273bc5490e1539d629786ed0872189428f8e738dfa1ffc738c87910d139be0fa82969cdb1bb431284390c1d207642d856190da2072293c6ed0ac2149c23487109cd71bb429784390a4939a62ee8e5c9ccf14ac2904e65890e125c0604e6390b2398643c88769cbf26b41c58b509cbb07d417582489cb714ac376854f094a147a72cc62b0a6a114a36ec6b90db9) (ReplayFast.packedGroup 6 0x1d0c4304fdd9fba101a82bcd49028e34ca82ac06109d5414e025811aa0a31774124443b8c1210ea040cf4f0101413e40a886aa09b0bb4060504b8c72185a824c0e701d634d23edc0550fb51e5e2b583bc85fb0b3c17e87970515411e16781eb05460a32822c46d0b9e1022821c1b701e604e2820c1b907020bb41dd503f85ca09dc18a431b900e220440288390c9e182c3568710857f0afc06a809686270c6c0588312a07b0a243278e1e9d6b1bec2788eb49b570d1c6d5503b8b5216f281cc49f09e212e281ac82510353b7624f90348deb1be437a86f30b523b7281bc815110140d6278871509721fbc43e50338a7e130a08ec72d0dc1046608e8017023140c63278712a05f18d4385502d81ae1272815c81f106d40a6396870aa04f214c3a18696a04b035c04b50238fe621aa810c5530a56162280fc7ed0ac216ec35a84b6a03b0ff4264501b90a620e430850198a22130a80bc3fd0b9140563f787baa0271dcc43550119022161a74dc3f71d35403e2a98522a01b1fbc25c500b8c561152804c83310a9183e03d80790c42183a7f9c52d1fe5077633880c083b707740ed80c0a00f0bd43425005820605fa801c4210985400614a86169fff201c2914ffd90aa1edc1be4f419e821b727fdc07b00ea11527fcc11106813fde42e88369feb16ac3084ff38942149278ac0570fbe3c5476d8f17001608ba7f8c0d301811f0e2ed88290f853fbe1bb83ae9fdb0f347f5c4091efa01a27f4c1b501c21d4a438c05509aa21c4746812a9fcf0b4c1d44fe58062033413780689fc70b4c3af87cb07513f862a181969fbf00c42048fdd9efa3c2a7edc03d01293f660db80f302cd3f5e32384609fab0d1c0914fd383520d340914fd18c6e186a3ccc2d703da0ddc1a687989dbf3b7c1174f4d869a3d343b4822c9f9f0d340738f770ed2048a7e6c02f00d51e663cc828e9f9719bc38f4fc980ba06f40604fc78e5615ac3914fc5837e04c27e1c6390c353e2600b8eec8d4b01747c446a38d4a1a8c3854fc183820eea0b1c377034a058a7dfc2e703823dfa742c1c11d093d4e0f5828d1ea6081a7dec0f1022d3eee30d86869f73141c7614fb78792101a332c66501813ed62668132877f01041df4f97837a01747cb44538fce114a7d9c01308113ec61a182328cb70b442e8868f0cb53a1617a8e849f5f1ecc3c74fad86923bc2113c1f3044d0f8e117878b0f261f4c3ac883107c6102c27985fc9f5713540954fa985ea1a227d3c34307753e960f982289e1f04cc266840a8f333c3c3cc4fa3877a3e861dd82f50e3d3e7e0de8ee4858f0bd43b342c3858e1c1c1614f9d87e6170a7c1c71d0af93da63b28ef09ecb0dc41dd4f5f8e9601b279ac0d71e693d760328ee11de13d6e395856b0e3d3d4e3c187989ea3036401f8eec9e6f21ac40a85869e430dbc2f788749e3f1fa44354f138b2e078a787cf2b1eed3c1e09f8ef09def08cc774cf1308113b5e36d836e8eaf017c3ab4ec788de3ba2041c07501053ace02b8ed68f93015c3e44ea18dd23c82255c4ab1d41399e03d8f5c8e6f016439b4879833a3bda3e3c0570f8d21d6169830090e70b747b4487188ce3c3a016c0e9005921be3748f1e90db01d47a8486980c23e0a433c19d1ebd21960ce8f5290bf01d47b248578dde3cda428c6e91d8d212e3748eb280d3014c034406580a60192035c05300d5183e375860e8c231bac308460d8dd61832305c6eb0c15148e37685228a3f1bb428f45bf8d7616fa0b1c07702c508b602b822c810b01d4042428d80f20a320b2c07702c9102e02c840a88130164204408180ea020221dc07b0875101e02c8406881f0164207440d80b21032118c057046108d602b8234845f015c117423380ae08ca095c0550255049602a8124824f0154093412980aa04a2091c05502450cde35f8336897b1af425e44bb8d7a12ea25cc6bd09710a3e03c828e887b01ec21e47118dd21c421bcc6ef06f1149637685248a431bb429048418dda399a1bec6ef06f90dee377837a896f1af425b47138dd21c4a38bc6e90e2d170635d85c08b771aec2dd45bd8d7616f241fc05d1e0d20f642f8850904f217c41347fb90be1fea3d7c85f0f5d207e42f881e907721b443447e590da1f9200ac857002920b642b882c8f63215c3d8478390ae1e0a40bc8651eb51cd643287348f9f219441d47c18f9e1f023d6c7cf0f591e763e7879c8eeb1f3c3ba4815902e2052403c817100d1ff640b87fc8fe7205c3f947e9902e1fa23b9c8170ee520e642588389053212c41447e790961f9a410c84b10411cee43c873a906721e4419482590f220923e6c7cd108120c63e68830901b203441f482f901a20ba3dac80d0f691e1e4068786872720f41c9480b907a202a3d9c83d0f651dee41e877a8fa7219c3e9478190ce1e0237ec8750df921ae43986fc90d321ac37e485590d21bf2429c8710df9213643786fc8d6f215435b47c390a61ada39dc84d0d6d0e4e3e18392802b1cec00a47358e6a0052794c0cb00a63ca27bbc0571eed3bc607580551de13e6e068803d1dd93d0e02f8f429e971bb47a547158dd21c521dfc05b077d39a602f8e688483017c120424980be0922122c05f0489090e02f8242848f017c123413180ba04c209bc05d026d04e602e8138826b017409a413380ba04ca72ec05f1cb93e66395870a9f2f)) (q (ReplayFast.packedGroup 6 0x1ba441d885b2179454e81585bca2a30d9c503514f90b61b728a6c1cf1249452e548838b130d452635d901a8f87127c3e1493b89ee24ea80dc6eb0c46406a7fec3871ff9406e2d5901a9ffb1bbc7fe5147870e0e3c4c9514586ba2bda8a1c2ef0d0d450624f90aca24b13f427f88f69127150c449510188fa446a871c6c92201298e12c8a629ab3357c6ac506980ae41a2438c1ab10e13fbe16c8fee9f9f06a47e74f4d85ba3d3276ac2d11da9438631191249d7b0e2c75e50938a66438a845c2e521c141c629690929db3193c76c4165834e059218dc621063541b6236906ca01f06d48384ffb8e56422a7eac1a91fa921d6295900e90db18ac7fd414b819e21d2016c14b005900ae015886c9d0714ac74150198a7e406288cc1bb223105a60dd8168a17306c4099505b8c46416a7b7c1bd1edd417e31090b8a07f036c81f50518bd2417a81cc2f320a11cbe29990388a2b1cbc28a450d8e5e1432863c729218d39be1758e6ea27f175c39b447b88f6112289ec6bf0dde0e1c429513b8202423a89cc6cb0e2144de28384c29fbb0b94123406780ce00040068fdca26b07bc12251338c5216ea898c6370b8943ce09f90f2909309cc424512f8792102a7f5c2a31f211cde7f58736a25b07a4127822c9f0712040e08f829e7307b479c512b870e23aa894c72b0e45449e5a1838b133d26861c589a0936b14b44da4b778be617bc5bb512587b6416a6abcd57224a18ac3148c1aa24b355c665862f1849355e31086250c4630724dac53b0a7226d20bbc1771b8d354e6a98d571b79448e29f84c49263448c29685391261448e49e85311179448606d8318984331641ed8c20810300ac040511f8152029c1168769025144760f482dd04593f6e0688fda83cb00fc0f24ebd8a623af2731c6c11cc61c4288dc61308993a8e0fa8ea2810303140408064a23311ec2be50fd8c72110430a431181be077c0f183110632150c1cf873121f91a0e0f782488d031a0405f8682a22f13d427c84fb1895445631785baa1ab175c86a51138a92065a888c5450991443e29684a1096d413e827858c8b3f16442bc45998b32167a886c19d019e1f6a2cfc59f0e151d8e145876320e541061a190409aa705e40b98d52a2171ca438551098356441e26a8124a20b151c2625103869a2192880c6510bb143fe0f68eb29df30b5c77c50fd8c821c2a87dc033010542462969090a1f31cec42c50f78b56188c2de50f58b5216ea879c2dd1ed540762a2901ca1e31b04388506b834641aa2e0c2030c621702875ce9921d53fae00980051fd51f4e31e85c287c300c478583e10fa61d22877c49f096d3f7e1e48fdea1db018402e84e89a1705246854d0182823402681cd0b027a340a6b8c153029e05146b850eb816e02d402f805d06ae0c941e050e5a1ca3a9a73bc06100be19a42f24891873a39da441c891110543a6322821f0b91439e030805f0bc543963fb880ea1c7040481c50e184ee437e77680190481437630985de9fcf067c7f350db85a23aca531c14514c51cde39b822ea1b30c9414f50d783d2435616f822ea1a7151c2614fcb8e523f2a868c0bd0166078a867c6750bbd3dbe1788f6ea19b0f442224ee7833e3b9a865c1f7048141561cc8e7682cb146c0b24f61835a0b847b05003834603ac0954f3f80aa06ac3af4f3985ae08d244dcfc71eb60bd42b5872b1e7e06cc28590551cc9224e1cf81931e723f82446c56b0a0a400c271488590722012441c883111a040c4424891913622440808892913703fc07e889aa19324142f58902a18f19a438f50c58d861b72861c5131d8543062d585baa17f06cc8264ed98c42154c85f86b50d5e182c76c8710a17f154c310831b1e3d42f636086dc89671ad425985be9dbb14cc76e50bb8e0e1c140c98191008a025a78fc52b0aa6147a72cc5351e3e396285cc64d0b5a182a85bc3e907f6009a7c7c0171f1d42d6024809aa1670bdc3494edf9dbe01a2858c3471be542be3f587f709b142b636885ad1ce142ae29986bd07463552846c625211942a62d486bb1ce1429e1e68738a14b413c2c4450d8a1a1b7a851ce610e2542861ed86b78d6e427e3f984b6a13b18f4385509b8872396a3d5c8210f55426629f85050989357e15582a31abd35666ac82a71bf1425e2d585bca12b10e428f509389fe424625084b8a11f127c27a84b8a11b16ac14484390c21421642987430d211ef641c87bca0f3214c41085baa01320e43064fed88ca3fb26ddd0090c19359e78e87129aab1bbc1c490789aa335546a841779b1a05dc6b34d55a10a35f40bb8d549aa335446dd508b8ad6169a844c5530a413d3e6e38ddf02ea359a42fc02b1e163d3c42f47458e8a12e2806d00d1099421e81184b69af31ae436e885b0ac220ec35885bc9aa335e40bc8d50a10b05cc0ba8d409aaf05dc6ab508385d607d412150819dfa41fe7708122a0fb0b940f78273048541ee37486270cae20ec43d9066a0f3189c14488550f6e0de283bc80120eb20442c4507380f20b3c3af50718b2615fa837c0e3093941b62eb840ca0d703ac3ed506985ba06b478b4147828e04a2833c6c90e2541960d980c0a0c70b8c15b906183e20a5a693d0611a4e0964704506184da094c1358d22a0bf18a481d487790ee216282ec413004d415602e90549d63150c2828eb0a0b716ac2df50598d26) (ReplayFast.packedGroup 6 0x20ea636c547179214245d74c0b8dd23294605850910d631b440a85590b0e13bc2e191ad8dfe1b7a8b9d25f195144e62a38399235a2f2278fc31b0fa644e41c69249249e3c7a8a8c6af07421834420828723e944e629586e90d7e21ac40a85530a8e161c584c4ef0985063e2a383990daa1f4c584861f031d28a6313862114512c2618d87d322724634584838d22a23c7e51c84391e3d45469248b098aa614ac37486bf0732215473090f106ba4544308864f08720c9458451518aa61ba429586bf10aa3984878864b228a45448b99271847e178289cc7d3227149be93786250c4e28e2937ca470c662e52936c559175d2e4e8ff8b9286370c6c5eb525f8b861bfc37051ad8c7a40a289cc6d524590c6e18d8bbe980f144c372431b87ee2f448d892670a8e493c60386fb071a29c45398a4f0a1210e418d4c07a4da1ba435f8547073246b4327923b10a6215441c8e610ffe39b460b8509180e157c89c4e6d8c9e10e4736925f0c160a1c1d086b50706056c73551ad8dd2305466184390a5e142442a8c770ffe46b2936c6210c4e29c2284c509098549ae5ea926986ba2bc2933c3f70fa5499631e83fc9f3b190c7ce52638c864152916c3990c8615240c74f1f9db22922308c52b0dd621543ff88531072154c43a8f1f02b61ad435786111d420a1c9164a659956396c645431b94ca12942af831b0a3d46b625291aca4c3190c1fec3fd0b85497e327860b0d5a1c4a92ec0f9038a06428fec6ed23f9496e1929144a4b32fac3168a4699c30e3478e4c3d99be18b453f4c2599c218b45404a7d8a6614ac61e4a5394a630943198a7ca4af073c852525587a2112a529c62b0c5a294a929c7fb1005493e32185c294eb493c316862914e9494616a8ed0a49f332c3188a7ca49b1b0c7a0524b826213b2605c5350a56302a924c38d148d172e31e85ca93ab27543188980a48f0e345204c698aa631a2922c72d1d81490e921852f0a56305a921cc970a6a3032920cbc90a562f5291fc38d149532662af855318f12abe557852f158d303e64c852b0a6a303a91ec35d06d223ea64ccc190a5e326291dd239171e14bc5df52398a5648de29a8b8ca46b207436e5233978214ac5e65231934614ac4d24f418d723d02917c15b245b0e841c1522b8abe31ca914c36706d2232a913c5310a6e2efa90fc7a9103e0cdc90f85bea43b48745ea5225841a1712611c6c10d86308a911c6230c4e25fa8f7c62323dd48861b18a88a43f0f5c07c84c8a43b14dc4d7521ba43626fc29a89d0a43714f429b8c16a43348645c7853d1349486629a85371339485e621852f18092c46588852b1625485618582caa42718c441d509fa13e208a908c4a1093e31c28ebd1d7130d47861c791e0a3bf14ec8ef520f9cb620f4401520d8a5a14e4556520b8c62291a649c52d0a66324a904c62f07b6421a903c0f9066d48161c68a3ea40714b429c8c0ea40314b42998bbea3ff195c3648710a3fb128484351fb87b6407a8f9c38d23e5115e1c68456981314b429c8533181147e62968533193147de3ff916ea3eb056c1c151f3840646d28f8c36911b147be3138a42a3db11c422451eb89aa352a8f4c81f2075422e06d908a88af1bac22b482f905e1f7a8e4d1c91045479e2ac871088af14e422b51e586ba288a8f1c533132120b64168f16a10f1af484351dd8d7a4774435510d81ce44328f0c38d12f9477e29989a4a3bb1fcc89d501b861e0c1c060445787b6189435e886b109a406c3f4881f08ae0aac87051db90a620e48ed49c58c4627128edc5ad0cae182a8ecc6270c4a286a8ebc39114311e0e3c18204a3ab0e3451d51d3903e43828e8c47d0181306e60d86310c5e294a60dca750c66306a4e2c6270c4a29420c0c6fd00fe1dd40c049b7974214dc4cf49b3936e47444d985351389474629b853d17f126de29c85330a7626da8e6c9b52399473e4e6853d180547365c4853d133d46665d591991531472e88a881d217947263f984bca38f0d7457e51c586ba2ba28e1ca8906c227ba8e0c285237f3f6c16551bda16e170a8ddc6e917dd408e81184bca373156485251b787a611e422351b58dd616ac31191b39d0e16f28d8c369124546be82f8ff7230146b62af851ea357207c82d51a98d96157c75051a7a06e161a8a6d14d134d398e327855f1cc531a62ac8c68a34b3ab41be51a3817a04c28d0c3871685467e1c38b50a0232004808519d870e2d528cdc369123946661ae8aeaa32f0da4497519586d224aa8c9c35d15dd46461b48928a31f0da44924ff58c463fd28c6c3691241462e56e8adf15a546263278690a30f08fc2f2514b8e561c7a8a3d1472295461625d91838fe6208a8c0c5ef218945fe1ae8af89d57396c755872ea2fb17cc349517b88fa1a1a56fcacb1db22b7a8bcd013030145de2d485e90c5241e262ec6c90ca21c4262acc5518b945d628784e2a2e72fac3288be298ab194462a51718c9e195c65b4c578c9e195c62b4c318aa615646184ad78c9e195c56b516f89423c7a8b6c32d004d31d62af8c74a2d7040c08088baa2d332fc2a98ca496ef2ddc5a85167870e0df28b2c64d18b5458e2d6873a906f20f441b8610a2c342f436e86c51589457e327885095832b6c38a8ac0a2bb20e443f8712844308842e44abb8d721af455d515b8ca2419a8acc1af0181455e27786e4a2ab))) (q (q (ReplayFast.packedGroup 6 0x2e47ce861f0c0e2154419832506562fdc5e5861f09422fa435f8855106642b459e8b3716190cae35f83251502187c05c860710aa20cc41d887b07322e4c195832d17861b2432b85ad23fe1c4c306854d07420a1c1c1815b163645d47c980610dfe46f25c9c6110aa610e45c94b27823a0ed258dc6bf10d6201c41d887b14de2e7c58d8bc322822eba58dcb27163615648ff4a6f8c2229bc21c8b8897f32a0452783b5017204747ce861f17de1afc53e886b100e2e9c5fc815b178a302635f884d0fde0e642508553100a1bfc38286df09de12e492e90a4900b20142e14bf994fa2e9c5378bc497ef30146218c5b18ca2cde21c905e949f0ed474c8a4e95bb0fec2e34a4f97ae3e7452792470d7e0ed43748bd115ba20ec435885510f6201c4198399149e2cdc5c78e6d177d2cde08e8bd2962b1bfc7c94add8172181a56dc53918292b663268cba95a3143c3724a1d8e5a3e4a402c3d722ae47f23f3c64f0d9a1c4228ec64f08ab20ec43d8710876b147454e851d15523e7428e80b915762b4454f8a1d0172181c1cc8aa51532128427e8a9708720ed4401880510021fbc3f388110972443c07c83d708aa163403e81c50b861c140cb43b587322b0421c8ad909fa12847f98e5b0a3e056c2a68325154e46bc5518a9b0836178c7518383065a0ed49254ad989fa2b6440187ef221e0f5c3e94ad98c7a128428f854d0b86431c1eb910f15461fac361916295a33e7428e80b9153e2a9454c84fd15562b4c1eb87d315a12b4e8878a970fd610e48fb4ad1954e2b2e5558a59152d2ad608090708a3b3e74569851d179120b641685fc8a3b48fc8b98c0b0d7e02e43038ad9094214742778bed17aa13fc2788325173239d42a68bbb1596242c35f90ad17cd147656c84a10172181c35f9173181621ac3f991fd097203e4080851d17da0c9435f9173181621ac40384a107ae0e6448590ad173239ac73a815b0a9a2f9c87385c30dfe1c1438f87230322065433e867f076a3fc228ecad90172181c35f9173181621ac3f984a1097204048fe83d710aa20cc730880707322b4456d8ab5064a147421c916f12f52b6e60b8cc71cda1f4c6614ad1a2e621ac40a8cbf15a2338a56cc0b917552b4e192923c95a3154c2c34acd8836177a565c41b09c52b2631e85c49563106c2f1460798122a3228ec6bf184e30bc58586110d9a154c28e86070e2128768ec8ab114392b0e250884081a706440ca80d3012d2ad65378ff3185e10e46714a8d951a14d42958bf6951b2fe42978c3895171abc8434a818dd646ea537c4a12111293e53786250c4e293a537cc130c6629ba47bd23f155123d636386c316290c6e299852d192d08961b3835d13e507ce2958c40831f1b0436386c3166d02e61fb831b063e151c89b924f064a063c47b8a8d155a2ad42a38399044a2a04192818f151623d42a384c9021e04245408ac30bde02e455185c703e6009c20a85df07aa19f42244ac38dba216c552880115362a7472d8439152d2a365698a8d06c623ca47bc8ef15a62b0c27c88f6956b2b645658ab518da2b0a562c5ad0c9a1832560c6ed0dd62b22545c6c70d8a2a2a55ec5e30bbe08f43434225844a0c6e2a3831a951f2a3c566854f15892a3e2ac8553157908962a39137044923d647a8363151d1ad60a084d8844b063c8c581110fa62b44731810f0212151c1cc87330e160cac2e382250172009c35a8aa70bde2b6a414c4390c211ad605c8e6311de0e6456091610742216c430883510522a9c35a91f502b63aa405880bb1ecd02e605680b909391ad601386b515b72a8c567c4150bc6177c1ea823d22f51ad635786b515b60f542028ace95b710dc82f8aa4959f438c2ec864d15b523be4778a9e95832b3c56e916110b239845608aa722be2aaa477c50309ee23ba8c5c54709912b7e0d9819095bb2b7456c8acb156a10e456f4e6395b22b2c55a843923152b463e9922c959f2b1c55f8acf15aa2b4c7318ad0956318cc55851f590022a9454b8e6b15392ab629a852b1559063e1fb818ea3470cac8b6435986b20d6c1b289f286b323ec1ac88caa1771b1c3628aec831f151c192818f0a1244e20c7c5470636063a7b3c1e321752c2674a8449234613b20c7c547031e130c2778325161248f47b391f4a4bf1bb442a87ff1e9614945c58439176d48de27b8503123d48160c8819501a6078a8fad23915de2ba45768c6d15ed45ce37686eb194931b621c8c6c831f063c19292630e4e44e691e8afb1ecf0d6c4964f1f9ece1182614cc2915e12c2658485471e3d442e10d85c69e3f0c6c5ea4c2986b6248a612c6ff0e41303e05f857896130c949344a8590aa1ffc7354a818c7a442a533c547226d296621c8ed88637144c261418f831e0c6c5339265150218943138a5895032a043198c2894cf3094313862115090c6e0c7831b07ee465c9278c0f1796151c58485471e3e0e345408a8714b2142421c8c6d14cd3c7e37686bf0a8e21ac40a91390d7e151c8b98f1f17e945ce37688550ffe396c21c8b9aa273338c2848c870a9e161a78fc509177931b62a790111cb5294e1c68a4c8c3f294c31286270c4229520c7c3f7031e187c2e14c3d987a189c3108a829817302c312862714ad302e53f8633184d063e78f92051e3e063c374831b0d7e151c89c924f22e6302c3278c6d0ab21b2c388887b246e) (ReplayFast.packedGroup 6 0x2c5e4a18363162d33868e38aaa942f17dc50b48ad817202345ef808d115a2f52636c6310c4629fa62dcaf318870d8c4924c2d811a2f7a5f1d1e514312ad68c98a9c915b023452588ad17c602348b9831f15520e3431885330d7621343f78ab512592f8e0468bc897271ca433490c71f7e1a9a5c8caf715b30d8c4944acb8c961a4253ac5730e3d29661af892c854b18c435d82a5107621548da884510661a4c1518c1a854b0a944228561106a425c1548c1a915b22b4529c3250a391d8e1678762947f0d8c48e48ad811a2eaa455c203071a47148a288438d761bac5c94829a1f21b7240ec6dd103a425a3f3c50109e625323cec36312411cb631f90548a3b24741b18aea856b1fec26c408d811a02e415a8bcc8a13428c42142b5856a02345e844578836179215acad105690e661af8a00865747e462642b5811a1aec311831f056a1bac2d58e9924760caa15acc0705690cae5eb8bbf17622a7c36584a5248e39c215ac3990a9230b418f8e990c461aec04686eb17ae2efc5d88a9f17422f4c365855f248e14b428e42b3a2e22b6466242af8a6614ac621415b8a9a3a82046ce99017202340ad82af17822f6c5f08b9114b228745ee42af8172056c157811d17b90abe0ad808d1d3202e43f38bdb172229645e0415b81723a64046815b063e28fc15786bb138a0e6415982b508ae20a428442b59d32023405c815b063e28fc15782b5071a287452442b5943a2a9a159ca1d17e50abe4e286bb15020e645658a53055e29245238a190e5a20a4760832a855f154c29586bb073205c453a882910761bf442a8aa5115a2edc45587f9102221ec3ce87ff04061b2c25287150e22396c15782e108d20a1c19282b3056a2bdc0648ea71dce3a0a53ac6bb071a2a9454d85ab08721b2c252920e94a714ac35d8b9514722e2c54b85ab0d9612941c68e70947f0c7c0ad80b9011a271474c86bb150248e454e8b8d178e2f1451f838d0406214c41090e1248a2e7a420c52b09f241dc72d4509943a2faa22bca1d172d056e05c808d1d320c7c0ad43838d5e2102157cf4b245e1c520adc9c515020e6491c815b0706115c53a85530d760e641578aa5071a20ec40891570b0d115e35d89c5171a2f1454e8a3f071a080c429882120b643847c983d7173e1c0428443838d762a045cd8a4d17962fbc555843914a6396422b83d7175a151c284415ba4721aec5408acb091e316c53a86bb055e2a945db838d0d96129441d925f1d4221ec0ad83a118ba1c441c18be30c963a8c2f04c5b98b628fa565cb9b177a2f2c5f78aab094a153c5298e74855f0abc1c68aca94eb28e452c8a468fcf2e6c5de8bcb17de24bc25284390a9e13e43f342af8a561aec41d885510f61ffc41985530b56193c38b91510e210a962d58693054a0abc8a98c1a811b02e41cc8549185a1e44568808c8f2329d431086270c4629da046c3990a9230b405c879117ba1e4405c8e99011a056c5f08c691766398c5e04c5b9d52338454e4791811a056c1cc8549185a316c6368791147a29247318a3e98db316c046815b1d322a046364c6f8aa615646374c6d98da14cc2958c07173d31b61cc8549185a39b424786bb18da20ec42a887b0ffe3aa47318841176e1abc7394ea9975e2f143658e738c9e1c42636c3990a9230b4736848f071a31b418f8e63153539b62478bb9178e24ac2528f4b10061fec753832515f1398e36584a51e96200c40387fb11021c44327832515ee3a9c4944c6d891e2ebc5e289210d9613e432791a70e21316e04686bb02b63a64540831f1556294c5e58bbd0a5639cc7a547918aa61e42046c31f065a02324a5c5530ab2252a247c55324d902362a48c5b091e1524761811b003602341fa91ad1e3d316e1cc819118b64812247c3990a92144c2478b1b18b702ec0d98ea89877457460d4c2d8c7e40a260dc5ab0c1930561c68a4298131bac74390c097f314cc2958c3a97ef214c2d59008891f15247918b1a8907120c2474bc3910a182a3b3c0610ecd2e4e8e9884c966f1aec8f949c5938a306a593c49f175d2c6e0c88193008a046a58ac2f321952c3624f90ae95a71b4c26c4a6f8a9a13621dac6210c4e292205cc0b9063e3a641da4a6593f20dac48d4a4f86c223ea453d0e50b0d20b62808922900b104c1ea42fb8276162205cc0b9063e0bec55240b981720bec18f8a9c817302e417d831f153d1f9e29590110a3d02e67ce80b905f60c7c55540b981720c7c1da40b985f602e418f8a9915962a9c75b87d309de0f5c569461f8432171a308c7ff0a410bee19782fa8c1f200c3f7910e8abb156462e42fb876a3a6417d455b81a601240ca43a7894a153c753432b871a47549248a3f147210e47c98a3d11b2040475542fb949e0ed405c82fb071a294c8ea9249147e3e7451c843922de3b644018a490fde3adc3e984ef07ae443a17dca4f076a02e45fc8b27065617341928f9d0c0e0bec5e585cd05f61afc540861f10d6201c1d38b9b0872396472d83d70b861bfc7c98bbc874f1afc540861f10d6201c6328c2d0872201458a8a6485f72a0435f861f10aa20cc41d887b108a1b542d78611178e193c3078a3f15de229c36687e70e2615742ad86910d2a0e9c17d82f91059184635f861f10d6201c41d887b073229bc308855302b610e46048c010fce2bfa195cb2717f22a0452786bf076a)) (q (ReplayFast.packedGroup 6 0x18dc30b45b58c0616d2932c0ed0269498e1798246a4bf06f409b525d95d20d7454b4f87809e3e1c114525b84321b8437f85c4a49310a414152478e0e17128e9c41d0bc53ebe2f9862914b71aec6bc86ad0d5646ca46dca5b11be13f446d4a7394c229cc27f88e494b7140c2808a5a86db0d148e98faf06d93c6e8ad8f1b20a148fe72e827ca47b0e2c41d51d78b56208441c91d70b7940b6027917e88bb1174816523b9d5a14825fbc6bb17ed48e637781cf0716413a917c46b1f6d1d4e06e805b03821d4a916c2eb018148a623283cd080d488630a829aa43f068c0924fab83563eaa8a1c6132285485e06b847108ba025400d8444a42718ec10a85c4a41f198c353520d8cc6185a901c88906b6227a875d0eb116147f606680689ea71d3478545b58b6a3d4a8fcc369113147de23681e91dd147d629a85869e9705847a551f3870e0dea8f8c4d9028216228f2ce8722294786377873a8e8b1d1436e51df8e521c828ecc6230ac220d481d91d7983607ec14382c4a2831fb487750018c7640021f0c3c907c1436617781f921b144762ee91408e7f07a439f911c9fdf06947f74ed586923b526fbc6351bed3f5e0488fd68c17188c3054c1b8c46306a4dbd1df136d47568f091d6a183188c86050178c86405a436c53510d9083e322820e96eb1ba45ba4b818dd22e0285cc0ed2171223629f888c9d8f0b847634efb80aa3bea7f1c19f1fc5474e1a2911c9dd3175c77490d4a0d701dc83551c78d76484a8e2c587206e3aba8e1c30b04220a128dec52f109946ee36284fb0db946d633f8720a2eb0e6c385466f81c23cca0eec66f03b941562f790548ee314c425080ff09721dc475e510b86520c9c8738e59216e442c79a487790ee42f289cc5531095329e05880b30d0d321e05d80bd0d0d2abe6438cc10a9e329a068c0d1012d2ab65568aae9bf737ec5c68539173d3a9e9358a9e9ceb39d489c8ea6a2a314b48fe4c9988024542107c20f0b8919b6330866d053d325e0d7816e986332646188c96860b0b241658305053d42268ba90888447088c872516f949e428e4f98e1586c6232a527c36b149d183e307916e9bf714b42978b8897031bbc3758b8096eb1bb43778b7488a710e42294df78cc2185a6b0c703032d305e60b8c4b0a6a300a60bc5330a72305a60cd0a3189a14e460c4d5d82de064a6adc7030d4d0ac61588e151ac20aac6fd42b19ab60a8c1588d5c9ab7356c1538df6a35f28ec2998a40a35b0b8c1748616a34f0b8c14b519b836e04ca8c9c1b701e604c28c7c1b902dd45fe1e8802681cf039c092428d8c120a3261cceaf109630e2616c0af18592aee35f8abaa2eb48a4475836b13dd45ce17a868aa2c34584543517189aa41aa886c07b08d244328b1c38916a945161e790e4865745144f942af855e0caa8b0cce305122e1a8aec61b0cce0a5a8abc107004d45461f790e49e6b0c9c8a8404980923cd28a9c0b101661a2a8a8c329004d45161d189f6a2830bcc121510f85e6092287cc6af096d31c65a983a315f530c62ac8c70929b30c44a650e586460c8401350cb95ee195c57a50ad96fe195c5be50a38a6614d46024f1f9f8a3c7a084c547004e042426250a1925e2fd41b48aaa9ffb1afc7fe4c398d922cd24acc18f0db92536619855f1871252e4a589590abe253284bc95f0a9e255a033c05900cd42265548a0b06ca24b252ccafb14b2282a693cb4307462baa43ecbc90aa62f523d7c7af10f9347e693827104da096c68f4c738d8231ca83bc365125d3f5e2a48fd69127076c06080871125417e54e855f153541563158f40844b08948e15029a406485a7e2cfc509e63f14280891e9f8b2e7427d891c8c23128429686109e3f2eac5dd84f512591b9e3738a53864a294a754c4e91f8a138a5f1c6c10d8e2cf2529c31f0e5b48f475346e7864a0c7c73a872d0dce02324a1d24915491cb63968511011922ae05880af0785182e2d5860a90530d8c4a1472d9d520c7c1928f1f14a616ac31186eb064a0c7c754808d10521cc439688aa960314b429c8b0091572f8c8f28ab50a5a22aa5f1c6bb153a2a2454b920d09421b1c850482994a60c9418f8ea917c61aec55a852d094220a48f985f322fd20a62d586eb0d762a9c54485f30d8e20a2529ca531d5140468f88a18a0132a5c1b4891a9fe3106c28584349ecf466c54c4f1fa28a2a9261fcc3f0a5e300278ecaf906c624aa593c4a1164d3b9e2b590c69d533aa4192831f1ce93aa628a808c9ce7129439d46118c222152735c6cb1d521c42639c6cb0d9a2c82616c0b30b012c9678e915a92c32584296852f1805258662085391819124e8288be6854b17a432682a4890b124c24280c0929f258427d8c72910b221473540b989ee02e2046ce73011922b68c78aa08173140c4a7408d817230b44568325011a49ac18f88ad153d2c262968b24915b22b4584925b115a02345f64b09915a0c7c552447b88f62c22456c8ad1ce70c940469139064a0c7c544831f06c623aa456c08d14960234739923f115a151c2d586230dd61aec101921f109a14ac5e44e73863e39ca542c6eb0a5e2a1276cc2390bc53b063f38c3309f624fa755c4fb12d13aa679d84d89d4f48844754e83a31a2a7273ad139155139ce0468aa8903b188c40e4e6d8a0e1312731c20b042e009a72cc23f082a178a3cec79d15dd) (ReplayFast.packedGroup 6 0x34ec6a081ed069a1d2611a8769200511660ce819f088f34cc1aa8d40840f081c06e8cfe840f07ac0fd85dd1a8a35342e680c3016600bc13480691fda1d1c3a48d470f2a038c3c08d3f0546411c103860125860f4422c84469ecb04fc0988d3285170b3c1518f6505154c461c081c105da0d441dd530f81c234da986ca631a754c2e300829e8023004400981250ed208ba984c7dd0fbe3a2c76d8125001e08ba3adc05b0eb50eae386834306e20ecc1d58d40a60f0dc4982c17102cd4c0e0cf82d3102d3df613884091efa01b2980c07905b23c5a7bac2d105ae34fc7ba8d3ca5ff11dc38e85910afd47ae69182f51a9d45ce2ea8d4ca25b09a488fc02f1fd93ede00c8eec9d3f34f469c8d3f05860a8c13189e884bf3a148f5412784be049a691c46b0ea6352a093cd231a7605240938e9f059a02a416782d305aa34f46a08d4f03ea48a42068d470b9a184c23e824922e60ecc7a241278fba1d647458751024e04a4001809d035206ac0328d411a9633fc17887529d3f348c69d81491d3e33fc066927b0e8e1d9409381290022029c2034e9f80be05247db80a708da11ac0948d4f1a961dac17987530f961e9c3da8fe91a8234dc1d6814b1f220dbc76b86c10c5a3a7a7dbcfb7085e350a691c14905a20d240f4912d223e1e3c3c98e8b0eb2348c09352fd84d638022fdc5cf2586411441785faa5f709c403550ff80f243fa92ac07900f634f46a38471209943566a6868f24aa175c23684331a921b6c2ff882b1dd63bbc86a525584ae353286ac409002643527abcd431d67116492a47cd813a174412b8ef90f261f3432d86010c123a546a341a788523512005c68f0ba2095c16881e7001600140f68d3d05da0a6414f82a107020bfc69a87a30e9601a467f8f571a9611bc0d38eb29eaf0bb43a9465b8d1e174412b82d10cb61964237870d1a96070497d81ed1a7a0bb47ab823306860f0a97dc68f0ba2095c1688f57045d3ace16880571d663b3c0f381ed054234f41bf8ea49ee317447b88edf8002002c76f4ed59daa34ca97cc1a91a6613840794f6b9a66415c7b552f78fbe1d3c822800700d14bd63d38300a5e7096c6a652f186aa39747a2929f1edd3f2e06084751f954bbe18780dd05092dc63758b70a5db22f446084fd118946768ce8aaaa5d7246c54b8369173142565d68b5517961dc44d84a19a12a4b9450c52e98c820c2c95e52e7979a13f45d152e5a12a0e2454852e395e60e8c5a54a4d944628bc1d18a4ca5bf4b8c5d6892f09fe14046634d17a5be091a685cd0b1a2e05146d04d0b82b2342a638cc7117e94b8e63892e19a4e13f457883a316913c9e0658f26a5bf1a0c1424a73975626bc0818aa891b7236c53950c9a192242a96ec729252d42561c68387145d2e265cf8b89212a2e725b8c6ed0dde2dc2895d12b121d4b6e1bb828ea5b304fc09452d78792411296ac19d09a604a242fc56f1f950316062885e9ee30b7c12e8f70a5a73a2c968c74d00d521e623788789beb19842f04d238022101a68dcd231bea09c468d4d2384ca099c6914d71836a078a681c635235a199c3534d019ae2340468152cf8a7614f45fe4a858c4a2a12853d0a70505413e29a904ea59b127c27984b8a50b128407f84b89aa7354c94252cb87ee4062964c5431f314b1e1fb913697870f5c89b451f887218945e1851ea14f084418b4739847e0a0a0afc465214d05760ae815f0e714b1638186e0a58734e42db8d42a58314142745235847e178a321c6430b8948c637586250a7a20ea4d4c9ad1362456c4d449d1a46a43024e6c9cd0a662742913d22724610886322840104414afe16480d501294af61cd821105894aee1c8853710754ae61ed90c0a2fb18a48be51e98be624aa4b8c5eb12e13bfe199833523d2213222fc45f1dfd4ade124827aa56b18a483cc5a920f14ace2b98fca92833114281894092c713f42808962a56313f42808964a55f04c40108248a55b19c435350979296425c4b452ab8d9a1ba41d1838b1acd4aa631d8616a54f193434852a586120b2a8ebc2f723ad4a8e178831f07754a860788026a03f407c8a7529f8ce6177a94ec04501354a6e322821f0b894a6610a86450b894a5e2ba8722a52b19cc2f049d38e0a1c1c0c940d18be6274a01ec03d01a14a4e84c853f0a0a4a4602684c2a51f0e8c1bc5095894a4252946c6610c293bde1a28ef6a27f3c6c4bd4ef785ba08ca704c5d505ba3bda6fecbe9169a0e8c57a4df188da44fa136cdfd04da099c12d8df09bfb37f4127825f1c1137f66fe82531be94a2e11f827c8707154c73087ff07061c42944c0e10b4d4a1e35e853b107530262f98c08a50b35246bd81751afd3ba66a18d3b1a8a11b40f483c91dd149ee017927aa50709bc0364d0f8282054c0ab8d0ea50303c408a527f83f20a5a93ec1f91d4934266848d13027e367293dc26100c934260aa81431a1149e628891229e8f06ec0b34e2b837e04da680c14d038a35c468042fd83d60a8c17e47999a8234cc69a8d3b0f3234f2705c19d1e8e048a700c2cf0601369e1a28da69be737cc2ea8e010b6e38aa6f9cdf30b6e382a73dc1bf1cf548160fa82eb0481466e90281b1032103ce079919a823700fc08d527788f20f4c20f52758ba2435c3c988310bf549ce78a840924db00340098eb2a4d72f5c49781cf136149a623785868c07)))) (q (q (q (ReplayFast.packedGroup 6 0x234467f92751a9611ac9698d3309aa498a969c46b036234dc0658fdf085a350a93ac1bf038206d469980671a6d23466a68eed086201042e392c311a1233688e8d450176090c6a68d4904820d0c2e680af25a623346a581bf036a34cc69b806709a64b54776876d00861d648978d42919b44746a280bb048211ac2679275119a04bc69952d39a9206f40e08d3309d6352c26888cca4eb13440cc80bb0486090488e85cd06863514931c1290eda1d6412f51719a92415c0aa81b11a6d44b60a98d370362447e0a28d32a10311b479fc4271a893b1e7638d3e84bf135420642478496097c0d981b9038234dc69a8d4b048e01dc09f875719fd097e12581991a820b8412f800b04ee34dc6a68d3f02821a3c067834706021e8c3cf8f030f8a3bc41d68d350e1e44b212fccff028a33fc6a082e11e4234dc0d781b51a6a352c237825f005e34e41398269019a34fa12fc1af2092092c9698fd4848f06e40e08d351a9601dc3ab8cff016a091c12f911e8eaf11bc13b8d4d1a7e0b5434780cf25ea3cfa123c1c11a9611bc0dc8d3500ee41240cc80bb19fe032c05a91710eae351205ac0b51a9908e61a180af01760904902824703de34f469c807905b63edc12f823919fd3ede1a38d409e433534033ccff04e235041a38cff019606640338d39005e3d740328d350e8e06ec3b28d4b25b213547db4067a102353c67f80cb1a823c846a2806700da352c3a381bb0eca48be7838d34a25b06ec6a5508199fe032c8408d35037602d41388d41068e35046a5870f019606643f087cb07593c86823834319fe032c0f78d410332177488e907d049634fc3f089270f4e1ed479040678196066405780bb09aa11ac03382e105a60b646a78d3f1a7a1a8413982b7062942066a080b5210235142368268a23f07bc69c508181d6420285fc68f060142060cc8cff208e0d0c840906b8842350a823cd41068e23ea134c0eb00ee06641a38efa816b02f405780b519fe027c16d82e105aa34f46a08d3f217e06f40dc81c11a6e34cc8248d4b027e0ec469c802f04d201943a3876510ce44247dbc4d11a8a21e62138d48876321241d890628eaf01dc835875709a200c46a487cd8846350a163c0610182413417882e71a7a34ec69f807903da0b1c06687cd21b5097e0d981c11a6e21e46a5423984723eda00fc1f51a7a07bc69c801f208e1774103825f1a89411e26680251fd2351426a84d31a9635240e092fe9fd311fc20f4e09859e038c69f4a158152027c166805f079a28542e692631cba0924341824b1a7a008469c82cf005e34fc03487471dd6101c2668e091a6613540718e851a9538260de8138942b027c50a8d3f109244b469c4a15879a02a420487590ea2101404f82cf250634f40a28d3306fe4bc2417ca151a82382469e80a9013e0b340718f6d10d211dc2388d451a9e351c2e783cd105e33fc7f492051092092c88f8d389fd30d5469981451ef9285616982e11429382616782db142b34fc6a780e308ee3db2418c0db04ee3bb46a680410086171c0218041258634e4699800b1a6e09dc0a0826711a120be13b842f1a9a20bc0208d392586171c1338a02905f09dc0718eec8f33099469c45fb9a860f242fd46a584ce35322ffcd47079a1022005c00b26250f8e1a38d328017002c35282751a7210bc6a184291a8a0f8c4178d4100b617fc69981b10f0303d409845ff868e17fa093c4d3024d0f8e217800b0d4a08ec2148d4507c6353413a82771a7e016c6a183c90f0234cc0d893168f03002c35282751a72350c2148d4500b620bc6a083430bfe4c4a352cd4d07c610cc6a486db085e0efc96186e50b8e28522ffc1a909a6411c093876d1a7e1d64172922f1fd2352a1f1c24b1a9a0efc1338d3880174c4c00583e3049634ec6a680d900b610bc6a18477085235141e485ff1a7a42fc1778d411fd21a946a58d3308d60d3470445ff9a7635342148d450baa002c2178d4307c6092c06c805b0bfe02ec77c87930eb244bc2678f131a951a2e1a68f770f261d64269912e8bff34ec0f682d7050e11dc3378fe90d4a06cc0d78d331a96350469a879909a20d343a487c70c021734386868a801710bc6a68d3b1a9e174416f83e3049620c42198d4924ea09e469f86db0bfe20ac77787cf1dee08bc3c08d410016180432d48319a9a34ec2e883e304961a3c69f82791a724b0c86b8793106217f4989c4331a9117f636d85fc87c734ec6a680d92626353c1f18d3f1d2e3bb469c804304a210a477443e387c635146a6868f04ae0efc21292759a724b0c93a53139a764c4c69f81a707c7353412b84331a9210bc6a183c90baa0b4406c8eed077e00a469c92c303d20f8a989c2e901b21a8418c482fa62a036477682f10366036402d824b04ee34fc6a693130182351423b805b1a9e173c3478fe9086611c46a58d491a8e1b6c2679229105e17fa98ac2f10366016c02080431a864c5412582771a7e35349898d4507924c5e3378d4f0d1e17ea98ac2f1003209041aa8d330686090c2e6805b01b206cc06084630086350c9898d45079210247f487dd0866352c7458d490356411a989c05b01b206cc1788f80a08f134c0a48128a00710ac6a442c78baa17446a282c71a9d1e060678d3704a6027c061805b1df208cc69e83450692350469990bf1f2e11cc6a790d51a891da616682e505ce) (ReplayFast.packedGroup 6 0xf8600e8d3b07630b7c6a7800d08ee3dd21d5c2df09aa175c3a4429990d23512146cd37018634fc09f819d0686003413587e10f960eac1468ec702450a3609f819d01ca000c82493051e5109a616c8d3c848f34dc006819d1faa048c6a08343077622ac18f8e991ce908e612a91fc846311fc00682e90eb507a61748f32837f032c0aa8f0a835f1e4c77787590e8e1024003806a82870b6c14640b59dfa350a033c1431a91007e03687470eca3eb2007c25d1a9900360068d3b1a9a096c0338d4d001e33fc0068d3b003e34cc0de8d41016a3bda00fc00f19fe019c00f8d3f1a9a003469d83491d2e34e40f480b50461019e3c987591a9a003c67f800d1a7610cc214842f1a9235146a185d5225e133c26980671a95007e6a6800f19fe002c69b800d1a76066412b82d1019e10cc214842f1a9235146a185d5079249cc00f846b0f26352c3ac81bf0816134c69940b58baa069a033c1bf1a65003e6a6800d1a76097400780cb1a6e06c40d781b31a6634d46a0834d225a0ec47a68e8b000a4b42007c00f001a34ec12e819900ce35142ea927305ba350405a8ec70f69019e8968066816b06cc0de8d37027e34ca033c0671a8e01ec0068d3b04ba02d46a5800f047235241238efd0f99091e03d800d1a761d1c3a5876520d235040de81b91a663eb469a4239801a34ec12e80b51a9601b43a3874b0eca41a46a081bd037234cc69a84d12092487a033c00d1a7609740078199084e10846a180310472353c03382d71a7a184c74a4067a2e2003469d805703323bd403b8d35036e06e4033423984ba0b7c7b8414783f20a7a007c00d1a7609740a38d4f014202d46a5846b1a8a003c3a3806d084e45c205ac00d1a7606640df81c1036a34cc05a8d40828f0284054800d1a76066423790811a9606fc0e080679ed6350200fc0a9001a34ec2ea846b0466352c0df81c11a660d346a0400f9dde1d94054800d1a76007c2e68ef9045e08cc69e800f00ce34cc1a68d410366070469b8d4b10ce134443c4067817a06fc6a584671a8e0f4c88d401f8eca1e54050800d1a7606640338d41003e352c0df81b51a6602d68798d3680cf06cc0de81b9038234dc69990491a96219c23384cd24ee351a00fc0a10152003469d8199017a119c6a383d3084e3dac0db8d35089a44043008d3d03da4b6a006c00d003e34dc00581b1223e33fa00fc00d003e09a467f401f82a600360a381990b961d940068d3f04ee09cc6a68cff003e49d402982391a82352c3a6874b0ef6091c69b80cb03b2019c2c185851a6635240db8d3500ee0a643508d4f016a11bc78b4299817a02bc24e8427085a113c6a28d4325860f82123c1b107c60ec2006c00d0253033c0668d37001633fa00fc5cb0eca04a40a38199037a06e43da8d332092351412381251a9e007c81c400d8b961d940cc800d0f461e943a5877b047233fc0058d3703b2069c0058d370f6a350414c8d4b0b0a4c4a14cc1bf037634cc8248fd4801b0bdc09481470d4a0a640068d45050a07bc81c8d4d0bfb15946a7400d853233fc11c874b00a6172c3b28129033202ec3da8d4105a617f43418d4d0b9a49d46a5846b1e2e00347be45fd85ee0a140a342998b961d9409481470d4a02ec00582751a6e353469c85651a9e17f469e81f51cd2351402c87b51a823e4415082990c26351c03d846526051ed60cc81bd037207046999049220e352a2e5c129028e1a943a3879f105608e467f800b04ee09d469b8d3f1a72172c72e8d3d0bfb0b3c1518f588b971a940a38d4d04ea1734219842f1a924b0c2fe456585aa42fa11ccd4d028e1a9411c8d3f04e63f3469c4239819a4a0a094c147025233fc2e582731a7e353406682390e8e4a0a11cc129028e172c6a692751a9633fc1398d3f019a014c1a181990f8a1d9411c83b11a8234dc1698067075a34cc097891f1116159498145cb825233fc1a186a51a7200bc03587470eca08e40948d4d06861d941d88d3700ce0d4c69943b1836206bc6998ef11a6908e60d981bd037234dc9178d328253051c11f83430d4a09d41a98d331a9a066411c84cd02521dac3da836f1dae352449385ef0bd624ac49284310b9508e611c8d350376352c48f84d509a2400c6a242399de21dac3da8ed72625051e3528147036234dc11c8cff119609a60ab93128473051c0d88d3702a61a9446541478d4a34cc4668d4f04d208e40a342699a9a437c1a1800b1a6e23346a78d330d4a06644188d3f019e0b54347814124c604a418087a70ed5051e69986a5033233fc896826901960ec46a492d3028e3b1e745874d00d9233669986a503ee23347638f21828a33fa763cd33001620360a08d3684d334dc0d98d41036a352c0d78d350d4a02ec0fb8243048223342e683431a9e3bc423782e10ed609a440680cd1d8d0ec667f86a5019604fc1d88d4f119a07bc69c802f00ca1d1c3b28f21033206e400f904902490ec667f813f01961a940cc908104723d740008003005e3bec69c82d505b63c8469f83b11a793d7609f86a50472032c0cc8f5d00ca002483f4f5da25a014c3528199019608e47ae8ef51a6a0b840dc8d40a5a733fc6a4917109a2352c93a8d4ca4c710cc6a484d3034d437e05780bb21bd1a9612588d1015e3bb402086a51a7123466a6827119fd233605d82431a9a44746a28241068617340cc80af119a)) (q (ReplayFast.packedGroup 6 0x352c97f8d48802f02ac09480671a9e003c69d80f51a66068c03b80051a8a0154052801d001a02d4082875f10e6005c3b787e30f96133426a8d3d1a9605940608c2d0e1a0eb205ac0f51a6600740068463018203740708cff220634da055c12900ce353c0078d3b01ea34cc0028d450046003405f82f505de350469e834d002e11ac2328d4b1a8e113433d85811e5a3cc2033c00f1a7603d469981a3000a351405285d708da019c05a8d3f025243540558cff069a04946a040b580ce02fc0028d45001e34ec2eb80f51a66003417182e71a7a35040f68769069a0eac26684d31a96167c6a44067800a35140078d3b0bae03d469980b50692019a05ac0f51a66003c69d8349015700146a2846d01ea34cc0d180a500ee01543b087590ebe3b6c0078d3b0bae08d2033c0051a8a03d469980e5003a003406180c108ea11c46a588711a8d003e0028d4501ea34cc072801d004200340078067018604a469f82e51eda07a47bf824908e2353c6a583431a8e35342e7887080cf003c03380f51a6602ac17582f105ca34f46a08d3f068e005a055c07701ea34cc0d180a500aa003c03380ab1d1600146a280e50042003412483431e4a3eac26684d31a96352423a859e80cf00146a2802108da353c17983290491003e00285df001e0bc403380f51a66068c03b80051a8a015405280e5003a003423b866f1a9a030469b83c301ba1d1c67f8765102e04fc235840d0e3a352a033c005078a177a007c00f1a99005e0028d4501ea34cc03b81a301ca029479284d31a9213546a58055020a1dbc0b1837702e23f8c7aa8d36801f350400280f51a66007400685df05e60f140078463018203841e180dd1a6e1d1c67f87651e0e04fc1a19046801f03d400285df05e60f142e68d33034601dc6a28055014a03943af876101561f2c3ac8e8b07c63eac6a5848108120f346a3800f0e1a04aa007cfef075e34f41b886131e890016002800f07c63502007c0b5019a34ec007823d000a0d0c0118017003a0084006916d0775003e00280f51a66003c033412585ce0bb469f8d3d0252095487f400f885233fc00780b5000a0d0c07a8d3300aa00842ee8f43240a09046a78d4d1a7e34f4178868f025209bc6a081a920e61e9c70040cd81ea34cc1a48004801f003c2148cfe801f03d4699800f028a0332007c463000a0d0c010800d001e02c46a6826f04ba34fc7b68d3a801f092c120800e819b0334050806c819b118c07280a701ea34cc3a38765024a1334002800d084e35246a684d11a96033469f826f083e125c2bc441f8e9e1e9c3a38eef0142118c05a841f1a7617742fe441f816a173400280f51a660074006834d1df235048268d3c819b03d4699801d001a1d2205ac0f51a66039401184cf083e1334213842919fe415c06680a70142049477080b4819b008c267842919fe10846a18031084e03d482b8d4d083e133469980e5003a00342bf8d4b0356049428d8e8b018603343a680c11a7e01ac172825d1a7515fe267800501ea34cc00e800d0afe34fc3a4cfbf01c635047b6834d1a7515fe267842919fe353407a8d33003a0034094826f0a3606740d48d371a82038474282c71a9d003e0078d3a8a37008c267841f099a03d469980a501ca15fc092851b0fb515fe07a911e899f00141a180f51a66008405f824900cf0d2469d400588e603d40338e8b0e9a10a467f80051a7615fc69f874920ae108c2678d428e9304a49418d4c816b109c21080b48aff00341728868800b10a467f80671d161d343b58edb014a08b40028d3f014215fa002c0a5001e001205ad057016900160028068845b095411c8005800a08b2033c0f51a66019c0d186a581ee34d2033c0f51a66039409180671e41172e12e8edf0f91019e005842b00ce34da2bfc0f51a6603942bf82e905ca0b9c1718d4f1a76350469e84271a9a174479c8edb08521dac67f90571fa515fe07a8d33014a039400e800d01821d6c06180df19fe34dc09f819d02463bec28dce8b00023d4a1f1c0f507c5133e7f28d4c84d31a3c6a6416588c60394010847f090211f46a28d4b1a8e146c0b283cd04d110f6006825704ba34fc3ad8cfe87c313847f443c5803a00340618f32846b3ecc11a4311862234da170c4751a9509a621e83712615081e3d38564814b029407a8d32814b0b3400e800d040e0b846a7802107c20ca41248675018219cc12082691a8a029407283c500e233fc0a2840d801a44240928d4b099a134c2bf8d490b26091a095c00d1f56048c0958d4b099a134c2bf8d490b2620321e2c2cd001a081c1708d4f00420f8419482490cea19cc2e682691a8a02a43b6875904be10347bd8d4a8787038407180dd1a6e34fc67f813f25050b861708d4104d2081c1f082cd004200341948249253e0f0a134c32907c20b34010800d2072353c16a88691a7d081e1f0800d040e353c16a8d3f105e3532103c3e1059a0394010820708fe120423e8d451a96351c1e28249068609a469984d51f563a34914426980420f8416683c504920d546a090d904d10f160118017003a468c103867d0b9a11f46a384811a9611fc6a283e1059a0394010800d053e34f416c8d41078a3dbc1a188711a65081e1f082cd0046005c00e8021001a0304267829f1a7a0b3c69f85cb040e34e479a88488b971a141878242899f007401180172345) (ReplayFast.packedGroup 6 0x9dc69d805b0762353400681271a7e05a43ad846304ee34ec125800b1a6e067c6a78231090235146a585d5034249ca0cfcd4d001a049c69f81690eb6118c13b8d3b00ae09e469c824b001634dc2e890d71e56067c78b81a105c1067e6a68d3b0ba2192c03d88a91a8e11e42f24169824e34fc13b8d3b049635340058d37059a0ba417382e31a9e350469e85d1033e43fc23681a6824f10a409341678466059a093c0dd0252092c0058d3700b600140068d4504de049c1468d4f08ee030417982ef05ea34ec69e8d4100f207b477c819f21b61e3c235877b1a96075c0b881690f4234d2146cd4504963534347828d085e17ea146c27521aa34ea093cd4504de04a41258d4d0b06049c2178d4307920a346a785650fae4112146c42f1a8609bc06e805b001a11dc06082f305de34ec69e8ef90f261d6489784f9262509be06e8d4d00b600342ea85cf1a76353c1798f32824f35140938d3301ba092c02d800d051a09bc03c807b115234f46a38471018248b417785e4851b0374125805b000a0034231846d0182353c17982ef1a7634f42178ef90266350c3c984cd0eb244ba137c00b1a6e09bc6a0819f05a6016406e81291a9a016c00693030f3e15946a7847701820bcc9398d3a84df016406e81291a9a002c69b805b001a49547cb8d4f0b9e1a3c16a846d04de1e7c3e788170cbe06843868e7b1a95049e1468d41068e0a3c13a8d390866049c6a4428f9a820d1c08f835711f50a360058d37033a0374094824b1a9a016c0069255051a34ec1d885d5069243548f587c8851b003402d80dd24aa092c0058d3705e21d4c0608d4b08ee1d5c6a7426f82520c020ecc12903b106ae0d581ad088d08d60068e8e84670dc47f341d59a7a0c9469f83511a82054c22c8343025200140068233047e243c49383771a6a059c0b881d50ef21df43d887a7046a0dba12fcd3f046e08ec135815302520d446a082d3064a0a5c1508f5904bb3d7c3d14235825238042f78d4c846734fc13588ca83d307dc1a98248837f09541688129000a00343a58f2b00da08b482b8343026106be69981a91ed5068e0ac806c80c73b5467f4011825234fc006806302c621a46a280a1013e34cc88f801109aa352c7bf805f04e234ec2ea8349035e08ca008d11f1a6604a469f800d00c6058c4348d450142027404f81a31a963dfc23a805f1a7610f42ea8011261210220d1d11f1a6604a469f800d00c6058c4348d450142068c095825f00be175469d41a38fba1d6474587512212000c97d416399fe04a469f80a1000a003417482e505c6353c69d8d3d0ba2097477c87930eb2058c6a2904520da06bc1e484cd1a8604cc216905682c733fc0948d3f05ca34ec12e82e91a9e17441718d3d1df21e3c3cd82e71a82058c0b2c005001a04cc09884e10686352c3878f610f8e03961b880e482c734cc0948d3f05ca34ec12e82e91a9e17441718d3d1df23bbc3a3878f1d160b9c6a081451faa000c035412599fe032c69b81251a7604a469f80a10186092c006805d03d2353c2e88ef71dde1d1c7918d4902b201ac0d7803120d63512095c00d018604a469f81e91a9e21a40608d4508e241141e68d46824b04a469f80c30496003402f82e504e609dc7b681e910d234e467f84711a9e351401780cb1a8e34dc1e690450eb21d4403581591e463522082c00d00cd03960b78d34816b018400680b51a9e019c14140b5816a351c0308d3b076210846a1842708e600340728869050503966a68d3b0ba211a41258cff0062003405882c71a82039469e82e30505039600681ed1df218243c58eef1e221d1c147806b06e20ddc82b8ed31a6902d669d824b19fe10846a18031084e35246a68005001a02d46a785d1019a02c40728d3f05c60b9c69e8d411df21e3c777880b0e8e06fc034806b1a6e027405090571e2604cc0f18d4b099a160c387856681cb35341258cff02523f94103874e819b10846a180311a9a11cc030800d018221a424180c301c234fc8db80691a6e1a3c30087470e9e1f3c3d3865b0296350205ac3d300c211cc00680b50906111205accff1a9a10846a1800d00c2019c69f8fe50e8e3bbc3a5812904960bd41778d411a7a01e477c8f770b9a0d3469983e11a9641a4055ccff014210846a18031049601a43a687b300c20014006846f08ce353c6a3806701560a0c0068d4d00c2092c2138d4905e61774341866f068634dc0ab8ed681570f4c0308067084209fc02881f7004d029600e8d4b08d635142138d3719fe04fc6a48585119d019e07181e8803b33fc05080a70152019c006801d05d23dfa033c05f2619007669b8cff1a7e007409f80a1014e118c00680c100ce02941a1828d0156160c2c88e0b03b2352400187790e9606fa055c463001a15f2052ccff027e411a033cd3719fe00747c1800d1cc9007617982f51a76440c6a04005800a1a9200bc6131ec5003e78a926d081d001600b80671a9e003c69d80f51a66068c052800d05d20f14002875b14c633fa002c0671a9e03d469981a300ee00146a28055014a118c23e84810ec2351c6a58759079a1354203401781ea34cc0078d3b069234fc055800f1a7600146a280f51a66007400680171a8202d42318d230182038467f88651a6d02d669f80171a8204a40338d4f01ea34cc0d18077000a351405280e5001a3c9426684d509a6))) (q (q (ReplayFast.packedGroup 6 0x3f5204ec0070162002c67f824b04aa090469d4067800e030c0058cff000a003403280e100cd018e6a0800b19fe003c6998145001633fc004800f1a6606a400380c3068e004a008c0111a81004e0918ee124f50046008800900020d0c0078d330352001c061800b19fe004c69f80df1a6e04fc83f8f0a8027004403b8d3500120d0c0078d330352001c0058cff000a00340708d37027e048c7a4876b02e21f2c0b340118686003c69981a9000e030c0058cff00a6205c78b87771e06003c69981a9000e030c0058cff00a6001400680e101c634dc69f8f071fc634d49838f26801f001c0718063001e351426f800b19fe34fc04e8d3b037e1de4031800f1a8a13846a584df1a9234fc0058cff000e038469b8155034216140ec400f9a7e027469d82d1001633fc12a8063099a003c3a38eeb1dde45cc11780130815003e0058cff1a7e027469d825500c6133400380c3001e352c26e8010801f0b440058cff04aa001c235800f03424c3a007c0070186003a04ec005001a0d4c098406989ee13f45ce4063800a0034099401183463522003c09d000e3514030801100d234ec168800b19fe04a4029800d08e6027c6a680c105de34f403c81051e2e1d2c0314105813e001c6a2806108e6003406082f51a8206b40d28d4b25f234d2072c19d1a6d027e6a780071a8a00440348d3b001633fc12a8129084e06fc6a687a30ac902760038d4500c200440348d3b05a2002c67f825502520034231809d013e06bc82b8d41209a34f40728d4f0842350c01880650e8e353477785d11df103960728d4b002201a469d82d10252002c67f8255013a027c0d78d41000e35140308e8481cb00440348d3b05a204a40058cff04aa027404f81af1a82001c6a28061001a11bc2338d4f1a8e0bd4782409f800e3cfa04ec0071a8a01840058cff002201a469d8255000a00340988133068613846a5846f08ce353c6a38d4d1e0a0bbc69e8f771dde1d1c031cfe520d5001e002800d013a029c0318fb5000d02760348d3b22e60044168800b19fe09540948736800f018c02e809d08ca001c6a3409d802201a469d82d1001633fc12a8129001f45cc0074007801a3c1400880691a760b440058cff04aa04a46f88d4f1a9a0bbc2ea8d3d1df21e4c77787590e8e102c003823880c700440348d3b0016018a034c09d0022002c67f826b05e6353c13482cd05e6353c1758d3d05e2350403480bf0252002c67f809f01ca1e7c97e40e580f204a40058cff00a600343e78817260619740d68d370e1a352c2cb857c813f0bcc6a782eb1a7a002c67f812908da3514210809f1a9901a60058cff025218043048d471d66350c01880690e9e1e9c13492fc813f350c7f2874f0f4e4bf204ec011001633fc04f8d4504d6027204fc05f001a3e0204ec05f1a9a0044094800b19fe003406084771a9e081c97b40119a7e00446a640679eca34da008c00d0022027469d805f046a11cc6a285cf00ce353a04ec011001a17442ea8d4f1a8a0ba43b340118022002c67f809d00ba34cc0a2888e813b439c008c00b19fe09c40828d4f001633fc006809f002234ec2f282df013a3dcc0608d3d02c60b9c77c8d410f1e3bbc3cd874700da0594699905703520d3484085ca8023027c0058cff000a00347b68463083235142388475105e351c6a58125109234e40728131002104960058cff00f60b94006823f03561cf40658310813f003404f8d3b046a0b9483e8d39024a039414c4125801633fc0068011255e0d546a0812503ee090a072c00b19fe00bc7f684711a8d027e0828d4f001633fc00682df013a3dcc0608d3d02c60b9c77c8d410f1e3bbc3cd8747013e35142368736813f002c67f806d00d200c40b28d430846415a04ec2df001633fc00680bf08c6027439b8298813b002c67f8005001a004409587df1db63ec4098400b801a016c04f8d4f0016037404e8d3f05d2049c33580c0813b037400585cd0852351404f8d4f1a9a016c002800d08ee10bc0608d4305e60bbc17a83c91a7634f46a0843304ae3be46a487930d161d647878d3280170374072809f1a9e016c006809d0016019c69f400b9a76027c6a7805b001a3ccc6a68257085235142ea809f1a9e002c69b82ef05ea34f46a08ef91d22052a04ec4291a8a35340728d3b0baa027434681271a7e095c5024127813e353c04e82e90631039604f8d4f00b6003417980dd1e65027e6a6809f0b9e069a04fcd4d085210bc04f8d3b01ca34e41288ee881cb10a46a2846d1a9a02742178d43079210243ef8edb013e34ec06e805b001a435469f80e51a7a096c77c40e59ee60b8c15b84890629027e07288a908523514236809d085e350c1e484090eb2037402c800b1a6e00348418d3d05b6049c22c8761025234fc7b682e520fa1224121809f041e0c52093c09d210634f46a68fdd226a34fc1618d3904c60a8c4f540e58852028632585de813f353404e842f258634e42148d4508da350c1e484090fb23c4406e800d1a7a3a7c0f58f6d05ca11c42448d47062a0a840a1409d8852092c0938d3f04f234e413b8d3b001a353402d816900ce353c2e890d70f1e1e6c04e809f01b600140508f730eb634f41738d41068a1e3407283a88143351412581271a7e09e469c82771a7600346a6805b02d2019c6a785d121ae1e4c3ac80a108e217fa0b4c1271a7e) (ReplayFast.packedGroup 6 0xbf63118c3a85e318bc42142eb8d724552152c6eb05490b8e73b8b9285c30e3c80242df8a6a402a16ed0c7035e3b1216dc929039e26aa16bc53507b613f480f42d38a6a1632168c2f70d2d007e2d4801f0bd2460c09142c7880a138a15bc55923890a9e09e8da285331b0c2f586311e81091e3288246851f18ac348428d8d7a4032145c5411f3109e6240868684ef14e48fd42738e263a7434a40cd8d7a0332137c0ff0e8909ae3c18754801f11dc007417d820614ec0be42698b7a1eac11c426384c6336432b8cde84c7193c3288cd684c333845fa425f99ba33943268ce284bb188c90542578ce6185430e863b1cdd095661b850112ad094630d861505de1a22123c5090d2101e603c8f2e848713a40768ea884730e1c19b423585e20922119c12119d908c631b85c8845f12c473841658dde213a00fc4f1003d058e0b28162845b0dac2fb83611205083e34f869b0e15081e1948327216e1f4a0fbc0fd0202267a0fac56f0cfa1c7a096c4e709c604b482e41f39d7607c643d87b906f507b64be8389132507661c8838b146d0186030914483af1af481141d59b1a36246ba8d071afe440c6c2400788d2001a0dfc0190042045a0d7c2f11f8106b6377923c8357193c60d41a99f421c8a0afc0cf06ee0bf203dc07b02bd069e42686b10b75069630687bd06f1068e1c590131d79067e398902e833b198c8ef41698c6a18ec18b41679862331a0b2c25b1a35058e68d8259049e34720aac025052e0a7417790fc829713f47a041438c760a541cb82c88257188c5fb41298c82084c90a41278e520c1c95641258cce1992091c3db222904161ff911081cb1abc355853b2019037e5a3838b1345033629d80ff2019030e06189c301fa2ada061c0ff02022622053d117014e14042818c32816b017c17991d08157258c4a040a98a9e2102053d11718f2445c27f8c34814b153c64540a398d61564648409f992a31bc655409d813a259c4a384f112a9027604e87e7127d027627e893a80cf339c674917880cb01d416782a71d9d018e6878d0a80a70f5c4e840318c422b12017c28907460e241bc402989e6007e24f83db0a7212da00ec9cd0a7614dc6254013863607cc62540118dda1af4308400f85ea4192006c8fb125e0e8c487400b8e023582004c2e90d420c5a003c3cb08750016340868908fa186a001c6390c2900060078d33003e3edc00f8343002634ec008800f1a66002c67f80091a6e04fc0008007018602c4002800d0006212469c802f1c12019469e87470eca007482482468007007c1a180131a76003c699800b19fe002469b813f000202a400380c31a7e0b5416780031a9e34f46a28d4d1cba28542e68d471fbe43747ab401f801e34cc0058cff001234dc09f8001000e030c002800d00c634fc16782d31a7a35046a69283003a1d1c7b48d3480270004002800d05ba0b5c6a08d3d002634d400ec38102dd004e0078d33000e00440058cff001234dc09f80c3003d000e00082d31a820b3c69e82d51a9e0b4469d83511cd10006003801101c2000400580070026351c69b80311a8a003c69980b119fe000c69d80b5092e03340528d4e8027003c699800b08d2119c0144003801e34cc0058cff027e018c69f8013000200c46a280070186000c69c81ef207235346a7825d00cd000e0078d33001633fc09f80631a7e004c00380c30162003493d87470e9e1e543d3801d1a7a3fac0018d40803b1d3c3d387470f9e018c69f8013000200c46a280070186397473485cd1a9e353434782ff02960a846a088ab1d461c343008658802700041a180131a76003c6998007001633fc07080e31a6e219469f4013868600c46a280a7001e34cc00380c3001633fc0298d3901c2038c69b8d3f027e098400987e103aa41243d381f51a9a02746a7911d003a02ac6a5409d800e038c69f80e11a6e1a3c237814b1a964c446a04053800e00440298273261e002c67f825f03a9019e00380c30ac9014e00380b1006235146a6801103de003c0058cff0486018c69f85dd1a9e1a3c84090570932234a018c00f1a66001c005846d08d60384014cd4f003a352a008c00b11a1000600880671a7600041a8824b001633fc76587988003003c699800b19fe05140078d3300020394004c0e1000d000e0f5828a800300440338d3b0002027469f800f1a66001c061800b19fe014c77a8029000600c40178efb1a8634e41a181048003003c6998007018602c40058cff001a01e403b80a30002002469e8d3500ca0e043a387651f4e048a033c00b19fe003c699814525e600440078d33000e027c033819d261d019e9798067000d027e0078d33000e030c0058cff00f201dc0518d3d1a6a4104771409d801e34cc00380df1a6e0674033c0c3001633fc0298ecc8023004469f806381c6001a008c011001633fc031826104aa027469c81ef1a75018e00380c3001633fc029800f1a6635040d480631e2e3cac40b874700ce34ec1a6822c80cf00440078d331a8206a40058cff00a6001c0618063102e1d1c0338d43013e00a40178d39020b07bc00380b1015a002c67f800504921734013917f079e351c6a28e671a99027e0078d331a8206a40058cff00a6001c06180631e19019e0058cff0062019a031c0111a82003c699800b19fe01e400080091a7a018c69c81f1013a019c3a38765028a)) (q (ReplayFast.packedGroup 6 0x2e64110901c83374aa430a8287086e459c756887482e70a8474086ef0d7e0e147fe886b10aa0a1c403838310ea192c30492a917d904ee04183e105423a0407e8bc902c21bbc01a86bf073e48743818707070a04ec4358855100e1edc1bd83a10e461c842a686730a462fb421c816b9f722e6209dc13b074247cc3df815f17da19cc38f86150a9a10dc7ff415f8c4618945ef83fd173104ee762872117e219cc3108bec81fb1c0c1cf80830dc226ba076c6e3133d020e36a839b0e12020c73a80c78a0e43b489b83e707f23cd2041c16b01fa0da448e817301fa00d41cf922702be03b436a839b072e0a8425084fd02761fac3ff87b70e060e1421e8083018d05ce8c680fc82d703f401a91b082bf0e5c7c580fd81fa0e6c01a86d501da0e7c1cb870302be078473a8a91153e2a7428181cf02c23af40e6877510323afc810854d15561c8c1dc816b0a0e36f20afc39b11d504ee27e909081fb0e6c1cf898681db00d41cf839b01fa04ec0af80ed130d057e0a888f309fa23b2076c0ed029a0e6c07e88ea82bb19cc30a40ed82760e6c07e81cd01d903f61cf916b01fa04ee38480f91cd903f61cf80fb83ee2472076c397073e0e6c4c98a9101fa243a075c9a509fa267a074c56b0e463fec0d981a8806f14c4490403587360e7c01a850d21324a4c08a83291ce900d601b84ef006a116206ccafd06c2283206bc6770c2900d601b839f07360e5c38182a10a9a15ac01a8921173e1404067cf93179100d601a8a99123a14341b48baa806b2dd4277870308a21c0c1c280cf006a243c2808f931d0100d6250852d0d7a0584290880310121ea43f787750f82143406b86c10a0207cc00888eb074a040c1709167066e20f425d803506ce16d206bca73125a055c75e40cf925e14042868bf4818714ec0b084a124760dea040c59d09d1017602e899280f71e5c7d140778412084c013405d93620e8c4c5405982ea020201bc39f0736142c01b903308424264949811501da4b0201bc45d0a160e7c1cd83970542046422f856d0ad205ac06c805d09c200dc6bd8d9500ee01642cb8d531afe485c15d82c1057a0c6c0cd8d971b0e360c6c48d9308ca0f3416781eb0076033c0ae8762806f0e5c1cf816b0736057c06181611b9a00dc0e281d4806f01641cb839b073e057c061816102d604646a9921705760b0415e80d701820b346de8dd11b8a370c6df80cf006e07ac07481c701f601ea074c40f11d5030e061893d020623c206cc397073e117c2b6816b0736046406c870d08ba142c266870701d20ef476483c11de60b9c1a181df059a0bd46a992170c3203ac0af813b02c205cc061895b1bb237b43048de881d735fc6bd8d751b12366c6cb8077033603ac06784691e4903a622f856d0ad20364386845d0a1603a20eac15f039a03f420741cd953a23ac3b88a9882bf073420688e881d30e5c1cf816b0736046426687071cfa354c90b82bb05820af418d80d703aa030416680e905e618640af8d7b1b1a366c6cb875d1b0d057e09d81731bbe37a46ec8ded06ee18240e68916827736f46ce8dd11b8a374c09d910c81d3057c0748dbd1b3a371c6e18dbf1b8a370409d824d1f9d03a603b817301d236846ef8de91baa376c6f38dd700aa0f2c01b834d049a1cfa0afcd7f1af636346c18d871b123614126815e83ab046402d805f1106075222fc50b08b31c0c384839f0b4e11640d884e6839b03f407f8a9281b3142c1cf83970e121c0c06c85a708b207140d881b3252e24bc0e6909481b3117c22e850b073e0e6c1cb856d0ad605ac23180d9125e03f45e581611af604648199293085e04540768d0881b3118c28580d9072e0e7c2b6816b0ad611746de81611795118e1cb856b16a903661cb856b073e15b422f845d0a160e6c0ef80d916aa15b42b581c502d62f2c497816101fa42546898d7b25263a4c0a28d9c88bf0e6c22f856b1555117e285839f07361c2438185a708b206cc94b8aaa88bb142c1cf839b0e06114222cd28903be169a228c6df087907362729032818f05841bd852121420e842a68722810710f43748abb070a020c5e48bab14e63a04457892d0a5a058425083a90ee240343f587f5038e07343ff87b70eea1eb4292852123e60b8411c8467074a114487d4083887a1ba455d83850d820da44908887123a243c29681610942040c25c900d0fd61fd473087ff0f6e1dd43d685250a42149c8f98ebd05c208e42b183a508a200cc0638082889b2d5c27e8b5c888f330c27f8c62887b261c45d8369135d10ee20f86290791107e5048aa706ca24aa207c103123910362068995020222e2206c10301fa244a204cb2f0c462ce2203cbdd0c462faa1ffc3ff12da188c4ba43ff8c5218844b543e3926618a449b4221873e0e6c110928085b70b6c5e843e18e063e4a1e4caa1124a0d9450143c5915a2f7a1e1d2e317c107e60fc8f451ec6178207bc0f702d90ec6252855f09ad0ebe36386c116450eb663986d3167d0eae6188cac84ef18bc13b400f81c2003a0bec38f02f90ea6296928487031b2c8f341b5836a3c4a171c2e31d890b8629d82e086f30a84972400981c600221b8c47108b90dbe23e914286ab18d490641f58e5607d21a9c6370b850d4631a928c836f06dc769431b81ae117a18ac6c320a90c4635e86b6860b3aec61c43018c6a457217fc6410609) (q (ReplayFast.packedGroup 6 0x1cac007471d8dd21bac667470d97b640c45f046e39cb201bc2e54419883219f48c346df863a22b235bc23f156109be280826e83e30e2c1d1913902c207c2358c50520651ab61c491c68d4b044489146a18c7e224217ec28905f91a2e0b085310d1506ae14481aa8d3f1ccc448468f8c9e149a345c8550f6e215a341c1c3018119de33a8677018111e633a90cf08f21852292c2890a49019e03f80668cdf0e747fc435586aa067232ed0c70cba3b12335c289106d19960b084a50cc9149621c84a502c2469429240a9887202a2332c8852119146628c8ff486ab49f41aa465f903620cc60d400f801e1c7a32ec1c1181e0eea32dc303061203022b9c573018119668c7816f0ae244a2271c4e3032918468c7929702dd18362b885c8874b0edc1d24551873e1542302c1bd09d91806079919a8bff02bc3c445fda326466a0dcc1b915bd17ee323852681ab035404c405b80b64562007c05b001d01de02d80768bdb016c80d420780b6081a096c05b0259049602d81248baf016c81641dd80b60772111c05b0445042602d81088bab016c87245d180b63262242c05b0909172e02d8f348b93016c44945b980b6398a2dac05b2345169e02d90b68b3f016c7b941db80b6076a060c05b0181165e02d8e64804f016c01345918c820b8a1d9c3b31f8d1636323828a8b0b023c16445818c8e45d22bfc4390c1506962d58289034915f60dc83ba8af30a248a445698b5605922b3c5f30df60f6c2b186ad0d5e427c89945658a720f6c05b86ad0d5e427c88a456384ee453a2aac321033a3a941aa437b82c20ea480a837a8aa3191c04882c88a4f1d0c31491d70d25148e11f92948a4316ac25083db0a5e0c42206c4390819147e565914a84af4a7c94a859d04ad05763398c2502b90cb6196831f0229146e339900081db18d407645098ce61c7a274c12119dd139633986170dfe1c7a271cc97032d138602d810d22ad137607a813289b334440a98da4840308046d38da889a705140a08d1889a31aac3598744899f127c14644b1893e0592241c4a10199120629f8f9888eb127c26c44738cae0bf2238c097031911be10c913088db1bb48de42d7873e024432382ca816f18bc16b40ad8c5e16a48f2405f8222462a02dc47308e211b405b80ad00be016c853846e88e311c4901889888e311c4875447388da02dc056805f00b6225418c8d1e88df017c02d828102c62252236c46f113e0c742368471a3f22222237c46d06c62222236c11d116111a631092a688cf14c40d644658b5217a42dd44638d7645da22fc5371e8111761c4838b130911662f18b150bbd0bbe30a861b05de49fa176c2ed028d114621b83d488430fdc28986df0e02130a207c3b925b91036860902b0c1508e65478239158d100e5e38bd30a9e2ee213ac04104ea01ca1fec55f17910f8635d86bd18a50ebe36283ae869f0d3c4e540a78a2214fc265409d814e02721e6c4a5173d0dde1bb857880230e2c00843a58e5646d21cbc531173d0e0e5798bdf06c2280a1bbc58106cf1cac390434f936a14f4600434d8f5e0d3a18dc9f313ee0e8c50642e18a5e16b4326851e801f1cac894800f0b4d0b66376852f25690b3e4958369154d0b3637486ef170d0b0672e827a857b18ec14986168577397430b4269828a04f468242639ae6053c686425f873608441a0424d856632f211ccad50abe2afa110d22b196500c68c08ff7006108061a490b083ef392c71086091c91015602a80571b5907ce02d803f2541010e021840283ab0c7c18e83bc839b473c29d8539137d06de53c8a83150e3c6c53d41b3836606dc48584f311fd06de27a8501164106ce47e8b0f09f62c620beccdd19ca17a466a416b98ce13fc663415f83660b9c18e83ba827706dc0c640fd84c6097a076c729241d033e29c83db2392048a041c083183e18cc53c40838c6218bc52b4079901e161a01ac083006a1c0c03c8f9317a901e603c87030106033a03cc08307c201e45d58709258e020c1f08bdf00f22eac076862f02d503b61f0808302be2fc403c8bab0e061c241cf80fd01da0a84740816117ce22c43768035244e04ec35f8707070a39b4283913701f205f42f68a0b06161a9c24c84210c9607345fa838310a907360938fcb0aea138a0bec0fd01062f9c2d482a11d0204ec13481fb0402282c185842f0509057e041807907c22eac07e8be70e120e7c3768035244e04ec35f838502be2f7c2f48bc32569057e384808300f20f849638baa81db03b44d740798e0601e427786df09fe020c49640798276020c01a839f07360a8403c83e11d0205844d74079a44e1c0c7c984a1095e1afc1c28e81135e22bc539815f212200448f991670fd61fd416c87ff0eea1eb42908ff302fa08e42a885550c0a07440f58078838f18a4854419b839e066a09dc3e10275066e27f877082e71aec31481ac82770e6c0418aa881fb020c1cd83e1155200d4041839f07c2487407e839b0e061c1c1c282a10d7e3a045e48bd50dde058409d8a73175612840af837b074205cc5618803100e1ea43f78239097607ec2e2886b0b722f7a0b9c54d10fa1c8c5fa415f8f761efc3f78773100e42440be85851585004625081610dde00448068585034504ee04183e105423a0407e8bc902c200d45ea839f243a1c1c09d8bf502e6057c5f6819b0cc22fc4314862b17be) (ReplayFast.packedGroup 6 0x9d42f248378c8247020eec50701b20772273cd17050503660608fc90aea139a017c02f0c7a106406c882f0e5920ce5c48ba683bb1ca494b81dd23bd19ae2d684390cd5200e5fc8bcc8ec7200c3b148318d5e1b1c36188f5160a482459547c58d861f12417c2190b8920ae48085011625028e051855318e920660888e6c902f02ac2f592e6901f17ac6fe47df974a140449347638ec6271a3eed2cf139100be017879588321e542f58c5a8f2b10642f8c7bf15e90366017841901b217c43dd879481b328141b08af4805f00bc06c87d30f691f6e1c48b488fa7017c3d9c3f907ce17523d5c41b0a0e090c73646d78dae24ba06cc49501b11c3e3ef88fa8daf0d8c5808aea81b3123430380d88c1f0cac10b85d4845b306452683c30fba1c3c11685f795e214d42998afe81b3125406c422d8bee3aea014c3c3001a0d8c5768ae900522baa112c419045a428a06cc02f0832023406c87db044909861918ea8844b1b6c06c848d044a1f4c56483d704321b5420c919924de0984753925d156a1eac3078439128517de3d9871d0bee2932195c39d068204342ea4225805e023420c82250f921f2a112c02f011a10643eb832b005e02345c0848d138a1ae443587f310aa1edc73086d70f6a036420c8225042e175420a85df0c961c4c52683c30fbb349c2fb8aed07022bc22fbc3a30bee00a45a2422588320892195c02f011a106419587d78f922bf2195c02f0f6a106c2ef864b0d7212344e2808d1702214c41088551cc21b5c20c822503f61c4c1e1802f011a106469387c915d2438457b4225938a02345c0839d06821f2407c8af315d21db457540d9805e023420c87e7005e023411280d90fa62b241f4822281b3106419580d88f972b841c48a228f930d8c4918929125e243c46c90ab123903663e480d906c21f744fd8a07140242ac4f347c98d721f243e58d550fad00be24a802f091a48623e7c7cf0a6e14f4581480d901a273c29c89c0901b14ec29e8c04901720241b188bb0a762472404c98b0a762baa3d3c7a7162614dc4c748038a7614e44dc402f805e1f4c1fd87b507070fa42ea402f8f6a10641c1802f0feb0c7c3edd0c71d8a070433482dd0776179417392488ec30d8c4c5402f8f6a1fd43b087db0f6a106435c89ab12fa262c4d886eb10aa1edc017831f13251c7638e8a3a8ec312543b047f5863e07b23b0c7b5063e07b45c086db08321ae412e88550f6e1fd41b1892911b21d8449747f584ba2b84578923911f51f861b1800c8fbf24a446c8761805e243a3a5c48d15d11c765a1802f174d17de5a0802f1729097612e91ef17b50cae195874a87071ed420c83830cd23b1486381c1254617821c1c7b5063e07b43a587df0e3a106436a86b9070617dc3b088550f6e1f844f947e78cd20b742f047e1a51e279c1448a068ec318c43b0432b88320cac2fb83c28fbf1f5c3eec36113ed1f6e91189d48faf10644f885f715c91f3e4c6853513211f36743905a8ec31d844f447cb883228942fb89e48e3b1ba43758a170e391f2620c8b2d0bee27d23e3d2e904220c2c91f47c58d8a1b1c58f47b180fe1ec23dfc363124d1ef664f854f18fd1eee1b189f28f6b106439647b394862f6c0178b4a8f6303fc00047af94920e245a846438432190a3d6c53b0a7226f225bc6b3096d1eae8a88ab48f4f14ec8f14225883208923d2c0b3062d1e8e071831684ff46fc13f47a1a04a274a24dc72b077219c442f849b01811e7e174828287db0fb4927420d86523964106479b8e560ee41d285968c07180c7e887998cf211123cbc38713ed1e5646585f1124d1e4e05585ef0f191de63958fc707720edc2cb4671876e19c48ef440187de100220cc31d0f261de42f7841915451de618e8779154e1e4e1b48793083217bc49347558a722e5a20cc755221610623b3c767182214e462247938ef246523c7c78f189214d4600478f8a662b6a3c6d2b11892140c4a2478b8c6e44c41a98329253248942eb832505dd083610d820d004d1e0e38484c88efb02c405f849c880310042e5477b8b860fec1f485ca8ef3081c20c472384ea178a034c0691d810ee61dc85710e451dde493836915451dce24f92088edf14e44dd476d87b6075a312c6250872476a3b5ca4307122d2a3b4c3db06211d9e299853517f91d7e522838916991b7e28184f712a106763af819c8833106436f410987ce042220cc5eb0832249c1b4831d154507b60f6838b072228ba3b1c53d17f508861108c8e8c33488430c47618c4627b23afc3b9076e1b8a3aed279098e141c2bb475982c22a12371c4890dc51d5e8a0887a883310643aac6d5063a42223a9c3b701811d463838d5a8e9f18c4066474b941a17dc5f0473782261cda353c52d0a662db2279d2910989135e38287010d4d106635b841884ab095427984fb129110663a58419092a135a371c4990181135e3a786e3063a08fc54d88ef09ae2a72371c6e30e9f1d3c1b4891e8e9f465c8d8823f09ee0da426b89208e9b1d3463d850312ad1d3627b8eaa8dc70c74555441988321b8c76283b90bda1ce2077c0ef02d9135e252855f09ad136e202811f09b51ab637786ac89af1b042f185e1080a192c26b8f3b21e11d2e18e86df0be60b3a3a4c74918ee13ec4b247498a0613dc4a94745847e1b8c140473d8ad6003a39bc10b004d033624f80cc801f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c66108866e88af24d41b18b0684d70c741d7831f2532003c01785f9172223b489384951cbe3f1405a85630df208b65cd890715d1070e11e830304f5003e18f800e8113191c04492a4816b191c108839b04be0c840d58fbd011e0b2c05a82c88357154416b80b586060a7a042d0590db9003e05a81ab001e08440e14029889e0a840b880911ade00cc1358084801f02d40d5831d253200bc35c825f16e203e44218d57001e106c12184ef0a16181c7a086af0d8e4034575400f8356084438c92991086355c18e8b71016a00bc0148457045a003c49b85f68c1b248c299891c801f14a400781f50c1a202a22bc1ab063a4a644218d5716e202d422b880b04221c6430784150912177a014c1ab10862dc405a802909de06ac94c8d57063a00bc47f86d50a2e0c7440581f50c1e1054224842d07a900a60d592991086355c18e8b71016a00a422b4719847a1b5e181827c805300bc18e83af09de1b7442c8e6110b61fb494c86d7101600a43078713082a02822c2c1db0321070e12f81f90386154413fc01b1f79070e323839b03f216142ea40b583561b5405a81c3091609fc42187328b2349ac6f1427f8a8a16020e1c1ab04220e6c3e4864125d20c2c7a28ff904fd02d60d5821106460c743dc81350b221f242a2858107e21324395805f022607840fc85d501ee3e5420a83090bbe178c1ea80b50e321c6c0e147c983561ecc02f92991aae0c7419187b9005e2dc4469901909de486447f47b98836141c75441ab87060c740d54669878618c452644cb91d2406222bc02f045b3f1447f41ab845a12540d5422d88ae132c116808d101508b62658457035600bc36a8669013a145c32e83af077a1b7471f885b10b21ee43f68e61091a08b238ecd27175919a616e87c912790fd61f283f50ba9132e0d58457063e132c33482dd0cb9132e36a809d25ce236c16e86310fad115e22b87d3244d115e18f845703561fd401786b9170219a427780b90e3a1234429890110422bdc87b90c103f60f5c265832111a1115e0d588fd08ae0c7c334c25d005e24041758afc88af0c7c16ec66905ba115a38ec48d138906ae18e81ab1e3915a61ce83408a3333042998c60855f183c1f5805e85371cdc2dc834083671074130410586421cdc08285d483570c7418f829b0f9e1e4401786d5055e14640d981ab149a289c8af8a2c835700bc57b83af0daa06cc36e885b106a2bf457081ab15e5146656c83af005e1ae47e286dd10b621643dc8e610e3a1c344838bbd0b5612c45aa42af8f9e14642b487cf05361464157850b077a00bc41487e11c7d20a620d8ed9053a00bc41588290a0214b44ad482b877a28fc280852d001a245446e82891c390abe20d8ed9053a0ef43c8802f055e24f43538e1d25c20e8c4838b4e8a330a6c3e7879110f21f5a14dc31f0f9e1e44479882b053614642b4caeb0a5a2bba28cc02f0d721b1c7e286dd10b6218442c87430fee146429689130ad22f12489cb6b122a21d624f88748ad32c9c2b48bc08a3300bc36386dd10b21fdc430874310b620d43dc8a3b12262e8c5d3828906fa14645cf491396c22d8c48984a510eb0484537851e85370a6c01786d5013a145c71186a78d4e46ba14dcea310ea0a6a353c93319260a24353493392660a245b1852b16c920ae3c8802f0daa2dc441548f391e614a449d8937127b2c442998b0892771cac28580e8926f480451f493394fa311a479cb7111e5245e39580e8905b20b448e49078d8e1b74430874323110f361e68b9c8e1b0f0c38649018d722e0442a87b706c61c3c497482ba1763c7c7a047d78d722e0441d885b005e1f2441590bd0fad23fe85d8f4091fb13bc43948f388361ae401785df11e3192c84247cf8fa61f3a477c43f1579234e3d9832111a51f3e18f87cf11db1ecc80c48e987ce1cdc93c47cf863a00bc5b887cf0f22221485d92271e811f3e18e8791064213bc76187cf07ae234e26388d18e6e10548f683d48997132c3848340919f0d8c494891b121e23648468920919b14a426147cf89de3b0c3e7888501711f3e35c88cd0f9e30245948503120d233635c83632432302449448c9870e2d32458c08d143122a66218b2e913f305455045f98bf22d2a44ad19f154d09e6643827924951eee04687ae8f6b1ed44cc838913051ed61c58391146917e61c589a6805f1ed420c802f0bf2225444f87bb1191227e1c18419005e17cc44a8af28f5714fc3d540b98172253a40cc5471031225601788950be6310a44cc5ef0be62f62416c4fd105922563da8383005e17e470a419599a617ac66d405b832a434402d489387ca183a447c3f70c3d22269329122805f00bc20c8af906c600bc49548858a0e21ca3d6c7ad06c6220e4b8896c90f3142c439c41b04c1217e1b18af8870721cc1c1861e81a3217c2f780d090eb19fc2f0471d8e3a2eb2439c21b15b920ae41584fd0a0623f2438ccaf0bd632da42fc9db0bd6275a3eec48710be21923d6c419165e17ac599476f8fba4b3c3b7434f8f5a0d3a433c38b0d1521967e390071eb5217e24b841b1f8e15ac7ad850b1f2e13aa343c64f1991122623b868683bb122424c81dc90830ef40f081c2906f045401383e7099108961858836805f00bc3da929b044a00bc42087b510af0c2c10892e91e8a09f2424cc690441210e0fc92e890830c7c3da483d8852) (ReplayFast.packedGroup 6 0x1bac5118af11316037c57a86270a6e49320d4c72d25361ee4396800f08ae00d4029808d049600bc20482a115f22bc457a8af3131619348c0853710c2218c3a18527102a191c16a408d8df6115c396808d001e014c01781a912b221843a18af908e62bf237dc08d0a861cb41ce8731213a014c22b872d011a3ac4575800f15ea1b0c579802f0ac61d2a046c72d001e1bac029802f0df61f1c3c2808d14521f2c5788aeb15ea1b0c0a547858f8e1bec029872d001e00bc108838315f22bd436180310f0a0a1c2a842d591f622744508af915e20b5457447c78e5a1f1c3e4c21915911f1e02987b9011a1f2c37d872d001e1bac5118af115d62bd4579853305311ee6396800f0f8d1e165788aeb15e602dc57446fb8e5a206422b46e7a1962bf2239c6212311014e0298ad888bf2ffc29a8c4685ab47d414782d303421a5c93482d50df5079e7ad847710c906a6395856b10ca02f40d4405380a60e0c39641a9863e06a2029c02f0d8e117c36e885b08e61ee43c880530dd6115c0f386e7250e1f3c4d646e78dd61f22239cc430f721b9c22f872d001e0d8c3df8f1d11b2243c144803088bf310c23987b9005e188c37586c706c61aa40b2849508bd11ce62180530f721cb400787850d8e1b9c1b187bf11b2243c497800d051211ca3c2c6a118861b1c01783630f091a8639486a08faf28e41c48b408f73310c029802f0e5a1ee431184af0d8e1ae436e885b06c6202c354831f035a243a3e7c90713611f26017928702961f744d247b98e5a014c10886c7005e0d8c18f832103561e162b1891a80a7014c51f473f8a86226a029c72d0e7e1bac3638457005e09741b18c430f0a1aa40b2845f00a61ac222fc45f12451e16029805e8e7f115c39dc25f0e37044c283871984c21c3620985d48ae715d42b946fb83a63b4222bc45715ee115c56c463d85ca0922238c63d0af5115e85d8457005e1b7442d90bb0dd61ae4396802908e22bac5768af5093e16b442744718dd61ae43df83630b5a247448f849f109d119e09b904324ca02bc0d8847088af115c3e2802f0dba216c37d872d111e2bdc39687d30d521ae45798623063e2b842338aee8df7115c3e2802f0dba217442d86b90e5a0d8c49486fb111e310a37dc6eb0fa622ec2b0862321820f5c18f851f109a14dc80c89228d531d8445d45f9a29a2f322e8c8b123a915f635f91e08acb13f42b243ad8d8a0eb21d8c6cb076111962e8805e87c318a423241b581c206d21dcc72b07710dfe35c83e085db0dfc176451d8d7e3bfa0d3c6eb1b75068e35d81a681931bbc0d1405780ae1cfa032c0c900c9039635480e4829714cc0a5412b8dd604aa1b6c24f06d90bc629c82f08447088c1954409881218a43108b2c88af003c396440b9316073c5784375809a3ef2154c2a907220e244cb42a994660e2c4c0400f801e1b541c98457055213bc18f81ed04d6236c1e5838909fa2d22154c31d001e0e4c22b851d011a08b4014802f08360aa41c1876a85531f2c36386dd10b605c4266832f103a028441a83750552306a1e5ca3b07122d0a1c9c029063a23f418e929918b617e428e817108ae0c7c18e8211054200a4266800f065e00bc20d8acd1db2192c0d588430df60dd442d86dd0d8e3c74575856715d10dd612585cd0ac220d486090f70c16306c01d83cb03d608143bf87851dd63bbc1c9840b1df20dd41b98e111b9e38e411e857c8df700bc5e88ba70aca2e52352d17d1e3917e638c851d863e003c28f831d0b25115e22b802889630d8c5794457863a21e2014c00f005e00a418f81ed045a0c7425884ef1f8a09ae088910483cf0d8c0b2c8bb0722236206fc98b0722288a014c0df001e0e1436a8211063e00a404e8ff902c900a618e929918b609ac06f86d5001e084418e831f0d4a145c01790bb0dba216437986b900522e4422b851c805300bc18e90bb0dba216c2b08211065e092c5db8b9d21ee09dc5c581ab03ce00a222bc5ab08ad09ae007929904220c7418f86a5005e42ec2fc80b504d51a961c28ff90cff147c2c9c3630b1b2b841c5898a8a3f22ec1c5890e83232f445d3872f176d037e007802f01be0c7c116831d032212c637d90bb0dba216c3f684b10ed6187c1eb85d10a3e0e245a190ef1689147e51d90ef147912c685d86dd10b2216c0f686f30d7227442d583d700be12c41c48b4308ae2d12258c6b9147628f42588a2e88af127c39d422d948e0e245a740df801e0e1418f8495045a06442c680de83231b5427781650d4a3c7a0b2c1650716268427d88ba82cb243c27d8b4481bf003c18e831f092a08b494c80df0322316c85d85ab005e1ae436e885b10c2216440087430fee115c2b1851f164e059228fc6f915c624445ac887516bd115e37d86f9175220cc2a6851e84d709ac2b19126832300bc57b86c7174e2e542b18c4281bf003c1c2831f092a08b40fa831d005e0c8c32c84490322115c13585111ca210e406f44578a7e07d408886a500be1614211823d0cfe179a135cb41071626720c8c53f0df20e140178af717d61b1c36e88610e8609ac08886a50a3e164c0c8426b969e0e2c4d5422d863e0c7494c826b1f8a02d41d7800f005e1b7442c8e6108ae1c341168ba90ac62e5a116c6f90e36158c116471b8df22eb44838aea88af00bc1d78457162e158c6218b2c8e1b1c34454426b84d6)) (q (ReplayFast.packedGroup 6 0x233e484890512063c6c48648c79f5e3c723a5cc5f1aaa2da21f1c3e30c5618bc4b641b183621d2a461c0471aa222ea0acc1591b5e051469441598292056468648bd863e0c8410881c30dc20a7c37f82c8917334a40a98dde916b0ef40f0800d0f2e354445e88c1118e230c45c90ab116d22c6007921b1153003c00688e5123225bc4bb86bb1aa92286351828490eb20a41108874913b018c9328ee5048602ec057841d105521e63cb90971ab2386a43acdb102823782438c87102a6050468648719b3e051468a4867863e17540aa876e90c71aec8d948439e9e22ea41ec96f1886240a180c6350602185241ac34911f520ce05d80af062d1d863b089ae90630ef40f0800d1bc649ac49585f91e36249a416c577212e38f2415c317256d20a66d981411bc519964bb88c512aa257448c896f12721994472481da4220a32406c95512ce251c4b789731272007c4bc47858f721aec3c28853104240ec6408cb90a9e3282404c67914e91ee637686ef16e51e1642990a50f7220848288cb0833718b431488e1146229745348a6d033625fa3b8c7710f0920064718983146a297c538819b14d51dbe3f085d48c171bb43778b6e88a3416c30583d708a10d3e41d887b20620d3c65f855919091d8e3288cb48bdf10542ef42d987b60b620cac1950bde17cc66442218442027a002c29700090dee656837b18cd0d3e6398ea083b31d8c1a7876f1e362032061c1d9118a15144ae8947018624621bdc9e306f62e1a3fac8551cc20d8c3898b3c8c0b142c38c41c183821812123c6c9048d1f862208fc28d0f193434347df88620a0a3eec0710cee20f23edc97318b213fc65c4447888e25e2241c37f0dd2120c8ad8f1b10f632c495d89d8890727744b98c5919420e4424147cf9942424462c47bd8f7a18b4315862914a11ef63de8a770c6630723dec62f0c622952154c2a919a9088611080a30bd231a43de40a38146328c2a78c8284431f2c2f482208f97028c65d47c793c2318c6548b8312f2066c66143ab8c5a18c466841679862059c1d5854f19191ed6221849c81a3034435c8b750f6a027c441925710e11ee665c8b7d14f60e24852443f887e112a3dbca8319be2e0c6618b3b18c642ac67247ab88ee41ba3cbc8d5116a235c46f88dd03e2239a3c2c62d0c6225b23b8c62d0c62275c6578b7918a2066c64d474d90de1d323aac2c3059618ec0a3421d865608742ea445d94ee32bc5978cd318a2332c8558b7883b311740ec899a8553276464e8b7b10ce2cc2052cce3055245a40524061809a01823a5c323026111ee0b789d2889711ec011844a8e77276464e8b7b0ee2314a398cdeb028236da396c04d07a217522a2c95512ba157c4bd44618a8a118226cc677047a185422180c0800b001430b434989b20d241a28dae89b336ac70644d389a61362387c7c51e8102964ef8c5f16fe030c652404f9f7a0d02026c04d009e0d0204fc0a5013d1bee61a812116311b9e92f8e2b2251189e14481a68a4f2d9c1448a5c89ef0a24530409f98ee33142af809e814b31bc052809e86f70e2c1bd421fa1d2087c1bac375068111ce2f485a9019d117e3aa8c3e88af2e2c27d891a8813248427d8bae85a30b445c6853113390e5e1cb899e879b1b0c3628bb481cb03947a04393971e0f6c5d0435d8d8a13dc7a042ff905a140c2808ba0812b1e5c4f7408d811a025417f432d85e61c82117c6b9045e3d02186c8311e810bb622f85390a66304a16ac85b10ba15840d140538a76014a168c53d0a5e268a143c5d11e8109767a08a8d0d7220ec0a58539171d06a67b182ed0e41014e29689a2806f2c9c1e6402f83f600c2014c7db1481003e5c8802911f600a4007850115d6003c28184fb005200bc576840915e100be007850309f600a40178aed15e22bcc358888d1f721eac1eb8ae90dce10345774029806e0d8c01481a9001e236448e882d11760594313853b0daa003c78f872d063e240424a87dc806f00a400784ef0daa3c7c39680530c1e006c38c402980521cb4447805280530d8c0d4800f09de00bc492825d050e00a4358888d252642641eb892f2182206c1ae87b711d61c3c135832c80530a1c0d4836311b2003c277872d00a609ac01488bb124e00dc15284951e390a1e0d4836311b21bac00784ef005e1ae449184f7123e3ee448d8535166e23ac135816510a620e418f88ce83531cb40d4838300a506a600781a906c60a1c416872d0daa1ae445d8f1f123a249429d862300a60e4c24a831f0fbe3c743ee890f0c9a4aac4974287850e1cb400784ef0f6640ca143c3630e5a003c49184f7123e1cec02941a98daa003c277872d04d63c7c029825f021a1c62007c1a911f606a4007836b13e506a6007805281f745ac07d408d8c8202c418681470589014e1b08e14801f014c0078af680630b4416b400f80a600bc0468031035228a4143872d001e086437580df05aa2bd480b86c310123d020d4c08d035200c42488053005e1cb400782d4881314fc96342d58d72262c06f8ae915ea48c442d90c4850f014c018808d0dd61cb40078a2315e6262c06f8af5053214c45774031805e014c3dc872d001e115c01a821105aa191457a8af923021884326803110c20a1c3a190b305890b5602987b90e5a003c017840915ea2be48c088610e864a9a0d4c08d00a600bc0d4872d001e) (ReplayFast.packedGroup 6 0x378470d828905b51606072821701a23ef2275c1e10aee425c6f0884b24d513a60f0859087230c7c1c843ad8d761ba4431883b044221ec750884b0d9613a21c8c39101962b440728219042207ec0f080d1077a0c8c372811d026a13bc1d6857710e90eb60f68a4d078618c44db83ac89d31b2458f43ad80ba0f0c6fe84e90b52218c2f481f08723032c56880e503c21b9419e8323026a340413a842b0bc5032e18f80ca85870e444d7416b8f2a21420adc3db1755032e0ad80d101ca085c065800d077a1c642c0415b81a203941088219042e032c0ad883d0e4605aa0bac92d0f2a0b0a0b5c51702d6175420984ec82d70ef4006874d03da15344db87970c62471c1d6887b060a25ea0add19302e9032e39180e5042207b41de80cb043203441bf821703c21d743c082750e9e20a43ee840b013a205c00e87db02d61b24214848d09d6020c0ad47dd877a078406880e504220864391875d042e10cc3c0c8710e9f464c3c0833d015e024c1ba47238196039410c82110416034439187931bee0a5c737906301761f74141472381ca08440f683bd042e08640f080d10e4611e44398063013a09d4205834915d6262c5118aed078613a43a7472381ca034428b841b0e46106c0728211077a032c0f0833d1a02177c8c98661091a003c0238c7106e9032e18f80ca8f1b10a427540ab8a0202ac97385030f1a3c6c62640ef839e2f52065c0e5043207ec077883d01961a56418869512e617a44bc46958be6220a0bac79303c20cf4433817481970344077800d077a032c439858081971a5406880e501de032c28b469581ca085c34a84788f27003c00e88a88197106c10b821103c20c8c19e8f3d0bc6177c11e827910ce3d1c0ba406d9c72378c69680cb00da1d1c775842d225e38c234ac0d10a2e106c07780e5042e08440f091930f020cf42f185df1cde321c3b7817481df039410881ed077a0864068837f042e078407782750d2a10cc23c875d10521d3420588db0f26111e1d5801d0fb605ac592844688170d242058dde8ebb31c438e85010eb91e9e2f987ac8ebb07b402e8a4d078631c425f871d0c6214ec39dc0ff01c51a560728275042207b41de8217043207ec068843308f221cc04e83490f4e2be457d84d99f5e2bca077c0e5042e078407784d88b3f02ec41984e689b3018c23cc0f50e3204d2077c0e5042207b41de8217043207ec0f080d109de0cf46808323232604c4057809301de0dd66a8876081df0f0c63889b7118d03960688341063e0c841ba804f008a01bc26c8129050a0a0418183090492039456886e1117a1bfc23c82c901de167a2c8c6bb0bf233ca274c1e10dd21bbc9358bbd09d22b9a2c6cbbd019a2eb20f8cbb903e21ba43778b8483e303345d440efa4ca03bc2bb884081cb0c7c1de80e5001a07c421a841b0b03027441641f1801a187c1de84ef0a2e106c2ef864b107a22ec2c08919121625ec4b381f112b9039607c81e101ca10d4031841b24c9039630f837f050a0bdc18f84ef0a2e106c2ef864b136e2dd40728c7106f61f1c39d86290d2a09cc42286cd0b1a20ea072c3bd01ca316c2c0c59303c221442c840e596ea01741e1871d0b0203942c9c5f31e3903962c980e48eb718ac3148c1e8e9b0784374926b19e91cee2fc873a8d4720ec426887b0fde456c3e745818c523c7226cc06f0c3e0c7c1de81e1050a0a0417282490982499426c80630dca003404e8e031c5a377c71f85b70bf11366037828505020b9428b811d0f45130620d80090bbd0b0e43b892e81c7134407240d181c6082c26580e301a20b0a25fc3c3101e31c2068c31f01a10eb6497922710dd0346071821101a210cc2838323026a078468087b3222203dc0ba40d18866141c93284bf01c6144c068848d0432084435182831cde0eb481786350d3a185a1d6c3bd03c2003c4588c7110e1034606880e305870cf414fc7b3098d03463d980e304220c7c0f683bd0a0e0c8c09a833d0a2613bc0f08219099244443ae85290f7a03dc0ba8d01085609d42f18875078631c446885f301a105d61de800d1185038e19080e31d8605d411284cb0f66038c0ba831f0dca3a6c1a081130e3249941618ec31fb601c419084c301de15dc382884123820b2439b83030eb60a7c20887b507a90b0e0f08ec3077a018c3d9800d0a3e0f8c4669097105a1d3449641758642132c18f80e31d361b941a081130e3205d43d992651d86130c07785770e0221041588d030dc50ac62bb8b7503c20ef400789c5116231c40b3882919f238bc70285b7055105d63d981751d8601c418f81130e3249940f0809b0dca0ef426180ef0aee1c1442083ad1cde40fc158887909861c142bb832110ea08f439b85ef09b21222158c7bd03da29341e18c7105860ac42f98748875b15dc0f083bd04fa0c5c8d682e90bc2003c4588c7110e90b0e0068c7111a213ec1b18503163905d60f08ec30226026c18f83bd06421cdc38c889d01de15dc84b800d1b9237846b481751175038e1a085110a26141c26084bf24ca038c161830b0c8212348e042c38c3e0784277831f077a1ccc8ba85810c76003c638921b075a21c44148fdb085622847a2908b0585228600785e311a90eb64b3895512f60eb415b40e3868212fc21988a1050a038c46948d597ce37cc5ef48d385020a14172831691a32dd463882d111fd))) (q (q (ReplayFast.packedGroup 6 0xae6958d69005636c40a28d2a8167094405f8004809302c40598688802f01241088321002e0c2c974866d247d005e00b80490422016421781258f560a12024c049085e032c00580e587aa183a024c0cb002e01241de800b04d610d4026800905060bcc2738351001e09846388467013a05644164049802e0124217805880db0ba418b40498016032c21a804908ee00243be849d09120a1483080e10c361c1419e819680b311dc0da4017877a002c32580cb049613bc30780250046005c150821104be19bc07c83d50a2e0f5c2d384310ada0a040e18285238608ac17b873304f218ec303812522ea0ae40c2818900da01640728afb069a047c1a5887107c625e4139897a81cb164c258830480b30164043cd2d02a6378a036c3c318e21c7425e87f10e861a9200bc00b002e10c41ea401781961f4c28b83bd0016005c0368023004a15b410c83d50602003c8a98c71182e021c45484ed1ae221c2043c33d010d01b600b802309de0ef400580cb06a2003c5c08c710fa6305c1ea838307ae10c41bf88a901ca03d4036833d04d2098c043c1b1026217fc09d406d9816192c1a080f9097a075c3f8822d0fae2f2441c857e802f002c00b83d5086201b4179879e80db1a243d284e6802f008c00580cb0b9a1f4c28b838323a60f5411e83d7086209e41778705002e0cf42ad85fd09da06ec79840178f7a032c3e98517099a008c27783bd04960d0414280f9106639fc098801710e201b43668305059a305c0eb8946802f003434584d28017062c372818b0016097c10880cb0c1e009400b847d077a143c93285770dc21bfc16482c5010e061c0c183030d05062e00580cb0c1e009400b92e904be084423e836f0e66049431d8abd0d010496164818b22e9019635d852680ab0e8c5de400b8196183c012818d07a2017c00d847d077a092c005826108ce1b941c1809d204a00240da868d093215dc2248667024a19841248199069209f419e8055097e43246d7813d1b19015672980551c9a35bc7148e2308d601920dac49d00e210d20c6c6130539002e065860f0036002c88c8433204a06d40048285067a0632366c7af0ed617cc496468b8786164c638400b8196183c1e8805f003611f481280090d1613b428b8433023a1b84142849d067a0384005468b836204ec19e8433050917960f18d5c87472bb41d18b44869b2fd4366834d0bc918f6632916518c1115637484548147028c3e545e590fa1c422d9c6ed179510461e9841104a1168e314862f185501666e58de31a5a01646b5459ba57e0b122ccc41504a10b067ed82c089b3152c8ba44a38c5218bc5cb40f5801e31c407a4075909a46ac26c4033801e458403a8c7117020ef41978dff0b6600cc15581eb01ca225c51582050d9a1dfc73884a30e690e5e02e853b0e39014e029839689d72e0400786bb01fa31c44268855103e3984275906719c6319c0be92b9185d16566fe84bf0b522dd44314591864215b22c6cc2318421b4458545278d7a33dc2938c4e8b033a54477456d850a18f4140434f98e60d3a275c00f17cd136662f8c270ee6321223cc1670aee386c8b08c731d5d03d607a8ccc83d33ebc5f18d7883b342ac66640f596f6355453c40e58e962982068c4c5098e1c1439682ee81970c7c065851501a2039412f929b092a09fc1bf848b03d2147c1f181d9059a2464485897b01ea23120ecc48b001e18ec0ec8f1f07c6147c8e6892f05d60c162c9883c83d3032c068851501ca084412f804f00de0ef41828c7103d249940ac85a110e107a6285826102b2106c77280bb03d20a02182c0cb01a21454072821104be013c245806f04fe1254007863b03b24994182859500c5105e2d1859b22e90c16065851501ca003c16dc63b0b31076628582610836105c73c825081eb1a2c4ae40e58196125406580d101ca07ec10c80f503b207c60f8880b128e14ec46241f183da24b478f892b1f5e20f20ecc00d03f6142c439816582ca25e44b9913f12dd05964678f1d107a1efc78d892e81eb03d406580d11016122c0e640f581ca08640b280f501a207ec0ec81ed077a07c40ac82751e3e0ef41a482db15f507c606880cb01ca05940fd821903b207c41bf81ed09de0c1416d827508560b3441d887b07220b9432585e508f2456c64089dd019a316223ccc8918c603344f04391991a319c06689e281eb03d409a430581ca07ec10c816501a2032c10b81d9077a16843c042e598e6359a16dc36309b23c72137c65117cd07c610c826e83b307b402e8a4d078631c43188f1f032a1bc429d8d270b1906567d781f082cb03440728219042e07ec1de80cb0a1611e4439816502b201c40ca848b03b1077e007868101fa39040a48db4832b142c439837f03da09bc1de850b02b22dd441d887b05b615342b6830503be20a40bec19502f90b6e285878c84df122c3de416586fe07b402e8a4d078631c46fe84bf0c621b0c81d882106c6202c4298aeb0d6609ba07bc977123225e4472903d12f50396068804f00de032c142828110660b942cb40cb863e0e440658ad101ca085c10c821101a2160408e80f7136e0864108879104160a741de800d09d21d340b2883b10f600341de82db09d623e207bc3bd001a13a43a6816503c2219c4d980470f7a03dc41d8d51125e21ec46088b7227222fa16dc00d077a07842bb90970f2e) (ReplayFast.packedGroup 6 0x5f2072c0e5125a3c7c4b08c710f7a2dd41bf80f9077a2fc40b8817d03121a8a0b8ce3f0b4220a20b7c06d221e09f2072cf1f1bf603920b4c18f12b2033c0b5885b20522ef43f692cd17590126024806d10560bcc13d4155867a084404bc32309c6219c04b80d280570c7c015415387122d4a09dc977123225bc4bd82fd11c9027e3de809f0be612c2067c6dd02a6216a015c0cb0c1e1054015825f00360c8c00380cb0a86177c2f182f3019e321c8bd83d502de0f9406940cf8bc6177c179801b0646150c33a886703b616147f08097812e02bc0b7402b882a177c2f182f30912177c2f182f3067a032c088832300ca04d400385150cea44c40ed802b1e3e0ef4067800d014624b2067c3bd0e62033c09d8dae819f31c41e185f310bd00ae219802a813f2dd43d7845f0fe900ae03283230bc6032c088833d000e14542ef82f30cea076c8988135077a05c4142809f086a018c1e8800d092e00240b482a10b1e3eec15c802b0a8a3c7c051c3051c7d027e19e8285000e177c16d800880cb032c3078033800e006c3024007863e001a005c1411b71001e065860f0016032c003819910ae001c032811d006501961f484708067032c1de800b000e0664012829d036a17bc5c0800f0fa612640328187030600cc1eb83d1079e0f943c48c170356028c06781550b52027c42988210b7616fc2e78e351c32359430482ab14fd06ae5c083bd1c8e387c6b68e3b22c206ac0c585d31ace0ab452540338196002c0038199001e1f4c0da8025053a17bc24c83c70036092c24683bd00ca060c0c38b81182e025c0dd80a3019e05542d4809f10a620845cc83db222a385c2df8d6303f600ca0ddcb811c66387c610916103561b241ed87d71acd06d6065800b000e0664007811d18e1066624c801b0046009487e86350c2e0664108830b052217bc124827c8333025c14b91a70176135c2f2418b96fa055653d8cd719ba32e48558b34819f317c62c865718cd028e8568b86813f08b432b9163150d001e06783e50016033c87e80cb004a03841f681d700be07640dd800703321172003c00b019e43f45c080cb004a03841f68791077a017c0aa81d900ca075c0dd81b5031621543ff883b10f6003c07e8ad1000e109c372400780be062c1f6844f0aee027c71b8e431c5e386c96b85cf0b6e16c43ec83ad0fc6328c6418cbb000e396a04fc09f014619348ad8aae83770fb41de8e47037608842bb8e448377104c56881bb0d3d0766065805f0016033c87e802501c20fb43c881d71702003c6388dfd07861c742d486bb15a20154367849f03b206d40c58e7083b3032c02f871d0016033c87e800f18e2075c01280e107da2b4402a849f03ee37f436783c30d7616a43c88155046210140ec81fb049a16a42ec90350b7908c602f871d21fa003c63883ed15a2015424f8dfd0d9e0f0c35d85a902aa008c118824d8bd21eec3c88b81044215dc71286a71ce108c656880551caa393c00681351b72050426a8def1cae4344807418b831614cc12682b30ec614620ddc45b07a906ae62f84f716d106663438bda831718f462b8c5481c308440d540cf804a002c1de80cb01c2062c1e7805f0c3e06ec2098199001e033c118821104be15b40ec9265101a10ac0ef423181c206ec214859f0efa21a427340cf8196003c02f818b001631c438e805503ee033c10881d98ada10ac37240cf9bfa0154367805f0e3a127c1e18d5717020a7406785e90f1e1eec85440cf8e3a0f0c6ab8b8103b2033a0fbc4f5001907661768533072607da067cdfd00aa1b3c38e849f078616a406780f9068207ec37a88628377105407041b58f5e08b4326875e8333006c011802503310386012800b019603840da81d703b206ec108856d08621b920ddc1b503ae10bc0dd41d9804600942d387d3001e006c1de8c7101fa391c0ec82110ada10c438c809d1c81076660b8d570f6e061c2f4875f09d5075e00585ee836b06d41ea41bb8efa1e8c27341b581c247b20d8ce471c72381c8fb8e0e81c3006c01180250016032c07081998c2a1874382863b052e02c405d80970bc9033e3de83c30e3a37f402a85a9099e033c2f487ae819f133c06787d681c30f4422180e1086a037424e40e1801617bc01280e1042210cc2b6418d8eb6168c66840e18196002c2f780e083131dac2f4875e81cb1ef45ba879501c9054e3f683c30e3a09dc8488b8c81cb063c4ac8f4110b61dac1e582770fad03862218023004a0dc43be849d000a02bc070847a8017032c005818b02a6183c1e780e5031206620a9c0cb0c1e032c005818b004a0f3c81c805f031a06c408e80251ec64ba45c0800f079e0ef43258c71182e302c20984150c3e059c1bf81870aee11e472181531c5e21ec2d8921107b6163442741b186020844185827c831b002c0c68199882a1a020cbc2190461063600580cb031611fc0c6863b0b31063600580252072006c01180cb08fe105420880490b4a1c1404b827d067a138a0c5c3d30c1d062631f869d1121061e5bd8cd5166229e462981d91961061642981d7210e208425941838dee31b407a415397020f2c41d887b175a253438b40e59fae005e30781550fc1002e00b80e50196224c00540e581ca032a09dc1411bbd005e005848d002d04c6638834c802f032c30784410b021a02005c0170196002c072842d0dc9)) (q (ReplayFast.packedGroup 6 0xe6c02a87930046047c19181350836178c2ef822b0c9604c457d405987360e54190805880cb015400387030dc20014238839b073a0e541c2833f037e01643c9806503ca12341bf8b81001e060c00e818701f22e641588f8509de1db45d54065801e31c40f083bd050a21c4260926480b319846fb91a70ea1015600387030dc200141ca83bd07360e741c29267110a01540078b8118e21254274805903060fc490d883b17ea21ec63981671d5d016600387090992001c381839507360014442805524ce1b841ce833f091a499415840558cc237dc021ce6f0bc100160028007072a0ef40218515085e016402a800f0d0203f46388d2f00ca0cfc496814f1b210196190842f0ad901560328059000e0014021839b072a1c1c23780a3041601542eb80b2814705ac02cc007000a010c217839b0672016202ac48b1f1d010e00387030dc2001c1ca83bd07360e741c2804300ca01540078681187a03f46388cfb009101560328043000e0e541de839b073a0e14237816f0312028c0b581fb02ca1d340f080ab00aa1d0445c40ab86fe236c0558446814711bc03280430355027e218856c812712fc638800d24320f0c16a836312b2140c5784043800e1c1c4178065000e0e74021800f003a0e541cd87b7187a0ef400283d701261d341c2837f10d620ec5fa87f310f60d3c20d8261001e007427780a5175643e48184043800e0ce4003800500ca11bc383839507360bbc1fa83d100860a0473781250c2d024e1cd839d072a0e1402e871d072e31c400692df01fe12f400787f10fde11bc41083c30cd2164c0d140658f66001600292c5000d008e011814d028235ca011cd7d027a367a002c0070e0e15ec1ca83bd07360e743848385000a008c032800f0d021e4407e8c7119f6122c04981cd09d603d2049c00f18e20ef428891371112077c3324065800e0ce40b58023800e0ce400383950736008c002832303f201940378acf0ba901960078c71077a3fc41408285047a20cc73f8317027221c407b4023800e0ce401140559b1a04f43b08daf232605da011c00707361c1c2bd8005073a008c24587bd00e201bc384833b09920dfc1ca83bd070a05f4302864b16ea01542198065018624c405182e504a9019678f87bd16ea01541de8e3f0f7a2dd402a837f00ca0734172839080cb0ebc04f405580ba1c7402a800d1e3e0332011c0070e121c1c002833b099215ec1cd839d072a3fc402c80d703f60e14032802303f60ef40b481f0804704d409b8023017a122c22240659e3e05c202cc281050a08f44198596800b001c383857b072a0ef41cd839d0e120e1402c8005001e1a043c880fd18e233ec024913709920e540078c71077a0e6c1ce810b026a07846da8de524d60504639813a8093003c6388b81003a00ac41d818b10f6419c0ca400580b2001c383857b072a0e6c1ce8709031213240d880050e8205bc0b581e1077a07ec13a80491fb201940cd81570292367a032c1e100c901260f08d5101261d844214005800e0e541ce87070af6016402481fb03620784002806303371a5441e40938ec24bb2002d193000e0e741c2839507361c1c2bd80590e120624264804903f606d41de874d03c2085c105837f000a02c40498d51136e066c41d887b1351066e3b8819b100106d61e18669072e16520d8c0070e0e15ec3848059031213240d5c433000e0e541ce839b02de13bc1c2804903f605940d88c5b0f4e06aa0d8c7c706f606dc0cd8482835726dc62d81e91f5e1dc44004049800e0e6c1ca87070091063e02e871d0cd20e5c25f80e318e105f60be86171cde09f20b7c75d0019016600387070af60e6c1ce83950e120e140c48059001e2e043c88c7109921edc1bf801d032a0d3c20d8261000e0e743848189072a0e6c02c84c90e0e15ec0b782170866063a0cac00f17e9063e0078c71077a07843c98f7902d2464c6a889ae82df001c384818900b213240b7806f0856175428b8abd087e0f520b7c007072a01640c481f9070a1c1c2bd8709073613241bf87911702003c1ce801d107621ec63883bd050a130423c4059800e1c1c1cd816f067201620bcc179117505c602e83c30cd20e5c6388195001901660b8806f0baa219c20a80590bdd05be0038339000e06241cd8709099210cc0b741898676001a0bed1ad062d05c61428435106646b4434416f850a130428b4049864200148d68049057609ea0b5c00707360e543838321000a02c48d6816f057609f20a2d19306e903de65380f681af035c830861a81972e043e680f480cb102c41a402b98be0f2c6338c5920f62982003c007092a0c7c01540338e6205240ab8da48017002c6f7402b8196183c0128065028a097c14e800f000e145463883bd00561a0407e8d91004600cc07b8135027a36d20a2c065001e001c28a8c71077a00ac0199265125a003c07e868103be10cc0a2416984d2098a0a2cdb5028a34ba032c0cb0c1e001c2a1801b02aa0192072c36315d10196003851500c9033e2d087a080cb0e0c06580070056183c245866f068203e41918065026a0ef4072863b0822033c638892d1e3e2fc40b4816b04de05f20b5cc71077a2fc40b4817d18e61c4c43d87ed0f9e17a45ef41699c7e105c41440cf8c760f1c1de824b1e3e05a432586171cba033c3ca81b0819f063c25f80ce82d33c7c0b484bf02d6) (ReplayFast.packedGroup 6 0xe6c145805b8422022404882d70aa20c0c149805b09c211041f28fd680b7152402d9112809b37ac6988db71ade04fc062403980520c74007863b000a0e6c108831f01720cac96480390cc6066201cc029063a0014007863b0736084405c832b01b2097c08692c90cde03e401c808508261c642778607005a0bdc32d857503821c94325804d01c900b6014831d001e084413e8e5d0059039678e80e50d26211442387ed10ba1b7435784b911e90216014831d000a003c31d839b01724b2436a8211065619bc19080390f8a02742b680710f6a185430d864b1cba09f417b804d1e3a039404240b9805203ac1858029063a084412f80b907360c8407480ee81cb039478e40e98052032e12f831d0e3502e607a8029063a003c31d821104be03ac18482f706420c7c01c856d03e6489c07b874901721ed430a864b22fa1aa407480ca81ef013478e80e70cfe039447f40f580520c74007863b07360014240821104be0c84077c04f007e15b2072c3e30c560392075c029063a003c31d839b04220b2c160802c81b3110c33c861481af18ec2cd861b0c2e006c3cc40b38e563f1c285880901b100e6014831d2426003a014c31d007200a2055c63704460f44177405f847e37d2014c31d00520014007831f0aa900a618e802880a716f44108861079a1b72024c3cd1e81010e33b85e080530c7c00280290e56003c0618043073a150c05287d300921ef4059804d01ce37ec1864043800a003c01480c30d7207b405180430db2014c073888d0d5210242f8853110aa017c1b18c43123e16a4739405f95da13ec47d4053801e00a402180a3000a030c02681ed0d72039c0298f1d1f8a23c47ad4043814600140078029018601340f68043111a1aa4073870f0a621e72021c029000a003c06180e7014601340f68053061a1c3c2a0889a8053003c18f80430156005c3de8029016e0bfc026805f061a17dc3b386c7218a097442d40b7800a19cc05b860f0bce00941e9861d1d4a0572055c00f063e001405580c38ce6178405bc6731cde139430b81af184902ae18f80430156039c02680a3016e4b9c36c86d50d7226dc0f6884d103e113c46d80c302962f4c5e78bbf0942071a061cb9f114622945d290f5207642a401d81fd095502de05181ed009a26dc06b40ab8daa0c7c0f680430f7a26cc05580b70db603ac97388db018603bc5e98bcf0726118a077c6b90dfa1f04426881f09fa2e7c5d28ba902c240ec1be82a3204d030e35c8b47089a2d345a882d9168502de4d9804d061902ae37686ef0d56182c5b18b7716b602dc5b6405f8dde1aac5bb8b431682158c5a5404d91321eb2021c00f063e010c1ce85470cde017c02681548087003c18f80050156010c055831f03da489c0518fb90f2a039c38784ef1d8502ae18f80c3110a02aa074c173108902ae05584ef0f7a07b400786b91e3a486406586ef10a6208462d85f107c20f5c26384c30486167438282ee81571ef40f68f1d0f2a486405586ef01af3d0436186c715e902ae5a38b4d01562d02061c00f063e001412b87bd063e07b435c80e909de1d2405c80c30d52486406580d70dfa0f5c3ba840908ae03bc07c84c681df0584064817f02ae01fc46c40e98f7a07b43ca921911fe039e37686ef168d035e90c80cb0dde118c36f8bce81972d24281890e81871bb4377891509f62daa021c673008502ce395800f070a1ebc0f6876b079602942a187d70ace012627780e91f8900a602480290ed60f2c2b287d681571bb418a40a58c720a2a051c0a30c5a18c45ee40a3949218a45214099a3fe195c8ec887a8127424425e83db1819021e1618a4a80d724b407789ae80cb2fb41528a4a80bb0f6c8c2812280b32f9c5cc83db22ed015629c92088087010c82540498f5e17cc3b5402d8c764af2015c3ab150618a453c400782a6292a002c0050f921234002800707360e7401690b5031201541ca80491f1e00ac28a8a1d1d6e078409a84311a02164410585d7060205b445a402b800a1254024802d1f1e10bc003839d005a0154002839507360e142c8820b0bae0c04015404980aa001492280070e120624736839d092a01240f0802d073642d41ca83bd098a13bc032909702e9012601683d700aa001c1cd839d072a0e146388049007311bc007402d800a123408e8059000a11c40c48055000e0e6c1ce8395070a01ac0168495077a01740f080390f2a24b40f08065828a008a01cce3f1b1e35ac6f1815102f100b6003839d072a0e6c1c2805503120014238805900d6092c24a832f0866145c26683bd00ba078403284ef005a1e5401c406b808e4bbc04c4039810607841de803910e224b201cc3bd0e9a07841bf91931aa20aa45d583db137d00b60f083bd1c62363c6f18d2d010e00e4016806b02ea372c3a381a11fb21d940738db280bb017438e8c71001a140407f818e80cb358c6c58ddd029a05e202cc1890f06001a024c669012500ae007816f06fe00740c18bf5005601240c5865701490156002849500aa001c38186e1000a0e6c1ce8395070a01941eb8059001e2e0400e80a303f608641bf8793030e060c0658cbf18be13fc0c240a3800e0e741ca83bd000a062402c800f0e061b84638805500ca07841cd87070b8a1e4c011919307ea42d41ba4065800e0e740f08395077a1c0c370800500ca01640078c7108e2)))) (q (q (q (ReplayFast.packedGroup 6 0x76019801d091a006a00ec02b0736006c323828b003a032c190825f04220c74077401180222d4a00ec25f01f20c841cd8211063a006c014926503c22fc40338bdf0c52013400e804f0a2e027401f80630f72147c4aa84cf128d0136014831d17e22f7c932808500360a84227824b065e12bc39b83c716a60134496838b0ec1013690e87b90c52013442986fd10d620843e0880700b20f8401d83df0faa1e1c10281eb06fa26bc0b08bc880cf0e6c80b821e8023007400889ae809b1ee4026405993ba32046508f4b19710136429882117e2124c5ef403d8f7221343f78bab242212ea015c31d005500de29880c880570134014801b007200f401b837f005607b402c892d17aa13fc5d54059803a1ee443587f3135e24b45d583a9179100de2858036809b00f47dc801a807b00f4014803917be292c0f687b9243a471c3fc8088807b122c00d40398c86006a01bc541122d007e4d7892d01fe2eaa00dc31f00663a6400d803704be084433780ed063a007c014929901ee03e40488038806f3a6418e803d0052086401b80f7009a206400d404d807a08640fd80370052007c05c80071816006c5ef86bb0fa6305c04e804c807b00dc00f801b073a0d040868321007a183c38c8413013e112c1ea403d8052006c3378c17003e02e404e838317be2bec5f38b99177603ac5d54037863a006c1ce92c9003e00a401e8219042e192402c8111006e1a647ad4037981600da02cc543073a034c1918658807b006c3958543073a0d0408681070642039432c803d00b209f4107815f0e41016600f801b073a4b241c18648803f00cc02c831d04223a6400d866f003e00a489880f680b33a6402c403d8e1600f40c94059863a016400d8067003e00a407b40678156065a02cc01b0222151c033401f8066006c2a1839d003e1cac964863b00ce03c439e810d0c22033a00fc033003e03b42aa401f88de01d402c80291d32007a03ac0330036150c1ce92c90c76019c07c8637033e0164082403d807a0afc13d4067873a0d0410b809680b31f4c00dc31f003600ce18e8004803700cc190805900361ca40d492e880373a640148033063a006c02c80910196019c07b4059806618ec18e839b0422035c72e82910036097c38d805900ea00a4190827f03e609ec18480b301ed01d6286872709b10166108913080670c7402c80750a96006c01983552566112439480830416085c0728719042e1ca419c85d50e1620143ef8307061e1a6c2b9871e81071644190832300de009c38c809f100901d624a803280b30c7402c871b0035016603a801a80673a6401980590052486c032801b063a08642c885c7064610c42128ea880eb141c14f4033863a01640f6802900ea26cc2378e99006501d600d850700ea044c386824280eb141c736870901a1016600d81e7063a006c7e38f5b05ea1cac03d80af0165013603a815b1731007e5f88bdf17ce2e645dd8bd5003e2eaa019c7b900b1006e18e804d0036020c74c802901ee019c01940838106013400d8e99022600a4043821107360c8404680a901d1020e00d8e9904be00a4043404d9d3200a4476804d0036020c07c808704220e6c0278045025200e2041c0290036097c043404d911e0134033c39b043d013600d80338052496c043402d8432491c1a0401b80360cf4191802d022e0114026833b025200ca026c01b067a00b42aa8033a262042a00dc25f005a03f4190825f009a00b401483410e0e185c00d809b01b100b674c8067067a0cec898802d0c7612041128029063a0c8c09a808503c21ee45f8818d018a020c27780331259020e4d78b9916a601ac5ea838b209d00b6033802901f20c8419e91310059019e014832104be07b42aa804d00ce020c08f81fb06720344277927924862f7c5f880c500d61e1208fc3410e0e1c241778617099219e4866406780ce180a085c0f9020b00a474c8038805b020c94e84cb0059036674c80d881fb3a64023802901b10246395809081ef1ee460b8bdf125a2bec5f38b9917562f245ea83db0b521b4425084ff062101661bf805917e1036606c892c81eb1af407a8946806f1ee45258afb17ce2e645d58b53006e2f245f686d10d7a19aa07ac6bd1882317c37d8c03087233c2076c30b0c824ba40768127028d03ae36885a9093e1da2074c979127225cc4aa895d12ce25dc252854f05c1039612482350659021e0438a4b135e2e645dd8b5305a22f242928bec807300e45f840d9949626bc5cc87b1175500b60f0921b010e00b2062cbdf017f17a45f340a997da2e645dd806b17aa02a45e440bb8ae20eea05cc6ef0dd62dfa032cbf117be01945f3409190ca3f1c2b580bd1f4500465e48bab00222f52016c02d149502264968afb17762f241d38bd4810b078435d8c7d0bf225bc1198b3080cf0fbc0cb404d852e3a9405d80bf0cf6013202ccbdf00b22eaa026c3770e4900e65ef8f1f17ce2e642398baa805b26bc5cc806b00cd006e00d80190cf619e414b84450c3500a636a802905420c74108839b000a003c31d802d0b8a19cc17182bd04be00e4227828b21fa041410e85d503e6023c0f08acd0a2e02749328063009a47a4492403980520c740078005005a146c12b402d80520844190825f00720c74007863b010a00b42b6803f03e61dbc7de844107d60ae4230408580520c74007863b000a) (ReplayFast.packedGroup 6 0x1b5484480311cb21d1436a9089065201da018c09f08321b540188f670aca4bac246809f1ece14cc05b86d50a2e33f41e682cf015618a40f0843d02323d046f5817b1b3100c605b86d5211200c4185848d0eee106405b90c510b615842d486d521124bac317911500a60f5c0fd8285002a10cc8694031813e1ddc20c90c510c21d0c42d85610daa422435d82cf0c5241440fd80bb006211a421e804d0a6e06b40328f8c8177016400a40b7a46e027a05ac23b0dad02ce09e8474815b13cc2e540978b5e18a4203402f8c5213f4862885b10c215843a1802f2075023600284190daa025c2a18f670eee4bac44d853907b616a485091cb011a1404192912a812f001420c86d5012d02ae36a83cd1ece0b3c3bb8fc50ac618a436e85a900a64bac43081fb0e8600c2054c8eb0d8616a429d838f045e118a053c0fb071e038a052c4190766023a04bcf6725d6159404f4059873e001420c86d509460b3c3bb92eb0b521b0c04f809709de141c36e805310b621840fd87e50e860164234804c812f0144045c32701210146045821300de0fe4087805081230424869408fa28e039c4314089973e14ac5d040858ace021203dc6ef070e20ea032c2950286023c3f085b4802b003c00a8065000a280c1b5892480cb003c00a88ac80af198c7ad401581120c7400a8a53228d005600a8057000a299202bd009002b01ec90c8014806f2a7c1ae8a9a802b022418e807b013e005491b8015012e022200ac6d50112422420c807b013e1d143bb85a90d8615947b3824b087a18bc1a186b901420244281888b110e2484376846d0dfa41e44318065104e1f041eb83dd07b2080c0ff9137064a23648548709121e12b4112816123e600dc1be801500ae0b3c0e481d12602194c2ed40a181263d0204fd1b1153d02464758503153d01ee168807b0122022436a803321421cac44686d5211218bc20c86b9012e1024376874510761ddc24a8845059e019c026809b892e007a04bc6d5211218bc20c87450092024e3768e82803f0ee400f871f0e4215bc3a9407b8daa00cc0448f67087a1b54844862f08321ae404285010e8a23ac03d87768123022418e82d1012218bc044841905d613bc29f8329064e13cc41b40918daa422404491cd011b1ba431786b908320bac7e28f6700221adc3bb4089a2de1b540028e74810f080c52d407b8b520044081807a810b0f6c01e4083840617041eb9207014d01f63398f5a80f71acc02e40758de21342036c6eb0c49019e31592a680cb17ac28e406389ea0332016c02d1f49016e36582b680b318ec34b828f05ee192c165807d05be10dc30a404f95924a2c11f92710502036c036404da3222a92007c5c707d20fec2e5800e807b1ae401e885b0dba1aac545403d8fda00f2022c045143e18cc55940458c5618b450d403d896e20ea01cc2e7063100ce36a8006801f44c40074007863a001a016c005044d00ae8b78a588053197c87b401f8cf619e4060401d83f60bc2003c00514b2293c003401b800a0c84122401789521f42008c3db0159001e8518005863e007c18e8005002e006c014802d01f2001c94c83210fce00ac0088013003a183c02681b3083a03846ab84ef08960f541eb8bed17be2eac0498bc91732114c3f8401d805a001c008802b002e00143f383210736084400d827f009e07cc02281c30836177c3aa929f0cfa0c2405a849c8023005c002801b1f8e15ac7cf8f3c800f00b407c80290f72001400d8017000e007416e802b0026004405b860f187a06cc277838306fe21ac3f98bab21222f22008c01d005200ac00b801b000a0b7401680f914961f1c316838306fe004200ec0050036005c0148ee71eb63f1c061864b07420e0c61e801c805b00ac01480330026097c0168017003600140038a4b17be2d4c20d80c317da0a24050812a8067097c002801b002e3b9c7ad8fc70e5601ec4198323038210742ee85b904f900ae00d8885002d006e00d801f8dc21c9c019401b80660c7401e8029003e183c026801b000e4a6405a802a803700a401c80170cba2fc401e801f0c1e01345f68621073a2eac35e80130f72006c426885301f2207c41c834103f608645ef84150bde192c228404d802e19cc2f7401f805200e401e8bab0d7a005c32e8bf10f7201640268bed0c42007c00d404d8052016401c803d17561af400b865d17e21ee42378bdf018618a412f80f9003500f618e8039002e19743e98029007200f444787b9243a2fb45f8862100b22f7c35d88550ffe2d4c4d78bbb17aa3d2c5e4403d802e19cc061839b057a0c8c2f7829a80730c742458017000a00a401c82112532013401e866f005700ac5ef4059935e0e2c5a9404d8e5619cc954850906ce0a4405d403d802e00e494c88ed0052001412f839b04221cac0fa804f17be011401f81c30eaa196c2b88509005500e600b8005092a07d401480070186302c2248039073a4b2432482190b8e11941a086e707ae258407c80f5007900e60148017000a030c043402b81722bec5cc8bbb17922fb478f8bab0da6148200ec00714962f7c5a981a517d9005e18e80171d32001200bc31f002d006e009809d10d620743fe8b19128e30d462583a71881005e019802b0036005c05a8029002e006c00e86a1005600e45d58bc90a5a019200bc01d073a006c0528017073a016a015c01b055e)) (q (ReplayFast.packedGroup 6 0x115200fc009092a002400f86b107ae001444690a10a0a00545f8803117ce009c2d483e1103639844128c5d21c6153416340318d6e007e1928009092a00540048035000a2f9c5f880271792007c5f6864d011e10341eb9018803f00540048031006a010c1dc872b003e02c42cb4043800a42845dd8be70d9e2f242af849521421aec5f886290ca2115201ac031002a2eec01a8523002a00241d281f50772122c0028bc9094a2fb45a986bb25d6010c3ac843c80872f2421c8b530b9215e45254035806200540028bbb001200d45f684950c46428436586bb17e2193c1fe8454806b00540028bbb21421b2c11f803116a61bbc35d805f17e22f24314884d0abe12948d487fb08aa0e84325835709b6179a018c009000a00545e4852f25d60fc480c4021847e13741ab8ec9004100261928008803b29cc02e92ea802f1aec314802c80130054002803117da012c0218b530dde005c5d58013001200d4338840f256617b4060848d00e24bac00e8284806b188c35d883b108a214c5f38bf1004e0a94326806714964bac01a85fa8063010c00a800516a6005c009800917aa06743778bab17ce2fc40138bc9006213fc49640319756128431485a90061012e00a8009002e02745dd8b531756004c24f800517ce1bbc2d4805525d612345f880270c5200c60188aa8808700540048017000a004c021848d002a0014004801700262eac5a98be721421b2437785a917aa1aec975862f07b621545e484a122a215f4892404397ce428436486bb17e218a4328887d08a9005e1928017009602140258015000a00245f380430d7642847dc92eb00c62fb4032c06d1791018e002804b1f724bac3178507002e00540048be721421b240218bd50d7618d45e4855308aa192c06384d706160c1c3718619025e0202025c017091a0054002804b002e2eec0218bd50d764bac317819d17da02e442a87ff21362f22025c005002e010c025862f091a4baa025c005214200545ea8bbb0ab20b3435d892d09f23cda00bc325002e00540028009004e2fc431486bb00962aa45a98be70dde16a423186fd10c60f5c3ba833514ce10f40358ebd1791012e00a800501122f5200bc325002a0014004802717e218a42578bd504961aec021892d115e22cc5548bbb16a62f9c27c913d00f61bbc2d484630e862044431801704060b4c8fa8697051e074c0e5855724a1010e00a9240804f02fc5f84009864e3964013823f00de0a0c14085e104260022013c329004d00ee01d8a2107122a5201dc38d070e28da01bc7570701005e2f485a90d9e18a4431803b03fe071c2538016805b1b3c328802c8067127c738403190c60cd4146402fa3422a62016c55908a9008611f8042802b00cc01784190b5e00b401b804b00c60084808848b0c623d9c36a843d23aa16bc00a92eb03f63e1c023807f07b633ac7444021a526426408a8021045200c2031c6d5087a14f429d8053a5d63ee47b3404b8daa00dc21e802f23aa00b420c90110c62012c0298f671e3e029c4758a9b01fe01d40314053805e404431891d508321aec0298e830dda21343d4881f0106024a029c02f202218c48ea8419010e2a6c36280a0806f00b401784190daa1aec2a190110c62014c0328f67009600dc27785010e7a23ac850838d04061ba44268e890f5212d419b4037809601947b38053005e4044318802d08321b5401b8a190766428436080aa80cb0194029c02f2022106436a804b01163c7c029408b809600b404884ef20320fe4045409391d613ec54d4091805e404420c8053810e23ac54d91bb10b61ab4029404b80963d9c2968e82809700b436a901907e24bac2978e82806f1b54175873f214100b601784190daa027c01b809123aa10f429b90110c6200b47b382ff014e1cec475402d805e027c2d7809309de3ee400a802d07f2012c2634093805e404431886d5087a14dc8ea841914b607ec0184091813e00bc0488f6705fe14cc046802f202218c436a90890832296c0fd87450eee024c14c409180ca00da046c3251431021e318838d010d022629a8fb925d5019653383e707f2172a01bc02f064a286405b809f0832404431880e71d0614ac52d8203006d0166900808880a32b5c552402f806600ba018cfb9002900be36a908900621adc017848b0eee01447b3802f0daa422424a82cf0c5200c436185a908324bac04685390ac610f400a850103f6029485086e90151014601780310d624a4c032402f80621b5484486b7013e106436a877700a23d9c2b284fd0a664bac24682cf005e1b5421e8419218a216c7b3862902e6029c029c325152101463bb809f00621b5484485071f72014c02c80510616024411b8f1880a71b540188fb925d614d431785070d8616a401a908904960a8420c843d002a07ec1048213207604b440d8823104215842a68e610fd2205443088450dba140c02982cf0c820c2c04290a10dd202648788863009a192c8009146810b19c40ee40538a6a21b434b828f0b16194c32a81c9110e3c02018c6d50062106424a82cf00a63d9c7e2808f0c5214e4042405380a600c429f86d52112396428880ac80a70f3401886d50832014c7b38fc50157158c047c48b25d5014e3bb805300621b54844901900a201961f385ca80a700c436a84950b5210f424592eb002a14f40fd82cf0c521064192808e8063) (ReplayFast.packedGroup 6 0x10e009801f0a2a23dc965878b15762eac5f68be72142122c975853900c900b60168495002500b600f802d041a013a016c0130a2a00b45d58be714962fc455d88f700861cac24592eb0a72026c02e4001a5d6292c21e811914e60002021c0130a2a2eec5f38a4b17e218b40168bab157623dc021402d803e4b2c009401f8026002428a8bde800301fc000874101aa011c14240138026007c84440138026027c016820700a100b60098419003e0114028805f22161e2c19285d116e21ae41678777005a0134361883b0c9a052c422828f00a5017e022806700a10116028910b003e0144022853500c60162022c01f002601441e6841900be011403580690832145c67e808d1e8101ae02283cd07ee02dc1a98ac1050d017e02880130832007c035806900be145c67e406b88320fdc02f8353064a2dc2033c0130a5214cc9638f66808b01141f983530059017e1b491952022247c1c6862d06b9015e36e88610e8611a2028c0130077002445640138026007c5ea40138026081c02840138026007c554401380ae007c35f804b0f161adc192801f007630f45f88a4b17ce2fb45a9864d0b5a0a240d38529258e004a02bc01f15520144885801f00a223dc35f8bf114962f9c316805f00ba14d402b4063a4c24baa02fc35307ae0fdc04e8bab22a22f2202ec62d17da0c9432685ad0c4e2d4a02bd2eb24c2004a02ac21b047e474c2e54051803e012e0048bde806b1564019c587206e317200fce990012007c01983c8805f00bc4fd401f8066007a016c3b524b1007e08e8009113e028c00f8ad100122f8408e8011176600c442492330d960e8475086bf1541007e5688009023a2f745f08bcd0146227c603801f10062ecc0168bd880671b8437f877a803f1af435f8ab880130c7400f80092111009e299849f0d961564013401f8a2a007a017ca9906ca247200fc31d003e002400a401f803e1b92014c3651235007e00f85330012144c4fd8a9906ca183200fc31d180e00242d7811d002a10ec00f8a9900523a6400e40298d761b9456884ef1536127c365855911d60084013c027029a0504857872e804f127c2c48eb5102604f415a40218dd246e40a684ce803f007c74c83650012047400a85af087600743728ad109de247c19285590dd21aec8958f36803f002408e85af087627ec3708727003a1ba456889fd119647741928094803b283483b8aaa802f249c1b28aa2802b280454f83651245002e2a98a108013005400280090016047400b400b8012001400a800b002f005c1928b52802f0e1c554400b8a2a0024010800b064a3a64002912b112a451c1c2919d004e0e847648029154a00bc01a86e10e02301c568801d003e3ae40dc823903c6005a017c3850bd2456c43f86e10dfe1a3a014c005070e0ccc5a48c0715a200bc76e8b44804f00148ce889500621a040138aa5006a01442f48c0715a2391c017804b00520dcc54840278662009c4644031847e1b941ab8329246a178426f8c870265002e1928e9900620e840028009112a008402a8033000a00248ce83a12256225401a85e90ca23c6c0fd80b507823c2405e81bd1f52002a02ac005001246741988f1b119200ce35b801080633a640188005001222540198035233a301c568802f004e012e0028895233a00d432886c90bd216a437c80150d76091c379836d0f862a6a01ac005154500ce00483311d320e1c5aa8027119200c611f86e500220d5c26f9234804f1be42f4903b0ca21584422869080430024002808c803b08fc002832920a6046c1404017802e053415340179aee05046c0400980122b440048e990012145400b8009023a00142d78c070dca13bc02c802107fe0072010ca810d76025c010886b0fe6009c0198bd3177e2ec45d0864f006100ce43587f3107621ec019848f0c9e42941c0814d175e41c45ce403390761fe45f98bb908062f1c36584a50d6a46e2013caa5174e04040c84021975a2aac5f78bbd0dd6477200fc0f3000a180419490b91635007635d891d125224bc48f86eb0b561b2c019401780123a640048ad10012145400e84af0012047400286bb00221b94277801f004216a40138629006a1ba436480171762016401940178ca21b2431486bb0a66005c22a8553175d00d627780270c522f5c2998bbd155616cc8ee402797e61b245e9853317722a9c24f855921261fac3f687f7102247c2010c6bb17d22f3c374853317ca18a442687ef176a44ec551401f924e24ac00f89230ca21b2431486bb0a66252c22a401f8c5216a435d896912ae14cc36780330dda257a00ec0090a2a002408e80110dca144c5d28bad00b22ea45ce80171741004608e823f0dca178c19483251cb210ac39c828100ee20cc01040098012125400a8005003e00240088035003a3f1c1db8f5b004e121c34240278d6e004200ecbab00fa015c5f380270b522f24250852d11361cfc2a0801c806b002400a801f1756004424a8005214200545f886290dd21adc5f386c91792128429690a88023004424a800880230054002803517ce009c00f8bab00122f2429686ed0d7600440474043a14219440214035803e002401a879b002a00145f68bf10c522eec5d586bb2142193c021cbc900631b2c0184035802a00145f880350a46428201ac01517761b2c11f8629003e2eac35d85e10c962f24018c55f0a5a))) (q (q (ReplayFast.packedGroup 5 0x18a4010851315d500ae0038e99006d009e01a80310002001c74c802b006e009c1f6926104462bac54484ff007a2bb42ac86cb227600fc3f6814120e900de0008afc804f00dc0158001004e1af435f8aeb08ca2a2201bc00115d1009e00380350062000401b814102ae009c01c80011512001c2ac86cb007e1084575403f961a44ea013c001006200dc0ab802b006a4a6c2328a2315d618cc01e8aed0043009c010403d95a2001a01bc0370077001c000803995a22bb201bc007006a00c400084f90ab21b2c2c4881110261fb43fd842115d602cc847402b800e10847ce80071d3200d4018800115d22bac4c58afd0d7a03fc0e786e900564a6c544929906b100ae4c580df0056288a01ac52b00022bba019c00115e500c600088fa805b14540034015800200b2003c007002900be18f83bc805b0d64475402b8c660602014ce5b24a60ec2011c8ab0071007e12d82711a41007600e8001005500760e2800102ae053406e8eed007e008c6c6850f026e04d40578f88802f17d43278e46802b000473a401389e21564299849f070239ac43d88810fda205417d908e8023236417c892a801f27cc09089fc80030c7400040099d32001a000c001001e007a000c00f21122b4400080090c8a003c8448015005a004c2e186e507ae3a64277801d080200bc21185330021004e00780152112047420f802d0012005c74c86e5003a13bc2ac855d110220548fa802924c200bc29980348023177c32580368013003c00483c8801f0004008800f00760046000929900122f7c56880110002004c007c215001d004e01d801180224a64000401180220474025401180024a64008851500120f12008c001253200241e280090dc2301c393880300121b545e68bb300262f745f0855900b600cc1d0801117b1004e27784f90dca25ba008c0110061000600980430ef2000480880130086002445686d52112126c167862d0832011c965910b09163d9c9758539064a0de401e804907ae0d4c5b840438026125400086d521120024456804f00861ddc80890a108321ae400982cf0ca20114975850b25961e2c7b3804d0d0214e47418e5500da14041c688ea809f004c24a800120221b5402792eb0c66428420c8013001222b402390bd10b2398484482cf2596442c7b387770a723174175838d20bd013e0098491000200244568013008e1b5485086c121121064167910b07e60d4c3bb80570099011e9658fc4808b122c00940018002007c009402d93fa2a6c1b2891e805327e40148a96803f14548444017802e2812000c01f005a0004021c055009d000601680130a2a010c1dc888d1f8e0edc242873f0001) (ReplayFast.packedGroup 4 0x3e6c6924019806a005412580011e86006401285d4803f00841af8029001223aa00ac021002a0d14127825b006e092c00f826d02c6381c1739120803f00841af802911d600240ea8021002a0d14129825b003e3a5c713401580420d7c01488eb00120054010835f00020c7c1de800d1c1d005600a800700420d7c01488eb1d32099c01b802104960004011831f04da0ef406d831304020e6c41f8340804701041258072802b092c0118015003e00841af802911d6000418f800c804700841b080290002008c01c8aa88047347c01b824b00023a640114039801200ba01bc11d000d00d6014800311d500a61258036802b0024001801480272a7c0048a128007001c08e802700420d6c0038aa700722b4474c803515362aac009864b0c9e19445528aa30006177c21b8a9d080a00a2009c02700420d6c0038e9915562b4454d80390026430c54c403980420d6c003803915a22a6a01cc02106b6001c01c8e99155500e6013802106b6160c55685590072129454e403b92560d7c57c403989f2229a01bc00106b100d627780338dca001a018c00513f9007e00f8d2d04b2383a015c513000d009e01680011852009c0168a9e804f00b44918005004200b41cc4021805a00045788027006600ec003811d000e1b94015803109f21aec01a800115f2)) (q (ReplayFast.packedGroup 3 0x4e002832f0a9e157c0094017802e1c5200fc91f001a00c4001401b801a0c6a00cc0190006248200cc005001a27fa00bc34715a5005600a800312390056002800d13f5004674c8006801b00440068006802300d400a824b00020c84120400d8002005401a80110036092c902801f005e0c7c01b802106be0bcc01d892f001a116403086e10dfe185c2e18929002e2492008c03507361c0c383824b00020054902801f005e0c7c01b802106c2004412082f30c2e1b845f88bf518e22d4c525903d17d9004601a839b002a07bc1258001002a481401a801f005e0c7c00c803700420d7c00688d9002237e470982651abe) (q (ReplayFast.packedGroup 2 0xcc2778021003e005424f80050ab201e2002c7f71cc2156400b40018002001c5688009005e004c006800511960034002800f003600b4002800b003a367c7a883bf0ad20782005c01b005a0034004815910e243448078db10016006200dc0010012001418f801a80270c8c09a400b80120014009800b141d) (ReplayFast.packedGroup 0 0x40018033005600b402c8027006600ac01e8011125e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29237 : (runProg 6 (evenMask 217) (s29237,get4 s29237 0) p29237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h89 h96 h100 h104 h109 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s29237 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z879,(R (R Z5120 u32 32) u96 96),Z879,Z879⟩,⟨Z1758,Z5714,Z1758,Z1758⟩,⟨Z2719,Z7532,Z2719,Z2719⟩⟩,⟨⟨Z268,Z3885,Z268,Z268⟩,⟨(R (R Z1020 u92 92) u116 116),Z5309,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u71 Z2023 71),Z5809,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2872⟩,⟨⟨Z456,(R Z4806 u76 76),Z456,Z456⟩,⟨(R Z1207 u32 32),(R Z5456 u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2258,Z6731,Z2258,Z2258⟩,(R u126 Z3202 126)⟩,⟨⟨Z678,Z4933,Z678,Z678⟩,⟨Z1487,Z5583,Z1487,Z1487⟩,⟨(R Z2453 u109 109),Z7079,(R Z2453 u109 109),(R Z2453 u109 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,Z5206,Z909,Z909⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5745,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u62 Z2774 62),(R Z7665 u116 116),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4319 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,(R (R Z5346 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u57 Z2089 57),(R Z5830 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u104 Z2914 104)⟩,⟨⟨Z503,(R (R (R (R Z4830 u32 32) u76 76) u96 96) u109 109),Z503,Z503⟩,⟨(R u121 (R u89 Z1270 89) 121),Z5479,(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,⟨Z2318,Z6809,Z2318,Z2318⟩,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z714 7),(R (R Z4982 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1553,(R (R Z5610 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u104 Z2498 104),Z7198,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z964,(R (R Z5240 u32 32) u96 96),Z964,Z964⟩,⟨Z1903,(R Z5766 u109 109),Z1903,Z1903⟩,⟨(R u126 Z2813 126),Z7793,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4744 u76 76),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1119,Z5386,Z1119,Z1119⟩,⟨Z2177,Z5849,Z2177,Z2177⟩,(R u57 Z3019 57)⟩,⟨⟨(R u28 Z552 28),(R Z4863 u76 76),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R Z5510 u32 32) u96 96),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R u126 Z2388 126),Z6892,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3326⟩,⟨⟨(R u71 Z751 71),Z5011,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1603 u96 96),(R (R (R Z5626 u32 32) u96 96) u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2586,Z7328,Z2586,Z2586⟩,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3862,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,Z5275,Z982,Z982⟩,⟨Z1975,Z5785,Z1975,Z1975⟩,Z2852⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4778 u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1149 7),(R (R Z5418 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2233,Z5870,Z2233,Z2233⟩,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨Z609,(R Z4883 u76 76),Z609,Z609⟩,⟨(R u28 Z1403 28),Z5542,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2415,Z6988,Z2415,Z2415⟩,Z3390⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5054,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R Z1735 u36 36),(R (R Z5642 u32 32) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2661 u113 113) u116 116) u123 123),Z7458,(R (R (R Z2661 u113 113) u116 116) u123 123),(R (R (R Z2661 u113 113) u116 116) u123 123)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z891,(R (R Z5124 u32 32) u96 96),Z891,Z891⟩,⟨(R Z1788 u36 36),(R Z5725 u109 109),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2735,(R Z7586 u116 116),Z2735,Z2735⟩⟩,⟨⟨Z289,(R (R (R Z3998 u32 32) u76 76) u96 96),Z289,Z289⟩,⟨Z1032,(R (R Z5314 u32 32) u96 96),Z1032,Z1032⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5814,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,Z2876⟩,⟨⟨Z473,(R Z4810 u76 76),Z473,Z473⟩,⟨Z1220,Z5461,Z1220,Z1220⟩,⟨Z2271,Z6748,Z2271,Z2271⟩,(R u126 Z3209 126)⟩,⟨⟨Z691,(R Z4944 u109 109),Z691,Z691⟩,⟨(R u62 Z1509 62),(R (R Z5598 u32 32) u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2477 u64 64),Z7124,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3498⟩⟩,⟨⟨⟨Z35,Z3789,Z35,Z35⟩,⟨Z915,Z5219,Z915,Z915⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5749,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u62 Z2783 62),(R Z7728 u116 116),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4451 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1081,(R (R Z5350 u32 32) u96 96),Z1081,Z1081⟩,⟨(R u57 Z2099 57),(R Z5835 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z2933 57)⟩,⟨⟨Z518,(R (R (R Z4834 u32 32) u76 76) u96 96),Z518,Z518⟩,⟨(R u121 (R u89 Z1277 89) 121),Z5490,(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,⟨Z2348,Z6852,Z2348,Z2348⟩,(R u126 Z3292 126)⟩,⟨⟨(R u7 Z722 7),(R (R Z4986 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1574 u32 32),(R (R Z5614 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2509 57),Z7206,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,(R (R Z5244 u32 32) u96 96),Z969,Z969⟩,⟨(R (R Z1921 u69 69) u109 109),Z5771,(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨Z2821,(R Z7806 u116 116),Z2821,Z2821⟩⟩,⟨⟨(R u7 Z337 7),(R Z4753 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1127,(R Z5393 u109 109),Z1127,Z1127⟩,⟨(R (R Z2187 u105 105) u122 122),Z5856,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u28 Z556 28),(R Z4867 u76 76),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1349 28),(R (R Z5514 u32 32) u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2394 126),Z6897,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3352⟩,⟨⟨Z762,Z5016,Z762,Z762⟩,⟨(R u1 Z1663 1),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2611 u113 113) u122 122),Z7367,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3610⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3873,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z986,(R Z5286 u109 109),Z986,Z986⟩,⟨(R u7 Z1993 7),(R Z5790 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2856⟩,⟨⟨(R u1 Z392 1),(R Z4785 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R (R Z5432 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2239 u105 105) u123 123),Z6043,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z4888 u76 76),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u28 Z1410 28),Z5549,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2432,Z7006,Z2432,Z2432⟩,Z3427⟩,⟨⟨(R u1 Z814 1),Z5067,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1741 100),(R (R Z5646 u32 32) u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2667,Z7475,Z2667,Z2667⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z901,Z5164,Z901,Z901⟩,⟨(R u100 Z1792 100),Z5733,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2744,(R Z7616 u116 116),Z2744,Z2744⟩⟩,⟨⟨Z293,Z4058,Z293,Z293⟩,⟨Z1053,(R (R Z5327 u32 32) u96 96),Z1053,Z1053⟩,⟨(R u104 Z2070 104),(R Z5818 u109 109),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R (R Z2899 u40 40) u64 64)⟩,⟨⟨Z485,(R Z4815 u76 76),Z485,Z485⟩,⟨(R Z1229 u96 96),(R Z5465 u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u100 Z2279 100),(R Z6762 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R Z3232 u64 64)⟩,⟨⟨Z701,Z4959,Z701,Z701⟩,⟨(R u62 Z1520 62),(R (R Z5602 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u104 Z2485 104),Z7144,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,Z5229,Z941,Z941⟩,⟨(R u100 Z1859 100),(R Z5753 u109 109),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u62 Z2790 62),(R Z7774 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4462 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1088,Z5369,Z1088,Z1088⟩,⟨Z2138,Z5841,Z2138,Z2138⟩,(R u57 Z2942 57)⟩,⟨⟨(R Z540 u76 76),(R (R Z4851 u76 76) u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u28 Z1299 28),Z5497,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u62 Z2358 62),(R Z6879 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z736 71),(R (R Z4990 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1591,(R (R Z5618 u32 32) u96 96),Z1591,Z1591⟩,⟨Z2563,Z7262,Z2563,Z2563⟩,Z3583⟩⟩,⟨⟨⟨Z87,Z3837,Z87,Z87⟩,⟨Z974,Z5262,Z974,Z974⟩,⟨Z1934,Z5776,Z1934,Z1934⟩,⟨Z2830,(R Z7838 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z361 71),(R Z4762 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),Z5400,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2196,Z5860,Z2196,Z2196⟩,(R u57 Z3033 57)⟩,⟨⟨(R u28 Z562 28),(R Z4871 u76 76),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u89 Z1378 89),(R (R Z5518 u32 32) u96 96),(R u89 Z1378 89),(R u89 Z1378 89)⟩,⟨Z2403,Z6923,Z2403,Z2403⟩,Z3359⟩,⟨⟨Z773,Z5040,Z773,Z773⟩,⟨(R u65 Z1692 65),(R (R Z5634 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,Z7384,Z2620,Z2620⟩,Z3632⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3877,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u28 Z990 28),Z5295,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5794 u109 109),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z2860⟩,⟨⟨(R u89 (R u65 Z421 65) 89),(R (R Z4791 u76 76) u109 109),(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,⟨(R u71 Z1172 71),(R (R Z5436 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2243,Z6209,Z2243,Z2243⟩,(R u62 Z3182 62)⟩,⟨⟨Z652,(R Z4895 u76 76),Z652,Z652⟩,⟨Z1447,(R Z5562 u109 109),Z1447,Z1447⟩,⟨Z2437,Z7038,Z2437,Z2437⟩,Z3454⟩,⟨⟨(R u65 Z843 65),Z5088,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1749 100),(R (R Z5650 u32 32) u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2675,Z7490,Z2675,Z2675⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,(R (R Z5195 u32 32) u96 96),Z905,Z905⟩,⟨(R u100 Z1797 100),Z5737,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2769 u125 125),Z7653,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4262 u32 32) u96 96),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1072 u69 69),(R (R Z5342 u32 32) u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5822 u109 109),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R u104 Z2907 104)⟩,⟨⟨(R Z489 u76 76),(R Z4824 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1233 u96 96),Z5471,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2304,(R Z6791 u116 116),Z2304,Z2304⟩,Z3245⟩,⟨⟨Z705,Z4976,Z705,Z705⟩,⟨(R u126 Z1536 126),(R (R Z5606 u32 32) u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u104 Z2491 104),(R Z7168 u116 116),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3806,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z947,(R (R Z5236 u32 32) u96 96),Z947,Z947⟩,⟨Z1879,(R Z5761 u109 109),Z1879,Z1879⟩,⟨(R u126 Z2806 126),(R Z7780 u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4737 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,Z5376,Z1105,Z1105⟩,⟨Z2159,Z5845,Z2159,Z2159⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z545,(R Z4857 u76 76),Z545,Z545⟩,⟨(R u89 Z1319 89),Z5503,(R u89 Z1319 89),(R u89 Z1319 89)⟩,⟨(R u62 Z2365 62),Z6887,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3319⟩,⟨⟨(R u71 Z745 71),Z5006,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1598,(R (R Z5622 u32 32) u96 96),Z1598,Z1598⟩,⟨Z2579,(R Z7292 u116 116),Z2579,Z2579⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3858,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z978 28),Z5267,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u104 Z1951 104),Z5781,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2847⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4771 u32 32) u76 76) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1143 7),Z5413,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2212,Z5866,Z2212,Z2212⟩,(R u28 Z3081 28)⟩,⟨⟨(R u28 Z566 28),(R (R Z4876 u76 76) u109 109),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1396 28),Z5533,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2407,Z6950,Z2407,Z2407⟩,Z3384⟩,⟨⟨(R Z783 u32 32),Z5045,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1718,(R (R Z5638 u32 32) u96 96),Z1718,Z1718⟩,⟨Z2634,Z7430,Z2634,Z2634⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1008,Z5301,Z1008,Z1008⟩,⟨(R u71 Z2016 71),Z5800,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2865⟩,⟨⟨Z440,(R Z4799 u76 76),Z440,Z440⟩,⟨Z1195,(R (R Z5440 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2249,Z6589,Z2249,Z2249⟩,(R u62 Z3192 62)⟩,⟨⟨Z663,(R Z4901 u76 76),Z663,Z663⟩,⟨(R Z1469 u25 25),Z5574,(R Z1469 u25 25),(R Z1469 u25 25)⟩,⟨(R Z2449 u109 109),Z7059,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3471⟩,⟨⟨(R u89 (R u65 Z854 65) 89),(R (R Z5116 u32 32) u96 96),(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,⟨(R u100 Z1753 100),Z5710,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2684,Z7513,Z2684,Z2684⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,(R (R Z5121 u32 32) u96 96),Z882,Z882⟩,⟨Z1763,Z5715,Z1763,Z1763⟩,⟨Z2726,Z7535,Z2726,Z2726⟩⟩,⟨⟨Z270,(R Z3974 u76 76),Z270,Z270⟩,⟨(R (R Z1021 u92 92) u116 116),Z5310,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z5810,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,Z2873⟩,⟨⟨Z459,(R Z4807 u76 76),Z459,Z459⟩,⟨Z1209,Z5457,Z1209,Z1209⟩,⟨Z2261,Z6733,Z2261,Z2261⟩,(R u126 Z3203 126)⟩,⟨⟨Z683,Z4934,Z683,Z683⟩,⟨(R Z1497 u125 125),Z5584,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2454,Z7091,Z2454,Z2454⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3782,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z910,(R (R Z5209 u32 32) u96 96),Z910,Z910⟩,⟨(R u100 Z1846 100),Z5746,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u62 Z2777 62),(R Z7683 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4429 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1077,(R (R Z5347 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u57 Z2093 57),(R Z5831 u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u104 Z2920 104)⟩,⟨⟨Z514,(R (R (R Z4831 u32 32) u76 76) u96 96),Z514,Z514⟩,⟨(R u121 (R u89 Z1271 89) 121),Z5480,(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,⟨Z2319,(R Z6816 u116 116),Z2319,Z2319⟩,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4983 u32 32) u96 96) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1566,(R (R Z5611 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2499,Z7199,Z2499,Z2499⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z966,(R (R Z5241 u32 32) u96 96),Z966,Z966⟩,⟨Z1909,(R Z5767 u109 109),Z1909,Z1909⟩,⟨(R u126 Z2815 126),(R Z7794 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z334,(R Z4747 u76 76),Z334,Z334⟩,⟨Z1123,Z5388,Z1123,Z1123⟩,⟨(R (R Z2183 u105 105) u122 122),Z5850,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,(R u57 Z3020 57)⟩,⟨⟨Z553,(R Z4864 u76 76),Z553,Z553⟩,⟨Z1341,(R (R Z5511 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u126 Z2390 126),Z6893,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3335⟩,⟨⟨Z754,(R Z5013 u109 109),Z754,Z754⟩,⟨(R Z1604 u96 96),(R (R (R Z5627 u32 32) u96 96) u109 109),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R (R Z2607 u113 113) u116 116) u122 122),Z7339,(R (R (R Z2607 u113 113) u116 116) u122 122),(R (R (R Z2607 u113 113) u116 116) u122 122)⟩,Z3602⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,⟨Z983,(R Z5277 u109 109),Z983,Z983⟩,⟨Z1977,Z5786,Z1977,Z1977⟩,Z2853⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4781 u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1158 71),Z5420,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2236 u105 105) u123 123),Z5871,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,(R (R (R Z3120 u92 92) u122 122) u123 123)⟩,⟨⟨Z620,(R Z4884 u76 76),Z620,Z620⟩,⟨(R u28 Z1404 28),(R Z5543 u109 109),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2417,Z7001,Z2417,Z2417⟩,Z3413⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5056,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1736 u36 36),(R (R Z5643 u32 32) u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R Z2663 u113 113) u116 116) u123 123),(R Z7459 u116 116),(R (R (R Z2663 u113 113) u116 116) u123 123),(R (R (R Z2663 u113 113) u116 116) u123 123)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z892,(R (R Z5125 u32 32) u96 96),Z892,Z892⟩,⟨(R Z1789 u36 36),(R Z5728 u109 109),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2740,Z7597,Z2740,Z2740⟩⟩,⟨⟨Z290,(R (R (R Z3999 u32 32) u76 76) u96 96),Z290,Z290⟩,⟨Z1044,Z5318,Z1044,Z1044⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5815,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,Z2877⟩,⟨⟨Z476,(R Z4811 u76 76),Z476,Z476⟩,⟨Z1221,Z5462,Z1221,Z1221⟩,⟨(R u100 Z2273 100),Z6749,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩,⟨⟨Z696,(R (R Z4953 u32 32) u96 96),Z696,Z696⟩,⟨(R u62 Z1510 62),(R (R Z5599 u32 32) u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2478 u40 40) u64 64),Z7137,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,Z5220,Z917,Z917⟩,⟨(R u100 Z1853 100),Z5750,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u62 Z2786 62),Z7769,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4453 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,(R (R Z5351 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u57 Z2100 57),(R Z5836 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2938 57)⟩,⟨⟨Z519,(R (R (R Z4835 u32 32) u76 76) u96 96),Z519,Z519⟩,⟨(R u121 (R u89 Z1279 89) 121),Z5494,(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,⟨(R u62 Z2351 62),Z6853,(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u7 Z723 7),(R (R Z4987 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1576 u32 32),(R (R Z5615 u32 32) u96 96),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u57 Z2512 57),Z7223,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z970,(R (R Z5245 u32 32) u96 96),Z970,Z970⟩,⟨(R (R Z1922 u69 69) u109 109),Z5772,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2825,(R Z7817 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4755 u32 32) u76 76) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1128,(R Z5395 u109 109),Z1128,Z1128⟩,⟨(R Z2188 u122 122),Z5857,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u57 Z3030 57)⟩,⟨⟨Z557,(R (R Z4868 u76 76) u109 109),Z557,Z557⟩,⟨(R u28 Z1351 28),(R (R Z5515 u32 32) u96 96),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R Z2396 u109 109),Z6898,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3353⟩,⟨⟨Z765,Z5018,Z765,Z765⟩,⟨(R u1 Z1666 1),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7368 u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3611⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3874,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u28 Z987 28),(R Z5289 u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1995 7),(R Z5791 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2857⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4786 u32 32) u76 76) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),(R (R Z5433 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2240 u123 123),Z6071,(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R Z4890 u76 76),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u28 Z1414 28),(R Z5551 u109 109),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2433,(R Z7007 u116 116),Z2433,Z2433⟩,Z3428⟩,⟨⟨(R u1 Z817 1),Z5068,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,(R (R Z5647 u32 32) u96 96),Z1743,Z1743⟩,⟨Z2668,(R Z7484 u116 116),Z2668,Z2668⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3760,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z902,Z5177,Z902,Z902⟩,⟨(R u100 Z1793 100),Z5734,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2761,Z7634,Z2761,Z2761⟩⟩,⟨⟨(R Z294 u69 69),Z4082,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1056,Z5330,Z1056,Z1056⟩,⟨(R u104 Z2071 104),(R Z5819 u109 109),(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R Z2900 u64 64)⟩,⟨⟨Z486,(R Z4816 u76 76),Z486,Z486⟩,⟨(R Z1230 u96 96),Z5466,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u100 Z2282 100),Z6775,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R Z3233 u64 64)⟩,⟨⟨Z702,(R (R Z4966 u32 32) u96 96),Z702,Z702⟩,⟨(R Z1521 u32 32),(R (R Z5603 u32 32) u96 96),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2487,Z7148,Z2487,Z2487⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3801,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z942,Z5231,Z942,Z942⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5754,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u62 Z2792 62),Z7775,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4463 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1098,Z5370,Z1098,Z1098⟩,⟨Z2145,Z5842,Z2145,Z2145⟩,(R u57 Z2943 57)⟩,⟨⟨(R Z541 u76 76),(R Z4853 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 Z1300 28),Z5500,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u62 Z2360 62),Z6884,(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R Z3315 u96 96)⟩,⟨⟨(R u71 Z739 71),Z5002,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1592,(R (R Z5619 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2564,(R Z7263 u116 116),Z2564,Z2564⟩,Z3585⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3839,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z975 28),Z5264,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1945 u40 40),Z5777,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2831,(R Z7849 u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z362 71),(R Z4765 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),Z5401,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2198,Z5861,Z2198,Z2198⟩,(R u57 Z3034 57)⟩,⟨⟨(R u28 Z563 28),(R Z4873 u76 76),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u89 Z1381 89),(R (R Z5519 u32 32) u96 96),(R u89 Z1381 89),(R u89 Z1381 89)⟩,⟨Z2404,Z6928,Z2404,Z2404⟩,Z3372⟩,⟨⟨Z776,Z5042,Z776,Z776⟩,⟨(R u65 Z1698 65),(R (R Z5635 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2621,Z7394,Z2621,Z2621⟩,Z3633⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3878,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z997,Z5296,Z997,Z997⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5796,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z2862⟩,⟨⟨(R u65 Z424 65),(R Z4792 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),(R (R Z5437 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2245,Z6313,Z2245,Z2245⟩,(R u62 Z3183 62)⟩,⟨⟨Z653,(R Z4896 u76 76),Z653,Z653⟩,⟨Z1449,(R Z5564 u109 109),Z1449,Z1449⟩,⟨Z2444,Z7044,Z2444,Z2444⟩,Z3456⟩,⟨⟨(R u89 (R u65 Z845 65) 89),(R (R Z5089 u32 32) u96 96),(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,⟨(R u100 Z1750 100),(R (R Z5651 u32 32) u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2677,Z7492,Z2677,Z2677⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z906,Z5197,Z906,Z906⟩,⟨(R u100 Z1799 100),Z5739,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2770 u113 113) u125 125),Z7657,(R (R Z2770 u113 113) u125 125),(R (R Z2770 u113 113) u125 125)⟩⟩,⟨⟨(R Z298 u69 69),Z4274,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1073 u69 69),(R (R Z5343 u32 32) u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u104 Z2076 104),(R Z5825 u109 109),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z2908⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4827 u32 32) u76 76) u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1234 u96 96),(R Z5473 u109 109),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2310,Z6793,Z2310,Z2310⟩,Z3246⟩,⟨⟨(R u7 Z707 7),Z4977,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1544 126),(R (R Z5607 u32 32) u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2493,Z7169,Z2493,Z2493⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z948,(R (R Z5237 u32 32) u96 96),Z948,Z948⟩,⟨Z1894,(R Z5762 u109 109),Z1894,Z1894⟩,⟨(R u126 Z2807 126),Z7781,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4738 u32 32) u76 76) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1110,Z5380,Z1110,Z1110⟩,⟨Z2161,Z5846,Z2161,Z2161⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z547,(R Z4859 u76 76),Z547,Z547⟩,⟨(R u89 Z1320 89),Z5506,(R u89 Z1320 89),(R u89 Z1320 89)⟩,⟨(R u62 Z2367 62),Z6888,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3321⟩,⟨⟨(R u71 Z746 71),Z5007,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1600 u96 96),(R (R Z5623 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2581,Z7298,Z2581,Z2581⟩,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3859,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z979 28),Z5270,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u104 Z1953 104),Z5782,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z2848⟩,⟨⟨(R u71 Z366 71),(R Z4774 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),Z5414,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2215,Z5867,Z2215,Z2215⟩,(R u28 Z3091 28)⟩,⟨⟨Z599,(R (R Z4879 u76 76) u109 109),Z599,Z599⟩,⟨(R u28 Z1397 28),(R Z5534 u109 109),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2409,Z6955,Z2409,Z2409⟩,Z3385⟩,⟨⟨Z788,Z5048,Z788,Z788⟩,⟨Z1729,(R (R Z5639 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2635,Z7440,Z2635,Z2635⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3882,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1017 u92 92),Z5305,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2018 71),Z5801,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2866⟩,⟨⟨Z441,(R (R (R Z4800 u32 32) u76 76) u96 96),Z441,Z441⟩,⟨Z1198,(R (R Z5441 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2252,Z6597,Z2252,Z2252⟩,(R u62 Z3193 62)⟩,⟨⟨Z664,(R Z4903 u76 76),Z664,Z664⟩,⟨(R Z1470 u25 25),Z5575,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R Z2450 u109 109),Z7064,(R Z2450 u109 109),(R Z2450 u109 109)⟩,Z3472⟩,⟨⟨Z864,(R (R Z5117 u32 32) u96 96),Z864,Z864⟩,⟨(R u100 Z1754 100),Z5711,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2689 u36 36),Z7518,(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z885,(R (R Z5122 u32 32) u96 96),Z885,Z885⟩,⟨Z1765,Z5716,Z1765,Z1765⟩,⟨Z2729,Z7536,Z2729,Z2729⟩⟩,⟨⟨Z272,(R Z3986 u76 76),Z272,Z272⟩,⟨(R (R Z1022 u92 92) u116 116),Z5311,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u104 Z2058 104),Z5812,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z2874⟩,⟨⟨Z461,(R Z4808 u76 76),Z461,Z461⟩,⟨Z1212,Z5459,Z1212,Z1212⟩,⟨Z2269,Z6739,Z2269,Z2269⟩,(R u126 Z3207 126)⟩,⟨⟨Z685,Z4935,Z685,Z685⟩,⟨Z1500,Z5585,Z1500,Z1500⟩,⟨Z2461,Z7103,Z2461,Z2461⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z911,Z5216,Z911,Z911⟩,⟨(R u100 Z1848 100),Z5747,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u62 Z2780 62),Z7686,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4431 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1078,(R (R Z5348 u32 32) u96 96),Z1078,Z1078⟩,⟨(R u57 Z2095 57),(R Z5833 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u104 Z2924 104)⟩,⟨⟨Z515,(R (R (R Z4832 u32 32) u76 76) u96 96),Z515,Z515⟩,⟨(R u121 (R u89 Z1274 89) 121),(R Z5481 u109 109),(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,⟨Z2320,Z6830,Z2320,Z2320⟩,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z719 7),(R (R Z4984 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1568,(R (R Z5612 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u104 Z2500 104),(R Z7200 u116 116),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z967,(R (R Z5242 u32 32) u96 96),Z967,Z967⟩,⟨(R (R Z1919 u69 69) u109 109),Z5769,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u126 Z2816 126),Z7795,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4749 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1124,Z5389,Z1124,Z1124⟩,⟨(R (R Z2185 u105 105) u122 122),Z5851,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u28 Z554 28),(R Z4865 u76 76),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1346 28),(R (R Z5512 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u126 Z2391 126),Z6894,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3337⟩,⟨⟨Z758,Z5014,Z758,Z758⟩,⟨Z1605,(R (R (R Z5628 u32 32) u96 96) u109 109),Z1605,Z1605⟩,⟨(R (R (R Z2608 u113 113) u116 116) u122 122),Z7349,(R (R (R Z2608 u113 113) u116 116) u122 122),(R (R (R Z2608 u113 113) u116 116) u122 122)⟩,Z3606⟩⟩,⟨⟨⟨Z162,Z3866,Z162,Z162⟩,⟨(R u28 Z984 28),Z5278,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1990 7),Z5787,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2854⟩,⟨⟨Z387,(R Z4782 u76 76),Z387,Z387⟩,⟨(R u71 Z1161 71),Z5425,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2237 u105 105),Z5872,(R Z2237 u105 105),(R Z2237 u105 105)⟩,(R (R (R (R Z3121 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨Z625,(R Z4886 u76 76),Z625,Z625⟩,⟨(R u28 Z1408 28),Z5544,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2418,Z7002,Z2418,Z2418⟩,Z3422⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5058,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u100 Z1739 100),(R (R Z5644 u32 32) u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2664 u116 116) u123 123),Z7460,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z894,(R (R Z5126 u32 32) u96 96),Z894,Z894⟩,⟨(R Z1790 u36 36),(R Z5730 u109 109),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2741,Z7601,Z2741,Z2741⟩⟩,⟨⟨Z291,(R Z4010 u76 76),Z291,Z291⟩,⟨Z1046,Z5320,Z1046,Z1046⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5816,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,Z2878⟩,⟨⟨Z483,(R Z4812 u76 76),Z483,Z483⟩,⟨Z1224,Z5463,Z1224,Z1224⟩,⟨Z2274,Z6755,Z2274,Z2274⟩,Z3211⟩,⟨⟨Z699,Z4955,Z699,Z699⟩,⟨(R u62 Z1518 62),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2480 u40 40) u64 64),Z7141,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z938,Z5221,Z938,Z938⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5751,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u62 Z2787 62),Z7772,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4455 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1084,(R Z5365 u109 109),Z1084,Z1084⟩,⟨(R u57 Z2102 57),(R Z5837 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2939 57)⟩,⟨⟨Z535,(R (R (R Z4836 u32 32) u76 76) u96 96),Z535,Z535⟩,⟨(R u121 (R u89 Z1280 89) 121),Z5495,(R u121 (R u89 Z1280 89) 121),(R u121 (R u89 Z1280 89) 121)⟩,⟨(R u62 Z2354 62),(R Z6854 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z725 7),(R (R Z4988 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1578 u32 32),(R (R Z5616 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u57 Z2518 57),(R Z7225 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,(R (R Z5246 u32 32) u96 96),Z971,Z971⟩,⟨(R (R Z1923 u69 69) u109 109),Z5773,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨Z2826,(R Z7828 u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z340 7),(R Z4759 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,(R Z5396 u109 109),Z1129,Z1129⟩,⟨Z2189,Z5858,Z2189,Z2189⟩,(R u57 Z3031 57)⟩,⟨⟨(R u28 Z558 28),(R Z4869 u76 76),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1358,(R (R Z5516 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2401,(R Z6899 u116 116),Z2401,Z2401⟩,Z3355⟩,⟨⟨Z769,Z5019,Z769,Z769⟩,⟨(R u1 Z1672 1),(R (R Z5632 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z7379,Z2613,Z2613⟩,Z3613⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3875,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u28 Z988 28),Z5292,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1996 7),(R Z5792 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2858⟩,⟨⟨(R u65 Z415 65),(R Z4789 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),(R (R Z5434 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2241 u105 105) u123 123),Z6173,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z4891 u76 76),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R (R u28 Z1416 28) u32 32),(R Z5559 u109 109),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨Z2434,Z7008,Z2434,Z2434⟩,Z3430⟩,⟨⟨(R u1 Z823 1),Z5069,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,(R (R Z5648 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2670,Z7485,Z2670,Z2670⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z903,Z5181,Z903,Z903⟩,⟨(R u100 Z1794 100),Z5735,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2766 u113 113) u125 125),Z7639,(R (R Z2766 u113 113) u125 125),(R (R Z2766 u113 113) u125 125)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4138 u32 32) u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1058,Z5338,Z1058,Z1058⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5820 u109 109),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R (R Z2902 u40 40) u64 64)⟩,⟨⟨(R Z487 u76 76),(R (R Z4818 u76 76) u109 109),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1231,Z5468,Z1231,Z1231⟩,⟨(R u100 Z2285 100),Z6784,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R Z3234 u64 64)⟩,⟨⟨Z703,Z4969,Z703,Z703⟩,⟨(R u126 Z1533 126),(R (R Z5604 u32 32) u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u104 Z2488 104),Z7154,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3803,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,Z5232,Z943,Z943⟩,⟨(R (R u100 Z1868 100) u116 116),Z5759,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u126 Z2800 126),Z7776,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4734 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1101,Z5371,Z1101,Z1101⟩,⟨Z2151,Z5843,Z2151,Z2151⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z543 u76 76),(R Z4855 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 Z1302 28),Z5501,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u62 Z2362 62),Z6885,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3317⟩,⟨⟨(R u71 Z740 71),(R Z5004 u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1595,(R (R Z5620 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2567,Z7264,Z2567,Z2567⟩,Z3586⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3840,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,Z5265,Z976,Z976⟩,⟨(R Z1948 u40 40),Z5779,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2832,(R Z7851 u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z363 71),(R Z4769 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),Z5402,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,Z5862,Z2207,Z2207⟩,Z3071⟩,⟨⟨Z564,(R Z4874 u76 76),Z564,Z564⟩,⟨Z1384,(R (R Z5520 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2405,Z6937,Z2405,Z2405⟩,Z3375⟩,⟨⟨(R Z779 u32 32),Z5043,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z5636 u32 32) u96 96),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2623,Z7407,Z2623,Z2623⟩,Z3639⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3879,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z999,Z5299,Z999,Z999⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5797,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z2863⟩,⟨⟨(R u89 (R u65 Z427 65) 89),(R Z4796 u76 76),(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,⟨(R u71 Z1175 71),(R (R Z5438 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2246,Z6315,Z2246,Z2246⟩,(R u62 Z3190 62)⟩,⟨⟨Z654,(R Z4898 u76 76),Z654,Z654⟩,⟨Z1455,(R Z5565 u109 109),Z1455,Z1455⟩,⟨Z2446,Z7049,Z2446,Z2446⟩,Z3458⟩,⟨⟨(R u65 Z849 65),Z5098,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1751 100),(R (R Z5652 u32 32) u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2679,(R Z7499 u116 116),Z2679,Z2679⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z5204,Z907,Z907⟩,⟨Z1805,Z5740,Z1805,Z1805⟩,⟨(R (R Z2771 u113 113) u125 125),(R Z7658 u116 116),(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4317 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1074 u69 69),(R (R (R Z5344 u32 32) u96 96) u109 109),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u104 Z2080 104),(R Z5826 u109 109),(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u104 Z2912 104)⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4828 u32 32) u76 76) u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u121 (R u89 Z1265 89) 121),Z5474,(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,⟨Z2313,(R Z6804 u116 116),Z2313,Z2313⟩,Z3257⟩,⟨⟨(R u7 Z710 7),(R (R Z4980 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1545 126),(R (R Z5608 u32 32) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u104 Z2495 104),Z7184,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z950,(R (R Z5238 u32 32) u96 96),Z950,Z950⟩,⟨Z1897,(R Z5764 u109 109),Z1897,Z1897⟩,⟨(R u126 Z2809 126),Z7791,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4741 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1116,(R Z5382 u109 109),Z1116,Z1116⟩,⟨Z2162,Z5847,Z2162,Z2162⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u28 Z549 28),(R (R Z4860 u76 76) u109 109),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u89 Z1322 89),Z5507,(R u89 Z1322 89),(R u89 Z1322 89)⟩,⟨(R u62 Z2368 62),Z6889,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3322⟩,⟨⟨(R u71 Z748 71),Z5009,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1601 u96 96),(R (R Z5624 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2582,Z7303,Z2582,Z2582⟩,Z3594⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3860,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z980,Z5271,Z980,Z980⟩,⟨(R u104 Z1954 104),Z5783,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z2849⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4776 u76 76) u109 109),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1146 7),Z5415,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2222,Z5868,Z2222,Z2222⟩,(R Z3092 u64 64)⟩,⟨⟨Z602,(R (R Z4881 u76 76) u109 109),Z602,Z602⟩,⟨(R u28 Z1398 28),Z5535,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2411,Z6978,Z2411,Z2411⟩,Z3386⟩,⟨⟨Z799,Z5049,Z799,Z799⟩,⟨Z1731,(R (R Z5640 u32 32) u96 96),Z1731,Z1731⟩,⟨Z2658,Z7453,Z2658,Z2658⟩,Z3647⟩⟩,⟨⟨⟨Z247,Z3883,Z247,Z247⟩,⟨(R (R Z1018 u92 92) u116 116),Z5307,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u71 Z2019 71),Z5805,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2868⟩,⟨⟨Z452,(R Z4803 u76 76),Z452,Z452⟩,⟨(R Z1203 u32 32),(R (R Z5442 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2254,(R Z6695 u116 116),Z2254,Z2254⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z675,(R (R Z4924 u32 32) u96 96),Z675,Z675⟩,⟨(R Z1472 u25 25),Z5579,(R Z1472 u25 25),(R Z1472 u25 25)⟩,⟨(R Z2451 u109 109),Z7073,(R Z2451 u109 109),(R Z2451 u109 109)⟩,Z3473⟩,⟨⟨Z871,(R (R Z5118 u32 32) u96 96),Z871,Z871⟩,⟨Z1755,Z5712,Z1755,Z1755⟩,⟨(R Z2690 u36 36),(R Z7520 u116 116),(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z887,(R (R Z5123 u32 32) u96 96),Z887,Z887⟩,⟨(R Z1787 u36 36),Z5718,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2731,(R Z7537 u116 116),Z2731,Z2731⟩⟩,⟨⟨Z287,(R (R (R Z3997 u32 32) u76 76) u96 96),Z287,Z287⟩,⟨Z1023,Z5312,Z1023,Z1023⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5813,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,Z2875⟩,⟨⟨Z472,(R Z4809 u76 76),Z472,Z472⟩,⟨Z1215,Z5460,Z1215,Z1215⟩,⟨(R u100 Z2270 100),Z6744,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u126 Z3208 126)⟩,⟨⟨Z689,(R (R Z4939 u32 32) u96 96),Z689,Z689⟩,⟨(R u62 Z1507 62),Z5586,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2475 u40 40) u64 64),Z7114,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3495⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3787,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z913,Z5218,Z913,Z913⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5748,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u62 Z2781 62),(R Z7703 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,(R (R Z5349 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u57 Z2097 57),(R Z5834 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R Z2926 u116 116)⟩,⟨⟨Z517,(R (R (R Z4833 u32 32) u76 76) u96 96),Z517,Z517⟩,⟨(R u121 (R u89 Z1276 89) 121),(R Z5483 u109 109),(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,⟨Z2321,(R Z6837 u116 116),Z2321,Z2321⟩,(R u126 Z3291 126)⟩,⟨⟨(R u7 Z720 7),(R (R Z4985 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1571,(R (R Z5613 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2503,Z7202,Z2503,Z2503⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3828,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z968,(R (R Z5243 u32 32) u96 96),Z968,Z968⟩,⟨(R Z1920 u69 69),Z5770,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u126 Z2818 126),(R Z7796 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4750 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1125,(R Z5390 u109 109),Z1125,Z1125⟩,⟨(R (R Z2186 u105 105) u122 122),Z5852,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,(R u57 Z3022 57)⟩,⟨⟨Z555,(R Z4866 u76 76),Z555,Z555⟩,⟨(R u28 Z1347 28),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2393 126),Z6895,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3351⟩,⟨⟨Z759,Z5015,Z759,Z759⟩,⟨Z1659,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1659,Z1659⟩,⟨(R (R (R Z2610 u113 113) u116 116) u122 122),Z7366,(R (R (R Z2610 u113 113) u116 116) u122 122),(R (R (R Z2610 u113 113) u116 116) u122 122)⟩,Z3609⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3868,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u28 Z985 28),Z5284,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1992 7),Z5788,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2855⟩,⟨⟨(R u1 Z389 1),(R Z4783 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),Z5430,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2238 u105 105) u123 123),Z6041,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,(R (R (R Z3123 u92 92) u116 116) u122 122)⟩,⟨⟨(R Z646 u69 69),(R Z4887 u76 76),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u28 Z1409 28),Z5545,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2426,Z7005,Z2426,Z2426⟩,Z3425⟩,⟨⟨Z811,(R (R Z5060 u32 32) u96 96),Z811,Z811⟩,⟨(R u100 Z1740 100),(R (R Z5645 u32 32) u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2665 u113 113) u123 123),Z7464,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z5158,Z897,Z897⟩,⟨Z1791,(R Z5731 u109 109),Z1791,Z1791⟩,⟨Z2743,(R Z7603 u116 116),Z2743,Z2743⟩⟩,⟨⟨Z292,(R Z4030 u76 76),Z292,Z292⟩,⟨Z1049,Z5324,Z1049,Z1049⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z5817 u109 109),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,Z2885⟩,⟨⟨Z484,(R (R (R Z4813 u32 32) u76 76) u96 96),Z484,Z484⟩,⟨Z1227,Z5464,Z1227,Z1227⟩,⟨(R u100 Z2276 100),Z6760,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3231⟩,⟨⟨Z700,Z4956,Z700,Z700⟩,⟨(R u62 Z1519 62),(R (R Z5601 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u104 Z2482 104),(R Z7143 u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z940,(R (R Z5222 u32 32) u96 96),Z940,Z940⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5752,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u62 Z2789 62),Z7773,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4461 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1087,Z5366,Z1087,Z1087⟩,⟨Z2136,Z5840,Z2136,Z2136⟩,(R u57 Z2940 57)⟩,⟨⟨Z538,(R (R (R Z4837 u32 32) u76 76) u96 96),Z538,Z538⟩,⟨Z1288,Z5496,Z1288,Z1288⟩,⟨(R u62 Z2356 62),Z6855,(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z733 71),(R (R Z4989 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1579,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1579,Z1579⟩,⟨Z2560,Z7261,Z2560,Z2560⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z972 28),Z5261,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1924,Z5775,Z1924,Z1924⟩,⟨Z2827,(R Z7832 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z342 7),(R Z4761 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),Z5399,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2194,Z5859,Z2194,Z2194⟩,(R u57 Z3032 57)⟩,⟨⟨(R u28 Z560 28),(R Z4870 u76 76),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1367 u25 25),(R (R Z5517 u32 32) u96 96),(R Z1367 u25 25),(R Z1367 u25 25)⟩,⟨Z2402,Z6900,Z2402,Z2402⟩,Z3357⟩,⟨⟨Z771,Z5020,Z771,Z771⟩,⟨(R u65 Z1689 65),(R (R Z5633 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,(R Z7381 u116 116),Z2619,Z2619⟩,Z3620⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3876,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z989,Z5294,Z989,Z989⟩,⟨(R u7 Z1997 7),(R Z5793 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2859⟩,⟨⟨(R u65 Z418 65),(R Z4790 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,Z6175,Z2242,Z2242⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z4892 u76 76),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5560 u109 109),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2435,(R Z7032 u116 116),Z2435,Z2435⟩,Z3443⟩,⟨⟨(R u65 Z840 65),(R (R Z5075 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,(R (R Z5649 u32 32) u96 96),Z1746,Z1746⟩,⟨Z2671,(R Z7488 u116 116),Z2671,Z2671⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z904,Z5189,Z904,Z904⟩,⟨(R u100 Z1796 100),Z5736,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2767 u113 113) u125 125),Z7652,(R (R Z2767 u113 113) u125 125),(R (R Z2767 u113 113) u125 125)⟩⟩,⟨⟨(R Z296 u69 69),Z4245,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1070 u69 69),(R (R Z5341 u32 32) u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5821 u109 109),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R (R Z2904 u40 40) u64 64)⟩,⟨⟨(R Z488 u76 76),(R Z4822 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1232 u96 96),Z5469,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2291 u76 76),Z6789,(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R Z3235 u64 64)⟩,⟨⟨Z704,Z4975,Z704,Z704⟩,⟨(R u126 Z1535 126),(R (R Z5605 u32 32) u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u104 Z2489 104),Z7159,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3805,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z945,Z5233,Z945,Z945⟩,⟨Z1871,Z5760,Z1871,Z1871⟩,⟨(R u126 Z2803 126),Z7779,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4736 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,(R Z5374 u109 109),Z1103,Z1103⟩,⟨Z2157,Z5844,Z2157,Z2157⟩,(R u57 (R Z2948 u25 25) 57)⟩,⟨⟨(R Z544 u76 76),(R Z4856 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1313 u25 25),Z5502,(R Z1313 u25 25),(R Z1313 u25 25)⟩,⟨(R u62 Z2364 62),Z6886,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3318⟩,⟨⟨(R u71 Z742 71),Z5005,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1597,(R (R Z5621 u32 32) u96 96),Z1597,Z1597⟩,⟨Z2576,(R Z7288 u116 116),Z2576,Z2576⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,Z5266,Z977,Z977⟩,⟨Z1949,Z5780,Z1949,Z1949⟩,⟨Z2836,(R Z7852 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4770 u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1141 7),Z5409,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2210,Z5864,Z2210,Z2210⟩,(R u28 Z3080 28)⟩,⟨⟨(R u28 Z565 28),(R Z4875 u76 76),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1392 u92 92) u123 123),Z5532,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2406,Z6942,Z2406,Z2406⟩,Z3382⟩,⟨⟨(R Z782 u32 32),Z5044,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1712,(R (R Z5637 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2632,Z7419,Z2632,Z2632⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3880,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1002,Z5300,Z1002,Z1002⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5799,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z2864⟩,⟨⟨(R u89 (R u65 Z430 65) 89),(R Z4797 u76 76),(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,⟨Z1182,(R (R Z5439 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2248,Z6457,Z2248,Z2248⟩,(R u62 Z3191 62)⟩,⟨⟨Z657,(R Z4899 u76 76),Z657,Z657⟩,⟨Z1461,Z5572,Z1461,Z1461⟩,⟨(R Z2448 u109 109),Z7050,(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3469⟩,⟨⟨(R u89 (R u65 Z851 65) 89),(R (R Z5102 u32 32) u96 96),(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,⟨(R u100 Z1752 100),(R Z5709 u109 109),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2681,Z7508,Z2681,Z2681⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3778,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,Z5205,Z908,Z908⟩,⟨Z1817,Z5741,Z1817,Z1817⟩,⟨Z2772,Z7659,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4318 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1075 u69 69),(R (R Z5345 u32 32) u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u57 Z2086 57),(R Z5827 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2913⟩,⟨⟨Z493,(R (R (R Z4829 u32 32) u76 76) u96 96),Z493,Z493⟩,⟨(R u121 (R u89 Z1268 89) 121),Z5476,(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,⟨Z2316,Z6807,Z2316,Z2316⟩,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z713 7),(R (R Z4981 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1546 126),(R (R (R Z5609 u32 32) u96 96) u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u104 Z2497 104),Z7193,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z952,(R (R (R Z5239 u32 32) u96 96) u109 109),Z952,Z952⟩,⟨Z1898,(R Z5765 u109 109),Z1898,Z1898⟩,⟨(R u126 Z2812 126),(R Z7792 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4743 u76 76) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1118,Z5383,Z1118,Z1118⟩,⟨Z2175,Z5848,Z2175,Z2175⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z551,(R Z4861 u76 76),Z551,Z551⟩,⟨Z1331,Z5508,Z1331,Z1331⟩,⟨(R u126 Z2386 126),Z6890,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3325⟩,⟨⟨(R u71 Z749 71),Z5010,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1602 u96 96),(R (R (R Z5625 u32 32) u96 96) u109 109),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2585,Z7316,Z2585,Z2585⟩,Z3595⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3861,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z981 28),Z5274,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u104 Z1963 104),Z5784,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2850⟩,⟨⟨(R u71 Z368 71),(R Z4777 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),Z5417,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2224,Z5869,Z2224,Z2224⟩,(R (R (R Z3118 u116 116) u122 122) u123 123)⟩,⟨⟨Z605,(R (R Z4882 u76 76) u109 109),Z605,Z605⟩,⟨(R u28 Z1402 28),Z5539,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2413,Z6983,Z2413,Z2413⟩,Z3388⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5052,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1734 u36 36),(R (R Z5641 u32 32) u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R Z2660 u113 113) u116 116) u123 123),Z7457,(R (R (R Z2660 u113 113) u116 116) u123 123),(R (R (R Z2660 u113 113) u116 116) u123 123)⟩,Z3649⟩⟩,⟨⟨⟨Z267,Z3884,Z267,Z267⟩,⟨(R Z1019 u116 116),Z5308,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u71 Z2022 71),Z5806,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2869⟩,⟨⟨Z453,(R Z4804 u76 76),Z453,Z453⟩,⟨Z1205,Z5454,Z1205,Z1205⟩,⟨Z2255,Z6713,Z2255,Z2255⟩,(R u126 Z3201 126)⟩,⟨⟨Z677,Z4931,Z677,Z677⟩,⟨(R u89 Z1484 89),Z5582,(R u89 Z1484 89),(R u89 Z1484 89)⟩,⟨Z2452,Z7078,Z2452,Z2452⟩,Z3488⟩,⟨⟨Z873,(R (R (R Z5119 u32 32) u96 96) u109 109),Z873,Z873⟩,⟨Z1756,Z5713,Z1756,Z1756⟩,⟨(R Z2691 u36 36),Z7531,(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29237 ok29237)
