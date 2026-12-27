import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s40893 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3318163) (lf 8560081965106489327636) (lf 90117)) (node (lf 6375596055) (lf 1080966174479351866) (lf 909835983762571334) (lf 6375596055)) (node (lf 12953559227) (lf 963864884700430380) (lf 12953559227) (lf 12953559227)) (node (lf 66526426882133) (lf 134701181157412) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 1400971) (lf 3178801) (lf 882787997719232534) (lf 1400971)) (node (lf 56628540137507) (lf 1053968765702455398) (lf 56628540137507) (lf 56628540137507)) (node (lf 15235326147) (lf 1053942375477149750) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 6051207670890045292552) (lf 15369789635) (lf 15369789635))) (node (node (lf 1543675923) (lf 3506533) (lf 8191246169420499304480) (lf 1543675923)) (node (lf 4228243499) (lf 1053928081825988636) (lf 4228243499) (lf 4228243499)) (node (lf 99740291233317385855918090) (lf 9150621000632472748108) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1117024664621465828) (lf 7305766411889671651336) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14564139157) (lf 12483387450) (lf 8560081977201117233194) (lf 14564139157)) (node (lf 1499191) (lf 125358016593996) (lf 1499191) (lf 1499191)) (node (lf 5839151171) (lf 1103509461182251016) (lf 5839151171) (lf 5839151171)) (node (lf 1859795) (lf 8560027917512914272268) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1335431) (lf 3211535) (lf 1044916484793237524) (lf 1335431)) (node (lf 53328528777233) (lf 954875280517398604) (lf 53328528777233) (lf 53328528777233)) (node (lf 11732417495893667069982) (lf 8412580087702768582708) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1558297154224275482) (lf 1103490772705525816) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 6346382602072256233604) (lf 3309881) (lf 7305631313796454940698) (lf 6346382602072256233604)) (node (lf 90067113590792198824411146) (lf 125354795368476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 125907840311491) (lf 1080966172667281466) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474425509) (lf 6125039683181291503624) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 10182836931262867980292) (lf 3482023) (lf 7305703376888051138596) (lf 10182836931262867980292)) (node (lf 11216124826914795126800) (lf 125355869110316) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5167996997) (lf 981902372954128470) (lf 5167996997) (lf 5167996997)) (node (lf 129207784521898) (lf 972852293685411848) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 102815008792731) (lf 15301959780) (lf 8560118009296671146032) (lf 102815008792731)) (node (lf 105015642841239) (lf 131955757547606) (lf 105015642841239) (lf 105015642841239)) (node (lf 12544182333624451366932) (lf 1103469879568367636) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130791) (lf 792710507613519884) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4630618117) (lf 3195163) (lf 7231862349700968775702) (lf 4630618117)) (node (lf 2885984291) (lf 116557293027412) (lf 2885984291) (lf 2885984291)) (node (lf 12819292319) (lf 1035926877187604532) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 1103500669518282826) (lf 14832853149) (lf 14832853149))) (node (node (lf 1302673) (lf 3162443) (lf 7453376403172240179226) (lf 1302673)) (node (lf 1417261) (lf 7084387479601361141788) (lf 1417261) (lf 1417261)) (node (lf 98531217821735768159698950) (lf 8043744292016778559552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 56631493189671) (lf 7969732104954111623176) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 7822230220957683957892) (lf 3416479) (lf 8560181053094384680996) (lf 7822230220957683957892)) (node (lf 1466419) (lf 102266795671606) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 9150666044325327929434) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143666798638) (lf 8191020978444014092300) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1279039888305635348) (lf 1053936877918584843) (lf 7453367412465659838520) (lf 1279039888305635348)) (node (lf 11511308769138242404404) (lf 128658296356966) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 52232775721031) (lf 1103486372377247766) (lf 52232775721031) (lf 52232775721031)) (node (lf 1121531563521933528) (lf 7231799298206673846292) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 319495) (lf 3211559) (lf 792716005171658774) (lf 319495)) (node (lf 10773348927598900822020) (lf 1117012563684425818) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115557171377) (lf 8855301946572114755638) (lf 106115557171377) (lf 106115557171377)) (node (lf 1004422578034032798) (lf 7305541231908302716936) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 3288473613) (lf 3408215) (lf 7453277327278972731424) (lf 3288473613)) (node (lf 103915728511117) (lf 8486421093999130017820) (lf 103915728511117) (lf 103915728511117)) (node (lf 5973270537) (lf 8855464081656258527296) (lf 5973270537) (lf 5973270537)) (node (lf 1108012517094375590) (lf 7305676339897124077576) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7896026205551422750854) (lf 819740903416971292) (lf 7305766428382346068006) (lf 7896026205551422750854)) (node (lf 1482805) (lf 131953878499386) (lf 1482805) (lf 1482805)) (node (lf 122059683872966) (lf 1103458883646619656) (lf 122059683872966) (lf 122059683872966)) (node (lf 16175136944) (lf 7305604284502109274124) (lf 16175136944) (lf 16175136944))) (node (node (lf 121506572181645) (lf 918834388602028086) (lf 7969903271426765963326) (lf 121506572181645)) (node (lf 1414164371814629418) (lf 8412580083304722071596) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 135804250415255) (lf 1103483074513403936) (lf 135804250415255) (lf 135804250415255)) (node (lf 1818814) (lf 7010483405318030360596) (lf 1818814) (lf 1818814))))) (node (node (node (node (lf 286731) (lf 3178761) (lf 8560117993903508357140) (lf 286731)) (node (lf 12819112095) (lf 954868683447631936) (lf 8560289158177139441734) (lf 12819112095)) (node (lf 12953559221) (lf 1053936877919010860) (lf 12953559221) (lf 12953559221)) (node (lf 6510288981) (lf 1103489671985922086) (lf 6510288981) (lf 6510288981))) (node (node (lf 80999653353768227677749252) (lf 3375413) (lf 891795196973989910) (lf 80999653353768227677749252)) (node (lf 10847144912193109417990) (lf 1117021359777448042) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14161633475) (lf 9150611981338590085174) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 7305586267904576503816) (lf 15504007331) (lf 15504007331))) (node (node (lf 10403094675) (lf 3359083) (lf 972865487824945184) (lf 10403094675)) (node (lf 7449600047) (lf 8634112140179386712092) (lf 7449600047) (lf 7449600047)) (node (lf 120410282221763) (lf 9150548947436481200212) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355549880550) (lf 7969876220142187741192) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 14564139145) (lf 13691314252) (lf 855777395071238186) (lf 14564139145)) (node (lf 30239992635415) (lf 136353133035596) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916691) (lf 1103466580496564236) (lf 14295916691) (lf 14295916691)) (node (lf 2040053) (lf 6494019602851450667020) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1597579) (lf 3326223) (lf 7305604289999667413014) (lf 1597579)) (node (lf 10625756967207516225552) (lf 112156629106699) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691405471) (lf 918833286473154612) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610379350171) (lf 134702523334712) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 7527046286980775231620) (lf 3473723) (lf 6789149501329412243482) (lf 7527046286980775231620)) (node (lf 102816082665643) (lf 136349911810076) (lf 102816082665643) (lf 102816082665643)) (node (lf 125907840311429) (lf 7896125303430559924288) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307766132901) (lf 7305631303900850290696) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 12147925139) (lf 3473779) (lf 7231952429390097743908) (lf 12147925139)) (node (lf 132503030849709) (lf 136350985551916) (lf 132503030849709) (lf 132503030849709)) (node (lf 1495237412451287052) (lf 1053959967663194198) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726061) (lf 5682263784414951669772) (lf 15906726061) (lf 15906726061))) (node (node (lf 120409073901723) (lf 15704612970) (lf 8560172052492199690288) (lf 120409073901723)) (node (lf 7010591510958326464662) (lf 126458467762266) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307530389) (lf 1103483073708097556) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023639) (lf 8560117989505461846028) (lf 2023639) (lf 2023639)))) (node (node (node (lf 10000343173) (lf 3440925) (lf 6789149499130388987926) (lf 10000343173)) (node (lf 12013838499) (lf 1117009264881107028) (lf 12013838499) (lf 12013838499)) (node (lf 35738356228129) (lf 8486529193584326639668) (lf 35738356228129) (lf 35738356228129)) (node (lf 995415378645057692) (lf 1103509466953613406) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 1433739) (lf 3440973) (lf 7969903251635556663322) (lf 1433739)) (node (lf 26941055082509) (lf 8412553052910864777244) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023109831) (lf 981890278326222912) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214755541699262988326) (lf 6494001586253917896712) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10256777031044682629126) (lf 100064618266635) (lf 972867686848200740) (lf 10256777031044682629126)) (node (lf 3959873587) (lf 117659958689846) (lf 3959873587) (lf 3959873587)) (node (lf 647239) (lf 1117018059967332448) (lf 647239) (lf 647239)) (node (lf 7584211049) (lf 6051207673089068548108) (lf 7584211049) (lf 7584211049))) (node (node (lf 88521223397517) (lf 819754097288069172) (lf 7453376419664914595896) (lf 88521223397517)) (node (lf 12416639157) (lf 136355146301546) (lf 12416639157) (lf 12416639157)) (node (lf 52232641372183) (lf 1103509462121775126) (lf 52232641372183) (lf 52232641372183)) (node (lf 1121530463204868280) (lf 8559964871516177481748) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1368199) (lf 3326247) (lf 8191183113528157863958) (lf 1368199)) (node (lf 99517413499013) (lf 126452897726560) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194305118384) (lf 9150503894947532996662) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510338081) (lf 630578722004631560) (lf 6510338081) (lf 6510338081))) (node (node (lf 139273) (lf 3440987) (lf 7231952427191074488352) (lf 139273)) (node (lf 6936768500368374268044) (lf 954848889352650780) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 565257) (lf 9150639008433912496192) (lf 565257) (lf 565257)) (node (lf 7047274597) (lf 7231916385199915925512) (lf 7047274597) (lf 7047274597))) (node (node (lf 14563860629) (lf 963856091493089308) (lf 7969876236634862157862) (lf 14563860629)) (node (lf 1387137825643986964) (lf 117660629778496) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 794701) (lf 1103469878763061256) (lf 794701) (lf 794701)) (node (lf 974899) (lf 6272613637970259607564) (lf 974899) (lf 974899))) (node (node (lf 8117414157133615939724) (lf 981884783653765174) (lf 7969885260326791331908) (lf 8117414157133615939724)) (node (lf 105016045559979) (lf 7822338316140471222316) (lf 105016045559979) (lf 105016045559979)) (node (lf 135804653068487) (lf 1103500666699710496) (lf 135804653068487) (lf 135804653068487)) (node (lf 991297) (lf 8560009907512451268628) (lf 991297) (lf 991297))))) (node (node (node (node (lf 548899) (lf 3293449) (lf 7453376399873705295892) (lf 548899)) (node (lf 14966579355) (lf 105562176749632) (lf 8560289168072744091736) (lf 14966579355)) (node (lf 12685058205) (lf 819754094670823476) (lf 12685058205) (lf 12685058205)) (node (lf 136903762043093) (lf 1103489672254357546) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 112709673787525) (lf 3506485) (lf 8560289131788860375062) (lf 112709673787525)) (node (lf 819750800901554310) (lf 100066027552796) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5167947843) (lf 7822284280641524072506) (lf 5167947843) (lf 5167947843)) (node (lf 1876069) (lf 5903651732698609958920) (lf 1876069) (lf 1876069))) (node (node (lf 12013723795) (lf 3506539) (lf 7010510435711887654948) (lf 12013723795)) (node (lf 11745452199) (lf 100067101294636) (lf 11745452199) (lf 11745452199)) (node (lf 129207314800843) (lf 1035944469373648980) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630363545429098570) (lf 7453376393276635529224) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 972878684649324680) (lf 14228217940) (lf 7969885246033140170794) (lf 972878684649324680)) (node (lf 93696104730989123407855638) (lf 125358553464916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698569923) (lf 1103483073171226636) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 7969759128750899150860) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 6125039690877872898070) (lf 7158066364012550996100)) (node (lf 12953329823) (lf 1053954470104891403) (lf 12953329823) (lf 12953329823)) (node (lf 12953575607) (lf 9150539922645040398388) (lf 12953575607) (lf 12953575607)) (node (lf 122610245001371) (lf 1103492972534120516) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 253963) (lf 3277119) (lf 7305676349792728727578) (lf 253963)) (node (lf 129205167038635) (lf 7896017197248293535772) (lf 129205167038635) (lf 129205167038635)) (node (lf 1026932878448541828) (lf 8486421113790339317824) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229092) (lf 8560009900915381501960) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 12147990677) (lf 3375481) (lf 828752498772082724) (lf 12147990677)) (node (lf 132503030833297) (lf 117659824472116) (lf 132503030833297) (lf 132503030833297)) (node (lf 121509793849485) (lf 9150621006130030886998) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676941) (lf 6272559594774731063308) (lf 15906676941) (lf 15906676941))) (node (node (lf 8043618172539944263818) (lf 16107266160) (lf 891809490625151024) (lf 8043618172539944263818)) (node (lf 9076653869361651826838) (lf 15301640288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307415701) (lf 1103500665894404116) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577650871) (lf 882782500161093644) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074117765) (lf 3211553) (lf 6494019608349008805910) (lf 11074117765)) (node (lf 15235080355) (lf 117656804655190) (lf 15235080355) (lf 15235080355)) (node (lf 4362543153) (lf 7084387493895012302902) (lf 4362543153) (lf 4362543153)) (node (lf 12913153249393488019486) (lf 5682227753418909384712) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1695879) (lf 3342673) (lf 6789149504627947126816) (lf 1695879)) (node (lf 97318390292645) (lf 8412580074508629049372) (lf 97318390292645) (lf 97318390292645)) (node (lf 1035945575865442438) (lf 8855419045659984740416) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 128108608413863) (lf 7305658325498614562824) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10671546515) (lf 119855827861515) (lf 7010591501604692099110) (lf 10671546515)) (node (lf 12148170915) (lf 126456051843126) (lf 12148170915) (lf 12148170915)) (node (lf 6375989323) (lf 1080992560946430048) (lf 6375989323) (lf 6375989323)) (node (lf 7584210993) (lf 7969669056758351577100) (lf 7584210993) (lf 7584210993))) (node (node (lf 103914386186389) (lf 963869285364187188) (lf 891813888671662136) (lf 103914386186389)) (node (lf 16711622839) (lf 819749696624312364) (lf 16711622839) (lf 16711622839)) (node (lf 103367511405016791359471638) (lf 1103483074110750746) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1941725) (lf 6789095454835348815892) (lf 1941725) (lf 1941725)))) (node (node (node (lf 79174032212100) (lf 3260715) (lf 7305766419586253045782) (lf 79174032212100)) (node (lf 810742502000967812) (lf 131950455947360) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 869298094524989600) (lf 9150539923744552026166) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 794657) (lf 6124985639985762959368) (lf 794657) (lf 794657))) (node (node (lf 9731940489) (lf 3277151) (lf 7231979448788838760480) (lf 9731940489)) (node (lf 8707709974640019669132) (lf 8634040082585348653084) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 860169) (lf 963882476886474828) (lf 860169) (lf 860169)) (node (lf 66528037642341) (lf 7231952413996934955016) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12416376969) (lf 1116978478823964700) (lf 8560181054193896308774) (lf 12416376969)) (node (lf 103916265447573) (lf 126456722931776) (lf 103916265447573) (lf 103916265447573)) (node (lf 925793) (lf 1103478674856214536) (lf 925793) (lf 925793)) (node (lf 1666396739890462770) (lf 7305631306099873546252) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214846491) (lf 1035927978913873974) (lf 7969903274725300846660) (lf 2214846491)) (node (lf 105015911276699) (lf 8633995055385167888428) (lf 105015911276699) (lf 105015911276699)) (node (lf 8191327264458147414166) (lf 1103473179177041956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1729448235124916288) (lf 7305658332095684329492) (lf 1729448235124916288) (lf 1729448235124916288))))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 891794097462362132) (lf 1204357)) (node (lf 8191210140627843104918) (lf 1080969472745799744) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356244535) (lf 7527136372163099492404) (lf 35738356244535) (lf 35738356244535)) (node (lf 136354006221012) (lf 1103490772168654896) (lf 136354006221012) (lf 136354006221012))) (node (node (lf 95118293049477) (lf 3178809) (lf 6272613645666841002010) (lf 95118293049477)) (node (lf 8486322024707295297670) (lf 116558702215196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6778691653) (lf 9150449853951027707962) (lf 6778691653) (lf 6778691653)) (node (lf 1603338648727339044) (lf 6789095448238279049224) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 7748434236364146507923) (lf 3260783) (lf 6789167521225479897124) (lf 7748434236364146507923)) (node (lf 1450033) (lf 116559775957036) (lf 1450033) (lf 1450033)) (node (lf 8634058124478226456714) (lf 9150611997831264501844) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 129758144512202) (lf 891787500392595464) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 50031738724379) (lf 1106016) (lf 8560262121186212380714) (lf 50031738724379)) (node (lf 105015777091735) (lf 136353669906516) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972369477) (lf 1103509461450686476) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986798679) (lf 7231916387398939181068) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 2483101701) (lf 3277079) (lf 720658411133599766) (lf 2483101701)) (node (lf 12953329809) (lf 1117004867103031372) (lf 12953329809) (lf 12953329809)) (node (lf 12819325111) (lf 9150548929844295155764) (lf 12819325111) (lf 12819325111)) (node (lf 990912328639266970) (lf 134703328641092) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 647215) (lf 3227975) (lf 8191183115727181119514) (lf 647215)) (node (lf 8633859947400709554314) (lf 7896026204447548293148) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 954868680561950784) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 6789140484234552836104) (lf 1892455) (lf 1892455))) (node (node (lf 14295670933) (lf 3506553) (lf 7969876235535350530084) (lf 14295670933)) (node (lf 1080961229026328720) (lf 126455917625396) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1062970472097464516) (lf 1053962166686449754) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856929871) (lf 7231790286609372577804) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 18143888236565) (lf 819749699509993516) (lf 7305766438277950718008) (lf 18143888236565)) (node (lf 66524279136309) (lf 16643981408) (lf 66524279136309) (lf 66524279136309)) (node (lf 9002984002601856041108) (lf 1103472078725873686) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8120901689) (lf 891789699415851020) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 13221798021) (lf 3326241) (lf 7231916392896497319958) (lf 13221798021)) (node (lf 1351717) (lf 1080981567373705302) (lf 1351717) (lf 1351717)) (node (lf 106115691421857) (lf 7527136373262611120182) (lf 106115691421857) (lf 106115691421857)) (node (lf 14967070927) (lf 6272523563778688778248) (lf 14967070927) (lf 14967070927))) (node (node (lf 7600842271574581133446) (lf 3473749) (lf 765699904965525536) (lf 7600842271574581133446)) (node (lf 130303739125925) (lf 7822338307344378200092) (lf 130303739125925) (lf 130303739125925)) (node (lf 4765294601) (lf 1053947873035288640) (lf 4765294601) (lf 4765294601)) (node (lf 1108013067185963174) (lf 747672312316477448) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 14429708439) (lf 131950455947275) (lf 7969822193439333613606) (lf 14429708439)) (node (lf 12282388627) (lf 105565599039546) (lf 12282388627) (lf 12282388627)) (node (lf 7449862223) (lf 9150639028225121796196) (lf 7449862223) (lf 7449862223)) (node (lf 132507057856689) (lf 6272586616372495335436) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88521223348365) (lf 1116991671687872523) (lf 8560289150480558047288) (lf 88521223348365)) (node (lf 16711688377) (lf 7822284272944942678060) (lf 16711688377) (lf 16711688377)) (node (lf 135804653084887) (lf 1103472079396962336) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577716415) (lf 7969687075554907602964) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 352267) (lf 3440941) (lf 7305793441184017317910) (lf 352267)) (node (lf 8412526040113556504708) (lf 1035953267681312868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5033746499) (lf 981884780768084022) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 7453151213295266594824) (lf 7181492323) (lf 7181492323))) (node (node (lf 11879456905) (lf 3375461) (lf 7969876233336327274528) (lf 11879456905)) (node (lf 3288719399) (lf 8486484144393913319452) (lf 3288719399) (lf 3288719399)) (node (lf 58829979623499) (lf 1053954470105055308) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789404901) (lf 8191183105831576469512) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12416458901) (lf 12080021515) (lf 7010555475006696325162) (lf 12416458901)) (node (lf 9002857885867424759956) (lf 116561923440716) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 1103490769484300296) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 6272631652368769122316) (lf 2007219) (lf 2007219))) (node (node (lf 2080595991) (lf 954865384644313146) (lf 8560289157077627813956) (lf 2080595991)) (node (lf 855787295844221082) (lf 954857685445673004) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9076798001593970114710) (lf 1103490771363348516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227907) (lf 7010555462912068419604) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 155653) (lf 3326211) (lf 792714905660030996) (lf 155653)) (node (lf 6375858207) (lf 1116994971498381370) (lf 8191327255104513048646) (lf 6375858207)) (node (lf 12685107381) (lf 9150548925446248644652) (lf 12685107381) (lf 12685107381)) (node (lf 6510288983) (lf 1103475378334548006) (lf 6510288983) (lf 6510288983))) (node (node (lf 1663115) (lf 3211569) (lf 7969885235038023893014) (lf 1663115)) (node (lf 10846928735012479320070) (lf 1080990363466727526) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13624729795) (lf 1080963973644025910) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 6272568599774962565128) (lf 15369789603) (lf 15369789603))) (node (node (lf 1812111379) (lf 3539301) (lf 8560181050895361425440) (lf 1812111379)) (node (lf 7449468971) (lf 1080949679992864796) (lf 7449468971) (lf 7449468971)) (node (lf 99740291233317385788735498) (lf 9150666036628746534988) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664621465828) (lf 7969849198544423469064) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 12416458889) (lf 12886007872) (lf 7305739408983605051434) (lf 12416458889)) (node (lf 34638441930791) (lf 126457528238156) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430150867) (lf 134699302109192) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 738667312084975628) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1597575) (lf 3244303) (lf 6125012669280108625942) (lf 1597575)) (node (lf 53330676293661) (lf 963882479503720524) (lf 53330676293661) (lf 53330676293661)) (node (lf 11732412989545260630046) (lf 8633941016587685855284) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1558297154224209946) (lf 1103500668310323256) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 7526974222789667537028) (lf 3359035) (lf 7969714100451206758426) (lf 7526974222789667537028)) (node (lf 90068884478223274941366282) (lf 126454307012636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125908377182403) (lf 1116994970223116346) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497681093) (lf 6493974564656153624584) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 10182981046450943836164) (lf 3359091) (lf 7969786163542802956324) (lf 10182981046450943836164)) (node (lf 91882494649641645491191824) (lf 126455380754476) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5167996941) (lf 9150566962934502342742) (lf 5167996941) (lf 5167996941)) (node (lf 16175177963) (lf 8560289124092278980616) (lf 16175177963) (lf 16175177963))) (node (node (lf 102814874558611) (lf 15435874315) (lf 7969849220534656024624) (lf 102814874558611)) (node (lf 100617327796375) (lf 136353804124246) (lf 100617327796375) (lf 100617327796375)) (node (lf 1531270608053633044) (lf 1103472078591655956) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130775) (lf 7231952416195958210572) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 2483200005) (lf 3244315) (lf 7305649325995941199894) (lf 2483200005)) (node (lf 2886000675) (lf 116557561462868) (lf 2886000675) (lf 2886000675)) (node (lf 7084410014100092207262) (lf 1053941275965521972) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832804045) (lf 1103503968992739416) (lf 14832804045) (lf 14832804045))) (node (node (lf 1433745) (lf 3195211) (lf 7969885237237047148570) (lf 1433745)) (node (lf 26941055131685) (lf 7822257242551085383708) (lf 26941055131685) (lf 26941055131685)) (node (lf 118211393151171) (lf 963875879816708160) (lf 118211393151171) (lf 118211393151171)) (node (lf 61029808136231) (lf 8560027915313891016712) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1237015) (lf 3383707) (lf 7969903257133114802212) (lf 1237015)) (node (lf 3691421747) (lf 105565330604086) (lf 3691421747) (lf 3691421747)) (node (lf 1062970472097415308) (lf 1035953265466703968) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503521126143398363182) (lf 8559955859918876213260) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1279039888305635340) (lf 1053936880133685292) (lf 7969876246530466807864) (lf 1279039888305635340)) (node (lf 1405189058732695606) (lf 131956831289446) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 52232775720983) (lf 1103489670912180246) (lf 52232775720983) (lf 52232775720983)) (node (lf 1121531563521933496) (lf 7305586274501646270484) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 581639) (lf 3227943) (lf 7231952421693516349462) (lf 581639)) (node (lf 99517413499043) (lf 125353386082400) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557171361) (lf 9150449851752004452406) (lf 106115557171361) (lf 106115557171361)) (node (lf 6510338137) (lf 7453115184498247565320) (lf 6510338137) (lf 6510338137))) (node (node (lf 139277) (lf 3424599) (lf 7969786161343779700768) (lf 139277)) (node (lf 130304007577741) (lf 9150503880653881835548) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047012361) (lf 9150611986836148224064) (lf 7047012361) (lf 7047012361)) (node (lf 1908841) (lf 7969759126551875895304) (lf 1908841) (lf 1908841))) (node (node (lf 10805764245) (lf 864776899690758172) (lf 7969849215037097885734) (lf 10805764245)) (node (lf 31339638464533) (lf 136351925076026) (lf 31339638464533) (lf 31339638464533)) (node (lf 647245) (lf 1103463281693196296) (lf 647245) (lf 647245)) (node (lf 132506990739632) (lf 7969687071156861091852) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 6936696433977169445004) (lf 954863185621057590) (lf 8560262132181328658494) (lf 6936696433977169445004)) (node (lf 1414164371814629402) (lf 8486367059599694495788) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122609976631495) (lf 1103486373048336416) (lf 122609976631495) (lf 122609976631495)) (node (lf 16510599358) (lf 7231844334202947633172) (lf 16510599358) (lf 16510599358))))) (node (node (node (node (lf 548875) (lf 3211529) (lf 7305766418486741418004) (lf 548875)) (node (lf 14966595743) (lf 963875882433953856) (lf 999907976310145094) (lf 14966595743)) (node (lf 12953559213) (lf 1080958476085887020) (lf 12953559213) (lf 12953559213)) (node (lf 66526963769429) (lf 1103500667102363686) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 81000833945388945089052676) (lf 3391797) (lf 8560199059796312801302) (lf 81000833945388945089052676)) (node (lf 88859811120685952352403462) (lf 1117024658043895920) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15235375299) (lf 9150620988537844842550) (lf 15235375299) (lf 15235375299)) (node (lf 15772442819) (lf 7453160220494521352200) (lf 15772442819) (lf 15772442819))) (node (node (lf 12013707411) (lf 3391851) (lf 8560289137286418513952) (lf 12013707411)) (node (lf 11879702699) (lf 8855473069064303984668) (lf 11879702699) (lf 11879702699)) (node (lf 129206375243971) (lf 981901273442500692) (lf 129206375243971) (lf 129206375243971)) (node (lf 136355549880548) (lf 8191237149027105013768) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 828750302433935496) (lf 13690830859) (lf 7305793452179133595690) (lf 828750302433935496)) (node (lf 34638307581975) (lf 117661971955796) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698602707) (lf 1103469879031496716) (lf 14698602707) (lf 14698602707)) (node (lf 2007269) (lf 7231889365801174908940) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1335443) (lf 3178773) (lf 7969687076654419230742) (lf 1335443)) (node (lf 10625756967207516209168) (lf 112159514951756) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12953575611) (lf 9150503893848021368884) (lf 12953575611) (lf 12953575611)) (node (lf 121510733373595) (lf 1103500668712976446) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 139275) (lf 3506491) (lf 7969741122048971030554) (lf 139275)) (node (lf 129204361732267) (lf 774704904257503260) (lf 129204361732267) (lf 129204361732267)) (node (lf 125908377182341) (lf 8043699256020504772672) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474179749) (lf 7453205256490795139080) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14295408787) (lf 3506547) (lf 7305739405685070168100) (lf 14295408787)) (node (lf 132504104607919) (lf 100067638165556) (lf 132504104607919) (lf 132504104607919)) (node (lf 121509793849541) (lf 1080981565830070358) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177957) (lf 5903624713299868942348) (lf 16175177957) (lf 16175177957))) (node (node (lf 120409073868947) (lf 16107044871) (lf 7969885249331675054128) (lf 120409073868947)) (node (lf 9076653869361651925158) (lf 128657491050586) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330785941) (lf 1103486372243030036) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023607) (lf 7305793435686459179020) (lf 2023607) (lf 2023607)))) (node (node (node (lf 11074084997) (lf 3490077) (lf 7305658333195195957270) (lf 11074084997)) (node (lf 15235063971) (lf 1117009265149542484) (lf 15235063971) (lf 15235063971)) (node (lf 35738356162593) (lf 9150611980239078457396) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 134705744560232) (lf 1826911) (lf 1826911))) (node (node (lf 1695883) (lf 3457357) (lf 8560262112390119358490) (lf 1695883)) (node (lf 1351106279510458404) (lf 8855274910680699322396) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 963883583311200390) (lf 8412697187890150195264) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 128108608643271) (lf 6789149491433807593480) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10256777044238822162438) (lf 112159246352395) (lf 6789167522324991524902) (lf 10256777044238822162438)) (node (lf 3691405347) (lf 119858981978166) (lf 3691405347) (lf 3691405347)) (node (lf 778319) (lf 1053968763756265568) (lf 778319) (lf 778319)) (node (lf 62129856913457) (lf 7231799293808627335180) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 103914654638235) (lf 819754097556504628) (lf 7969885253729721565240) (lf 103914654638235)) (node (lf 136901614297269) (lf 136355548954736) (lf 136901614297269) (lf 136901614297269)) (node (lf 65426780905495) (lf 1103469879971020826) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007277) (lf 675621315348185108) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1630343) (lf 3162411) (lf 8560117995003019984918) (lf 1630343)) (node (lf 125906229502117) (lf 126453166162016) (lf 125906229502117) (lf 125906229502117)) (node (lf 869299194305118368) (lf 7896161326730020814902) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 794713) (lf 5534689829625983565832) (lf 794713) (lf 794713))) (node (node (lf 3288604689) (lf 3473755) (lf 7305739403486046912544) (lf 3288604689)) (node (lf 8707709976289488486564) (lf 8855392004271011168284) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5973254153) (lf 9150666030031676768320) (lf 5973254153) (lf 5973254153)) (node (lf 66528037642343) (lf 7305703361494888349704) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10805764233) (lf 85770967449628) (lf 7453376409769309945894) (lf 10805764233)) (node (lf 1387139475112755220) (lf 119859653066816) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 925773) (lf 1103472077786349576) (lf 925773) (lf 925773)) (node (lf 811091) (lf 6789122472035066576908) (lf 811091) (lf 811091))) (node (node (lf 8117414155484147122316) (lf 100064618610742) (lf 8191246189211708604484) (lf 8117414155484147122316)) (node (lf 105016045559963) (lf 7896125292435443646508) (lf 105016045559963) (lf 105016045559963)) (node (lf 122609976533143) (lf 1103503965234642976) (lf 122609976533143) (lf 122609976533143)) (node (lf 925793) (lf 7305649324896429572116) (lf 925793) (lf 925793))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 7969885233938512265236) (lf 77978150488493595035746308)) (node (lf 12819095703) (lf 105562445185088) (lf 1044953868188581976) (lf 12819095703)) (node (lf 12684992669) (lf 9150404814656219037748) (lf 12684992669) (lf 12684992669)) (node (lf 14564384981) (lf 1103490771766001706) (lf 14564384981) (lf 14564384981))) (node (node (lf 95118293082253) (lf 3522869) (lf 1044917584304865302) (lf 95118293082253)) (node (lf 1035923583015338118) (lf 102265050841116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 55531042021443) (lf 864793389479493690) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139264581) (lf 6051225685288554807304) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 14161207443) (lf 3539307) (lf 7231871364596804927524) (lf 14161207443)) (node (lf 12819226795) (lf 102266124582956) (lf 12819226795) (lf 12819226795)) (node (lf 129207314768067) (lf 1053958868151566420) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545429098538) (lf 7969885227341442498568) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 972878685320429704) (lf 14362402902) (lf 891806192090267690) (lf 972878685320429704)) (node (lf 105015777091763) (lf 126458065109076) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698569875) (lf 1103489670241091596) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 8560054939110678544396) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1089541) (lf 3162391) (lf 7231844335302459260950) (lf 1089541)) (node (lf 10805813393) (lf 1080976069815566412) (lf 10805813393) (lf 10805813393)) (node (lf 12953575599) (lf 963869282746941492) (lf 12953575599) (lf 12953575599)) (node (lf 999920078253867210) (lf 1103500669115629636) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 385035) (lf 3309887) (lf 7305703371390492999706) (lf 385035)) (node (lf 129205167055019) (lf 810733701276532764) (lf 129205167055019) (lf 129205167055019)) (node (lf 1026937276495052932) (lf 8855355995265201438784) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9003056068993060733092) (lf 720650714552205320) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14295474325) (lf 3408249) (lf 7305766427282834440228) (lf 14295474325)) (node (lf 132504104607889) (lf 119858847760436) (lf 132504104607889) (lf 132504104607889)) (node (lf 130305886871693) (lf 9150639020528540401750) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676909) (lf 6493920523659648335884) (lf 15906676909) (lf 15906676909))) (node (node (lf 8043618171440365453450) (lf 16644104312) (lf 8560262124484747264048) (lf 8043618171440365453450)) (node (lf 9076653868811560468630) (lf 15435874400) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330671253) (lf 134700107415572) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 7969885229540465754124) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221601413) (lf 3244321) (lf 7305676347593705472022) (lf 13221601413)) (node (lf 12013887651) (lf 117657073090646) (lf 12013887651) (lf 12013887651)) (node (lf 4362543137) (lf 837769592691966006) (lf 4362543137) (lf 4362543137)) (node (lf 12913148743045081579550) (lf 5903588682303826657288) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1433759) (lf 3375445) (lf 7305658338692754096160) (lf 1433759)) (node (lf 103915728511147) (lf 8486367050803601473564) (lf 103915728511147) (lf 103915728511147)) (node (lf 8486466157489704943750) (lf 9150566950839874437184) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 127008828350631) (lf 7453232278088559411208) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 12282159251) (lf 9328918535) (lf 7231952430489609371686) (lf 12282159251)) (node (lf 12148170899) (lf 128655075131446) (lf 12148170899) (lf 12148170899)) (node (lf 7449731147) (lf 1117021358502264928) (lf 7449731147) (lf 7449731147)) (node (lf 925801) (lf 8559964867118130970636) (lf 925801) (lf 925801))) (node (node (lf 121506572230805) (lf 98965375418420) (lf 8560199078488010473528) (lf 121506572230805)) (node (lf 12953526453) (lf 9150404810258172526636) (lf 12953526453) (lf 12953526453)) (node (lf 122610110882003) (lf 1103486372645683226) (lf 122610110882003) (lf 122610110882003)) (node (lf 1941693) (lf 7010456383720266088468) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1138699) (lf 3309867) (lf 7969849206241004863510) (lf 1138699)) (node (lf 1026919682631049378) (lf 131950724382816) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1597507) (lf 963870382258569270) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 6789068426640514777096) (lf 1859683) (lf 1859683))) (node (node (lf 10805715085) (lf 3318163) (lf 7305766425083811184672) (lf 10805715085)) (node (lf 8707709976289488437388) (lf 8855401011470265925660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047159817) (lf 981896875395989580) (lf 7047159817) (lf 7047159817)) (node (lf 7584161893) (lf 7305739390291907379208) (lf 7584161893) (lf 7584161893))) (node (node (lf 14563860617) (lf 11543085067) (lf 8560199068592405823526) (lf 14563860617)) (node (lf 101716973625493) (lf 128655746220096) (lf 101716973625493) (lf 101716973625493)) (node (lf 794641) (lf 1103483072902791176) (lf 794641) (lf 794641)) (node (lf 2023669) (lf 7969714092754625363980) (lf 2023669) (lf 2023669))) (node (node (lf 2214846487) (lf 1080963975187660854) (lf 8560199085085080240196) (lf 2214846487)) (node (lf 105015911211163) (lf 9150503889449974857772) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798002144061571222) (lf 1103483074781839396) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162371) (lf 6494019607249497178132) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 8560262109091584475156) (lf 1335429)) (node (lf 1318945) (lf 1080969473014235200) (lf 1318945) (lf 1318945)) (node (lf 96111964126363120197550110) (lf 7896071253637961613364) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1794139) (lf 1103500667773452336) (lf 1794139) (lf 1794139))) (node (node (lf 112710479093893) (lf 3211577) (lf 6789122479731647971354) (lf 112710479093893)) (node (lf 1400875) (lf 117658213859356) (lf 1400875) (lf 1400875)) (node (lf 55531042086981) (lf 7896161328929044070458) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603336999258325028) (lf 7305604282303086018568) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1220629) (lf 3285391) (lf 7305676355290286866468) (lf 1220629)) (node (lf 62126769446957) (lf 117659287601196) (lf 62126769446957) (lf 62126769446957)) (node (lf 8634058123378647646346) (lf 9150621005030519259220) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 129758144512170) (lf 8560199052099731406856) (lf 129758144512170) (lf 129758144512170))) (node (node (lf 85231410240267290920763402) (lf 786443) (lf 972870985383084074) (lf 85231410240267290920763402)) (node (lf 101717107859607) (lf 119861129461846) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972254741) (lf 134699570544652) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 7305703363693911605260) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4630585349) (lf 3293463) (lf 6125057705276382412822) (lf 4630585349)) (node (lf 864779649745649808) (lf 963886877550231636) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12819325103) (lf 981883681256456244) (lf 12819325103) (lf 12819325103)) (node (lf 999919527894007962) (lf 1103500669249847366) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 81605370723245044590002182) (lf 3293511) (lf 7969849208440028119066) (lf 81605370723245044590002182)) (node (lf 8633913991695816810634) (lf 819740900531290140) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5839052867) (lf 8412670166292385923136) (lf 5839052867) (lf 5839052867)) (node (lf 61029942616135) (lf 7231862342004387381256) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 99516339626117) (lf 3539321) (lf 7453376408669798318116) (lf 99516339626117)) (node (lf 8855301943827497320592) (lf 128654940913716) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 990904631520952460) (lf 1080983764853325914) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856929839) (lf 7305577262904345001996) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 18143888236557) (lf 918828887084204043) (lf 7969849224932702535736) (lf 18143888236557)) (node (lf 66524816023607) (lf 126459138850916) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002017000365523092) (lf 1103473178237517846) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872496543862660726840) (lf 8560262104693537964044) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1105927) (lf 3195173) (lf 7305703369191469744150) (lf 1105927)) (node (lf 55528894341157) (lf 1117010364392734806) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691389105) (lf 7896071254737473241142) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070879) (lf 6493884492663606050824) (lf 14967070879) (lf 14967070879))) (node (node (lf 1187857) (lf 3490133) (lf 7010555469509138186272) (lf 1187857)) (node (lf 103915728511141) (lf 7896125283639350624284) (lf 103915728511141) (lf 103915728511141)) (node (lf 729159) (lf 1080969471202164800) (lf 729159) (lf 729159)) (node (lf 1044962122311188646) (lf 6494019600652427411464) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 14429905047) (lf 10470088732) (lf 8191183122324250886182) (lf 14429905047)) (node (lf 12550824099) (lf 116560715481146) (lf 12550824099) (lf 12550824099)) (node (lf 13893198023) (lf 9150666049822886068324) (lf 13893198023) (lf 13893198023)) (node (lf 16175169768) (lf 6789095450437302304780) (lf 16175169768) (lf 16175169768))) (node (node (lf 121506840682645) (lf 1116991672963498036) (lf 1044936276002537528) (lf 121506840682645)) (node (lf 1116998273120780468) (lf 7896071249239915102252) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 122610110881943) (lf 1103473178908606496) (lf 122610110881943) (lf 122610110881943)) (node (lf 2015454) (lf 6051252713483388846100) (lf 2015454) (lf 2015454)))) (node (node (node (lf 614411) (lf 3457325) (lf 7453367393773962166294) (lf 614411)) (node (lf 1026919682631049348) (lf 1053967664244621323) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13356277955) (lf 9150566945342316298294) (lf 13356277955) (lf 13356277955)) (node (lf 7181459491) (lf 7969660047360073564168) (lf 7181459491) (lf 7181459491))) (node (node (lf 11879587985) (lf 3391845) (lf 8191237162221244547104) (lf 11879587985)) (node (lf 4228259887) (lf 8634058096983858167836) (lf 4228259887) (lf 4228259887)) (node (lf 58829979639883) (lf 1080976068271931468) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835916005) (lf 8560117987306438590472) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14563942549) (lf 12080734260) (lf 7231916403891613597738) (lf 14563942549)) (node (lf 9002839869819446395028) (lf 117661435084876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 1103492968507588616) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 7231862344203410636812) (lf 2023651) (lf 2023651))) (node (node (lf 4228112411) (lf 963872583899070522) (lf 1044942873072304196) (lf 4228112411)) (node (lf 855787295844155546) (lf 8412670155297269645356) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1777753) (lf 1103500666968145956) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 7231916391796985692180) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 7305739396888977145876) (lf 286725)) (node (lf 10805829787) (lf 918839886160166976) (lf 8560262136579375169606) (lf 10805829787)) (node (lf 12685107373) (lf 981879283209945132) (lf 12685107373) (lf 12685107373)) (node (lf 66526963769431) (lf 1103483074916057126) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 1155085) (lf 3244337) (lf 8191246163922941165590) (lf 1155085)) (node (lf 10847144907794593103878) (lf 1117019160485757030) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161600707) (lf 1116992771199860790) (lf 14161600707) (lf 14161600707)) (node (lf 15772475619) (lf 6789077433839769534472) (lf 15772475619) (lf 15772475619))) (node (node (lf 1812127763) (lf 3408231) (lf 891800694532128800) (lf 1812127763)) (node (lf 4228243495) (lf 1116978477548699676) (lf 4228243495) (lf 4228243495)) (node (lf 120410416455883) (lf 963886874932985940) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957033582820) (lf 7305793433487435923464) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 14563942537) (lf 12885426187) (lf 7969822195638356869162) (lf 14563942537)) (node (lf 34638441930775) (lf 128656551526476) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698586323) (lf 1103463281961631756) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 6789149493632830849036) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1204363) (lf 3260687) (lf 6789095455934860443670) (lf 1204363)) (node (lf 10625612834976808796176) (lf 963882479772155980) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691405495) (lf 8855301945472603127860) (lf 106115691405495) (lf 106115691405495)) (node (lf 1558295504352788506) (lf 1103503966845255736) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 7527046280383705464964) (lf 3391803) (lf 7305649328194964455450) (lf 7527046280383705464964)) (node (lf 90068884532267569981440010) (lf 128653330300956) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 125908377247941) (lf 9150666026733141884986) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909316706469) (lf 6789122469836043321352) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10182981059645083369476) (lf 3391859) (lf 8560081973902582349860) (lf 10182981059645083369476)) (node (lf 11216124835161333678096) (lf 128654404042796) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 42336231399437) (lf 1026938369496318038) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726117) (lf 1044909887723470856) (lf 15906726117) (lf 15906726117))) (node (node (lf 120407060603027) (lf 15436177510) (lf 7305793455477668479024) (lf 120407060603027)) (node (lf 105015642742935) (lf 14630518874) (lf 105015642742935) (lf 105015642742935)) (node (lf 1531272257522401300) (lf 1103473178103300116) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130743) (lf 7305739392490930634764) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630683653) (lf 3277083) (lf 8560027923010472411158) (lf 4630683653)) (node (lf 11208532131) (lf 1026937272333533268) (lf 11208532131) (lf 11208532131)) (node (lf 1581121) (lf 1080962874132398132) (lf 1581121) (lf 1581121)) (node (lf 14832803997) (lf 1103509466550960216) (lf 14832803997) (lf 14832803997))) (node (node (lf 1695889) (lf 3244363) (lf 8191246166121964421146) (lf 1695889)) (node (lf 26941055131661) (lf 7896044218846057807900) (lf 26941055131661) (lf 26941055131661)) (node (lf 127007486173379) (lf 8855401031261475225664) (lf 127007486173379) (lf 127007486173379)) (node (lf 65427854647335) (lf 738665113061720072) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 47832446984211) (lf 3178881) (lf 8560199067492894195748) (lf 47832446984211)) (node (lf 3959857203) (lf 112162400469046) (lf 3959857203) (lf 3959857203)) (node (lf 1695823) (lf 1053967664244621408) (lf 1695823) (lf 1695823)) (node (lf 13503516619794991923246) (lf 666609718046916620) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1279038238836817932) (lf 1080958476085461003) (lf 8560172056890246201400) (lf 1279038238836817932)) (node (lf 1405189058732695604) (lf 136354877866086) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 48934106488855) (lf 1103490770423824406) (lf 48934106488855) (lf 48934106488855)) (node (lf 1121531563521802424) (lf 7969669061156398088212) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1122439) (lf 3260711) (lf 7305739397988488773654) (lf 1122439)) (node (lf 125905692565667) (lf 125351037239307) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557105825) (lf 918834385984782390) (lf 106115557105825) (lf 106115557105825)) (node (lf 794719) (lf 7969624018563054534664) (lf 794719) (lf 794719))) (node (node (lf 2214731785) (lf 3490135) (lf 8560081971703559094304) (lf 2214731785)) (node (lf 103915460010125) (lf 7896161312436369653788) (lf 103915460010125) (lf 103915460010125)) (node (lf 729157) (lf 8855473088855513284672) (lf 729157) (lf 729157)) (node (lf 62129454243941) (lf 765686710825992200) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10134659209) (lf 954848891969896476) (lf 8560145025396877279270) (lf 10134659209)) (node (lf 1387139475112869924) (lf 112163071557696) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 794703) (lf 1103464381204840456) (lf 794703) (lf 794703)) (node (lf 974947) (lf 6051252709085342334988) (lf 974947) (lf 974947))) (node (node (lf 8117288054694580748428) (lf 954863185889493046) (lf 972881980499361854) (lf 8117288054694580748428)) (node (lf 1414162721943142426) (lf 8855301941074556616748) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122609976631447) (lf 1103489671583268896) (lf 122609976631447) (lf 122609976631447)) (node (lf 991345) (lf 7305631310497920057364) (lf 991345) (lf 991345))))) (node (node (node (node (lf 286739) (lf 3227913) (lf 7305793440084505690132) (lf 286739)) (node (lf 10671579287) (lf 981890281211904064) (lf 8560262138778398425162) (lf 10671579287)) (node (lf 12953559197) (lf 1116987273641721900) (lf 12953559197) (lf 12953559197)) (node (lf 8120901717) (lf 1103509463195516966) (lf 8120901717) (lf 8120901717))) (node (node (lf 81000834017446539126980612) (lf 3424565) (lf 8560262110191096102934) (lf 81000834017446539126980612)) (node (lf 127005875298467) (lf 94568469331996) (lf 127005875298467) (lf 127005875298467)) (node (lf 8338874188302428700867) (lf 9150639002936354357302) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442787) (lf 7969669054559328321544) (lf 15772442787) (lf 15772442787))) (node (node (lf 14161191059) (lf 3441003) (lf 1044923081863004192) (lf 14161191059)) (node (lf 11879702695) (lf 8855491083462813499420) (lf 11879702695) (lf 11879702695)) (node (lf 129207314784459) (lf 9150566961834990714964) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925227) (lf 8560172030501967134728) (lf 1925227) (lf 1925227))) (node (node (lf 972865490509791368) (lf 13691347020) (lf 7969876238833885413418) (lf 972865490509791368)) (node (lf 65424633159703) (lf 119860995244116) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134467) (lf 1103472078054785036) (lf 14430134467) (lf 14430134467)) (node (lf 2007253) (lf 7305676342096147333132) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1597587) (lf 3195157) (lf 8191048005539336503318) (lf 1597587)) (node (lf 10805829789) (lf 1026932871938015243) (lf 10805829789) (lf 10805829789)) (node (lf 106115691372719) (lf 7896161325630509187124) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245066955) (lf 134702925987902) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 253969) (lf 3162431) (lf 8191102050933888303130) (lf 253969)) (node (lf 102815948431523) (lf 7527082315773431414812) (lf 102815948431523) (lf 102815948431523)) (node (lf 1026937276964839618) (lf 918839883542921280) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 130307497435301) (lf 7969714090555602108424) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 99516339626131) (lf 3539315) (lf 7453313358275015016484) (lf 99516339626131)) (node (lf 106114751766673) (lf 105565196386356) (lf 106114751766673) (lf 106114751766673)) (node (lf 130305886871749) (lf 1117010363385905238) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177933) (lf 6051198665889813790732) (lf 16175177933) (lf 16175177933))) (node (node (lf 6862900449933387776138) (lf 16107233392) (lf 8191246178216592326704) (lf 6862900449933387776138)) (node (lf 9076653869361651925142) (lf 131956025983066) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112149942421) (lf 1103489670777962516) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 7453367388276404027404) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221568645) (lf 3522845) (lf 7969741119849947774998) (lf 13221568645)) (node (lf 11476983971) (lf 981902375571374166) (lf 11476983971) (lf 11476983971)) (node (lf 4362592289) (lf 9150639001836842729524) (lf 4362592289) (lf 4362592289)) (node (lf 53332690034775) (lf 5460866824533992112136) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1302663) (lf 3490125) (lf 7305649331493499338784) (lf 1302663)) (node (lf 1351106279510458380) (lf 7527136358968959959068) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1035941177349128326) (lf 8486484164185122619456) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608643239) (lf 7010510420318724866056) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 10256777044239291965446) (lf 116557292929035) (lf 6789194543922755797030) (lf 10256777044239291965446)) (node (lf 12282405043) (lf 12214599734) (lf 12282405043) (lf 12282405043)) (node (lf 909391) (lf 1080990361923141728) (lf 909391) (lf 909391)) (node (lf 925807) (lf 7305586270103599759372) (lf 925807) (lf 925807))) (node (node (lf 121506840682651) (lf 864790093561856052) (lf 8191246182614638837816) (lf 121506840682651)) (node (lf 12953526455) (lf 810742497369554988) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038939215151174) (lf 1103473178505953306) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007261) (lf 6051225691885624573972) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1122313) (lf 3195179) (lf 828744802190688278) (lf 1122313)) (node (lf 125905692565637) (lf 128649974775819) (lf 125905692565637) (lf 125905692565637)) (node (lf 869299194305052832) (lf 8043735279319965663286) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 6510288929) (lf 5682263782215928414216) (lf 6510288929) (lf 6510288929))) (node (node (lf 270353) (lf 3490139) (lf 7969822190140798730272) (lf 270353)) (node (lf 8707655931444491223180) (lf 8043744272225569259548) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 860249) (lf 954875277631717452) (lf 860249) (lf 860249)) (node (lf 7584161895) (lf 7969786148149640167432) (lf 7584161895) (lf 7584161895))) (node (node (lf 12416458903) (lf 85771235885084) (lf 7969885243834116915238) (lf 12416458903)) (node (lf 101716973740197) (lf 12885688384) (lf 101716973740197) (lf 101716973740197)) (node (lf 630801) (lf 1103473177297993736) (lf 630801) (lf 630801)) (node (lf 811059) (lf 7010483400919983849484) (lf 811059) (lf 811059))) (node (node (lf 8117414157133615890572) (lf 100064887046198) (lf 8560181070686570725444) (lf 8117414157133615890572)) (node (lf 103916399583387) (lf 918828888426643500) (lf 103916399583387) (lf 103916399583387)) (node (lf 135804653068439) (lf 1103509462792863776) (lf 135804653068439) (lf 135804653068439)) (node (lf 925761) (lf 8560027921910960783380) (lf 925761) (lf 925761))))) (node (node (node (node (lf 1106053) (lf 3195149) (lf 8191246162823429537812) (lf 1106053)) (node (lf 14966579351) (lf 1026926277485690944) (lf 14966579351) (lf 14966579351)) (node (lf 7084401006900703232156) (lf 7084387492795500675124) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16711885015) (lf 1103500667370799146) (lf 16711885015) (lf 16711885015))) (node (node (lf 112710479126669) (lf 3359031) (lf 6051252716781923729434) (lf 112710479126669)) (node (lf 1035927981061849222) (lf 105563585773596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5704884293) (lf 8412580091001303466042) (lf 5704884293) (lf 5704884293)) (node (lf 57731139018789) (lf 6125012661583527231496) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 12013756563) (lf 3162479) (lf 7305658340891777351716) (lf 12013756563)) (node (lf 12819226791) (lf 105564659515436) (lf 12819226791) (lf 12819226791)) (node (lf 8043708269824413548682) (lf 1080980466318442580) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630361895557480490) (lf 8191246156226359771144) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 972878685320413320) (lf 14362435670) (lf 7969903260431649685546) (lf 972878685320413320)) (node (lf 101717107957927) (lf 128657088397396) (lf 101717107957927) (lf 101717107957927)) (node (lf 8043744303020015894674) (lf 1103490769752735756) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147479) (lf 765688909849247756) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 872488965) (lf 3211543) (lf 7305631311597431685142) (lf 872488965)) (node (lf 12953329821) (lf 1080976068271767563) (lf 12953329821) (lf 12953329821)) (node (lf 12953575583) (lf 8412679166894570913844) (lf 12953575583) (lf 12953575583)) (node (lf 999920078253867162) (lf 1103503967650562116) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 385031) (lf 3350935) (lf 7305739400187512029210) (lf 385031)) (node (lf 129205167022243) (lf 8412526031313100505116) (lf 129205167022243) (lf 129205167022243)) (node (lf 8412670172895966150788) (lf 9150503900445091135552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074083391570215076) (lf 6272631650169745866760) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12147925125) (lf 3449251) (lf 7305793448880598712356) (lf 12147925125)) (node (lf 864788446912544912) (lf 12080382004) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121509793800333) (lf 9150666042126304673878) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 6789068428839538032652) (lf 15906480301) (lf 15906480301))) (node (node (lf 8043618172539877081226) (lf 16644137080) (lf 972874283917967408) (lf 8043618172539877081226)) (node (lf 1515577) (lf 15704342624) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406084) (lf 1103466581167652886) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121032793) (lf 8191246158425383026700) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 11074183301) (lf 3277089) (lf 765694407407386646) (lf 11074183301)) (node (lf 15235113123) (lf 1026938371845161046) (lf 15235113123) (lf 15235113123)) (node (lf 106115691421881) (lf 8855274924974350483510) (lf 106115691421881) (lf 106115691421881)) (node (lf 122610245099727) (lf 6051162634893771505672) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1695903) (lf 3391829) (lf 6494019613846566944800) (lf 1695903)) (node (lf 97318390292621) (lf 8855301932278463594524) (lf 97318390292621) (lf 97318390292621)) (node (lf 581701) (lf 1026926274868412480) (lf 581701) (lf 581701)) (node (lf 135805189808295) (lf 7969741112153366380552) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14429642899) (lf 9060483083) (lf 7305739406784581795878) (lf 14429642899)) (node (lf 12550856883) (lf 131953610063926) (lf 12550856883) (lf 12550856883)) (node (lf 6375989319) (lf 1117024657037197408) (lf 6375989319) (lf 6375989319)) (node (lf 7584161841) (lf 675616917301673996) (lf 7584161841) (lf 7584161841))) (node (node (lf 103914386186381) (lf 1116991671687872519) (lf 8560262128882793775160) (lf 103914386186381)) (node (lf 136902151184565) (lf 7822257251347178405932) (lf 136902151184565) (lf 136902151184565)) (node (lf 119311441748167) (lf 1103489671180615706) (lf 119311441748167) (lf 119311441748167)) (node (lf 1810621) (lf 7231817312605183361044) (lf 1810621) (lf 1810621)))) (node (node (node (lf 106507) (lf 3375405) (lf 8191210135125922136086) (lf 106507)) (node (lf 1026915284114751620) (lf 136348502524000) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4765294659) (lf 8486466144289054965814) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 7231790284410349322248) (lf 6913040483) (lf 6913040483))) (node (node (lf 11879456909) (lf 3342687) (lf 7969849211738563002400) (lf 11879456909)) (node (lf 1433647) (lf 9150548916650155622428) (lf 1433647) (lf 1433647)) (node (lf 12101532535097922191368) (lf 1026932871938179148) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 8121032805) (lf 7453313342881852227592) (lf 8121032805) (lf 8121032805))) (node (node (lf 14564139159) (lf 11543863340) (lf 909818391576526886) (lf 14564139159)) (node (lf 103915996881045) (lf 131954281152576) (lf 103915996881045) (lf 103915996881045)) (node (lf 925713) (lf 1103486371437723656) (lf 925713) (lf 925713)) (node (lf 2007267) (lf 8560009903114404757516) (lf 2007267) (lf 2007267))) (node (node (lf 4228128799) (lf 1116992772206690358) (lf 8560262135479863541828) (lf 4228128799)) (node (lf 102816351084699) (lf 7896161321232462676012) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076770979996205891734) (lf 1103486373316771876) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3187075) (lf 7305676346494193844244) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 972858890755178516) (lf 1597573)) (node (lf 35736342749213) (lf 1116998269764829248) (lf 35736342749213) (lf 35736342749213)) (node (lf 11732417495893935570974) (lf 8043645206227906461748) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 52232909840411) (lf 1103509463866605616) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 112711552835717) (lf 3227961) (lf 7010483408616565243930) (lf 112711552835717)) (node (lf 32438747504683) (lf 119857237147676) (lf 32438747504683) (lf 32438747504683)) (node (lf 55531042021381) (lf 954865382027067450) (lf 55531042021381) (lf 55531042021381)) (node (lf 1603338648727093284) (lf 7969687068957837836296) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 46732801187861) (lf 3309935) (lf 7969759141945038684196) (lf 46732801187861)) (node (lf 62125695672337) (lf 119858310889516) (lf 62125695672337) (lf 62125695672337)) (node (lf 8634058124478159274122) (lf 9150639019429028773972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 129758144315562) (lf 8191327221019652587528) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 85232590831888008332066826) (lf 1138784) (lf 7305739412282139934768) (lf 85232590831888008332066826)) (node (lf 135802102669479) (lf 14362083414) (lf 135802102669479) (lf 135802102669479)) (node (lf 1531272257522516036) (lf 1103464382010146836) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986667575) (lf 7969786150348663422988) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1409392645) (lf 3326231) (lf 6789140491931134230550) (lf 1409392645)) (node (lf 1335331) (lf 963886877818667092) (lf 1335331) (lf 1335331)) (node (lf 12819325087) (lf 9150566944242804670516) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 1103509465343000646) (lf 14832853205) (lf 14832853205))) (node (node (lf 1187979) (lf 3342663) (lf 8191210137324945391642) (lf 1187979)) (node (lf 8633913990596238000266) (lf 8486322014807327686684) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5839118407) (lf 8855392024062220468288) (lf 5839118407) (lf 5839118407)) (node (lf 61029942616103) (lf 7305649318299359805448) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 117108525670533) (lf 3187075) (lf 7969885242734605287460) (lf 117108525670533)) (node (lf 1080969475564880016) (lf 131953475846196) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1062962225558880396) (lf 1117012562409160794) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13503521126143666995246) (lf 7453151215494289850380) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 15944730714125) (lf 963864887586111532) (lf 8560145035292481929272) (lf 15944730714125)) (node (lf 66524816023605) (lf 131956697071716) (lf 66524816023605) (lf 66524816023605)) (node (lf 9003002018649834291348) (lf 1103475377260806166) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905775456473) (lf 972854492708667404) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 73735) (lf 3260709) (lf 7969786155846221561878) (lf 73735)) (node (lf 10773132750418740527108) (lf 119855827910746) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115691389089) (lf 8043645207327418089526) (lf 106115691389089) (lf 106115691389089)) (node (lf 14967038159) (lf 6789032397843495747592) (lf 14967038159) (lf 14967038159))) (node (node (lf 1140957193) (lf 3539285) (lf 7231916398394055458848) (lf 1140957193)) (node (lf 97318390243469) (lf 918820092333621276) (lf 97318390243469) (lf 97318390243469)) (node (lf 860231) (lf 1116998268757999680) (lf 860231) (lf 860231)) (node (lf 9076843046387410583718) (lf 6789167505832317108232) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 100615985488019) (lf 10470121500) (lf 8560118003799113007142) (lf 100615985488019)) (node (lf 12550824083) (lf 119859250413626) (lf 12550824083) (lf 12550824083)) (node (lf 14966972619) (lf 9150666050922397696102) (lf 14966972619) (lf 14966972619)) (node (lf 132506990739632) (lf 7010456379322219577356) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 103914654638221) (lf 864791193073483830) (lf 7305793463174249873470) (lf 103914654638221)) (node (lf 1531963) (lf 8043645201829859950636) (lf 1531963) (lf 1531963)) (node (lf 135804250415303) (lf 1103475377931894816) (lf 135804250415303) (lf 135804250415303)) (node (lf 2015422) (lf 6272613642368306118676) (lf 2015422) (lf 2015422)))) (node (node (node (lf 1155211) (lf 3506477) (lf 7969876227838769135638) (lf 1155211)) (node (lf 1368103) (lf 1080989263955099748) (lf 1368103) (lf 1368103)) (node (lf 13624713411) (lf 1026920777310273590) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 666607519023661064) (lf 15504023779) (lf 15504023779))) (node (node (lf 792721505079361672) (lf 3424613) (lf 882793495277371424) (lf 792721505079361672)) (node (lf 7449485359) (lf 1026906483659112476) (lf 7449485359) (lf 7449485359)) (node (lf 99739700883462732043010058) (lf 1117004865827766348) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803303) (lf 828737105609293832) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12416360585) (lf 12214255627) (lf 7305703380186586021930) (lf 12416360585)) (node (lf 9002857884217955877012) (lf 119860458373196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107603027) (lf 1103500665089097736) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 7305649320498383061004) (lf 2023635) (lf 2023635))) (node (node (lf 6375596059) (lf 102263910301754) (lf 7969903275824812474438) (lf 6375596059)) (node (lf 846779546229620890) (lf 8486457131592242069548) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332287348821) (lf 1103503965503078436) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260675) (lf 7305703368091958116372) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155659) (lf 3383707) (lf 7969822183543728963604) (lf 155659)) (node (lf 10805829783) (lf 918839886428602432) (lf 972886378545872966) (lf 10805829783)) (node (lf 12685107357) (lf 9150566939844758159404) (lf 12685107357) (lf 12685107357)) (node (lf 8120901719) (lf 1103486373450989606) (lf 8120901719) (lf 8120901719))) (node (node (lf 42334217805837) (lf 3309873) (lf 8560181045397803286550) (lf 42334217805837)) (node (lf 10847144912192639614982) (lf 1080992560946429963) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15235342531) (lf 8486529194683838267446) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 7231799291609604079624) (lf 15504007363) (lf 15504007363))) (node (node (lf 10134659219) (lf 3457383) (lf 8560262115688654241824) (lf 10134659219)) (node (lf 7449468967) (lf 8855464061865049227292) (lf 7449468967) (lf 7449468967)) (node (lf 129206509478091) (lf 8855401042256591503444) (lf 129206509478091) (lf 129206509478091)) (node (lf 136355080093924) (lf 7453367386077380771848) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14564139169) (lf 12886040640) (lf 8560118005998136262698) (lf 14564139169)) (node (lf 31339772698647) (lf 131955086458956) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916739) (lf 1103464381473275916) (lf 14295916739) (lf 14295916739)) (node (lf 1108019663920054450) (lf 7231871351402665394188) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 1335435) (lf 3293455) (lf 7010456384819777716246) (lf 1335435)) (node (lf 10625756950164884652048) (lf 112159246516300) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691405487) (lf 9150449850652492824628) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610379350219) (lf 1103509464403476536) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 7527046286980976582794) (lf 3440955) (lf 738675008666370074) (lf 7527046286980976582794)) (node (lf 96218878664867) (lf 131951865233436) (lf 96218878664867) (lf 96218878664867)) (node (lf 117111747289221) (lf 7822338327135587500096) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307766132933) (lf 7231844327605877866504) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10537312403) (lf 3424627) (lf 7010591500505180471332) (lf 10537312403)) (node (lf 106114751783085) (lf 131952938975276) (lf 106114751783085) (lf 106114751783085)) (node (lf 5167947789) (lf 1035945568885276758) (lf 5167947789) (lf 5167947789)) (node (lf 15906726093) (lf 5534689831825006821388) (lf 15906726093) (lf 15906726093))) (node (node (lf 120409073885339) (lf 15704580202) (lf 7969876242132420296752) (lf 120409073885339)) (node (lf 135802505322663) (lf 125358956118106) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307530437) (lf 1103475377126588436) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023655) (lf 7453313345080875483148) (lf 2023655) (lf 2023655)))) (node (node (node (lf 9463472261) (lf 3375389) (lf 738672809643114518) (lf 9463472261)) (node (lf 11476967587) (lf 1080980467862077524) (lf 11476967587) (lf 11476967587)) (node (lf 35738356228145) (lf 1116991671688233012) (lf 35738356228145) (lf 35738356228145)) (node (lf 14832738461) (lf 134704670818392) (lf 14832738461) (lf 14832738461))) (node (node (lf 1302667) (lf 3342667) (lf 891797395997245466) (lf 1302667)) (node (lf 24741897609229) (lf 837755299040804892) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023044291) (lf 9150548936441364922432) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 6272640657369000624136) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10256632915856606773254) (lf 1105931) (lf 8560262117887677497380) (lf 10256632915856606773254)) (node (lf 3557187619) (lf 116560447045686) (lf 3557187619) (lf 3557187619)) (node (lf 647243) (lf 1080989262411497568) (lf 647243) (lf 647243)) (node (lf 1974385) (lf 5903633720499123699724) (lf 1974385) (lf 1974385))) (node (node (lf 88521223397525) (lf 1116987274916986924) (lf 882806689416904760) (lf 88521223397525)) (node (lf 106115288719541) (lf 131957099724906) (lf 106115288719541) (lf 106115288719541)) (node (lf 47834326425623) (lf 1103500666028621846) (lf 47834326425623) (lf 47834326425623)) (node (lf 9187586568371679461560) (lf 8191029990041315360788) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1237127) (lf 3309863) (lf 7969822184643240591382) (lf 1237127)) (node (lf 125906229436579) (lf 125353654517856) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115288670369) (lf 8855355989767643299894) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510338081) (lf 8190984947447971807240) (lf 6510338081) (lf 6510338081))) (node (node (lf 3288473609) (lf 3359067) (lf 792721502729797664) (lf 3288473609)) (node (lf 130303739076749) (lf 8043735265026314502172) (lf 130303739076749) (lf 130303739076749)) (node (lf 860229) (lf 8855491103254022799424) (lf 860229) (lf 860229)) (node (lf 66527500755045) (lf 6789194527430081380360) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12416376981) (lf 963856091224653852) (lf 7305793449980110340134) (lf 12416376981)) (node (lf 1387139475112869908) (lf 116561118134336) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 925775) (lf 1103466580228128776) (lf 925775) (lf 925775)) (node (lf 974931) (lf 6125039685380314759180) (lf 974931) (lf 974931))) (node (node (lf 8117414157133615939732) (lf 963870384875814966) (lf 8560289153779092930622) (lf 8117414157133615939732)) (node (lf 105016045559987) (lf 9150449846254446313516) (lf 105016045559987) (lf 105016045559987)) (node (lf 118211661586583) (lf 1103490771094913056) (lf 118211661586583) (lf 118211661586583)) (node (lf 991329) (lf 7969714097152671875092) (lf 991329) (lf 991329))))) (node (node (node (node (lf 548883) (lf 3260681) (lf 882786898207604756) (lf 548883)) (node (lf 12819095707) (lf 105559559241735) (lf 1044946171607187530) (lf 12819095707)) (node (lf 12685058221) (lf 9150638997438796218412) (lf 12685058221) (lf 12685058221)) (node (lf 8120967257) (lf 134701315375142) (lf 8120967257) (lf 8120967257))) (node (node (lf 95117487743109) (lf 3473717) (lf 972859990266806294) (lf 95117487743109)) (node (lf 127005875364007) (lf 98966515908636) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 9150666024534118629430) (lf 1613893) (lf 1613893)) (node (lf 8634112179769926238370) (lf 675614718278418440) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10403111059) (lf 3457387) (lf 6789149506826970382372) (lf 10403111059)) (node (lf 12819243183) (lf 9150666010240467468316) (lf 12819243183) (lf 12819243183)) (node (lf 129206509461699) (lf 1026937269984690260) (lf 129206509461699) (lf 129206509461699)) (node (lf 61030076604459) (lf 882780301137838088) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 972878685320429716) (lf 14228185172) (lf 8560172049193664806954) (lf 972878685320429716)) (node (lf 93696104730989123407855654) (lf 14227865684) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134419) (lf 1103473177566429196) (lf 14430134419) (lf 14430134419)) (node (lf 2007221) (lf 7453250294686092181516) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1597603) (lf 3227925) (lf 8559982887014198624278) (lf 1597603)) (node (lf 106113677910173) (lf 1035940073541779532) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691372703) (lf 954862083492184116) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245066907) (lf 1103490773510832196) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 385041) (lf 3244351) (lf 6494019610548032061466) (lf 385041)) (node (lf 129204227498147) (lf 7822230220953321111580) (lf 129204227498147) (lf 129204227498147)) (node (lf 954875284410613892) (lf 8412634137495366893632) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9003074085041039229124) (lf 8191075019440519381000) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10537312389) (lf 3252619) (lf 8560118002699601379364) (lf 10537312389)) (node (lf 132504104607917) (lf 116560312827956) (lf 132504104607917) (lf 132504104607917)) (node (lf 112713566560397) (lf 9150611998930776129622) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177901) (lf 6124985642184786214924) (lf 16175177901) (lf 16175177901))) (node (node (lf 8043492070650799079562) (lf 16107044875) (lf 8560181059691454447664) (lf 8043492070650799079562)) (node (lf 9076626847213796245654) (lf 136354072559706) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510599237829) (lf 1103492969312894996) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577781943) (lf 7969876222341210996748) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000375941) (lf 3178785) (lf 8560036930209727168534) (lf 10000375941)) (node (lf 12013854883) (lf 981902375839809622) (lf 12013854883) (lf 12013854883)) (node (lf 35737953509409) (lf 9150666023434607001652) (lf 35737953509409) (lf 35737953509409)) (node (lf 105784551419033653416149022) (lf 5534653800828964536328) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1433735) (lf 3178833) (lf 8560027928508030550048) (lf 1433735)) (node (lf 1351104630041640972) (lf 864776896805077020) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1035945575395639430) (lf 8634058116775067467840) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805324288199) (lf 7231871349203642138632) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 84023517546408279781031942) (lf 117656804573195) (lf 7231916401692590342182) (lf 84023517546408279781031942)) (node (lf 12550840499) (lf 125356540198966) (lf 12550840499) (lf 12550840499)) (node (lf 5302214727) (lf 1117019159478976608) (lf 5302214727) (lf 5302214727)) (node (lf 7584210993) (lf 7453160222693544607756) (lf 7584210993) (lf 7584210993))) (node (node (lf 86322065875085) (lf 864790093830291508) (lf 8560181064089500958776) (lf 86322065875085)) (node (lf 136902151184567) (lf 8855247897879028072492) (lf 136902151184567) (lf 136902151184567)) (node (lf 103367511432038939215151126) (lf 1103475377529241626) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007229) (lf 6272586620770541846548) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1188959098322862084) (lf 3244331) (lf 7231979443291280621590) (lf 1188959098322862084)) (node (lf 125906229436549) (lf 128652189450336) (lf 125906229436549) (lf 125906229436549)) (node (lf 869299194036617376) (lf 954863183003811894) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6510288929) (lf 5903624711100845686792) (lf 6510288929) (lf 6510288929))) (node (node (lf 401425) (lf 3162463) (lf 8560118000500578123808) (lf 401425)) (node (lf 8707709976289488486540) (lf 963856088607408156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 729097) (lf 9150539935839179931724) (lf 729097) (lf 729097)) (node (lf 8121032807) (lf 7010591485112017682440) (lf 8121032807) (lf 8121032807))) (node (node (lf 14563942551) (lf 1116978478555529244) (lf 8191246172719034187814) (lf 14563942551)) (node (lf 99517816152213) (lf 125357211287616) (lf 99517816152213) (lf 99517816152213)) (node (lf 7584096333) (lf 1103475376321282056) (lf 7584096333) (lf 7584096333)) (node (lf 679987) (lf 7231844329804901122060) (lf 679987) (lf 679987))) (node (node (lf 1302559) (lf 1026920779659116598) (lf 891820485741428804) (lf 1302559)) (node (lf 105015911276715) (lf 8412634126500250615852) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076798002144061571270) (lf 134700912721952) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 794689) (lf 6789149498030877360148) (lf 794689) (lf 794689))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 8560181044298291658772) (lf 1138821)) (node (lf 14966841503) (lf 1053947875249963072) (lf 14966841503) (lf 14966841503)) (node (lf 1564735) (lf 837768493180338228) (lf 1564735) (lf 1564735)) (node (lf 16711885013) (lf 134701583810602) (lf 16711885013) (lf 16711885013))) (node (node (lf 112711552868493) (lf 3408183) (lf 6125039693076896153626) (lf 112711552868493)) (node (lf 1035927981531652230) (lf 112160655638556) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6778626117) (lf 8855301948771138011194) (lf 6778626117) (lf 6778626117)) (node (lf 1603338648727339076) (lf 6272586614173472079880) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 14161240211) (lf 3244399) (lf 747687705479266340) (lf 14161240211)) (node (lf 855780697969082534) (lf 112161729380396) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 8634004080183119200394) (lf 1117009263874277460) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 129207851638955) (lf 8560181037701221892104) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1269787) (lf 14630838362) (lf 8560199070791429079082) (lf 1269787)) (node (lf 105015777091751) (lf 131955623329876) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 1103500665357533196) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 7010555458514021908492) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1409359877) (lf 3227927) (lf 7969714098252183502870) (lf 1409359877)) (node (lf 106113677893777) (lf 1117004866834595916) (lf 106113677893777) (lf 106113677893777)) (node (lf 105015911309471) (lf 8855401024664405458996) (lf 105015911309471) (lf 105015911309471)) (node (lf 999920078253801626) (lf 1103509465208782916) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 385055) (lf 3547567) (lf 7969822186842263846938) (lf 385055)) (node (lf 6862972516324592599178) (lf 7527091322972686172188) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1026937276964839556) (lf 8043735284817523802176) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9003074085041038983332) (lf 6493992579054663139336) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 14295408773) (lf 3473785) (lf 7453367401470543560740) (lf 14295408773)) (node (lf 1080969475564880044) (lf 125356405981236) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130305886822541) (lf 1026940568519573594) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856929895) (lf 7010429357724455305228) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1286173) (lf 810742500255236140) (lf 8560289146082511536176) (lf 1286173)) (node (lf 35737953558581) (lf 16107044960) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406036) (lf 1103469879702585366) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121032761) (lf 8560181039900245147660) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 13221666949) (lf 3293473) (lf 7010555464011580047382) (lf 13221666949)) (node (lf 8338730055520019054755) (lf 1035945571099918422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691421873) (lf 9150422830154240180278) (lf 106115691421873) (lf 106115691421873)) (node (lf 14967070935) (lf 6124949611188743929864) (lf 14967070935) (lf 14967070935))) (node (node (lf 1695919) (lf 3424597) (lf 7305676353091263610912) (lf 1695919)) (node (lf 103915460059301) (lf 9150449837458353291292) (lf 103915460059301) (lf 103915460059301)) (node (lf 5973270597) (lf 1035933474257371200) (lf 5973270597) (lf 5973270597)) (node (lf 1108013067185963206) (lf 8560036922513145774088) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 12282224791) (lf 126452897726475) (lf 7453313359374526644262) (lf 12282224791)) (node (lf 12282388643) (lf 136351656640566) (lf 12282388643) (lf 12282388643)) (node (lf 7449731143) (lf 9150621013826612281444) (lf 7449731143) (lf 7449731143)) (node (lf 925745) (lf 6051225687487578062860) (lf 925745) (lf 925745))) (node (node (lf 121506572230797) (lf 1116991672695062580) (lf 972878681964478520) (lf 121506572230797)) (node (lf 16711622837) (lf 8855274919476792344620) (lf 16711622837) (lf 16711622837)) (node (lf 122610110881991) (lf 1103500666297057306) (lf 122610110881991) (lf 122610110881991)) (node (lf 134156258083004) (lf 7305604288900155785236) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 221195) (lf 3391789) (lf 8560145016600784257046) (lf 221195)) (node (lf 1026919682161262724) (lf 136348770959456) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5033730115) (lf 9150548930943806783542) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 7305577260705321746440) (lf 7181475939) (lf 7181475939))) (node (node (lf 10805715081) (lf 3514795) (lf 7305793446681575456800) (lf 10805715081)) (node (lf 3288719403) (lf 981870487116922908) (lf 3288719403) (lf 3288719403)) (node (lf 1663051) (lf 1035940071327137868) (lf 1663051) (lf 1663051)) (node (lf 8121098345) (lf 7969822176946659196936) (lf 8121098345) (lf 8121098345))) (node (node (lf 10805747849) (lf 12080701492) (lf 8560262118987189125158) (lf 10805747849)) (node (lf 9002857885867424759972) (lf 136352327729216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716473472877428752) (lf 1103489669972656136) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 2007251) (lf 6125057699778824273932) (lf 2007251) (lf 2007251))) (node (node (lf 6375612447) (lf 1116992772475125814) (lf 972885279034245188) (lf 6375612447)) (node (lf 855787295844221098) (lf 8043735273822407524396) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 9076798002144061472918) (lf 1103489671851704356) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195139) (lf 765693307895758868) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 8560289130689348747284) (lf 1204359)) (node (lf 53328528793629) (lf 1116998270033264704) (lf 53328528793629) (lf 53328528793629)) (node (lf 11732417495893935505438) (lf 864790090944610356) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1558297154224275530) (lf 1103489673193881656) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 112711552966797) (lf 3277113) (lf 7231844337501482516506) (lf 112711552966797)) (node (lf 58827831877675) (lf 10469769244) (lf 58827831877675) (lf 58827831877675)) (node (lf 117111747289283) (lf 8043744288718243676218) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474425541) (lf 6051252706886319079432) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 46732801122309) (lf 3342703) (lf 8560054952304818077732) (lf 46732801122309)) (node (lf 11215908654132681342992) (lf 11543511084) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1679437) (lf 9150666041026793046100) (lf 1679437) (lf 1679437)) (node (lf 1062978719843958954) (lf 8560262102494514708488) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 85232590957989897410068490) (lf 15301640203) (lf 7969822198936891752496) (lf 85232590957989897410068490)) (node (lf 105015642841255) (lf 128657222615126) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531272257522515988) (lf 1103466581033435156) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2040055) (lf 8560081960708442816524) (lf 2040055) (lf 2040055)))) (node (node (node (lf 2483134469) (lf 3162395) (lf 7010501420816051503126) (lf 2483134469)) (node (lf 2617548835) (lf 981901276059746388) (lf 2617548835) (lf 2617548835)) (node (lf 12819292335) (lf 1026919677798645812) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 134703462858822) (lf 14832853197) (lf 14832853197))) (node (node (lf 1187975) (lf 3490121) (lf 7969876230037792391194) (lf 1187975)) (node (lf 8633913991695749628042) (lf 8855256896282189807644) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6912925767) (lf 9150539929242110165056) (lf 6912925767) (lf 6912925767)) (node (lf 57731273252903) (lf 7453223270889304653832) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 117110136348821) (lf 3219847) (lf 8191246171619522560036) (lf 117110136348821)) (node (lf 1080969475564863632) (lf 136351522422836) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1062970472097464460) (lf 9150612001129799385178) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110620845065368920025317422) (lf 7969660049559096819724) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 18143888187405) (lf 94567328907308) (lf 7305793459875714990136) (lf 18143888187405)) (node (lf 1405158271937331252) (lf 136354743648356) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1761367) (lf 1103483073842315286) (lf 1761367) (lf 1761367)) (node (lf 136904835801273) (lf 8560289126291302236172) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 188423) (lf 3162407) (lf 8560081966206000955414) (lf 188423)) (node (lf 10773348923200854310916) (lf 119856096346202) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691323553) (lf 864791190456238134) (lf 106115691323553) (lf 106115691323553)) (node (lf 14967038111) (lf 7231754255613330292744) (lf 14967038111) (lf 14967038111))) (node (node (lf 2214731789) (lf 3359063) (lf 7305703374689027883040) (lf 2214731789)) (node (lf 130304007577765) (lf 8412634117704157593628) (lf 130304007577765) (lf 130304007577765)) (node (lf 581641) (lf 8634103152771341254720) (lf 581641) (lf 581641)) (node (lf 1108013067185733798) (lf 7231889363602151653384) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 118209782145171) (lf 819740903148535836) (lf 828753598283710502) (lf 118209782145171)) (node (lf 6863008549520194945170) (lf 12483035194) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14966972615) (lf 9150666053121420951658) (lf 14966972615) (lf 14966972615)) (node (lf 16175169712) (lf 7231817308207136849932) (lf 16175169712) (lf 16175169712))) (node (node (lf 121506840682637) (lf 864791193341919286) (lf 7969885257028256448574) (lf 121506840682637)) (node (lf 34638576050203) (lf 864785692898099244) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441649815) (lf 1103478676466827296) (lf 119311441649815) (lf 119311441649815)) (node (lf 16510599358) (lf 6789122476433113088020) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 1269899) (lf 3522861) (lf 8560172038198548529174) (lf 1269899)) (node (lf 30239724199971) (lf 1080989262411497483) (lf 30239724199971) (lf 30239724199971)) (node (lf 14161584323) (lf 1035927976699232310) (lf 14161584323) (lf 14161584323)) (node (lf 15772459235) (lf 5903633718300100444168) (lf 15772459235) (lf 15772459235))) (node (node (lf 1204243) (lf 3457381) (lf 7969885240535582031904) (lf 1204243)) (node (lf 3154468903) (lf 1035913683048071196) (lf 3154468903) (lf 3154468903)) (node (lf 99740291179273090748661770) (lf 9150611993433217990732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803301) (lf 7231979435594699227144) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14563844233) (lf 12214951990) (lf 7969786166841337839658) (lf 14563844233)) (node (lf 9002857885867424645268) (lf 13690994764) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107619411) (lf 1103503963624030216) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 7969732107153134878732) (lf 2023603) (lf 2023603))) (node (node (lf 4228112407) (lf 1053944576715079738) (lf 8560199086184591867974) (lf 4228112407)) (node (lf 855786745484361882) (lf 9150539918246993887276) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5973401685) (lf 1103509463061299236) (lf 5973401685) (lf 5973401685)) (node (lf 3285391) (lf 7969786154746709934100) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p40893 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e561228274a727157c37040bb81de152c05d4825904a02ea98cc54726314e4607c938f8042006c03852eda64e0232418c91b1061208e02e80bb00ba208c497883725d94e3606c80f501f607b2482c05d00dd1b1e363892512094d569aa8228a6f711e49bd530da61a02ea9c5c2ff25c1230e49f88c2a713020418580d88a33020c28c538786620362987c0bb261e052228ec0830a394e16034830d01b14e0e1c58866a703031419e537f806a0232414c82901754df602e8148a6f71c3c2815379883208929bbc81f01754b8e9718284924b25044928770a6eb091c179537380ba00e4037441b87be106a9b8c80d11094dbe2258324a5e307bc06080d30e8610843a384450679219e02e931d11e6219c141800d000a4bc298ec05d102220ec98e530da61a0a22458c91b11614db6160833490874c44421487391e621ca9b5c27726d3091c17748bd916a22f295fd2bf267d4c9e99380baa6cf091c1384821904202ea9b2c0f506694d8e99c8224a6c30e5c236535f848a4c1a9aec24504e14d6e082814685430f7c15053598afe193431052d580d24b529abc079054122964a088a4a6ab4c44429535391a222d440e535181ea0b7419a532f80fa03d416e932e900b2014468534f861a0a429a6c5f902de17ba9a5c1672693058c23552d5861a4b529a3d31110dd4d160b183ac904f209c05d48d5928223529a1c34506cd4d061a283e2a67f0d141b252d981e64b62992c0f1264921ae49e886aa67b090c361828aa67724bc431533990a62036497880ca6070184981533780be02ec987814ea66b2204192531981de02ea451c943114521b643693190641205649f8814a6674b7419053318d324ba63b892e911f14cbe02880a0a63f01e40308243263e0a8c430932d927e21b2986d30d10c54cae030931ea65307c40dd80bb01164c9e40f893d10254c9603e804701414c8e023804903d5201605d880510514c8641180ba917324bc45c531f84860a123fdc05f0ffd1fd602f80e70176207c41187f50ff6202441b931d80de000c0a3531b809648da443c88701754c6649f8882a62f04143ff531580be051a989d30f01751ffe3ff80baa62324bc41b530f906e4c3649788228fff1ffc4124887904e0c8e19188019002221a96cc07d03b24b62985c05f06c60efc0a38899106724f4419530980be00e407292db80de02ec96d8808a60f0c5403483970521211648d8844907308d423847ff8ffe20e40a352ed85220e040a3485fa5da217a982c1f9028d4c0e01b806ea60324f442f4841927e210297fc7f525fb213c11352fb80f20bdc22780eb25f3089497bc0bb25b6213a0d8c07f03614bd60608334a5e720e448d8864a5e3051c03792ef90664bb649e8808a5d72144416c93f10594ba64a1892284f7020413d524981064922973c36300860972972c80110cd242e4a0890aa5c7219c05d8801104d09ee18982ba84e709cc00d827a836b01fc0da52e184860a0a0dac10f03694b7e18f92dd8176220496dc93d103d4b6602780a0a5af01a418a92d5848a0a42969c069062a091414952d1803a4b3e0178270a59b01fc0da52ada55a228a965c78d0c221f12964c24f04a21e1a944c40d0c8e4a22963c15b075d4b1604a8542a58706640e052c18236063295fc9331117250444552bb8f1e4aea95ec799097e173295dc34d06f14ae63d28789079e1f1295bd24d00614ad62038131256522564a18894a5671e241a783d706f14ac6119813303cd4abe3c685830c26191409985b6a55b250c44452ab8f1a0d3c09c8378a55315f42cf52a78c7e1f5a493c9270ee1212642488d7926a235a473c8e71286211a952c79f0fb923b608a8786900f201c473861e915723b447b88aaa547234c950c94311cd4a7e3c486fd0f814a7607d8334a53706641f252998c424a5e3b888e9126a249a94ac5cd2527234c46fc94311bd4a469458786a51f2124446c93511194a36199832b01b14a2e015802d0d1d4a2611b809503d1489e3ba9226a50f10343eb528586260ada941c31105714a063218731094a14e293fc7270c7e143429c527d8bfe49ee2bd859ca4f33ebc16491a6a4ef092412383fca4eb0fe41fe92738102091c18982b8a4e3091c16b82b6a4df10ac1fc526d8bd6178c08c45f7890617da935c0830ab6120c28e5269a4ba137478952678642499642f893d1101498e20283fca4c3030406286610f5217d292fc40b0fad497627684db1e2d494692192510be9496e03584cd0f5a132a92cc91b1071495e26692558d961b3c3c3525388060d3c1bb45ed842a17b43d58160a4a31ea4921524f81960344018524d8492092c3c3524b80d6156c26552498aba1472923c10d0b2949163bd87810be5490e10586608f8f1e843e348ef927a23ba920c0bf019a08ea91fcbe7080a32623e4c7890f9148f63c4879f0f8948ee069823aa473019407c8070a46f0194038523581f6119c19e52338252098c01845f78106156c28a45f18bee1df42f8523180d611ec266522f8b1a163c3c2877706ee48b61378267006148ae2f285d3031d48a632384130fad489e20692258c8e1f5a911c24d056d23ee4a088faa4431e143be820d041e0eb290fc4f90c49487608b81ae9a0f341c68a86011a55341e302860b1a0d486e2c385890061486612683110531485e326857f0c3d48562b5857119f9) (ReplayFast.packedGroup 6 0x5842ed8194a8a3042410281c70359513e1398411289b09cc13a835106f1512e23d85eb27c5512607180410a4e02329f8c72527e1511e0d681b1022e18caa22c5bf0ca1510e35e8944a7571a349d554418fa61d6aa1fc6450fad50f617087d6a8771eac3ed5439890e12143c3543788220dda9adc38b26b64bcc1415435890212baa19c45f047550c623287d6a85f07743eb5347a68e0a92a16c30f066950ae18780fb08be0cd2a14c64d044d509e11f937310be0a0aa12c34d06ed21ee43d82caa7ef040c9fb54238abe134aa10c54b11ed507e033821301b1507623087d6a8371c9c38f541988b6110a97ec83325f9505e33f86aea82b1c8c38e5413913e2172a08c049246d4e66033939888370e0c20d53d781ba4f5aa07c3032641503630d819ea817085c221540988261cbc178540788520362a02c6850e3d500e39687d6a803041c0b053ff806e24129fec6b909994fee113808b27f3205442853f780860d8c09053f5890212ca9f9c38726094f9e2af93e6a7e319fc38f53ef811204849f6c82f102d4fae1c3930525e60a229f4c7510e814f9e2f584d0a6734ce411353e588f6175c9f1c55f09950bb6176938aa7c30d141f053df8e8e1c129eec52701154f6e1c08442a7b3190c2db53d7806a24129eac5eb09954f4e3368226a7a30db413b53cf82924f36979828aa79711ec25753c9805e12c29e3c7890fad499e17c86bd0e96499c14253c582924f0e419882aa78317240a753bf91ee4bf29dec55f24614eee0db8140a77316fc33047fd90621ff29dbc47b09a54ed62df86b909a54ece32187d6a763200c44453af8f521f6a176c865113e0efa174c2ed0fa60ba2436c2f710da0a8a9bfc7270e5a2f1a1d8c38707614df635584b291cb2394494537b90664c129bbc10503e2205c4098819262220fc42a9315033608941c083dd088a110a9b7c08924ba205a99ec6ab265311ec259531f8e520bba986c3210fda0c7a984c1dd03be1f5a240c48108fe1e1a173c05105ce14dc05242e585ce0b92978c90525de4c12976c5370fad225644a888890df497443752e3a5ca204448252698afa12542ce525d901a24121d8d38b10ca496498243a987521dfc1d8482380d2208a05dc0ef0175495e2ac92f0a46701d4976494580c24b8a4a1c0612619250606f9328927f01ac92b493d83e64c2249ac13524650a8603c82a0925f0bec9b7492d80f64dea495c0632679249e3719268828f07cc0a3407180d601c2490c1f326f9247e03a937e923b0bfc98f491b89de49722f6c0670bd9066e03b819a85070184141408d80ea0232151c0790545067603b819c833f01dc0cf408980ea022227fc07b09fd130603184c0850f0184143428b80c20a2a142c06105090a260308288829f017c0a7414980be05220a5c05f0295053602f814c89fb01ec27e450180f61402045c07501150a9603c82a48a0701ec2814915926a249a471c93511c523f649a88fc90ef250443b47f9925e1fe244ec92f113920be497882e91ef24f49bb47f3927a1fca460c93d122922de49e88c0912722dc449487f916e21fa426c8b71099239647b88e491b723dc46d48cd91ee233245fc8f7117d212e47b884a921f248448749079242241a465c921119523fe49088fe9007250c40149099286242245ac8b5123d23d645a88f491a322d446848f391e62472450c8f3114123c648d88f0913f246c44f4855923621523fbc93f0fed216e49f885a8fe325143f84771925a1dc2494c92b0ee1248e49487709007248c3b840139006004a3fec7fd00251fe63fc80128fef1fdc00947f38fe6004a037c0e500ba01ba9c5c06127154c16082805f26094ac632292b0a75b07c49d6534f80d24d3a965c7a325954ace20192b2a557100c955528381024a0a942c08125091f1e3c487c6a4e30204938451581061452054c07d0151029603e80a48d631e2c358437b8f1e0dea1bec78f06f90a4603482908a2f020c28b451b8106146a14cc06905310a560348294852701a4149429780d20a5a15fc081057d0ade04082b68573020415c42bb81020aea911c08124450af604082bc8f831e243e045b78f1a16da266c06b099905860338160814701f405140a180fa0282053c07d014d1abe3c586ae8d6f1e2c35b46b38f161aca35ac78b0d6916f63c685bc8b731e342dc45b58f1a16d22ddc78d0b750de63c7837886ff1e3c1bf43778f1e0dda3e1c7890f851f163c487c4a43b01fc90e41af80fe06ba0d6c07f035906ce03f81b2899f01ac26744d180d61342265c06b09954a7e3d0929ea4a71e3c929524b8906492a9b1c04b24714866034921885cb0b943eb406fa6c601ba9d6c077020606e40cd53ab8d1600c2456c93d115a108243dc88f124221ea981c0e726054ea620582ea83cb1cc43eb41e383ca1f540f1483780ee0f7c1828243054a21bc497883726b54e9e02380f1246d4d6e0fd806107164d6a467c7eb0451207e35584b0817702ec2a58667103e24f442788cf04520c6c2bb53a5907622cc21144d380d6134a459c8f311654b86073886688370c1403081fb0836218c97053a38faa11a29d0c38710cd218e431892f115d231e45a88c6a73f204c41fc93d107d4c661c38b42a5ff03ac03d93190cda4bfc40f41478202051a9cec7ed04514c2e080930aa73704240185399840e03629cbc1530231)) (q (ReplayFast.packedGroup 6 0x4a4c2cf557f89f21c52ab9c59f29870d9c9a5c89311b93d762c2863893ef08d40f449e987a609c21c8d185072227a41ec89b493d34614063802502c255c44da49df8c42178632587de872317848c28391004a031c0b080c9088627a44ef895c93db1bfc3e049e9aae255ea4efc16d02ce3d722f0d1850722260401280c702c202f403f8417298627a4ab981990bc21ea411d957f13ee18543ef95770bd605c40b389ed2696277c1118e9109c242829a5c419130d27de4fb8419143d178620b8025018e05842f080c7004a05848c2934b136955f6205807d002e0204013925f2af351b417855758e5e0bba454c90f115155ce4b08971083218549a58962a987009406391e102c14d2e1ec957693d329844f48615083255dc1ec8a0ca13323fc34b4fcf80fa020403f8f59213206fc7e751e1810601fcab75195853e29ba84ec08301021c727f0c7d526953db637889b09ebb01f403f8f6d1eb917862f085db0fbd3db6ab98fe1037a3db27aecf5d213927b603e807f13da3f628c2c7e7133928269b18470940f1e3ca6149eda14606fc7b148958fce284a1c8c981004a031c0b095752afa55e45048a072af2031c4c08143019201f403f8417088608d40f1811b02620e443f389ec87230e443f389d287231e5c1a483b906ce22541c84a07940e43262068a17846a11aa504c07d00fe1f443e981e902c607aa503c083255e020403f91850f1e104409883790fae1e0c32386410e3e1fa45048a07141a285c27c919523c20f7c8645185ab02461495787e9141328243058a12ab0356044ef83bd139556061dd83b9139d55fe509841913d94616040807f216e46141ef91baaafb01f403f816d02ce078aabcc025018e55d40b09579046a05b4abb957b943e1fbc53b5579804a031caba816100fa01fc0f18167136a55de3d187c4aaeb01f403f816902de078a7e9c7d508e13d767e981bf1eb955ce0dc81bb1e6d3dce0de8f72aae31e8c30a87c4aadf162c32b863aaadb031c05e823aaad70c441268292aad34bbc98a534581f6559c122934f0f5e0c3419a827108be11941a6934506f1559e186955aaacb014c05255639722125c5bc476b8eca1dac2e653bd8be64ef42fa556191460f82129c25304aa1e1aaafc78704aa0ff2aaec07905ee209aaadc24505251fce030823f0fe5556607d84670669555e2a984790d861302aaac105261d554e28b851d2aa318fca76554f80f6154447b554d8cc61942aa5c0f505aa0292aa4c20f07e606b2aa3c0fb04120362aa2c0fb2a87082c06c51c389d2470aaa0c7230e3154fe18582d12a7b091c15b553b84120c3c22f8442aa63019ca9854ad8b1652b2a9cc6770d3554de02c93f4aa6b148c2908f38aa671c843938514aa6301ac2f8552f806a148c045552d861e110aa95d259101e2412a94c0e90a8e4c3aa93c70f0e815496040831301b1548e93585f72a431c9c38d551f822a0fc4a8ec65725993a3e08081051e513a2e747870f1d154c3e02f930e908707e40cd88430291546e162824326ad546602c8030aa2f1a1ca8ac7af0f0d218e180824307160a2c4318420aa270cb42058735012e0bbaa88c0d7018a4e3c149550f8ea20c92a86c20d021e0582a85c5d729c7157c2684fc78ab6538a7e2cfc51f8e175c7e1531383e64c4c0a65509869a10441bc5507841e0fcc1898442aa0b0fcc94255038f4a0f2c3e2550185c60cfe07a80a4866f0cfc0618336a9ff10941aa83f6a9fb191c04f81eca9f72cf459f86f1166d53e61eb8378a09b45641c2904ca9ef19d434c54f58af617f42cf53318cea4cc2a79c13106f153c609c83d306f153be3d286ff0f8553b62c58634a9d704240d654e98b0a16d2a73c7230fad53961ec87c4a9c7120c26644b78e561d8a256c4ad003a12daa70c0530a5e537e23e84aea92b1bfca4a54dd91260d92a6dc7830d69536631e85850b6d535e1a783fca9ab235447d86970ed61672a69c5850b7553461e9837ea99f069c0f554cd82b61ec42fc54cb8f620eb2a64c5830b71531e487871488ff1e0435886af00b211fc25754c58b0616daa61c4090fad53061a6837aa97f242443a54bd894a1ad2a5dd2ad268552e63d8815b075952de1589262a96b19fc38c54b38c7e143431954b18c8252b2a57c7b102b6184c2f954ad834e18d2a55c683006152a647488d70b3d529e09e85baa94b1a0c3408030a9471614319538786524e1aa50c4050fad527e09985b6a93b04740e2549b90fe0b3aa4cc2b10e35525e0c081e6a92b19fc358549385620fdaa48c32f0ebd523e1a283e4a91b091c15c548b80f601e4a44c6770e29521e397925ea90b15f431248bb8f521f8a45cc061117622e4972932100120a12a41c07b0aa623daa40c07d01e60362a3fc01904e151f63239289081a036403e81e8a8f71f4c3ea8538a8f318fc31c547788f6132aa3ac22527f2022285ec053014541d61b9805504ed409e81381f920e9409ea3a9027040242f2a3ac1ff03f6080c816507583fa07ec83a4f9785fa0c247cb5473807a017c06f946f028e51c64198812a8df06fc044546d8f1e1e2c13b546b8d0a1c62a34d469235613ac8d2546989b213848d35467808e028aa32c58b0c65518e106810f03595186317921ca8bf1ea43ee545d861e500c19c545b822a0d3c0d6545981f2515e0269236a8ab07fc1c59314a8a7) (q (ReplayFast.packedGroup 6 0x15ec95e849901a2033403286972a121dac54084df24fe19847855115abbe17ec5208a6314e2185424c86fd0b432944534857b257a4a4c2d04a83abbe0f0c08d87bd0dc617ec03580690fd629045318615093229442bd85a111b2234c47f88df0d2e4af433989e38dc229a21e1c3c32bbe17ec01180151cea12cc37d86ff0c2a26642b88a4712ef29c45418a5912bf15ec95e929329e90f0e22295df12be18544f183c312ed27ce407889f078925de06880cd00d601a4011801509be13a48b791670cc212cc257960b0c7e1aac503911506c625da1e1c03701d21ecc035806700460054482880f113e0f0c1c396070966137c274907893c7257c0358023002a581c25989e189be13a48df495fabbe019c0328023002a18540c589ef046a257c4f08ef092bf27bc0338065004600544af89e11d0d257e4f789f30f120344066806500460054aed895f0cc23c2c4f0d6070965257e0348065004600544af8387070a3b3c76684af08b24a9a4afc95f13c627ac08e856913922784b07c63f140d27ce034806700ca582c4f78ef11d0e3b3c1c395db2c0e27ac2b4857113c21cb44f949ef80d601a4033806509aa3bcc7448ed1070e576c4f1960713dd39d60358e752c1b137c274900c9ceb01ac0328a7d9cee135473a49f380ce019452389f314fa126477883871d0d26b637e89acac0f581c4cc560b8046005435384b2ac130e2c4f852098f4a0f3c3e14f2380d60194791920909e23c52791c4df09ba3c8a901c7330fad3c7603580651e3a137c90156078dfe26b62b889acabbf577c91e560587b248f2b01c7a52c030f443e255ff80d601a403284db09de3b42afed3b106c957ee51e94f6abf301ac0328f210d863c4aafbc06b00ce160c2fa54fd882653f2afac06b00d21b7aaf9c4bf1d1157c620187d6abdf0b4419a55ed8856100423655eb8c821f5aaf4d34b2685579e034806708720d541d955e5a5261672af1c32f04e15786399826b29b7536c1bb49ef893227baaefc3d91305282e3f78a0aabbb00540108277081e09d2472c79911ca4af24c1c9990fde260aaedc06900ce10c41d455798f9e55e2aecc01b0521575e3d89438abab0be44a255d38f021e1412b55d1857e0ae41aa95c1880a0fe29cfc0e303fa06f430e93dd273e5702ae7c64103d9573611f95cb860e0a12ae4d24f0999571e368955aab8b14bcae1c47d0a2950ce07d9432a5f307d422492f8ab83040c0de819cab7f1eac3ee462f8c5e4b32a8ec42b2a3956f69648290a44b101c91255bb8c3a067aadcc2030612108aadbc1f9020a053aadac05f0402209aad9c0f303920282ad8c58d2b5f122c3c355ad85fe0a2a48ec1ff029d0c7603d870f04862514142891d10d20c7445a873eab5712ac02a86b4ab530744a7555a7921e23aaad2c9091111568e3cb87910fce1f943f48c8319b610c43ee54ff880253fa349c8891126200c49d86930f754a660348293004e0362473c34903324a620e1c62111ce070aad0c4010fad567e3d387daab3b160cacdc7b10f0d542624c94df8cee1a5a3b3c7670ed255caa6ec3c92a1150162c586331f8e17e28cac2092a4946164668900a2271ac4357805929bd44462098735013e0bba856c05301514106041808128093e1e0398f87205b1fac4ce4f87ab1e26c2537c79f0e0a1f0a535d14b22ae1c3c8af4a4f8cee290e34c8a3da9ba240a515c07d01021ccc13582f09403185c3e249fd80e6563c50087eb13f901ce0398980944b0e148884a218e6212ca4dec6850e4101ce8c28073136925fe3d387dc92d3105c3ee495393b604744b848e188120dda039d5872ae201ca3f8d12920820e1c889407391c201ca14ec79f0fb501ce4fb80732b0e1fc44bf8391053a3d74965895312d10a760399587053a55c44b4429d93ee01ccac387f112fe0e4414e957112a7032c063807f149e19844a9429dab0e1fc41c8807d0052005cace89bd147a0a745128087092a12bc510429d8c7e0a72510cf4b1f460e1c7c349f78f3e26fe32587da931b148c2908f4a80e701cc2df88e18196031c3cf88e1081a01f403f864113ed25b63d087c280e71e7c0394953833242e48168387215901ce03985bf0196031c470c6610fb51fc60648027052101ce4bf91852b0e0e44041807f1eba1e7c4df86370c72192c2bc89750f861f1414e80731442290a039c29d088a2634039429d810601f40148017053a15b6041807d0e6214fa039c5fb0f3a0d24041808112da01cc2b68a6b257a238449286750cf2299c9f88a6e8adb020c03e8029002e1bec14ec4b30a7501ce4a9808300fa01cc0148017010201fc51584af010e12547af8f8b1e963eb40fc85470ada15ac14e88f70fe126feac3879f0f8a17ec7ae897f0f3a0d2403e8029002e02043e8863f095e567c4df896d148628ac24a80870af6566c8ca8f8aab3f18fc4c64a218ad228824c6c56913195676ac39570a13b1c8c84e559b810602049f8871f14ce19ccaccc49b125324a4acbc8db0b39565639587d69fbf191c29f4fd19fbe3f440dd8f34ab271a64ac8c8ff111d563e205807d01020cbcaba558d86860d9aac5c74311e6209aac4cfdb03763cb2ac3c3d91fbb46144da4fcf8cee1a627b4c29f01023f3c7b481bb037a3f727b4cfcf00fa020479881b91ed156163998276ab0713e430f4f5d810601fc31e8f5cab03) (ReplayFast.packedGroup 6 0xa0427484ef06e215942b4857300d601a40338023002a00841c48957072612cc8f48e7520f2459c0c3810121ee248441a9259102a203c9b99303226a46944a5827492af0344035806700ca184c2c18f1d031a5364928439387261e2c2df84e909e213bc035806900ce005401091e923d639d483c91ed22ce061c2ec85d3020243dc490883524b220544079373260644d48d286a10f0e0db4138894b85820b7448f8faa87271e2c2df84f109de01ac0348067002a00841c98f2322e2421c90290170bb2174c0c381012206248441a9259102a203c9b99303228246bc352878706da09c416082dd123e3eda1c9c6910b7e0f0c035806900ce1aac4a581870726412c8698ff1006e0404a9589208b0314d4a1e4393830e1aac34f878b0d2201ac033801f004216047e29035210a410c01b85d90ba608fc9b987871012202c41f885b04c20d844ab907107260d7c1ee83f1275a40a24abc05b03ea0c144a3c94711ed16060c3878b0d2216fc035805b12ae256416089f126e644fc8668feb0bb2174c08093030f0e24848908835102a247c5178f7d226653842c0807b227528be06780cd0726116c221834f07b527c60358809101620cc42d814900060034080825f1fd5256606780bf00d625644049373219a3fac9819121066a0f3422d8a5522652566035805b004220cc0a4814d000e0404082838b11ee3f5c80582ff2a0a3fd24abc187019a01ac0ff81f903e643cc85091010bb2174ca8f8786929701ac034806700ca0054841916d2026063489e8037020208fc9b98809101620cc40a885b0292515412f81f923be0b04861845d2b6649047d981b701151b06286871887130a0427484f109de0dc42b2857307860e222c0c38b060a4c4a1c4c5bf00d6008c00a818102f248148f490ff0b0212cc1c484b08b03019c035908303e601a48b680210d221aac89e803926e608fc404880b1066216c490814d04be001c082838b058224f486191df05fe54148c84389abee12943d6870685030dc42b483c300d6019414085fb0c1e18243368603146e296c5248ea90c8605e4a6242818ae215a41b8806500d63c5436080691da2019c74485650ae60f0c06880cd00b6008c7898181030e39dc754810103e6255c2df86190cc2186c2c2863d0b76252c3ff9321104220a41c488c3116a3c643a087430e1a19e414088e50b021fe427e803d1e2239842978516929701a4035806512963b424abc06500d6019c74481f3020201a4768930f12970c1c78c46c180ca01ac6bc807b00ee252c4ac8f111d361cb431886c486e315c41e18a790ad20dc4360495180460054396872b09611b0603284dd00d2137c76b84631e4a1d6c361872d145d118e3d395f486e3135426f84db0aca15c41e180d1019a01941b88f091de23c2c23186c10c261982360c5850c7a06042dd446380ca135403384df1d0e136c7848619030e06042df8ea71cea07cc0808149107623cc03280691d9e3c3c18386c30e850dc626f85650ad215cc1e1806900ce0194011801515160dc425784b30f16118c30c85bf0d823b2c77c8e85148a27bc32b86c51d3225360fc95548d830dc41e184630c3215cc2b284df0f5216fc011801509661be434f878b095e2a2c0c387db0ba6195c3c383410d8a19c4034806700ca3a8473f8e910d8207e4aaa83071d651b16066801f035e489496646c180f601dc4ab894d12a2521436086c50afa4a5a0eac63f019a007ca3c853f03aa06b2231c023002a0dc425986f909be136c1e1806500d23b54afc87e715090dc654584df09b615942b9857107860344066806700ca1e342318f1d1d1a3bdc88a866129b218f43eb929306e2579cad48e9d00ee07e403480651daa016c79095f9060e562a1b8c37100d2019476a80671d1a05e475689f11e0611541ed49f1882e0e2c52a897f097e27c2949c06900ca3b540338e8d0f561e9c3ec95f92c123c0a88ac7a92bed295602d838b060a25249894463951616bc2d88a5509be0f0c23187e70fde2872231c78d0fae033405f8065003e0054ad084630816103405081ad12de39b67588e6f1c9a06ec7364eb19d62394c0de8e909d6306fc0dc8e5092df1f9c4b74a8384b61a7252ac4d509be1e342b285690ae6033405f806900ce019402d801f002a3b2c7428ef10b62169c2d78e73148a295454189ef151656843eb840b081a02840d68e5d1d3200f40de808b03f24c9a545c023002a1cb435384b0950715c41e18a7894ab019477c85690ae615c41e18a5514f31f9c5454a558c2601940338e851ce604043c6859701a20334330818b248206dc52a8e5d007a295e04593ed02452956068802303ba07243eb8639148f1cb43918516948b019403a807b129639742978ef4929f4c3c309894e93df0c1c77e49ad93c23bca4c7c57b0cea23924c1c57b2bca4af24bbc06b00ca3bcc26e8efa92bf01ac0328eb109ba3aa21e1c98307b2577c30b83c30b431e7c3e143c392be1bfc37d83c30236577c30a898f0b4229042b88a468b43577c2fd89770ae216824c7c4e913dd257e1e1811b150644544d695df0c2a0f0c08d8a83222a17ec4c78a7914aa257c522498f8786577c30a811b15064454011801509661b8c4c785692bbe17ec24c85a511b2234c47f88df14ae19d434b4a818af64af252bca57150228ba93fc40b065e11c2540d5df0bf6)))) (q (q (ReplayFast.packedGroup 6 0x17247f580651cf2295c0338e6b0402147c02d8575100a03b473b4805900a15da2bac5751fe139e603a807b1c9a14bc73c4ff180ca295c0338e6b0402016c84b88289fd7199c73bc1871cdd02ee0ee8a37071201ac8c180bb0cce061c7f240bb80d6019473b84f1202e3fc43df80671f8608042a580e900b6008c00a80bb235a4c84414880d11a23fac258851f0aee1d1c3854feb8d5647aa05dc06b00ca39dc27890171fe2152c0338fc3004600540c38fe5017612c43558955127a3faa05dc06b00ce3f0c0328e771fe20804074864b00b6147c31f80bb1e7614bc80886332a9e1614404839323d74dcc7f540bb80d6019c7e180651cee3fc4100854b01d2016c03a80351052209491988d110aa02ec2bb82291ffa1d1c2228f22a35f08fc1414ff180d201ac7f88307203146b6068806b00ea01ec79d95c52021460e0ee9171830228da802c0cd003e4b3420381ae9e432374449836a936726cc52ec7e71331077651b806b00ca07742d88e7309be40120eec3891e4229740328a3709be39cc0bd8ea50cce01940338e850b9208042aa8f1d1ec21f5c0ee8e99020a052441e909791ea1942790ca37071201ac802817b21d6199c032806b1de63c848755085ab461eea52ecf61146e0e240358023002a1f442d784af0c7e14ac362908509be40148e490b50c3a05ec52e866721d5421603287d1004600542d784af1ec218fc362852b1ce63bd474c861d02f629743338ea4946f0e240359015146e05e484b908509de43fc8b7c6671331425e0bc9096a27f039c17c88f7261e20240018904a27720244824a3780d628dc26f84ef202528de0358065146e39da80ac06b202a137c27791caa18b13a4717509789be136c325953100ce01947568e8d210f199c2e48a50a10b192ca98806b00ce01947548f130cda3a242e18a50a0e3090c4a2504bab221a72814c2ff2655405603580651de6136c77b500b9d3610140d6488390b6220a7e2c4d71dd53ede99d82849f6b1e7c3e04fa583e608a27b0c023002a3c963c6878b09653c8e06780bf06793c86011801509661a44072806b00d2019c00f84df09e241948e7915503e60e4c8958039047e4dcc405880f10b62154130822706c24eea78ec023002a12cc39884ae9e33137c8754f0b89be43da73ed33926e539ee371806b00d224cc47d8e71945e1b82545c7e914e92a1603580692bfe45b253cc4ef2279298e27784f12409118e377846314d10e261c4899894af01940348e71060e39f252ac7bb100624c251bc4db1cf528ce3d386e0945f123c339869f0d2e298a4b7c8f30e85256e33e86b092af1e043bd85f4917f22fc49c494b8e161c2433e86b49283033c05f87590e161ccc19c492180ee250236fc30527051b6e36f877b0db5231632194c4903f1cd492f45d983e6425a1c9c023002a4df21c4c3c30fce26ca0eec0cd003e00540e895a908060502007c3c300d601a403380650046007c00a80210ae60dc40078e211de6455483291cd09de13c44f091cb239e077480285b10c3205ec25985bf0bb2174c87586910d3e1aac0f98787225600e49b9823f1012202c419885b12420534130810507020e2c1b090b506be0fc48dc41dd801e01ac1b880651de613bc8e589e109e2019c832806922aa15942b485730ae20f0c066811b006e04040ee8809101620444198815105a2004a2a91b907123e941c9818b286607240db90b5024607e42cb81490b7e18621c9c06700d64194032811b00d2455405f805b002a467417c832105820294050852f239201ec47b81f90316072485a438980ca01ac7798037019a0084045891f036e06fc0de82c121d642d4a82943323060b148ce41dd80ca01ac77991cf23963884011801526e644ac35595dd096612c41c981d58b5e1f5a007c37100d6019c4ab800f1f860754842400f87120f0c2b885730ad20dc4140895703ba18640c384f10aca0344066806b12de39d480a90171fca169c2d786610c36252c40f800f000604147eb8631202213f492e88c4903f01ac7f28023002a008451793731fd61aac13a881f29fa256a517c61b03e601a40358ff100b6202441f819d1fae18c480c9011060e520a502c6ab05ba09d24a5c78d019a01ac00f81b7044628bc79d81bb1fae18c40d68a33129610045024a33872614fa517c0cd017e007c00a80a3014214bc29b9479294206b24b7c389078615cc2b483710502255c0ee86190b2e061c27480cd017e01ac00f8015006e04040ea910123d607cc2d385af12b23ed44b781b70372028c862852f0c6606ba4b7c06900d645bc01b80cf024620bc4188853101e08949b99303088a44fc9a891ac92b306fc52b41d585020e241e185710ae615a41b8895703ba18643c6818701a2033433085850c7a16ec0ea894b07261f5a4a5c023002a252c25841d583aa1f9c51b41d58fa6161431e85bb017e00544ac896f0a5e028420281d492df01ac29f863112de27c64f890a1037a3dc24f8c1bf03723d824acc7d3080e0754318852f03c5077627484f109de0344066806b00d2019c0328023002a38ec78e920523d2420c8b69013031a19844c480370202536431f84b32c161aac89e93731012202c419881528aa477c22e92410fae06dc0ee808b1f65255e0bc828109de0dc403581810ce243fa4a5c78b0fae1cc43958a3287271cb453c43898b7e) (q (ReplayFast.packedGroup 6 0x20244058811260220b442d8801024a29e411f82850d72379c29a8537064212cc348825f058250bc05043219bce02fc00a8597094a048c0db80a105824f7c1904de7817e008c00a80a3095e06dc80549e980d6298a4c4c06b14c6269c08080e7006e01ac54293031012202c4198815105a216c0928a79131213bc7d94989847e008c00a89890592147c12f8691096126260358021011602340de8a3705820b144c490a52a0a446a092c01500420e4c35582770b2e0d8409249a780d6019c2779082932f061c1714089859202224c4c06b00ce410c899810128a921be171804500d6061c43740d180d626240688f612189262623380cf00d639ac248896589d213c48f64491819e02fc011801512a20cec39a873309610346035811b092203440c38a6281a3061c068806b0046005443784af0962536434f85150e32269c4c4899709f213bc8fe486f89de13a48f4449188ce033c06680bf09221f5caac84130475124606680bf0c8e08ea171c045017601ac51f90eb2022437c24882e3131215a44cc42e390de0b8c0358de70aea14d480b486f80d6379c06780bf002a0284052864709e2440c2ba8759067112460358067206a040403490d3006e016c01180151ee201d406e886f12ca205c044808b0582147c4f490cd26e608fc40587f7105a124409190f7210f165c25749e9819e02fc00a802113d125960358f7101ba259280bc4e921ed21be0358f7101ba019c81a806921a600dc0db89f110de43cc0ff86de90df007c06681ad07ba033c05f806b08b6552486b936d00d201ac869824305fe03744379356a02302ec0358067147e40d4080806921a60114066801f26060be4404886b106651548799011036e405c7b889f12a9206b486b83dd2a35405e05d8045147e01ac80881b700d2434c981881110020be407380bf002a0284160930ca02301ac03390350202046c03490d326062024419945521e6202c42d882d102a00dc091859700d201ac86980e7019e02fc0118015004213a42788f0b22060e4c25784b3219a147c348823f0116097c7b882c1058614d405090d7056e541420381e6a017165c09149558ace25527f8c1f300dd27a64f483349e2b25043eb4f118046005431f8e9b8b5e12ba545c63f0a7d25ae2b3896a949b2a2c5084a3f8ace26624fdc0cf019a0fac22149f98176046c03380650315259601b925c905715ec4724565860e0bfc8c9446380d60054010946d1bf10116032806b00ce3a2405d8ef308c6011475481f302020524988885301da159c11381b7037e159473045678cce003a2b2c0ed00ca01ac0338e8903e604040a4883b100249640348ed1017e016c00a80a105821594770882b05aa15c42b38eeb12aa0be4412456581da019403580671d1207cc08081492622214c41a932d00d23b44066801f00f20bfc121930f26ae15941ee8227035a06e474d482b817e005405082c100d201ac0328ed105aa3bac17c80eb06410b9e0df80df011501160358065008a061c78941cb8f620eca022c0cd017e0114304860d03960b9c11d83d914e90b9e03280670bf64b020e5c0450b2e008c00a806b00ca166c78284af0a3e3c7430480671d12040408d80cf036e191c1738e61007a20ac0e58e9b03d607e42098149106a205404580e1202120ae032806b1cc2046c75481ed01be3c520e5c06500d635e40e587d685cf008c00a84af0c8e3c74034806b00ca3b440338e891af2538404f8f1100f6151c2ba8eeb05f203bc98781f303f23aa4ad98e9a808b019403580670bf6046c066801f201620ac73080451d3606bc0e4818c808b0194035811b201620ac73085fb1af202fc00a80450146028439a82e712ca27e45268199294227ea4fcc735118a28fc0cc94a113f1259603580650a6a139478242e792ce23144b2404580ca01ac0338e89020207e40a48835105a20ac73085fb023606dc091804500863c1475e818d017e0b9c032806b1af24c22415c06500d6019c744810110563a6c0fc93c51fe120ae01e806500d6019c744810100d23b4406780cd003e06bc96681b7024620ac4178833102e51540a48f01015a07cc1f980891d523b8416082c520235564775500b8bf601ac03394d9147617c432583c3149329043078a489fe300f40de81229fd701149cf4f1580ca01ac0338e8903e604040348ed1019e033402d8f15044e214c42893111082051ca2a83811e02115422183dd07d64eb474d4f1580d601940df8e61019a02fc0358065003e00540db81b92016028273ac1bf27f5256601e80df12b122fe35784f58f0216ea231c06500d63bcc0338e891cea3c4c0c38ea922de01ac03280671d1239d478985bf0176046c06880cd1e2a0f0c00786610c3229d42c2863d0f2a16ec24784f50dc6118a27ac7bb117e13d273ac5c30aab180c30383c314e902ee2aa80bb00d6019473a8ef31d4f13547784e75817645c473a4e799d4e13547544e7780d6019473b8f0509ce3c5a73bc4dd1cdf13547864e6b8eb248d236ec06b00d21eb436e455589d2155251bc2c90119155626f80bb146e01ac8df81812019077632788f5107902ee51b8023002a155425785b1017607741c4806700ca184c0c384df1cd6421c737455583ba28dc0c0855494af01a403280ed1d4115d606780bf283a50f419a4555871202ec2aa81dd146e019c03284df1cd6) (ReplayFast.packedGroup 6 0x1552067c06700ca003c1908045147e137c0c38e7e8113191c0f6405b837e0222021c6430b75008e2be859c802b00f473a4013847e5752007c38901760404190804500d201940118015030e0b8c49b8f610976003c03a8085007a038c02180130fa216bc78884af07261b1428f86471d6225ac0458ea11d563a7c40984790fe5004e05d804507120c840c382e3097624dc007804301c6021403a85491ec2019400980cf0c2625544f48ea300b6080409240cf804600542578f1d0a7d016e190838905c6184c140898880871374034806500b6257c76b8f1b0a4609fa009c0e3019e02fc03287bf1e2a1f4c2308335132e0b04207852307b63aac1c09472801f011405d832107120b8c49b84bb09ba15247b0818700d201940078a571d423b4c72b8ed70ace01ec12f87bf002621bc764401384be019403481871d42278c0f98f61020202fc034806500b600544a487ff0452089c1c08445089606dc0dc8ecd01463a544fd92ec801f011405d832107120b8c49b84bb0a92061c0808023002a003c2df86130c2a12bc28f801303e603b42b3814914ea20f446887e50aed004e080806500b63aac4af807b08f20e4c74f8043047e004c45e852c801f011405d832107120b8c49b84bb0a923d840c3810100ca28fc7558e5300f6097c4c4800f0ae215cc10085c914b24c3c4a882f90aea3a8a4c4c389126e0c840c382e3008a257c3df84dd0bf6294453a84bf0b961eec53487a71cf5255601180150a3e15a42b584b114a229c437c84bf14d114b6aab8eb284ff00f403a810103e6037c13f82e6897b186c33044bb926e0e240118015097612bc2588613008a12f45138a230b92003a25ec06b00d215a42b58a5114e212fc53486f90db512ee49b8f6105c60c8428f852b0a5a14bc4aa941d1312279c4fc427f902e205498884bd029202e425d827e93cf02ec01e89371ec20b8c1c48321030e038c4cb895f03e6279a4cbc03d283a033c06680bf00ca007c3df87d7066a0b04209840f080a02341ed81ad102e0e049889473132d27e617183890642061c022806900ca016c7298e570a9203b42b381f31e461d1c40283071cd12626a0e80cf017e019403c80751cb21f5c169833492ab24dc297838905c60c840c38065131201d44aa8e52931324dc297852b0a3e0e241718321030e011405d811b019a019400f89891d46394c2a4895f01de049410081f91d5e3a44318900513df07b40d74125807a01940348ea105f2040402d84bd246620b416481251d3d262649b852f0a3e0e241718321030e02ec0808045019a01a4032805b003e07cc4f48e571cb61524076856705f226244a485c9044e399c0db8eb113d718c40d749e983e602ec01e80df13cf159c73a49e385fa3b624d3c3e924e1265e9828e90931307cc075930e92ef09c435a44bd906a12f4410494f8702541a4a4c853109e4c4447b84bd897a05224a3c1bf1283037ca3a493785c60c841c48e770f7e26ca437c9410ae912462ca8786871b06fc0dc8f62871301141908a5d071a0e2432585c92a62296c1ec8a0a871b29d41e1864b0b9254c45284371804600541b89115095d0dc603580670be2231432583c3149218243068a748643011405d806700ca005401082e31d0a040480a84d50a9225dc7788371040217241c68ee7064200f40218e5d140a3ae2190c86f0922019417180bb00ce3a140809015008a152426a8ef106e208042e4838d1dce0c8441a882d13f225dc0348ecb00b624dc1c98eb9047e1fdc23c8ef50a5e397407189ef261d24de03280671d0a04040348ecb019a02fc2cb8123036e08ec22f861307523bbc1c589e690df019417180bb00ce3a140809015008a152426a8ef106e208042e4838d1dce0c8441a882d13f225dc6b98023002a12bc25885970b5e1a9c35594311d72010c09181b7248112461908835105a0b8c032804509aa3bc405d80671d0a040403a8001148a397428f8de6871b01940338e8500d23b2c011801505f203bc987894f148a147c257437185c6019402284d51de225dc26e90150bf601a4765806b00ce3be41b8838d13d60ea43ec8efd075e1b0c3c189e2871b0f0c53a80651df2019c74280691d9601ac1c5838d1dde1eec49987d911f63bf43618e7114d10c861718065008a1354778897709ba40542fd80bb00ce3a1408080691d9601aca2a8eef01a23be41b883c314ea1f6477e86c314d21b843c18a2f075e23fc4f58937071a1eea13fc03d00ea04040f982e701be205c40993110ff223dc13f931485c7137c022425f8046005429a8e9a83ab019c0c840d1840217240a4404580d6011406889e1008a01ac06881d509e2473a0eac04501a201ac05d806720ca03a4034915500b60c848e682010a9607548ce82f92606251c40441d581a2011405d806700d6419408082e304be03a419091cd0402152c4378e21019e033405f845f092208ec0db894902924c542df83810886101c0ea8023002a12ccb03861892930114068806b017600dc033906501d2040441a9259105a203c09193730b2e0e4c895486f80ce01ac832806922aa016c1d491b9060a0e2c4a487fe8643192c007899884bf02ec03380d100ca046c0c840d185c6011405d806b01a2265c12f84ef2355097e4cb886f1ec20b8c05d8045006e01ac05f8023002a039c4d38101131227a454282f92606))) (q (ReplayFast.packedGroup 6 0x1ec40ad85f2a92b1bf43e1548b8dfa51d61e887c2a8df0b1ca44546786860edc1b2546186860edc12d8364a8a725dca1951858a52461434d543d8fde2ec2a1dc3b50b4150ce9ee8516a85f223447e83650d320ed437187c2a803014405453fb86860ee41b253ed891256ba9efc6ff0eb54df612d849b26f925de017801d12ed4f7606b80c5278b0cd43af4977891611f44bb53bb895e1ad29d6c05101454dbe9b7939f8fce1fa4567539b8dc61d6a9c1c8db0b494df64fc91850a51497661887e7185d3b3692e87e71d994dbe58287ef15ad4d7665a87ef19f94d6e1de8b72a6af19f437c86b0a6731dfc51a4f15823a3c52995c4830ab6145a989c187075d4c363d48786a6131e84370516f818603148b752ed818a1472970c6ef17754b061dc8b54a54f020c2da85b708fa4e6a951c643094e529a949c40b278d390e30786071a5127d64fa83b7001d277650e8e4313b94a0e94187eb0fca345a941cd150fce347a938ceaf1dad33ae67587ed0fd21fbc6aa4ceb99d61f9c3f28cda99d733ac3f58cdca4df19e47b9525d99d21fbc6a95251a4a21f9c3f48c1ea4a3311c3f78c26a4830c2c15f5235803a09da911c22d01b147f624786e329bd47ae21c919ca35b1dcc3ed519d8f561f8a8c1c7a70cfa1b828b8c8db120145be15f802f0a3944ce106810f035d4456499888b11aa0d9c3b7859ea20710ac3f050ebab621472869cb75076e2d52866c03106ba249e2c787869237249c48d50c58afa5214951859ca14b0fbc3ef50a38cea352a84bc3bd1791410e8e18ef6a02f126471950158ee61f5a808d4c711d5402e102846c945f28bc0c95005a70e0bca7b9c915121a1c527b1c2470d693d8624c927c9e473c8c3f687ef18893c8e60f8c258fd63092790c6091865354626586e099cf339c3f787ed1aa1339e66c87eb19cd3c761a189149e370edcac64f1591265632788c4a904db09b435a4ef9840a0362778c05905e53bbe30c8ee7a46e063276bcd170fd232e2766c7e919b13b2602f93129d673c842d24eb184460702757c7ef0fce32fa755c24d06220afa751c0c301820afc01581ac9d431e7c3ef4e9f840a08ea724cded0cce3922721c3b9001d37ae72186630cda37aa74dc78b0fad3a5630585fd1871390e6f486671c853a463eb87730fbd3a1610a945294bb1cac52e45d18f2a174202dc0eb00b5005606f80149cff1f2cabc4e7b8422547273bc0ef2a1d218e0ff88629ceb152caa64e71860a4d6a735c2f925c1298e07d8a6286431ca41904a37807e28da734c1fd2b75399e3c6959c9ca7038c9ee4de7861e551a421c105108524be01e946e85430c04150492d81d624ba2a7c54f125924ae181892a931718f44c54a69849e29a24a4c059129113f62a384fc950f08444f54a85882253ca12fc0f504bd0b9e01e82e694ff0f645004a7b881253c2536c641295929963959494828f017c0a3407181f201c248fc0dd123d28d6200926e94630d3c5424a2d8e4a52d2317c2110c5d0b8e36682e2934f0c4c4d34a2b881e28aa4e2c13129b925e61ec957090fb0844a3048758622488a2b7c77d0fb90b3e43e87230ade1c9453f897910ea01d403d80790e520b3c4e249c185720c2c3b049738a32145c2c2847d0b7524463e887db0fc21df41f9863490fb25e42b789af10fa24444b9887c93771f4c3e881a70c6a1e141fe4911922221d243ec87500f601d403c8a8713761cac53d82cf84b60b3c4e0887c933f1fbc03749738e5601d403c899f12e6379c4cf825b12e5244603d80750e661cbc53f948b1222270646684970a5126ee543872f138115be2b789789337096c167498b834e24da489c245052115be43a856f133521d643a8731131521d643a8a2d0e5a29fc3f58a6490eb01d403c887514da26ec3968727150e2714a45825b2936244a4ddca6d00ea01e451a89bb0e46096c5188de7859e52fca454a6d8e5e1cd451a487590ea25cc39a898a94530d541d5487580ea01e412d82cf10ea2424a4587eb14521c9c5364d0188561f72546c4312b7d2a1620183f694f30c3414b4a758056006413b4a69872a0a52531c467047529763e8872d298a12b252cc2450529295e1c391ae94a319fc39286b0949354cc38d4a458f0a0eba520c04b26b928fe1a7840307f128bea008194944f090cad64a238f52162c32b85ee9417195ca764a0580aa05022e8c57b0ba21804ac049fba3a6476c387918693f3126ca9c45d18c0215ec2e8438d871a3dcc85149e98de626224f3c4df12c9264e3d7867d0dad249e4c9892693c703e419e499787fa0b4493a491b9326246c78f499389be298a4c4c6f7177d25ae68d849b1a0115d601a85748c5f045c317495fa5e605324aac23f060a0a0a4a8c0f128cd252616886ab1287091c13a49378b0a18d2437c0e30a9a48ca3ffc78709021fce344803089fb11dc29084fc8d8b093494145c1860a0e0c4a1457581ba4dba2b3c0e512091556a1d84428a5b103caf044bb87ae1f0a1c9c7270d16142c38c4389951a2a8412d8a8e86e30dc465c860119b90dc62fe8605197d0c8615882ea85c71dec3ba878125920a06186829284ff08fc141826110b6218212fc2d5024b014c05040cf803a132a05dc0bb1482181451d40bb8c16180452840458d86572a007c0bb008a003c06784df00ce019408d8e8d09ae3a1c1b889930b82) (q (ReplayFast.packedGroup 6 0x357ab71c7e72c7e15a49ae56e18fde1facb5896dfacd232ce2b48cb2adbb101c1a781a724ea04c41be56db885628c4b6b82b8ad631cacb5856d98b1a48b2b6bc0d72d67517c33087e0ab4f340c27c96d71a3e569cb5956d78e2a19e44bf8d5cadab0f542d056d38b1a4c32542c3d315095b462ae8518ad9f16343c356cda5421882b65c13b04de0df2b64c8e911ae008a311c4f913ee188a359d69d2c4249d400d802f095e1acaa4bc187292d58b621c962c9197101c46581a72d8e33acb34c42b2cd15b1e32084072b295b162ae8516ad630ff41fc83132d611ff628b863886970d2c3fe8120acab056cb2a56c38686101ca33836519d20ed42158a16ad8319f435956bf879a52e2b5dc4072d754d5e39593569a371dfc3ee48cbac7e1a8c465969524ba494468d87e70ad230aa68dcc291876310c24a857d09f2346ab24c64b19df1ea4b2846258c3e592431248cbac7e232c2b48ceead7b0d9467bc3b5219133be3f38b88919733bcb1f96ab11962ee249cc529058e1c52465cba50fd21a8c2be8cf72d7a0d0c3cb83b90c1a5afc27c8495080e008c86288d911ba236c0cb88cb112624e4b4e852906ce0d943dd80850236096437181eb0fa21ac2b5fcecd085612544bf80231a96236c37789390f755af62be96931902317c27c84951a37167486288d3032e4a84b31864b0c3d33de67c8cad18ca183421583430f2e0ee44bf8cf70dde19e452a4cefac7e5aac35196bd0fce3abc6388d0d1a3a33bc215834312fe346c3cd86792ce215fca2f8d08ace313e448a88e92ce15af63518b8eace359c490f56bbad3a49d4b1086b500361f44b5b56b5879a5ad2b5cc57d0c415ade0f381eb01e602920e5c15b03955ad62128407142d5ace2be921ead633d8c15c96af803600bc25756ad82b65a0ab55c4392b7d5aa624a8caaaa2b1e2c33e9514acef1a0c340967694db195c53656a789421ad2b52cb2b07762cb2b51c60919095a861dc8b46ad3f0ee45a6569d8f061a0cb10569b8c1e32e2b4ccd3d0afa345ab4bc5a31a2d5a56b4a8c470c1230c2b4ac60f0c1a30bab49c60d18dd5a465ab83b716ed2d0e1de83b916855a3e1de8b66ad0b0ef45dc565b80fa020c29f5641ac82596ab41d6850c12183cb41568da20e199c908568bacde0fdab42d68b0c1a5a12b45cd050c0e345ab44c4cb0db55a1e03f80272c415a162ff8d2cad07180c68452b18c8a04cc958956503d55a0621592a4acff1464b3dc55d053959c630f9649832e59fab0cc3f708da0c2c07a83388d471914b0c86a30b0a262c0d386592c9e18e2351d6190956128c25284070c8a1e2cb3d879f0fae1a9c3518fb52c921e1c2d886112c960d74b38924f24860a72b3fc64b2cc559f603f808107f559ee20386452b2a5864252813319d6101c215823503da11b407a9564acf3160c9865677880e59bc01881a32c4159d60628660ace7301c9ac8c02ace3101cb3681ed03ce55940d180bf006159be1ad835d006159b603f807d03d554a603d9528acd71a0c12b566987f2599e3bf8d00accb035c0628338acc74ce4b285661885611aab2dcc85076e3372b0cc6452cb65862b2fc30b0571596e20386452b2a15bc215965aacbb0edc5b6565bac6633aab2ccc830fda317ab2bc7950f2e31cab2ac35508721eacb1183b2aca7035c33052eb82464bac113565188561f7aacac78b2b29593e252964d88fa145ab25c78b06b61a0c3c356338c8a58ca98bc05f262d25b637d896cab6304ccad856498efa169c3e05647884a0f345145645832e487ab21c5830c2216d2b20c3b9077a317ab1fc78b0e624892b1ed24d04e158b63d28355080e0fdc362962cac67185cb1954a7a94e0362b1dc35508720fe2b1cc35508720fda28dc47d0a3517362e688e391c623a2b1bc769147958d602780a0ac6704cc2de56318e5e528284bd09719d158be1a188e4a2070a74881562d87a228a2b15c25b163d440e3f0842b220658a2a56d4ad19b958a6b048b76ac4f34f43f78cd28d131ebc3448786ac4b013c07a80a0ac471b141fb56158f021df4b0a562187fa0fe418982b8a207440cb09561f87722d3ab0ec78d0e5a190cad0561b8c8a586609985baac2f096c58e5615851a1b82b09c7e92c231f9c5b654538e56514ab05c7ef160958263f78bb8ac0f1cac33e86f90d5d57fe3d687868fff1ebc3ff55f98c7a161402c95f780aa16ea4bbc72b12ed4f7e39593de9ec73d8c15c54918e56146ca488976abeb15fc5fa55e784b62e42af2c72f292157861aa83feabbf1dfc1ff55dd868657f2aedc57b2bab1264acbd5092b2e2402ae5c3b50dc61682ae2c25b1629338e6a487ef19c54b1632392c4ab771f9c3f48601198556ce3f387e919a951be465890f13f251bc29455b1846a07b2ad7c2910dc156b697495389ec71a0c7b1559d8c1212642ce558182360da2abcc0590965535624d94d4aab3031406b8334aaaf00ac15c55558f461e1a4ddc7730eea1b5a488c911137555363f487e717bd551e14d9488a987530c2d25383a7062402a99c01b269d54c637e87a12a570f643e141a9835210f431a951d8efa1f7aa8dca0b07d61f7aa87c5fb1f6953ce1a1879b100553c659694dd8fde2cd2a55c6b70d6212a4a5554c786860d92a5fc6150f461f02a5ac3d129dd27b63d189eca95b3214a308c0ca94f025411981e8a937) (ReplayFast.packedGroup 6 0x510a311c6b311c64ad4b1686771422284c4668645143231e460884f904b6125ca9c918511f2240c04289090c46224c38a81970536560250cc6b3256a28644664a3d98765bcc12d946714375644a9c4a198cee24e459a83430c2e248a509cbed28c233c46328cf32dde30a234dc67717be32b460f8cc318be1a6c12d879d0afe0d0c24b95ac9423286c466493984b62cd2466d2b511c61accb1688cd1812336468996f7122333e46218c811a72126c12d9467111e224447f88db1506543c01148cd880e244495a81d30d66238cb16967f0cee5bc43cf8273095a2dfc58f84990cee28442fd87c10dc6537c47c89011212233450984f9127244da509c5ff1a41284624c8677174a293427c8341226e096cb7249118d661e2420381a70c825b9c3eb8cb112221b8c32586590cb64a941e1843b2902079c08d8b8f093245c42bd8b9c8b9f173c31048e38d66101c323969d19ce58b4b2c92b51e46284c3f68c0b04b6519c44788ff2a72238c95784991a29238e20386472d3a4ad479186b314261fb4605825b14e658b4b2c8ce70cee284466693b111c628f468a4a13880e191cb4e86b32c5a596495a8f230686339c33b8bdf04b6248c30a84070c8e5a7495a8f230d662f7c12d8a132c5a59645088ce71986238c65c8a3d19b5248e3cf8fb50f8a1b8c1da8a4291c70d0c33b857b0f3a1dc4491889311fe0d94ae58fce8d67101c471864503a628643f7962d256a4abc654869b0c2e58ccb588fb5091e4ac42bc86e3032e0a74325862111d223f4a6f86b30d392f763ce857f252d1a6e3228cab18ba33045ee8ccf183a1e7412d86770686125c34d88f9100615e4b584ca991c6286e32285852d61286647186450fde1fac203969d1432339c50d962d0cee318495a92af1e4633141a1879d147a33442bf892311fe431251ec645034e1614a538639254652c2471d2b5195259dc47187ef03a61e7cb16937d0c2a3ed43e286e3076a2dcc3f78a3d2d5315f44654807900e23e251eccab18ba3074b0b89f9068628f29bed67f0fde2dcc3f7867726fa12b4b5482732b8a2d9424d84f9226d4df63f78cab18ba330460e849b068617f43ce96c6995359dc47187ef080e069c3208a6d256a5b9c65880850dc62dcc3f788cb0af215ec31c8c1b19522f6c27b937cacef1fbc5b348e38fde1fac20386472d3a2f9465e8ce70f3e58b463092b51e46096c1a188e3198a18543e283b51f6a0d94371967691c71fac20386472d3a1fbcb168c611e460d0c4718cd10afa339c33b85fd0f3a5b8ab7bccd91812310c12d962d1902519c44888db19f229b46948d13093649f2b7ac4972a7151866148cad28c23192b74d6e9185d588e41288f10c9d28a61aa962314515bce24b8cf2a763320c69d8c451a56096c1a1857f0f3a4ec4a334cdb8cee317c6648cc319b6307c2bf879d04b60d0c379880311f23f3ab78cd0b185e341463796e92ddf15fcb76c79d06864ec2b75ccc9149a32b204dc09b01115ba65fc8cb928c231bab73c79f03d607a40bc817b0f895b9661d8c11186630bc2bf879d0bfe5b8e24c8928aa1f1b8ca8756e186861e7448a56df8c22531294bd297242d5b2e323969ca9171e84a4556c98f4a0f2ca4a5581880e0ff40f583412b015aee247869aad6304cc30b85b6ad3b1cb49e355a78cee1c4aaafd55f2c4152c6284966e91c71e249128647080e069c47194a70f0a569ca3c94b107f6020c299864b0cb610ec0f483c304660362b43d4672cef56447e7562f84b6293aad3c3ef254955ce0b3816d03cd529e32388e3080e5a1cb1083fd07f20084189843d294d238e32c85050c6d173e47185ceaa8f157433051fd805e16528b8c5a322e2537a8f8d6c92d71431630b963323fa3ed262cc25b298d308e2b48cae949b13e424d8023218a23640cb890f2a8e0ff2465c6092ba91ace66f95c51845188e95086228d4745c434e4367869e2a120e9c36711960d3c542840706ce232c1a796cb2d0e3164b1f86a30f1633acaca872b2d6219040e981cd03ae068cb55837d04ce2934b3b80312da6543430c9683031a4d8c98d80c50a321d8c3558d5f0d663b5a6afd35d14e31fa465646b3892a47c42918fae86cf1a8c62c8b8f2d023164b1f86a306ce4ad453886ff1f6a17ec359819716fe2e9424a90c509f22ed2659c3430afa55ca538cc592c7e29c46594ccd99861fb46954a718ad62eda359c4072d3a3ed42d086b31962061c0c0835b0fa2078c358805104e1284653887ed142132ce67d87ed19591ff63f68d3a86cf1e2cb16879f18b258fc20381a70c82282c3eb95951222596432c92b51e460d0c65886a70ffa2dfc65987c502f659741b34cb3876a05e41b347fd8c82069c20396b72d7600743c287fc86cf12540f3811b06ce224446d927d0ad634aa658cfb5292e168262ccd5f11965a0462c87ef2c7e1a8c2b48ca698b3357c46596811abe232c65986ff1f6a1cacad3962d0f3e58fc351861508fe592c2fd8c590f061ac4357805904e131663f7878b0f0e19cc33e8ccd0afa5aa42b48ca918b232c4326962ead5315a460c4ccd98ba333460e8cc12d520d0c3cc96c78af624a2659cd5f119658fcb4087ef0fd632caad3c7ef0fd658fc20381a72d8e5b7a6afc4070d4658fc1a796dd2dc206840cb87eb0fce4ad4b71842b2db628c4123829b06fa074caca8d412b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x15fc3ca88cd085625fc6408d4b0cea0d2a1b5c145255e22343f286770e2a0514487893911d22334b2b836b180230145e88c0b0afe0d0cb0e967117d921e6808921e86d7243c2158cf711d2096c0a2890f0c8a101c21583f7053615bc1b5887905960c644ecc23508d9243e1678ecd028a24e44748715059e19dc48787e9121b2f7c12d92af0fd23324b558cc30afe24324ead6370d31243e0a2893911d21c5416788c9a55e34f433b8d2d2d5615fc46448fd8f5a1e1c3f9c6870fe523ae344803091d305144468715166a1c54203813f06fa49d40d081a706fa1fa44888b6c91c7127c2dd4897805e09d2446c715059e2ee238ac7e70e292166468885890f718143058bf48e2b0514957871486d723f4446836b06ca046c3b696bb0b751c564ec88cd13b2275430d8145059e238c51a81970e2a1fac43d8c0f17a6300cb3986770afe225a43dc197080e096c4748c7708560d0c43d83f691d3101c9ac88e911d6223448789f92d8632324fcc57f0cee5b84647842b2c3a0fdc634829b2afd1c563228407189a30e433b9359085623ac1fb890f026608d414d871503da13e4b0c961d18552766b5582cf11c6275476689d9028a1e34167867719d61fbc3888cc718c64d741a1852893b30b3c92849d593aa238c16781451272301c20389d904b628d421588cd07ee31ec1a1887b846a21ea4ecc145059e24e461e49d5828a0b3cb138939834e101c1fc878d0b0a262c3ec955e91c705143f38407027e0de41e988e292235b6c215824707ed238e16788d78fde2dda43dc29b07e611ac23683b5063221ec1b247b58e5a150a24ec58d2a2d05160e98407028a12743da8d451a1e235c61f88e32cd2065c0d38d371222233463e49118afa10ac203879706861f946a3897f1a8619e448a967111d233d431086470e5a192c74848e3828a074cad9849c91af0d3c54281d32b651ed63f3849d828a0b3c0e984071a9234646ac87b518961274b34842b032e069c69f857d11ae23a4864897f079a355c64486790f363c7246bd3592d72592469747b5869e2a1424ec1d3059e338a0a2c145093a173e215945e893b173c24e88e3093a1ed446b85cf028a29b416784071d9a1fa492886771992096c2be9655121b317cb2087972bb9238e3f48bde8f6b235c2e7814514da12741a7878f059e101c7668ceb0fd219dc3888cc91abe5bac2be849b0f6a45c434b811b11f20df4950964524e9235e0a287a91a0212741678ed68b9f05143d487dd093a0b3c6a98d17181a10ac21c8cdd190a173c623825b295a5a1c44786e311fe27e46758cfd0d271cb43ad45cf885612741678d530cee345c0a28a6d1a7a3034203878f19d61c446af84f90936173c0cb948511d223ac47e946e8b9f0d3cb4c8d5307fa49d414d837d0e2a046c48688d72d2d12763f3814528be0b3c3f7842b16ed124e32e87da86e303bc3a882fd2665051620383712cd2069c466814509261274b2b88e30b9e34a46008c3318e6348433b825b06860ee42be95fc8b9f238c1b888cd028a1274b2b8493085618042bd89110b9e3204349897f2145173e1b8842b028a124c24e88e3122215ec30088cd2cae19dc349897f0b9e31fa349c3430772200c494869312620d9434a87ba922315ec3008c4312fe31042e7c6e72ba9127620383712cd2069c0a288cd08560b3c6a98c0d1a5a5a6464286770f3a0d9c623825b0686200c44496bc8927101c1b89669034e051446682cf1a26345c5fc8d051a1631bc33b96570afe238c617825b06970d0c1dc95fc828b0dc446684072cd2069c0cb842b059e06dc3f3834b11c605142498d231a66300c63b857d0cee096c1a1897f1a6243243cd83b52bf9124e2039669034e065c2fe8baf0c9a12648f8434b8fce342468e8d0d18e219dc2bf935911d24324b7083d324b9051661c8c3d13b227546268c131d2a15ec32693590cee1e748f885cf11d2124c24e814511ae24541a594f491c70d9c1b848cd8856101c3d583cd1451225eb7088e886e30b3c1b888971d9a3b5c92886772d56590446687e92cae2f7c6618c5f04b615ecaee48cd9a5a15ec464cc852dda52b244bc371059e225c76687e70fde494433b8cc717ce15ec12d96ab18c60d0c3ce877111265a441b24897859e3aba1b8c2cf080e1e3c1a796dd112e33ac3888ed706e21fa45dc437199b2330c1b896ea912f5b741a7878f059e101c6758eaf0fce1fbc3888cd3198e33a465a837114991c4639692248d671e84a4a469ba696168a311d6cd111114a627c8bdc859f5a04167852903a62ec2294c1d3059e1fbc20387eb19c25b2c61142cf859e29b495a88e30d66074cb16967f255e14a46048cd91222344a294cb1f255e188c294871104b612b444b96f51206224c34d96e8912f28f463c4711a55e188c61d8c2f095a24e434dc49b09f209cc89b462397da51846768c2904b6223c24c88ff2a7114a633b8bdf195a307c65c8c5f1992096c24d834313f2248c48085fb11b6008a167c8e3119a4ad4359962d059e302466c8cf91886320412d849728ce223c47f8a830dc60e3e30b8fb4859f23344718789080e19143eb962d256a0b3c359867714221a6c5098623179a30146008bd1076e0d0c27c92a50f3a15fc24b8915124a105c40188c911d2243444b88f90a52487c30f87150e220e3ca9c94df01c6158c0fe82ff0482) (q (ReplayFast.packedGroup 6 0x4d241d656578c824f1ab2ac7a90fb6195cb24c55d0a2959163c2877f0be5412e3c7904aac831c9c9e35637a43616d2217c231085e11baafec4092bf958ce2c785f4ac5b0f3411a846eac330f1c95d55fd878e5092afac0591a1557761e48ce2ab97195c62148ab915618828e7c6c30d7a473aad9c205035956b69648294ab4b020403e82e912e9566e3689230ab2f09c46909284ab030e1c9c5557f890649aca91868509a5095615d82b704aa1c62aafc4590fad4f0610093c0aa730b9ca388146936719fc38d49378c7a24da1e1c3c31365543e30b923ca3770e2c8dd54cba9964d0aa74d58d29974d2ca7a45e1882e1782a5ec685143952c6448884b1d6102ee2fd80bb293f1914a4f535983324d62a56c645250d529e2c586570bf152661a28802a92b3b2c3618ef2a9271cbc197875ca8ff1014a4943c393ee0f0aa3ac27704ea103c1a6946f87920de202dc03d00b539de17e8e769cd70e1c73554618e461c6a5f6c41117d9069e32081a69e231cd478854438e6252f2190c405064128de0708a36925f037c4974d218806348292bc63d29d139f618492568a7b039473e453b8a7a1f4429d495587062552a03c1f319f94eee432880f120a001414253b180ee25329bec32d064e036297ac68709954b3e08e9342a563103c3eb5297a51a223493cc7d30ebd497602b84aea44705841a98378a43f1f748f8c435086603628f3c4012cc142ee17982f1064e0afa855c71b10ea1b82815cd5906713a7674e90bb21561b7c81551b780fa020c2a0518582be17d48a4cccd0be5450e61e8c68a27f054c1d7513782b6526c3c294caa1eb1df43bf811897a303c405249dd830a07b21ddcbd12346113c87a436b86d60eec1de89dca25b00f40fa894097bf33a45ef45898b0a162496651238c8a04ccb364e9b88261cac3238e9a99ff1a0c67f448d8b1a123288ec7b12d9d43b661780231875431617882f306520afa096c26f0259428e355848ca12f09145fa504b869a545a165c29f059540463078b349f2356943894f23894a150a78ec4a30b0e16ea493c7ad124d3b5e03f808107f933fe3958cfe9a17020c6854ecd9d9a45fc7ce82c722453b3676682c305923e42766cf7f058a4472757c0bd01920cd274ac6db13f2492a748c30b05753a1e2c5959a9ca727e4b444d5f92ee145a6acc30b0e35354e8898a2c9a8b0c2c15b4d3f853e0f8269cc0590d5d34ce06992f49a5f4b3c2574d298082394a691c247057934861a783789a3b083c9664d0d805651fa685c47d006133fe00d802f277533f6080814899f30cbc1794cf7865e0bac2368313057d33ce38782a299e3122428a4ce98c1e5a4a660c78b19821e2c63496d892e71e143c18972905719e4415412d882204b2671c15b17ea532c66dc3150525333e0e481cf032933362af84cc99830d34acd4cb58a1214e2658cf191d49069632081a4948705540c641a58b2606945218cabad8a18e2521c641148618d428b81a5249d32a65cc8c8d8c122ee263ecbb90ad22e22096d22d18ca04b263dc7af187a1e1a096c12d06f131c623d8c64989b425c6264c698f62249a632c35106a600c261ec35718792ffe606860917fd317e10a819298a705540c5427f807209fa621c58b148530f61ac8030985746648f183df21950c76183831c9847018489f4c1d877a2cc2609d1cb09be3bda50cca191669167649988d50b3a008c2bd8d20981f1ec42c783590f0d301e3048603185930168db91e70896442a116c1ed03d608b49664bf58f624b1a5f6c13106fd2f9ea66861897bf5a8c6384bdd97ba32fc3048cdc97bb1834b4d4bd3a376467c22590ec97a3111c22490e296870d7c3c3410d821604343c34a738e521f5a536c233244529363d29474948719043194a3d868a0d0c6294a19ad0a2db2509ca13143128a633f8a1d8e52526250dcba50fd62eb250cd691167d284e5a196a4884f109ca034a118fca341a4fcc7ad0db12736825836493933a1c26f90788777272400783bb1399069e0d386388aeb0b242ba49f584b62ca24c5d11d22861c3c8a44973891a59ba49cd11922621c3c896491188f6133a487c9330f7524362bd8b9a91d30d0cb1748cda6a615da464d27922710dae1b589d690f30f54235452989321bccacb436b93ea2872167c57d2be9074e21d87dc828b19142db413f86d6074c09f8d45059e352420381450f1a1f94ad98d472cd210ac3888d0112fe065c0d38cf50efe1ea46a18d3709f20fdc6928679053615fc43c413f83a60b3c1b5813f0fce356209fc7e706d60b3c0e98407028a1e3409f8c4b19c61fac21596691ab6069c3888d0112fe34fc67f87a90f56355c27c8d2f191219e41a18bdc827f05141b582cf03a6101c1a7813f06fa49d40d081a71222338a1b5c2cf06d61dfc466836b0efe340429445cf94360d92294c8c90fd223a42e781450cee14a4167890c91d30dac1a7877f059e340492848c986d61dfc6808529059e173c1b5834f188e23240a245cf8b9e0512294c529059e0dac3bf88cd9a023b32446d28d08e11c562a68303104914a63f38145255e0dacb3381450cee0dac1aa877906820b3c3f78ceb198e318c388935d0b9e14a4b1345cf86d61e1432284071316069c31c8659026619142dd81eb0a5e25ca1b5c90f0b9e23a438a836b1812096c0a2890f127234e41678d531a52) (ReplayFast.packedGroup 6 0x1ddc3b9878d0f125a0c2fa878b0e0e1b4435c806f03061e3c6b28d6d1b0635dc08083071bca4ca41ed8059070235ac0a5823f2799166e2cd866a9bcb060c3c4878d079a11745ef838b1ae9362e2fd811b0f161f3c3c487cb0322389c07b93a72ea648dc3858df3002e013470f859b200a579a5ffc06f172205b40b58e271ae600dc6b9878b0f12138427587071c4238a470f411f8f161e24385406f8f121e3c037878d2d2901be335859b0bf6046c6c5818d032a1f343c587cf0f121e343c7811d023e5d641ed84452eba07b4b75950d17fe39eca7e80992ebe17ac037847b096901be71a8de51aee07dc037575faebe35dc2708e2eaebf1e2c3c684ac9cf71e2c3c6878f04e635ac6fb80532652323626f8df897ff17ec0c696eb2a1a083408787cf0f9a07b46468789032a1e3c1ed80670f1639ec2368bff0f9a1dcc3bc87cf0eee4df416a83f7259a1954319855b0bdd39ee3c4878f07b61dcc73d87da97ff58ac3058bfeac5758ac5d84e7baa1a043c73d575d9bbe19aabacc11b0bf6362c0ca83cd031a056c33587892eb2182cbadc7ef198d5d6608d85fb1b1606541e6818d02b619ac3c495bb1a595d5e16e82728edb1db41b2466b8cd65d3aaf3d5e70f1a2c62af3c78b0f1a579aba1c7890f1a5a0a6c5c11b1b165d0c2fd83b5031e1e243c6878f2d065a540ad975597be0ee45cc4d8b9b165d0e08d87cd0f9e4e9c0f68ddf8f121e343c79695023a18243068b049b175d0cbaa93a71b1651642728de49b17362c12c87cf0f1a1f2c6ef82f305922c62baac66d2e9d5d0eba197531be605c46dc8101280e20d441693a71b1a00f40df8122aea71e3c3c5804b04ee091c13987cf0f964e9c9b182eeae8717ec3c587730f121e343c787771bc237640b88273009609dc12397432ea31f3c3e58071274e0bbaba7c78d171d5d36af2813eae97016413b9749805e12ca974d2e90d2d5d1e71b974580b25ce2ba1c5f52d054b8e11f82f9050938a635c97390da2014c02c8e291c0a36446f995cd01ba4b8aba0c52f09695cf63c4878f2e795cfe3bc87cf01923b5c221573d98721e243c68d09023a2bd268ccb05023a345a5ffc78f0f121e34b4a878b17fe096c68c86091a915cee0269328ae731e2c3c69328ae6f29b406c82112dd55cd63c587890f1a34643798d1eae671dcc3bb820b040e17cab98cc8518c71fbc631572f8ee61ddc0ac85f3041606324a9c11b0f9a1f3c3c4878d0f1e59b44a98a4a991b1de43e78c8cae5b1dcc3bb806700d617d2646ced707212e465c8860d0f1232345c8538d8f9a1f3c9c64d058f961d6a5c8c78b0f121e345c886f5173128ee3c68b8a93a31e343c78aef1866047468249678f1a1e3c51d8967023a274296ec0ef25b95cae1a283e5853e0f924fcc70b13f15ca63949720ae4f1c8c3ad5725879653bab91d15d20d60e2c8de566384160814b3157218d0a1c6ab8fc09305e55c769259308ae371e34209943eae330d0c52757178dc25c441cf8786ae2b0c5496b829124a6093c4708442ae27175c9255711862a56f2b87c4890c5a1472b86c10d00615c2e2158468ae13094c15c53c980364f22b83c315072e56f2b82c643094a16d28a1d14300615c0e37c97018e561d6ab7fc7a90cbe1f7ab7ec55d28d51ffe61e87feadf718fc319488380ba017c0318e8884bb039c17b824100720b0c18f888304b907a63e887d303d1008601780270042006c203968aadf3091483a56f78b061ec40ad85f4adeb1e3431e87d6a5d704040f992eaade71f443ea82ee97a3011c5e856f18a4a0b1c5f8558382ce5312a57c583295d201e2be867709361a5c27c8806a52b015c2da527ba4f615ec94a520f8afe560a84dc68528c11bae90786eb037a426ab77c7310d6d5bb632285baadd71f3c3e681e6a41f06fc37551ff8f1e1e1a8bac305051145ce12283a522d70c541484b17858e149458b4fe7a3e21f7a7eccfd922e647fc361920e9fb33f648b586bb22e93f6635f86bd240136267ec8dcb037e36227ecc1bd0372362a7afcf5f037a06e47b74f5f9ebe06fc84f4f5b9eb63cea7ebcf3f1fb206ec7f34f6b9faa06ec7f14f5b9fca06ec7eb46eb9ed606e47ad46e58dd61b92b74c019246d1b965df8bcb0dca2f129fccbbf13ea2cfa375c6f5177a1bac5dd422b81be06fc17393f904550dce204837308e15b9e01484b0adcb04140a456e1881a07a2b6ec253056d5b6e2ae95c2adb3193c07f861b035d5b3e16282f7063d5b361299284ad971ecc38556c782260582b52c0192d492f5e1a483e2979f2f3c9a18bd6ad8708440d656bd80b200c425196608b9f2a842e78aa4ad770e941cd846ead6301e403b8f58a5bb0bf496e8e76ad4b00b425848379e6e3c9c7948f2f106e3cc2b51c02f005a0d7c24043718a9a0b241b8535583e64d5498a51b985ee0c9281dd03d070640ea8b0d16122aa0e2c8dc5161870e0e148b0569b809609dc13887330d5d4f4e07693d2ad2f19f437d86b0ad2709341888290ad2303e4186833cad13156c24184d2ad0f09cc9ca834d078e102402a83788023002c008894493671c944d956858ab21d129d4c72f275159fe2869478ace70474ac656718c7a282a4eac15b03251d963b289d4acc3016413c56598c221f02aeecc65006204a41bc534987921eac9a4509787920d3484b95dca6930d3420496190862))) (q (ReplayFast.packedGroup 6 0x1f343e787890f1a1b7461a8471198e32fc08e8ad703da30c61da87890f1e30c45094c358cd60d8c05d83b50f121e3461a8d09186f275c6164c358cd604741b180bb076a003c08d878917461f343e7878915522ee4556c1ed139e37646fd86671bfa4e9c55649d78702046c0ad818b01f25d4c91b93a71bb236e40268d8d1bee258e29395388dbb19ac05d83b502361f343e7878912c61b7408e89d703da2e8c618c15b184f4e9c0c549d78f122aa24e7c78b0f1e5d5a4b1c66b076e1e243f78c848cd71e243c78963188e1fbc3c4878f12c630e405d8c470236273c1da87cf184e11ac6188c350f1e1e244eb87730cd61f6a618c78d0f121e3c618878b1896126461c83b502360e040ad83c10316226407c8833246e38a40268dc2986b1e2c3c4878f066603e4a7d870b0316314c7428e48939f1e243c787cb188e15c4627859b0ec5258e05d89cf0f9e0ed42388962939f1fa44e791ac97233c846c049cf81760ed408d8b91139e0654556c5db0315273e1da87790f9e1e243c789cf08d652e450949cf81f201943c7830f042e2ab44e7865d01b12ab610b80f902361f343e787cb0f1e30d421293a7246e07b400c804d035a150c6c48aad0ad22aca61ac0f900ca19ae215865d186a47c208fc66703ee08a205dc66b023e02ec55cc7cb0ebd1b763c4878d173119ae33580bb0f121f2c3b186dd157233aa36ec0bb0f961d8c335800f0dba0d8c61b8e45030a4f3261bc7cb0ec61b741b1878b0ee61e243bb9735186e06140b58e1b0bea37ec3aa804b1ab65ce480b4c3786c61f2c3b184f12e6a1e2c3c48d711ad61d546ad849909ba35dcba28d788dbb1e243c78c4f0ae2311a335c6dd0cd6258e3c7878924a11b763f283bd0cd602ec3e586dd0dc61d8c5ba46dd877a19ac3c68b670fca0ef433580bb0f96258c36e875f1989258e1de83b90f961d7c63046dd823619ac1de811d12c60ed43b98779258e52e418a8c370db9258e3e687cf2cda258a61bc2331529296e28387188e0317cc2af85f48cd71f3c05d83b508d210c433546dd8ee61de41da92c700d2082405d800f0f960364380875f023e3122335c2390cd61f3c05d83b508d21114007878b0f121f2c61b86dd14b61d7c3858c499c8a38740c280ef1b024ffc9b88e768dbb1e2c37186dd18920ee462d46dd84121dd43b986dd190e036426486d6990f1dd43b983150db1316e37786f5190d30de3bc87cf0f96020403e8ed705de01ca52dc66b0f9e02ec1da8a5b08d11c060078e4701761e2c3c487cb030a360c3af8e4b0e02132426f8e3e94b708e41048773085610cc61a8a5b0f161dd43b987890f9601a4035875f1c961b843804c358f9a1f2cabe80728cd702ec3e5866b0ebe047a60dd58f00e519ae4a980bb001e1f2c3b1866b1c89254e3c486f18f1a1862335cc1b0f161e3c61a86f1186d0dae3f38c108177003c05d8c5b1b16381c1b1895302de0e041b5866b25aa36e41c28df492a739fc4a9800f0176316c6c58e0706c60ed43b9877902de06149e68d0529360ebc644549b8eea1dcc3bc949b0dae559a682cd6b1b7203a49ff810125de052a644c78b0f1232243798d05191d526e035956725aa13246f394b8a79b37fc6c0900589be13a4ba38e3c9e43137c71e4e7f801e02ec6c58e07030a362c1dc800f0176381c73f8d8101d24ffc40488331c5205bc6e44e7f9b160ef41dc8c5b076a1e2c3bc86f5169e2dbc22f94b89c0f0d8c7228dfb26c613c46be4c498f161e3c37a86ef1891362e00780bb1b16316a6efc101040205226c5c7890f1e2cfc3c587890f1e362c7228d0529f5362e07d83b50ef21e243e5878f1b16284ca5c830f0eb60cf26c5c16f076a1e2c3bc878d0f1e117ca5c8c2d1b1619ac59b830d05221bd424c801b005e12cc71b4d8b8f1e2caa62dc78f1662306e3c48a3b183a047411a8a9a957308d4b9e40bb8f1202ec55c845f183630765d183bd16d1306e3c4878f1872307460d4ab981760ed4007878b0ee61de43c78ab902de05ac1038d7d17220d8c6fd8a7502c20eac18695c709be38ea5c8c78f16612ae63c78b310ef20ed43b983ad0f121e345d183b9077a31ac62d811d046a2ae2335c66b1c0e0e1c6e0436b81f61dcc3c4878f0412117cb9f830f06d6296e24980d8817703ec1da811b0f9a1e2c3b987790f9e1e243c787770176284ca5c92c704120c3c034870704761b44b36938d0cba53324b3c7730f121e3c3bc83b514264b1c034896714b519ae1c283831b7502ee22f87730fb9003e03780bb001e2e443354c2d8f121e345cc878d2d421e343c78b2e9723046c2fd896714b60ed45c887890f1a1e3cb4a8ddf2ea92ffe3bc87cf004e020400b807d1dae39fc0394b918ef210c4a5c4a5bae660ed43c4878f142608ec0ad80f70321259e1da87cd0ee61de43e787890f1e1ddcb3682350466284c0ad94b9258e526c2fa83150abe5cda05dc5fb0f121ddcb9689670176296a4e8c78d0f1e3c84616466b80de28ec335823513a2182cb9e466b94761e24add975b1a59166e3c4878b0f961d7c385400f97fe01bc5c885fb0ee61e243c6878f0eee003cb4196952e6617d42f9855f1b16060c2cd84ef1b01166e5c8806f17fe003c3c787890f1a5a542fd96832e661dcc3bb85f30bea157c6c5859b09de19aa73dc60f171d38a6080814a9bcb08fc143466b8bf6) (q (ReplayFast.packedGroup 6 0x2742405c1f30299158e3f38bb088c71e243c5949b0e0e037407484df08c64dcc26f84ef09d21e2c3c682c11012202c4778815123e147c2b485630a4612b47188e331c5e156c2fb924b00d65c4c380861b0b7e38d40f7864e88c71ae46cd8d950da2363c9b9885f2b9903763c587890e5e323406e949b09d221ac38340dd991a363406e80750e5e1f3c178805d0f9a1e2c3c4878d06620b04a4d87071c0213a426f854d1bee37e423184ad0da2147c29f8df1123e156c1838813271207bc47b4c8d85ba323427493791bed3796397939a9b27013c0a04c8d85ba32326bbc0530f161e346bb486b8f9a1dd416082d124521c6c2a18e111c72137c1818e2f1b261b4499588131c1238c4435824319e5375602b81409aef11f4ba047018f161f3c3c783310e5e4e1c9c4819d80fa4b1c17841518f161e3c53a8d7702a206740c0870109de37ea380cd7701d21e3c1978789033a0f6c1c08151030204240838d77007213bc6eb92f11b8d0676380832900561dcc3bc8151020e0cbc3c78789033a284c1d78293070204246bb878b14ea00b400c878d0e5e37446468039096613a46ea92f11b851c060748d76833b35dc0ce84e91c3d067601680191e4905260fc9259108a21540a49429033914f611f8e7082a30ca4015853d0ef21ddc0a88119041e1dcc3c7832f0f1235dc036820503160f6c1d9829304221c043c6872f17ce3746368875a8a7b1c046bb878f0f1629d43c4832f1bca054c0b78175021e284c6f08dd11be636a40dc81f10ce214f26f2c78f0f1629d46bb802d003237943c5878d096613a46fb4de58ef21ddc08c832f01fe1e2c6bb8329003e00949c380e9005a0064015878d0e5e12cc3ad95c51bca20249b94de58f121e2c38386b90a8a1dcc41988c11bca38b471f855f0fb538fe35c87750ee61d1cad78381262a02dc3a14e2d9c72383c26c86d11c7d3796980883328aa3794ae69029070238b4a838e16ab8b13a46e147018e0235dc01680190f161e3425984e91c6502b61c080b7015a07fca138e2b072e382aaddc7890f1e0f6c5098e228e0335dc036801f004a1dcc3bb85fb2e865cbc0aa8701270d56266d49587aaea003a6bbc019066248dc6bb55758f1255d4ba78601177155d63c4878d0bfa18145cc55278f121e3c7118deb14314c4eb418d7c9aef549c197801929fe054c016878b0ee61de43c4878d293612cc3838d7709aa13946bc8d7d0da24c4aa93c32f003253fc0a98d6507021e3c3c58a751ad603fc01687890f1a35a4a4d84b30e0e07cc98a8d770d72360c41d84d525ca35e43688d6d060e08fc14554ff8f121e3c1ed8a131ae553eeab5956705e1535e2ac893ca99b05cc1d754b98f121e3c1ed8a131c4d52ae40793d6a95351c40a6549b8e5e1d6a9bcc0532e7148a63e6878b0f1a12b402c853f08fa12ca6c9c5431b2638bc995891f0a4638c288cc3032a4d3db6931820f07ed3d661088629036139be2be94a90c3d395608a81ac907f2cb4ae28b6e8337041440b881310324c4441f8855260a4de40cd4cbf89be39ba4d8c52b0c4e5b6a3dbc6e313625c043db49a184464b0a4c3c5832bfd1ede7ac8975245226c472a89a11eb2005c04080271eda0d8412d8279197e261c84d89a92b0e526ca7f8981053e1edc88c549b9b1610ac039434b8f2e0d2a7b6d229130e3db44bd4f59a4523d644d85095880259a27b6c017004e3db484a49b19caa1bdc4d84a2181063d7403e8029002e2a2c510853aa8131e043be86d69ed315ec300859e92bb01f403f81e312ba25d47b49408a79b1cc49e648958fd2225284ad09504ea57f27acd58f130d27fe14f808300fa020403f80871f1e3d6427c819913fd3f5e1c68fd6a81326a451d89a0a79b190c25291b6a63f01f40409408a58f005c0138276a4531fa472a50959a0a01cc7b6d58f145626847b68e54a08301f4040931ea02f0c043fd4fdb8e5241027e6c735245126f6041808113793d6e3bf87830dad3c8603e80812ae93b6e205840100e53b6633c857f29e5259637184e312c9395672a89b49d1701f40408e8b05dd3b1eac48fcc9d6f3d9484a81bd1fb53a2e03e80170102009c399827705d1395672a8e7f930e1fbc4ce4e5b8196031c7ae86110cc1395637192091f0e10ac68449f193e23d6a663ccc71cfe39541618e5a9cff0b141638eb69cb30324063807308851a5679686951e713926040807f1c5310e4af04e1b9d163a0a703cec70e1e3b626fec1bb044d37d62d884b29b17306c684c08100fe10041fd4d05810201fc20194d6998f396475a82c91db532fe4d286e9134132262c5863a990f1cc4a554c619f8e14fa62dc02f005a0d7a629c7310d5d313e39793c6989704ac0aa8613032131263228c47881a565227ac643094a13d4a214c37805a1644a3c96c30c652ab611a813329f928ee040808327e109b639984ab04d90c8615884050642275e17886dd81ea028a335c68304ca510a1fac3f50f0d0ef632b93ae80df181403740bb817619ac1b183bd0dba28ec1da8c368dbb0ef433586dd07720d8c05d800f0f1204744eb8c1d076a1f3c05d846b001e19ac1b186dd07720ef408e89d708622d224ebc3b502361f343e789d715222ab45a64c358fce1f9464143bd8cd61b741de80bb076a046c3e687cf0f1a11c4b478b69023a30c40f68a948dbb19ac05d83b50236) (ReplayFast.packedGroup 6 0x11240fa84731ad64d4406e8d610066251a239c78f06c62cb21cdc39b00ce01a438a84730f121e34b568bde88e7086c239832f2b76549c0ab87010abe38eca2c84d51c651c5610d839b08e6063c23ac04908e917f6a08818e88eb0cc491b4473843611cc0c9439b80ce086c05681510f161f3c3c4878f065e1cbc1ed839b072e17f46b2818d1aea5be46b5847512fe53ea23ac78d0f1e0b0416a8d931ade073c12084751acd17f60be80670f1e0cbc3c483db073617f46ce81f31b6201a43b987772e8616fc2f985f5029a157c988870110a608449e98d9f03764e9c6c245fd82fa1e3c3c4832f00ce0f6c1cd82c12b0e4e9c38a40dd8f161e3c122827680cf086c05682c100ce35b406e817d02e236946dd9473274e363a06ec32f015a35b406e8e0b0ee61de43c4878f1c0a284c1d781651b4a01be0378a1881bb1dcc3bc87890f1e062470294cd1425019e056832f01ba019ca7f815b12a611ce19780ad29fe056c3c4878d2625019e06e87890f1e0cbc0b2817302e2019c6d88da91426056cba1406784360374397832f02e605c403387890f1e11cc5098a1902ae1c0403787e70f9a1e2c3ba87730f121e343ed8e470aba157ca2c85391c7628cc71986c312d6355a037c7890f1a003c03785fd173111ceac38e2281bb0cbc16080dd0fee11cc421818910d651cc0bf885c90d71dcc3bc87890f1e0ebc5098dbe90bb1dcc3bc87890f1e06241d78a131b51210e3b987790f121e3c0c483af14263642239c7f701ba0cbc16084730ee61de4add871502fa0eba239c77308e61ddc2fa97428fef11cc06e80ad0ee61de419782c129fe35946bc8d61075e51cc6b1818109b635f2239c0dd015a1e243c682c108e61fdc6b28d6100ea037ca398d63030235f46c183070a9a3b242df96828fef0374239817d03121fda418c01d09991fde160871504361f343e781ed0f121e3433687f71b0e36740df800f15d2180458247f780c20b040f995871b0a51640388db31b5a00cc183852710dd1c566cb8dc728e636c2239c0ad0ee61de43c4878f06620cbc16083af142653fc6c88dbf28e650446d440dda936037405687730ef20cbc1d78463a74e53fa06ec0dd05aa1c5405684630fee11ca231cd651ade118c03c80ed0a9a060476495751af91fde023975088e71e2c3ba87730f121b8438344639aca35bc6b181f300f203b42a682a382021fea06ec0ad274e360a056c1510f121e3c19780dd08c60b5441883db07020a8c1cb8399015a039423994270e2b0bfc1838e1688e7039402e8e031b7611cc707807903e6496438a44738f1a1e3c6dd8147260a36946e681cf1b2502b6418878f065e1e241ed82a3072e02b41c0846305aa03746ee8ddb05fe03a4a1342a3815a20c43c78789065e210c0ba82a31b6e06046d081011bc607fc42e83db070203a46f7854d09690a8e418884302ea118c15184e909be370c9bc8dc48547039406e885d048220c4421818108c60b040f984731b560c0403c805d1b661534410932d054613a43878dad1aee36ba239c0dd10ba090403c87790ee61e3c197878910620f6c4218175076601a41c0846300fa00e402e81510f1604040a388350fee11cca4d8707051a1b44018805309d2137c717485d8ef21dcc3c7832f0f1220c41ed884302ea0ecc23182d50f16526c38386d109be384a421c0ad0f1e0cbc3c4883107b60e0423182d501ba00e403681510f1a210c42e818d1b26073c60e846300da1e3c3c4832f106202b406e82d507b6210c42e818d0f1a05446c981cf07020b04120899f01ca21aa4cfcde31b6e11d46e5486b88c601b43c78789065e20c405680dd05aa0f6c421885d031a1e340a88d93039e0e0401c886b1b824bc46e9486b81ba0904231806d0f1e1e241978831015a06343c681511b26073c1ed8381058213bc6e38dd708eb11d4982485d8702059c1cd8da11b4e36ac6d280e50602509a421c0ad0f1e0cbc3c4883107b60e0423182d501ba01b408d818d0736561c6f48e151c16039417f9426896b01e480b40ad90621e3c3c4832f02da061c0bc83db0702118c16a80dd06620b040568db11b4e3674aba8241096a06dc0e48d9f260a210c41d83df25ca36ac1cb938b1b4912d65318e9f03de08246cf814d1b5611d641a932d054102b6418878f0f120cbc0b6818707b60e0423182d501ba00e402e83310582561c70a8dc700f2090408080ad262a20d499687f708ea298c74f82091bae0a84715447588e60b543c587750f1a1cbc04c809f096a38cc23a84771c76390438d932a90631e3c3c6815108c621ac4e882d501ba1e24198832f0582267c5098c3102de081c0ad823b036e072442f8e151b62375c12092e727ee20c442e4c318f1e1e24509878d13a201f403687730ef206441d683af04124e143c487730f1a124c30c49d183b2364a435c86b133f118c2748e1f09be4de4710486b88c601b40a887890f1a1e3c197886b1b260654618861890d70cbc3c7878914260e0450c80dd08c600e403681b710d627440c581cf133e372c6db80e925e1267e01c8c8d1b6a07c44cf4c8d83e6267a60ecdcf1b7a377407292f093a31e243c6815b0c3121ae197878f0f12286406e8a1308c60b5401c806d0326019c0ab815b0e02217c70a83810ee603a46f589050abe202498087dd074a382c723892b1c75217e3c49575183a)))) (q (q (ReplayFast.packedGroup 6 0x515c6ce4dcb89ca3ce26e2d4390999370e24c8b189b3f367c6e0c0f728ad36fe35c83111e6201e41868f331e8a017c17a80ef0a9a25be3a8958a8dd73d143a8854d01de1ae417a80d70b7e1bac793805f03fe36f479783111e6225bcaae4dbd83fe017c1c58dbb26424cdc99d800d051536ee0038009279d1bae26386ea9b6f0bd4186830f1e5e3cdc121838b1b6b0a2c97995b6863b154c18e4db383e607d46d2cf27074a3cda476c0f91c9a03ec79588ed1e5e030c6d98f3b1b4a0a4a6d9c0f91b57137c7264da986063d126d2c02f018a13326d0cd850a8e15242a58f3d1e763d04120968891db01e417f8d7f127917a61f9862f00d6085c2af952501b60c4c6c285e91e6603e4a9f8e4d1e5a23b4797942727420e04a0c8f3491db5a4cab587af073e1b4c3c345e987e618bc2af82172a4a36146d08f3d249618c48b785e9259a1c5c4764da19b420fcc317855f042e549406d831300be361403d85471052231c6d28f3f27ca175c79c9535099611dc27f802f0e1a0afa6d2c0db00be151c03d882510aa0fcc040866d25fe08a40db84452a923a8ca838019005a1a1463d4da180be3f1c666950b1e7a00b479f9549036e4bfa6cfc1851b3b3ce46cdc4e51e7d365e98d8f2c9b2b1b44a8884cc9b2302f491b4d8f80ca03e406c4d87836e06b26c1c4e91e710c0603c8301264135fe2a68f449af7152479d4d79890254626b3c0630a8e01ec07684d509b63ce479f94591e662f4c6bb88f7109e22046b381890ae23cd422783249aef07cc0b98f269aeb1d447a24d6f874a3cba6b6c6c31e89359e0c48f351ac7113c1144d5782e63cfa646c16f1e7d30c61228f2d271e30766c2801b005e09441278c1d049a096407b80f91e660ba41268f3105863cfc795866d163d307615084cb17cf031491b4bd385fa3d12141c00d0505298e26f84db1c9a061479f49d1abb248da4d3d533246d267e2ae970e92d70fbc06289a706260b444cb833b0e1a1d1c39e8f4492cf01e483849539e62251ea838f288513137c72683070d86136c98d8f3f01ee06240b98f2b1e6a3c9c22783871cee4994144486981d607dc3a586bd05f2246403c807700123cc47949267050a0fcc18982c110d20aec45a870d0e7d246617c8061128a209c0099333047a090c4798f2d05823cc439f89a72a0a4a1438683ef2c4123066838bca90df5a4c798486d910223043a1486b89be393442fc17310bb136c79f48438fee07c40fb8f291e8254342f58f3b02eb05c4726817509c23cfa3fbc16d1e55074612181d10e2b011479d470182e23cd20e8c243060e4c6c79682c3050a1ae47e38f3d0e1e1d440e846eb8612153426584cd0b7e17ac2ef86b91e823cfc10187431cea23c448c4555a9764d0225ac3e908264a1223ac413012607b2239c13329d5118e2db949f29d50eee26a84df1e110e6e3758fd0854317742ea87868483178c2f492c883a303bc43641519bee149c6c640ad83a21f5a037c4051ed901a63d885f280cf0eec5e94047815a011c0338d6900de05e40c3816d1ac635f46b2800f0b8a170c6bc8d7f00d601a2037c32f015a019ca7f877900de35f40a88bf52e8505460378047015a019c6b4832f02a21cbc1508dd104810a866be8d730f9e1e343c794fb13a2259c42f424180ce02b40378d7d09b635e2037c067015a35cc0238d6902f6358c03780ba828f1c1c3ad406f8b7e254a033c0470f121e3c197806707b6284c6f0806f030a56ea037c32f0f1e1e240338a1307b6011c6f0816b1b7e11d46d48065001e17142e18e211c4a01a6105806880cf11d40238067030606246d095871bd1019e02380671bc201bc0c28e2280df11d40338da9008e3784032800f02d6011c6f087730ef236fc1d685c50b8608247108e2500d3157c380406788ea011c3c4878f065e019c034816b1b4201bc6f4406980ce0cbc23a806502a21f343b987790f9e0cc4194872f031e0ebc1d6871504121c049d382f1047607ac1f992cd0cb21552033c38108ea011c0a887730ef21cbc0c281731b6e0ebc1d68715274e37646d087cd0f9e0bc40f695491b96362498293c327ed011e0568331065e011c1c094ff28220cbc3c78789008e0e0450983db1b520b040338d91015a53fc0348dbf02e65624add4069925e206442a8817262206fc3c4878d03e6501c9e985bf0c3256ea033c32f008e0e040568462808f086c056832f0582019c0348473008e53fc6b280ed03e60e6c0c58d63072e51cc08081471aea358441a82d505ba4cb46b78d6b048212d415085450a96359c38082111afd0e6e056804708e6359403381510f9e0ca4397839b1ba253ec1498843005e1514266439b8ee61de4239832f015a011ca7f839b03020eb46b2806702a21f3c3978d790a92210ca7d828d0fee0154a3647f780ce0cbc056804729fe1cbc3e794fb1ac203b42398d65073601a419482c11ad60bc401f87f7042e1c042ae96fd1af63aac29183f3011a359c0dd9376908707cc076878d0f1e0b546c981cf1ade359c03c81050ff60c0c6c1404780ce1c543e7872f008e5a4c9d382f0808f019c38a839b031211cc03487730ef21f3c19883290e5e0eb491b801b008e0a4c6e882f10fee085c38096fd08723aaa3fbc7890f1a1ddc5f3471580960372239c39b00ce02b4194832f058205cca7f817502d20e946b98d631aea) (q (ReplayFast.packedGroup 6 0x51ac1494db587ba36d41c08cf3016e03fc1d28f271ba6393498a88351082375c2af8f451e820c0c7348f3107e63ca26ebc02503de3d126e9cdb519e60e9c1ac8f4519e60bf41718f329b6b33cc17a8d9d80560a426bbccf305ea00ac1488cf31e8a0c0c7988eab061210e479b4d6fab821b141ff4cf3908e3cba421c7db0ef61c621ccc20310860e6479b495f92be3614127825105423cfc017801b099a03142778ddc92bf00bc267494d86ae585434448ad860e17243618db49077017c0308d6f1e4d0b8e6c284e91e72120426f84f109de3cec7a18f3f05c61b4415084ce8fef153418493208e0301840a6838327164cec18081f503fe193e7958f2702de17162778f3e8b873cdc0ff8f2703ea1fda224c5c300c201ec0fb854b0cda053405982f925fe20a44a6930f036e23d4b6c8f28851716fc30d864e850f136c79d411f888a053422f8f2b03ee4bdc08f40eb8e1e1d12066c30319e501c606682871e8600740388f3309063cf403d847b1e72151c6cd8bd31b3e3cac075950b1aee1b447a28f2f03121d440308f3511ee113c99a4287819a11ec6e940cd8abe333426585d71e7e033479786d109da3d0a0f7c0b305ea0bf40f740cd8abe132c2f58f270bc616fc66686b9016636146bf814d019a3d0c49f8f45060e4ec46de8f292a3e3cda066cd7f0abe367c79580b30f6e033417a82f903df363c79940cd999a1ae42af84cb0b7e17ac79381f3019a3cdc0a6896727623cc42f48f28819b0e2c4af9174816707bc0668f2f029a02cc7a08215042e08447938f371e523a3c182838b00ee05766bf87fa816705747268d9f1e56199c2a5814d019a3cbc03081ef01663c9c109820d1e6e3ca41828077104a215411484490e0102ce2a5815d1c9a367c795814d115a3cec0668f2f01aa0a1c1078f37060a0e2c05986b909a23f1c2df8f3d00f63b22143c15d1c9a03041438f3503123672143c0cd1e5e0574726828b05f23ccc9b18f2d047e3ca46cf8f2b0cce152c4568f3b03de03541c393f3107620f497288f5050e1ae42688fc70b7e3cf430e864e85173ca403b8e8f0a960574726814d019a3cbc0f793b10b8a1fea0aec14d115a3cec0668f2f01aa13bc2748f3f1e7248c4a3b93e50d7216fc2ef8f411e8a3c9c0ae83071b7a4ec479b820f1e5102ce0668f2f00c2053405981ef060a4c8499d838b051600343fd40b3829a22b479d80cd1e5e035403d807701663cf47948483041a083c7938f371b7a16fc265493d8bbe3c9a0a6c0e901da0532489c24705a20ae2456ce111b55208e0c48f348b8b0e1c2e18f350897062479f41c584a60afa0abc2bf0a3a0f74a06414d9e56367c72640cf81ce4dca066c0cf019a39340ab8e14819b033406782071e56039402e82151e82084c79b81ef120a20340a696931e620c040aec5591e8905360ab80ce819b033c06980cd018e361401c803b1e5a3ce4122829305221ebc1d1815d1af1033e7938f45019e39340e2893d0b89033e4118f431c2a0e046cf8f2b1e8a3c9c0f78dd71e6603ac17e874b08963cd4067844f029a0c94400883a88973d1417e8d9f1e560e040f783971e6e112c49688ad1101208e4118e111e75208e0698c3104331b4414941c59e4e07bc0698e4d0b8a039410c8f3f038a053492c880f120a13cc27080391e863cecae38f2c8b8b3cac1048f3704163d041028f2901a6171414982910d720e047a293050ab20c2441d8823116623cc0738dea8b8b3cac1048f37040a3ca4127824d1e620ffc1ef823116be1fbc5ac42199e8a393407281ef1c1e24f410c8001000600e43fd8f2d05fa0c0c4898f331bf23cc210cc93d01ca07bc10c8905000e55a210cc05d03de039449e92f125b63ca4184820f1e6d071672680d31e7e170c2e28f411e76084410582191e523cac7a18f4501ca571c49e92f100723cb2067cf350b7e033c79d85c91e82085c0e28f36819f035406080cf246d385606080d313a1384e10887de9c230304a2b82248433085410b820b1e4e08647954e0f8aae15642a98f3b1e825c4c79e4deb9cfa3cca49ec3810182034c1489693048a3cc47968079060624f46f5938f1c9924f61c096931e620c0c03c80d305220914796801b052e030491b8e4d043224f47a185570da23cea705c00b1e62130435c956a922708647a18e4d01a6091448995c71e76136479c80590d5651d210ccf451c9a039410c8f2904221f82704d69300f23cc2271c2d106710866726821909c63cea10cc21b0286065c10c80771c1203547268d851c1600bc1288245049a090479684d30daa24f496485531bc63cf2705ce091c9a15344114c6998d2132a411c10500ee07bc06988229c13034c72680af06060c2417e8f311e6e3ccc1268213041e3c9c7948df91e5a00e49788e0387020a426fcd2d5086e54fa6f8c9451bdf23dc002913a9bd7082410b8f2b29ae3d026f1c62d14925c3a6eed2371c99376e10981609baf03e491b8f43009a374e2738f389ba3103c95d4dcd81f64e6208fc0e9023d211e1838f44883b5164112c4d51e7107160318d9f1e5607cc2a480ed070a11246e68dd310764c4445988a110a60c041df8225038a01dc6e841c5838a211c451948f0839374e6cf8f2b03e6018c98a80071ba320946e7c3091e8937366cf8f2b01da07cc42a867104512196432933b24b24c8400393149b3b) (ReplayFast.packedGroup 6 0x9400f801900263c9c0ae838b1e6e31a40ba86b91afe0a941c080b3070e3cd40048f3308b6110cb37814d00be259c79895071e52046403b858f128a209c11f88f31e5a25ac265400998d203bc6bf81750d72259c79880131e4e05741c58f3707023d146ba8919001201dc2228946801303bc48c832500123edc44242a5861e0c4c7998f3101de259a087cd7f02ea05741c080131e4e017c01586d1269e5a4c1488f451e863ccc79883150e9603bc79b81ff021e557420c8801237107460ae838100263c9c0168019005601c491b80c3018a0a44265925b1e5e163c2f98387104505d601684cd00263c9c63480ff0a8a157c2ad8f411e7a080403d814d261e00b42df84ce82bb05742af8f4100263c9c2a28201029a03fc634855b1e7a01ec3fd415d82ba3d040388e4d005a132c0ae815f9e82175c2e2415d829a00b426686b90996163c2df80131e4e31a407f8d850402152c99b80771b763ca4797811519e5044e9798a26821f01e40098f2718d203fc0ff810f1e66044c797815d029f0c340158e028227004c79381ff00f2017c634838b029e15142af88251e823d1445895b8821f004c79381ff00be31a407f802d021e3cbc1c581130a8a157caae8f4102ea3d12087c10f1e52045c08a80131e4e07fc02f802b1b0a33cc0af80d70a8a157c14c955d1e823d141c08175916656e20afcd85021e3ca408a811719e605d479e807902be154c7a24175821e3ca408b8115005a00ac6c2855b02ea3cbc67984d30b7e055c0098f2703fe31a407f93a5123905d62ad814f80263c9c0ff8c6901fe00b41c58113822622bc2114113a6224cec0a793b5144d043e0098f2703fe105c14d80ff032e043c0cf861b02ea044c0e88f3d24d61c3441b41d181fe004c79381ff021e067c63480790c3605d40898f2f0716090c01681d109a616fc99b95b709f64d1a0e8c6b9063a3d120bac55f0ab63d0430e8f3c822701e463480131e4e07fc02f829b032e044caae88f31e8a057c35c86d30da2548c7a18f3d0e961c3c39f415f80263c9c0ff8c6901fe00b401584d30b7e4cdc0abc3810529044e2a28f450ab2154c7a08f3d2afe548c3c1926c821f004c79381ff00f2017c63488451afe2092009cf4502ae004c799830b061a3cc4797811310c2043c35c9028821f044c430815700263ccc1868f2f06163cc4121871502ae004c799810f061e044406b802d09a649b445d4113821e3ca40ab80131e660c3c79b830b1e620f7c1868f2f0486140c06b8c6901fe00b49968841054a067c386870f0c36147479e401382ae035c0898111005a00ac6c280131e5e05d479d8cf309a6057c14a4175821e3ca40ab80131e5e0c5479b83111e620f7c28180ef00ee31a40e88e4d00ba155c41288b102ea3cd4223841e83a3055c06196e8802703bc281815701ae043c7948077005a07447a0855908ee39341448f3b27fa03bc06180131b2d0a2607786c300260a2479644778a0601840878f2900ee31a441392e508ee3cec6f7804488ef055c06b847689e713cc79f4477805a055426541d18a9a0184077850302ae043c794807702260444634802d104e4b940e88f370a06043c794807702ae035c01693d50b81074606b80c306263cc412181d1008a393423b8f3a8a07055c06b810f1e52044c088802d03fa07c47a08f2b1b3e393423b8f3b09c2323223bcd8509e217ac7a1925509a5055e0878f29005a11dc4358f3b02ae07f49ea8f4082af009400f80b308ee03640ab8f2b1e8a373479987510a9a036c4388f371aee3cbc0878f2900ee194c48c41579e8a15340878f2903e2194c2818f3d1e8a009400f80b308ee036406d8d771e5e018403b8c6901fe00b40158825104e211447989670e8a3cc438681568ca721ac79d8477005a4ff2281c50308ee00b42658f450aa6009400f80b308ee036406d8d771e5e01840878f2900ee044463485bf24da3d040fe861d104a23c432944779aee3cbc0a68db51e62043c794811310d63cec2af855b1e8218ec79e8f4503fa18743878477175536d60878f291b6a07f40f88f411e56157c5318f3a9b6b36d42ad85029b6b043c794807718d215146bb8f2f00c2209442280ff00563cf423b82bf07ba39a47a0855f0a0721ac79d44779e7a3d142a2807718d2018441488c7104e23cc3868a2d08ee18747a0855f1e761b0c23c873f0ad613fa23bc545005a0064281850108ee147c2588f389b3b147428b863f0c6921c60a68f4510e205540878f2900ee31a40fd8d771e5e01846da882711e600b46e98f411b3a1b0c2678f3a9b3b31a4b42870d1b39374e6bb8f2f021e3ca403b81fb1b6a00b4a1185c19e761b0c0ba85c11e6936d6088810f0ab2155c2a98f411e763cf4936968890e31e9c4384d9d821e3ca40fd84171aee3cbc0888c6900563674798854d12cd21c67a2810f1e5207ec20b8d771e5e018403b8113022231a407f802d005636143c386851b3a3cc412183df10e20a943878f3d0a9a2094422819f0c3649243f1487180ee31a407f8871265a2114410819f0aae154c30d8f3b24d63cf26cec2bf2b820ae26bbc1531b3933ce36986d50f0d31a67a282fd1e6631a479d84df083a3932634cf4505ea33cc01582911b6a3cf42ad8d7706063cc438b802d1b0a0d646344db59aee33cc17a802b09ee373c79b8db51e8a0c0c79892850e52))) (q (ReplayFast.packedGroup 6 0x4b241494071802213c472640119e8a055c7a180110d721af435d8f2f1e7601c4796955b01860182038c1571e86004435d8f3b0d7a3cbc35c807101863074149407182ae3d0c00886b90d763cec35e8f2f00c348dca8888308023018479d81570021018603080711e66367c795855f1e82199c5d9855b1e7a03140ab8f4326c6515c34a853b2a6a5b045c0407180c2156c79e807b1b3e3cac2af8f4103ee199c0ab8f430e9205342a280c506320bf43b089ab100a515ca9a406182ae3d0c3db80b300c23cbc0388f3301f24e12038c0611e5e30c40e881571e861d2c18c87b703de367c795855903ee01c479b831505220e5c41d87611e6a26bc22792dc80e31564436892c80c3055c7a187b703de367c79580711e8207dc0ae8f3702ea3ccc077874b00c224b20bac0711e82367c79581f70ab2055c7a187b703de019405980f927123cc40a6896682bb15640ab8f430f6e367c79580b310d23ccc1878d8e80c301840ab8f430f6e0194004888511024ceca4182852b9a3cf411e8f2d0906012c01841579e8a057479d885d02ae3cea0aec54d03aa3ccc5e9814d1b3e3cac0ae8f2703e605d410c8f2f044a01e403d80771e623cf4794924b1f8e16fc35c8dbd1e6e17a4acf422583a205342a6815d1e4e017c0ea8f3317a6367c79581f3105223d40ba82191e5e1d4433388050a3e089479e924b051617da112c1d51e6605747938d9f1e56112422542199b0a1b446ca951114d2257c24384d1223a0a520bac1d51e66367c795815d1e4e07cc79a844f00e23d04333817510ae200473b41d59b3e3cac0a6815d1e4e07cc02f80f91e8a15340ea9363246e3cd4796801d031e055c79d8d951e5e0e1c1838865235d0756a2c8f390312366a0e8c0711e8105d60778d6282bb05cc79f828702e63cfc6cf8f2b00e23d040fb815d1e6651646e5415d82ba2f4c18c8d9f1e56053400480b310be3cec0b88f35089e01c41148f41109e152c0ba924b02c23cf4aa7883b08de283a0bacd9f1e5605c479a844f0452213c4778071288a3d020aecd9f1e5619b46ab415789721074799822528ae031479d8d9f1e56359c79e80830ea20bf4032854900c605340598157100205cc0c48f271e6a07cc2278827135e4a5c4c241579b3e3cac73b844f1045053e087811389e23d0a087c95f043103ae53c95671e5a00e407d8f2b00ba036c0618db3120a2034149956b1b423cc418088ed1b4902ae1ce839505c5007e33f86b480273cc4aa48f28801701940ea400980123cec2a4814d00123cec0098f27001607cc5318f2a8017007c0058f44803f007c79780ab0702043c79b80091e7635b400f8f2f01d63ca40098f2700be31a40158967128a3cc411f83f32a0a541c796953f0582111496f8f32821f004c793801f1e5e0e2c055cf4500263c9c63480ff0ff6002e0048f3b003e3cbc361800b1e8203ac794802d00f201ec4d18f311e7a1574318851d0e2e28ca00fc01f00163d041888f311e8a01e4634830d1e6603bc0098f2700be0c5479b81ff1052231c05580d701fe02cc9dc930e815703ac79480091e76186c318854f1e79007e0758f29022e002479d802d0032007c012802b1b0a0a441498c7b0d9a004626e8f42801700ac0088f2f01560c5470180111e5e02ac18a80131e4e08040048f3b0b9203ac7948117022a31a407f802b1b0a4f0441e88bd029a4cdc03c807b00163cc479e84c107e61ae475582990e2e0e9c3c340ab9e6e002479d80ff00263c9c05593c1107a22f498880111e5e08042e4805f18d2053499b83011c1502ae0088f2f0702004c793820100560a546df82908023004c79380ab0716004479b40ab80123cec7a286c300263c9c10085c918d203fc0a68dbb266d00460558f2b00223ccc0048f3b01d63ca40098f2718d203fc00c8381070e3cd422d95071e6201e408780db01ca3772087c2010b924c3a055c0111e66002479d8f450d86044c0098f27040217240758f2918d202cc6cf8e4d021e01e40558dbb1e6236f49d083811e6e3cd422d83f30885044e0048f3b00263c9c07f830b061e3cc479b838b02264f02087c14d021d004607780131e4e08040048f3b0b9231a46b68010821f004c7938c690402002479d85c901fe4c3a008c8b900221302075cf4501d63cbc0098f2703f2002479d8c690d86155c0a781571e6603bc087838b054a3cda0abc14f01ae002479d80eb1e5e1b0c0098f2703f203fc059830b061e3cc479b82431b6e0f7c1c588ad0b7e24ac7a08861108212f40cf414f829a002479d855701d63cbc0098f2703f201dc0a782891e65053e0098f2701d63cbc08783871e6a0e2c79b80091e76155c0fc8c6900ee017c41388f30d86116c3a1874713c636aa087c00902ba3cea075c02b01d6043c07782811e65043e075810f0056055c0a7410f801235ea075c0091e7600ac0758315029a0a441c0817481d7053435c8f37021e3d0c36680eb00123cec0bacf4502bb155c0a7c0131e4e01dc0fc80ff18d21fea075c0091e763d142ab80131e4e07e403b805f18d203fc016802b0702053c79980ef05225a4c410882701ae3cc442088f307be067c30d8a490a3a03ac79e410f832e002400986e321ea3d6c36b8781023100260e88e4d00263c9c0168d85001208040fc8f411e52157c08a8117099624fc2eb84f31e8500260878f2f005a) (q (ReplayFast.packedGroup 6 0x1549a242e38a8614fc23e851c854b020c2ae95428027004c7cf8f8105863e4a145c7d308d10a263ea846a850f0844aa342858f16480a121c32f08d108961dd84e91e2507562068401035907461a2825b2e560a7c4cd81bd06d105d62c1970482bf184ca62414f823a57a42d2414d8f1e4ac2089c50d2835043e87090e70e1e435205fc0312436127cb7640b3880e1e34a1f40b1a50e0cd2055c0f500a202949978647250e4d42038c3830841004e0099181058e4492009c2c9058a447a008c0ed284100262049618800b14ec39a926b0c7e150a001c5070e4e51aa000c0030702004c79780011b5221ba001c001000600040028da91e6100160588f3700263cbc0878f2700223934002807101b60024059824d01563ca4978803300723cb49af82d12b2d02c66e7800081570fccaa49505259a190423a4013908e0002003c3db0f7e0632002c00100e203ec001cbd31e6500066bf814f015600147978001021e3c9c03880db0022393402e92db000600e43fd8f2d0702044a000c10f1e4e01c406d80c30022393400480b31b0a01e403d8077016200040038f311e7a3ca4482824d07e6552440495051d564b3441987290c564c5423a955f27b50016055810f1e4e01c406d80bf1e66053422280051012203c408801310aa2004795832503e6233a002c07101b600447268905029e00040024013a60220cc0878f2700e2002422e82371e6a56049f98012829b02ac0a68005029f043c79381f31e5608047a080111c9a13a479c8a6309de3cec9f28f3e800b02fc799810f1e4e01c406d80c50022393402e932125b6308c99d80050b7e0a1425f86b909a23cea0a6c10f1e4e01c406d80111c9a01e403b80b11e623ca44a78866817f02ac0878f2700e2036c0088e4d01f63cac0f993a110ce3cd41c0845b017e01e403b8952817f043c793807101f63cac0f980db018a0044726805d25b6000c01d930f1e72137c2df94771e7502ae03880db002239340878f271e6e07fc05586df1e5d02ae05580111c9a02fc01c8f2d0227091403880eb81860a4205fc10f1e4e3cdc0ff80111c9a017403880db25b602ac0878f271e6e02fc797838b12f902fe70480ab821e3c9c79b81ff00e2036c05f80111c9a00241c081131e5e02ac03c807b000e3cc479e824d01d63ce4afa8f2d262a4bbc9b940eb802213a472640ab821e3c9c0ff80111c9a0e0405587f51e6502ae03880db0022393402e810f1e4e07fc99093110702002405980fb01d63cac3d780ab260a0b8c79a8f2906aa361c97c4113821e3c9c79b81ff00e2036c00886df1c99043e08781d500e203140a64071802239340e88f3b00e2044c2af8f4103ee080432741138226074479d814d8022393427494771e71044e03881d11e760044726810f1e4e08040af410f83a23cec0088e4d0bbe1712038c0111c9a360c0e88f3b08f60534798808103a23cec03580710166043c266952501b2132c3758f36821f074479d855b1e7a01ec08784cf0d72044a087c5bf00e2043c79782f901de0044726805d1afe074479d855b1e7a01ec41488b511ea3d143a893330582157c7a080d7029a3cc46c28e750e823cfc38685d50bba5c220a6cd7f03a23cec038810f1e5e0be40088e4d01de01744b3955d0d7223cc7e38f3d1e8a1c3c9f441139afe01c40878f2f05f2004472680ef00ba37c2087c0111c9a089408780d700223934089959b1b05047e02c86ab27a235e2087c10f022700440898e4c821f0754368810e80e300447268f3300e23d0c0ea811f1e5e0c34368814e823f053479981d500d605d4059811f1e6a090c9c482890a8a157c2ad8f2d1e823cf47a2823f00f6573418392e505162512121c11f1e6a053479981d500d605d40388f430022393402e80b31e6201e417f902926764b94143824301b215142af88271e820a2e1cc95b51e4d090e7988083134a090c79e42879e6201e40a680111c9a01741878f451e6e170c3fb411f9e66075403581750022393405982871e5a0a24798902910c24cb408f828b1e7a020c06c830f1e8a3cdc2a6870085170a1c79682891e623ccc0ba902910c24cb408f81d500d601c47a180111c9a02cc27b85470e023cdc18780d9134a090e36587211e8a1c3c4d4411f84860bfc03c8f3303aa0044726805d01ae15142af855b0e023d0479e8f451e6e033408f936c85133ccc0388f43002239344a48d82850f3ccc0ba828710124c04ae68f44850f0044726814d26e508f618584e284330c2caf74203aace4b5437c968682eb080c7a281751e5e1b0c79d86b91f8e3cf42a9807b00d60c1c0088e4d00ba02cc0a6821906164e2419a855f05a23d04796803909de3cfc96d81f704023cac0b78f26843305341018f4502ea3cbc3618f3b0d723f1c79e855300f60c1c0088e4d1e62090c2748f3908f648c42678ccd2ab23d0416080cd09de21cc79f95b51279080e0ba8f2f0d7208643a3832b065e3d1418386c31e760534059854d088a0044726805d03de3f1c2af8f3d1e8201ec08f8f370406209441488b1116a107c3a0911907ba1c347488f3084331ae40388f4304320ce41878229a54a1c2210cc3270022393410c822589be3cea10cc0711e861ae438480b303de157c14e41ef80d6036401484cc82eb1ae40ba81d59e7607460088daa82eb0c34008814f1c9905762af87e282af) (ReplayFast.packedGroup 6 0x102c3ea87fd183e309410f85fb253e55dc1da866f118e046c08e96df19a21fb468a4cd18faa102c56a87fd183e309410f87ef0cdd231e0cc8d3729624d0a337c5fb2aee0ed494f88c72686224442592c30cde2db2463c11b023a5b7c110ccf71971087e6128c1f15aa1ff41de8413080a102c3ea8cd1043e046c08e96df197252fc37e8cf6843f2db40cc94bf0c2a1bf4abb83b51afe4d0c44488911146212c9a092c3082e087c11088c719ef1fac65e48c78c2a55dca5f85832dbe23ccac188c702fa1b4467b8e9c99a31ff456a8c25183e33443f78d37a97e066437e88110c2a55dc1da93431112228c20c87ed1905334656a8c1f0faa046c08e96df0fde2e3a612c40508161f4c61287ef0fda11246504c97a596560c2f94c2599261fac2248c96983f102c20787d329ba307c2248c2495af1fbc69b47fd877a102c3fe8cc9297e1bf43f58cd08ffb0ef4a5f86fd0fde1ff2344c7d50f9e160c3448da095ab102c2098da915aa2b5c58294bf0dfa1fb45814ad78816104c6d487ef15ab2b5c56794bf0dfa1fac56a4da98fce1fa42058b6c9b4b1ea423d8493099936862c1815f0c2631344d2847b0b69367e07b931a9923005cb734c1582362b0460a811d02be32426cdc8110e0d365e016801d0281361e666895697af11ec62641c183324b3c94781c0915706642be88ab17ad314662896731829261e02c933c918f160c4c386cb118d361629185472465360e36592309aff57a495440df81be023220cc41917ad35ee1da95709aef12546564d758f0621a261fce55252206b255acc3f156a088c6104d6d876a55da6b3c58b0cae282c3d494630be523ce3d188f32595358e3bf85f49aaf4d2c1b445dba80a176ca3194ec9aa31dfc3bc8785038933e63f387e51a5504460888dda8e2b1c5431c4cf7822a06ca660c6130996157cacf84ce934b04ac09b80308fff054c3ff494583e22692458c6851161211e4238944997f137465f49878f1a261a61bc509186d32d607096ce991b1c8c3af41a580560692532c0d314c9269e07c89a698e3012c9ca48e38c86238a634c32f2751313630996f6885f0f342174a458e5e2912281c63d294507660ec8502840b071c1024c318e4a505a611c7a909253076391946a841b01d4b5841b5841a06d25fac72f19ed2f4e20590ba97031cbc8624a698f4235420d2c0190349299621996d694c718fc65a4a45881633e20d4c65b03511a261ab8688944f1bd49704a0f88f612142dd41dd83ba33f24f1d24b0a7d27361398277048e5bca49fc0f3217917562ad8fc724961754679893f1ca50a1e31882869357015495b49a581be37f24d1c52f29c24abc4a8499b83f25b92055c2dd015526161c392f1015e4faa141d31126760a0ca2a48bd880e104c6a244bd856e12f445e80d71ca613324bec05308fa14bc258496b88ae1f5a4b3c63124910eee3be8a44844b089426d83ba844b089427284ef1e09089611291e892bf0c5414b480190020bca4a9c6570c7a288c99594a2929f184442e92ca92931e8cb2c49478e5e5c6a4a2c13f0e6a489249ec23708e11b2625f86c8925b065c31c492b8826313a2e4c40d0b9123c64788f60923b183493449198f42539247ad4930f7e49fa479d5830be923c684c88d88487102c12148ed823a16920e0c11d038123ae626935b1675233e1aa81152b65231e3d685f4917b0af415b868501ae133245dc3c92bba04d495d48438cb6210c31b8633041e547245cc0d90cb222e4421c7d1108522e631b8633288e1df43c0965123d61f8ca838720916719643ed48b1a8d61c843948874915b101cb2b48a982220d7a440c6430b6921e602b8df490e33434502486f8cfa57fa436cc5b287121ae15a825690d30eb41d7831502ad219e39586b090cb10241ea83770efe1f121e3c675078d217e3cf8a7e860310c4180485d8b0653142da8057096211ec0b385f490af0d3466048478e4e4892422c1310329007e392801e872b517c38d8417072920f6200970a90770d2449248378b1652ca418d0972bf9208e95d9425026a4e523b6c25b11f6222c3b6869890230f44ab8480184e609dc39793688feb52fc1ed47719fda433c7c09045228a148ca9c476ba21e449c1c5903c8e97126c39f474583e6089a3a0c6750f321dc239fc34513991c5e20488788dcf1b9cafd46c98f321dac364406b80d631c238ac1ad0366084431947138a463c1a34bc98d20f5194e329869717011c0601a803f00823aea375d43909951b7e18a940a8d8300ac01796af190e12ca34bc4952ac51a5602b93f48ca71264ab1464f81e6029a2f4c11d1d6517762a1863f0a3a14ea2e4c3cd142d17161e988e08b871e9c3ef41eb80aa01440f543e18e2622a41f045c1869a412c475455988161cbcb7a454f821206ba102c109040a06ba281c0f309f7013c05144f387964aea271d439099d134e2c985912459130639386c0897b00bc1c982bc88ef1e9c3cf870688971434a0a44498dfa1d6a089c68d0225111e1f9862e884700ac00c82748843085c4bf441f8e520ac420282f0883b1bfc3918a6500b2505a1efc40f18ca0df21e3c49b0d2d0eae2538042874f1024a68439d881257f402a961887330d341e4813506f50e5614d83e0864b01540258190863b00c4094947486230d341e48bf4860310241a695fd078e5864234846b0756)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe36032804b048a037491b80c32ab602f407586870d9a1ebc05a8a41069a164c4e28c710d561bec06d80c126c6367c9d381431b525c5c42b921b243a02e426d838d06060bf48578f8921aa45ec0dd93771a510e3630c82f7a36a0bdc8cd40b9809648dc12280eb14820f241a68c710186556c3d780dd2b2e1b146e78a2c816b019402592370186556c05e824501d61a1c1c093631b3e4e9c16080b9016a0e3417d84db074644240bf94750d56135487e43a3a74e012c91b824501d60b04061955b0d9a1ebc05e80dd00ca0e8c0bf810d23ca0e7c6bc84d523ed0e8e1c094750d560e8ca3984d51f610e8e26a900e871b136c6f840b589b60bf405c8065009648dc061955b017a09140758687016a0b6416b82c10d9a1ebc1c093631b3e4e9c06e838d073e054c6d98dcf0745054e0259237017a091403280c32ab603ac34386cd0f5e03740a943a3887235fa1c6c2fd06123e5c86d91a328e605fc7fc40b9a6c602e418482fd09b60e348b9817323450e3602592370186556c03280bd048a03ac34386cd0f5e4d8c06e905d20ae054e0bf839f2e2e51d46da921b0df6186205cd363017241840b984db236902e616080b71b3e4e9c17d815309b602e20a9c17302fe062481c8f551f9641b401e81bf089e250205cd08f22e6479205ac2c1017202dc05a804b246e0914075838101824d8c6cf93a72de6136c6fa8ddd1bde45cc0b2817102e60e8c0a98dbd203a11d48eb9109236a466c0d6838d25f537d66fa830305fa43547c4917f28e605fc7f94df59be20bdc8cd8f9521b205fca398ff69be346d47d090e702fe51cc8014defa6c6377482a82f720c137ae02592370186556c12280eb0f5e45cc3ee4ddda6c60c2418182fd20a245cc8bc4dd79bae46c4181917c9baf0bdc17e91929b87370cb8b4dd380ee4c5a6e7c0830f0e122442e4cf18c5a15746784dcd9b96136c8fb85271f79372e8f785271f7135fe38c8d7e9b8701fc91085930a9d36fe3f38d468e87153417e87510e8536f620283f692af1ec42fa89570f0a36d26ddc751235502369a9808c9adb3eec90991e32036483407183091ad936de90d85ba9b6b44748a14db39f3a438ca398ffe9b571b543ee4da98f5e361a6cac9a50b71361e1a683c9075936160db8a869aef020c6bb88ba9aff3aac17745938f0e16462c98591006135ee02582770cfa5a6a6bbc4892095263683f8f53205e3f248488feb21151a5e4c686970a4e3d3a6b6c03d1b09264ea398ffc928b46ac86f90b31f3619b44a246878f5e09144c986d7272a09dc343840f117534de1e9846e99bb15242a685472401334626d91b086372f2c594831b16ed32e62279354992f102c2384c93837e4be2628d2bb0fa61aba344d29f0d1130965028dd50d6928061e887a51401307e29a90bc83e307c40fc90348bb317640f881f9206117662ec9022855f1ca434682af0e3501866ca86d1005e01840618292982b083c1f88e5495ab370c5904acfa57e1eea560c78d27652896215840107ed277e1c38a24933347ec8c7870f23e523ce8e98fa9230e471489789fb2de123be6c392448cc7198cb4640eb81d648da463c38720ed217603280492e1908ae80f921123f2442c7df866d0a4e08aa426c12703c5212e8ed91cf22b919be58f87e716511886025944c8a23144445c40e1807a038416286208cd3084ca9646518426081c2358d328c43040c0de93ee8c13082422f830f08860d343d583ae836b06d40f145f983c607b43208d1c8b47104441c41b5ab9e06d22a0c34d25761e1c2d693f48a4b1dfc3c186d8889b14fc092853888331bac370421f8c0615fc32688e483830d649cb40df882636a42a080df0382582a10ec70914a107066d483bd01be150442e840f080a102c0e08ca314321f5410e821f023619ba10fcd3d03324d0c44488911146212c9a0844d2585087669e81990b2e047496784191112224464292a11146212c3d888c683831fbc2a040df8a821fbc1de8413080a103c10f854110ba0b045d287cf0faa17e45af8a9f171e06642df857d023a35ec0e092cf043a222444892a11096236ca428621293a168c2a885250082037c32888ef1025150642e821f1b520ef4209840f080a102c3ea87cf0fa618246498cc9159e33740cc85f9197215046bd92ce8a8304742be888911224a8442588db290a52742d184f7010a123c2a08d768c130ef42058b6b1b5218242058b768c13182420587cf0faa1014207821f0bf22d9a304c85d1b52104c207840508160b043048a950faa047495488d311ba4a84426866911e648fa334c199258619a4b5c48f3902218546b68ac1182a31449a592a88bf3185440887a30b06590c47985f92d463332344c61113da1a2242ec40f081653c22fcc7a30b06184464b4117836606c48998117005a035426685f88d131e8c2c186112c8623cc965958310ba127c8a442e38faa1f4c171421f881e102c10f868924a11ff610881b08d13102c6d4821f16ee36a410f8405183e2b541de8da9043e1ff44ef87ef133229dc69e819908321a2464244199e364ab420c49df843e103c20589df0fde28624efc7fd1b520ef410f8ad50f5a101420589df183f1fbc65149dfa686222444892a11146212c46381992c4d231e9a08eb1082e34f4b4c89de8ffb36a410f8ad50faa046c08e87ef0cdf057c68b421f95aa) (q (ReplayFast.packedGroup 6 0x194018824f049a03342f9865705d21b4cb6095230a7633cc3e787cd13de078c3c780dd1b12003c1c48dfa81bb369c6d780011b5a2c5c6d140cd89961b542f187da8173078c09f92cc811b0184006804d08f6023491b80c502fa062426680cd09950236026973908f601840068065011a02e448884cd0196035c14c824f04a259e436040b9811a269c0268061001a01945f3847b01721b54b9c84cb0b06184c3e380cd027204ac96480311a16020403e87b7137a0ba400989b71386271c4dc83b913f5033605c94c5118a1f444ad84b0817312cc257873112b50236026923708f60134b9c8065017a031461e84cd09960a343698db4801b0194025824501ba48dc07580bd01860314aad800d00c21b4c046847b187a36d4265408d8f5e02f402580651af602341a68375287222ea05ad1f509aa4812046c3c918a251d2033c08d0aed003603384db00ca012c91b80c32ab602f412280eb0d0e019c9d387af0d9a054c00684e51f550036032804b246e030caad80bd048a03ac34380671bd61ebc3668153001a139483c40418e5a1d7a006c0670096091407592370186556c3d78065017a1a1c36681531b3e003427290f6801b017c03a80670bf6012c9d3824501d64d8c91b80c32ab61ebc03280bd0d0e1b340a980b50702036c06e81f30cda0a8c0068dcd19a247bc80c8041021a05f48e8844f19723e940828851109e431c40a88f70022022c66e8d85241500369d3804b246e036c12280eb070202d4061955b0f5e019405e86870d9a054c15180670cda07cc0a1805f00ea15343fd8dd311ee209c07f800d1026213c43993d31f4a06dc05c84e5201902e6025824501d64d8c91b80c32ab61ebc03280bd0d0e1b340a9817d019a02e41609449234a113c8df40cd80ce17ec02593a7048a03ac9b192370186556c3d78065017a1a1c3668153019a09c450296f32c6d03360be80670bf6012c91b80c32ab6019405e824501d61a1c36687af26c6367c9d380dd069a36a46e1838d2162251486082c50199019e05a804b246e030caad8065017a091407586870d9a036c9b18d9f274e019c02f80e103fe05f40bf8fb3235643fc8e5920700ea07cc2278dbb0a9a221c16082c5017246420ffc0e100ce012c9d3824501d64d8c91b80c32ab61ebc03280bd0d0e1b340a980b50702036c6cf94752c0e07fc7b88fb91f3600040f9854d0ea204044d787fa83ff038403380b5009648dc061955b00ca02f412280eb0d0e1b343d7838101b6367c06e807505ae3f9488281010a9a1fec0fc81ff0402428487982d922010b5e070806700be012c9d3824501d64d8c91b80c32ab61ebc03280bd0d0e1b340a980b50702036c0f982a3203240347fe854d0a4e010491982c1058a02e47fa42a383e601d408095390ff615346e540e18096091407592370186556c3d78065017a1a1c36680e102a7037412286ab272a09dca3a96f9081e1502070c4d5054609149d3804b01d6367c9b1923701b6030caad86b9016a019c070854907023ebc7d88f6f02a605fc3a89607135e0b5a151c245274e012c0758d9f26c648dc06d80c32ab61ae405a806701c2152403280bd0d0e1b343d7838101ba01d426a82a302fe0b5c7f181010ff607e40ff8201213e43c487d82d9ae2e111c31783eb2c710b5e2a4805f03e620a43fd88b502021d0c80742a38a92017c8fb90f903e625ba0a9c067028602d402592370186556c03280bd048a03ac34386cd0f5e0e0406d8d9f01ba09dca3a96f9069a27146d4817f1b8643e485f81f31ba50386070817f09aa469a070c38101c213547cc40e18a9201d426a90dd1ff607cc151406780ca012c91b80c32ab602f412280eb0d0e4d8c0338deb01c241740bf94750d56135482c40e180ca012c91b80c32ab602f412280eb0d0e02d40338deb01c205fca3a86ab02a61354840415380ce155c02592370186556c03280bd048a03ac34380b501c205fca3a86ab031237ac03180db1b3e4e9c0a984d51e9601d48198f4b20de418c6498fc081c337ac031804b246e030caad86cd048a03ac3d780db017a367c9d380dd1ea2423c81b80750aae1d4416b817d10ba419c22782d9073e120407042d99b5241cc13881f50582221a16bc24528ea1aac070c4d520f9019e9b1806720b605cc8d54067809648dc061955b00ca02f412280eb0d0e1b343d793a701ba019c1608a4101720d841a689c50b260b5c0b281732266404c7d9919101c2430a16bcf4d058a414a033c0b5009648dc06d8d9f274e019c8419089206a3d340bf81890ea23f0c832892f089e0c8c40d4067a6c6367c9d3917302ca05c40b9806720263ecc8ef90ff037e44b205ac04b246e030caad8065017a091407586870d9a0e049b18d9f274e02d46eb80b905820b5c17b82d922e605cc8ef82fb23550bde17b82fd1f72481c882947302fe406217bd1ab21be3e6c0bf899285b3422417e905a85af17ec9b180b51bae012c91b80c32ab6019405e824501d61a1c36680b905b20b5c3d793a705ee35fc3ee838d848a012c07592370186556c3d78d9f01ba45cc9af839f1b9e063a17bc4390fb902d602592370186556c03280bd048a03ac34386cd016a0e3405c84db05ed02e6032804b048a037407592370186556c3d780bd14820d342c989c5018221d405c8787080648741fc42f7a6c637746f7817305ed) (ReplayFast.packedGroup 6 0x5ec238487fa49642aa0a9c1531f9d0c063d5830090f7175c36d415382a6240a439c31304aa209cb664749a82a1d24a30485d8786567c4bf82170f4e1c8c3428c1d21365bf42fb95252156215e198875e90a30d243cb8914909b1c8c3428c1d2dfa17dc28a802f2b5d201e3bd87dc8c3f0f0c3ee8435243e4df449e402389f2126c2be88070dc63ed42fd802311a64a844fb861e900f27dc4034829805647f2413c77d19e21f6a40dc3d90b411fee1ea8a6e8fc712acad585ba87e71f8c1f9967e8fc71c9c286871c8f8f101ca67477187864eaa3b5c2870e311d2634596488e871c8c3ae47138cae17ca0d1c1a310991b563828fb48da7127c44046cd87e606c2362c7131cbd1b0601c8ff08d0f1dac4ef903b207d198e13582f28c431b0c8eb46098e5a2b022eac7851ac5155e1e98d2102f6479a2a0d4e7027d11d624c867511e1111e1a78a24885f1c943eb43e38c7a534a1d6c7332e350e8e209809f0e6a0bca1c2cee91f8a3bb21bad12b221e1b0c89842d7870a0e0c82742a3918e45920e8c8f91206228c43f889303a10a66a3196472a19002e16b82a314f60d4c3c2829902720e9c20483d3001616ec02c80311e3a5132005c37505ae002c309813914f61dfc53f878307a60a641d392ab0fa216bc3578275003a33047ad83a2874b2efc3748bc4874710241e992bb074e29643c186af0c421dfc3ee8111071a1d7407582ca873f1e4c3cb8b5087231f9c5d2437585ae0a8c005861314f61dfc53f83530f061e14204813907a64aec1d392ab06ea4b5c088838d072216ec3e88471086610d411c80d90ebe1c2c384922d098a28ca1c8c0590d56513216bc2a30016184c53d83530f0a0a6409c83a707a64aac134803111c60b5c50784830c8a0dd43e883d30f06102495d83a725ae04441c6847104724eb438c82f72de50e369b1860903150dd668d8a7a85af04e41d383d314f61dfc005835305ae4d8c20492bb0c260ba40c58ddb08d50ba622f87dc85af1e341e98a7b0f0a1dfc3c18a7f00160a8c09c83a704d60b5c1a9829904d2184c95582e9047208d43ee87850062238c9d6878306ea1ca438c871b0a1e46521bad49301d61e1401888e304b21dfc17b96f31b6e123cafa87150fb6192c63e85630d3a23e495087e7176a2e745bf920f17490ba61e9840908e10b5e38587072e2e090a151c40902720f4c95d92ab1f0d002e204813907a64aec1d392ab00160a8c05e839126360642151c139074e29ec3c285b900b2527c1a994d905461dfc53f82990062128c16b82e906471f9c3f28bb685f70164a2642f786263542174c05905b3579413a42d7874e1dfc1a0805904b209d45df848f05b22aa416b8bae85b31b8ca4980ea85af066434e88f9114625a41f142cb93ce32fc78b42a387a64aac53d877f14fe2d8c3f383d325562d7a14cc35114f50a3e1a483451821093639884a50c8622fa120c0f7030a515c2de422b8f16592c86641ff88825bfa033d1f128bd019643d8c010c022fe2030c523123d003e007806703fe132403080650ec203e418689a7246e056c00b80492b3e175caa2818e83ff132c2af86d50fb505aeb158b3481df03bc763415d8e921d548da414380fe3be2077ceb7037e06e47ab40dd98da0edc65b406783fe019c5469690811b1c645e9406783fe0a3c0328067011a03dc1049237002e0364066c55f2b3d023603381ff073e0a3400786d30daa003404680612d8203741bd80cc81bb05fc12087c70f1a093c0758e271c8a37b470e844f17b903360ff8067274e003c0468061001a0e940c7839f07021b4c066814301ba46847d4900920d643bc164947281bb050c06e80ef21ca400482f89632351050e6ff85d50ee103be0a180ef1b92424c83f85d50a4e1d4429d8b8682873fa4886875106c62cf2077c05f059201d422781f328e640842a692dc81bb3e7c0008f751f023d4c22781f326150336b608a4d01d5019e0ff8061149a00340ff822b0996031491b8399009200cc00c855f0a8a035404693a7249614ec0ae80610daa1b4c007828f02d65b0407580cd00ce05cc1d68355198221d4009872111e623ac56a899880cf03743318a19238a44bc8ed91a11f5203bc3a882c900cd0336925828f051a4e9c030800d05d203340a182f30fa21ca40f695d1035e140c30c96832d1a28648ea422b801a018404686d50da6003c0ff828f02d608ac67542418092364442e415d83fe0a3c007806501ee061491b801702ba1324aa1913682bb1b540ae84ca82d74e9cb608065085e4824b16846f05164e8c075816b01ee05dc0c285bd075a48dc1aa88cf002e03642ad855f09921c644c690272d06354402f8ecd1ad907fe0ff84cb049a517c36a800f134e07fc26583150522006c91b80f7049e09043ed424f8f9e11c2126c6d5049a0a4418a87dc849b0184006808d2d82003c0ff84cb045603aca5c89a7274e5a4c17486d30daa006c9648241246e162c0609523149214ec4798a132e2a1f8a115c6150f8d07fe06b80c513a1054e43f82ca82871f543e994a101be3aac925946a801f003c00d93071b5503ae07586f513122ef2075c9e91795019e293806681c335543068d1481bb301411540cd8f9e1f2c00682f3008e5a42007c00f005603ac98395be801f02340c4817d246e031426585bf00c203e406080bd274e05c40c186d5001a))) (q (ReplayFast.packedGroup 6 0x38b2513c65f1ac523ce33e8e08886f1cb447943b3886e0eca45cc42b11710e9651383a4986f36944884a418aba378a101c32f0405253e1d08a40840b0d9c10246cd841e1b323e3c6410f8d1e8e01c85668b8318fc61b41a5805a06921d0c6811c810bde1f782f682230e8408844bd90ea12f218ec31d04ed07ee3d1894e82931e3c2e04105820a05220cdc1fb03352fd62058bf4802307dc0084de38912378a038c30500e1118e2c48462980313c480243218e520c8209dd67d180104b6096813a9bdf1eb43c18f1b14fd37ae6f5851701aa53ac6f74f278f0e12042d6925c81c31ecc0704f258af60d2452a4f1b898e1b8278bc095011131ce8cc91d505da45da635d45f0cba2f721f2c9fb07ed0cfe1a483e485bb0b7419f460b83263b246ed46058c0a31cc63746058c1618146354f138fca3be26dac7e51b693c163008c329df31f9c6224eed86861bba764c195020e064a62ac34318a93b1e3c2877f2b7a1492109c21504261f7a75bc65f275d31ce3008c729d671ea406c941f0cbe17ca758c40d1846019c060823711193aae2a792749a4f10f4b7f4d118c7e06a2421cd111086349a3cac7930f293a8e60a820f1d3b53ac1bc413b882250dc1bf813b14fd3a3e10b82130be139f609a8a7e9cef1f9c55d4d89885625fa63ac3491b111e563ca879718e939d60aa8e08888f0cbc2234e0b9c160baa377c11d298510a621486ee9ce303cc1774e698e6a2b026bcc78d1af125964b284dd09ce3c12731c29f010e3e3a37bc7312c1d10a621487e70dee2eda214d7030851210e967811d10862242214c6f50ac5109e20483d30852109c11c888c9cab11a423582311371394e0bd818108d5393606996529c8f508c3ed4e418942314a71fc0f509f507b6028805503d938e633e86d89c6b18640c94e318b1e384221fc43f2b7d38be2528c529c5b195ca324e2b869a04e4a3746638e66198a712c7e71765385e06980c10671373e3068dce88ab11543eb40e18c1e038270ac7e7143132763f38a9e9937326c3028c9c9c231ec48c24e0fad8a440a377c7e70ddd382e9d682ee82eb184c0ba4e098d0223ba377c6ef1765380e06280d5047537f6945810c9bf31fbc5b84df5805e007413a4df1881a56c26f7c9370aba37aa12ac2550e3937b60c594570b7537ae2c2863d19131c5408486389887310ca318c889bcf1f9c0b54dddac2e2cca6ebcdbd0061374e0c3816f075d373e5c58605171d373602881e29b9710fc06c4dc98fa61d72507c0df05e116f66de8a0e893f190c2de85b70b6a127c4d245bd8c86161c4cc89a5094e16f26e1c6db0db2157c97a4da185d636841774dbf808e34ca6ded2950b6d02fe09980be9b77085c06c4db78fce35326dac7e71605188e31193429b670d6489f4daf8fca36fa6abc57b023a355c2cf4dad94f61e1a6d5c58d11f936a62be869b2685369e3ee87230f1a190c4b5875e9b43014413b43b386aa08541088d6f076535de3cf87dd1aee0a7266ec61719b921ce39188730fb9365632d8ea1041e24da6c8c72328be1f743f0877f0ef61dac1fc492d89ee24b243fc7230f4e1a1443f8c1c9b130a7c7b94d8586861b9a6bfc78d295915064a3878d0c8a15026bdc7a90cae1f7a2a0c4070a8121ce43987488c470664311490991f22424ad34d798b0623f26bbc2172ca6110a2edc6570bb535b6061923a9ac7197406c4d0b81fa2f7251fca3f0a4614847d14a3fa382149c7d346c58d8a14842938e62917310c472c8bdc907b3474b7f92cc86db5a8c25840bfa54602fa17dc36d05f510663c087850831155e32c87e080cf308c0334447991a5d32102c42b0aae517c2158d09069e2a342238a3f07a61714a86883d23ce34841688325048e0c2c11882390252081401882b90a2622e266ec3d724790f0e1e18db682870f0c0a149578786255a668c3c3243d164e1e185928b230f0c2c84cbf878636d265cc3c31aed32de1e18d9484570f0c115400b8786002a649c3c31b4126ae1e189aa934b0f0c4d247ff87861ffa45cc3c311710f7e1e183de89a70f0c269431d87860c72152c3c305491fce1e187f291fb0f0c47e45c187861702033c3c300cd321e1e18d78823f0f0c08f4c7b878657d205fc3c3017d31c61e18c7a98db0f0ca524c6587864332628c3c3271930f61e18fe6980b0f0cb5e4c0187865a2a5f3c3c326f92f761e191f0962f0f0caee4a6d878629b24b9c3c312e52b561e18d0a825b0f0c09644278786109a53fc3c318c929ee1e18c3c911b0f0c4464a6f878659ba520c3c3190d283e1e192a6940b0f0c8ca49fb87864e224fbc3c32a8927be1e1952493cf0f0c6f349df87864e1a4e8c3c32901270e1e1947c93730f0c9464935878624d24dbc3c3245926be1e1922e81b30f0c06c4031878600c24ccc3c324352636158898c9327287415887830ef6505493182870fb526363a487da93131a2cb69496f8c7e282a0a6c7350299210e46d8f688a230f0c396909d0a1a14444b18843270e1d7a4b1c72d0a1a112c26082550ef6233a4adc0a7128b03d43af493da8d61a1492586e08b9310c42e445118786035c06280d50a21176e3d485db1acd24be3c7841129cd243ea6a890e923f1cd494948f386661d7a478c32f008123ae023875e91c70afc467c3130fb9231e7e688bf808e010245dcc1d0e0d22d634290aa910f) (q (ReplayFast.packedGroup 6 0x5ec23888e10f0a50943bf878f1ca65c4417b8c15061e05a409a86fb0d7217ec3c186e306c25c5c9259329120a0ce406d80f51e9a14ec10687eb015e1b145878cf50783126467640af878200e405743c187823e0c82390a7222e1c044c243c18e721cec1e08ca30bb10f0602e83b511ee226427487f1078124161da88e10efe1e3c3c18785081211c4a129711065a2784534802917b9053695284090a520ed40a6845f13e604d409489050df62aec05e80c5065a1fcc9ca8275005e29a2652cecf09aa3b42651c3c5113e4eea55dc14d081214a41da845f13e604a4482836f0df61b8c9a4830f067209a413192d7076a1e843e285fb0f1e2aec37593090fe640b47a64abb8f1e032c92787f328722aea4f9c37913a304440c5414d8a520ed448287a10f8a1024238846902f60de417b86fb08120ed43d087c508e205ec1bc878f08d208e427987850f06320c0a689e104d20b0496b82310bf61ae4371844506c227cc05189d105ca0bd42988ca3078a227444f8885194a13a4074831f229d329607493ba99472c3c7a68571176212645c749f38df610241da87a10f8a11c40bd8379029a11a43c28783088a5bcc48f878f06c25c5c92589f3191f194c587414d895a053429a96f299074b5c3d0944d003a29a44f0d59f0abe5c5a482c529076a2414952851d88be1474a81860a8a3b1024382826704de09ac1878339017a2c5c01680c108be4cbc35486a10d561e3c3de851d02c24f1c0c5836f13c21e1c32484890a75307e27484df22cd2f4e72f84d51cc124162048529076a11c4382826708d2336c48292b9069a1e946e94905881214a41da8471120a295e0bd923c920b10241da847108d21c1495983791f0e1dfc48287c492cb3ba426a8eea920b1bb42198bd30539159e7038ed2858f3b7c1638eba8597259416540af878a226444f9301101e159c48293d7015e3d947a38a571ecd2c3e76f8f0f0e1e3c1a577c3c5113e203c074890495d70f1444f880f0ace4f5c57749f393e62baa585c05700b20dfa583c86502fe0dfa01dc03b1ef52bce7278e5727e63942577c4df1ee12bae0748acba7ae4ffc00049ad974612fc5e247fb8ff626b23a6c4ef09b63bca37bc731158105760ae92130ea246ca376d4e3053919965c484f9175d14b624c93832a1102361e984090a5a1ccc135837d065a0a14257847d183e5abc929808c8a531d3433286192d060f4c20482050f4e1bb45828d171a5a328c6aa92150af61f742948ea31a9242dc37b81991a791bb63f59349040a1864b4183d308122c3c6478d351a3e32943ee857b0f3a0d2475190b7033235043768d5b0dee2afe2b48d028ddb19dcb714665ad0608149a486651a2e353c6428d2d194635543768aca8ccb1fac6ae8c8f1a6a347c65286790af60d2433288e48e9b0f4c91e93490e992aee3c786e12e2e4b543c288e093c31e3c3de870504ce1a842c947fb93c23a9a3a6c3d30b421b8c102874d0ff62afc57f8abb15d22bbc5818ac7159719e439b8799069215ec363c4bf0d8d2afe3cf87db040a17ec32587eb157e2bcc5858acb15d60d2441547fb8f3e1f6c2fd879f040a0f4c2d0874d1e32320c204950b0ff63e1c3ee8433086a2f4c2388b07018a198437b856b8ad62dfa641cc831a9a34ac6508d15069219e42bd89bf11c93c661e985a1040a1e7c14e950b0ff63e1c3ee843317a63c647a24bd387a610245e94f198ce23c625e9c17b04720de41bf82a517a52c1e583833897a71e143c18353214626da583c20507a6102429682850e6609ac1be96af183e2f4a3a6c3d30b421b8c10285fb0df61d3458387eb15762ba45778afd158e1e742bd867709323caa583cb0715e6576c575474d87a6168437d86e30bf63d4c3a68d2b1a8e576c68a474d87a63d4c3cf84090f1e567c3a68f1906f23d143c2878304723d44b8b87dc8e9b0f4c2d086fb040a1e7c3c7821b0e2e3d1421a9715025204d47aa84ad0ad61d3467a8ced0932471a7aacf5514661e0c3f986951eaf01f4041853a9eab157c26585c10cc13d4e1e985a10df61b8c2fd87eb1e993d462af84cb005233427a2c4090e2e3d142384f1982f605fc7528f1927ca3d3e27490e89e9b2e5c5de95db17413d2e8e8915f0d7e476a7a2cd2106fe3a8c997839a8d4712643518f609e3b2f1c335c7eb176914761e984092bfa00241a6826702d2394c66d83ae89eb31b453d8e66878713d49e684a50c861cc478e854300a20f0c33580a1018a14749404c71aa2e1fcc6384f31a79a13d4a21812b026e31b21bec40f06fa28ac135852d06ee04d47984f438cf252627a0c61922b13cfe040807d017a032419e82ee9e2306040b387138b161ea438943df810201f4178437d84d61cd41be83df0f065a9a1efc26b14560df41ef87831e213a76a2d8e9c9103184c2c188809e7b1cbc0cec08103393cee01a89409deb4c7c4ef971f01b13b7677a8efd0e1e3b7276bd3a728b20bca156c133080a3b5c15689a49e7334cc7579559253a363c5174f37880a0ab279ac4a507c50ab61ad82ad07fa01bc2a74f338c0e576a798c4a114fd3cbe1d089b7129d3cb6398894b2ddd3cae1a492e89957161465589368b331664a6f4a638e6212845314f2981be1f5a78dc2f124820bca720c4a314fd382692491029bc729e43af4da58c8a56526b1d2d72d2628c2511ca231f8e) (ReplayFast.packedGroup 6 0x80c02292bb1a420de41a9860b08d61864118888484c30154926878713561a0413a4045811a0cbc094832b291a1d640198a07269208fc022826108be28c4ad9426187a638d211fcddb1fc10116019808d04060cbc02a803b008a1d649258a0726920dbc204927518364cbc29d84b902360caca4683d3088a0d8471a823108be05ec4dc96830c92157c821863b09a61c1c35c80e703b207c6274916883b314ec0ec83870d2e2e245bc85d116f5076617683bf113e203c9eb84e91f150116046832f00aa00ec0198619044900ee35587a280730bfc1838ee480671b8c1e9808d081211143c783610f661bf437f80332bfa2384929837f10ca1e143bf835306a2306c08d81350bf605ec72981692b5a00c493f847105ee305419980a10dda00e4222803b091e12b42e08b950b4a234c46f8b9f176a2f045d5857b0c9a4af201dc7fb172a00ec5e985d909320b1c59240398dda046c3d98883008a11f40ec8039127232c40768edd26e6137c40491d1216a47242b281f1290500e601c82611c3614b41c38b4683b3159c01c8a6a808b225c3fd803904c20834296823f17262e2c02295f28067023437e84090dfe22741e981d9114211c42348a57289a00742678051006653e417d82390f6611141b087fb11721d7cb3d872d15de1b145c248a1811a1bfc37e83d308120cbcab3842311424acca7c84f30c16346a450c08d065e1bfc37e805504ea1e8c01784cf0dfe0cbc02a8275049600bc1b7833308121e3c11287bd1142394a0ecc3d303b248f2331c66312aa46ec8334955870e0e0c8394663a09a458a1b9ced509be45b20ecc08d0dfe1bf43d983d3081211141b0889d06e64acca7c944d1a460bec00e803300a2133c0ec847108d208e445c967b0a761fec5778c8e83b3023420486ff113a0f4c1b992b30f7a198c0ec84230c161f7247bc2ff060e0c148c44373881202343de86ff113a1e3c02a817b06de394c13a8373005e092c19988a191721e1c4599246913b5794046489b87a6226620480ae912f307c6524885a446064239cd3490e71218e3808bc88f47225c259473b87a61c3e2d086188e031f945e3408d811a3c72331c3d300120d34b43865182d20eba305cddb071914a63c7836f025214a20ecd2d525ae11a2073cee31daa3a344318f02815f02bc380408d811a0f4c2048701011a02be1e980ae811b07641e9840901ce0dfc470835124a6509404684290f660d8411ec53d0c164d3c11e453d888a05eca2881632d06432c84691d51e3e451c0fc853d2366097473591992d2645da29ec45f269e478c29e91768c170f4c69b86190c1508f6b41861923aa3c7c883914722ee182c3d191e310124c044aa41d983b20f4c2048469047a039c1e988e10efe0ba20ecc3d301ce238411e845f011a1ecc204837f04725b2c3c1877f0f0a1e3c38489e10ca2076433188b88ca30f4c204837f026a23841a89253284a1942212c3bf05da2264741937b1d2d106e1df82ed113e52ac7bc4045870e0efc17688991dca3b849808044847b039c04683d3081250943d9873a81cf0f4c04684290f661024222836101ce09ac1378abb084a106c118823901425a0c8ea93490e1e478c11e88f71136203c8bb889f07060efa11ed1d506c24d1411e917723320e0c176470f9f76111422f92732366466465a937111ed109607383d30812109411c93490e1e11a404687b30e121a8496b8a330d9e3d44acf470f811a1ecc212870908be25fa212cabb01ce106e13583d308120c7e9a4814d8c16053423742f99f163eb43878fb081cf023421487b32d96109405bc6192d063c7c1e991d5046211141b0841b016e108c0738161064a42349ca89431411039e1e9844506c20e041ce9687128631ca05bd1b301ce0f4c8ea8231081211141b082c1016e226c8bb82f9063e2214406889d27fe0efc80d838702c6423244dd2d72d26358c74e8c2b02ba2d8205bc0e7088a0d841c08009077e058c44e88a1211a221498e80b7063d106e30c968307a6475411c82310812111422f823d1462478c8cc8e9d2196226c19c830d083645da44dc61904d2226c259847b123510961e98abb032a01547648193011a5b2c21487b3088a0d84b4191d5084a250c9ca919922ee0bb41c083831bb6478a212c08d08525b2c3d9968307a63b240ca8193088a0d841318aeb1a6e182c1c096bb084a10b415f8c7295d7023421496cb0f665a0c02a82d12332226c1e2920d0e1e484a55dc08d14d31ecc30c4a09a2ee0e1c639408d811a26165e589058fd62ee247bcf1f27ae3eea057c409015d226eb41861910b747d43f8c4e91e3d1cee30c87398c1611aa380c37f009205dc91b80f908e11946796837d094201cc58b45298d9e50e492786ea829b064c3288a2e811b14a41da814d011a16821e2cc7b08fa099c259414d88122c1c057cd9f141102360a680af0e0a14a41da840910ca0dfc7298529076a238417b83b511c230540888691081250949298f8706a20a543c1837f10ca11141b0813502f62c5c238830f011a0ce407a86ed04c300e42ec847d0ace1c0411f83c51136226442d883304c200fc57947019d7e3b143878eb48bb32f4c6528701041a08fc13094130789083675e84d51d7500e657583c5006a00e444c8f491ef23ddc980958080772bac01a8039007502be20484450a520ed40a6837f10ca)))) (q (q (ReplayFast.packedGroup 6 0x49ac0c987270299159e1e98e7d11c10c46005800907a600cc20485670ad6171423883110ba310dc63545c58016159c2b580330b870ccc03345c18d561c1a130c36f0f1e26bc09482608ad70c8c4c24567802e00a46828073183628ac38584b30595159668280730e6a596a29ec4ad05950026004841a871b0f4c690840906fe00cc2ef85d7071a170a294d6651bea1332216c7e5164d0026019897900120cbc1808009084f0ccc1978033047a019a188c31106f21e143bf934c8623058c0bd85f0816f1eb43f986e080d72c2c035400987a600cc204878f08e211a400580b72bfa00241ce834d0622056c3d8842d02f650d42948f211062581cb4340b788120f4c23882390066109c60d8066807702dc01d4427881211c42348209006634141a784271a42494c094817b02c614f426484c30ec226dc383453d8be2195464695e51d5514a63d883af048a255cae387608a4b1f9c60444b98cca2f2217fc4b909da0bfa1b9c52509d20dca292ceff09be4772287c6850a1d1476133867d0a1d144e64e8aa8897727c473684d91ebe000425d81bb1fa9143e4938dab0061142e7e38a2c898b13a426f91a489773f8c26c8fe484bb331c27484df234a462c12e913489730bfc27284ef1e19109601684b28837106c2b48571170d106e2b58bb683b32d343f38b568067106c1e981d9006610241bf93631071106e0988032883317e423643d587a608d442242ff85fe139c3f841d9806608d409881d8878b5b443ed4033801600ca1dfc60909610e1e39586830d690dce26a8f00863f1d346094205840a3b2a11fc387040727242748202847b3414039420389aa3a220f8c1f10d7a1afc8e841f1a2aa1aec8af40b789de13947674033913602dc20483d3040608fc05b820303e204a409a80330e46524c1b9808112861dc47978d5284070f4c01984090f1e02dca738723040657f42e283a724a61e0c1a8813518362c5c38c83930a261922101c23d07a610241df8239046218641018055025232341e9872308120cbc1b98081048e250c4fd831f162d0efe1e987230812076493f847108d6015409483730102091ca9f8943162e109c18fc50f145908f61e98723047a17141d3925310ca1e0c1a8817b063e49fc6a2871a847b0f4c11e8a5708121c8ca7c92b30f061c6c1d8d53f0ebd08f637f83d30e46076493f80550252250c1b940b7816e57f4019836107a617141d3925306a20ec41df8a5101d608f21dfc033016e17141d8870b0e4a0d441d3813506a6007c56a946b0e110ec605b83a7026a17141a883530efe0f4c01987c307621c1400f8ad514590ec605b83a708122194729817b063e0c3c1e985c506a21e0c92980330762492c38c87210e520ada1d8c0b7074e10244328e530b8a0d44afe916b0efe1e0c370420589be455205bc20507a602da0a6c0fb205502de0a696d50762186401984090462080c02a8129016e30c41e28a2c816f0ec40a696d501d602da1d8c3d30762102439c43b1829a1cea1b9c71b0e3a020c3b8414d87a605341b986190e1609bc135826700661c242048231040614a44d9887523050dce1ea923d081205341b983d508d200cc1d8826704d61a8435492850e350ec63de837300661c14342840907aa11a43c7823902f60024a7c878513c2320c502872904d2382c820871f0a1629fa1b9c0332a7e26cc385837302f624644d9870486e7102400494f925aa1e0c4d987212e3a1c1218fc40907aa11c20a6c40907a611c41e98033081254fc18f83730e161c249f8826704d632e40a6437387a61c5c48c851c863f54fc019831f13661c2a18fd53f07a600cc3c787170f7a076428e830f00aa0dbc34286fb0f0e0c7c19c9395018a106218fc6850e523f6c49a84890e3d0bfe8fa84f11e110b1e1638b250cf22c8a176cec109be44f216cc4e922710b1e5948b1b16262c4458c87951e49039e02b84b2815f12b4112408d8d560892019c40907a602bc01983d3011a1024073823fabfa23843bf84bb047e0f4c4708351081207c409a95fd24a6306c58b878310ce1dfc25d87850f1e0d8429e83a51eb6131472a97110a4908fe93f86190299039e01980e703e30f4c20483790efe12ec0ec82310c32080a0ecc3d3081227cc23540e780660f4c04684090236015409481f1046205ec0b187c92d06524c96c823f08d20cac9a2891301ce5c043d183a510b5039e20483d308d20ea46c589b9088a0d8435c87f30db63a5425c84c50eb62c5c073872d2d5e470c0ec803a847f023401981f108be1d820f8c3d3011a102493f831f07a61c3c019c3d3081202bc019403b83e23b52019c3d3011a1024019803b11c20dfc09a823f08e211a4b41861904720bdc63480a11d9a19ba13fc7e7163d08fe1e9803b24a60234afe8c1b08120dfc09a88e106a22c5c1a987830efe00cc2228361065e0ccc3ac934f1d220284503823f058e064c118845f2b665a0c4dc827f00d61314a6d870684ff198c1b986e111ee1c1c6098691084a09fc20d42c780661862022c4df225500ee01983d3081201142388619046200ec101d2bb110900ee20483d3008a11a401d82051d4500ee02a808d0066011420483d30c325a0c23484710406579401d927325b2058c1e982252086492c29d875f0e56194c85f918d20fa0ec48b44203848a336c37c82d8808b00cc1e9808d0812) (q (ReplayFast.packedGroup 6 0x27843cb84290c1a1eec499888b2ce63272287c42b0a1d260616687b325061f94166891908523be4306898093af195c677469b823a1a6cb3942cd8646584c166899d865e2722492ca4300610b3648c82cd10ef1f9c18cd69f16690b3616689d72c260c8c19987e7133a019c3038b9c859b09fc3de842906464d5c1cf87bb126621dcb0989d706661cac4f0831906861f9c54f8b7f133a2ecc0338087173a0b3414d89b3176a19e414f892516be15fc20096f51749183e80883b90c1d27ce4f083b90f79278648c89c693bb10042158d9093af0c8c4e4c72b0ebd271e3f38b348c1f183c5a649af88160a124ccc73305e5263620b93e0930330d41dc9085126636d444583b90f6659cc94142078c1e081a4b2c7e70fca30d41dc8c4492bb1f54179441f8642014c20f42078c0e30ca0cac1950322081c0b04957a8ae03dc0c740e18fca0382116c01f2d5e08b24aac2c91f6508763d9821c89f709a427d80c3057d0f261e49424926b28b4392875f2ab2570a48cc7b30e750c76b2f845b07ed0ade6a289b283bb08040ee422d936628b415b80d72b8507ae0f5822d00a20c72489d54d2c5105262c8814880270204009490d92ba2602484c68513f1004e3db807d002523f644a957a91ef2c7c3f78b1491c31fbc58f48cf8c7e500a12bc2570f0d004e00995a484af095c4cc48a18882372a24ec49d2829227e0609674913b184ca64489b95522e240438b2891331f9467d48878f4e24f2442c9091f9d176e15885db131901be03781ae91071f9c555441189762a520f5c1eb2d6d0e9e5138c3c86a710445428131046a0f4c1d3835308e211ac2fc82dd80a20b721eac72f1de90b3e5fd8bf717fa0b3c1ea487384a6238a433c73517ce544c04b937511c52196219897e90b71fbc5db48458e5e0ca43af483b8f4e1ca4418946a90731e9c394946b2b3e1f742ae84350cc120c624e925e8f471e8c572857f15cd134e3c084d30d6920262be890c8fe7584cb9847f18fca35323e4c7e718dd1ef63f38b4c8f5b1f9c5c747a38afa15ec57647718ee231dc3cc8c8a8ee31e6c3ce8d3087873cd41e1473b800a1c8239cc7391551094614a969304a2518239ccbc916522d8c5c489ad053e021c7c64721ac2658a238bcd0b08d91c3e06a81ac898b2994a9e444f898a0e7422787fa8db71fac66244c5898a259235ec8cf0a791aee64485172d8a0354a7586348ccb1fbc68a453d8a7a1f72331c6630fda1fbc6a3466399aa1fac6704655951225c450189c7147227fc53040019ebe3dac000460b853e13e493745e78af656622edc77b28c1176613d87dc8b8b110c3ee45a38e361c7434585148b1706c41078e128acf196431945658642013c20f453da8161f6a294c3492535124624084908a3b592438c450fadb61f82264c017097b00a425991b6893b189c3ed44278c1a326a211c63d0bb5102643987da87ab19d441d43c18e4e2b021cece7909d23c2a13ac0d305720fdc10783fc847b3f1c13a823c871b317c517436f895639021a8c16103150c7611680a501824b32188c58d2aa90bee5e889dc84eb1a2caa040b5816a13b427284db23d902d605a84e709ba47a211fc7fb047e225a134c9d705d5098e4e3829f1405092e2678ccd2c8908f62668fc701ae09520a6cf4f1d4900161e9800480d71cac35a4033809248e2002c8990009002ea1c85f4800b002c4e28004801700141e9803300d60534005826b17d90536ac78eb0801700cc4bc806b000a0f4c0198235001604c41ea818b29fa1c2c2ef853c80d700141e98033047a3ac40028367006625e4035412d8ae2319a035c005046a0f4c2048471047a00141e9806b025a00740168409029a3cbc0988bed03160b740da414d847a00141e9806b025a00742048033029a0dfc1bc92d51bde1c220a6c131000901ae035800507a6168a035c06b006608f400283d31d6101ae0028a8500d610241b782fb25aa1e0c1258529006625e40a642619a1e125467a424b85961c2c984870480d700141e98bec8013125c1e04005806625e400295fd00d609ac131800900661ec41a6839d0f1e002c9fa8f57212e0d343c7849d063901ae1808005801200140208427000b0c44005800907a600cc204800504c2092c7e3826906fe0de43bf878300d614ec0288a7f09861c24629944d012e3342134c70907a609d402a8261081209a423d932904ce2c5a134c3d3081209a213ac70904c20f4c20488e100d609a644382fe84970024002826106220f4c0198409098e092c1bf8d2106f21e143c1835306a201ac53f89b704d2014438584c7099214ec17f85df0bae062cad98d9d2aa212f45244261810201f468280732de61592125c0330622002c130805506de09d4994824a84eb1e3c28e424b86de0154263878f126a1c2c13a824b05420bfa130c033098e159a002c311001600241e98409084600141bf837925aa4cbc1a9806b0a76120c7e389b7029b1c2c1c682fe800b00240058311084600147e3814d265e0154130853a8847005c03e80831a0a01cc29d8a2b2651098623d9329099a09acb32414d9f8e0f4c019840911c21dfc1a8806b026a2c5c261853b01ea3342002c311001600241e9803308121e3c3d684c70ace4cbc02a836f029a098c135850f27ea00120a6c36f00aa4cbc3d6878f04c2108c3d187f311fa14ec150858b0bce) (ReplayFast.packedGroup 6 0xb44213d6671449107e017923487e71a44af2836a872b091c471436b84e6180219fc6bd28c1019648c887700c90b3e3938a5a851f517c75b884508850196032961284ff1ecc928939f13c249c2103c51109821e043bd83f30fb9019637a87b30e761564147878d0c86207c14780650ab2081c13f961d0fca1f9c61a88e9181509fe032827f040f0a3c2ac82072c3a3c4a103ca0500e6019414786770ab20dac1ca8f130fce305c1038c3b059e229c428857f084d081e1ca87e70c86161419f89330f7617ec6b38206867f2294485833f125a52221cac7e710ba2f32147c0650f660a3c21683952bca4a0a1cac395083e3272216c28f2bca3c4a147c065051e10b43e483430fce58bc5fc442d872a107c29243958f66291473b428f851e01941b587971e261f9c1ca856514650e5634887bb126623ec0b58fce851f01941478395193a1f9c5c7841f86861e5c33b96730ece223c44488ff0b32200a1cac28f1cee1f243d98a44851f10b42ac80650cee1c341b5879708161f9c4e98c2f182e0a3c20f8395186510b6032842d04ff09fcb1787e71479149673b83432c5e220a216c06500e619dc2ac836b0f2e3c4c3f38c2f182e0a3c20f842798660d2621b806680cb0d24032439580ce308c3d480c110cd0d262ac88f1064501960328349084e1c042ac86430f1a1c9cad0842d0e4e096c3f287e7186a22bc650890f298e1ee444486850f4e51ac45188b5072a492a213cf1306931564032961d00e60d2429485250eda096c21387e7126627ec3dd959f0ba2390a294c5590e5a1ecc3488da70f4e051a213c25b0ec90d262ac80652c3a2cec2888da70ef61e443d495210536081c3dd8933114a1f9c167cab31822305c2948c3a80cb019416785590f661a4438087e50fce36d494187270ece1ee468397212d262422167cf1300cb019416789dd0a4a096c3f38d8913f50b3e4ee8b3a80cb21341a480650fce2784689406580e6156434886050f2e2264213843700ce21fc03287670f762f541678932884f0d0c3cb80730e5a1db462c825b0fce24cc44786e70f7623fc34c867328c210dc43a8067110e210c21348998a221562302c0730ab210dc03386050ece1f221a4c0730ab22cec1b58797086e019c43f87e7185e305c6198349188121365218e770f2e1f9c5748aab158e096c3068ace8ab31a443d9873b0ab11a7601681ae8ab3156446a85590d3a20c63f388988d3b27ccaf282728c4b07447e745598852584c43b883113e6271c191827304b21f9c52485590c4a1a7463f87a710ca25fcacf842b109a28f45278c808c4b1ae437394f70ede0d0c51e88f918f215944c992a10c4a13e44fd4a498fce1a743d98c6f148b2f7c3b3490f868a3152418c6f5148629149cf8a4313e6096473b83431062293c3f38b00906327cc12c8a43121e39dc1a186e70f1a27cc3f38db515fe1c8cacf87a710ca307413988311099243e4878a45877239da487ce770f2e1f9c574860d121d1a7634e94c694871f9c559468d86b61a323c9c7810f25290606f8414809f013c78d4a339e0a30ba34ec88f11fe125c34e49f38fd2584454689f30c0127663c687a90b0621ca3dcc7b90fca30d460589d91a9922be3f28ca12b462594567486bac3e2cda1b3c25b010e3e02141c283115d0d4e1b3835286231e24188468d8d1a21aa518c63d19550e2e0168e3085070e2c1414a2f8f1a59e2369c7811481161e2c386d29413337439d461f8816187a4e7c78d19e51a263088688860b19f473a424182ee0902141c305050502ae4e780aa940f08e4237460188521802502c79706d527fe14f95608c03180419149e18c1a1d9a300d5e5151a180242ec29f182d1806191860113fe27844fc827f04b658bc3f386e7176a2ecc43f83bd10b927fe200842b1b2225fc4f0827f04b61f9c4fd9719169927ee6408d851a9527e61a1834516810d261a48675083d276612d8d848c03077c2b14565885634242008c2300ce349c4dc823908d9107e300857b14a90c861588321083e159400c83e3143a1e0c03794b6930356445414261881a2762004c00904c123b601581ae89f7316c9f641df83be584a027c04f09f523563f38a708847108c32b9102904f160c3098cb68f7b15eca4c47ad8f6638523c9c8270e311da63c08d7483bf2a340ef46ef8b06128c708860b8956128c27a450f8c8a37c220cc10d18490bee0bf82fa87231034099823508310b3620695ea83bf1ef448c81df0772271a116d1e71a02073499c41df8f7a0b343c583910e66584c0ef864524bd077e28782cd045a584c1c887330f16497c1918a4519fe077c5fa450f859a0e44b09844706450e461669613072210346d283228577299415d43918646143c1a186ef059a08b409f879726ae1f9c1c88b8f176a2dfc58f8b5f176615f4305433f979a0cfc60b46ef859a1904b098c47064508b6b0982cd045a0c8a1d3cc23074d143e48c8f13059a584c2068da512321eccb4a842912320b34b09840d0e561e2caf587970f7624cc46a87e7185e30a424a90ec845b1c946bf840d0cfe007c392878b2bd61c64af2850f04590b364f986ef059a1eb2377c6ef059a27e46744767823a1d9a377c9fb13f226049ab84290dde1d9c08e8495156d1d9e3b391150f751bbe47689330f761da43c986ef157923b646a88ed152127ee48c836b13f3))) (q (ReplayFast.packedGroup 6 0x150a1e4c65107911af63c587ab0fba26cc3ed8a2d088210e4b66855d0c5a1982328c7e70ca1093612686831c5d194632883c987922a3450c46a3aa7a1c6a328c3c9151a235a1d0c11d255221244d0424d87422694126452d9e62077a23ac5850f1a57e4b1e43c982520ed423a83c9151a11d43f78129076a2dbca778b7489c719fc2604475951a10b63f5870087932ec4a778bb6873311ec2fa43958df61f0a1b0c2792cc257da0f2c64703c90b96149882902ad0b7e25084a914f5067625585a7094636b2094c1290e762a340948a1902520b9446b4149823a2e62094c1490252001473f4149825239fc500812912f21edc348897b132226542e884991ec226a446c88ff150625d42058729033904a609483b50292374420783c9051a0b7c6e8840f07920a340028712851b1e94a45828c85bf05243f780050dcd0a3612e81690f8909761a682df1b0d05263d283b514020524a4587c310221b8c12e8b8f176611d45ce425d94020524a458811076a1e943e285fb151a59dc3f78b710b122da20a4c811140204a40a48a8d0e260ed4b3b85a10dc61fac59e8ba11ec217444698bc711461ca4b90842d254a0a6c4c68b6082931a44382943a82530e541da8a8d02520524a4587128293204452686e3140205245c786a3173905263488a4d0e0a48f4279840310221b8c500834d0f4a1e2412c94c102d20ebc3b4887528c21af2094c811149a280454681290dc61fbc3b24129872a0ed4348923d09e6100c1a68811149a28044e28361151a1e943c4825929820e6408d81290d2a05ec0b4817f075e21d4271948b051a1b4419b8149053a227c3f5844f2c6a09745f244e3876a1e941d78875247a17ec34886e30f121c14271876928c2194436d852d0de71fbc5b946db97262a645b38b8b16b62e5411184bf053e435a328c7ef0ed913ce1a687a5104619442794395951a0e5450086db1022522c3d286f28edb2f645f1858917b51bce1da87c30dc61f142fd87650fde2e3c5ce858917651b6e1da85a110221b8c37987ef19ee1a8c36d476596ce1d2e3518b688de72e3c5ce8bb70de61a8a389cbb70e031fb45b646e78fd62dd21caca8d0d220e54360c7ef02d51af65c78bb50ba22e72332cb3b04b62c92312d60d14f9187e3e984708b1312642c44605a7b212c42dc45fd84b618922e8c57b0bfe57522ccd44107ed162625f8799137e49ea2acc68b11dd14a667287ef1a9914963328cbc8a2344d426f820c8a1f485455f8d548867094c134442d86aa10e4a3f43d38c8614e21d1c50704a90e56348883e85cb24641724391a74e48dc026854286a7056c2fe89d4867f4e9c2a142e5951a1eb20c8c95703210b7e96983ae858f126424b8ca684c31df43c0833e8263010cb09409f809a12ca04dc4b301ce026a032c12f0061010e032803506a61a440328035081a04c41e9823517da0b7ca7e944e806b1bd443b806504c200d45568042812b49344d5835f27d9010e032823500ca00d43c68261108e103404a846d0c8e500c70b80431afd025603280350f1a09844238d7f086a010e323840d0266143c0f385370b12010a01ac06504c2191c20680950e6a4054680809f118e00d204fc2350c8e1cd420690151a02489c04f94fd2dc2042421684c11a3900d620686470e6a4054abe82c7065a0ba401a8c2317ba10b2163d111072a0e8a01ac40d0c8e1cd480a957d103e027c3d9869129fa5b840848a11006a34741638e270c3e073c38142c788b60e4204ac065046a02520fec55f0fc105760ae9025040242e20aec1f903fa41a204ac52902ba1d7c03282610c8e10340ae87d70a5211c434882730a2210ac21a843305ca0b1c61188b9012a02240938f1125990b1e03282610a2210cc21a869104e614a43d9840d0c8e05743eb82e505be06dc508950d058e022404a852511710b1e2388181058d14960628eee85cb10342388647036e079c4e194972ae60b1c6118a10858f11c40be844505c90576032840d0a5211c4288842b1cb210d413086470e4e1cb40ae80892dc2059c093817d03024b343898a11058e1c5c0e7c6592b3d057613080650a22025445c8c2304c21cb40328095081a14a423882df0c8e1c9c0ae950d039e29a4773415d8f66019434881e7292e046c508908512661494385815c8a531a44139851100ca0984323840d0f66116c29487d71c4e37846f9816b0ab20ccc3854559881a191c3eb845b1172308c33686191c4514a6288842b00ca0984323840d0f9651749448435012a022408492cd077a019420682610a22191c3e5945d012a022408d872d0e4e14a2288c06504c2191c206846d0ab20254288842d0e5a0ce4432945f1b9e0b1e8428933058e1db478942c780ca04fc3d982c68a23191c20685108ab30194206826108d611b432380892dc2046c0938511027e10b43968e17259a3c44294ca11210a24cc3f285259116019409f8ef90eda2f3a288c727085b40543ee43f3883e26aa01ad4fd013e0b0422281b70e1600d21c8d1110746091c83a40358722475487791bd1f5205fc0fa8941006a3bea1c8c17d0302441c8f18fbb1e3e07d479d42e59b8e35f46fd86c11bd10b7e097809a84c30194348860106d629d413083f30f1a19146bf82e505be0e421f9c7b300ca1804348836b04c209641f98f130fca1f9c41892830e963282130c42b04c2) (q (ReplayFast.packedGroup 6 0x203c072805d0c8e01dc02d8e05221e033c8a6915f0162153417a8824815b149c02b932908f612bc3988e050212071c8ac80f1015a0502078c07f18da11ec53f89b705420cf407841c780b6149c02b932908f612bc398807f021231b40e385fb0f4a1ee46129463136e494a3dcc52700ae4ca423d84af0e623814056c64701591e96a2b8192838f04240e38e9f000a3092293c5270d9f456402d84e509de454c7658057246d19b626d91588a4f16c4290d15302fe13b62748eca89cf13548a943f3a58e0fca1b8cecb00ba453403a898722be0dc488744dd82de4122078d43724a606b2031c4ef1d95016e031805b22b213bc76580f9229a136c8aa84e522a6457c17e854d018a11ec26585bf01ee434433680f11f0a01d43a880db0182512c824805f03e6201429093bf0a463fbc3dc915680c7016c8ac84e522a6136c8aa80c509da149c8ae405b818a016c031915d09e2139c765915301f203c407b947727ca45347c290d10b7e177c8ad87550cce07dc824805f09ba0bf48af44dd8a9601d406d88052c46147c291861b0bee455a031c05b018a457c03184dd22a6149e91886cf0fb514860df92fd280d1376031915b0a9a036c2748ecb01f203c407b914d1f0a43443a885270f4a199c46640638a9a016c06d93e52e26454c8ab84e900f61484765818501f203c40b990d1229a3e1482487a505fa017c0f9932680b7036c102915501f203c407b80630a92135426e914d1f0a43448a9915d00ea016c40a915f05fa20840f981732091016e02687a50a3e148c8ab847d00b612bc2d88fee8f4b0b9c0bf8fee80b71e9402d86ab221d1ee60db81bb215204244f547a5896221e428f82e71fdd1e5e3cf829d28161f723b6c3c913dd1da6a7b9591267d00d6043803510d51d0e52086572a351c4e2ff8a808b23574c2c846df8f0636441f794608ca3190c328436386c62caa364cba307722cc203cc079281d0b5e16b84df09b63ab216bcea909de43fa151d72305ae0a8a11bc23701b11b060f68270885f1004217466393ea2efa319ce172015164e20687648a4b19140fd44f3853e3e449a144d38e525ca4b49893c89771b0441f42ed85da13bc26d8ebc896b0924454441daa7e1d72192c41d136612d43ee879f0fc21eac3bf945f191a091c39d82d12a7e3434968827104325924afc8a870cb6186451a816107b60c9225ac7dd0f3e077c63e448b8e56114435a94590ebd11469b1875e883b020c395841d08fa122c35787e10dfe1574b68873b1abe196c212c9df0ebd1076b6287e088232edc207c7ef16e90f2e1e594c0876301640298f1a8433091c10c840f083a1c8c20883b1250a12d421286a12b2a1cec21587190c824b4425d4425848e0ec4a82841d1286015402881e30e4650ac3af43b1883a091c2288641084a114420e87231286015402887c70761114610c841d0822114420787071bea09cc60e800509771454244d55919191146516873b0c661f82208c41d0c8e1044323841d048e1096aca88bd1919107609f8d22882324bc139440f881e5c9c09f42198f12086439586ff081e1c4409f80b31862107425792b525a1086610c8272881f54fc3a18d228433103c0028219256a3234691440f81864ad4a9e422b8b06128c255822a823f3244b5293c9023d0f2606180c108850e5695788c521790dee078853a86f30fc41af433d81aa51da105c82924990826104820b1d410c0606980c106790be6771919109b24632146d2a50dbe0a7213ec0d7270109d6a9692a484df0064212426b81f60cf2133c275035e5882131c30f254909764af92a4844339b426f89f0826b538c3ed412986b24a42043c135079227140438d05069a032c06480c7017a04a41da956d0e761eac91e85a1044228ac37d9299075e05a44864221942a1fbc5334135a6920f22089c2631511021e04383c910221cea043c3c9010e044cb64873a8227198c04387af07920ed41ca873a810f0f244e280870791043e9ee84d0810f1cec1da83c9010e04d41a6878f0f4a5c945008301247a168419b85fb0dc6099c08d816902f609743b483af10d2509413e956b0e2615e441487d309a6123c7938113053a192c316822108a2114c0878ce6844308842cf88d911a6241c46f826b19861b2466b426b8fd61492133c5a10dda48f409a972506020cdc50087a5069a1e3c690837b06f2099c13786ab0d421c4c2c991ff1b660ebc6e9858b0b2a12240b9947b2802113c2084135881e09aca12408787921cec1e48a8d069a1e3c09483b50f4a280433187c5051a13cc3e987d50dda12ec09a817f02d205ec34a8d870ed20ebcab58cdb28c200bc3b680a92866021c229839c810f2b445f08caf1976337c043849505f11db61da87b52c4a1e5a25dc3b50f4a198c1e48a8d051a1bb41a687c509e6100c3ea812914020dec12e8df502e605bca3195790f7250043b684bb0fde2bf23dcc7b5265e1e5e2278b6e851b3744207828d28491db625d8ad08cc72a3433147698ef61da20f2c78b082607923b2c78b03c914a650c87e711ad14963f785250a52260c662471b800213544f8471399b64a92341c0011fae135c4f842658e661a0c13286b48e0339c47054433a49a10ca373c63f123d06763d5878b0d3e067236dc7891f99198e09486628c6725dcb244485a9c65a2426784850c65194679884a50156) (ReplayFast.packedGroup 6 0x54a43fb8079102a0bd417e91512296453422f833505820b540308f8480c700f4058405f806e017c8af847b007a3b2c00890d1002a455c48884cb0abe13bc8ad91590216033c37e86fb0c2e4ca40b7805320923e14100952906e20c2413e845f22a1017e8ae803d09e23b2a01ec12722a601d4008819e806f08148aa801121a20614336401180ae3fbc02d803703ee017c07686671f0a018c8a980110a3e42f40db822710a64c4403b9155007a034203bc05f1f0a018c8a9805b0022147c85e8053014a104c00a915708f6041425886450509004602f8f850022017403b4011806e199c076801522ae15440fb807b010a0044402884f2739021602f8f8500c6454c01b866701da00548ab855103ee457c17e8303229a452c042825f0e8e06dc2bb8859044d00f68aa820509b600f2042c2f500be3e14031915300a6016c7028309060645448a5954b05aa14dc29a896b0675018e02f8f8509d201da01ec17322b100de01b915900c6017c01e4037a2b600dc02f803d040901de9d38eca806f175c2af84cb003a016c9f29153246e13b200ac0ad21a2005402f8f84802b02b4868803722b607dc07280370a6614c400a91531c0a02140db807709d23b2c7949324806f038c8aa9713006d021605690d101da456c0428667044d039600a9153006e039403b85d709aa4552072c0ad21a203b400a915322b607dc3338085044e06dc4a884ec810b213c042807681c700542734077802a454c26a8076819f015c7f7810109b902b600a9153006e13a40784085802a454c01b883309aa45542eb810922b501de9259154802b00dc02b8fef00ee3e14056924b002a06fc8688185040901de029805b0a5e028cab2847d095e0eb44be407589ca456201bd15909ca00dc8a9405f80ae3fbc0df8014807b4e9c7c24015807a3b2c00a84f122b9005601e814300be015c7f78015020642a408090491d96016403f8e05040a13bc067847b130e4564267950d0b4e1ffa02fc03d020e3b2c02b8fef002a040482481032152050c0868085040a13bc067847b22b2133c265950d02de1ebcb32827d2c8e0a6420981b4807b049c0a1403789b600dc8aa4015802a03940a140158286038c02b8fef007a0054765805f22ae54bc40b8205105e4c449f2812322b6165c084807680bf00540a180ad2496081200ac5fb0286123c07180571fde01340c290d102e641240ae91550a9201d48ab847d002a02b402f401583e600f400a92eb0a3e421a02fc08301c6199c8ad855d050e42a42b4805f00ae3fbc01e805b011624840cd82f51b76454203ac54900be038c01e80750a4611e40458959102e204c41793110ff222dc0909407068e13fc2e385cb0cf624a20aec143030a43440b9904903e6015c7f793e502ba456c925866722ae148c00a414381c6454c2748d291d96206442a84e522b206140b990d1209219c43a2410d821a45640a184e522a5050e08680e5a2b2016c27780e4821b038c02b8fef007a04340a185bf02ba455426a9153030a02b4868817322ae4124291940728e2022a0aec0e300ae3fbc01e85d70bbe456c8248109020220d440a882d1a52022c09191530a3e165c02693ca828704343a380e300ae3fbc01e814322aa492c8ab85230a8e022c409881d116e23442bb815d030a4f94868866722b50576925915722a613f430d815d22b6199c0cfc18521a10576a85855f084219820a1c4e7021a049e02d9456821b3b2c274915301c60814278803727ca45748ab915b2a5e205c988810912221bf4085c47b19821862084c0571fde16fc2ef8ddf2091041e765910f0aea4532056c03708fa16fc8aa80571fde136c1029159009a268c0c28613095e3e1486881730a3e0b9c82488172622501a01bc05b006e041c072403780b6456c0569457006d02b623e855b249604242fb861b0c5616fc02b8fef00b6152c085904903ba15cc3338569015a43447c281c92179042e02b85df019e531402684ae8213492c2df855b00b6147c2978f8501c6152c056904928ae033a056c07500ae3fbc02d810104024c3c67e82f5106a050c40a82e721a100de7658107249616fc02b8fef006e42a4084851f0a5e033c7c280e3209206f4056808a82133f1c23e855b2496554c34285f7126e53b425784ad0fa20164b4b911303be1be42874107ae2613bc8ac40d1a092040406841058a3e148c25780531f0903c60c28eca81cb515c76540cf9d9613bc10285df22b102b6a38899a80af1b3c02b852080ef0a7430c405780ee4554056807722aa456402b84e11d95015e02b805b246d02b60bf84df1d9501de02b85271c0a4ca423d84af0a3e02b48548077019e00ac07f810b020e4124072867d124e04343d096831e8103960fc847b1f8e133c2668ccd0a16455c2df80d70a8a456c4cd861d106a2104461819f0a020f7415f8a6a819f033c02b932908f612bc398805b1baa00147978a7f136e24641be83772c6a1f5463086fb0df20c6c19b914c819f015c23d84af2652009c04080250f6e28ecae4914b1baa457437d800506fa3414b09811280ef149c02b847b095e4ca4323856d024e149c02b932908f6016c0188c6d00ee48dc058c06322b101de2938057265211ec25781e5036e02b485487311c0a4f940bf816902f6456c0ae8ecb20924344072810500ee261c12482a1122218643d08e3880ef))))) (q (q (q (ReplayFast.packedGroup 6 0x1e3c201834f24a62c2c2408078870b51a41c243bf8056009424f826e86fb01f424f895086f30314065806686e3009c00b827086df59ec28b4347984607fc21f80d88637126439f43038c861a22125d5e5011108b64ee813e83cf17fc2c4413196ce2dbc2c48b70811310441a38b3d01120c6c5e5885f082225e4098836e811310441a38b3d176e022408d87e717962a345aa958d1122236c1b88b9729ea092a098c41b068e2cf40988b61068a191c044811b176e04cc5cb87e71796079c181840d2c8208b44bc8bc7082e2e84a7a88d30db6228c69f8b2683cf2edc1a38b3d0112046c0988133172e1f9c5e58b612996079c5d04131908e58fc3c48bbd17961fa409896b516e908ae34f822a811302241918bcb06e32edc3f7885f16e90226044834986462f2a044c34910b62dd4044836f88360d1c59e8aa7172e04745d08bb729ea5a045b088d325420dc45d686e7164e0de45e3937f06dd0de63cf8bb7068e2cf408e94f511a60dde451829f12d24f821b8cbb726b25a045b0436f97422e5c5db8347167a2a9c08e94f511a6237c3cf8ba10fb64a9454683930c9610ac9f187131786134c45a408990b62dd4546840d046a0f64044841a86932edc0f3c979081d022632381e701124e9c6678c270c2a54321a3cbb7000a103a06ec08701b9050e0a18e0e867b42741a4433b822a0de219bc6850ab10c762ae91028637021c9604319802a258a184c8d526b90c0e04390d2806b00d43d6424da79a093217ec7950ee101d610a807485eb021c61642ab88c20c72152c77b0a39002e2c6800a822f1ff408b42a188260f5211ec72304790a6637a8f3284fb04742be81990c4617842aa427993fe222212fc3cd23a9092e4bc8ba0845b0f6450b40b38c8a590c05989490d4e1492056c0ad14a1089e4f08b8e840b16bc2564201ae4252f4155879683f3308c75b89df191907de22089de808b011475c41f193665654516852b191a54fc00f41e5810e0c620eec087169a597459a41c98cfe1c9451689770a2a035c35141c78cfe1c9400e84ab04da26cc00f953d0e32035c28a41bf98b626220dec2a511624e4a0ddc2392bd906e643e83f4836f1fac5af41b592d234fa08cc63d255e160c3c5802d060a04ac0aa81190efe092cb194119805a04643c38f59036217c406a925a82730d7c09c836f0b7106ae5008b8e834f1cec1ed419fac9e0f8a0cdc7a708e90576a2181de82870054704412d9a721ac2093c0052bc502369b1808c824325dc924407b810e01ea085c4152b29040634086b481d326b44f840e5810e4c62000cfd709ca0002056c723083a26ca048c0910f69016e0f8884a802b18fc00a80e50e5a0404139878b2b42016c3ad40778f1621ba00ac63f0e5a03a43c595a1002a06ac03f894f00b71bfc39040158c7e1cb4074878b2b425aacb09963f02024f7c00a805b00da4d5c31f872d0f165684b09910327be0f6c29494430d6a1284666848f15522d5c59f8b990e9a3bb200ac0e926ae5aac31f872d0f165684b09810122064f7c5e283db0a523cc400a8a630eb633346f180ad0d6a370403b40ad8d3e01dc9d387b4802b18fc396810101d21e2cad096ab2c2658fc9ab852907b62f144b7810b090a02b4074863f0e5a1e2cad081012d560f6c2948015091502b67528e991cba3bcc0dd80ac802b4d5c396863f18c21e2cad09613178a1e043bd95ad0022005434f87b4821703a49ab863f0e5a1e2cad09613178a58fc07293251d32282c07280e92c7e4c94752863f0e5a4d5c08084851de602b40dc8e731b26186476440f196562c4412d8b4e81d31cb431f80e90896042c08091030a12259c07895a101ca12ec074844b0216440c28489671c5218fc09387b501d2112c396810b0202440c284896701e25684b098d110fae267c28280e5027e04843af875b28b20ef409680fb02461f641f387871b06050c1c6887901de2aa4224928b06a1050e1ed87bf05d904b606c942d2bbe074a093c0e50e5a03a4225810b0c7e440c284896701e2568402080f5285a048e68d83fe82431cb431f810682274fe46f9410d82d6088c41f410b81d2112c39680e5027e18fc29f8945089904266fc8bb2820f005c7ae84bc820b161c6eb40f18f9e1de41fe40e981e21f3c074850d2206267c34980e50082597c23b825281e303a431f872d01e20404072969d0fae4254b1d81038a520f6c0768df282031e3caf840f18c62440a074c63f0e5a03a43eb83ed07d215bca3c40eda7f21fa441f40e98e5a2a2c3bb81a701ca18fc3c4872d089a14e406180f501221d8c45d878d2e920ae2072c72d0c7e101445f87d681c71cbc32088eb2c6103463c5813f045a10ba067c569025903362c981de8163150c05092ed07a502b625f8af4814b59946684085804e020400b808304f21ca438f407ba47a1cec5094079877e55e203bd4951df901d62f296c680c72cd43f58b3c80c30a5c3d395bc80bf04c46d7405d9bce4fe202dc77b1a0258a202bc08100fa1edc5448a3923c229847248a0f09f2044c8cb403d81be266201bc5290f6e020c1ed961323a6298454484f9147100568e78f4a802300448a9803d09d9004601b847b002216fc2658911019a00da008c0571fde00f4765805d006e0044868801522ae01ec02d915f0aa603a402f806327ca177c8ad90490212040410088352622) (q (ReplayFast.packedGroup 6 0x1f44027409786b20d5c04b813d00fa06b209ec09706ae0d6409e81ad97ae00c209ec1ad01060d341aa835706b204f40828c90835b06b41ac80df0e66182c5468f3e835b004c1ab808306aa037c5c0834d012e09da082c0df0b06190c39a8105279a4b1c78d413d8f1a037c2d780970c220d5c1aa8083027a1f5c1ab834d2b0904f678d8b810e6a052a04bc35706aa020c06f813d00b2014c04b8b810c22052e4f9850e827b037c2c18735013a0eac02a8f1a812f007400b80df0b0636f43e883b1104d02161ab8085012e2a3404280df1cd20d54041971b1ada380ca578d5113ee1c0204bc7d11925021606f8a8d010902363e8827707bd0216891956c8107025c1ab8359010a0234041803109063132046c729012e1e0c38c4085826e1ca406f96f5189a1ca404b87830b0602141d585f70e31021604b835706b2037c394808507be00c45eb889c810b025c3c1808d027a28ec042413d913a025c1ab8359011a182c13b410b86ca2cd204bce6702b6184c19b408d81be38aa02bcb771552088c5dc403d805a009401589a504de00f40c08056807b163c1ac802b0079015e2c7835904de54541c5403d80ee338a00fcb35267e2d7a009c03d18461eac04b801f011a59340098657294e47ac6214013803e00f4009970303fe10fc611813d00ae037c4ef8285054212dc324819d0ddd015e546801f00ae12dc01e8013027a077c37f962880af00f4009801f027a077c611808d091e0d1c0ff87ab001a1e2c04389b907fa03d4b8086ff0d3e1f7460784390c16042c05c811b00ad042e0068649021504f60ff8c23001a1e2c02c86ab0d4a12dc60789df0c1634ba046cc23077a570c516401f807a007c04683bd02950236adf872b0ebe10c4046800d08722904aca8013007a025c00f81ff1846277c6af8d0d035a55bc149408d887e5c0c1388249012e1eac0ad94a7184600f4009843f2e0609c400f814b0a3203fc1a3872b03fe00343c581b91a1a04f44e483fd01ea02e44d5847f0776060404641b98e56308c06f89df04ca024c23c414b801a19fcb559461191a0b440e4413d8b065bb409e84f481ff1a04246401f82b6004c1a3872b087e5c0c138803d003e1ad435b86ff04fe06e43af80f518461eac1fe81ff1b1e10c415086810a2e572c3c180db0b7e0e041d788f3030202e407f83090d8a1a5c0a59259101e2b2a0dcc03d012e10fcb8182710e561ad40dc827f08621eac0068a412b2a056ca538293989a192213fc72b0d6a1e0c21f970304e2072a0dcc783037109c6149955b070d09261aa81b98872072a0d6cd1d2b9606b2093c7e92c11025e00680132e06308c266802f003a1cac61b86810d6a09c40ff8424807b004c1a397030e56308c006803d186e13347e3802f003a1a0429d86b5012e09c201ec013068e00f407a89c8807b5c0437f801303fe0d1c3958c230f5600343c58087007a48942c988c70eca4b147ef848f094a1a7c16f84f7181e3a1c17192cd28be3234a1587db03c6192c08d805724e218343f48e6f16d5015e5d78b9916c636a459f403dae021bfc00981ff18461eac006878b010e0e840dc8127094a1a7c16f8e87007a2aa45d78b9916c609f459f403d8f56308c21f81ff00265c0437f83a10372049c25484a5001a1e2c34f8c0f02820b7c74381af00ae1aac65f803d0bb259ac1718347049208e4009800d03fe5c041d08c23024e129404386e304fd092604380fd04924e7c1cd89f10312136c7eb40579372363c1fe8056824f1cac006812687435aac1d041b998461eac3c5835523d6005487582e30a7658ecb1c869f037100f64ef803c874300345468a4103e1049e2ee853b024e277c4bb41278e5610fc3d5800d0f1617742a1853b0faa4fb44bb83551aa20bba02bc22126dd004e7248013004a005c02b93cd001a3a6c0a081ff08fa02f411d9237024e4784526815b031a17ec44a8a1f13b629dc5308a0314960e844b8401388fa049c05e843f001a0dc419a801288fb563c21881270e5600341b886b10f065afa093ca8d112a1bfc4da405780ae1bfc47e86ff001a563c1b881df1369015e51d8083002e009c395875d102223f409381df00ad09269b0847080df0924123806f24ed11e647182ee88eb260462c4461a27a135489c444d8b064ef4a64444b9236244417f442f85e6107602589cc877f0efcb5244118a2e1c52207c95f14f211a2201c01901710ff64f387dc8163190c2c383c3094a1cc409b925701610fd630383ed8fce2e721eec0d90fba0c3c3af43d78fda2a52006c005085a003404443d5984637121c1c8c5023e5322006c73b07ae00321bfcad30fde2bfa03cc7ef1599003639d879f000a48f43598079001a0e0c1bf931b02fe030c690879686ff1cec91e80790f3e1acc0068383000a494c1a7817f24f20dfa1e5ca970ad22a7a1c1c34d2999003639d923d04ba00340bf94c080f3282403c800502d359dc5c740798e7648f4359879f00f2185409a40798b2e1cec2d086ff0f3e00140b4807907960d3c1c143cb8f1e0d3434a953707950e0e39d85970b421bfc0b4804109590d3e952830f0f2d05a639d85a10dfe1acc91e80050ff6021c12e8897069e18541ea823f070605a40b783731a4219a422743d58e761e7c5a78b5103ce2d221a7c5970e761acc2d086ff247a17ec3cf80050c2a04c60988b6880f3) (ReplayFast.packedGroup 6 0x3f41f1818b27ca54341108a9115520ee454740ff806a2aa207ec63d0b0a00342d88c8924960b2c384819b129500ce07e86352a1a064c019818e81fb196432d8d8f071903de6848f8681e7003405bc7e703c902ce5c98b5116722a8c404869a814710e49524069836206bc00c8068812f1e2ca7389b3145a0fa4192408f8c42472a046c9770285020e32692170afe1e6425f86030b9901deb1d862923d5017e46385da80af308c1de945f1d6e168c2ed876c809f003459a404d8e5e1d7a01ec39b15c615a4582403790da1332005c02d007a00dc005828f19d5002e3c6800b0e52003406f925f055e0134033832d009e023c051404f8f1a00f40058037009e00340df404f8016037c006878d0e52497c02683c12dea0abc1bc8515006228b409d404d802e013201bc00b01be0f0400587292e36184c3c687a90b06002c190924d006e18f4b3885bd1c5900de00582b10e52308c2d1402d80161ca406f83c118465bd401682b10b4500b606f800b07821ca4b7a82af0f1a29cc01e86112c0a08041478f3f005a071c08c8082805b184436a400b807a037c2c1878d00161844b028e69053a197c01b87d1005a191406f87a910e6171406182751c1500b63d487dd001600dc3e886111f6a58143d480df009e27b479f822b0059013e027802d805a2272027c00b053a18443d480df1cd2074c01b87d10cba160c6488eb310ae022406f800b1cd20a7432e87a90c223ed41de80b303a6160c6488eb30cbe5a940d7878d247a047c01b85b32c0a00f43e880611dae1c140279261016e05b4029822107ad013e00680df0bd6495400383ef04d61c0201bc0df1cd20a140fd402d8b06002c3d48611077a037c73480b3247a059c2fa81371e6e00b483a800b0c2227b4b02842d011100b630885830b6a1f4406f83df04d2209c17b84870621002e0059613005a015c046402d807a002c1d6894700bd002e957803700ae55ec01b8057001600b41988cea805b1ea4016815903a6124c06c402d8c261ea42c185f303a6289a005c613006e025c24f8953005a1ea406f85830146002c03b85f30cbe013c51340778f52037c0ac81550062013c51380d9098617ba027c43b055201a2005c02d009e002c03b87d102be059407e40778c2600b401b80970146002c24f8953018a146403b800d01be09dc1794077812e028c0aa80310f52037c3998c6d094603fc1778a2f0bd64292005c02d006e025c0518613093e1ea42c1878d0bea002c23d8a6f18ca12c403b88ee8017160c30987a9006e025c016878d0b6a32dcb7981390015013e01b80570c26160c7018d6d01e603ec02740f38f52289c9cc85f2809f00b401b80970146184c24f895300ae380c28c87a9001a037c3c680f7009e04ec01880f30fa25bcc179945f05ee321ca1c822481e7184c3d4858302be16d40b183988147184c06f8583003a36f441387d11de1013e309849f007a0f6c62580310946013a02bc7a901be33bc215865f0cba59f40e98be70376289a016c0370c2601f404b849f027a1b7405180f32bda01f43098037012e04f43d4878d020a015c016830518c9015e03e8613012e127c09e80a301e60df4006803d0062128c1ed852900ae0532082c03700fa025c09e813b020904f603e801d00a6209a09dc613005a0efc413410580fa184c01b809706fa00c4082847b098e1c1c17f41058c2600dc03e809706fa127c4a980a3006204143e880f30f5200f406f85830f1a17bc112891b24c212042d98e85070609a409cc3ef0fb904163c6963119d5025e30987a90b06006c015802f2c960d6c30282ad1af218f451140378c261ea406f85830f1a025c01b801b1cd210ca01bc08d007a184c1de89d9006e01f43d4800d0b061e341be8105196e21b4112410580fa184c24f837d0f5200343c696a300a624fc4d28924806f184c04b87a9001a00f406f85830f1a283c177924d26c600dc44e88c500b20db435283db145e312c1af40978e6a025a01bc12b026e184c3d4800d0b061e34926810504ee1e342c1803d025600343d4924d06be4c3409b80830d4200da046c6130f52003401e80df0b061e347348873012e497c0468a0f2de6493409c813702560fcc7c3808282734d8c3c687a90c26003444e805906da1a9451784b505d20632046c61301be39a404b808d065a38fc1ca889c812f1ea4006803d0b061e343e887331b7a0db42da408d81be39a44a8807d0c261ea4006803d0b061e343808e0b05d6023c9268da101060554095818c8107184c2c1878d006204e463696d280d304ec34e83fa809f14a41ed8a3f171101360138a3b011900f601e8083009e037c715804d189a131c3d885830f1a49349638a75190e209a026d4af189a157c3c695d7099900f6026803d0c264abc0ad804f0f62037c2c1878d299216d409b87d107be09a400582531349013601e94af189a157c309815b0106013c06f858327925a94648847b192626940188ccd0fa2273c029804d03960bcc4f3818c807b184c0ad85830e6a22049ec84a701be0f7c02787b10b0616c42fa806908f633342c1878d007a31c2042c51109d20832041c04f1cce056c30988f2809f20443c18097009e1ccc357826d010a3134309801301be1c242638a7b017a3cfc1e68352809f4abc04b835906ae0d541a680830f62037c2c1878d0c26220444e85b507e6))) (q (ReplayFast.packedGroup 6 0x2b9c0f38af880ff286c0a6869102b21cbc3ad80c50ebe1b6c701829d0abe59ec611844900fe059429d945702da1f5429f416d943637940a686db001a1a44304826f1baa06bc1108aed15ce174457d41658f124e9c2c0822502c71efc3fd415993be01320aac79f2b3e1bf46e1414d974a15a45be414ba74e10ba01bcc23001a5bfc69380371d1d05260e28829057d04f625f91be82771fac5d241398842567a09bca0d0fde297a098c7e71266222c064412d8fde2d7a092c4fb0a29042e085949301121684482411f81e62aa2085d493064504163d481af03aa00ca07fcba315522e6408e94cb29ea315c78a88dc81fb1e7c0068b3e81932cd451e810a806700cc04487e5019103de3928a2d0c4e1f5a064c79f130a00ce3d580f7006611b43f086590cb626e2019c7ab00e203dc233823904621f8432c80d9006603243e8875e81e7052459f40c98efe0fe43f086590f561e9c3b9877d0fae539ca438639148e00bc0644033801a1e7c03882390fc205e40c394d9046a1dcc01286292b2a500ca438273014e18049fc803281930a5415e831680e31eac07b846b08d2016c03880c881e34b44686841081931e7c2b540b78fca36da038c32b0fc219644fb40438086158a02dc05b0c961f8202dc0250f561e7c0068071016e03245d78bb916ae2cfc079805b173259cc8648aa880b71e7c0648025001a2cfc3d58b5708d611a43d3840f00b62ca410d8071016e2ebc5dc80f318b22efc2bf86f701e2226c55481c30332065c84a8b6281e700343cf8b3f0f562d5c1a1857f1112224c95094f30e82485c33c8bbf09ee28b45e440f1989208bcb3296b281931eac00687e7169a2cd423587a70f56103c02d80250f3e01c402187e7174a15fc5d880b701922e3c6e78cb3023a432454f40c98ef6003437b815d04b24b441a58679176a0c8c39182a50fc102de3cf87a7016b38945e2407187da2e8a02dc7ab016a010c12187a70fce016c0388d4280b7009405a87e704861e7c3d38733016e016c3f840b784861c2205ac2430f3e1e9c0128bc500e21ccc384805b80221e9c3bd86af016a07f402d40b5a4864edc8ec86bf239901c63cf87a7004a1b94381807123b207f492140718f3e1e9c381805a804b4a9401289850646009600680b7076a009400692a50a52021c6c580c912fe02d40338029178a2ee403887d10faa1f7472a877b0fc2157438c8bc90cf22ebc5ab8b3f0686087a064c28b0ebd01c64bf92a5178a00342948087004a29e403882e9046211943b996b3202a539ca0187e103fa1d642ae84b91fb101c6038800d010e4a941da85291b162ee44bf8bc5016a019c17e8029219200948f38b63175e2d5c554857f0c9a239c3398675177e1f84245838c80e34a944bf8087001a14a46c583b5016a019c17e80290486009403880c90c320934b9380f3175e2f145dc84b9010503a65548b29171212e45e48e6316c50326043803527f22efc5d78bc516ae2cfc2bf8343074a4cc2038c3b5001a4a94294808712fe0094383878b0e561f743d4861900e20614118816f2d66035c0fe82970ebe50c42d7823f03b101c6952897f0e0e0ed40068529010e1cac3ee87a90c321dec1218445219200948f3846f14f20cac32887e112b6122ca8587fd01921aac686839d112e0dcc2f681f500e20a0c10140c982ba1ad455485b101d102d61998a0680ff0ed491e85fb0b421b8c3cf800d2a1e18540784033ad06226c7bf40298d92021c5a44025805200cc1188d7b004a08e408c807f016a08a2027c0890fd62e745d9804f176a2e3c51e882a816b00a401982311af6009411c811900fe4a943f087070cb21cac040c9b90ebd00a600680fc804b021c00680250052031c0658161099603f405e8017246e03240438027052200a401280ff00660ed4006823502822884257823f0c4a25844e5811d13c901fe07f8087076a00342d085291af61864b4180b500fe02043db8d09185627f205ac3b50b4203fc00685291af61864019823104720464082855709a2112ca2c80b4823321940e780d8820b003407f8033076a16842948235047235ec30c8469081604641459683100e041208cc087076a4c6c68688710329041635883a5006a4fe48a340ff8fba18f400683b52a1e14a46bd87a7090a1dec01980ff046208e41208f5d0f1a1f8432c80d9020a112c165816f023250c49c2811f049a1ab40a5411f810e0ed41d2803505462d5a08cc00d0a52021c1da828b24be04641d2803527f209cc76184df2281046609686b114b24d9c18b41059caa26e46e440ff8c7a1e343ee87a708ee1c2439594310ebd00ce006803301fb4a9429440f181e203f459d8b31165e174459b40fd876e04c2078c3b5001a14a42d086e3010e02965a48b47169e17445a94033814a35ec0198087076a4a943f086190719034e042823f01e100ce6bd80a500664a9430c4033876a11bc07c923700920064043846b1db635ec144818f02c2034c32d951d0065029604383b5001a543c2c2863d0a5211bc8648d7b08d61f4c20587e1014a16d4a2c838c814b00341da950f0a5219647ae865b137204140618865014a1dec6ac80fd02fe51641f140fd876a543c384863d090a003429491e70b0a021c07e82cb1bda0494a8686390442067c07f4105801a0ed4a8785290cb23d7432d89b923ce021c06c8d8f01ea) (q (ReplayFast.packedGroup 6 0x26b48e4406b8e561d6c03584a509561cac6bf80110f161be437f869f0b820574047877d0f0a16146808a650576195412b8a8d052d023e047806b0d3e1be437f85c102ba30dc252872b1afe12ac05480110f16025c3d4801318461594211811702be184c32a844d006e019c4dc82391fa605c455489f11cda13847eb4097811e01ac34f872b0f16025c3c3848b01561f543ee955f08aa2742055c7d70b5e1f74088819108ba063204bc09714ca023c035872b1afe00443c5877f0f5602ac05990952b422894a8685af057206340158231035d02ce0358097094a004428d869f0df21bfc2e0815d0e5635fc25580a9057603a2055c69f0915025e035869f0df21bfc2e0815d186e12943958d7f095602a4008878b0c7a5bd4ad080970e561d7c22b8324812f18f438a802b057a1ce2047c0110e5635fc03584a50dfe1a7c37c85c102ba1e2c2d995a1094612ac05485b30b5a1aec15d851b01d101ae3958d7f002200343c5806b0c7a16141f195a1191225dc6f58543086e58d202ac055028102061af8a2e80d700443958a651ec6109c395875f00d610d404787e080d7035c03580812c0e003496884cf151a01cc00889b9011e1f842b084570dee5242047ca650e56035c03580ab0d5e1e2c54693df012e0204b03800d25a2133c059877d1afe34340d986e308a2096417e87d9004a04840a685bb0b72023c3ea818700b5053611281810ff504861fa8090816700346868451151a1f740a08ddb0ebe25ac2d580b281af020404b93df14ca00443958f631afe00343c587810ef605043ed8121113e0f4c05080d681032a34039872b18463adc0404141801a58f204bc011001a025c3bd87db02424f7c532872b1ec635fc3ad92810d42256c06bc1df01d1025e546800d003600641af872b00d656ac5178451012e376c3af80b388be053204bc72b1afe56ac546960727be003400d801906be28bc17e86af0dc601ac028845104b2007426781b3004a1f743be87e30b721f542fd805b030e023c048c9c7159e063a047c22115510046006867f1366004404789dd012201ac9b3953d2bf22992048c67f011e27742458a8d0e5600440068a2d12ee26cc3c584a52caa0c94942802b1bb61d7c22f845b12d616cc0c5408f802200345168977011e1294b2a86bd126a26cc51683252a0e0c4c31e8937012e502a047c011001a28b44bb89b30cfe01ac244821926ce57e428a81990c860acc0488335191900469ef89b30cfe0034047806b043221c406b8010811f023c0068a2d12ee26cc33f8a3b0f1602cc3d4945f00263adcb2a8313088612a415a8c648167023c9ef800d145a5c0c35e9689033619fc29483db09160c7a047ca3b001a27740478c8d06660adc033801b005633fc00885930281023e4d98a3b001a08640aa88710023066c51689b30cfe023c4ee801100d6091ca9e928514ca138c192401194764f7c0cd800d145a023c4ee80ad2d0626ccb8186bd24325a24395878b091e17046468333056e33fc2c983190a0e14ac5ee941d004a475c8e580110d8602ca0cdd3df0c31023e00686bd27be0f6c4d99703243214a40088a2d2d12066c5e29683011d066e9ef968313665c0c35e9219145a5a2433f870d0f661cac3a3800d0f5a0f6c80380112396475c36183070e7a245c406819b1ab23ce20cdc67f233e122c9818ef681af00345168977136619fc395878b0f52517c00996550fb60c4c19e853d191a0f6c1f7929d145e4c3406b922a833300344d981f12a7a299420a4195a5a234342ca418f8fce2d7a0b6c7311e4501a63d4840119de425421589d7027e074c32f81af2aae01a20aac067066632320a6c45b0315035e3c58418814710ac012407f801a286c03f80a3029a377406b414d8f3e1e24acf897f0dfa4a7c359830f01ba5c1c1cb838f0ba620a414840dda53e1bf4acf887b02a9035e5d4807f163a035c5b5816d01ba19d409b94f71696240c0438893267e5aac5ae40dd801a2cca051c00d1666063c33a80d700fe00346ee80a301ba1854491834318f21fbc62e40dd8146003403f8ddd031e1ba40cc94f71206224c06e83b518b22d2a06ec14d0dda003403f8ddd0d2209cc0c780d70f3e2e6ca8784bf2256079c06e40a3ac0601fc348800d032a09cc0438ddd029a063c37494f71206224c1b2834103264cfc3df912b097e55c40518c9e833301fc58e4195801a01fc6ee85a1076a063c374814d14365c9c0cc890311261a4413983650682064c8a084bf297e2e6a0c9c79f0f120f54376418f9752053650d86fd0ec2286a09bc25b2b26519a06bc0d7086a4a9206bca1b031e05b4006807f1bba066c0ca80d7184659ec952968107b216845cd81370eb2115c12a81991202236c7b0814d0c122e3209bc3d9032604dc238419b87b2064c50d8333018a02f444681378f3e103450d818f02da003403f8ddd191a04dc0cccfcf1755065645c92a483271e7c50d818f001a01fc6ee8a8d1a020ba458e8b3317522d744fc8675285e229c0da8c8d1755063ea988a1a826f00346808bab163a2a7459981d116b901fe50d814d11e21e7c09b807f0fba085c14e417999621efc16b416d8dd22ea20b2c20f04223a8203fca1b029a1b6c397879f0d221e242248159018a308c14e967b254a157c701875f00fe505416782d30d9a0b543c186090a761a54a2b822115da) (ReplayFast.packedGroup 6 0x1ea43cf9682806710ac3ee842b009e35ec2008032809f10ac6848401047208d4b31802700a234043bf87a9144a28d453281af01b200ac0fe82b92bca01c40c3818312361e9c38440278f3e3404546885f07b255c402a93df2c0a0a7432580270bf60144027406182c60b2a02ac29d2c0a009ca85800d07b2217c0c2816f0b4212b438287fb2bca021c139825d01a5009e14e8865041258143c48055151a018414885d3004e08e442f811910510156b028055079e10c40b783a880ab4a9443282090f3e1164a9d845d047201549c985a10d9625b4b0286b3030a217c0b784ad047e033c5a64055801a036474588b880a3014411c87a70fba10ac4de959f0d0a21940de8cd080a3010c006805100aa023cb9386e500e609cc5c48b3f16522efc11a8aa90c9e0d9a039c0730216023e02a80510e0d01ce02a80510e0e1174a2f8183030e112a02ac79f1a020152035c7eb02d501560288a8d254a54ec22e85a1191a1c12028c78b00a21e7c5468a2d254a0a74b3d842b08b203dc02a4051828a143c021c0430262014202ac00d024901465468055016e0144047807300d6308c078406b808601442c9805502ea0034214812a80ab010c028859300aa3cc4006842907ea053202ac06b008601442c9808f0f1602441e180550b5202c2048c259016e10a4021808f0f1602545468121019a1a84b80406b8086004419140518086077c0289401011e025405b858b04b21e2c3d9800d25a201ac324887106461cacb81803d2e021a8435580cd1846133404880250c1e025caaf871a81231f9c21481df04b2003459a8b8f0192224446d822715ee247456e406b816e010c0ef800d04b2023c3c5806b151a02e44b280908173003468683710bf60fd42c1924d00aa30142dc40518b92025402181df016e131400689b31a1a0dc4206808f0f1603443c086a118da0154b808051046a078c2fc86330171034604a80b70086077c0068371011e1e2c0688d7f019a03847588322819b003468680cc81c308d4006804303be343405b8095107a03840978dcc81c30254006804303be343405b883d01a235fc11a808f0f16050423f810503c60b741da80b70086077c12c81332e06038404841338f661d7c3844105830205f4021878b081a03443eb81e103be00346bf808f028211fc355823506e2308c38b845b0fbe178c11240d1846a025405b804303be0034686840d011e1e2c3e886a90d5a07ac0f686c10266082c41e81e917a25404238818105fd03361058195168502de680808f816e010c04780110f4e0254066821c816f02dc021808f00221e9c3bf800d080210ac51a821d1a1a18cc08240b78086055406883b5016d0556021859303be023c04a80cd898a26ca05bc7e70086164c0ef8259011e1c946bf8011001a2cd43d587a90f661f9461a88c127f6224c49d84292109023e3d387a90f22010c04a800d08520fd405b808f0fce2cd40aa8b5f02be2b3c0ae82590199057e00681e482bb2e3c1fa84290f761d9c49887a315fe3d0c5804155808602dc04787e7171e0254532872b0f520fd421487910efe016c51283b51ec61eec247859c816f1eac0068965001a02543d487a70f560fd421487910f7624c43d987e70fca3c4c4318c35016e33e476c8d3a822f00d41b5401f82d6007a02dc42b0802016c68040f18fba10dc5ee4095812a010e5468042812b1ecc04a80f1077a1862078c3bd01e21e2c08b82cd07ea1b8c04a800d029b1f9c59a8b8f03ca1d9c54f4121801a0fd40904145933a0042078c0950f665a0c21480f08263267419140f181e21e2c08b82cd012a0034b80812b986a1f9c7898db50772089a048c429001a568c04841178e560c8a078c08704bd025631e8f5d0b0a1e2c3d9800d0a5a045c0a281310d560f8c92b818102f604ac64480f1086a10c423989370fb20252078c6ab07c61aa431e89af00d61614006855708de5894a9f816d0e125c8407841458c7a1e2c200842b2b421ab41f18e5324ad04c631e89af049a14b408b800d026218f42c292d11a1a03c43878a30826314b431e89af001a57e49b389b28243259400681312109045e2c2878b059a1ab4b0d410f8f321ef2080c7330eb603a637f80d7933a1c82059c65b233902aeadf81f70ebd02a66118158812f2aa45478a91152610a41cf83b9159d00f6a5a803c811b10fc06c875f151a556201eca8d0e41004e008872b001a01ac047808d012e308c6af80130c7a5bd4ae58742802701ac04b9613007a55ec39580a90026128c0804013811e025c2c180a9007a00340358013255e26941c3964b0b662904aca403d8c2227b2009c09718465c0c266800d011a01ac00996130b06023c29483db015653242268145215a00f46e0831e807b44cc01e40ab8c26025a054c0970b06023c006878b249a34349688c05104d025e395875f011a023c03580110e560034b8094531d5e556469987dd0fb61984187863d0b0a5bd431c83eb082a56a4221961b033a0512046c4a50c861cac29c800d0c121294047806b0022023420a961b133e1f6a047c06b00221cac006877d011e1294304961b07a6023420a408f8e561e9c03587a9021e00443d596130f3e1df40069453011e18f431c85032a1a1f646f183db0a522ee44d6906522c2318a047c00d002201aca2987a70f521eac3cf872b021e0f6c29496130972)))) (q (q (ReplayFast.packedGroup 6 0x4860078dfc806f003c01b411f801e0db208cc00f10d9045e00781288227003c0ab410f801e0b92086c00f1075042e0079402820b003c2484103801e102207fc00f2bd503f60078ec681f7003c40f40f7801e30fa079c00f12d503b600786ea81d7003c34a40e1801e539a06bc00f1299034600796a2819f003cb6640cd801e5b72064c00f2e0d02ee00793f48173003cb1840b1801e507204dc00f24bd024600787868117003c3eb401b80360074347407f8c7e00d2036c00f1f99011e00788468087003c3884035806a286c02193df15ae01fc02140359436010c9ef803500fe332a021c035008633243f38cd280871fbc3f48d3c807f00a4680403580862ebc09d803527be2eb201ac07f174d003e01a803f02fa02c402385fb00da1f3c01f800f0f964e9c05882f3013500d604587890f1e14a401f808b008e17ec007824f046a05dc01a408b808e136c2728e210122387a023c78b0f12022c02380b901d63912045c0b9011626ec00787cb0eba00fc3c587890f1e06240c2824f0dca14a471340b9801e166a058d753007d024601f878b0f1a5cea045d1ad0f121e342eb861880db37ecac38da2806b1e2c3c4878d0f1e00d45548ca901e636c201fc03f008f003c55c403f801e1e2c3c48349007e27a4036403f807e011c3c587890e163002023c78b0f12011c1a4406d8e16387201fc78906921e2c01f80478eaa011a01fc789007e0d243c5806d0eaa1c2c706406d81161e241a480b10d721e2c9718861102a27a4048870b00da13a49bc8e3681631d44700409b8f161e243c7805c8117003c3c587890e061b9470e8757069100fe007878b0f9e1e243e5878f01161c0c372956b007e37fc175805c807f003c3c587cf0f961e3c122803e81231e2c3c4870b1721022e04d809101161b4472587510111026e3c587750ee61e2438586d68123003c0458e1d0da2003c6b884df1c31022e3a98789069101b66ff800f1c3a1e2c3e787890f961e3c1798d9919d64fe408b851f146d011e3858d80807f3684139400f80da00fc3c587890f1e003c38383a51b02392c07c9459246e38dc00d801d0502133c7068e3d0d86135c5e28e45006a0624713400f801e01b401f878b0eea1dcc3c487cb0f1e1c2c023827301361b8449e80bb0f161e3c139803f0f1203e4a2c93a7246e024400e808b09960544aac811727f1026e3c5800f0f121c2c023878f061a02c407c8091134e0cd40438117079a026a058c78b0f1e09cc03687890175003e036878b0eea1dcc3c4878f0db226ec0078d8101d610a4023827327f235aa007c0f9246e0074007406d807e02e492587cd0f9601b406489e280db02c401f806d0f161e243c684ad0c320bfa058c03f0172492c3e6878b0f121e343e5878f0e161c1c0238c1d04e602c44f184ad011601740a8408b811600fc3c587890f1a2fa45f98bef17e20a645f540b9807e1e243c684df09de02e2045c78b0f1e0b04139808a81934de429c40bb80ba35aa058c03f0f121e3426f84e909de02c405cc6191c7502c601f87890f1a4de430c8e328117022c160803f0f161e243c6878f2d0601746fd408b8f121bc401fc0b1007e1e2c3c4808b0b8603aa045c08b05ea1e2c3c4878f006a2efc24c8b3f0b7e1e3405d8bb91952169446c88ff15062ca42b88047011102c6045808717fe00fa045c08b151a00fa04dc78b0f121e3c139811281231f343e58390811700fc5ff808b064e0cb43b983a6811700fc3c587890f1e09cc04793f91be6116ca2f403f807e02c402380b8807f00fc6df8300807f1de401f830f061a072a01fc3810b7e1e2c3c780b9008e55649b28273253a0cd47578d8f01b6056c0488d611ad635a46b2803f02d604340f985692952022a048c0870172011c94e8eaf2ab2363c0ad809b0f161e3c13983810f1202440768dd881231e2c3c7827326ca16fc3c680911b1a36e427784e9101637ec6fb8835030212b440a8da30a3e0b9a048c7771d5e55643c587730f121e343c793f9021a02441c48c51025e06042fa84e9265238ca04dc78b0f1e09cc3e7878d1bc235cc6f984e909be043470f8e21071212b423d809a81731e2467540b781f608ea058c78b0f121e3c1398102815b05fc0c293a70735025e0148097172a028c05683b5176a1fac4bc8089173e1acc0f38bc0815b025c5ca80a30cd658142fd8499005202b4586897907b22bc435981e7161102b60068b3b0bd2092c33240a3811e2f2204bc6f31769025639383a28123183473d40298052023e021961280e71dec50e40718066479a014c0fd0f3e2ee43f58028809f00340518528805300a40274055802228a4038404f8f3e2e62014c08900521e7c3d38bc5009e1eac3d487910efa015403880d716ae0d0c5dc8ba316522f2463e8b630af619e463a821f11ca13dc5d7864b2df501c600880e9015901563d5879f16ae00a402a80110f3e1e9c5e287a906862ee45d18bc918fa19e400a821f175d01563cf80d6805300a43cf8bbe80531e7c3d38bc5009e1ea43c8800d0cea01541a1807100522e642bd96e280e30d0c3cf87a7178a19d402787ab0f521e443b98bb917462e642bd807101fe2d8c08789291112126c1b28b891f9a27d2038c79f17321ea45d18bb90686013c3b9800d00e22e24423811f29d101c63cf87a7178a19d43c885e680ab1e7c3d58b56809f) (q (ReplayFast.packedGroup 6 0x14401a858d0c5e09840208183274e078c04f868315322a9455096a9153d0106008879f0006185401b806727be00343ed80a102aa09842ec858d0af209cca5f809b0dc600b404084b300a603d41398ecd198e138425d804080fb00443cf80030c2a00dc03393df001a1f6c0508155297e026c3719571184600b40be81670baa17d41308121001a09cc2ec807d025e02ec040c5790bc60e140a280f480fb09cc6c98d971baa13342fa81410af203d2016c05100221e7c9ef8003001a01f401686112596160c3ed830302060204a6481670bea028608c8ccc810300341df811f2792006c040409b80ce0d3c008407d80ce01446bb801080cf0044b028617000600443cf825d2c0a4f7c00680670e5a01f404d87bf015e031406a967b18461f6c952855f0ebe5794a9d80c10a764e9c05080d30032376a060c00d28ae0344073826f06a102be008879f183603c4033409b9036004203ad3a7095a05fc38d83ca80cf019c00880270f3e5814a9587bf022d019e00893df095a009c001879f04ba306c028800d065e0ccc08180670dda0f643e18759053a4a9421a80f30c92026c06980751bb60444053d28b0121026e9d392370092100a028c01100a2035c00780c927be000c00683bd0dda029c139809b018208246ca81650cb612b4057863702764e9c91b80490c82039204dc011254a00443cf80a72c0a1f6c06493df001a09cc14687c50006014406b800f077a1bb404d88b31cb20f241ee87d10fa6031c2c2862f0b2212b4057813b274e0124991818301cb00041c440c78c7203dc23181a5015e4e9c91b8049030617e2053c0110f3e032445980a7254a396407280c70ec103964dc952c818f00443df92a501ae031c07283c9004e045e30f875e81cb000c008879f00a2035c00783bd27be12b4064800d04e609743df92a51cb20a7405386ed013622cc1ee8bdd0fa21f4c07296c70c5e164406993a700920614991812c81a709cc06940e584e618e4a8680f705f6034a063c6170021029e00180110f3e014406b800f077a1bb4064809b11664f7c00680c7018208246ca81650426196c61e84ad0c761f7c31b8117285a190414687bf04e6029c2c880e5009204b638d8a97147e15a40ee40e58406018444b844f01c9003e3cf800d001e0dba08bc0110f3e1f0c3e093df01ae12b400194bf017f1bb405f410780c2089207acb19164a2c7c4658b2081af1cb43af863f0e5a596c008879f1166098c0788796819b194c2e78a8e81931cbc00895e50ebe0ca43cb40bf83120b2a04dc05100221e7c2ec88e3054e1e5cb0286e7004e23d2028c0110f3e22cc39187db0fba196c028946109821c6409983130c4e33c41e4809b01990146008879f0fb6196c3ee972711661e0405f8133019e0f24198809500a258143df8c96817f00443cf87db0cb61f74391849d191a03cca96409580da081a047c25b267e0ddc444404580060942008c195008a00440c3872d0006051a022c00d02ae000c05a80a30cf2023c00983a5031e0634ac98044811f061c0148fdd02da05740ec81170fde04c403e85130fb61f743258417115603c4459803480fb191c206810a80df195c01a4045800602d433a800d0d3223e4451815d13f24cfc29480252bca105c69f866e8007032400181868083446c7be82c52241000e4bf8041061e01f439681392b3e003406480452bca01b46f28331011e2b0409480352e06063c79e80d9000601bc051408f8e5a1f5416d80df26ae023c2ae853e811f1cb44ef81070cc101164bf8041061e01f439687a72b3e023c22b9559008a0ef4171909b07d203342f188b4808b0324006897f00820c3c396808f08ae1d6c37c805d04e61f5403e853f066a03e475795590a5204e4acf866113c60a1c00a862d008a0bb42218415030218640e080d7017d023e064897f00820c3c396959f001a2b040478437085622e404a827b18461574b8180a30c325a0c139805d1315023e064872080fb1cb43af872d00fa4e9c224897f0272567c18780f5144e03642af808f1582042c30c85350449023e18782e108ae4d92037c00d011d0166096817480af1cbc02b8992806310140808f3d002a29d420f806f028600c404e80590a75023e0b4857d09325aa48b8808f24a10656af2872083231cbc400408f811e34620c7c08f177d06360478662830f023c63e417b811e31da0bbc08f187105d60478c9882db023c5dc4163811e30320afc08f190905760478b6282b7023c6014157811e2cfa098c08f16ed045e0478b9880ef1eac21c919d076625fc1aa84052b82040405c887d00ee045c0d740fd89aa44aa010d693052a257c010404ba74e4d8c025936a81db20dc01a40dd8e6a4e9c06e8543274e1f5409893911e35037619f93a726c61072064c79f253e1bf435980dd12fe567c18a8397019203f42e994090abe03b20aac00d01be054679e80a8829b350c9ef8d4c8293101c6c84145828a05240a682c3226a138489c414da316138417c4149828a13ac26c82f9058644f20a2c149028a0b0c77184d71dc1052675d82c31dbd05061c2814102923aec1648e5e829305141648e6509ae39820a2cebd09ae3b020a0c14109d613644aa913c82832324270913505923eaa09dc46109b6139489a413393de4a92098c7d112b904ae5008b66801f003c27d4129801e233a092c00f0291) (ReplayFast.packedGroup 6 0x20fc5b384ad0326001c00b8b70800f20fc1da95710e962dba000c007001a0004a6e4007800e0044009801500162db42b48b64800300cc01480070022004c00a800100824f7c0158b4d0ad22d12015c6e3287a19d409b88e08053001c0088013002a002c00080410dc6000c00680b527be2e0c5918b5117762dc459c8497076e11d2009c00b00060424019879f0fb600049ef800d04e6001c0088013087a002c0018029076a01ec0ee86172ae2542c44f942d04761d7c646872d006e12b403a87ef107e0212014c03327be0004006800b097600cc3cf87db00024f7c00682730006001c12e8011002610ec21e8029186e3f1c09a855f199a07bca8593e7032616fc01780db0f8a0d0419d83e707de1b7c0159325030605f41bd889d01de0332015c03b005613bc75f8e931d0200e47628553276100ae16c8ec0805300cc3cf87db008200049ef800d04e6000c003825d06ea1efc00b82ed005251640be8053113d005e1ba87bf0275004e3f08017002500a609d945705d9004e0168035000e00440008003001a004c02a87230fba0114a2f8d9102464a943be877b00521f5415a80b50e320d8427b855d0cc208540c78675005600f4343815f010605ea015cb35010605da009c02d00020034005800700221f743bf87a900521e7c1ff8d6f1c9a004ca4682b9005617b402e86870fe500f60c781d904b60d0c0b1821f02b500ce0058720805b002c0018211005a00cc01b93df0e4100ce0168017000e004410881af06ba00ac2a7887d2266002c00087a90052393444f82b904760fdc0c587d30faa1d7ca2c85ba805b1c8c3ee945f0ef61daa00bc00700164a940d3400b800e0044000804113ba10ac84a800b002e00ccaf6875901621f743f086290efe084447682aa802f001c008842b08021824027400b8002001c00889dd00d2100402d812900e1001e00680030f56000401e80072b7e10e40058a8d082a042c043801704e612ec3d5808714020f4440884ad026a03f48944017801a028c02c818e80171f543e88001007a10fc3d580870082000c0058135002e1c1cadf8a8d0fb611040168031025212b49e2875f01f20182018c661113e032c046402d8fa218f472d889f0119005e001803d00821eacb0087068017000c01e8d9b0081001e000843f0f56021c001800d0e464274b558a8d0fba1f6c12a8415042e157407080d91362323407c8721047a041a000c72f0002002c00b808b000e1f6c84e872f191a02ac169855d2829005e000800b151a5aac04380070fb61f7410b8417213a0104074872f00061f547ac8017012a32341c981f90c12198405b8e470a0e0b3c38e86730f060a6c16a853b28b2003438380eb02f208843d1837f006200b459a8c0715622ad42c48aae80632b1456481e7158500b61a293e1114e24543cc8a9a802f00040058007213a1cbc04d804101d2000c383800b14021922005c001213a00440fc8992800f1eac0398010800300043cf81948003005c008802d0172101402080e90e5e000c0068001002a18243ee87db087a065401b875f006202a421e800d026a1984b3d800724c60b5429d826f0176006c0824007880a0fbc04082f1013a25ca000c7dd002e004405c80010c9222cc016843d02b1000600b80111a020104397801700221014b7a800b032a000c37680b901d2003402683310fba10f411d8037000e01444a892370c2e01240008a9f0ad201e2028c6170449001eb5282050b66515c0b080070f89005e0ca8077087e021c02080e9000601f409a8a0107a248f42fd8051095a005c01a858b021e0f1403093a702e602b451f83af15b62b8456e8adf15b20d04326898e802f010403e8a0101d2014425683d1247a000c09a8087011e005c05e923700c1023e459872f015501460288a01008203a439784c9011e026e45980aa811f1cbc627808f05c21d7a047c53f2cf60b8a028c07700fa0f4491e8a010006010409a843f010e03a4397800d0faa014409481250102037403040818faa14d4ba582f080a3003402080e90faa3cf4043872f0c9212b4028814b00c101f602080e9001a037c0ff815080cf2a3400840418eb61cac391806701461cbc0c7800d008200443d58087151a016602c8913011e4942033c041149a0042028c3310f5622cc45080b313bd0106a4d80510efa00a4020807d00ce02040bf85bb0fa21d6a033c07d00a200a43bf877d0c7a440c03381a90fb21d84a2080f907c901f6028802900261ea43bf9727000601f426882cb0102005488193c90fb227042cc408180a200a400997270efe04fc3ad87d30e5a4f24b52826680fb5c9c028877f0efa04fc06a87610eb61f440339559212a28940d7802b1381019e18e8566808301443d4800308961d6cb9380510f3e028c01480130efa1f4439685b70ec203e40be807100820cd2028c0032d565c043ad872d1a021c8400687c10f8601443fa80be80a30e3c256404f80521f72020c43b0fc2074c3d492a5087e0034185812304e6013c02e81a7050e24e201bc1af243a0454053402d801a04042028f3c80230044016806700a235da016c01100ce1e7c9ef8003001a1854ab8809b006e1f6c050815500fa00b42fa81710082014e52e875e80834f7c00682730f3e0e1495280cf028a23da016c07d00224f7c006879f0006185403387db014252fc3719571005a))) (q (ReplayFast.packedGroup 5 0x2ecc54f87370cf204741f084f3082e009200dc0190dc6005c0008097163e0a7c12d85fd02a622143a78b02802308d4000841b151a103403684710002385c235830f06721d94008811b2cca270c0cb8047082e0064002808913f2006c0358368803722244519341036d0066000800500c5005e42f800c802b01bc076401380fe03ea008c0c5018602f42068f17045e08da006c0010ad5002e31d80348013196401a400780020222001c10d10710006005829d00020024008854100164f7c0208013000e111420380e300861e7c02b83c5001a3cf4495872f095a074c001825d0dc6005c00a823314da076c0e68209144e4a942af804d003e006400e801b02c2165404883ef05e2012c11287bf047e029200fd23712e6089431289970f7e01840b78085047e0d8a00bc011000e111400084070026038c021800b0f3e015c1e2800d27be3cf44958541095a074c00181d70132024c51386ed12e6498c16a804c802b000400480110a82002c9ef8013000e1114071804300ae1e7c00181a3002a0074097801b03c606840aa8595254a0fc40484015800200240088407001a002c9ef80131e7a150402184ad0f3e074c001800703220cc451392370dda08941ce845300c1004e005879f0022074c00084070086000c12e93df000e11140068273027e1c8c84e81490fb61b7c34688ad0f2602443a4868b2a0e32349b2929d034601940f14009801600240d587ef000d002600593df000e00040018747002601b42cb84ad010e1fbc0048015029a0f4440886ed027a349200ac79f176620440f38b9c8027021c020800b27be001c371800d2d561fbc59a8b5f02d60c6c5d8400b824e001e0038131000257941168066800f0004003800b088e019a005c0070e5e000420980ff006a251c03680410dc62d9c005801500be004a00ac015195a008c66c40158afa232c5b940138002001c4a3806d0082002c1638b670dc6000c008801324fa20445b4401391b223fc5b883c716c9002e9ef8b6e800f01043cf93df000600341398007010e10fcb558013107e002c00a8417002e1c8c3ed8255047a007c64a8c21267e222445193e105361b4c08983d106e9007e00396ab0026002c9ef8041001a20fc04386e3003e1da45ac401f80824f7c00396ab0026002c00a80170e461e7c3ed8441001a2cd42b48c19063220440184017882e003441f80870dc6005ca7b89031126007c59686e3001a20fca7b89031126240446d808706ca1dbcace812a802f32546108be119be0d1413c933e802b56fc00340138b920002005c00316e1001e9ef8041001a09cc00086e3000600440108043080e08b409f85410dbe) (q (ReplayFast.packedGroup 3 0x2e746ab80090e0a000c0b54009801a00640128417002e00fc5af8b8f00222a7c08e96050bf625e45ce857b0b3e234c45193e1053626cc003c007176a005c5c7801900160474004800d002e021c00c803f16be0d145c785a10dc658142fd8b4d12f22e742bd859f001e1e744698bb3293225b433b8bb0801f1e6c39b86790d8d002e0088a9e8013003400d840b002e00fc5af8019171e1e7cb0285fb023a09f496780131122009c46d846b08e2167c20b8431065a15e42bd8555001e065c005800900de294c668401b963e00342d08011002e00fc5af801b176225b45da8017007e2d7c00c8011171e0004044829f068a) (ReplayFast.packedGroup 2 0x404487eb0fda2db400683d9000202243f5800d000e005c01f8b5f003200445c7879f2c0a17ec54f811d000609f40a792cf1122236c2cf857b173a005424a8b7e800700340088a9f000e006400b803f16be0d145c785a1000258142fd800512f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40893 : (runProg 6 (evenMask 217) (s40893,get4 s40893 0) p40893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3946 := (m.poolC true [47] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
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
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h36 h40 h64 h76 h84 h100 h104 h112 h119 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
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
  have good : Claims4 f s40893 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3326,Z7126,(R u1 Z4 1)⟩,⟨(R u7 Z723 7),Z4412,(R Z7822 u119 119),(R u7 Z723 7)⟩,⟨(R u126 Z1530 126),(R Z5278 u112 112),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2245,(R Z6398 u119 119),Z2245,Z2245⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3545,(R Z7271 u119 119),(R u71 (R u65 Z232 65) 71)⟩,⟨Z932,Z4694,Z932,Z932⟩,⟨(R u65 Z1695 65),(R Z5490 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),Z6750,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3782,Z7471,(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),(R Z5038 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1895,Z5745,Z1895,Z1895⟩,⟨(R Z2713 u100 100),Z6849,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4136 u20 20) u84 84),Z7641,(R u76 Z588 76)⟩,⟨Z1341,(R (R Z5142 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u57 Z2097 57),Z6022,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2961 121),Z6957,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3384,(R Z7172 u119 119),(R u65 Z26 65)⟩,⟨Z773,Z4516,Z773,Z773⟩,⟨(R Z1578 u63 63),Z5346,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6542,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨Z294,Z3586,Z7300,Z294⟩,⟨Z1044,(R (R Z4915 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1744,(R Z5569 u112 112),Z1744,Z1744⟩,⟨Z2590,Z6780,Z2590,Z2590⟩⟩,⟨⟨(R Z461 u12 12),Z3830,Z7515,(R Z461 u12 12)⟩,⟨(R Z1205 u20 20),(R (R Z5067 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u40 Z1925 40),(R Z5789 u112 112),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z6880 u119 119),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨Z628,(R (R Z4168 u20 20) u84 84),Z7695,Z628⟩,⟨Z1379,(R (R Z5162 u20 20) u84 84),Z1379,Z1379⟩,⟨(R Z2160 u58 58),Z6110,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3046 121),(R Z6991 u119 119),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3443,Z7207,(R u1 Z42 1)⟩,⟨(R u1 Z817 1),(R Z4562 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1598 127),(R Z5398 u112 112),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2384 126),Z6658,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u71 Z320 71),Z3661,Z7377,(R u71 Z320 71)⟩,⟨Z1076,Z4966,Z1076,Z1076⟩,⟨Z1791,Z5617,Z1791,Z1791⟩,⟨Z2629,Z6802,Z2629,Z2629⟩⟩,⟨⟨Z491,Z3875,Z7550,Z491⟩,⟨Z1235,(R (R Z5088 u20 20) u84 84),Z1235,Z1235⟩,⟨Z1975,Z5835,Z1975,Z1975⟩,⟨(R Z2849 u63 63),Z6898,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4239,Z7742,(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1417 u12 12),(R (R Z5183 u20 20) u84 84),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨Z2194,Z6198,Z2194,Z2194⟩,⟨(R Z3118 u128 128),Z7045,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3500,(R Z7247 u119 119),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z888 u20 20),Z4644,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1643,Z5440,Z1643,Z1643⟩,⟨(R Z2449 u112 112),Z6724,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u7 Z337 7),Z3718,Z7438,(R u7 Z337 7)⟩,⟨Z1116,Z5007,Z1116,Z1116⟩,⟨(R u36 Z1827 36),Z5640,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2665 u119 119),Z6822,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨Z545,Z4064,Z7598,Z545⟩,⟨Z1288,(R (R Z5112 u20 20) u84 84),Z1288,Z1288⟩,⟨(R (R Z2024 u104 104) u119 119),Z5954,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R (R (R Z2929 u104 104) u119 119) u128 128),Z6925,(R (R (R Z2929 u104 104) u119 119) u128 128),(R (R (R Z2929 u104 104) u119 119) u128 128)⟩⟩,⟨⟨Z696,Z4326,Z7783,Z696⟩,⟨(R (R Z1469 u30 30) u61 61),Z5241,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2225,Z6310,Z2225,Z2225⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),Z7073,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3351,Z7135,(R u1 Z13 1)⟩,⟨(R u71 Z739 71),Z4432,Z7830,(R u71 Z739 71)⟩,⟨(R u126 Z1539 126),(R Z5294 u112 112),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u36 Z2253 36),Z6418,(R u36 Z2253 36),(R u36 Z2253 36)⟩⟩,⟨⟨Z268,Z3563,(R Z7277 u119 119),Z268⟩,⟨(R Z942 u20 20),Z4716,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1703 65),Z5497,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z6757,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3801,(R Z7485 u119 119),(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),Z5047,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1902,Z5759,Z1902,Z1902⟩,⟨(R (R Z2717 u84 84) u100 100),Z6859,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4146 u20 20) u84 84),(R Z7659 u119 119),(R u76 Z592 76)⟩,⟨Z1355,(R (R Z5146 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u121 Z2119 121),Z6038,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6971,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3390,Z7181,(R u65 Z30 65)⟩,⟨(R Z783 u12 12),(R Z4527 u112 112),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1582,(R Z5366 u112 112),Z1582,Z1582⟩,⟨Z2325,(R Z6566 u119 119),Z2325,Z2325⟩⟩,⟨⟨Z298,Z3594,Z7322,Z298⟩,⟨Z1051,(R (R Z4919 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1757,Z5599,Z1757,Z1757⟩,⟨Z2599,Z6786,Z2599,Z2599⟩⟩,⟨⟨(R u76 Z469 76),Z3839,Z7523,(R u76 Z469 76)⟩,⟨Z1212,(R (R Z5071 u20 20) u84 84),Z1212,Z1212⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5798 u112 112),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),Z6885,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z641,(R (R Z4176 u20 20) u84 84),Z7710,Z641⟩,⟨Z1388,(R (R Z5167 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2166,Z6130,Z2166,Z2166⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6999,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3454,Z7217,(R u65 Z63 65)⟩,⟨(R u65 Z845 65),Z4582,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1612,Z5403,Z1612,Z1612⟩,⟨(R Z2396 u112 112),Z6702,(R Z2396 u112 112),(R Z2396 u112 112)⟩⟩,⟨⟨(R u71 Z325 71),Z3674,Z7384,(R u71 Z325 71)⟩,⟨Z1088,Z4973,Z1088,Z1088⟩,⟨Z1808,(R Z5625 u112 112),Z1808,Z1808⟩,⟨Z2637,Z6807,Z2637,Z2637⟩⟩,⟨⟨(R Z515 u12 12),Z3915,(R Z7563 u119 119),(R Z515 u12 12)⟩,⟨(R u57 Z1248 57),(R (R Z5093 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5841 u112 112),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u40 Z2884 40),Z6903,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨Z680,Z4254,Z7748,Z680⟩,⟨(R u76 Z1423 76),(R (R Z5188 u20 20) u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2207,Z6226,Z2207,Z2207⟩,⟨(R Z3123 u128 128),Z7051,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3506,Z7254,(R u71 (R u65 Z126 65) 71)⟩,⟨Z907,(R Z4654 u112 112),Z907,Z907⟩,⟨(R Z1654 u128 128),Z5462,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u64 Z2464 64),(R Z6730 u119 119),(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z3737,Z7445,(R u40 (R u7 Z341 7) 40)⟩,⟨Z1123,(R Z5014 u112 112),Z1123,Z1123⟩,⟨(R u40 (R u36 Z1831 36) 40),Z5648,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u36 Z2669 36),Z6831,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u76 Z576 76),Z4088,Z7608,(R u76 Z576 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5118 u20 20) u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u40 (R u36 Z2041 36) 40),Z5970,(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨(R u57 Z2941 57),Z6934,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z702,Z4340,Z7799,Z702⟩,⟨Z1475,Z5258,Z1475,Z1475⟩,⟨Z2232,Z6334,Z2232,Z2232⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7080,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3357,Z7152,(R u1 Z17 1)⟩,⟨(R u71 Z746 71),(R Z4442 u112 112),Z7849,(R u71 Z746 71)⟩,⟨(R u126 Z1545 126),(R Z5320 u112 112),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2271,Z6462,Z2271,Z2271⟩⟩,⟨⟨Z286,Z3569,Z7290,Z286⟩,⟨(R Z964 u84 84),(R (R Z4906 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u36 Z1713 36),Z5511,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨Z2560,Z6764,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z427 65),Z3808,Z7492,(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),(R (R Z5058 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1911,(R Z5769 u112 112),Z1911,Z1911⟩,⟨(R (R Z2740 u54 54) u61 61),Z6863,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4152 u20 20) u84 84),Z7669,(R u76 Z596 76)⟩,⟨Z1364,(R (R Z5151 u20 20) u84 84),Z1364,Z1364⟩,⟨(R u121 Z2126 121),Z6062,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3018,Z6978,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,Z7189,(R u65 Z34 65)⟩,⟨(R u76 Z790 76),Z4539,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u127 Z1586 127),Z5380,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2336,Z6606,Z2336,Z2336⟩⟩,⟨⟨(R u7 Z308 7),Z3610,Z7336,(R u7 Z308 7)⟩,⟨Z1058,Z4943,Z1058,Z1058⟩,⟨(R Z1761 u100 100),Z5603,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2608,Z6791,Z2608,Z2608⟩⟩,⟨⟨(R u76 Z478 76),Z3858,(R Z7530 u119 119),(R u76 Z478 76)⟩,⟨Z1224,(R (R Z5079 u20 20) u84 84),Z1224,Z1224⟩,⟨Z1959,Z5809,Z1959,Z1959⟩,⟨(R u126 Z2815 126),Z6889,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z649,(R (R Z4180 u20 20) u84 84),(R Z7717 u119 119),Z649⟩,⟨Z1392,(R (R (R Z5172 u20 20) u84 84) u112 112),Z1392,Z1392⟩,⟨Z2177,Z6154,Z2177,Z2177⟩,⟨(R u121 Z3060 121),(R Z7015 u119 119),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3470,Z7227,(R u65 Z67 65)⟩,⟨(R u65 Z853 65),(R Z4594 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u64 Z1624 64),Z5418,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2426 u63 63),Z6715,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z329 71),Z3696,Z7413,(R u71 Z329 71)⟩,⟨Z1103,Z4985,Z1103,Z1103⟩,⟨(R Z1816 u100 100),Z5629,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2649,Z6811,Z2649,Z2649⟩⟩,⟨⟨(R u76 Z520 76),Z3943,Z7588,(R u76 Z520 76)⟩,⟨(R u121 Z1270 121),(R (R Z5097 u20 20) u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1992 7),(R Z5847 u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u40 Z2888 40),Z6913,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z684,Z4278,(R Z7753 u119 119),Z684⟩,⟨(R u76 Z1430 76),(R Z5215 u112 112),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2213,Z6254,Z2213,Z2213⟩,⟨(R u126 Z3207 126),Z7058,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3522,Z7258,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z911 u84 84),(R Z4662 u112 112),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1658 u128 128),Z5471,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u64 (R u40 Z2474 40) 64),Z6735,(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩⟩,⟨⟨(R u71 Z361 71),Z3754,Z7453,(R u71 Z361 71)⟩,⟨Z1127,Z5025,Z1127,Z1127⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z5718 u112 112),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨Z2677,Z6840,Z2677,Z2677⟩⟩,⟨⟨(R u76 Z580 76),Z4116,Z7616,(R u76 Z580 76)⟩,⟨Z1326,(R (R Z5122 u20 20) u84 84),Z1326,Z1326⟩,⟨(R u40 (R u36 Z2047 36) 40),Z5986,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6939,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z707 7),Z4350,Z7804,(R u7 Z707 7)⟩,⟨Z1485,Z5264,Z1485,Z1485⟩,⟨Z2237,Z6350,Z2237,Z2237⟩,⟨(R u64 (R Z3289 u63 63) 64),Z7100,(R u64 (R Z3289 u63 63) 64),(R u64 (R Z3289 u63 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,(R Z7157 u119 119),(R u65 Z21 65)⟩,⟨Z754,Z4458,Z754,Z754⟩,⟨Z1554,Z5341,Z1554,Z1554⟩,⟨(R (R Z2289 u100 100) u112 112),Z6506,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩⟩,⟨⟨Z290,Z3581,Z7295,Z290⟩,⟨Z969,(R (R Z4911 u20 20) u84 84),Z969,Z969⟩,⟨(R u36 Z1726 36),Z5519,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6769,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z436,Z3822,Z7502,Z436⟩,⟨Z1182,(R (R Z5063 u20 20) u84 84),Z1182,Z1182⟩,⟨Z1921,Z5777,Z1921,Z1921⟩,⟨(R (R Z2766 u119 119) u125 125),(R Z6868 u119 119),(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩⟩,⟨⟨Z609,(R (R (R Z4162 u20 20) u84 84) u112 112),Z7683,Z609⟩,⟨Z1373,(R (R Z5155 u20 20) u84 84),Z1373,Z1373⟩,⟨Z2138,Z6094,Z2138,Z2138⟩,⟨(R u57 Z3032 57),Z6984,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3427,(R Z7201 u119 119),(R u1 Z38 1)⟩,⟨(R u76 Z801 76),Z4548,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u127 Z1592 127),Z5388,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2346 u125 125),(R Z6626 u119 119),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z3645,Z7359,(R u7 Z316 7)⟩,⟨Z1072,Z4957,Z1072,Z1072⟩,⟨Z1765,(R Z5610 u112 112),Z1765,Z1765⟩,⟨Z2613,Z6796,Z2613,Z2613⟩⟩,⟨⟨(R u76 Z482 76),Z3863,Z7542,(R u76 Z482 76)⟩,⟨(R Z1231 u84 84),(R (R Z5083 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z1971 u104 104),(R Z5819 u112 112),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2828,Z6893,Z2828,Z2828⟩⟩,⟨⟨Z653,Z4196,Z7734,Z653⟩,⟨Z1398,(R (R (R Z5176 u20 20) u84 84) u112 112),Z1398,Z1398⟩,⟨Z2186,Z6178,Z2186,Z2186⟩,⟨(R u64 Z3090 64),(R Z7021 u119 119),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3475,Z7240,(R u65 Z71 65)⟩,⟨Z864,Z4610,Z864,Z864⟩,⟨Z1635,Z5432,Z1635,Z1635⟩,⟨(R u127 Z2441 127),Z6719,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z333 71),Z3712,(R Z7433 u119 119),(R u71 Z333 71)⟩,⟨Z1109,Z5002,Z1109,Z1109⟩,⟨(R u36 Z1822 36),(R Z5634 u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2661 u119 119),(R Z6817 u119 119),(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u76 Z526 76),Z3963,Z7593,(R u76 Z526 76)⟩,⟨(R u121 Z1277 121),(R (R Z5102 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1997 7),Z5858,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2917,Z6920,Z2917,Z2917⟩⟩,⟨⟨Z689,Z4307,Z7766,Z689⟩,⟨(R u76 Z1439 76),Z5237,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2221,Z6294,Z2221,Z2221⟩,⟨(R u127 Z3256 127),Z7064,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3530,Z7265,(R u7 (R u1 Z206 1) 7)⟩,⟨Z915,Z4674,Z915,Z915⟩,⟨(R u1 Z1672 1),(R Z5481 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z6742,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z366 71),Z3775,Z7464,(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),Z5031,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1879,(R Z5734 u112 112),Z1879,Z1879⟩,⟨Z2693,Z6845,Z2693,Z2693⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4127 u20 20) u84 84),Z7634,(R u76 Z584 76)⟩,⟨Z1337,(R (R Z5138 u20 20) u84 84),Z1337,Z1337⟩,⟨Z2083,Z6002,Z2083,Z2083⟩,⟨(R u121 Z2953 121),Z6947,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4382,Z7815,(R u7 Z716 7)⟩,⟨(R Z1496 u125 125),(R Z5270 u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2241,Z6374,Z2241,Z2241⟩,⟨Z3321,Z7119,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,(R Z7127 u119 119),(R u1 Z5 1)⟩,⟨(R u7 Z725 7),Z4416,Z7827,(R u7 Z725 7)⟩,⟨(R u126 Z1533 126),Z5283,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u36 Z2247 36),Z6402,(R u36 Z2247 36),(R u36 Z2247 36)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3546,Z7274,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z938 u20 20),Z4698,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1698 65),(R Z5491 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),Z6752,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3783,Z7472,(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),(R Z5039 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1897,Z5750,Z1897,Z1897⟩,⟨(R Z2714 u84 84),Z6852,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4138 u20 20) u84 84),Z7645,(R u76 Z589 76)⟩,⟨Z1346,(R (R Z5143 u20 20) u84 84),Z1346,Z1346⟩,⟨(R u121 Z2112 121),(R Z6026 u119 119),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2962 121),(R Z6958 u119 119),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3385,Z7175,(R u65 Z27 65)⟩,⟨Z774,Z4518,Z774,Z774⟩,⟨(R Z1579 u63 63),Z5348,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6554,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨Z295,Z3589,Z7303,Z295⟩,⟨Z1046,(R (R Z4916 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1746,(R Z5570 u112 112),Z1746,Z1746⟩,⟨Z2592,Z6782,Z2592,Z2592⟩⟩,⟨⟨(R Z462 u12 12),Z3833,Z7518,(R Z462 u12 12)⟩,⟨Z1206,(R (R Z5068 u20 20) u84 84),Z1206,Z1206⟩,⟨(R u40 Z1928 40),Z5794,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 Z2800 126),Z6881,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z631,(R (R Z4171 u20 20) u84 84),Z7701,Z631⟩,⟨Z1381,(R (R Z5163 u20 20) u84 84),Z1381,Z1381⟩,⟨(R (R Z2161 u46 46) u58 58),Z6114,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),Z6993,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3445,Z7208,(R u1 Z43 1)⟩,⟨(R u1 Z823 1),(R Z4564 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1600,(R Z5399 u112 112),Z1600,Z1600⟩,⟨(R u126 Z2391 126),Z6690,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z321 71),Z3663,Z7379,(R u71 Z321 71)⟩,⟨Z1077,Z4969,Z1077,Z1077⟩,⟨Z1802,(R Z5618 u112 112),Z1802,Z1802⟩,⟨Z2632,Z6804,Z2632,Z2632⟩⟩,⟨⟨Z493,Z3881,Z7553,Z493⟩,⟨(R u57 Z1239 57),(R (R Z5089 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1976 u104 104),(R Z5838 u112 112),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2850 u63 63),Z6899,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4240,Z7744,(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1419 u12 12) u20 20),(R (R Z5184 u20 20) u84 84),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2196,Z6202,Z2196,Z2196⟩,⟨(R Z3119 u128 128),Z7046,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3501,Z7249,(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,(R Z4650 u112 112),Z895,Z895⟩,⟨Z1644,Z5441,Z1644,Z1644⟩,⟨(R u40 Z2459 40),Z6725,(R u40 Z2459 40),(R u40 Z2459 40)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z3719,Z7440,(R u40 (R u7 Z338 7) 40)⟩,⟨Z1118,Z5010,Z1118,Z1118⟩,⟨(R u36 Z1828 36),Z5641,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2666,Z6825,Z2666,Z2666⟩⟩,⟨⟨(R u76 Z573 76),Z4072,Z7601,(R u76 Z573 76)⟩,⟨Z1302,(R (R Z5113 u20 20) u84 84),Z1302,Z1302⟩,⟨(R u40 (R u36 Z2031 36) 40),Z5958,(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨(R (R Z2930 u104 104) u128 128),Z6928,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨Z699,Z4330,Z7792,Z699⟩,⟨(R (R Z1470 u30 30) u61 61),Z5242,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2226,Z6314,Z2226,Z2226⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),Z7074,(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3352,Z7138,(R u1 Z14 1)⟩,⟨(R u71 Z740 71),Z4434,(R Z7831 u119 119),(R u71 Z740 71)⟩,⟨(R u126 Z1541 126),(R Z5295 u112 112),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2254,Z6434,Z2254,Z2254⟩⟩,⟨⟨Z269,Z3564,Z7281,Z269⟩,⟨Z943,Z4722,Z943,Z943⟩,⟨(R u65 Z1704 65),Z5501,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2550 121),Z6758,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3803,Z7486,(R u65 Z421 65)⟩,⟨(R u71 Z1158 71),Z5048,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1903,(R Z5761 u112 112),Z1903,Z1903⟩,⟨(R (R Z2718 u84 84) u100 100),Z6860,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4147 u20 20) u84 84),Z7660,(R u76 Z593 76)⟩,⟨Z1358,(R (R Z5148 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u121 Z2121 121),Z6042,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6974,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3412,Z7184,(R u65 Z31 65)⟩,⟨(R Z784 u12 12),(R Z4528 u112 112),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u127 Z1583 127),Z5371,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2330,Z6586,Z2330,Z2330⟩⟩,⟨⟨(R u7 Z302 7),Z3595,Z7328,(R u7 Z302 7)⟩,⟨Z1053,(R Z4930 u112 112),Z1053,Z1053⟩,⟨Z1758,Z5600,Z1758,Z1758⟩,⟨Z2602,Z6787,Z2602,Z2602⟩⟩,⟨⟨(R u76 Z470 76),Z3840,Z7524,(R u76 Z470 76)⟩,⟨Z1217,(R (R Z5073 u20 20) u84 84),Z1217,Z1217⟩,⟨Z1955,(R Z5799 u112 112),Z1955,Z1955⟩,⟨(R u126 Z2809 126),Z6886,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z644,(R (R Z4177 u20 20) u84 84),Z7714,Z644⟩,⟨Z1389,(R (R Z5168 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2169,Z6134,Z2169,Z2169⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7009,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3456,Z7220,(R u65 Z64 65)⟩,⟨(R u65 Z847 65),Z4584,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1614,Z5406,Z1614,Z1614⟩,⟨Z2401,(R Z6710 u119 119),Z2401,Z2401⟩⟩,⟨⟨(R u71 Z326 71),Z3675,Z7393,(R u71 Z326 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4976,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1813 u100 100),Z5626,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2642,Z6808,Z2642,Z2642⟩⟩,⟨⟨(R Z517 u12 12),Z3931,Z7568,(R Z517 u12 12)⟩,⟨(R u57 Z1250 57),(R (R Z5094 u20 20) u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5843 u112 112),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2885,Z6909,Z2885,Z2885⟩⟩,⟨⟨Z681,Z4256,Z7750,Z681⟩,⟨Z1424,(R (R Z5190 u20 20) u84 84),Z1424,Z1424⟩,⟨Z2209,Z6234,Z2209,Z2209⟩,⟨(R u126 Z3204 126),(R Z7052 u119 119),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3517,Z7255,(R u71 (R u65 Z127 65) 71)⟩,⟨Z908,(R Z4656 u112 112),Z908,Z908⟩,⟨(R Z1655 u128 128),Z5464,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u64 (R u40 Z2471 40) 64),Z6731,(R u64 (R u40 Z2471 40) 64),(R u64 (R u40 Z2471 40) 64)⟩⟩,⟨⟨(R u7 Z342 7),Z3738,Z7446,(R u7 Z342 7)⟩,⟨Z1124,Z5018,Z1124,Z1124⟩,⟨(R u36 Z1833 36),Z5650,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2671,Z6832,Z2671,Z2671⟩⟩,⟨⟨(R u76 Z577 76),(R Z4094 u112 112),Z7612,(R u76 Z577 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5119 u20 20) u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u40 (R u36 Z2042 36) 40),Z5974,(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨(R u57 Z2945 57),Z6936,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z703,(R Z4342 u112 112),Z7800,Z703⟩,⟨Z1476,Z5259,Z1476,Z1476⟩,⟨Z2233,Z6338,Z2233,Z2233⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7088,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3372,Z7154,(R u1 Z18 1)⟩,⟨(R u71 Z748 71),(R Z4444 u112 112),(R Z7851 u119 119),(R u71 Z748 71)⟩,⟨(R u126 Z1546 126),Z5325,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u76 Z2272 76),Z6466,(R u76 Z2272 76),(R u76 Z2272 76)⟩⟩,⟨⟨Z287,Z3570,(R Z7292 u119 119),Z287⟩,⟨(R Z966 u84 84),(R (R Z4907 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1720,(R Z5514 u112 112),Z1720,Z1720⟩,⟨Z2563,Z6765,Z2563,Z2563⟩⟩,⟨⟨(R u65 Z428 65),Z3809,Z7493,(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),(R (R Z5059 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1914,(R Z5770 u112 112),Z1914,Z1914⟩,⟨(R (R Z2741 u54 54) u61 61),Z6865,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4154 u20 20) u84 84),(R Z7672 u119 119),(R u76 Z597 76)⟩,⟨Z1368,(R (R Z5152 u20 20) u84 84),Z1368,Z1368⟩,⟨(R u121 Z2128 121),Z6070,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),Z6980,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨Z35,Z3422,Z7194,Z35⟩,⟨(R u76 Z795 76),Z4542,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u127 Z1588 127),(R Z5383 u112 112),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2342 u125 125),Z6614,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z3611,Z7346,(R u7 Z309 7)⟩,⟨Z1064,(R Z4945 u112 112),Z1064,Z1064⟩,⟨(R Z1762 u100 100),Z5605,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2610,(R Z6792 u119 119),Z2610,Z2610⟩⟩,⟨⟨(R u76 Z479 76),Z3859,Z7532,(R u76 Z479 76)⟩,⟨Z1228,(R (R Z5080 u20 20) u84 84),Z1228,Z1228⟩,⟨Z1960,Z5812,Z1960,Z1960⟩,⟨(R u126 Z2816 126),Z6890,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z650,(R (R Z4182 u20 20) u84 84),Z7728,Z650⟩,⟨Z1393,(R (R (R Z5173 u20 20) u84 84) u112 112),Z1393,Z1393⟩,⟨Z2180,(R Z6166 u119 119),Z2180,Z2180⟩,⟨Z3071,Z7018,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3471,Z7231,(R u65 Z68 65)⟩,⟨(R u65 Z854 65),(R Z4596 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u64 Z1625 64),(R Z5424 u112 112),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R Z2427 u63 63),Z6716,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 Z330 71),Z3707,Z7416,(R u71 Z330 71)⟩,⟨Z1104,Z4986,Z1104,Z1104⟩,⟨Z1817,Z5630,Z1817,Z1817⟩,⟨Z2655,Z6812,Z2655,Z2655⟩⟩,⟨⟨(R u76 Z522 76),(R Z3946 u112 112),Z7589,(R u76 Z522 76)⟩,⟨(R u121 Z1271 121),(R (R Z5098 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1993 7),(R Z5848 u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 (R u40 Z2895 40) 64),Z6915,(R u64 (R u40 Z2895 40) 64),(R u64 (R u40 Z2895 40) 64)⟩⟩,⟨⟨Z685,(R Z4288 u112 112),Z7757,Z685⟩,⟨(R u76 Z1432 76),Z5220,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2216,Z6258,Z2216,Z2216⟩,⟨(R u126 Z3208 126),Z7059,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨Z194,Z3524,Z7261,Z194⟩,⟨(R Z912 u84 84),(R Z4664 u112 112),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1659,(R Z5474 u112 112),Z1659,Z1659⟩,⟨Z2507,Z6738,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z362 71),Z3756,Z7454,(R u71 Z362 71)⟩,⟨Z1128,Z5026,Z1128,Z1128⟩,⟨(R u36 Z1838 36),(R Z5725 u112 112),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u36 Z2678 36),Z6841,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4123 u20 20) u84 84),Z7621,(R u76 Z581 76)⟩,⟨Z1328,(R (R Z5123 u20 20) u84 84),Z1328,Z1328⟩,⟨(R u40 (R u36 Z2048 36) 40),Z5990,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u121 Z2949 121),Z6942,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4358,Z7806,(R u7 Z710 7)⟩,⟨Z1487,Z5266,Z1487,Z1487⟩,⟨Z2238,Z6362,Z2238,Z2238⟩,⟨Z3317,Z7107,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,Z7168,(R u65 Z22 65)⟩,⟨Z758,Z4460,Z758,Z758⟩,⟨Z1574,Z5343,Z1574,Z1574⟩,⟨Z2295,Z6518,Z2295,Z2295⟩⟩,⟨⟨Z291,Z3582,Z7297,Z291⟩,⟨Z1023,(R (R Z4912 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1729,Z5542,Z1729,Z1729⟩,⟨(R (R Z2585 u54 54) u58 58),Z6772,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z440,Z3823,Z7505,Z440⟩,⟨Z1197,(R (R Z5064 u20 20) u84 84),Z1197,Z1197⟩,⟨Z1922,Z5781,Z1922,Z1922⟩,⟨(R (R Z2767 u119 119) u125 125),Z6872,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩⟩,⟨⟨Z620,(R (R (R Z4163 u20 20) u84 84) u112 112),(R Z7684 u119 119),Z620⟩,⟨Z1375,(R (R Z5157 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2151,(R Z6098 u119 119),Z2151,Z2151⟩,⟨(R u57 Z3033 57),Z6985,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3428,Z7202,(R u1 Z39 1)⟩,⟨(R Z808 u112 112),Z4554,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u127 Z1594 127),(R Z5390 u112 112),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2347 u125 125),Z6638,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z3649,Z7366,(R u7 Z317 7)⟩,⟨Z1073,(R Z4959 u112 112),Z1073,Z1073⟩,⟨(R u36 Z1767 36),Z5611,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2619,Z6798,Z2619,Z2619⟩⟩,⟨⟨Z483,Z3864,Z7546,Z483⟩,⟨Z1232,(R (R Z5084 u20 20) u84 84),Z1232,Z1232⟩,⟨(R Z1972 u104 104),(R Z5820 u112 112),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2829,Z6894,Z2829,Z2829⟩⟩,⟨⟨Z654,Z4211,Z7737,Z654⟩,⟨Z1401,(R (R Z5178 u20 20) u84 84),Z1401,Z1401⟩,⟨Z2187,Z6182,Z2187,Z2187⟩,⟨(R Z3095 u58 58),Z7032,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩⟩,⟨⟨⟨Z88,Z3489,Z7241,Z88⟩,⟨Z882,Z4614,Z882,Z882⟩,⟨Z1637,Z5434,Z1637,Z1637⟩,⟨(R u127 Z2443 127),Z6720,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z334,Z3713,Z7435,Z334⟩,⟨Z1113,Z5003,Z1113,Z1113⟩,⟨(R u40 (R u36 Z1823 36) 40),(R Z5635 u112 112),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R Z2662 u119 119),Z6818,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4050 u20 20) u84 84),Z7594,(R u76 Z529 76)⟩,⟨(R u121 Z1279 121),(R (R Z5105 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2016 71),Z5860,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2925 u104 104) u119 119) u128 128),Z6922,(R (R (R Z2925 u104 104) u119 119) u128 128),(R (R (R Z2925 u104 104) u119 119) u128 128)⟩⟩,⟨⟨Z691,Z4308,(R Z7768 u119 119),Z691⟩,⟨(R Z1442 u84 84),Z5238,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2222,Z6298,Z2222,Z2222⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),Z7068,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3531,Z7266,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z916 u84 84),Z4679,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u65 Z1689 65),Z5486,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2525 57),Z6744,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z368 71),Z3776,Z7465,(R u71 Z368 71)⟩,⟨(R u7 Z1137 7),Z5032,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1885,(R Z5735 u112 112),Z1885,Z1885⟩,⟨Z2694,Z6846,Z2694,Z2694⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4128 u20 20) u84 84),Z7635,(R u76 Z585 76)⟩,⟨Z1338,(R (R Z5139 u20 20) u84 84),Z1338,Z1338⟩,⟨(R u57 Z2086 57),Z6006,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),Z6951,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4386,(R Z7817 u119 119),(R u7 Z719 7)⟩,⟨(R Z1497 u125 125),Z5271,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2242,Z6386,Z2242,Z2242⟩,⟨Z3322,Z7120,Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3328,Z7130,(R u1 Z6 1)⟩,⟨(R u71 Z733 71),Z4426,Z7828,(R u71 Z733 71)⟩,⟨(R u126 Z1535 126),(R Z5285 u112 112),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2248,Z6410,Z2248,Z2248⟩⟩,⟨⟨Z247,Z3547,Z7275,Z247⟩,⟨(R Z940 u20 20),Z4702,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1700 65),(R Z5492 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2544 121),Z6754,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3786,(R Z7473 u119 119),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),(R Z5040 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1899,(R Z5754 u112 112),Z1899,Z1899⟩,⟨(R (R Z2715 u84 84) u100 100),Z6856,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4139 u20 20) u84 84),Z7648,(R u76 Z590 76)⟩,⟨Z1347,(R (R Z5144 u20 20) u84 84),Z1347,Z1347⟩,⟨(R u121 Z2115 121),Z6030,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2963 121),Z6961,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3386,Z7178,(R u65 Z28 65)⟩,⟨(R Z779 u12 12),Z4520,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1580,Z5349,Z1580,Z1580⟩,⟨(R (R Z2320 u46 46) u61 61),Z6558,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z296,Z3591,Z7313,Z296⟩,⟨Z1049,(R (R Z4917 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1755,Z5584,Z1755,Z1755⟩,⟨Z2596,Z6783,Z2596,Z2596⟩⟩,⟨⟨(R Z464 u12 12),Z3835,Z7520,(R Z464 u12 12)⟩,⟨(R Z1207 u20 20),(R (R Z5069 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1931,(R Z5796 u112 112),Z1931,Z1931⟩,⟨(R u126 Z2803 126),(R Z6883 u119 119),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z632,(R (R Z4172 u20 20) u84 84),Z7705,Z632⟩,⟨Z1384,(R (R (R Z5165 u20 20) u84 84) u112 112),Z1384,Z1384⟩,⟨(R (R Z2162 u46 46) u58 58),Z6118,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z6994,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3446,Z7213,(R u1 Z44 1)⟩,⟨(R u65 Z840 65),Z4566,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1606,(R Z5400 u112 112),Z1606,Z1606⟩,⟨(R u126 Z2393 126),Z6694,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 Z322 71),Z3665,Z7380,(R u71 Z322 71)⟩,⟨Z1079,Z4970,Z1079,Z1079⟩,⟨Z1803,Z5622,Z1803,Z1803⟩,⟨Z2633,(R Z6805 u119 119),Z2633,Z2633⟩⟩,⟨⟨Z509,Z3887,Z7555,Z509⟩,⟨(R u57 Z1242 57),(R (R Z5091 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1977,(R Z5839 u112 112),Z1977,Z1977⟩,⟨(R Z2851 u63 63),(R Z6900 u119 119),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4243,Z7746,(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1420 u12 12) u20 20),(R (R Z5185 u20 20) u84 84),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2198,Z6206,Z2198,Z2198⟩,⟨(R Z3120 u128 128),Z7049,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3503,Z7250,(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,(R Z4651 u112 112),Z897,Z897⟩,⟨Z1646,(R Z5457 u112 112),Z1646,Z1646⟩,⟨(R u64 (R u40 Z2462 40) 64),Z6727,(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩⟩,⟨⟨(R u7 Z339 7),Z3722,Z7442,(R u7 Z339 7)⟩,⟨Z1119,Z5012,Z1119,Z1119⟩,⟨(R u40 (R u36 Z1829 36) 40),Z5644,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨Z2667,(R Z6828 u119 119),Z2667,Z2667⟩⟩,⟨⟨(R u76 Z574 76),Z4082,Z7603,(R u76 Z574 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5116 u20 20) u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u40 (R u36 Z2035 36) 40),Z5962,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u57 Z2939 57),Z6932,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z700,Z4332,(R Z7793 u119 119),Z700⟩,⟨(R (R Z1472 u30 30) u61 61),Z5244,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2228,Z6318,Z2228,Z2228⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7075,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3353,Z7145,(R u1 Z15 1)⟩,⟨(R u71 Z742 71),Z4440,Z7838,(R u71 Z742 71)⟩,⟨(R u126 Z1542 126),(R Z5296 u112 112),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u36 Z2256 36),Z6442,(R u36 Z2256 36),(R u36 Z2256 36)⟩⟩,⟨⟨Z270,Z3566,Z7288,Z270⟩,⟨Z958,(R (R Z4904 u20 20) u84 84),Z958,Z958⟩,⟨Z1706,Z5504,Z1706,Z1706⟩,⟨(R u121 Z2551 121),Z6760,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3805,(R Z7488 u119 119),(R u65 Z422 65)⟩,⟨(R u71 Z1161 71),Z5051,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1905,Z5766,Z1905,Z1905⟩,⟨Z2719,Z6861,Z2719,Z2719⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4148 u20 20) u84 84),Z7663,(R u76 Z594 76)⟩,⟨Z1361,(R (R Z5149 u20 20) u84 84),Z1361,Z1361⟩,⟨(R u121 Z2123 121),Z6046,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6975,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3413,Z7185,(R u65 Z32 65)⟩,⟨(R u76 Z785 76),Z4531,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1584,Z5373,Z1584,Z1584⟩,⟨Z2332,(R Z6598 u119 119),Z2332,Z2332⟩⟩,⟨⟨(R u7 Z304 7),Z3606,Z7329,(R u7 Z304 7)⟩,⟨Z1054,Z4941,Z1054,Z1054⟩,⟨(R Z1759 u100 100),(R Z5601 u112 112),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2605,Z6789,Z2605,Z2605⟩⟩,⟨⟨Z472,Z3841,Z7525,Z472⟩,⟨Z1222,(R (R Z5075 u20 20) u84 84),Z1222,Z1222⟩,⟨Z1956,(R Z5800 u112 112),Z1956,Z1956⟩,⟨(R u126 Z2812 126),Z6887,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z646,(R (R Z4178 u20 20) u84 84),Z7715,Z646⟩,⟨Z1390,(R (R Z5169 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2171,Z6138,Z2171,Z2171⟩,⟨(R u121 Z3058 121),Z7010,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3458,Z7223,(R u65 Z65 65)⟩,⟨(R u65 Z849 65),Z4590,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 Z1616 64),Z5413,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2402,Z6713,Z2402,Z2402⟩⟩,⟨⟨(R u71 Z327 71),Z3677,Z7404,(R u71 Z327 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4980,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1814 u100 100),Z5627,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2643,Z6809,Z2643,Z2643⟩⟩,⟨⟨(R Z518 u12 12),Z3935,Z7578,(R Z518 u12 12)⟩,⟨(R u121 Z1265 121),(R (R (R Z5095 u20 20) u84 84) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5844 u112 112),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u64 (R u40 Z2886 40) 64),Z6910,(R u64 (R u40 Z2886 40) 64),(R u64 (R u40 Z2886 40) 64)⟩⟩,⟨⟨Z682,Z4262,Z7751,Z682⟩,⟨(R u76 Z1426 76),(R Z5201 u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2210,Z6242,Z2210,Z2210⟩,⟨(R u126 Z3205 126),Z7054,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨Z141,Z3519,(R Z7256 u119 119),Z141⟩,⟨Z909,(R Z4659 u112 112),Z909,Z909⟩,⟨(R Z1656 u128 128),Z5465,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u40 Z2472 40),Z6732,(R u40 Z2472 40),(R u40 Z2472 40)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z3739,Z7449,(R u40 (R u7 Z343 7) 40)⟩,⟨Z1125,Z5021,Z1125,Z1125⟩,⟨(R u40 (R u36 Z1835 36) 40),(R Z5710 u112 112),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u36 Z2672 36),Z6835,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4096 u112 112),Z7614,(R u76 Z578 76)⟩,⟨Z1316,(R (R (R Z5120 u20 20) u84 84) u112 112),Z1316,Z1316⟩,⟨(R u40 (R u36 Z2043 36) 40),Z5978,(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨(R u57 Z2946 57),Z6937,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z704,(R Z4344 u112 112),Z7801,Z704⟩,⟨Z1481,(R Z5261 u112 112),Z1481,Z1481⟩,⟨Z2234,Z6342,Z2234,Z2234⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7093,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3373,Z7155,(R u65 Z19 65)⟩,⟨(R u71 Z749 71),Z4448,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1547,Z5327,Z1547,Z1547⟩,⟨(R u76 Z2278 76),Z6478,(R u76 Z2278 76),(R u76 Z2278 76)⟩⟩,⟨⟨Z288,Z3572,Z7293,Z288⟩,⟨(R Z967 u84 84),(R (R Z4908 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u36 Z1723 36),Z5515,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2576,Z6766,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z430 65),Z3818,Z7494,(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),(R (R Z5060 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1919,(R Z5771 u112 112),Z1919,Z1919⟩,⟨(R (R Z2744 u54 54) u61 61),Z6866,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z4156 u20 20) u84 84),Z7674,(R u76 Z598 76)⟩,⟨Z1369,(R (R Z5153 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2131,Z6074,Z2131,Z2131⟩,⟨(R u57 Z3021 57),(R Z6981 u119 119),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3424,Z7195,(R u1 Z36 1)⟩,⟨(R u76 Z796 76),Z4543,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u127 Z1589 127),Z5384,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2344 u125 125),Z6618,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u7 Z312 7),Z3613,Z7355,(R u7 Z312 7)⟩,⟨Z1067,Z4946,Z1067,Z1067⟩,⟨Z1763,Z5606,Z1763,Z1763⟩,⟨Z2611,Z6794,Z2611,Z2611⟩⟩,⟨⟨(R u76 Z480 76),Z3861,Z7539,(R u76 Z480 76)⟩,⟨(R Z1229 u84 84),(R (R (R Z5081 u20 20) u84 84) u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z1968,Z5814,Z1968,Z1968⟩,⟨(R u126 Z2818 126),Z6891,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z651,(R (R Z4184 u20 20) u84 84),(R Z7729 u119 119),Z651⟩,⟨Z1394,(R (R (R Z5174 u20 20) u84 84) u112 112),Z1394,Z1394⟩,⟨Z2183,Z6170,Z2183,Z2183⟩,⟨(R u64 Z3088 64),Z7019,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3472,(R Z7237 u119 119),(R u65 Z69 65)⟩,⟨(R u65 Z856 65),Z4598,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1633,Z5428,Z1633,Z1633⟩,⟨Z2438,Z6717,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z331 71),Z3708,Z7423,(R u71 Z331 71)⟩,⟨Z1105,Z4988,Z1105,Z1105⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z5632 u112 112),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨Z2659,Z6814,Z2659,Z2659⟩⟩,⟨⟨(R u76 Z523 76),(R Z3947 u112 112),Z7590,(R u76 Z523 76)⟩,⟨(R u121 Z1274 121),(R (R Z5099 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1995 7),(R Z5850 u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u40 Z2897 40),(R Z6916 u119 119),(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨Z686,Z4305,Z7764,Z686⟩,⟨Z1433,Z5225,Z1433,Z1433⟩,⟨Z2217,Z6262,Z2217,Z2217⟩,⟨(R u126 Z3209 126),Z7060,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3527,Z7262,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z913 u84 84),(R Z4666 u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u1 Z1663 1),Z5476,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z6740,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z363 71),Z3757,Z7457,(R u71 Z363 71)⟩,⟨Z1129,Z5027,Z1129,Z1129⟩,⟨(R u36 Z1842 36),(R Z5732 u112 112),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u36 Z2680 36),Z6842,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4124 u20 20) u84 84),(R Z7622 u119 119),(R u76 Z582 76)⟩,⟨Z1331,(R (R Z5124 u20 20) u84 84),Z1331,Z1331⟩,⟨(R u40 (R u36 Z2049 36) 40),Z5994,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u121 Z2951 121),Z6944,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4362,Z7813,(R u7 Z713 7)⟩,⟨Z1490,Z5268,Z1490,Z1490⟩,⟨Z2239,Z6366,Z2239,Z2239⟩,⟨Z3318,Z7111,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R Z7169 u119 119),(R u65 Z23 65)⟩,⟨Z761,Z4462,Z761,Z761⟩,⟨(R Z1576 u63 63),Z5344,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2310,Z6526,Z2310,Z2310⟩⟩,⟨⟨Z292,Z3583,Z7298,Z292⟩,⟨Z1025,(R (R Z4913 u20 20) u84 84),Z1025,Z1025⟩,⟨Z1732,(R Z5544 u112 112),Z1732,Z1732⟩,⟨(R (R Z2586 u54 54) u58 58),Z6775,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z459,Z3824,Z7508,Z459⟩,⟨Z1198,(R (R Z5065 u20 20) u84 84),Z1198,Z1198⟩,⟨Z1923,Z5784,Z1923,Z1923⟩,⟨(R (R Z2769 u119 119) u125 125),Z6878,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨Z621,(R (R (R Z4164 u20 20) u84 84) u112 112),Z7690,Z621⟩,⟨Z1376,(R (R (R Z5158 u20 20) u84 84) u112 112),Z1376,Z1376⟩,⟨(R (R Z2157 u46 46) u58 58),Z6102,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),Z6988,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3430,Z7205,(R u1 Z40 1)⟩,⟨Z811,Z4556,Z811,Z811⟩,⟨(R u127 Z1595 127),Z5395,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2380 126),Z6646,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u71 Z318 71),Z3651,Z7367,(R u71 Z318 71)⟩,⟨Z1074,Z4961,Z1074,Z1074⟩,⟨(R u36 Z1770 36),Z5614,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2620,Z6799,Z2620,Z2620⟩⟩,⟨⟨Z484,Z3866,Z7548,Z484⟩,⟨(R Z1233 u84 84),(R (R Z5085 u20 20) u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z1973 u104 104),(R Z5821 u112 112),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2847 u63 63),Z6895,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z657,Z4220,Z7739,Z657⟩,⟨Z1407,(R (R Z5180 u20 20) u84 84),Z1407,Z1407⟩,⟨Z2188,Z6186,Z2188,Z2188⟩,⟨Z3105,(R Z7033 u119 119),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3493,Z7244,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z885 u20 20),(R Z4622 u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1638,Z5435,Z1638,Z1638⟩,⟨(R u127 Z2444 127),Z6721,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z335 7),Z3715,Z7436,(R u7 Z335 7)⟩,⟨Z1114,(R Z5005 u112 112),Z1114,Z1114⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z5636 u112 112),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨Z2663,Z6819,Z2663,Z2663⟩⟩,⟨⟨Z531,(R (R Z4052 u20 20) u84 84),Z7595,Z531⟩,⟨(R u121 Z1280 121),(R (R Z5107 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2018 71),Z5866,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2926 u119 119) u128 128),Z6923,(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨Z692,Z4318,Z7769,Z692⟩,⟨Z1447,Z5239,Z1447,Z1447⟩,⟨Z2223,Z6302,Z2223,Z2223⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),Z7070,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3533,Z7268,(R u71 (R u65 Z221 65) 71)⟩,⟨Z917,Z4682,Z917,Z917⟩,⟨(R u65 Z1692 65),(R Z5488 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),(R Z6747 u119 119),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z386 u104 104),Z3778,(R Z7467 u119 119),(R Z386 u104 104)⟩,⟨(R u7 Z1139 7),(R Z5036 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1893,(R Z5736 u112 112),Z1893,Z1893⟩,⟨Z2697,(R Z6847 u119 119),Z2697,Z2697⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4131 u20 20) u84 84),Z7636,(R u76 Z586 76)⟩,⟨Z1339,(R (R Z5140 u20 20) u84 84),Z1339,Z1339⟩,⟨(R u57 Z2089 57),Z6014,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),Z6952,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4396 u112 112),Z7819,(R u7 Z720 7)⟩,⟨(R Z1498 u125 125),Z5272,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2243,Z6390,Z2243,Z2243⟩,⟨Z3323,Z7121,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3341,Z7133,(R u1 Z12 1)⟩,⟨(R u71 Z736 71),Z4428,(R Z7829 u119 119),(R u71 Z736 71)⟩,⟨(R u126 Z1536 126),Z5290,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u36 Z2250 36),Z6414,(R u36 Z2250 36),(R u36 Z2250 36)⟩⟩,⟨⟨Z267,Z3550,Z7276,Z267⟩,⟨(R Z941 u20 20),Z4711,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1701 65),Z5494,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),Z6756,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3789,Z7484,(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),Z5044,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1900,Z5758,Z1900,Z1900⟩,⟨(R (R Z2716 u84 84) u100 100),Z6857,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4140 u20 20) u84 84),Z7650,(R u76 Z591 76)⟩,⟨Z1349,(R (R Z5145 u20 20) u84 84),Z1349,Z1349⟩,⟨(R u121 Z2117 121),Z6034,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6963,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3388,Z7179,(R u65 Z29 65)⟩,⟨(R Z780 u12 12),(R Z4526 u112 112),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1581,Z5350,Z1581,Z1581⟩,⟨Z2323,Z6562,Z2323,Z2323⟩⟩,⟨⟨Z297,Z3593,(R Z7319 u119 119),Z297⟩,⟨Z1050,(R (R Z4918 u20 20) u84 84),Z1050,Z1050⟩,⟨Z1756,Z5598,Z1756,Z1756⟩,⟨Z2598,Z6785,Z2598,Z2598⟩⟩,⟨⟨(R u76 Z467 76),Z3837,Z7522,(R u76 Z467 76)⟩,⟨Z1210,(R (R Z5070 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u40 Z1937 40),(R Z5797 u112 112),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 Z2806 126),Z6884,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z635,(R (R Z4174 u20 20) u84 84),Z7708,Z635⟩,⟨Z1385,(R (R Z5166 u20 20) u84 84),Z1385,Z1385⟩,⟨Z2164,Z6122,Z2164,Z2164⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6995,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3451,(R Z7214 u119 119),(R u65 Z62 65)⟩,⟨(R u65 Z843 65),Z4578,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1611,(R Z5401 u112 112),Z1611,Z1611⟩,⟨(R u126 Z2394 126),(R Z6698 u119 119),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 Z324 71),Z3670,(R Z7382 u119 119),(R u71 Z324 71)⟩,⟨Z1082,(R Z4972 u112 112),Z1082,Z1082⟩,⟨Z1805,Z5623,Z1805,Z1805⟩,⟨Z2634,Z6806,Z2634,Z2634⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z3903 u20 20) u84 84),Z7562,(R Z514 u12 12)⟩,⟨(R u57 Z1244 57),(R (R Z5092 u20 20) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5840 u112 112),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2878,Z6902,Z2878,Z2878⟩⟩,⟨⟨Z679,Z4248,(R Z7747 u119 119),Z679⟩,⟨Z1421,(R (R Z5187 u20 20) u84 84),Z1421,Z1421⟩,⟨Z2204,Z6218,Z2204,Z2204⟩,⟨Z3121,Z7050,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3505,Z7253,(R u71 (R u65 Z125 65) 71)⟩,⟨Z899,(R Z4652 u112 112),Z899,Z899⟩,⟨Z1649,Z5461,Z1649,Z1649⟩,⟨(R u40 Z2463 40),Z6728,(R u40 Z2463 40),(R u40 Z2463 40)⟩⟩,⟨⟨(R u7 Z340 7),Z3733,(R Z7443 u119 119),(R u7 Z340 7)⟩,⟨Z1121,Z5013,Z1121,Z1121⟩,⟨(R u40 (R u36 Z1830 36) 40),Z5647,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨Z2668,Z6829,Z2668,Z2668⟩⟩,⟨⟨(R u76 Z575 76),Z4086,Z7605,(R u76 Z575 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5117 u20 20) u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u40 (R u36 Z2036 36) 40),Z5966,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u57 Z2940 57),Z6933,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z701,Z4334,Z7794,Z701⟩,⟨Z1474,Z5245,Z1474,Z1474⟩,⟨Z2230,Z6322,Z2230,Z2230⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7078,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3355,(R Z7151 u119 119),(R u1 Z16 1)⟩,⟨(R u71 Z745 71),(R Z4441 u112 112),(R Z7842 u119 119),(R u71 Z745 71)⟩,⟨(R u126 Z1544 126),Z5308,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u36 Z2259 36),(R Z6446 u119 119),(R u36 Z2259 36),(R u36 Z2259 36)⟩⟩,⟨⟨Z285,Z3568,(R Z7289 u119 119),Z285⟩,⟨Z961,(R (R Z4905 u20 20) u84 84),Z961,Z961⟩,⟨Z1712,Z5506,Z1712,Z1712⟩,⟨Z2556,(R Z6763 u119 119),Z2556,Z2556⟩⟩,⟨⟨(R u65 Z424 65),Z3806,Z7491,(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),Z5054,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1909,(R Z5768 u112 112),Z1909,Z1909⟩,⟨Z2735,(R Z6862 u119 119),Z2735,Z2735⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4150 u20 20) u84 84),Z7665,(R u76 Z595 76)⟩,⟨Z1363,(R (R (R Z5150 u20 20) u84 84) u112 112),Z1363,Z1363⟩,⟨(R u121 Z2125 121),Z6050,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6976,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3415,Z7186,(R u65 Z33 65)⟩,⟨Z787,Z4534,Z787,Z787⟩,⟨Z1585,(R Z5375 u112 112),Z1585,Z1585⟩,⟨Z2334,Z6602,Z2334,Z2334⟩⟩,⟨⟨(R u7 Z305 7),Z3609,Z7332,(R u7 Z305 7)⟩,⟨Z1056,Z4942,Z1056,Z1056⟩,⟨(R Z1760 u100 100),Z5602,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2607,Z6790,Z2607,Z2607⟩⟩,⟨⟨(R u76 Z477 76),Z3854,Z7529,(R u76 Z477 76)⟩,⟨Z1223,(R (R Z5078 u20 20) u84 84),Z1223,Z1223⟩,⟨Z1957,Z5805,Z1957,Z1957⟩,⟨(R u126 Z2813 126),Z6888,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z647,(R (R Z4179 u20 20) u84 84),Z7716,Z647⟩,⟨Z1391,(R (R Z5170 u20 20) u84 84),Z1391,Z1391⟩,⟨Z2173,Z6146,Z2173,Z2173⟩,⟨(R u121 Z3059 121),Z7012,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3469,Z7225,(R u65 Z66 65)⟩,⟨(R u65 Z851 65),Z4592,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1623,Z5415,Z1623,Z1623⟩,⟨Z2423,Z6714,Z2423,Z2423⟩⟩,⟨⟨(R u71 Z328 71),Z3689,Z7409,(R u71 Z328 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4984 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1815 u100 100),Z5628,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2647,Z6810,Z2647,Z2647⟩⟩,⟨⟨Z519,Z3939,Z7580,Z519⟩,⟨(R u121 Z1268 121),(R (R Z5096 u20 20) u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1990 7),(R Z5845 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 Z2887 64),Z6911,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z683,Z4264,Z7752,Z683⟩,⟨Z1427,Z5205,Z1427,Z1427⟩,⟨Z2212,Z6246,Z2212,Z2212⟩,⟨(R u126 Z3206 126),Z7056,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3521,Z7257,(R (R Z162 u12 12) u20 20)⟩,⟨Z910,(R Z4660 u112 112),Z910,Z910⟩,⟨(R Z1657 u128 128),(R Z5466 u112 112),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u64 Z2473 64),Z6733,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z3750,Z7451,(R u40 (R u7 Z344 7) 40)⟩,⟨Z1126,(R Z5022 u112 112),Z1126,Z1126⟩,⟨(R u40 (R u36 Z1836 36) 40),Z5715,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u36 Z2674 36),Z6839,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u76 Z579 76),Z4114,Z7615,(R u76 Z579 76)⟩,⟨Z1322,(R (R Z5121 u20 20) u84 84),Z1322,Z1322⟩,⟨(R u40 Z2044 40),Z5982,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u57 Z2947 57),Z6938,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z705,Z4346,(R Z7802 u119 119),Z705⟩,⟨Z1484,Z5262,Z1484,Z1484⟩,⟨Z2236,(R Z6346 u119 119),Z2236,Z2236⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7097,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,Z7156,(R u65 Z20 65)⟩,⟨(R u71 Z751 71),Z4456,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1553,(R Z5333 u112 112),Z1553,Z1553⟩,⟨(R u76 Z2284 76),(R Z6490 u119 119),(R u76 Z2284 76),(R u76 Z2284 76)⟩⟩,⟨⟨Z289,Z3574,Z7294,Z289⟩,⟨(R Z968 u84 84),(R (R Z4910 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u36 Z1724 36),Z5518,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6767,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z431 65),Z3821,(R Z7500 u119 119),(R u65 Z431 65)⟩,⟨(R Z1177 u119 119),(R (R Z5062 u20 20) u84 84),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z1920,(R Z5772 u112 112),Z1920,Z1920⟩,⟨Z2764,Z6867,Z2764,Z2764⟩⟩,⟨⟨Z599,(R (R Z4158 u20 20) u84 84),Z7676,Z599⟩,⟨Z1372,(R (R Z5154 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2136,Z6086,Z2136,Z2136⟩,⟨(R u57 Z3022 57),Z6983,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3425,Z7198,(R u1 Z37 1)⟩,⟨Z798,Z4546,Z798,Z798⟩,⟨Z1591,Z5387,Z1591,Z1591⟩,⟨(R Z2345 u125 125),Z6622,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z3620,Z7358,(R u7 Z314 7)⟩,⟨Z1070,Z4955,Z1070,Z1070⟩,⟨(R Z1764 u100 100),Z5609,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2612,Z6795,Z2612,Z2612⟩⟩,⟨⟨(R u76 Z481 76),Z3862,Z7540,(R u76 Z481 76)⟩,⟨(R Z1230 u84 84),(R (R Z5082 u20 20) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z1969,(R Z5817 u112 112),Z1969,Z1969⟩,⟨Z2826,Z6892,Z2826,Z2826⟩⟩,⟨⟨Z652,Z4192,Z7730,Z652⟩,⟨Z1395,(R (R (R Z5175 u20 20) u84 84) u112 112),Z1395,Z1395⟩,⟨Z2185,Z6174,Z2185,Z2185⟩,⟨(R u64 Z3089 64),Z7020,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3473,Z7239,(R u65 Z70 65)⟩,⟨Z859,Z4602,Z859,Z859⟩,⟨Z1634,Z5429,Z1634,Z1634⟩,⟨(R u127 Z2439 127),Z6718,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 Z332 71),Z3710,Z7427,(R u71 Z332 71)⟩,⟨Z1107,Z4989,Z1107,Z1107⟩,⟨(R u36 Z1820 36),(R Z5633 u112 112),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2660 u119 119),Z6816,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u76 Z525 76),Z3955,Z7591,(R u76 Z525 76)⟩,⟨(R u121 Z1276 121),(R (R Z5100 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1996 7),Z5855,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u64 (R u40 Z2898 40) 64),Z6918,(R u64 (R u40 Z2898 40) 64),(R u64 (R u40 Z2898 40) 64)⟩⟩,⟨⟨Z687,Z4306,(R Z7765 u119 119),Z687⟩,⟨(R u76 Z1436 76),Z5232,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2220,Z6278,Z2220,Z2220⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7061,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3528,Z7263,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z914 u84 84),(R Z4668 u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u1 Z1666 1),Z5479,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z6741,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z365 71),Z3763,Z7461,(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),(R Z5029 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1871,(R Z5733 u112 112),Z1871,Z1871⟩,⟨(R u36 Z2683 36),Z6844,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4126 u20 20) u84 84),Z7628,(R u76 Z583 76)⟩,⟨Z1336,(R (R Z5125 u20 20) u84 84),Z1336,Z1336⟩,⟨(R u40 Z2054 40),Z5998,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u121 Z2952 121),Z6946,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4364,(R Z7814 u119 119),(R u7 Z714 7)⟩,⟨(R Z1495 u125 125),Z5269,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2240,Z6370,Z2240,Z2240⟩,⟨Z3319,(R Z7117 u119 119),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,Z7170,(R u65 Z25 65)⟩,⟨Z762,Z4464,Z762,Z762⟩,⟨(R Z1577 u63 63),(R Z5345 u112 112),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6538,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨Z293,Z3585,Z7299,Z293⟩,⟨Z1032,(R (R (R Z4914 u20 20) u84 84) u112 112),Z1032,Z1032⟩,⟨Z1743,Z5551,Z1743,Z1743⟩,⟨Z2589,Z6779,Z2589,Z2589⟩⟩,⟨⟨Z460,Z3825,Z7510,Z460⟩,⟨(R Z1203 u20 20),(R (R (R Z5066 u20 20) u84 84) u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1924,Z5786,Z1924,Z1924⟩,⟨(R Z2770 u125 125),Z6879,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z625,(R (R Z4167 u20 20) u84 84),Z7693,Z625⟩,⟨Z1378,(R (R Z5161 u20 20) u84 84),Z1378,Z1378⟩,⟨(R (R Z2159 u46 46) u58 58),Z6106,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6990,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3441,Z7206,(R u1 Z41 1)⟩,⟨(R u1 Z814 1),Z4558,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1597 127),(R Z5397 u112 112),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2382 126),(R Z6650 u119 119),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u71 Z319 71),Z3658,Z7373,(R u71 Z319 71)⟩,⟨Z1075,Z4963,Z1075,Z1075⟩,⟨(R u36 Z1773 36),Z5615,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2623,Z6800,Z2623,Z2623⟩⟩,⟨⟨Z485,Z3868,Z7549,Z485⟩,⟨(R Z1234 u84 84),(R (R Z5086 u20 20) u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z1974 u104 104),Z5826,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2848,Z6897,Z2848,Z2848⟩⟩,⟨⟨Z663,(R Z4228 u112 112),Z7741,Z663⟩,⟨(R (R Z1415 u12 12) u20 20),(R (R Z5181 u20 20) u84 84),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2189,Z6194,Z2189,Z2189⟩,⟨Z3117,Z7034,Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3498,Z7246,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z887 u20 20),(R Z4624 u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1640,(R Z5436 u112 112),Z1640,Z1640⟩,⟨(R u127 Z2446 127),Z6723,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z336 7),Z3716,Z7437,(R u7 Z336 7)⟩,⟨Z1115,Z5006,Z1115,Z1115⟩,⟨(R u40 (R u36 Z1825 36) 40),Z5639,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R Z2664 u119 119),Z6821,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨Z535,Z4062,(R Z7596 u119 119),Z535⟩,⟨Z1282,(R (R (R Z5108 u20 20) u84 84) u112 112),Z1282,Z1282⟩,⟨(R u71 Z2021 71),Z5869,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2928 u104 104) u119 119) u128 128),Z6924,(R (R (R Z2928 u104 104) u119 119) u128 128),(R (R (R Z2928 u104 104) u119 119) u128 128)⟩⟩,⟨⟨Z693,Z4320,Z7778,Z693⟩,⟨Z1461,(R Z5240 u112 112),Z1461,Z1461⟩,⟨Z2224,Z6306,Z2224,Z2224⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7072,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3534,Z7270,(R u71 (R u65 Z231 65) 71)⟩,⟨Z928,Z4683,Z928,Z928⟩,⟨(R u65 Z1694 65),(R Z5489 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2538 121),Z6749,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z387,Z3780,Z7470,Z387⟩,⟨(R u7 Z1141 7),(R Z5037 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1894,Z5741,Z1894,Z1894⟩,⟨Z2703,Z6848,Z2703,Z2703⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4132 u20 20) u84 84),Z7639,(R u76 Z587 76)⟩,⟨Z1340,(R (R (R Z5141 u20 20) u84 84) u112 112),Z1340,Z1340⟩,⟨(R u57 Z2095 57),Z6018,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),Z6955,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4408,Z7821,(R u7 Z722 7)⟩,⟨(R Z1499 u125 125),Z5275,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u36 Z2244 36),Z6394,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3324,Z7124,Z3324,Z3324⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40893 ok40893)
