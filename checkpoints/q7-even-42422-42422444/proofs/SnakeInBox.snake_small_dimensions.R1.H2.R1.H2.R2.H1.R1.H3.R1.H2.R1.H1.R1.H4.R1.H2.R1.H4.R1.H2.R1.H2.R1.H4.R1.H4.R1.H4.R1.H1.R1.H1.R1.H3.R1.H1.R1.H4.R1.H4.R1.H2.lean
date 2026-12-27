import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s38030 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 8781316788803793485836) (lf 57349)) (node (lf 10805829787) (lf 1117015861950873696) (lf 891813892295540772) (lf 10805829787)) (node (lf 1417373) (lf 1144026467081486380) (lf 1417373) (lf 1417373)) (node (lf 192420910841886) (lf 128657491918932) (lf 192420910841886) (lf 192420910841886))) (node (node (lf 9740205143286557491204) (lf 774702701744422923) (lf 6493947549655459119124) (lf 9740205143286557491204)) (node (lf 12148121765) (lf 8486322012608304431128) (lf 12148121765) (lf 12148121765)) (node (lf 55531042021381) (lf 8265060178308352278580) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504023753) (lf 114358336749576) (lf 15504023753) (lf 15504023753))) (node (node (lf 9731940489) (lf 1026915282369413164) (lf 8781587009179482718228) (lf 9731940489)) (node (lf 95119232770189) (lf 981879287236100124) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 1080973874214862920) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130791) (lf 6051162634893771505672) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261025489527685140) (lf 954868679756480523) (lf 828750302701420570) (lf 1261025489527685140)) (node (lf 12148170901) (lf 1053958871506911260) (lf 12148170901) (lf 12148170901)) (node (lf 8855378520966094717072) (lf 1080983770222166080) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3293463) (lf 7010501413119470108680) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335429) (lf 3162463) (lf 7305604284502109274124) (lf 1335429)) (node (lf 53330676293657) (lf 1117019159478976523) (lf 7674728331454972461094) (lf 53330676293657)) (node (lf 140200551866543) (lf 8855446056262632734764) (lf 140200551866543) (lf 140200551866543)) (node (lf 1843297) (lf 9150666041026793046100) (lf 1843297) (lf 1843297))) (node (node (lf 42333143965709) (lf 1026904284635267083) (lf 6272631656766815633428) (lf 42333143965709)) (node (lf 12282290339) (lf 1053947876122034200) (lf 12282290339) (lf 12282290339)) (node (lf 7822338331541218279556) (lf 1080983769416859700) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407411962027) (lf 130851950936086) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14161191059) (lf 954862086109429812) (lf 7305631311597431685142) (lf 14161191059)) (node (lf 11879702699) (lf 1053941279320604700) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 1117009268303659092) (lf 1695823) (lf 1695823)) (node (lf 140204310388959) (lf 6124985639985762959368) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6789122479188201341064) (lf 119860190306376) (lf 882806692369694746) (lf 6789122479188201341064)) (node (lf 135802102669463) (lf 1053967667600064540) (lf 135802102669463) (lf 135802102669463)) (node (lf 186922681532436) (lf 981896882375196744) (lf 186922681532436) (lf 186922681532436)) (node (lf 3277089) (lf 828755799051681800) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630585349) (lf 3162479) (lf 7305658327697637818380) (lf 4630585349)) (node (lf 7084274890716363292816) (lf 981870490874511384) (lf 882806693846089776) (lf 7084274890716363292816)) (node (lf 12953575609) (lf 864793395116638260) (lf 12953575609) (lf 12953575609)) (node (lf 15772475619) (lf 1117024663613931632) (lf 15772475619) (lf 15772475619))) (node (node (lf 253969) (lf 918820094950866972) (lf 6494019607249497178132) (lf 253969)) (node (lf 1515697) (lf 981901277200547864) (lf 1515697) (lf 1515697)) (node (lf 1477224663142154308) (lf 9150666023434607001652) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 140203907735759) (lf 108862657576996) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117108525670547) (lf 139650057429044) (lf 6494019608349008805910) (lf 117108525670547)) (node (lf 11216124835161333678124) (lf 128655343976476) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14966972619) (lf 139653279072356) (lf 14966972619) (lf 14966972619)) (node (lf 3285391) (lf 7231799291609604079624) (lf 3285391) (lf 3285391))) (node (node (lf 8043618172539877081226) (lf 1080976069815566412) (lf 7674584212968361459744) (lf 8043618172539877081226)) (node (lf 136901614297269) (lf 1053941280394346540) (lf 136901614297269) (lf 136901614297269)) (node (lf 2023575) (lf 1053967670552854600) (lf 2023575) (lf 2023575)) (node (lf 3457325) (lf 891813890416492552) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7231862348606289805445) (lf 3506553) (lf 1071957875780075532) (lf 7231862348606289805445)) (node (lf 12013887651) (lf 8855211858086892765208) (lf 936856486981271620) (lf 12013887651)) (node (lf 14161584323) (lf 8412580087702768582708) (lf 14161584323) (lf 14161584323)) (node (lf 125909249589412) (lf 9150666049822886068324) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1695879) (lf 102266124468231) (lf 999900282278887444) (lf 1695879)) (node (lf 8633913991695816810634) (lf 9150593950447406153752) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12175202411205714526218) (lf 8855464076158700388406) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 202317723713616) (lf 114361021104176) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 84022336846697872777953286) (lf 14631256203) (lf 7305766419586253045782) (lf 84022336846697872777953286)) (node (lf 12550840499) (lf 8265042150715703230492) (lf 12550840499) (lf 12550840499)) (node (lf 101553310987325458780586000) (lf 7822338327135587500096) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3244301) (lf 6051252706886319079432) (lf 3244301) (lf 3244301))) (node (node (lf 10537361549) (lf 123159933149280) (lf 7305766425083811184672) (lf 10537361549)) (node (lf 12550824107) (lf 139650460385324) (lf 12550824107) (lf 12550824107)) (node (lf 14295834777) (lf 1080983771027472460) (lf 14295834777) (lf 14295834777)) (node (lf 3350935) (lf 7453376393276635529224) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548869) (lf 3293515) (lf 6272568601973985820684) (lf 548869)) (node (lf 10671579287) (lf 1035953267949748324) (lf 7674737337554715590692) (lf 10671579287)) (node (lf 35738356211743) (lf 1053958872580653100) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025195679) (lf 8412724220483030745172) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 13490135177) (lf 819738704125280280) (lf 8191048004439824875540) (lf 13490135177)) (node (lf 15369412773) (lf 954865385785163800) (lf 15369412773) (lf 15369412773)) (node (lf 125907840311491) (lf 9150503893848021368884) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892553) (lf 12349177868) (lf 1892553) (lf 1892553))) (node (node (lf 10805715081) (lf 128654403534859) (lf 7010456384819777716246) (lf 10805715081)) (node (lf 792728653582860428) (lf 8855211860285916020764) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1495239061920104460) (lf 119860459159628) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2089207) (lf 828739306377019400) (lf 2089207) (lf 2089207))) (node (node (lf 10268893333) (lf 1008911876090232843) (lf 7305649328194964455450) (lf 10268893333)) (node (lf 101716973625493) (lf 1008926173768187932) (lf 101716973625493) (lf 101716973625493)) (node (lf 1745107) (lf 1053965470992695360) (lf 1745107) (lf 1745107)) (node (lf 3162395) (lf 8781388844198808289288) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597575) (lf 3440993) (lf 6125039685380314759180) (lf 1597575)) (node (lf 123705863954589) (lf 136355146457208) (lf 7674737338654227218470) (lf 123705863954589)) (node (lf 7084410014100092207262) (lf 9150611975841031946284) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1585320401457250336) (lf 128657894621280) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 81000834017446539126980612) (lf 1116976279532273688) (lf 7305649324896429572116) (lf 81000834017446539126980612)) (node (lf 8486322024707295297670) (lf 7527172385566955733016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56629748359235) (lf 1053965470187388980) (lf 56629748359235) (lf 56629748359235)) (node (lf 130857656139946) (lf 12349292570) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 12013756563) (lf 119858848161844) (lf 6272631657866327261206) (lf 12013756563)) (node (lf 12819226795) (lf 7084369465202851627036) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 15705260218) (lf 7449747535) (lf 7449747535)) (node (lf 140204243271902) (lf 7305577260705321746440) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1270031589404983306) (lf 1026930675263766600) (lf 999900282681540634) (lf 1270031589404983306)) (node (lf 105015642742935) (lf 1080992563899269148) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916693) (lf 1053958874459701320) (lf 14295916693) (lf 14295916693)) (node (lf 3309861) (lf 7674611221371986198536) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3408241) (lf 7010528436916257636364) (lf 2483200005)) (node (lf 8265006124671624741008) (lf 8855139800492854706200) (lf 7305766433879904206896) (lf 8265006124671624741008)) (node (lf 106115691323553) (lf 119859251150900) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772442787) (lf 9150612004428334268512) (lf 15772442787) (lf 15772442787))) (node (node (lf 647215) (lf 1008892087498440732) (lf 7674611227969055965204) (lf 647215)) (node (lf 1400875) (lf 8855392002071987912728) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 1026922981836488758) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203773485263) (lf 12349390886) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117110136316053) (lf 1008906381149601846) (lf 828759098526138390) (lf 117110136316053)) (node (lf 12953460911) (lf 7379562406379015110684) (lf 12953460911) (lf 12953460911)) (node (lf 1712209) (lf 17047568570) (lf 1712209) (lf 1712209)) (node (lf 3350935) (lf 8191029983444245594120) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 119860995194891) (lf 7305658338692754096160) (lf 15944730714125)) (node (lf 16711622839) (lf 981884785868062764) (lf 16711622839) (lf 16711622839)) (node (lf 1745097) (lf 139653681840200) (lf 1745097) (lf 1745097)) (node (lf 3211569) (lf 1071957875511640072) (lf 3211569) (lf 3211569)))) (node (node (node (lf 319495) (lf 3416479) (lf 5903633724897170210836) (lf 319495)) (node (lf 29140078338083) (lf 7084360455804573614104) (lf 936857586492899398) (lf 29140078338083)) (node (lf 15235342531) (lf 1144019870548492340) (lf 15235342531) (lf 15235342531)) (node (lf 196819964190758) (lf 139654084771952) (lf 196819964190758) (lf 196819964190758))) (node (node (lf 7600842271574581133446) (lf 918828891043889196) (lf 7305793440084505690132) (lf 7600842271574581133446)) (node (lf 26941055131685) (lf 9150611964845915668504) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206509478091) (lf 954868686601748544) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194289) (lf 13557497930) (lf 16175194289) (lf 16175194289))) (node (node (lf 10256632915856606773254) (lf 126456320548966) (lf 7674728322658879438870) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 9150485866255372320796) (lf 12282388643) (lf 12282388643)) (node (lf 132505178595533) (lf 9150503900445091135552) (lf 132505178595533) (lf 132505178595533)) (node (lf 3211535) (lf 828750301493461000) (lf 3211535) (lf 3211535))) (node (node (lf 10537312397) (lf 131956025982987) (lf 8191237162221244547104) (lf 10537312397)) (node (lf 105015911211163) (lf 8265006130714777223212) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117015867118911640) (lf 9150593979034708475980) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3506497) (lf 8781559980984648679432) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548875) (lf 3490125) (lf 7305586270103599759372) (lf 548875)) (node (lf 14966579351) (lf 1080989264223535204) (lf 7231916401692590342182) (lf 14966579351)) (node (lf 106115691372719) (lf 1008926174841929772) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967070927) (lf 1144037464882282580) (lf 14967070927) (lf 14967070927))) (node (node (lf 221195) (lf 900803497418096664) (lf 828750302298767380) (lf 221195)) (node (lf 1368103) (lf 1080966175351767064) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 8412670159695316156468) (lf 112713432342661) (lf 112713432342661)) (node (lf 2040037) (lf 12349243412) (lf 2040037) (lf 2040037))) (node (node (lf 14027202705) (lf 1116987274916986924) (lf 7674539171474529533974) (lf 14027202705)) (node (lf 4228259887) (lf 837768497206820892) (lf 4228259887) (lf 4228259887)) (node (lf 114912724082829) (lf 1080976073238118476) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023607) (lf 7453115184498247565320) (lf 2023607) (lf 2023607))) (node (node (lf 12416393367) (lf 128655745875979) (lf 6494019610548032061466) (lf 12416393367)) (node (lf 34638307581975) (lf 1117012564825276444) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794259) (lf 1053967670015983680) (lf 1794259) (lf 1794259)) (node (lf 3293467) (lf 7010510420318724866056) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335443) (lf 3539297) (lf 7231844329804901122060) (lf 1335443)) (node (lf 123705863938201) (lf 139654620831864) (lf 7231916403891613597738) (lf 123705863938201)) (node (lf 9371810785588483047582) (lf 9150666019036560490540) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321377) (lf 128658163056740) (lf 15101321377) (lf 15101321377))) (node (node (lf 112710479093893) (lf 774704906874748956) (lf 6494001592850987663380) (lf 112710479093893)) (node (lf 12416589991) (lf 8855337958876459368472) (lf 12416589991) (lf 12416589991)) (node (lf 12027736546106338197510) (lf 8486529193584326639668) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 90170691190816) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465171) (lf 1035926877187244043) (lf 7305649325995941199894) (lf 29139004465171)) (node (lf 16040583343) (lf 8486322014807327686684) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 1026943872825852000) (lf 6375989319) (lf 6375989319)) (node (lf 1148553160883421374) (lf 8781316786604770230280) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 120409073885339) (lf 1117002667811340360) (lf 7674737332057157451802) (lf 120409073885339)) (node (lf 7010591510958326464662) (lf 1144046257217339420) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827027) (lf 1008926176720977992) (lf 1827027) (lf 1827027)) (node (lf 3260711) (lf 7231916385199915925512) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3506545) (lf 828759097855049740) (lf 10000343173)) (node (lf 2885984291) (lf 837764098891808792) (lf 7453376415266868084784) (lf 2885984291)) (node (lf 106115288670369) (lf 1080966177230815284) (lf 106115288670369) (lf 106115288670369)) (node (lf 23891583012) (lf 139653682036832) (lf 23891583012) (lf 23891583012))) (node (node (lf 1302673) (lf 1026906483658555403) (lf 7453277320681902964756) (lf 1302673)) (node (lf 129204361732267) (lf 1026940572009267224) (lf 129204361732267) (lf 129204361732267)) (node (lf 1646789) (lf 8412634131997808754742) (lf 1646789) (lf 1646789)) (node (lf 9372026984762366017742) (lf 12349423658) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6641530511650192507012) (lf 109963646132296) (lf 855785094336987158) (lf 6641530511650192507012)) (node (lf 11879686289) (lf 8412580074508629049372) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192783) (lf 7527172407557188288576) (lf 62128917192783) (lf 62128917192783)) (node (lf 3178761) (lf 6272586614173472079880) (lf 3178761) (lf 3178761))) (node (node (lf 1279039888305635340) (lf 128657088217099) (lf 7231916398394055458848) (lf 1279039888305635340)) (node (lf 16711622837) (lf 918836590108311596) (lf 16711622837) (lf 16711622837)) (node (lf 2040033) (lf 981901280690208844) (lf 2040033) (lf 2040033)) (node (lf 3424565) (lf 7674701293364533772296) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1368199) (lf 109960223064075) (lf 828744804740546580) (lf 1368199)) (node (lf 55528894275589) (lf 981883685014241304) (lf 999913478834339920) (lf 55528894275589)) (node (lf 1613893) (lf 8265042163909842763828) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 81372987424776) (lf 16040911047) (lf 16040911047))) (node (node (lf 3288473613) (lf 119858310512647) (lf 8781532965983954173972) (lf 3288473613)) (node (lf 11068262641749675245580) (lf 139653681446936) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 129207314800843) (lf 1116998273187381312) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023651) (lf 130854635290686) (lf 2023651) (lf 2023651))) (node (node (lf 12282159251) (lf 131953878499339) (lf 7674737329858134196246) (lf 12282159251)) (node (lf 6863008549520194945170) (lf 8265060165114212745244) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132505178579145) (lf 8486457142587358347328) (lf 132505178579145) (lf 132505178579145)) (node (lf 3326223) (lf 7453205256490795139080) (lf 3326223) (lf 3326223))) (node (node (lf 4228128799) (lf 17047437447) (lf 8781541979780278698016) (lf 4228128799)) (node (lf 1532085) (lf 7822320301741961707564) (lf 1532085) (lf 1532085)) (node (lf 120410684874907) (lf 1144039663368699980) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162439) (lf 5903624713299868942348) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 8781325796003048243212) (lf 77978150488493595035746308)) (node (lf 53328528793625) (lf 139653278367755) (lf 909828290939273254) (lf 53328528793625)) (node (lf 140200686117023) (lf 1080983768879988780) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202699612319) (lf 1144039663905570900) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1269899) (lf 119856968171531) (lf 7674566191972782178324) (lf 1269899)) (node (lf 10846928735012479320070) (lf 7822284261949826400280) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747289221) (lf 1144030865664933940) (lf 117111747289221) (lf 117111747289221)) (node (lf 1974473) (lf 93468555034646) (lf 1974473) (lf 1974473))) (node (node (lf 1812127763) (lf 900818890580885556) (lf 6493974572352735019030) (lf 1812127763)) (node (lf 7449468971) (lf 7822230220953321111580) (lf 7449468971) (lf 7449468971)) (node (lf 936861435992506508) (lf 1008922877246570580) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3080313) (lf 5534689829625983565832) (lf 3080313) (lf 3080313))) (node (node (lf 10268876937) (lf 918844284206678088) (lf 7674611231267590848538) (lf 10268876937)) (node (lf 105015777091763) (lf 8855446047466539712540) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698569875) (lf 1117021363334217792) (lf 14698569875) (lf 14698569875)) (node (lf 3490077) (lf 7674593206973476683784) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3506533) (lf 8191075021639542636556) (lf 1089541)) (node (lf 106113677861009) (lf 837755302798655512) (lf 8781505956480817807402) (lf 106113677861009)) (node (lf 175926223028272) (lf 981884786404933684) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504023779) (lf 139653413552230) (lf 15504023779) (lf 15504023779))) (node (node (lf 7526974222789667537028) (lf 102265051471900) (lf 7453232284685629177876) (lf 7526974222789667537028)) (node (lf 12416589989) (lf 1053954473191899160) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453701) (lf 1144039661758087220) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203907735787) (lf 108862389141536) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801155093) (lf 1080962875944468532) (lf 7231871356900223533078) (lf 46732801155093)) (node (lf 62126769446959) (lf 954865386053599260) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027448519) (lf 1035953271103864932) (lf 14027448519) (lf 14027448519)) (node (lf 3219847) (lf 6124994647185017716744) (lf 3219847) (lf 3219847))) (node (node (lf 6862900449933387776138) (lf 954875280248963148) (lf 828752502127362080) (lf 6862900449933387776138)) (node (lf 9076653869361651826838) (lf 7822230229749414133804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023647) (lf 139652608098376) (lf 2023647) (lf 2023647)) (node (lf 3195179) (lf 8191147077034557440008) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3408249) (lf 891813890684928012) (lf 13221601413)) (node (lf 15235063971) (lf 981879286967664664) (lf 909831590682116158) (lf 15235063971)) (node (lf 5033730115) (lf 7527136372163099492404) (lf 5033730115) (lf 5033730115)) (node (lf 15369789637) (lf 1144040764490956900) (lf 15369789637) (lf 15369789637))) (node (node (lf 1433739) (lf 1080949679992307723) (lf 882806691967041556) (lf 1433739)) (node (lf 129205167055019) (lf 139652607705112) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027399305) (lf 1026940574022533174) (lf 14027399305) (lf 14027399305)) (node (lf 9372026984762097385646) (lf 12349472816) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7822230220957683957892) (lf 116560715898964) (lf 936849887629803542) (lf 7822230220957683957892)) (node (lf 16174686353) (lf 1144019868937879580) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192777) (lf 1053952276852965440) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293449) (lf 7305604282303086018568) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397517) (lf 1117009263874179083) (lf 891813892027105312) (lf 88521223397517)) (node (lf 9150449853405433594008) (lf 1026922981165400108) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 2039961) (lf 9150539935839179931724) (lf 2039961) (lf 2039961)) (node (lf 3359031) (lf 7453367386077380771848) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40133852274697) (lf 126452897726475) (lf 7674521155976508391444) (lf 40133852274697)) (node (lf 11611185315) (lf 8855247886883911794712) (lf 7674737355146901635140) (lf 11611185315)) (node (lf 55530505183301) (lf 9150485879449511854132) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 96766150443016) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957257) (lf 1008900883591462956) (lf 8781541973183208931348) (lf 5435957257)) (node (lf 1351106279510409228) (lf 7084324429206577840156) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8634058124478226456714) (lf 119860190724168) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1859763) (lf 5460866824533992112136) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768341) (lf 17047175179) (lf 8191291199919214952470) (lf 18143619768341)) (node (lf 169328347742228) (lf 9150503880653881835548) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085524113) (lf 1144030866470240320) (lf 123709085524113) (lf 123709085524113)) (node (lf 3162391) (lf 6125057697579801018376) (lf 3162391) (lf 3162391))) (node (node (lf 6375596059) (lf 1035951068658057312) (lf 828755800930730020) (lf 6375596059)) (node (lf 1581229) (lf 981896880496148524) (lf 1581229) (lf 1581229)) (node (lf 120410617757850) (lf 1144046260438564940) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293511) (lf 7231790286609372577804) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3195211) (lf 5903633720499123699724) (lf 90117)) (node (lf 10805829783) (lf 1117015860944044043) (lf 936849888569327652) (lf 10805829783)) (node (lf 864793395117523100) (lf 981901278542725164) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 15101321435) (lf 1080983771564343380) (lf 15101321435) (lf 15101321435))) (node (node (lf 9731907717) (lf 810731499300257799) (lf 828747003763834900) (lf 9731907717)) (node (lf 11611185285) (lf 864793393237590040) (lf 11611185285) (lf 11611185285)) (node (lf 97926090784102505085681668) (lf 8412634130898297126964) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892581) (lf 81373255860236) (lf 1892581) (lf 1892581))) (node (node (lf 10805715085) (lf 1035922479140667403) (lf 5903651740395191353366) (lf 10805715085)) (node (lf 11611234445) (lf 8264916049926136627228) (lf 11611234445) (lf 11611234445)) (node (lf 42336231399437) (lf 1117002671233892424) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040055) (lf 6124949611188743929864) (lf 2040055) (lf 2040055))) (node (node (lf 1261025489527685128) (lf 954868683447631936) (lf 7231844337501482516506) (lf 1261025489527685128)) (node (lf 99517816152213) (lf 8855392004271011168284) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855446076609906966672) (lf 1117012567241195584) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3326231) (lf 7231862342004387381256) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597573) (lf 3318163) (lf 7453178237092054122508) (lf 1597573)) (node (lf 87045020344130017658339344) (lf 139653412601867) (lf 8191237165519779430438) (lf 87045020344130017658339344)) (node (lf 140200551866527) (lf 9150593961442522431532) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332689952801) (lf 1144046260975435860) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 42334217805837) (lf 1035911486239457304) (lf 6493992585651732906004) (lf 42334217805837)) (node (lf 15503515811) (lf 8855301930079440338968) (lf 15503515811) (lf 15503515811)) (node (lf 8412634141899923931268) (lf 1117012566435889204) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407411765419) (lf 90170288537626) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10403111059) (lf 954862082686615563) (lf 7674566193072293806102) (lf 10403111059)) (node (lf 12819243183) (lf 8855247889082935050268) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 139652205330516) (lf 5436465227) (lf 5436465227)) (node (lf 140204310388927) (lf 6493920521460625080328) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1269787) (lf 119860189790219) (lf 891813891624452122) (lf 1269787)) (node (lf 105015642841255) (lf 8855464061865049227292) (lf 105015642841255) (lf 105015642841255)) (node (lf 186922681532436) (lf 9150503904843137646664) (lf 186922681532436) (lf 186922681532436)) (node (lf 3178789) (lf 7231889363602151653384) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 7674593209172499939340) (lf 1409392645)) (node (lf 8264866511433774596240) (lf 8264843990133075312664) (lf 891813893100847152) (lf 8264866511433774596240)) (node (lf 12953575601) (lf 900822192135667764) (lf 12953575601) (lf 12953575601)) (node (lf 15504007363) (lf 139654084640880) (lf 15504007363) (lf 15504007363))) (node (node (lf 647185) (lf 918820090991050763) (lf 828755799856988180) (lf 647185)) (node (lf 1450121) (lf 8265096191712208519192) (lf 1450121) (lf 1450121)) (node (lf 1477224663142137864) (lf 1144046258827952180) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 140203907735727) (lf 114360215797796) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136283283) (lf 139650056749067) (lf 7231889371298733047830) (lf 117110136283283)) (node (lf 11216124826914795126800) (lf 1080966175620202524) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040714443) (lf 139653413290086) (lf 16040714443) (lf 16040714443)) (node (lf 3293443) (lf 7305586267904576503816) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 1117004865827602443) (lf 6494001599448057430048) (lf 1286173)) (node (lf 12953526455) (lf 8855247897879028072492) (lf 12953526455) (lf 12953526455)) (node (lf 14967005383) (lf 1144039663100264520) (lf 14967005383) (lf 14967005383)) (node (lf 3506477) (lf 909828288926007304) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1105927) (lf 3539321) (lf 7305766414088694906892) (lf 1105927)) (node (lf 15235113123) (lf 9150359763266782461976) (lf 999906881764573252) (lf 15235113123)) (node (lf 15235326147) (lf 1053947878001082420) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 1144046262049177700) (lf 1892455) (lf 1892455))) (node (node (lf 1433759) (lf 102266124468235) (lf 1071957876316946452) (lf 1433759)) (node (lf 8633913990596238000266) (lf 1144037460855750680) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1486229663507824650) (lf 1144039661892304950) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 202317723713584) (lf 130853695766576) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10256524826167014998022) (lf 123157785665632) (lf 8191210135125922136086) (lf 10256524826167014998022)) (node (lf 12148170915) (lf 8412616103305648078876) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461298487312) (lf 981896881838325824) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3293453) (lf 6125039683181291503624) (lf 3293453) (lf 3293453))) (node (node (lf 88521223348365) (lf 125358956118023) (lf 7305793446681575456800) (lf 88521223348365)) (node (lf 12550758555) (lf 7527136367765052981292) (lf 12550758555) (lf 12550758555)) (node (lf 16711852185) (lf 1117012568046501964) (lf 16711852185) (lf 16711852185)) (node (lf 3408193) (lf 7674737322161552801800) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548871) (lf 3342667) (lf 6493929530858903093260) (lf 548871)) (node (lf 12819095707) (lf 128658162089995) (lf 8191246171619522560036) (lf 12819095707)) (node (lf 11732417495893667069982) (lf 8855392013067104190508) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 17114603743) (lf 1053965472334872660) (lf 17114603743) (lf 17114603743))) (node (node (lf 7379382255801213173892) (lf 102264783036440) (lf 6051252713483388846100) (lf 7379382255801213173892)) (node (lf 15369281669) (lf 119859250921496) (lf 15369281669) (lf 15369281669)) (node (lf 125908377182403) (lf 1144026467618357300) (lf 125908377182403) (lf 125908377182403)) (node (lf 16712081637) (lf 114358605185036) (lf 16712081637) (lf 16712081637))) (node (node (lf 14026940553) (lf 1080958477897957420) (lf 7231817313704694988822) (lf 14026940553)) (node (lf 1433647) (lf 9150359765465805717532) (lf 1433647) (lf 1433647)) (node (lf 1495237412451287052) (lf 1008918479200059468) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 17114783927) (lf 7010393326728413020168) (lf 17114783927) (lf 17114783927))) (node (node (lf 88520954929289) (lf 1026926274868150283) (lf 6272640667264605274138) (lf 88520954929289)) (node (lf 12148056213) (lf 1026940572277702684) (lf 12148056213) (lf 12148056213)) (node (lf 14698586323) (lf 8855446067257749012544) (lf 14698586323) (lf 14698586323)) (node (lf 3195163) (lf 6272640657369000624136) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204363) (lf 3473761) (lf 6272613637970259607564) (lf 1204363)) (node (lf 106113677910169) (lf 1117024658043895920) (lf 8191246172719034187814) (lf 106113677910169)) (node (lf 9371810785588751548590) (lf 1144039661221216300) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1585320401457250336) (lf 1080987070501879904) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 112709673787525) (lf 1116976278524854283) (lf 7674584206371291693076) (lf 112709673787525)) (node (lf 11879637157) (lf 981894680130682904) (lf 11879637157) (lf 11879637157)) (node (lf 56630151028807) (lf 8855446060660679245876) (lf 56630151028807) (lf 56630151028807)) (node (lf 130857655943338) (lf 108861986488346) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14161240211) (lf 1008905281637974068) (lf 6493992586751244533782) (lf 14161240211)) (node (lf 16040452267) (lf 7822239228152575868956) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 131956026589296) (lf 5302214727) (lf 5302214727)) (node (lf 140204243271870) (lf 7453151213295266594824) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 120407194837147) (lf 1035937874518523976) (lf 8191210137324945391642) (lf 120407194837147)) (node (lf 135802505322663) (lf 1117021360918298652) (lf 135802505322663) (lf 135802505322663)) (node (lf 117112149942421) (lf 8855392028460266979400) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162407) (lf 8191120055436793167880) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3441009) (lf 7305676342096147333132) (lf 4630683653)) (node (lf 8265006124671490523280) (lf 9150287705672744402968) (lf 7305793455477668479024) (lf 8265006124671490523280)) (node (lf 12953526449) (lf 1008908583192756276) (lf 12953526449) (lf 12953526449)) (node (lf 8634112179769926238370) (lf 1144039664710877280) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 81605370723245044590002182) (lf 1008892084880637963) (lf 828759098391920660) (lf 81605370723245044590002182)) (node (lf 10994466657705893576714) (lf 9150539907251877609496) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1646791) (lf 7822284278442500816950) (lf 1646791) (lf 1646791)) (node (lf 140203773485231) (lf 114360350015526) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525670533) (lf 105565599621184) (lf 7231916392896497319958) (lf 117108525670533)) (node (lf 16174686383) (lf 7822284264148849655836) (lf 16174686383) (lf 16174686383)) (node (lf 44535523156041) (lf 1117024661466447984) (lf 44535523156041) (lf 44535523156041)) (node (lf 3449251) (lf 8781325793804024987656) (lf 3449251) (lf 3449251))) (node (node (lf 18143888187405) (lf 1008922873824018516) (lf 7674593220167616217120) (lf 18143888187405)) (node (lf 12953526453) (lf 8264961094718503436332) (lf 12953526453) (lf 12953526453)) (node (lf 2040021) (lf 9150666034429723279432) (lf 2040021) (lf 2040021)) (node (lf 3244337) (lf 7231979435594699227144) (lf 3244337) (lf 3244337)))) (node (node (node (lf 581639) (lf 3383707) (lf 6051207677487115059220) (lf 581639)) (node (lf 55528894275619) (lf 7379508360984463310872) (lf 999907981276201030) (lf 55528894275619)) (node (lf 14161633475) (lf 7527172400960118521908) (lf 14161633475) (lf 14161633475)) (node (lf 196819494158374) (lf 139654621642872) (lf 196819494158374) (lf 196819494158374))) (node (node (lf 1187857) (lf 918828887084204043) (lf 7453367392674450538516) (lf 1187857)) (node (lf 26941055131661) (lf 1144039659879039000) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410282221763) (lf 119859653853248) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507191877809) (lf 13960151120) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268893331) (lf 126456320278539) (lf 8191237156723686408214) (lf 10268893331)) (node (lf 12282388627) (lf 1144024266984456220) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573321) (lf 981901279884902464) (lf 123709085573321) (lf 123709085573321)) (node (lf 3244303) (lf 7010483398720960593928) (lf 3244303) (lf 3244303))) (node (node (lf 720662262378037388) (lf 136354072682616) (lf 8781532972581023940640) (lf 720662262378037388)) (node (lf 102816351084699) (lf 1053947877464211500) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066955) (lf 1053967670821290060) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522881) (lf 8191291192222633558024) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286739) (lf 3178833) (lf 7453160222693544607756) (lf 286739)) (node (lf 14966841503) (lf 1117018060974129252) (lf 7305703377987562766374) (lf 14966841503)) (node (lf 106115691372703) (lf 1026940573351444524) (lf 106115691372703) (lf 106115691372703)) (node (lf 17114587355) (lf 1053967671358160980) (lf 17114587355) (lf 17114587355))) (node (node (lf 352267) (lf 918817895927611416) (lf 7231844334202947633172) (lf 352267)) (node (lf 30239724199971) (lf 1116994972370796568) (lf 30239724199971) (lf 30239724199971)) (node (lf 125908377215173) (lf 1053958873117524020) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876169) (lf 108861583835156) (lf 1876169) (lf 1876169))) (node (node (lf 1204243) (lf 139649519812619) (lf 8191048005539336503318) (lf 1204243)) (node (lf 7449485359) (lf 7084360458003596869660) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 1117004870257147980) (lf 112713566560397) (lf 112713566560397)) (node (lf 2039929) (lf 7674476113383164837896) (lf 2039929) (lf 2039929))) (node (node (lf 88520954912905) (lf 1080969472745799744) (lf 828755800259641370) (lf 88520954912905)) (node (lf 170428463505446) (lf 139652607737884) (lf 170428463505446) (lf 170428463505446)) (node (lf 1728707) (lf 9150611986836148224064) (lf 1728707) (lf 1728707)) (node (lf 3391773) (lf 7231871349203642138632) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3391845) (lf 7305631306099873546252) (lf 1597587)) (node (lf 106113677893777) (lf 139654620708875) (lf 891813892698193962) (lf 106113677893777)) (node (lf 9371806279240076607646) (lf 1144046258291081260) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123710025113761) (lf 1080989269525135460) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 112711552835717) (lf 774704900767711243) (lf 828753600833699860) (lf 112711552835717)) (node (lf 1450151) (lf 1144024266716020760) (lf 1450151) (lf 1450151)) (node (lf 15503777987) (lf 1053967669210677300) (lf 15503777987) (lf 15503777987)) (node (lf 62129856897071) (lf 96767761055776) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46732801122323) (lf 128654941151284) (lf 7674584207470803320854) (lf 46732801122323)) (node (lf 8781505959783715651750) (lf 864793393506025500) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449731143) (lf 128657894359136) (lf 7449731143) (lf 7449731143)) (node (lf 3162371) (lf 5682272789415183171592) (lf 3162371) (lf 3162371))) (node (node (lf 102815008776339) (lf 1117002666804314123) (lf 6125057710773940551712) (lf 102815008776339)) (node (lf 9076653869361651925158) (lf 1144050655263916060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728711) (lf 128657491820616) (lf 1728711) (lf 1728711)) (node (lf 3309863) (lf 7305703361494888349704) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3539313) (lf 7231916387398939181068) (lf 13221568645)) (node (lf 2886000675) (lf 7084324427007554584600) (lf 7674737344151785357360) (lf 2886000675)) (node (lf 869299194036617376) (lf 1116994974249844788) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 195719848296484) (lf 9150666047623862812768) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1433745) (lf 1035913683047514123) (lf 7674638249566820237332) (lf 1433745)) (node (lf 129204227498147) (lf 128657491427352) (lf 129204227498147) (lf 129204227498147)) (node (lf 13490495625) (lf 8412670160794827784246) (lf 13490495625) (lf 13490495625)) (node (lf 9372026984762366017710) (lf 104465013653546) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7822122132367603810436) (lf 109963645616139) (lf 882806692101259286) (lf 7822122132367603810436)) (node (lf 16174686381) (lf 1053947876390469660) (lf 16174686381) (lf 16174686381)) (node (lf 53331750395977) (lf 7822320312737077985344) (lf 53331750395977) (lf 53331750395977)) (node (lf 3211529) (lf 6493947543058389352456) (lf 3211529) (lf 3211529))) (node (node (lf 1279038238836817932) (lf 1080980467862077524) (lf 7305703374689027883040) (lf 1279038238836817932)) (node (lf 12953526425) (lf 954865387127341100) (lf 12953526425) (lf 12953526425)) (node (lf 1843353) (lf 8412670172889455689804) (lf 1843353) (lf 1843353)) (node (lf 3473717) (lf 8191210127429340741640) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1630343) (lf 112159246352395) (lf 7231799298206673846292) (lf 1630343)) (node (lf 10773132750418740527108) (lf 8264952076524132401176) (lf 7305793463174249873470) (lf 10773132750418740527108)) (node (lf 55530505150531) (lf 8412616116499787612212) (lf 55530505150531) (lf 55530505150531)) (node (lf 16040911015) (lf 87970057289736) (lf 16040911015) (lf 16040911015))) (node (node (lf 5435957261) (lf 119858311258156) (lf 7453376399873705295892) (lf 5435957261)) (node (lf 1351106279510458404) (lf 1144050654995480600) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129207314768067) (lf 139650863153216) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023635) (lf 114362363281476) (lf 2023635) (lf 2023635))) (node (node (lf 12282224791) (lf 136351925075979) (lf 8191246163922941165590) (lf 12282224791)) (node (lf 1482805) (lf 8412634117704157593628) (lf 1482805) (lf 1482805)) (node (lf 132506252353741) (lf 1053958873922830400) (lf 132506252353741) (lf 132506252353741)) (node (lf 3178773) (lf 7674566185375712411656) (lf 3178773) (lf 3178773))) (node (node (lf 6375612447) (lf 1026943867054456839) (lf 7674755349754201849888) (lf 6375612447)) (node (lf 1532077) (lf 981894681472860204) (lf 1532077) (lf 1532077)) (node (lf 122060489244874) (lf 1117021364139524172) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211591) (lf 6124985642184786214924) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 6125012663782550487052) (lf 1106053)) (node (lf 35736342732825) (lf 1080990363466727526) (lf 936849888703545382) (lf 35736342732825)) (node (lf 105015911309487) (lf 1117012565899018284) (lf 105015911309487) (lf 105015911309487)) (node (lf 17114587343) (lf 1080992567657365588) (lf 17114587343) (lf 17114587343))) (node (node (lf 1400971) (lf 1008889888475185176) (lf 8191075026037589147668) (lf 1400971)) (node (lf 10847144907794593103878) (lf 981890282084106264) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907840311429) (lf 1008926175378800692) (lf 125907840311429) (lf 125907840311429)) (node (lf 2040009) (lf 96767089967126) (lf 2040009) (lf 2040009))) (node (node (lf 10134659219) (lf 900818886352863243) (lf 828750302432985110) (lf 10134659219)) (node (lf 4228243495) (lf 981883685282676764) (lf 4228243495) (lf 4228243495)) (node (lf 114362968260748) (lf 1026937275756085332) (lf 114362968260748) (lf 114362968260748)) (node (lf 3080313) (lf 5682263782215928414216) (lf 3080313) (lf 3080313))) (node (node (lf 12416393365) (lf 918844284475113544) (lf 8191120065332397817882) (lf 12416393365)) (node (lf 105015777091751) (lf 9150593952646429409308) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 139653681774656) (lf 1744981) (lf 1744981)) (node (lf 3178785) (lf 8191102041038283653128) (lf 3178785) (lf 3178785)))) (node (node (node (lf 872488965) (lf 3539301) (lf 828752500785184780) (lf 872488965)) (node (lf 123705863905425) (lf 7084252369413516525592) (lf 7453376411968333201450) (lf 123705863905425)) (node (lf 175926223028256) (lf 8264961099116549947444) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772459235) (lf 131957100593264) (lf 15772459235) (lf 15772459235))) (node (node (lf 7527046280383705464964) (lf 102265050595339) (lf 7674593213570546450452) (lf 7527046280383705464964)) (node (lf 1450149) (lf 8855355973274968883224) (lf 1450149) (lf 1450149)) (node (lf 40136939708425) (lf 1080992565509881908) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192090831) (lf 114359947362336) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46732801187861) (lf 1116991672695062580) (lf 7305658333195195957270) (lf 46732801187861)) (node (lf 62126769446957) (lf 119859250954268) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966989007) (lf 128658162794596) (lf 14966989007) (lf 14966989007)) (node (lf 3227907) (lf 6272568599774962565128) (lf 3227907) (lf 3227907))) (node (node (lf 8043492070650799079562) (lf 1008918475777507404) (lf 7010501426313609642016) (lf 8043492070650799079562)) (node (lf 9076653868811560468630) (lf 981883686356418604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826967) (lf 1053965471529566280) (lf 1826967) (lf 1826967)) (node (lf 3309867) (lf 8781442887394336833544) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 909828289194442764) (lf 11074183301)) (node (lf 11476983971) (lf 8264916047727113371672) (lf 936853188446388286) (lf 11476983971)) (node (lf 5033746499) (lf 7822284277342989189172) (lf 5033746499) (lf 5033746499)) (node (lf 15369789605) (lf 1080992568731107428) (lf 15369789605) (lf 15369789605))) (node (node (lf 1695883) (lf 1116978478555529244) (lf 891813891221798932) (lf 1695883)) (node (lf 129205167022243) (lf 8412724187497681911832) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027399305) (lf 1080983769551077430) (lf 14027399305) (lf 14027399305)) (node (lf 9372022478413690945710) (lf 104465416306736) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7822230220957885309060) (lf 116560715481099) (lf 999900282413105174) (lf 7822230220957885309060)) (node (lf 132504104607889) (lf 7527172387765978988572) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750363153) (lf 8855337980866691924032) (lf 53331750363153) (lf 53331750363153)) (node (lf 3326217) (lf 7453178234893030866952) (lf 3326217) (lf 3326217))) (node (node (lf 10805813403) (lf 139652204494855) (lf 909828290536620064) (lf 10805813403)) (node (lf 12819325107) (lf 128655344107564) (lf 12819325107) (lf 12819325107)) (node (lf 15101239497) (lf 1144030867275546700) (lf 15101239497) (lf 15101239497)) (node (lf 3424567) (lf 7674728314962298044424) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9739988966106397196292) (lf 131950455947275) (lf 8191029990041315360788) (lf 9739988966106397196292)) (node (lf 12148056227) (lf 9150395792063801491480) (lf 8191246189211708604484) (lf 12148056227)) (node (lf 55531042054213) (lf 1144024268595068980) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805189808295) (lf 12349145096) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288604689) (lf 1008900880973791243) (lf 8191264177221939052564) (lf 3288604689)) (node (lf 11879686315) (lf 7379472334386467536924) (lf 11879686315) (lf 11879686315)) (node (lf 8634058124478159274122) (lf 1008916280176803912) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1728691) (lf 5534653800828964536328) (lf 1728691) (lf 1728691))) (node (node (lf 13745439023113) (lf 17047175307) (lf 6051252716781923729434) (lf 13745439023113)) (node (lf 169328347742228) (lf 1144026466007744540) (lf 169328347742228) (lf 169328347742228)) (node (lf 132506252353681) (lf 1008926176184107072) (lf 132506252353681) (lf 132506252353681)) (node (lf 3211543) (lf 6272631650169745866760) (lf 3211543) (lf 3211543))) (node (node (lf 4228112407) (lf 1035951066443415563) (lf 7231916400593078714404) (lf 4228112407)) (node (lf 1581213) (lf 8265060173910305767468) (lf 1581213) (lf 1581213)) (node (lf 999919527894007962) (lf 1144050658485141580) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3342663) (lf 7305577262904345001996) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 6051207673089068548108) (lf 155653)) (node (lf 12819112095) (lf 139653010219104) (lf 7305766427282834440228) (lf 12819112095)) (node (lf 1564735) (lf 8265096202707324796972) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 1117012568583372884) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 10268778629) (lf 810731504870522904) (lf 7305604288900155785236) (lf 10268778629)) (node (lf 15369347237) (lf 900822190256619544) (lf 15369347237) (lf 15369347237)) (node (lf 125907571876035) (lf 1053954475070947380) (lf 125907571876035) (lf 125907571876035)) (node (lf 1974503) (lf 93467883945996) (lf 1974503) (lf 1974503))) (node (node (lf 11879456909) (lf 128654403534855) (lf 6272586621870053474326) (lf 11879456909)) (node (lf 11879686285) (lf 8412490002516081475612) (lf 11879686285) (lf 11879686285)) (node (lf 44535388872717) (lf 139651400024136) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130743) (lf 6272523563778688778248) (lf 16712130743) (lf 16712130743))) (node (node (lf 1261025489527668744) (lf 119859653435456) (lf 7305631313796454940698) (lf 1261025489527668744)) (node (lf 12416622757) (lf 9150539909450900865052) (lf 12416622757) (lf 12416622757)) (node (lf 8855446076609906933904) (lf 139652608032832) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3424537) (lf 7453223270889304653832) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204359) (lf 3342687) (lf 8781343810401557757964) (lf 1204359)) (node (lf 87046200935750735069642768) (lf 131957099724811) (lf 8781532975879558823974) (lf 87046200935750735069642768)) (node (lf 140200551833775) (lf 1144037462197927980) (lf 140200551833775) (lf 140200551833775)) (node (lf 193520556818512) (lf 1144050659022012500) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 80999653353768227677749252) (lf 1080947482513244184) (lf 828752501322055700) (lf 80999653353768227677749252)) (node (lf 12282355879) (lf 9150449835259330035736) (lf 12282355879) (lf 12282355879)) (node (lf 8412670170696942895236) (lf 139652607934516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 129207851638955) (lf 93468823470106) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12013723795) (lf 119858848129076) (lf 8191075027137100775446) (lf 12013723795)) (node (lf 16040468655) (lf 9150395794262824747036) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 123159933567072) (lf 5436465223) (lf 5436465223)) (node (lf 140204310257855) (lf 828743704423596040) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10404098780955983101962) (lf 119860190339144) (lf 909828290133966874) (lf 10404098780955983101962)) (node (lf 105015642841239) (lf 9150611967044938924060) (lf 105015642841239) (lf 105015642841239)) (node (lf 186922681532436) (lf 1144026468960534600) (lf 186922681532436) (lf 186922681532436)) (node (lf 3195173) (lf 7305676339897124077576) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3309935) (lf 6494019602851450667020) (lf 2483134469)) (node (lf 8265006124671624773784) (lf 8412417942723020161048) (lf 909828291610361904) (lf 8265006124671624773784)) (node (lf 12953575585) (lf 918836590645182516) (lf 12953575585) (lf 12953575585)) (node (lf 15504007331) (lf 139654621511800) (lf 15504007331) (lf 15504007331))) (node (node (lf 385055) (lf 954848891969896476) (lf 7231889370199221420052) (lf 385055)) (node (lf 1515657) (lf 8412670144302153367576) (lf 1515657) (lf 1515657)) (node (lf 13490512069) (lf 1144050656874528820) (lf 13490512069) (lf 13490512069)) (node (lf 140203773485287) (lf 130852890460196) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 117108525703317) (lf 139650057461812) (lf 7305676347593705472022) (lf 117108525703317)) (node (lf 11216124835161333678096) (lf 1116994972639232028) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040714439) (lf 131957100331120) (lf 16040714439) (lf 16040714439)) (node (lf 3318163) (lf 7453160220494521352200) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236565) (lf 1117004867103031372) (lf 828753601639006240) (lf 18143888236565)) (node (lf 106115288719513) (lf 9150395803058917769260) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108007568218308758) (lf 1080992566852059208) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3522861) (lf 936849886690279432) (lf 3522861) (lf 3522861)))) (node (node (node (lf 73735) (lf 3187075) (lf 7674728317161321299980) (lf 73735)) (node (lf 8338730055520019054755) (lf 1144008873553002520) (lf 1071964475802632260) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 8855301945472603127860) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 1144050660095754340) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695903) (lf 864785690750451723) (lf 7305766418486741418004) (lf 1695903)) (node (lf 8633913991695749628042) (lf 1053967667331629080) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 113813212455107) (lf 900825491073204288) (lf 113813212455107) (lf 113813212455107)) (node (lf 202317723467824) (lf 13154844740) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10256632912558071889926) (lf 125356808921188) (lf 7305793441184017317910) (lf 10256632912558071889926)) (node (lf 12148170899) (lf 1053952274437046300) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461298454544) (lf 8412634137495366893632) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3326221) (lf 6272613635771236352008) (lf 3326221) (lf 3326221))) (node (node (lf 10805813397) (lf 125358956118027) (lf 7453367399271520305184) (lf 10805813397)) (node (lf 105015911276715) (lf 7822284272944942678060) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101141145) (lf 8412724216084984234060) (lf 15101141145) (lf 15101141145)) (node (lf 3440961) (lf 8191246156226359771144) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 828744804203675660) (lf 155659)) (node (lf 14966579355) (lf 1080989263955099748) (lf 8191291207615796346916) (lf 14966579355)) (node (lf 1432179319744348190) (lf 9150539918246993887276) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 140202833862863) (lf 8855446078252865290324) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1138699) (lf 102264782127115) (lf 6125039689778361270292) (lf 1138699)) (node (lf 125905692565637) (lf 1026922979823222808) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747322053) (lf 981901279079596084) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175112393) (lf 87970862596116) (lf 16175112393) (lf 16175112393))) (node (node (lf 11879587985) (lf 1116987274648551468) (lf 7305604289999667413014) (lf 11879587985)) (node (lf 3288719403) (lf 1144008873821437980) (lf 3288719403) (lf 3288719403)) (node (lf 1495239061920055308) (lf 1026932877709574220) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023655) (lf 7231754255613330292744) (lf 2023655) (lf 2023655))) (node (node (lf 10805780631) (lf 1026926277485690944) (lf 7231871359099246788634) (lf 10805780631)) (node (lf 828761849185206420) (lf 128657491460124) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14295916739) (lf 9150593972437638709312) (lf 14295916739) (lf 14295916739)) (node (lf 3244315) (lf 6494001586253917896712) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335435) (lf 3490145) (lf 6493974566855176880140) (lf 1335435)) (node (lf 123708011454623) (lf 1117024657037197323) (lf 8781541983078813581350) (lf 123708011454623)) (node (lf 9371810785588751548574) (lf 1117021361992040492) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 193520556703776) (lf 1117015867520909408) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 112710479126669) (lf 1116976279800709144) (lf 8191093040436098662420) (lf 112710479126669)) (node (lf 12416508069) (lf 8265042148516679974936) (lf 12416508069) (lf 12416508069)) (node (lf 12027628456416746422278) (lf 9150593965840568942644) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 129207784521898) (lf 111061009776666) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7748434236364146507923) (lf 1026919680147488820) (lf 828752501456273430) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 981884784794320924) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 136354073100408) (lf 6375989323) (lf 6375989323)) (node (lf 140204243140798) (lf 7674512142180183867400) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 102814874558611) (lf 128656283328584) (lf 7305793443383040573466) (lf 102814874558611)) (node (lf 135802505322647) (lf 139653681479708) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295802005) (lf 9150539933640156676168) (lf 14295802005) (lf 14295802005)) (node (lf 3211559) (lf 828759097586614280) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 7453250294686092181516) (lf 4630814725)) (node (lf 1335331) (lf 1144000077459849240) (lf 7674728336952530599984) (lf 1335331)) (node (lf 12953526433) (lf 1026922981702271028) (lf 12953526433) (lf 12953526433)) (node (lf 1876069) (lf 1080992568462671968) (lf 1876069) (lf 1876069))) (node (node (lf 1187979) (lf 1026906483658555399) (lf 7231916391796985692180) (lf 1187979)) (node (lf 10994466657705893576714) (lf 1144030863785885720) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13490512009) (lf 981890284097372214) (lf 13490512009) (lf 13490512009)) (node (lf 140203773452495) (lf 130853024677926) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117110136348821) (lf 105565599039499) (lf 7305703369191469744150) (lf 117110136348821)) (node (lf 132504104607919) (lf 981890282352541724) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750412361) (lf 139654084378736) (lf 53331750412361) (lf 53331750412361)) (node (lf 3482023) (lf 5903651732698609958920) (lf 3482023) (lf 3482023))) (node (node (lf 10477894764999764770828) (lf 1026937272333533268) (lf 7305676353091263610912) (lf 10477894764999764770828)) (node (lf 106115288703129) (lf 8412535047308448284716) (lf 106115288703129) (lf 106115288703129)) (node (lf 1745049) (lf 1144046260170129480) (lf 1745049) (lf 1745049)) (node (lf 3309873) (lf 7305766411889671651336) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122439) (lf 83571943604235) (lf 6124994653782087483412) (lf 1122439)) (node (lf 29140078338053) (lf 7527082313574408159256) (lf 1071965575314260038) (lf 29140078338053)) (node (lf 15235375299) (lf 7822320306140008218676) (lf 15235375299) (lf 15235375299)) (node (lf 16040911075) (lf 1144050660901060720) (lf 16040911075) (lf 16040911075))) (node (node (lf 1140957193) (lf 954857688062918700) (lf 7674728321559367811092) (lf 1140957193)) (node (lf 24741897609229) (lf 1080992563630833688) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206375243971) (lf 1026926280639807552) (lf 129206375243971) (lf 129206375243971)) (node (lf 16174948529) (lf 15973417070) (lf 16174948529) (lf 16174948529))) (node (node (lf 12282175639) (lf 15704997899) (lf 8781532967083465801750) (lf 12282175639)) (node (lf 12550824099) (lf 7822338307344378200092) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353743) (lf 8265096213702441074752) (lf 132506252353743) (lf 132506252353743)) (node (lf 3260687) (lf 7231844327605877866504) (lf 3260687) (lf 3260687))) (node (node (lf 2214846491) (lf 136354072559627) (lf 7674737335355692335136) (lf 2214846491)) (node (lf 855786745484361882) (lf 8855301941074556616748) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066907) (lf 8855464088253328293964) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 8781587002582412951560) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3211601) (lf 7674521151578461880332) (lf 548883)) (node (lf 8191210140627843104918) (lf 1117018059967332363) (lf 882806693175001126) (lf 8191210140627843104918)) (node (lf 140200686117047) (lf 1035947772606201900) (lf 140200686117047) (lf 140200686117047)) (node (lf 14967070879) (lf 8855464092651374805076) (lf 14967070879) (lf 14967070879))) (node (node (lf 614411) (lf 954846692946640920) (lf 7305631310497920057364) (lf 614411)) (node (lf 56628540137507) (lf 139650460221464) (lf 56628540137507) (lf 56628540137507)) (node (lf 125907571875973) (lf 8855392017465150701620) (lf 125907571875973) (lf 125907571875973)) (node (lf 16712081609) (lf 114359142055956) (lf 16712081609) (lf 16712081609))) (node (node (lf 1543675923) (lf 102266661404683) (lf 6051252714582900473878) (lf 1543675923)) (node (lf 3154468903) (lf 7379508363183486566428) (lf 3154468903) (lf 3154468903)) (node (lf 114912724033677) (lf 139651668459596) (lf 114912724033677) (lf 114912724033677)) (node (lf 3080313) (lf 8190984947447971807240) (lf 3080313) (lf 3080313))) (node (node (lf 101715631349909) (lf 1116998268757737483) (lf 7305676349792728727578) (lf 101715631349909)) (node (lf 170428463505430) (lf 8412724189696705167388) (lf 170428463505430) (lf 170428463505430)) (node (lf 1728659) (lf 1144039662563393600) (lf 1728659) (lf 1728659)) (node (lf 3440925) (lf 7305658325498614562824) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597603) (lf 3424613) (lf 7453205258689818394636) (lf 1597603)) (node (lf 123705863938193) (lf 6346382606463792283672) (lf 936849888971980842) (lf 123705863938193)) (node (lf 1581121) (lf 1144050656337657900) (lf 1581121) (lf 1581121)) (node (lf 15101206689) (lf 1117018066544164964) (lf 15101206689) (lf 15101206689))) (node (node (lf 112711552966797) (lf 810733703893778460) (lf 7231871355800711905300) (lf 112711552966797)) (node (lf 1515687) (lf 981896879153971224) (lf 1515687) (lf 1515687)) (node (lf 8486430125394151096454) (lf 8855464075059188760628) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503521126143398363182) (lf 12349341728) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 29139004497941) (lf 128654941184052) (lf 8191093041535610290198) (lf 29139004497941)) (node (lf 1450033) (lf 900822190525055004) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 1117015865373425760) (lf 7449862223) (lf 7449862223)) (node (lf 3187075) (lf 5903633718300100444168) (lf 3187075) (lf 3187075))) (node (node (lf 120409073901723) (lf 139651399606344) (lf 6272631663363885400096) (lf 120409073901723)) (node (lf 9076653869361651925142) (lf 837768498280562732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728663) (lf 1080983770759037000) (lf 1728663) (lf 1728663)) (node (lf 3326247) (lf 7453277314084833198088) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 7305703363693911605260) (lf 10000375941)) (node (lf 11476967587) (lf 7527046284777389129752) (lf 8191246178216592326704) (lf 11476967587)) (node (lf 1597507) (lf 139650460450868) (lf 1597507) (lf 1597507)) (node (lf 195719848296484) (lf 1144046261780742240) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1695889) (lf 128653329661963) (lf 8781442893991406600212) (lf 1695889)) (node (lf 129205167038635) (lf 1080983767537811480) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490495625) (lf 8486457137089800208438) (lf 13490495625) (lf 13490495625)) (node (lf 8855513644349823500462) (lf 114360618450986) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7822230220957885309074) (lf 109963646165064) (lf 891813891356016662) (lf 7822230220957885309074)) (node (lf 12953460881) (lf 8855301932278463594524) (lf 12953460881) (lf 12953460881)) (node (lf 62127843418185) (lf 981894682815037504) (lf 62127843418185) (lf 62127843418185)) (node (lf 3227913) (lf 828747002958528520) (lf 3227913) (lf 3227913))) (node (node (lf 1279039888305586188) (lf 1080980466318344203) (lf 7674638256163890004000) (lf 1279039888305586188)) (node (lf 16711688377) (lf 119859251085356) (lf 16711688377) (lf 16711688377)) (node (lf 2040009) (lf 1053958874728136780) (lf 2040009) (lf 2040009)) (node (lf 3506485) (lf 8781505937789120135176) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122313) (lf 116557292929035) (lf 7305586274501646270484) (lf 1122313)) (node (lf 10773348923200854310916) (lf 8412526029114077249560) (lf 7674737351848366751806) (lf 10773348923200854310916)) (node (lf 55531042021443) (lf 1053952276047659060) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143526599) (lf 90169080578056) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 2214731785) (lf 119858310512651) (lf 7674737328758622568468) (lf 2214731785)) (node (lf 1351106279510458380) (lf 6641602571436743295004) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8043708269824413548682) (lf 918844287629230152) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023603) (lf 114362497499206) (lf 2023603) (lf 2023603))) (node (node (lf 6715326495144419672198) (lf 136351925231736) (lf 7674755344256643710998) (lf 6715326495144419672198)) (node (lf 20669964324) (lf 1053954473460334620) (lf 20669964324) (lf 20669964324)) (node (lf 123709085556881) (lf 8855392024062220468288) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195157) (lf 8191075019440519381000) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 1026943869403299936) (lf 7231871364596804927524) (lf 2080595991)) (node (lf 1532061) (lf 1144024268058198060) (lf 1532061) (lf 1532061)) (node (lf 122060489244826) (lf 139653681872972) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227975) (lf 6493920523659648335884) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 6272586616372495335436) (lf 1138821)) (node (lf 53328528777241) (lf 1080990361923141643) (lf 7305766428382346068006) (lf 53328528777241)) (node (lf 105015911309471) (lf 139652607868972) (lf 105015911309471) (lf 105015911309471)) (node (lf 17114587295) (lf 1117021364676395092) (lf 17114587295) (lf 17114587295))) (node (node (lf 1663115) (lf 1008889885857349643) (lf 8781370836397368541204) (lf 1663115)) (node (lf 10847144912193109417990) (lf 8265006119719660945432) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377182341) (lf 1026940573888315444) (lf 125908377182341) (lf 125908377182341)) (node (lf 1117024664420122824) (lf 108861718052886) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 10403094675) (lf 918833289090400308) (lf 7010483406417541988374) (lf 10403094675)) (node (lf 7449468967) (lf 8264952078723155656732) (lf 7449468967) (lf 7449468967)) (node (lf 112713499443340) (lf 128657089052756) (lf 112713499443340) (lf 112713499443340)) (node (lf 2040055) (lf 5903624711100845686792) (lf 2040055) (lf 2040055))) (node (node (lf 10805780617) (lf 954873081225707592) (lf 7231916395095520575514) (lf 10805780617)) (node (lf 105015777091735) (lf 1144037461124186140) (lf 105015777091735) (lf 105015777091735)) (node (lf 22817710148) (lf 1144050657679835200) (lf 22817710148) (lf 22817710148)) (node (lf 3211553) (lf 8781397851398063046664) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409359877) (lf 3359079) (lf 828753600296828940) (lf 1409359877)) (node (lf 123708011454617) (lf 7379400274593406222360) (lf 7674737340853250474026) (lf 123708011454617)) (node (lf 1441187619047604256) (lf 8412535051706494795828) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789635) (lf 136355147104376) (lf 15369789635) (lf 15369789635))) (node (node (lf 7527046286980976582794) (lf 864776894657298443) (lf 8191102047635353419796) (lf 7527046286980976582794)) (node (lf 1515685) (lf 9150503878454858579992) (lf 1515685) (lf 1515685)) (node (lf 44535120453641) (lf 1117021362528911412) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192090799) (lf 12349374500) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 83418980732527781374738436) (lf 1116991671687872523) (lf 7674593214670058078230) (lf 83418980732527781374738436)) (node (lf 62125695672337) (lf 1008908581582143516) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040730831) (lf 1080989267377651812) (lf 16040730831) (lf 16040730831)) (node (lf 3252619) (lf 6493929528659879837704) (lf 3252619) (lf 3252619))) (node (node (lf 8043618172539944263818) (lf 1026932874287022156) (lf 7231862355198526914592) (lf 8043618172539944263818)) (node (lf 12416639157) (lf 8264952087519248678956) (lf 12416639157) (lf 12416639157)) (node (lf 2023623) (lf 9150593976835685220424) (lf 2023623) (lf 2023623)) (node (lf 3391789) (lf 855785093397463048) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 936849886958714892) (lf 13221666949)) (node (lf 12013854883) (lf 8412490000317058220056) (lf 891820490707484740) (lf 12013854883)) (node (lf 13356277955) (lf 981890283963154484) (lf 13356277955) (lf 13356277955)) (node (lf 125909316706469) (lf 1117021365750136932) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1302663) (lf 1116978477548142603) (lf 909828289731313684) (lf 1302663)) (node (lf 6862972516324592599178) (lf 1053965468308340760) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1646729) (lf 1117012566570106934) (lf 1646729) (lf 1646729)) (node (lf 1974385) (lf 108863462883376) (lf 1974385) (lf 1974385))) (node (node (lf 30238247673875) (lf 14631256071) (lf 1071957876451164182) (lf 30238247673875)) (node (lf 8855301943827497320592) (lf 7822320292945868685340) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62127843385361) (lf 9150485886046581620800) (lf 62127843385361) (lf 62127843385361)) (node (lf 3178765) (lf 7674539163777948139528) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 139652204912724) (lf 936849888300892192) (lf 86322065875085)) (node (lf 12819325099) (lf 1080966176693944364) (lf 12819325099) (lf 12819325099)) (node (lf 16711950549) (lf 1026940575498928204) (lf 16711950549) (lf 16711950549)) (node (lf 3162431) (lf 8191237149027105013768) (lf 3162431) (lf 3162431)))) (node (node (node (lf 79791760533807327459983364) (lf 702645113813434392) (lf 8781325800401094754324) (lf 79791760533807327459983364)) (node (lf 15369281699) (lf 1144013271599579160) (lf 8191291225207982391364) (lf 15369281699)) (node (lf 55531042086981) (lf 7822338320538517733428) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 108860778528776) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436088337) (lf 1026915282100977708) (lf 8781559987581718446100) (lf 5436088337)) (node (lf 97318390292621) (lf 7527046286976412385308) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 1026930678686318664) (lf 1679437) (lf 1679437)) (node (lf 135255098540210) (lf 5682227753418909384712) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 18143619768329) (lf 900825487650652224) (lf 6125039693076896153626) (lf 18143619768329)) (node (lf 12416622771) (lf 981901277468983324) (lf 12416622771) (lf 12416622771)) (node (lf 8855446076609906966728) (lf 1026940574693621824) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3227927) (lf 6493992579054663139336) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 1080987064931844192) (lf 7305703376888051138596) (lf 6375596055)) (node (lf 1482925) (lf 8412634126500250615852) (lf 1482925) (lf 1482925)) (node (lf 1826911) (lf 1008926177526284372) (lf 1826911) (lf 1826911)) (node (lf 3457353) (lf 7453151215494289850380) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 286725) (lf 3260747) (lf 6124994649384040972300) (lf 286725)) (node (lf 14966595743) (lf 1035953265466703883) (lf 7674728330355460833316) (lf 14966595743)) (node (lf 35738356211759) (lf 8412670155297269645356) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202833862875) (lf 139652608196692) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 10268844169) (lf 810731505138958360) (lf 7674539170375017906196) (lf 10268844169)) (node (lf 12148056197) (lf 918836588766134296) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289283) (lf 8855355988668131672116) (lf 117111747289283) (lf 117111747289283)) (node (lf 2040039) (lf 96766418878476) (lf 2040039) (lf 2040039))) (node (node (lf 14026940557) (lf 128654404280364) (lf 828747003898052630) (lf 14026940557)) (node (lf 11611185293) (lf 1053936881274028060) (lf 11611185293) (lf 11611185293)) (node (lf 1495239061920104516) (lf 954875283671515212) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 17114783975) (lf 6493884492663606050824) (lf 17114783975) (lf 17114783975))) (node (node (lf 84122774184073) (lf 1008911878707740736) (lf 7674566195271317061658) (lf 84122774184073)) (node (lf 12416622741) (lf 1144030864054321180) (lf 12416622741) (lf 12416622741)) (node (lf 8855446076609772716176) (lf 8412724209487914467392) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3490073) (lf 7674584199774221926408) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335431) (lf 3408225) (lf 6051252709085342334988) (lf 1335431)) (node (lf 87046201075363972919787536) (lf 136355146301451) (lf 7453376409769309945894) (lf 87046201075363972919787536)) (node (lf 140200551833759) (lf 1053967668673806380) (lf 140200551833759) (lf 140200551833759)) (node (lf 193520556818464) (lf 1026943874973335648) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 81000833945388945089052676) (lf 1080947480969019403) (lf 7231862348601457147924) (lf 81000833945388945089052676)) (node (lf 15503646887) (lf 1144019868669444120) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172896167501956) (lf 8412724202890844700724) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130857656139978) (lf 96767358402586) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 14161207443) (lf 119858847449099) (lf 6125057705276382412822) (lf 14161207443)) (node (lf 11745452199) (lf 1144013271868014620) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 125358956822628) (lf 6376005711) (lf 6376005711)) (node (lf 140203773386943) (lf 7231790284410349322248) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10404098780955983101962) (lf 1008916276754251848) (lf 936849887898239002) (lf 10404098780955983101962)) (node (lf 100617327796375) (lf 1144039660147474460) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916741) (lf 8265096218100487585864) (lf 14295916741) (lf 14295916741)) (node (lf 3227941) (lf 7453250292487068925960) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3342703) (lf 828755799320117260) (lf 4630618117)) (node (lf 8265006124671624773776) (lf 1053928084912439320) (lf 936849889374634032) (lf 8265006124671624773776)) (node (lf 106115691389089) (lf 954865387664212020) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772442819) (lf 8855464099248444571744) (lf 15772442819) (lf 15772442819))) (node (node (lf 647199) (lf 119857236639755) (lf 7305676346494193844244) (lf 647199)) (node (lf 828759099600830600) (lf 1053958871238475800) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13490512069) (lf 900822192269885494) (lf 13490512069) (lf 13490512069)) (node (lf 131407411994799) (lf 96768163708966) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 99516071190661) (lf 900819990092513334) (lf 7453250300183650320406) (lf 99516071190661)) (node (lf 11879702701) (lf 139650460254236) (lf 11879702701) (lf 11879702701)) (node (lf 16040845519) (lf 136355146842232) (lf 16040845519) (lf 16040845519)) (node (lf 3326211) (lf 7674521149379438624776) (lf 3326211) (lf 3326211))) (node (node (lf 18143888236557) (lf 119860995612756) (lf 7231871362397781671968) (lf 18143888236557)) (node (lf 12416639129) (lf 1144013272941756460) (lf 12416639129) (lf 12416639129)) (node (lf 1843413) (lf 1117021363871088712) (lf 1843413) (lf 1843413)) (node (lf 3178801) (lf 999900281473581064) (lf 3178801) (lf 3178801)))) (node (node (node (lf 188423) (lf 3219847) (lf 7674737324360576057356) (lf 188423)) (node (lf 1351717) (lf 837768496938385432) (lf 909835988728627270) (lf 1351717)) (node (lf 14161600707) (lf 9150449850652492824628) (lf 14161600707) (lf 14161600707)) (node (lf 196819964190790) (lf 1117024664687673456) (lf 196819964190790) (lf 196819964190790))) (node (node (lf 1695919) (lf 900814492534374444) (lf 7674701299961603538964) (lf 1695919)) (node (lf 1417261) (lf 8855464059666025971736) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 918839889582719040) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194321) (lf 13289062470) (lf 16175194321) (lf 16175194321))) (node (node (lf 10256632915856673923078) (lf 125356808634379) (lf 7453367393773962166294) (lf 10256632915856673923078)) (node (lf 12550856883) (lf 8855337961075482624028) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573325) (lf 1053954475876253760) (lf 123709085573325) (lf 123709085573325)) (node (lf 3162383) (lf 6493974564656153624584) (lf 3162383) (lf 3162383))) (node (node (lf 10805813389) (lf 126458467762187) (lf 7674728328156437577760) (lf 10805813389)) (node (lf 105015911276699) (lf 981890283426283564) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711950489) (lf 1053965471798001740) (lf 16711950489) (lf 16711950489)) (node (lf 3473729) (lf 7674755336560062316552) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286731) (lf 3457357) (lf 7231799293808627335180) (lf 286731)) (node (lf 12819095703) (lf 1080989262411497483) (lf 828755801064947750) (lf 12819095703)) (node (lf 140200686117051) (lf 1144030865128063020) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202833862815) (lf 9150593983432754987092) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 106507) (lf 864774700399067160) (lf 6493974571253223391252) (lf 106507)) (node (lf 8412526040113556504708) (lf 128655343943704) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 8265096207105371308084) (lf 125907840344261) (lf 125907840344261)) (node (lf 1974501) (lf 96766955749396) (lf 1974501) (lf 1974501))) (node (node (lf 14027071633) (lf 1116987273641295883) (lf 7453178242589612261398) (lf 14027071633)) (node (lf 3288719399) (lf 6715425576528734748700) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082885) (lf 128656552181836) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781943) (lf 7305541231908302716936) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893321) (lf 1035933474257109003) (lf 7305658335394219212826) (lf 10268893321)) (node (lf 1499191) (lf 1080983767806246940) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 1144037463540105280) (lf 14295916691) (lf 14295916691)) (node (lf 3277083) (lf 828753600028393480) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597579) (lf 3514795) (lf 828750301761896460) (lf 1597579)) (node (lf 106113677893785) (lf 139654083772427) (lf 828759099868315690) (lf 106113677893785)) (node (lf 9371810785588751483038) (lf 139653681610796) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101321425) (lf 1035953273251348580) (lf 15101321425) (lf 15101321425))) (node (node (lf 112711552868493) (lf 139648178380824) (lf 6272640663966070390804) (lf 112711552868493)) (node (lf 1368229) (lf 1053952274168610840) (lf 1368229) (lf 1368229)) (node (lf 98531217785703672605851654) (lf 1144037462734798900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071985919098699946) (lf 130852219371546) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1220629) (lf 1026919677798285323) (lf 7231862349700968775702) (lf 1220629)) (node (lf 16040452263) (lf 8412535038512355262492) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 17047437498) (lf 7449731147) (lf 7449731147)) (node (lf 140203706269886) (lf 8191020976244990836744) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 120407060603027) (lf 1080973870792310856) (lf 7453376403172240179226) (lf 120407060603027)) (node (lf 135801968320663) (lf 9150666010240467468316) (lf 135801968320663) (lf 135801968320663)) (node (lf 117112082825364) (lf 1144030867007111240) (lf 117112082825364) (lf 117112082825364)) (node (lf 3227943) (lf 7010555456314998652936) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 7674611223571009454092) (lf 9463472261)) (node (lf 2617548835) (lf 6641602569237720039448) (lf 8191237171017337569328) (lf 2617548835)) (node (lf 12953460897) (lf 128655344173108) (lf 12953460897) (lf 12953460897)) (node (lf 23891583044) (lf 1117021365481701472) (lf 23891583044) (lf 23891583044))) (node (node (lf 1187975) (lf 1026906486007955484) (lf 7305703368091958116372) (lf 1187975)) (node (lf 1342097980609806346) (lf 1008926173499752472) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 114912455598217) (lf 8412580088802280210486) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773452463) (lf 96768432144426) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136283269) (lf 109963645616135) (lf 7674638250666331865110) (lf 117110136283269)) (node (lf 12953460909) (lf 8265006121918684200988) (lf 12953460909) (lf 12953460909)) (node (lf 62127843434569) (lf 139654621249656) (lf 62127843434569) (lf 62127843434569)) (node (lf 3514795) (lf 6125012661583527231496) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888305635348) (lf 1026937269984591883) (lf 7453250305681208459296) (lf 1279039888305635348)) (node (lf 12416622745) (lf 900822191598796844) (lf 12416622745) (lf 12416622745)) (node (lf 1843401) (lf 1144050658216706120) (lf 1843401) (lf 1843401)) (node (lf 3391797) (lf 7453340364479616499720) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1237127) (lf 100064618266635) (lf 6493929535256949604372) (lf 1237127)) (node (lf 55528894341157) (lf 7822230218754297856024) (lf 936859785516154954) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 981894682009731124) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577847527) (lf 76974940848136) (lf 16577847527) (lf 16577847527))) (node (node (lf 2214731789) (lf 954857684640038923) (lf 8191237155624174780436) (lf 2214731789)) (node (lf 26941055082509) (lf 1117021360649863192) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314784459) (lf 128655746875456) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507124760752) (lf 111063425695806) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 100615985488019) (lf 15704998027) (lf 7453376400973216923670) (lf 100615985488019)) (node (lf 12550824083) (lf 981896879422406684) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 8412670166292385923136) (lf 123709085556937) (lf 123709085556937)) (node (lf 3293455) (lf 7305631303900850290696) (lf 3293455) (lf 3293455))) (node (node (lf 2214846487) (lf 17047437319) (lf 8191246169420499304480) (lf 2214846487)) (node (lf 1581243) (lf 9150449846254446313516) (lf 1581243) (lf 1581243)) (node (lf 122610245001371) (lf 9150611993433217990732) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178821) (lf 5534689831825006821388) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548899) (lf 3244369) (lf 8191029985643268849676) (lf 548899)) (node (lf 1318945) (lf 139653278367751) (lf 891813892429758502) (lf 1318945)) (node (lf 140200686117039) (lf 128657491591212) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202699612367) (lf 9150611997831264501844) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1155211) (lf 119856969080856) (lf 7453205263087864905748) (lf 1155211)) (node (lf 56628540203047) (lf 7379562404179991855128) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377247941) (lf 9150539922645040398388) (lf 125908377247941) (lf 125908377247941)) (node (lf 2040049) (lf 90170020102166) (lf 2040049) (lf 2040049))) (node (node (lf 1812111379) (lf 864790088797028363) (lf 6125039690877872898070) (lf 1812111379)) (node (lf 4228243499) (lf 7527082315773431414812) (lf 4228243499) (lf 4228243499)) (node (lf 114362968260804) (lf 119860996030548) (lf 114362968260804) (lf 114362968260804)) (node (lf 3080313) (lf 8781280757807751200776) (lf 3080313) (lf 3080313))) (node (node (lf 10805780629) (lf 139650862735424) (lf 7453250302382673575962) (lf 10805780629)) (node (lf 170427993604118) (lf 1053965468576776220) (lf 170427993604118) (lf 170427993604118)) (node (lf 14698569923) (lf 1080992566315188288) (lf 14698569923) (lf 14698569923)) (node (lf 3473693) (lf 7453232278088559411208) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 7674566187574735667212) (lf 7158066364012550996100)) (node (lf 123708011454621) (lf 6641530511643681980440) (lf 7305766430581369323562) (lf 123708011454621)) (node (lf 35738356162593) (lf 7084369478396991160372) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709957996704) (lf 139653279334500) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 6346382602072256233604) (lf 810733698323546123) (lf 7305658332095684329492) (lf 6346382602072256233604)) (node (lf 1368201) (lf 8265060162915189489688) (lf 1368201) (lf 1368201)) (node (lf 1646665) (lf 9150611980239078457396) (lf 1646665) (lf 1646665)) (node (lf 13503521126143398363182) (lf 107762877497376) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 46731190542357) (lf 1080962874132037643) (lf 828753600967917590) (lf 46731190542357)) (node (lf 35737416622125) (lf 918836589034569756) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448523) (lf 139653010636896) (lf 14027448523) (lf 14027448523)) (node (lf 3195139) (lf 6051207670890045292552) (lf 3195139) (lf 3195139))) (node (node (lf 120409073868947) (lf 139651399639112) (lf 6493992592248802672672) (lf 120409073868947)) (node (lf 9076626847213796245654) (lf 7527082324569524437036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827015) (lf 1117012567778066504) (lf 1827015) (lf 1827015)) (node (lf 3162411) (lf 7674638242969750470664) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3375481) (lf 882806691430170636) (lf 11074117765)) (node (lf 12013838499) (lf 7822194189957278826520) (lf 891817192172601406) (lf 12013838499)) (node (lf 4765294659) (lf 7379562419573154644020) (lf 4765294659) (lf 4765294659)) (node (lf 195719848296484) (lf 1144050659827318880) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1302667) (lf 1080949681536499740) (lf 855785094202769428) (lf 1302667)) (node (lf 129204361715875) (lf 1117012564556840984) (lf 129204361715875) (lf 129204361715875)) (node (lf 1712329) (lf 1008926175513018422) (lf 1712329) (lf 1712329)) (node (lf 9372026984762365821102) (lf 130853293113386) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7822230218758660702340) (lf 112162669387852) (lf 909828289865531414) (lf 7822230218758660702340)) (node (lf 16174817457) (lf 9150449837458353291292) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192781) (lf 8265042170506912530496) (lf 62128917192781) (lf 62128917192781)) (node (lf 3260681) (lf 7231817306008113594376) (lf 3260681) (lf 3260681))) (node (node (lf 88521223397525) (lf 1117009264881107028) (lf 882806692772347936) (lf 88521223397525)) (node (lf 16711622809) (lf 1008908582655885356) (lf 16711622809) (lf 16711622809)) (node (lf 1646745) (lf 8855392030659290234956) (lf 1646745) (lf 1646745)) (node (lf 3522869) (lf 7305793433487435923464) (lf 3522869) (lf 3522869)))) (node (node (node (lf 40133852209157) (lf 123154362793995) (lf 7453160227091591118868) (lf 40133852209157)) (node (lf 10773348927598900822020) (lf 1053941279052169240) (lf 7453376426261984362564) (lf 10773348927598900822020)) (node (lf 46734412161093) (lf 8855337974269622157364) (lf 46734412161093) (lf 46734412161093)) (node (lf 127008828350631) (lf 93467615510536) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473609) (lf 119858311290924) (lf 8191246162823429537812) (lf 3288473609)) (node (lf 1351104630041640972) (lf 837764099160244252) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8634004080183119200394) (lf 954873084648259656) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1859795) (lf 130855843250256) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 17047175175) (lf 8191264178321450680342) (lf 1253401)) (node (lf 20669964308) (lf 8855355975473992138780) (lf 20669964308) (lf 20669964308)) (node (lf 132505178579089) (lf 9150539929242110165056) (lf 132505178579089) (lf 132505178579089)) (node (lf 3293461) (lf 8781370829800298774536) (lf 3293461) (lf 3293461))) (node (node (lf 4228112411) (lf 1026943867054456843) (lf 7305658340891777351716) (lf 4228112411)) (node (lf 1581237) (lf 7822338316140471222316) (lf 1581237) (lf 1581237)) (node (lf 122060489179290) (lf 9150666036628746534988) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260743) (lf 828743704692031500) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 828747003226963980) (lf 1204357)) (node (lf 53330676293661) (lf 1117019160485757030) (lf 7305793449980110340134) (lf 53330676293661)) (node (lf 140200551866551) (lf 1053965469650518060) (lf 140200551866551) (lf 140200551866551)) (node (lf 9371954918371161129118) (lf 139653681938516) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1155085) (lf 1026904286984699928) (lf 6125057704176870785044) (lf 1155085)) (node (lf 11745419427) (lf 8412580072309605793816) (lf 11745419427) (lf 11745419427)) (node (lf 8412670172896167502018) (lf 128657491656756) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407411962059) (lf 114359276273686) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12013707411) (lf 918833285130780683) (lf 7231844335302459260950) (lf 12013707411)) (node (lf 7449600047) (lf 8412526031313100505116) (lf 7449600047) (lf 7449600047)) (node (lf 114362968211596) (lf 1080980471284629588) (lf 114362968211596) (lf 114362968211596)) (node (lf 2039993) (lf 6051198663690790535176) (lf 2039993) (lf 2039993))) (node (node (lf 12416458905) (lf 119860189790215) (lf 7305703371390492999706) (lf 12416458905)) (node (lf 135802505339063) (lf 8486529180390187106332) (lf 135802505339063) (lf 135802505339063)) (node (lf 22817710100) (lf 7822338331533634011208) (lf 22817710100) (lf 22817710100)) (node (lf 3244321) (lf 6494019600652427411464) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483101701) (lf 3457383) (lf 7231871351402665394188) (lf 2483101701)) (node (lf 123708011454609) (lf 7822122132363240767512) (lf 7674755355251759988778) (lf 123708011454609)) (node (lf 175926222913568) (lf 8855256909476329340980) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789603) (lf 17047568602) (lf 15369789603) (lf 15369789603))) (node (node (lf 7527046286980775231620) (lf 900805696441352220) (lf 8781397857995132813332) (lf 7527046286980775231620)) (node (lf 1351817) (lf 1144026465739309080) (lf 1351817) (lf 1351817)) (node (lf 44535120437257) (lf 139653681676340) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203907735783) (lf 104464611000356) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516071190675) (lf 1116991672963498036) (lf 8191102048734865047574) (lf 99516071190675)) (node (lf 11215908654132681342992) (lf 1026922980091658268) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13893198023) (lf 1117018064396681316) (lf 13893198023) (lf 13893198023)) (node (lf 3260675) (lf 828744803935240200) (lf 3260675) (lf 3260675))) (node (node (lf 8043618171440365453450) (lf 1026932871938015243) (lf 7305649331493499338784) (lf 8043618171440365453450)) (node (lf 101717107974297) (lf 8412526040109193527340) (lf 101717107974297) (lf 101717107974297)) (node (lf 1630359) (lf 1144037464076976200) (lf 1630359) (lf 1630359)) (node (lf 3440941) (lf 882806691161735176) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221798021) (lf 3473785) (lf 999900281742016524) (lf 13221798021)) (node (lf 15235080355) (lf 1053936881005592600) (lf 909834889216999492) (lf 15235080355)) (node (lf 13624713411) (lf 8265006135112823734324) (lf 13624713411) (lf 13624713411)) (node (lf 15369543845) (lf 139653682069604) (lf 15369543845) (lf 15369543845))) (node (node (lf 1433735) (lf 810742494416699403) (lf 936849887495585812) (lf 1433735)) (node (lf 8633859947400709554314) (lf 8855446045267516456984) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 8412724203990356328502) (lf 1663051) (lf 1663051)) (node (lf 62129856716849) (lf 111062486171696) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 30238650343447) (lf 14631256075) (lf 7231979443291280621590) (lf 30238650343447)) (node (lf 12282405043) (lf 981894680399118364) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192721) (lf 1144024269400375360) (lf 62128917192721) (lf 62128917192721)) (node (lf 3195149) (lf 8191047997842755108872) (lf 3195149) (lf 3195149))) (node (node (lf 10537361557) (lf 123159932829703) (lf 999900283084193824) (lf 10537361557)) (node (lf 12819325083) (lf 1116994973712973868) (lf 12819325083) (lf 12819325083)) (node (lf 15101239449) (lf 128657491853388) (lf 15101239449) (lf 15101239449)) (node (lf 3309887) (lf 8781532959386884407304) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9740205138888510980100) (lf 774702707851493400) (lf 6125012668180596998164) (lf 9740205138888510980100)) (node (lf 125905692565667) (lf 7084369463003828371480) (lf 8191291226307494019142) (lf 125905692565667)) (node (lf 55530505150469) (lf 981896881033019444) (lf 55530505150469) (lf 55530505150469)) (node (lf 16175128805) (lf 111059801817096) (lf 16175128805) (lf 16175128805))) (node (node (lf 5436219409) (lf 1026915279751708683) (lf 8191291198819703324692) (lf 5436219409)) (node (lf 11611234469) (lf 7822194192156302082076) (lf 11611234469) (lf 11611234469)) (node (lf 44535388921925) (lf 128656283746376) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114800375) (lf 5903588682303826657288) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143619751945) (lf 954868679756480519) (lf 6272613645666841002010) (lf 18143619751945)) (node (lf 101716973740181) (lf 8412670146501176623132) (lf 101716973740181) (lf 101716973740181)) (node (lf 8265082710607389065360) (lf 128657491755072) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3277079) (lf 828752500516749320) (lf 3277079) (lf 3277079))) (node (node (lf 6375858207) (lf 1080987063388209163) (lf 882806693040783396) (lf 6375858207)) (node (lf 1482909) (lf 9150503889449974857772) (lf 1482909) (lf 1482909)) (node (lf 1576312652513787934) (lf 1026940576035799124) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3490121) (lf 7674512144379207122956) (lf 3490121) (lf 3490121)))))))
set_option maxRecDepth 524288 in
private def p38030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e8642187a08e6f219c39b474790ce1e9200cc74700311d0e3a180188e7f1cfc00c473b8e76006239bc73700311cce3998018a69703d4032934a900701a440153058232019c98241a583da0692960c09b25814af604d92bca57f026c95f52b580b64ad217fc09b05fd13d604e84f4817f025c05f40bb812e02ea27bc09d09ed0aa603882a885cb026c17242dd81360b7216fc09b05bd0b8604d82e0a51b026c94642e381360b8a25ac073096905d60378174811701b404540b9812e02e205bc097016d02f604b80bc837702640dd41b9813206e20dfc099037d4a76029929ca50b01c4942534ba69601ea0d2c091022e07140d2531f8c8e00da3e0c84f0f81204e07b931e8f6f025c05b83f904811e6e3db82ce8ecf4dec29386230ece21943cd8813044e0cec2b15381840e18c4121537f8c3e4d6e2c885f8a4331ae439747df90461f7a8abd2190722455a405c7e110151e264328788a5db0c3c07892ed05d64d6a99dc08f01e20bbc02280a48f67006499d87b2a6fb04540bc8160a5cf080c074528f81364a3a267c053099d032e06586df25cd0a6e034829aa6f703fc29380ca8edb1db4065537982224dde29d80e8a6eb4c2c0545373869203a29b8c34b01d14dbe3f8875090a7214c3f687eb087d4db608c81f50e794dae36e858090070c5497647f590ce200a27cc09d09f11dae06587670ed6219442a87510fea4dac2564433875210ca27dc09d09f54d9e0fb809126cd4dae004807ea6d30e4497c536782320e4439e531d81961dac42a87f526394d9601d80a88ee31dc4065536381961d9c432875100fd4d86032817d02c54d7e1c7873ca6bb1d9c06552e7a5ce0d12978d2f105354d6e05287638ec61eca9acc065007e01ea9abc17d01ea0c3c97c5319886e0d1297cc0652632208c3d982990026001c97c531980ca1d643c09318a6ab01940be8166a6a7070c112478da6221e3239cc01901961ce439b47bb90461eea9a8c20f07654d3e07385848ff71f843fd530ba616032a3b4c76901954d369a0843ea6974cc411153498eaa1d829a3c323085d0b2e04982caa68b4c443cf53438f761d8e4118762a683216c3f247458e8a206299fd33d14ee324c09b8b20a67b4cf409a813917014cf6563813b148d4cee41187428e9f1d3c40e52af8b0e189a42dc85d10b51dbe3b780ca903721a440d47b78f6e4abc19f53398ae61bba99bc20b08654b8e08192e2a66b14f4074474982021d22999c8650f6d1ebe42a87aea6631e7c3aac8550ea94c7e034931e8e7b019c39e532f8f8e0d12996c10f0c6a0922995c0e508654c4e1ba877da5b21c5a39ec0cb0ed61cf43be81688f731ee49898342832701440c9531f807a01ea3afc8670ebd4ba69748342859b024c0348253263e0b343d6932990ce1ee2993c069263d4c960f681c70196029c985c76710ca1d723d5c0f105de0d0a3a4c097009e02da3a2c0cb0e921dc239ac7ab0f661cd43a287510ff24c2a991c76b01954c2e985807ea64321543fa531f84a60a6a98ec6652637116c258531980f600140b05317814a0cfc98ac75f2627219c3e4530fa61e032a986d30d01954c4642a877ca61f1df442a876aa61b1db495581608f9b1d143e6530b801212ba971c09703c64b8a3bcc8650ef14bee03392faa613019c01f80f502fa4c1e03d92e581964b943a8478f90861e3a97ad2f50f554c160fa8160a6070cb41db480790ca1eaa3c5c8670f151fc643287f08e83069c065878b0e73219c3b4400b834e1e2c3c787390e821da440380cb00161382980c78f1086201a97fc79b04494bf607d822301964b943cd41bd813206f297dc1190f63032c3b5873d0efa058a3bfc77f10861ec297cc16100f64bde3bc92f590ca1d423bac8670ee94bbe04d92eea54b027495252f38e8a1eca978c7b301961d143b752ef86520b82976c25305314bae19f92e981964b9e3e392e590ca1d9a971c055016d2136068874d81a610ca216c74d1099070604c81c0885710b4071842aa5c3039421746bf8d7e1caa12fc25d04be1bf23a7c74f10c14b7e10e8626a5bb05b41db52db815a147a96cc8590f9f21a43e7474b90b61d2c3f28438a5af0cd421c52d5905a1d3c3f4843aa5a7088421d47d990d61f62968c81b10d2209a967c21f08751f463e8843b0e961f92966c5770ddd4b2e37f872a8f0f1d3c3c352c9a5861bf2963c795258b21743e8434d86b60d3407452c3806200cc32552c184c60cac16f52bf86520b7295ec32705bd1fbe24b85168907120c00c87ef10ca1cca95dc4ef0a2d4ae638a86250b0f216c42e88288afb15f406a8586a56f007c01984a085ff095417f82dca56b0e0c08f8150a5670fe41f78bd0a563046c0a852af90ca1f1a3eec8650fb94ab606a80e50485064e03681090326022a955c8430efd4aa606d80e1006d4a9e12b82590df94a962a084faa5471c7c0cf85e8a543151c074529f8212080c0c58242a53b0424036819d09a6022a94dc1970bd14a662b185ff1026208643288208497033c06e8246848b092c0688244a52f14ec2c2529581c6091a949c10d06b94a4604e845f2521133e036810b099e022a948c50f0a6e13d2947c32b05c14a3612d82dca5171c5c3288859106721a4419456b8ad615e407452898b1a163c01b528786761b92942c25b064e0aa2941c33b05e54a062aa85591bd1) (ReplayFast.packedGroup 6 0x1d4aa41c03d00f51ec603387b0a903094c165547f80be00da9abc42908560cc49ab547d8c1610aaa3dc6430e1e1bf2a3cc45908ae4942a3bd315068551d636f8344894f14fc2535473a0f616dc83a530f83de4c3c0b3547184160fa41948428a8df0fa495f5435a86a1892a36c5c70b9e1282a35d2c50fc951a631b85e50b01519e10b8626a8cb20cc328415b823a06e20aac15b003e0552a31c1070b05129e23284b4893f127c01184a6a8c3041c05d545f80b2144c22f84a0a8bb1f5c1ba545b89de4fd2a2cc8330c9d515e23e850aa8ab162c2d75453892e16baa28c80d104d513e0b6944d8e221712a25c711076951261af838ca88f125c3304a238e2205b41da48d391a6288aa22c5fd0be9510e31d86a6a88313bc2f9543f904e1892a1ec62d0b0f161c38c543b903a218438c5439865210baa1bc8590e3150d6413881b0b3d50ce110862ca86311c4327542f829616ba503c63f0c7a00da4fdc58b0be5279e0d8896b8b2217d2481c60b0c6d234e4f3859113ce281c469890313f6182c2fa81b112d5287636186c101d208a42bd8636940f281c48189fb0c1621e404689e70bea28742b6857b0e121cb4394820b14431b0c0744a1d920627ec3058091011e18dc10b81d1143a1e54396885b0dfe1c645104a1d920627ec30589e7143a17d2a16c719268210ea114c235045203a2a15c33b05e9506e19886d4940f240c4fd89e727ea240c4fd8607140e1c2439687290d46506aa14c13b03a5506e04880931d4a28761ef896a940f4e542a186d50662263e384872c92630b543544903a852263c4b5808f0126506c1f983f10f2e240c49887c105ee0bd4137833b140e1a3c50e542992d6279ca13c709284b103ca11c6130e59508612a82dea83f025404785570a115076048808f2831506e048808f07ea234ca0cc21f03a1505e29d857b01d150562a186d4a66f0ca41f49336801f01a43fc932125e64c8c007829aa8270254297882ea823025c08180e8a35713e427d845f0a3d442688481f528214426a09910903fa46aaa09c1fb03ee07fc88953cd821e4f32a08c1f903ee458a257c4af26de01fa9bbc207021e4ddaa07c7790eb950360e580a488170c4421b840aa81719043535409862210dc3b794078fbe102aa02d36f00f9500ea018f7101da40d2a01c0f501de3c42a00c61127ff16442f953fd8412048c0dc529fa7ea4a7a9fdc6e906b94fe621b81f126954fde0fd839102c14fd62c886030be54fce0dc81bd025617ca9b5c0f10ef61e043af87cd01520d0c27e936a8f730ba412887b8a7e31ecc14d531f8c924c7a9f7c64b0df94fb6385872888cf11a423386fca7d71fec256477f87220454401877f02c1455e8ab9258a7d314e425a53e78a7613642c253e58d821ca297ac24f26b24bd414c44cd899a022a263c4c709694f8e384860b0e594f861088174a7bf1b2439453dd87ea09029edc6b90d554f661fa842ea7af1e049798802a77b1ebc9de52e780de4b9a9eac4fd014d4f4e076803b00f54f4618c9322a79f039c2bf53cd8c66091a9e5c6ed0b094f261098428a78f1c7c2f453c583ee069a9bcc32304264de2950c21325414f0e32086aca783115c25646bb8d7603a29dfc05f09414ef61c78802a7770894053875f0f394ee69b384a4a75b151c9d653b7875a0e9437e52a186624a829dac63b0d594cc69988224a75b1c9c9d653b38a0a029a9d8c38f08514d0e1759342a75f00d42515345a68a058a97fc82f25fd4eb619886d8a75700c414753a9838605629d3c1630f1a069a9cbd39708514e96356863b0c920a3a9d1d2a7051d4e863aa807ea73f15149cec45d09694e6e0f38240a73310ac2148709272f0cc439453958e121ca29c9c11b02e91ee618687b905954e4602b8103060e4e3e0f380b6a71b07d40b1538b8e4e0cc4218530590061dfc98253898cbe12929c3c75500f54e16083851501754e0e03d937d8ea21de44225343814a4d0c165537ba622058a3cdc09305d209443cd5375a5ee01ea9b3c46308c21bf29b2c1f9105d4d8603d92f726094d7638493578c161ca2992c30f261303c402282ef26114c6e087857ea6331c441d943b98f5e0a621d8c3b10dea0ee298bc11902d11d9e07f876680170254005479b861a1e6a984c08f262d4bb604792eca5e3023c9ba486b80d24bc2434c0ef26491cd6035873490cf07bc984486586224c6242ec5350c01215618d9366909f14b498d484783de4df2422c1ef26c1210e0f793569083023c9b242cd862a0b3203fc06500fd01ee032807a81030194040407d80ca01f214cc069053102a604780a8834f02440d341a9812206a2257c06b095d029604780a4895b01ac25644b180d612c214ec069053905a6033816882c7019c0b1416580ce05920b3c06702cd0586033816089c3025427044e3812a138a053c08f014d20fe2ab8506859f024c16747db90ba1f6a3c2c85d0f0920d642e8834901b21a440647bd90d21ef23c9c8690f251cee42a873a8f4f21543d3482f90ca4d72399c8650e65200643288408fdb219440047eb8fda1faa3ebc7ed0fad1f163f687c4905b20bc416481d905e2072408c82f10211ffe41787fe8f3320bc3cc483d909e20fa407c84f101d1ff642787fc906f213c41b482590d620f23f0c7e1108d208e3f0882490331f8440c47a9904621123d2c8230f51)) (q (ReplayFast.packedGroup 6 0x4eccac4946782f2189a9d9c06f00da519c0d044af80da01bc79f8f25022a01c47c7854d0ab615640ae80632ab24ecc51584af114a1c6c0d08863042e1fac21d81fb07220c6c98653b3aab201c40368f8f141a4ecaaacc0dd019e05dc1248294a76701b40378f3f1e4a045406e80cf0b9a471412481ef1ed121ce036808f012a21cc78485131f8547163d885cd10d93a76036806f1e7e07d40f78f551ed2076c1254a0d863a0c3c7e486e91f5926ae81e8fc0895f261c2ac89928783005c00384ae82bb55740ae85d90781269e25f9164928f267409d88be87831a6c34b958911210576012801b02ee1c7c0ae83c10b96055c438d57705291fce0368fbe852f01cc14b84bd097e43a214bc07300da3ca425c8f26852b01bc036958282bb172c38f806d0052006c3f986911d3a1a6c252815d134e272c9d989f482bb1a6c014801b2aba1a44252871f00de01b40318687141a21c44a3899d135226ac34b8297052a26bc2af85511e7e3efc0af815d238928362ac869700da274c50693b388f63efa8e2c48108ea1ce274ed55d01f21fcc348871f00de00a400d85d5094a471443889a7128e26744d486870d2e26ac4d78297052a15449d9807300de018c020847500fe53243a887f1095a3a72a64c15f02ba1ce29d9d15328b205f4a6451c580e640f625e84bf24b91fce38f955d0baa56343f980710052006caac92148fe703e40bb80dd019e01cc038806f097e010489b921702fa05ec2928457238a42cc256824303c61fcc0e1903d0ebe4ecaac7c7510fe212b2ac6c07100da3e3aac5c1390b49562644d85591149557e9ac8751052e20ba1e0c7050782557aac3d45d0ca1560eabe95831e4a01bc036958582f23cfaac1c06f2afa01b47b45581804a006cabfc15307fe055aabed57d02fa05fc838557da12205ec88d557b9e8e05e4796557982f64562abbc0dd019e55d612483fb048555ce0bd817d21353cbe037806d1e923dd40bc8f2eaae33f1c8ad817b21c1557638f955caadf04e4ab4497d934e2244110897caadb04543d8556b82fa05fc83c556986ee559e9628828aa6b54cca9a556580e201bc20f956386ce0eeaaaec69b2ab95586039806f00da45547e0817d23b1557e038806f06be0edaaaec69701c2033c2c28eeaaab701bc03691591f8a05f48ee55598d221292a1fd51b287d555e07080cf2a0555563ab87f7097a12b4004807c881707c42055553a5ee059aaa8c30f001d4e86187886a8e6b1cd414d4817849e0c7414d45618ac24e8440b404f809e0404045554f8a8a12d2357c6410d5d10ce1968432aa9b144caa5c45f09e9552608684490c62091aaa3c70b0e55551618980f1264517b62f681c09013138435a87a91011550e1fa80b69f53024c0488fa907d23d729a1c30d26854c5e0fa9316a74f040c0ec80b68fc3164c23686fc8f6b139ca00433d83ea04640e28179274d0b36332809504a621ac14d82cd0f6a0cf43f086b4aa83127402d8660aa7f077c0ad553d847e15d431b553b8a861a7c23684f6aa7308a431b5537aa6e54e4522813916fd54e609a813b158954de53a8b1f026e3242a9ac87d112a04ec4425533aa6622d409c88c4aa6704dc09a8920aa63516442c552f8e0e1ca2a96c5892a571c4437e552988f6207e2d0881f0fae0de2a93c16d0e22175ca9155258e16105439655238b2217cca90c4a70b89547e23c864eaa3b547441b8650a5b34b641bc551d8fa60de2a8dc47b28b15466277851c892b193c2838811107112162428495006d545e02c80bea787027404d93c2aa2b49947e484bb24d9544e41a884aa8bb517441d55118bfa18a235fc7070d7d543e202872aaa1b0bbc823550b8aaa1b82a84d509202a13fc80755098a02140c8b45507862a20baa82c45b0e71540e3738584aa0309bc1bc54f7813a026c9da8097005e0074a7b54ff8bfa1ac439754fd88fa193aa7dd0912106071c7fb54f982721df2a7bc51d0a3615bc25254f582761df63be8376a9e7218c38c54f1906e1f4aa77c13506ed53b635b87a90edd53ae04e80970ae6146aa74c09d0132181c2fb54e7813a0264a7154e586ee1f5c40f54e38b1617e2a70c66d0df9537e04e809929bb164430985faa9b7027404d93daa9b350ec2cf54d78b0a146aa6ac09d01324d6aa69c74f0b3d534635c86eea99f027404c89610b2217ec309897aa99b016405d54cb84c2098c37e54c9904e189aa63c093061a1dbaa62c5470e4e1b62a30d461080202e22c1c1110b05530e034824f0e65131e22e84c6a98314bc22d94bf8cca12c2a5ec96b09f552ee04a852d105d52e618d81ff264552de07880fb1dfd52d61278272a967082c1f481b8a9630434a57c20501d152b624c896b09e952ae086820701d152a686f84bf21b1529e12a82dca94b47649219257040a0c8c2248428a94711442239248a943017c9dc549fa93e266423d89bca93f11f423b89a8a6af4d5c1ec8205293b0ffc120549b8dc65266216885ea6af0814120870307ea4d5aa02d4050959525e2a28728a17f0c3c18990bea92b16dc23487290cea12d2a49c05b02ad19e633c82a8a6af0814214935701a60922a48c1f50232069aa47c2bd1ef952361918428a9174e1c3b053d5a6920292319c0ed00764f34319857f03864f52a44c09b065203a2215c12907ce0704309842aa90f04a40e054858e6e) (q (ReplayFast.packedGroup 6 0xa400d93889ecb12dc07080cf0b0a12ec014801b1eca0384067858500e201bc031921522a6475caab86ed01ea07bc932924100f614cc18e86650eaa4c8c9c6d551002212c273bc0cf003600ec01f8e7720ae47fc183930f83d202da73bc0290036129428a865f2075156e07080cf00e601bc934915523b215fc07a854d2346046442292ab0eae01ec01d804120b2145492e454d81ba009400d81df2a7e0fc40ac442b896e0574039807100de01b401480250036009c2ad833d08563f0490b915524d640f42a690db0b5a17a494d84a502ee16e42d891d90c9a196432f81ef0dfa480401f9359049e1d443a987790e8e21140b3827702320e3c1c8837323460dc41f392568a9b10ac039833d00da3f0481e926b00de455403892170a9a154c2ad8559096e057406e812f02f6045498787510ea61d643bc875f0eea1f349fb9257274241649ec8e77034255240ec938d234539de19e806d00e610ac7e0806f22aa05ec0978e76a7b301bc0399155022a01b47e0803d02f604bc0389217019e018c00d9243061e0d0c17380bb016e144c0e19267027a02542cd882f0bd207d40d081d923454e8603680731f8200f406e8027014e21040e181cb03920b9c8ec91a328de552491982eb24854c3e03680731f8200f4037915502f601ea957c03b2916029a8f0d1e1230a072481951e183960714810487b8d1e128a215c87b097e0cf425b815d00e601bc215817723c255dc4a5916524e705f48f151efa4e621548d651e1885605dc43d833d00de47bcabb91e0a3df05fc0be9472a3c301cc037912102f642524e0d5310e3510ae43d84bf067a15342ad8559096e01cc03780290036270473b85cd085612948f0442b885612fc039806f23c30a5c8b2819f007a04549c191e2885701cc038806f033e10ac89d91c9216e00f47efc115270510ae0cf865f0cb21934039806f004a009c1e69473224245cc898803d0b7216c412793590dfa1d443a987590f121d1c3e6827706e610ac8b0839906e20f9c73ec1a5221910ae039806f10ca0b048a643cd8c9a01cc1e6842b05ce39f403987510ea61de43a38163000a004c08a8275215110ae039842b0ea239f69ac9483215110ae0398063004e1de40b18167001a045408c8391105e4214872831528de431a1e6c19f01ba01cc0128027018a07ec0fa81ef23c246fc8c291ef0b7216c497a86fd071e0f9c21583cd06e139de25f8553096e057445488930e362164419864f113e17a4515c58928a5274e27786a6938321ec25f833d0a9a156c2ac815d033622a4452871b10b2218440d882d0c4e21b4097854900e601c403780630b4a22542d6927b22ca487c4c992731cee22ba4c9c39106364c3a43dc073067a01b473e44af816a147a19ec55902ba12e419e8a2b0e36216440d89d3095e173443d48d7872210ea43dc559067a154c4e084b9097a15342ad84b72b12057443d8a2b0e3621843c388d700e201bc0368f391e82060c24b82190d3a0b0415e86631e7a3f7c79b48d782ba28ac38d8861105a4b7c46b878728ce061411083fb13253e0e34e82c1057a198c7d88f831fbf093c9d049d38b3a274a4a5c19b0b5a17a23d4c19f04911ade957871a867b12e425e854d0aa6156c2ac815d01c20374036802512963efc7ee833d0d6e187c3d495051ead1ea6036806f1e8201c47c98063012207d442a8fcb0e4e3f7c18e866529d91ade0368fdd00de3d040388f9301be0374012801b0b1616bc0cd86130d6e3d5c42a8fcb070e11049ec81508d6f009400d838703be054219ec06d097201bc25e8f41096e17a49518177033616e47b6829703de04540b1877b0f024c443fa87a90f3e1adc19e8f570bde3f6473ac45b09c11ade036806f1e8207bc0388f9301c20374012861f2b223d5c0dd81c1038655941118e75086a3f2c9c58fdf063a199435b55918122215497d8fcb063a1c9c7ef558381ba0094a82c1bb07ea07024a5c029003612dc4a58f658d1e129273bc72705821bba73ac06307220c6c437930e828b0e1c1fd814507b1252e25784b9097a15342a9855b0ab2057406f806d004e252c20083f507fe0b7416082bd0d1e39d4785871b10b220cc7b28e771cf13d9632788fc9cef0ba473b4f0b921a24ec1378a129ceb01b473a494b82ba16b445a894b11b6230438d849710b25164467494b81ba033c12385ad00e201bc0368063004a3c2c17383f30372252c9d98305060654147b18f351eca3d347b38093062a07d49745505843e08742e6888e929701b478e821f12953c2e06e80cf00da009400d80b71e160fc40dc95829e17033c00d80b701ba01c4037806d00c600942018e7127660f7c1f181bb2a0a3c0c77d8f051dfe3c2c08a8093062e07bc0bc958d87224c32a82c07100de01b4031808f0086072c7ba8f631e6a3d947b585ef022a0c5c12981fb2a0a3dc2738c06d1ce122d606e80cf00da009400d83ef07ee11341fc83fb016e06e445a9583a7663c7477c81c71e354ece9d98eff03923d329d9c1cb038a3bf245ac8db116a22c4460871b092e21644678833261709bc32b44af897212f42a685530ab60374067807100de01b4031802500363e3c79f8fbf0b5a3c9443984af276628341f783f907f602dc0dc8f091eaa010c0e480a703ea4c2a9d9c4bd097201b47df85ad00de3cfc792855902ba28ac38d8861105a) (ReplayFast.packedGroup 6 0x425e18e815d00de01b4031802500361bb4ac0838702a207a40a2838f057a1a1414e8f371efa3c0443c87af03de551281fca1f02ba10ac10c8785096e0384067807100de01b47e28f8f1e7e16140f785e90b5a555c3768fbf1f923eb422b85330cca03eca394a1f82ba10ac10c84b701c2033c038806d03363f147c785852aae287c7e44e938e3222a273bc21902ba10ac73b87858c5620a43c2818510b601b438d88a90336065c7b44e8180e201b47c7894b1f2539de25b80e1019e086473b857f09fa1614215815d2aae1bb4785819b0bd23a4c7404f0b84ce01c403682c69d0301c40368063004a006c0a881df03d20fd434786851d0201344b484ab1e163c0c7ce8f8d218a3d3a785c06f00da018c3328f4b1f763c5c0f7830f01f60bbc9784e9384ce01c40368387058d3a060a684010ffe3c2a50fc6650d0a287a3ffc71b09861ffc4304e7788560cfe0368e80843310ac25b815d00e201bc73b833f1296066c2f490971d2612ec84e80f5043248848b4824f02fa4d6443687510582201c926830f10ce12ac14d4219807e057407080df019e01c403180250036009c2c2857f2aae1bb427e838702a207a40a2840103be0fd41c782dd043248948c6903f242214cc862c31321730244434421980de08648a59231233a05f49824219849e03d40378063061e210c14c92f522da450c97982190a66531a84ec15d033617a44a5807100de009400d909d20ca555c3769577070e47ac8e391d1223e0544299831d01ee07a40a281df20620e3c8c1808f26d941960cd80dd019e01c4832509d8336038406e80cf00e21614832d1e724420b043d4824303c6493421a81c3264a4192749c15d033617a407080dd019e01cc0388e93213a161491491ed05821ea412181e324a610d40e190afa64a419a84ec19b00e64274abb91eca13b00fc0ae819b0bd20384067807300e201bc012801b2aae1bb4abb838723e244848e491d302a20c740f4814503be40cc1c7918505de4dac98b4e93807e057406f807300e201bc012801b004e03d4749909d0dda0e1c0a881c303d2051420081df07ea0e3c16e90a72276463c0be9360a14f01cc0378063214e40448a692ed2289429e07a817d10864d848cf509d80e63bd2749c15d01c2033c039806f0b0a3a4c8b85097867e12dc73b842b212e12ec15e907f82ba066c2f480e1019e01cc038806f004a006c898920923ee1614376957723fa0e1c83f91bea12f0cfc25b815d1cee066c2f4894b0856427484b95772379427615e8e76a12f057407080cf00e201bc012801b225e481c8fa85850dda47ec1c3907f908605441c78144a0fb0c6c9b450018d0a1612749c17d28cd287e95c8a1e867f0cfc0398e92901314447fd433f9cee10ac25b84bb0ec643b4404833f200241de15e90aaa003400487f815d121a0fe495c83cb1e15243603890bb061e03dc127806f20f203743d490992ad607bc421935926d20e3c3a890e7100e4e2c14d866522011ea606e80cf0f510cfe03890bb02ba0374067864d092e197c855803f049e243417382750f4e1d1c3e587530582434c07b830f067e01ec21a822102ee092484c490d819e006c05d8fff121a0bbc800c2c121a5243695c890c901312dc25d876321da01c485d806f20f20574014801b004e17a495184a5271205dc84c864d215603d40f7803f26b2093c3a887530ef21d1c1608167108a09d4869839102320b9c17490e7210e51bc864476381c2033c2bf84fd0b0a1bb436e955700e2202485a90f1219a14cc3b1900121d614441f78ff907ea023c125907d05de0af4853500180e242d4332831d0a660384067857f09fa161436e95048ec701c485a90f10cca0c7429984fd0dba1d8ca8290ea8ec701c485a86ed219a03dc878831d09fa1b7406f80270a223fe4047907f05ba431417593270ec62102404c4fd0dda1b742878515200241dc4049081833e55da83fc0dd019e018c01282e708020fe40dc824720fa423c7fa90d5210200ec18e8868a0fb01bc03180f7061e4ba41a187c90ebe21047f881ef1fdd41de06e80cf00e201bc0318025216241b485c8ff301ee42fc295803b20ee0b9c20083f925e206e412381f503de45f283bc07101be009c16e86ab215e0bac483500181ba033c038806f00c60fd41f7824710124234858906d21723fcc07a81ef217e0254295803b25e221a4175907f07c642ba404c06f00c6202483e90d5213a43f480080f7061e05f40f780950a5600ec983480980de01b403185331012500c84b907721a23ff40be81ef011e00ec03d87552a8939de21584b701c2033c03980711cee437c86d90b30b0a15fc25d86dd09fa4364287955721ba438c404c52b08b60c7433288089cef39dcaa4c1972aed541622d88089cef12dc0ae806f1cee05dcab084bb0bd253b62d69153290705f48eb5473aaa212c273bc42b02ba39dca33d2b911514f6627e807300e201bc03184bb0082485c8aa91d924860c7407a81ef00f61d443a9875928261d7c3e69267068a144410f80a720b14e869348f658976498273bc42b096e01c40378029004a006c01385cd0ab612ec73b9271243645648ee92610b7216c407a81ef094a4e24326865924061bf401f9359049e1d443a987790e8e21140b3827702320e3c1c88373234e0dc41f3925a9cef12ec25b80e1019e15fc73b8f64a713)))) (q (q (ReplayFast.packedGroup 6 0x4e24900803f049e4d643a987570e8e1e8413b822506e64ea2800d03d24c13e261e681e31f07171cac04e8180e6258c48689f5a3ba12f48ec4963a3c612f48f3467f8cfe258c25e89cb13ea27f62d6958093eb066c0cb91de939749f431a91e892c701cc93d926b121b16b4495467f867e01cc0378025003603d433f927b24d645cc2d6819b03de055c0a983890386194c905467f867e12dc25e867f0b8e24324a5c2c1249d243648692631257066cac0490d81ea00a400d84a109fa1454ac0819b0a9a46a4843905e8cff03d40378025003649f493891790b5a066c0f7938902a648340e18653a6624d6219fc025003605dc19f85ad2afd0cfe039806f067e12f493d91650c6249ca19fc33f24fa45a4318817d23cd0cfe317863522d605f48f441e3879a086425b806f02ba28040f1871510b220cc40d833f097a12ec329867f0bd2226cabb94ec8cff173433f4653896e01bc4a5819b11360af43299169240e05f4832465381c2033c012801b0b0a1a3c1c389f5125605448758652867f08641e6802500360cfc0cd838702a20fd44b1433f84320574500833f13f21c5442c881b03c60f3425b807100da3e3c3328fc92aae3f1425c8fbf0b5a19fe2d289ca867f078c10c815d10ee0f3425b80e1019e01cc038806f00da018c014801b121a0cfc238894b0b5a3a047e38f3f253617a4252870d1ed205dc33f86590b0a27f433e8fc50aba14944c98fbd0e4e281219fc219079a078c48684b701c2033c036833f1f7e12e48008fc4867f08641e681e3121a05745008877096e01bc036819b11360cfc7408f4113763f6c292868513fa157438d88610f0e06140f786831f0526ee07080cf20010cfe1e6821903c6243434280e1019e12dc2c284b9067d243625b8029003624342d69088921b12ec25e84b701c2033c039806f0d0a16149d091690336226c0be909d057a481a2add0bd0e35078e1e6890d03c6057425b807300da4a6c2f4817703363f0481e855a83c73e241e6890d0432173485789f50d1e226c878815d140212dc07080cf0b0a27f438d885f085a41fc4fe80e1019e12dc2c2889b01ba01cc03784bf0aaa45944dd817d23c6147c0f18242a15f226c878815d140212dc07080cf21de16144fe871b10b2217c419842d20fe12fc327507f81ba033c039807100de45c491486e502fa0af48f6907f048609240e181e3086a42ba878d5772ac143be0ae84b71402009400d82bd05821a144fc871510be20f433386b10dde15241c3907f12560544875c26f21cf100447c50d58e22558a7c4c3cd02ba01cc0368f88921b08641e6890d0b5a0574014801b096e129443b807300e201bc036806312964a6c7e09561242e45548ec80f903de4e2490093590ea21a3c341877913fa27e40b3854f2abd24361e684b70052006c86a84a501c2033c25b815d121a43763478584a1ab16b41e650c589821ff47bc507b8f9e0dda486c4b700e6252c93443cda18a2434039806d1e5201bc83a8219079a226c0be957721290f3610c890d00e641ec87a90db218a17340bb807300da3ca407c829700de41d403890b7096e00a400d9389094a19641e6854f0d1e27f2862c90d00e601b4794907b21ea03e414b90f700de41d403890b7043212dc0678029003618c484a81ef02fa43142ef9389094a42a4326803f049e4d643a987570e8e1e8413b8275044a089c1b982e7038610d420180b71ff6071c176908507c6431a862c06d00e63ca4037907521ee18c484a817d0c1622ba85ec85910361692452c297096e00a400d84a10946177c44985550d1e229283dc073121a43dc317907aa15b01cc842909503d643147fd507b843224342a484b701c2033c2c2868f13ea0574500871510be1ff4260847108f6272c738c5890b5d243673884bb097a086425b907b215a243487f50ad81c2033c03885852aae1d8c87190b30cca1a144fc490d897a0374067807100de41e486f90bb121a226c0be90990492111c1e190e707222522486d07707a60b0448690d2a0f712dc73884bb097a41ea84dc3f50375422634184a4a10f071c957507b80e201bc03180290036171c84390ff217a41ec87785d30c6a51b49c4909b2ae6143c85680f526b221b49fa90fb007e093c3a9958308b6422408c8736a10f171c03786030c5e41e487693890c6242acac19099210e03d4ab5811921934df49ac50c5838e21f285fc06d00e23c84187903f85823c8a3c2c4710cb2193c4fa421980da1884215821902ba1e147968f25207e067c78e817700da3cb431084b7212f01bc0368f1903de0384067858500e23c840398f2900c61bb4aab8f231e6242fc07d85330cca425c2588011002a1ec284bc7f726424aac991800d02c540fe25b80e1019e15fc2c2806d00e23c840378f1900e63ca403185e90b1255dc2d78f1d0a1e14540f78f2b1df2025429580ef0dda555c7918f31217e4c723c2c62102ba0864039806d0f0a3e267e0819b1cee01c4039806d1f2a01bc7a180df004a006c013838702a20f641fa840103be0e3c16e8f591f4a4f5c98b4f7990be1c5273bc0250036287e1fb83fb02a11e1673b8219085640fc7bc8a1f0cca1e127bcc4b700da3e1c0369557057a3e2250fc07100da0af47bc47858a6640fc50f815d085608643c28e77096e0384067806d212e16147c3509780da425c7c3c2bd1f0d) (ReplayFast.packedGroup 6 0x125c45a86210c464a8c78e48b580da229485f806f1e3207f427e8063116a1d1407f903e8e8b1d142b148b58aba1d9a452c08f012a3be42898f2a8ecf01b485f806f1e3207f403190888023153425e800d00da42fc38f811900de3c640fe80711e4213f429884b70052006c2528767114a1b742ae869d0cc60af40078f1f0962093c008886a914b01b40378f1903fa229478e80fd253122960cf85c72aed1d9e014801b096e1294006854d00da12f438f84fd08e2046406e80cf0c42188c78e819f116a09222a6c00d023201cc2a6890d21ea1d9c3108623210242523b3c07300da3ca47fb871f00de41d40fe852701f201c485b84b700c600a400d87671e164c8c3b887550f4e1ebc40c88a5094613f42b186dd0d3a198c15e829b049e42a2452c64d0cbe42a401f824f26b209dc433829902ee0dcc84a838f07220f6422390e48ecf01cc0368f291fee149c0379075096e00a400d9065212a05f43b384a3114a197c43b886721511d9e039806f20ea01b4794817d1fee07f407c85fd00c613f43b38ffb0a2643cc2f994bb0b161d449c4935921511d9e039806f20ea01b4794817d1fee07f429380f900c6023c01d92f10ece3eaa832c07300da3ca47fb806f20ea07f429380f900c64194844c5ff0ee1421e1278298a0cb033c039801b011e02540488ffb21e642140ec851301713fde0388073216e0c3c7d5c2c1219d3c2e0708073011e02547fd954d21e52436486800c93fb01cc03786f70de217122a6c00d023212dc2a6890d00e601b431a862101ba033c0378029004a006c7949075212a07f40be89fd28c212847fd85df0bba42b44498f0b10fa06e405183f310fd3c2e03680731e5201bc83a817d01ea01c485b80df004e070c1fa840107f60ffc11282dd07b21e7c9de90c693fb01b40398f2900de41d40be80f503fa18842fe80dd09fa143c28a857321e63fec04a852d007627f48428f0b27e6070c9dd4f0b80da01cc79480f500de41d403890b701be033c03183ef07e60f7c1ae90e5219e0e44a0449fd82fa3eaa2a6c4b700e6003408c85fd01c2033c037857f0a1e243483a90f303fa14b42a685a70be61734039806f20ea01b47949577212a05f444b454d80e60384067857f121a14547fd871f00da01cc794808f00de41d403890b701c2033c2c280630bd205dc7cd86ed219d003625b80e1019e01cc014801b001a27f425084a509fa145478590db20b2437403680731f8203b431a956123b2153484391a29e17003425b89fd00da3fdc792906500da0384067858527121bb47858f7ea0ff1fd42704ff79fee003425b8029003627f4252906501c2033c86e50658ba656027fbc00d096e00a400d89fd0942145428784fd00da046407080cf00e201bc031907121663fdc0fe803b01da4e24852833f21961bb42c2863503420a5482fd3f5112d27f600684b7023201cc03785ad21b641c429881fd13fa424431a85cd2aed27f603890b300de41c40368f2501c2033c031821702fa06844368f9b0b8e4f2c865400d80e601b400685ad02cf3c9486d84bd21bd00360368119096e01c4037806320be14c483290df1f8a456490d81fd271227f4901955b23ba00fc07a807b0ea21fc43bc8167108a003400a955f0961419682f84bd00da39ea411c7830bff208c2ff505f823201cc86d926913fa4764311905e93fb065c4fe505f80da01cc7e0956120be4762800c6fb0dea17123a7c74f0b393eae07a90869f3703dc187882f0f621d44002807a9f17009400d83fd080205427c4c665102d287e137837b29e2195a4dcc0f700e601c48fb9041007e0796177948b108106560ca802500360e1c0f2815092573d6443dc3f3037112ae06784b701c21604014801b10f5110e067801b28c10cfe187824f05de0cfa1e6c0cf00364c3a19fd2f1015212ac3b087af05350bee038806d061e0c347c5421981be01b401382e705ba086478082e91e09086617582ef1ef5078e1768f9e8233078c1e6806d043204643178fc700da0bec1608fb885f7066c012801b143e1c7c0cd806d00e23e6c06f8063004a006c01389fd1fba0e1c0a883d9038610040f483f5071e3c5416e804725da3eaa08cc219079a01b419f81191fd63f1c25c819b13fa3f7208cc3cd03c6086419f80df019e01c4037806d0c6224ac25c89b902ee066c2ef8f8f1e7e3da42a68f5502323e2418e831506360c3c7e48fa11f7a3eb417d844327f53e2625c806d1f7e12dc014801b094213f443980fd00de3cfc0f785250f6126e60368f89137227f47df4f8980e201b44fe8f9293731c7c4dc8e8181be01b4012801b004e0e1cac081510b5a10041fa82dd1f4526e674082c113713a0629280ff13e30e1c18a809300de01b4012801b02ae05442d68f4103be05147ab838f26d926e603689fd1f6124ae10c806d079a078c7e2867f8b8e24aa329d49f137211e44e6433f867e0864036807303c63f9430589f0867f0864036807303c6180c7f2421983c60f3410c833f0b8e12ec25f847100e6194c317892b24d5194e039806f004a006c9d0927f22e2066c318815702a647b41c481c301ea05f40f7865324110cfe0f183cd043212dc039806f067e19fc31786311d0203d47c4819b0bbe40042a6905f22b2469c08c93892192480a82fc029003612dc252864d01ea01cc038806f004a12f48aa921703de)) (q (ReplayFast.packedGroup 6 0x286c7c583f50cfe0b740f1487f80da03ec187843110123c9c0cd89f11d01202606e806d00c6009422b867f08020fcc1fe8a1b03723c7c77c8f1b049e0134047936d29924bea33fc9fd0b8e1984476847b11f910c6036821907e20fd450d8f1f05de3be203bc01100e201b47c7867f1e41004608c85fd096e01cc038806f002201dc25f8431242e42dc89d9229033625a431a91c902fa066c03880731f160af41e682c110fe47dc82082ef242510c603b80410022046406e807300de10c440486210c6a22d407a81f31146436c8aa890d14360fc41fe953f079a16848d181c720b1286e012801b02b2177c0a8490d80de01cc8aa80f503861682451c0f50c42037c06e807300de243483a8ff702fa286c45182c1219e210c2d0936921ca0e3c0e1842907e239da451c44b0882433c45190e49cef01cc067801b016e3fec037907502fa3fdc07a84030b424da40e390e507be421250dc07300de41d40be8ff701ea037c06e83f907e60b04867884326d20e3c21490e4921b1c7c06f80250036009c0cd83872b023e2c0a883cd0582070c1fa81df028a0b741c790a6916b037c0398063004a006c013909523b2066c38f83872b023e2c0a883cd0582070c1fa81452066474c16e838f25da4732404c011023217f425b8809116a01cc8408763212922d6008807321b655248ec480981c210c406784b70b0a1b742bf80770082004408c807300c6085c07a81f310125584aab86ed00f649b49ec87510a6a0c7443b882e901307cc07a80e1019e15fc039806f00c622d483a817d1fee555c87c853500f61d44a5d882f21e6023c40448b58bfa1d8e0cd8968886301dc25f8011023217f425b80df01ba01cc037926921ea45c40cd871f0582494c3b185e90b52171438887091cee55dc21891ed24ea228e1c888428ec7065431b45a182fa1536998807a89831d4403d41d785de02a203bc011001a0464039925d21d201dc0eb84c1032a478a260c07324ba43a40cd806f22ca05f448641d780e649e429380f9033601bc8b281d712c6188c0be889a83af01cc038921f00de459406e80cf0492090c22381d723dd01de039800d00224974874819b023217f425b8969001a0044039806f22ca18d48f1817d0a924974874819b09821c7c3fe8f7911510046006807300de12ec25e85a10ec600449d088b522a500462a687630b4212ec006806f0c6a0044839817d212500463b186350022168403b81770976003408c88a3097600343b186350b4205f475b48a389fa14c4037911f00de01c489c8063004a006c1c38f8b02a20f3416081df201e452c885808f061e21a23b1c5a102ee12f425d800d023217f425b8a1b02ee01bc8a995772905168600884bd09760464298800d096e0384067807300e201b403188a303fa16849d092150ec61614aab86ed2a2a490433280f7271a3e6a3b1c5d31219168625b800d097612f42d0819b0ba61d8a2d0c119096e003425d84bd002217f42d08a1b0ae6153250dc9690ec526ee160924c92d301cc037871f10f317a42d485c51cee1c441c383d88ec71d8c87645a1896e003425d84bd01c2033c486858521da003425d81190bfa27f42d08878921b17442e388a90ab62252411c82302c51686039806f0e1a17142d4871f0b4250ec45448a381c2033c037915322d241cc38f819b1152228c2c2871b10b2206c2e385a18336168444a48a3833601bc03891390ae61b9c8b686651376228a45ac17d088718d48eb4011897a12ec0068119096e03840678073088600440cd85d30afe4e82221c53101c2033c038806f00c643648769073216a1d8c2c081fd0c6a1bb42219093219a3fe40be808f1f35004625e84bb001a12dc0088ef290f31c7c25b869d10d70af4330454d897a12ec0068ef2802303840678f830afd003625b80290036004425085cd003612dc01480110946197c006871f00da12842d685a70a9a04642fe80e101be033c039806f0b8e17142bf870d0e221c2448683d908961a3c36c886b1e5a3c8c79888b50dbe286a435c53100e201bc25e9079217642ac869910103fa093c07b830f0cca21e4435490d823217f4039806f096e00a400d80110942169c2e287090e1a038406785ad0b8e15fc251854d01be0374012957707e20ffc0dc868f12d61b6444b8969116a12f4ab59098916b01c40368f210cca3cc2452c06f00da07cc0fe8f34909f01c40368f9901fa3d8a008c90d023215340068011116a1884298806d109e3cb445285150c6a3be478e80ef0ecd213e00681190a9a004445a8fab03fa14c4160884f1e16145474a4f0b80e2018c7ff8ff31fea143c31a8ffd1fe202540be8f9a909f14c427e8fab03fa0b040388063011e03b4785850f0c6a0af47f790b1211e428c427817d26b2557caa94fef81da00ec047807100c63fbc0be8f9b00f6427c3a982ef0ebe02a27f7c07100c6423419f908a909f018c84790d1214605f4427936f26b13c2e78590d29f5713f403790790a2a18d47f7906903e63eac160906e9f5701bc0368f1901da00ec038906d00c60cfc15e906a916b004408c854d001a12dc23888b50ec63a52785c0ed007601c485d8063067e41da45ac06d0a6201bc7968f19114a143c28a81fd1e563be407080cf0b0a01b40388f2100c6555c3768f311e4653049909544802304642a68531001a12dc03684bd0022) (q (ReplayFast.packedGroup 6 0x48f418a936925f24ec493a487b83de03d42d0473d801a01cc037915522e2404443c873c8eff037406780250036078443d80b68e7b037c039806f004e072c46483f508020b7447c914505d60bb48a682b92261112e08c800d096e038406f80dd019e01cc038806f004a112c0f781ed03e207cc8aa913b221a45848b9958308820f7c21781b90c0e07842bf858509fa1cf23b8c7632692204a39ec6ed0dba05fc07a803d01be0374039806f00c601ec3a887530eb21de43c4875f0f9a1d8c8089055108e21941878345071e418c21a842907be1dfa225c44b096e0384067873d0afe13f408c877100191dfe0d290208ee305fc07a803d00e601bc03d87510ea61de43af87630efe4042225c0e1019e12dc39e85850afe0464006817f01ea00f400d80270a2a1444225807b0ea21d5c3ac87a10f9a088c3b88307016e0ffc404c68f051d1dfe08a88448ee31bb436e80f5007a01cc03880630dce1dc43bf9227245a0c4ca09477f81ea037c067801b004e0c3c1a182e72a860b743bf477180e6494404a87708eff10d40bf80f500e610dc18783431d820c3c06f80dd00e60ba497a93b1246d1dc6039807100de484c8a6924b23fa0454a3c94c28e7b0464006817f01ea00f439e93870f3d1cf63108119001a05fc07a80dd00e601c40378025044a070c0e5873d2082478480881b907be0f8c831877f20951cf60e180cf003602e428a85110897033c0e1801b016e07140bf80f5007a0374039807100de018c0128303060e0fcc0dc91af231246548d6918f221a11649ac81150ece1d4a08cc07300da003406f80cf00363f0439e8f6f0ee220247f1811901de03ec7878fb308960c14a30857306b90466310806d00e601bc7a1817902312026310806d00e601bc7a1817901fa04623b8c06d00e601bc7a1800d1f821cf47b781ef022a05e40b193110f3e1e043e6877b096e1dc47f180fd10f208940e181cb10123c3a43cc6230855202607e806d00e601bc7a181ef022a05e40b187810f9a4aac0388f95019e018c00d80b705ce21e47d2880905fa15642a78fb310ee0c3c3b6487980da01cc0378f4303de04540bc81630ef64ca40388f9510ab0c54a40477180da01cc7b780e1019e15fc2c286dd0ee22154021804b1e1e14547eb485589fa1d7c036807300de3d0c08a80711f2a018c3b18f0f0a2a3f5c28888091fc23e9422c87669013033c00d80b705ce01c4039806d1f2a0bf47d9830f01f60d0a3b1c1cb0ec51e76067801b060202da3b8c4fd0ebe01b4039806f1e863dbc08a80711f2a037c0318027038610043b28f0f0a2a14447eb8fe1009611643b38fa507ea0b723b3c09304a61cda3b2c0430ec703bc053473d80e601b40378f43022a1cf43d4843500da01cc0378f43088e3f340fd80711f2a11447d9830f072205a4a0387808e7b01cc036819f0c6a01bc7a186311fca07f47f18527022a1d8c11b80711f2a033c0ed8f5901221d941608fb301fe215439e8fcd071e4d5a3b2c06d00e601c47ca830f05823eca3b1c19f00e201cc0368f9500de3d0c06e80cf004a4e0412082431fca1144223863503fa3ecc7e68fe3061e03fc1c8852710aa1cf47ac886f21aa06e21e6c043039204f214bc0dd004a076c1ef81b88337541c3ae411980da01cc0378f4303de04540388f9501be03740318119044a1e7c3ce93110f16211c9fb838f1f9a110421483df034a3d6208cc07300da072c78780dd019e01cc03680250036070c0e2892b016d011e0e593ba80231bdc2d7400d82320034008804703360a5c25b85fd00da1c7c84087631e3a425c0bb82cd9ce217a214bc0e1008e033c25b819b0b0a15fc008800d023201cc038806f00da018c7928fc11f1e3cfc7df853103fa115caab86ed141a54547d6866509621fec3b28f090a223f0c1e682cd06063e820cdc011001a01cc036819b1f823efc25c8fc483370034008829703361c7c25b81190bfa01cc037804710f110c6039806d1eda3dcc25c8f6e843312e47cc41959e2612e478641459f6212e47db4077811e018c18780f104324baa023c011001a0464039806d00ee011c0a284311ede0654794443180da10c479381951ed910c603687710c6a10c41608f66886301b403787710c6a3cd478e819b114a14c42fe830f057a1d9c21894b710111dc625c806d052e06547b945ff8bfe1d96047830f01e21dc20a2c04700220034039806d1f823efc7b484b90c6a3f12023c0770c4200440068119096e01cc03681f3028a3c947e08fbf0a6212e47e281e3008e3c241e681e907fa286a023c76501c2033c0368063004a023c07780470ee2283418d83150b023ef47d084fd014e070c0e3887fa9663d520f1c06d00e63f0429885fe828b01dc008800d01be01cc0368063004e078c7eb8f2903361c7c43f8f0f008e0e1cac08f8b14360b040e183f5028a3ecc16e838f25da3e9243fc19b0ecf3e2c1e6467f80de01b47a084b91e8d194e25b865283c70464006801103c601da14bc06d052e3cb20f1c0df00de01b4031802703c63d0478c819b070e286cac0871f057a3e2c0e183f503d2051479b82c105ba3bec1c7804d1e7a4bb479d41e3857a17f410b86370a6207cc31080cf0036078c16094610a2219fc1c381e9143519fe0368f231e5603ec04a876683c71c7c43f82c101be01b40138f231f623df4783819b070e) (ReplayFast.packedGroup 6 0x15fc287816302ca031c0fa86b5234a0a5c8ab46b589fa1d443f68e748a5f0a3c1634447888e003403787510ef2004c25e91dd22b213060f7844b822a058a223c06d001a04bc03781a1096e1d4c3af8013097a00f407080cf089615fc44d84fd0a2a130422385fd2aba519a260d11b0ec64032225c7570f42003403786210c5e111c88d915b03e608940e581c5201a1dfc8834447801a1d443bc8115088e477c224c1fd02c5111e451800c88571d443bc8013097a12ec006806f24c2454c08a842b0c6a21148eb442b802612ec0389215097a49843a88801096e0384067807300da1614aab86dd0dda545492081198a66199418986b48027003425b80e101ba033c039807100de046401e844b0026485c8aa817b085640f493486350afe1614aab84fd0dba1bb49369243062603dc40987530eb21d7c3e68345086a091c0e180a703ce416221ec3ef037110ae006806f00e6004c8aa811902f6112c01e84b7088e49a407c84c100260464006806f00e645540bd8115096e00f4225844724d203e4215863124d607f4293843d080a085c067801b0ef21e240b0838f0892529414b83f507e6468c05b949103924162224c07300e2485c0368063004e0cd4187852e885704640098073096e003401e844b00de45540bd844724d203e408a8071242e01b40318027085649ac0fe8527087a1124921830f10261d44297c82f0126023c048923320b2468c163830128dd11260098119001a01bc039915502f6045425b803d0896111c93480f9085649ac0fe8527087a03740678449048e070c0b18119002601cc25b800d007a112c037915502f6111c93480f9022a1dec95587750eae04f49ac859b2712480221ec06f00e64554038921700c60ec492b831b072221bc986442b802601cc25b8119001a00f4225806f22aa05ec223926900e2485c2fe815d08562804297843d080a0e441d88948887b01cc921821724ae11244c3843d0c674d0438d452f823200340378073002645540bd84b7007a112c22392690bfa10ac44d807100da0cd416385cd2711111e037807322aa038406e80cf00c618d403c857f0b0a555c82c850f0dba1bb4936808f01da499c03d9243062614bc3a887530eb220bc3af87cd03fa0d1493584350c6507de0678029003602e425081c311f901e6067801b0a2a5182009c9a7001a046422582c1007a01cc037819f1cee1c7c15e801302f601e48b8914d2262111c8b087a920221edc0fb81d9022e44323d4c06f00e601c40bd913b033e00f40678063011e0bbc3c881c3026a4e04a5a91730f4e149ca5c479185de093c18793090a9610d43b087a70f5e52d414c8373071e0f620fbc06f00e601c489d830f1cee45c40cf80cf00c6006c3db81d90f5244343c8878f012207dc3e6876d0a9e148c1a1916f05ce144c05d47b781ba033c00d87b68f5301bc03981c303b24f14886444780de01cc038913b057a44c4127830f033e03740678447111209041c781c305321eb43af854b12d240422a5c2ef0149004e08c800d08960b0403989a70e3e067c01e806f1d6e03e403d87510ef2152c009914d022a4fdca5192490f522224318838f24aa223e0fe81608a9701cc15e82c1007a01c4037913b24260454037807300e244ec07c819f10da018c03d87510ef2223c90e831103f620bc2a58523112626e42899226911f01bc03980712276067c22388890f520e3c318816103fa48aa009c0f91152085c18788130ea21d643bc88070f9a0af4009838f0e2a217c431883d0fd62224447824f05363b04333843b28e93b06403830f049e0a6c43680630cce51d42948409105d223e039806f2262481408a93f69113037c06e80cf088e4f74214401380e601bc44492f505320f0c8988013111e4fdca164eb78896269c38f819f115211c486249a7823200342258e77033e269c0bd8eab81ba033c22682411d030fd44454e7d867610fa4d3c07300de269c8b84e77833e27c631a957692d30374067819f273524ae0fd907c8897112c486c0731d71219e08a886691fb166c09e48798c4221e245ac0f5007a4e0a451c11526f9219e9be88128b43204c18792e48897112c08c800d00e6033c038806f0036168431b88a311fa070c0e2890d097e22d48f0918f235a02e405b851306060c1c8d7919523120254291910d062a219a486c07320ce1dfc8d848fd823200340bf85a1089618dc31080f5007a01cc03788b500f61d5c3d0822503de07b488648b58c06560a451c44b0b4218dc08c800d02fe04bc25b80dd0052009400d809f039622d41fa81eb038217bc28d88a3097e23f425085df111523f60e5817f01ea01cc93b8501255d228e039806f114645c245ac5d310f91cf643c88c88b43112c45a873d023200340bf80f5007a01cc037807b0ea21e242d09171236221ee0e294908b430464006817f01ea00f403d87510f1201cc03788791cfa03d401e807303de16840e28eaa8e7b0464006817f01ea01cc038877f0e7a07bc43d9067208221e444d82c120aa210c1c783d311f20c3c9b4906291f3037c06e83df085122d62258119001a05fc097807300de01b493481a110f2226a43dc00d03961dfc39e81ef023205fc07a803d01ba01cc038802510f621e491488a303720f8c1ef923d24ea0c549b448a380e201cc91481ef02fe03d406f80dd004e0fd420083fb05ba))))) (q (q (q (ReplayFast.packedGroup 6 0x18c07b8813061e1d443bc844923d218bc2bf95570a2247ac8f2877f282607d48c140a9888e1ad400984bb001a00f4001819f02ee12dc03880a9238e40a415e879d01da46cc27e82c103ca470a054c0030582111c35a8003033e004c0068785015203b407b902c815312dc3ce850f09fa067c0bb811501c2033c25588130ea21de422480a9068640e436e862f0b091e7607080cf0052006c2bf85df094102a640987530ebe00f43ce80a8895700f408a902d09560af48db4343807a0454409830f0ea21d643e683430f3a40d415e809508b6530c813479d822a204c3a8877927ee1d4c3af803d004a12ac05382eb0386072415e91bb236a52cc8bd4785888e004c25d800d007a000c0cf8177022a40c425582bd2379111e0068177088d1dd60f781150eea4c443cf822503960b04829477781ea01e49ba87758892252a35ac013001a000c0cf8177088e10ae25b84bb097a00f408a807300e2258c8e5842b206e0af425591c0885710ac15e91c0885701c48e5803d00c6093c2158513058247cc8ea809508b6521440944ab849e023c07693590ea21de440394c302c612a4062829a889f0034223c11511690cf6416862c852f04bc03693b303d621f2125c5111e19078e187819b81f61ec208cc43f0c5a20b43f440778de61bec1dd4003801a04bc001829502ee01b4009806f00ee3cfc25e89f12af101de006800302f601dc036800d025e000c14a817700261fcc25c89f11f8901de08c806d000600340bd812f052a05dc00980dd019e27c47e2852500ee556412086311f8e07f40f184fd10e6070c038806d1f1e037c031802703ce10041fa8f0905ba03cc053819b1f41078e014801b28d901de125843500da000c006817b02ee04bc14a89f11f8a078c009852500e23e3c31882371f8e1edc0fe8f09089e0fbc03b8fac8497000c0bb800d025e21c20f1c003001a04bc25b938903c6171caac41e38cbe006c01383f907ee0a3a08cc06d000600340bd812f052a010c0248f0927223dfa001c013001a12dc037806d02323cfc08a81e31f8a12e42928fbf067a07f42558fad088e092c27e800300da046425b800d00de3cfc08a81e31f8a004c29284b91f7e0cf40fe84ab1f5a1ad43bd87750ebe0a5c0388f8f01be033c031877727123dfc127873708b63f0c289844f1e1203cc05487b105ce28341ae477780da01bc79f811501ba033c2cd813d0386171c2e68242849701b408c84b7001a01bc79f811503c63f14009852509723efc19e81fd09563eb435a877b0eea0a5c06e80cf0052006c25084a30b36197c2278f7f009204f40e1824b03ef177c12040038d6a1dec3ba811900da004c0f18fc509723efc006806f1e7e045425b808f000621cc78484fd03ed12ae036806f1e7e01c47c7802900360c3c07f87b1238a21cc27e84a0867b0a5c08c806d0026078c7e284b91f7e01c47c7807300de3f1c318833d095625241d88a050e4e1c947e483b70cca1be433e89f889570574500806d1f8e01bc79f80711f1e01cc1c884ab1f791ad614b811900da004c0f18fc509723efc006806f1e7e04540388f8f00e64fdc7de84491f8e18c419e815d140212ae50287270e4a3f2433289f90cfa1e14225c8371ef10a5e08c806d03c63f140098525001a01bc79f8115025e06847b4886d03de03f443c937b052d111e02482bb1efd0a5e036806f1e7e07bc0388f8f00c600943cf9323044a0c6c18a81c3038a3ef443f8fa083c701b403781191e7e00340978297088e1e0c95587fb089606847b4886d03de12ac310862f03c63f1a255c06d00de3cfc0f7801300e23e3c25b80e1019e01cc03185852aae283437695151f5a14cc07d876c8897004c0368fbf08ae01c47c784b700e618d4aab95150a6652fa223c4b701c2033c22586350afe004c0368073052e046425b844b0c6a555ca8a853301c2033c2c286ed1f5a01c47c78a0d00de3cfc006811527ee3ef47df804b01ba018c27e84471e12023c07884451d3a091c41781c30eba029a225c06d023200340378f3f022a3da40f78162888f18d40f3844504950a5e006806d00de046479f811500e23e3c009806300f23c2425584fd0a1e3f0c295845b02c23da483f877b27ee111c7de81f5052e3d52223c11900da0034037844b1e7d0586021808f022a07bc3b180ef0ec21d74988873b105e0a4c0b0444383de1d8c182d37b0ec1046608c80f701da004c25e84bb060a491c920807920a10c1608c80f501da004c25d84b701c2033c18286ed0b02161422385150885111e31a902e860b046407a80ed002612f40678073003641744fa8305271d10ae06780290036128c05d81f70c9a0b9c3bb87a504e90466006803d023201ea1e6c52b1ce904663a887790ea6004c25e800d00de10ac223811922b2045435a83cd0c62112493843cd801a004c25e806f22b2045425b87750ebe00f406e8029004a006c3d484a103ee166c82e813d079a070c3ce47a981ba009427e851320ba029c0e181c90f3b092c21e91a68d6b003400984bd00de456408a807124361d4c3ba8751007a12dc0318029003649bc04a845b29861d9c90192352712197c2cd84a3027a070c3ce851a823310ac22387511002004c25b80e1019e01c403786b5226e18d42c295570dba1bb48ae811922911ad625b87510ef2003400980e1019e01c403781150c6a) (ReplayFast.packedGroup 6 0x1b4318844d0482070c0ed83ff014e0f643b0838f26224c5c0b481fd1ebd031e25b93c68153004c00680030152031c0b0813d0a4a15240cf807100da092c4278f631f2e21e404a829305823e32149c06d00e2067c7b181ef02ee045401281630f624c4418882fb0f3e3e4411281c3038a52cc7a7424b8ba6004c00680030152031c0b0813d0a4a067c0bb811500c617342ec81e303de03f443c816310ee280498889930f621e7c187822704471d2c38d41e3896e00a400d84a109fa149408a806d00c63dc404a845b27123d84024824f0032202c270419b849e4fc209ec19f02ee045425b807100da018c014801b0336023c02182231fce3e647b9852b08b607bc0e580ef03c613f4250859b027a55b43b987790e660a4c4234223833612dc0cf817700da1e7427e81e31ce508663b1852b08b61d743f684e083c7010c08a84428337067c0bb811500e201b40f180791e223bfc78180950a560b040cd8f0683c7067c0368f7303c60b047db41e380da3f9c295809500e23e640bb81150335058606384b70052006c0b085cd0941058610c80c70a2612dc0b080a90006067c03681e3011e3c4c77f88790ba621da0f1c0c70a2613f425b81610152000c0cf8013001a01b40f18f731ece3bfc29280ff044607f40fa8f751e9a17bcac14223808601b40388f63061e018c97882ef0f51078e063851309fa12dc0b080a902ee003408a801300e201b40f18f131e063c1c292819b861e066a0f1c1ef02ee003408a81e282c3143c3ce40c78152000c0cf8177001a045400984b701c2033c036821906861124223822303de031c2bf84fd0a22058478681e383960c143b24161896e0384067857f0a2213f40f7811500da115c02581610a6612ac3af87632aae3c5a0b0c0e1019e15fc28881ef00e201b40b08f031e0e0c3c07d956c82c30384067857f09fa07bc038806d00c603bc0b0956d1f1a0c4caab8f9c818f05dc0cf84490446031c08a86210c5e177c1cc84570096092c0f7806d09fa14440f180c30a62011c78a41e380e201b403181e31f1a058478341e383de0454038806d01f6011c78181e31e29092e067801b28c2092a1ccc1ef00e201b47c98fb11fba0c3c07d85310f61092e070802909ee13d422086530e8a18ec47c85f1073e0e6437e4223818e045425b80cf00e201b400d8f631ece0c3c111862f1eea07f429887b1296e1444a30422380da110407080df01ba033c2bf95570a223ddc29986b52b060f7c47c85ef085e0e7c39440c7822a12dc036822308ae1e9406380c30a6614c49a281630f021f7c3b387b704963ddc2058f748f6f01b47dd840b1f71092e038806d086e092c1138f9d0c42555a3b3c06d1faa3f4c205c62f2aad092e1c8840a8447045425b80e1019e01b47b68fb11f9607bc07d8437268a089c11186210396092c2bf4447802602a41a184490432000c0cf8177001a0454038806d00c6111c3b3852b08b61e947c98f6d1f623f2c18781ef01f656323d2c11500e201b4031804b0f4a3d8c7b593f70ef61cdc12787a9857a3d823d2c04b022a01c403680630f4a3ebc7c693f70ef61cdc127948e8f4b012c08a807100da1e947c8831103351e9607d81ef022a01b4031830f26464c3439d8391049e0af47c04767896e01c403680631ee23e5c7da8fcf03de03ec187843707224d14113930d0c4214ccaab8fe8888f004c054834308920864001819f02ee003408a807100da018c01384471ee23e5c7ec8fb503de115c02580fb09561e2c3af87370ece093c7d38f850f4a51bc43d8f5a8f4b0b9c180940d1e211e161ee82fe888f000c00980a90686086400680df01ba14ac2208785088e033c00d83f32a851e16224819f02ee045425b80e1019e01c4036851d0afe177c3c28f931f620c3c7b6819b83de066a3c2c51d08821d141e388f88e8b04bc03693b303d6231423b88c08d6b01b40388f631ece3d34a5b830f03ea55b20f1c1fd03c51126048808f0126037c06e806d004a009c2248efd1e0a0f8c16e8401037111260488095019e01b400d877f28c214447ad43438152004c0368343011e02440ca877f1eba12e47ab4343802602a40f28003033e10c40f78177001a04549a284ab0d6a000c0cf80a9086201b410c8013028a03ec0f781770a4a21e422482270dba0d0a35ac06d00c63f6c22b804b0e6e093c7c344ab8ef6058a224c013015207940368219028a0c3c001819f086203ec0f78177001a04540678063004a006c25c852510f2112421b8fcb095608940e181c51eae52cc7d1809303961d140ca84fd0171112607d81ef268a089a1a1c06d0152086400981450006067c2188437068606540f2830f01f607bc0bb800d019e018c012801b089212e443c8fcb095608940e181c5016e3d5c17394b31f46094c16587bb298d12ae0f78115268911260cf8431086e079418780fb03de05dc0368fd12ada10d406f80dd00da3ea4223c3c708510d0e00980a903ca01b410c8145061e000c0cf843101f607bc0bb800d022a018c047804303964d14112822310f210d421b8fdb1fa2115c1a1882f02c21dcc23b813c868701b406f80dd0a6614c47f68feb298a4e2c337866d073216c437e42198582000a0f2c07100da08647c940a98006067c0bb8013001a12dc25d86b5088e02a403c81e5058247420f2c07100f2471c08a80e1019e)) (q (ReplayFast.packedGroup 6 0x30415e9133224655ac07a93590ea21d4c3af8145100e01bc038913d049e0c3c14d84a9018a40543bf91110122045ca6140c58396152a060c03d00de12dc07080cf00e216142bf8e770dba13f40608079018a445c80182c1057a03b488c911505de0c3ca3b81d6818b12dc03c80e1019e15fc27e82c1057a555c062817f01ea00f4038806f00f61d443a988070ebe1d8c8038f89203103160bf803d00e201bc80291270ee244aa060c0e1019e161436e806f1cee037c038911f227203d40bf82c12aae452c8b6830f102619943a88759100e1f34993881710ca450c897878522bd02a60238003002600340548195097600f4317863501be0374038806f034e031406081e302fe07b40f881f32226458c89f82bd07be11042149135071e4bd20f1c0c1018a01bc06f80dd00e2009488f9117224a01e438f82c1057a07e40ff900322324454881911d07be110421481b9071e070c97a81770f21069e25d803d0c5e18d4037807100c6069c88f9117224a01e416085312006446404780ed061e1da4417875f0e8e1d4403d82bd222a093c177854b026a09ca0d3c4bb0c5e01c4037806301ea05fc0d381e303ca45ac89c900f0a620b043bf914b22160c3c409809125c90796037807100c601e42879007202e404c1608531012a168480541e3819e01bc014801b28c251b480741a782fe03d401e8621039615320cac0a90c5e18d4037806d008e004c0068f351e9222940d38449032a3bea0d3c53100de01b4067801b00f251843bf8f4109fa144479984571e8a045c0e284e12602069a0cac06f00da011c0548013000618d43178f49114a14c479a800d008603bc0e5813d80da01bc0388f3900c60b0479e830f0ed21d7c2a582bd1e6d02a600685d3015210041fe85c72a6902a6023813d096e004c054806f00da3d1c001800d05823cf40388f39057a3cdc127804901fe0c3c2928029003602ec77d82ef28da171c27e84a503ae19340b1c7610f4e09d205dc15f019e01bc036806300361dfc05d80b71e66144c0f381171e8a3cd422d81ed0e71057e06f806f00da009c049808f01223cec77d8f3306060f8c16e41458582453a09ec04700de004c25e8e9e815301bc33f84bb097a45a2023c01300e6011c09e84bb097a0514054816312c618c44e581fd02bd058e0018013027a12ec25e8047028a01c4910800d02f6219c4dd40a98006004c09e84bd0e3e00340bd80a91d262184416844f044d05160018e77015200340238003025e12dc0b180a9001a04f40bd886d002612ec01e8047022a000c03886210c5e05140f780f502be488c43387770ee9057e310800d027a05ec00981150a62208a0a2c07100c647a48e381fd0a620b047cd91d0827b011c054800d022a000c009812f096e033c038806d003604f40bc871f0496051431a862f1eda0b047b189fd08ae012c7b3830f08920654a30857310d6057a0cac06d0c6a078a0a2c06d0026011c0068003015204f40bc824b086218c40a28fdd09723faa0a2c00d0026000c0548047027a05e421881150e3e14c40fe81e501ba033c03682c1089a05141208969061e0ffc0ca83d9011e03c49af40b983b202e20f1c1e31dfd092e09784b702c71c7c166413d808e02a4001800d096e04f49e3812f1ce104f6054813d0ba222a209ec0a9008e003408a8013027a12e4292862100da225c3018fdd03fa208a09ec0a90e36217c3fe84c3115e02a42e3889508f6227c023860b13fa058c33040478152000c0068471008e1c7c09e817911521ffc09e80f5001a00f40bc8fde827b02a409e824b2aee171c0238471001a05ec26187fd10be000c38f80a901ba033c22687150482275c1ff81391275092e001813d01523aaa09ec0030e3e011c23880a900260034014801b027a22a438a885f10c21ff441684c3044e51b4215850f20bd089e316889a827b12dc09780e1019e01c4036806302f63d8c7b9807905823bfc7b38043296e078c2bf84fd0279078e03680711ec6018c310862f1e5e07f429885fe83370cf44304163800600341c28e812a6905863a78718818f206c2ce404781520034014801b018e05e443c889b28da0034063817910f203f40f784fd02c2010c0234161800613f4054800d018e05e4436887901fa07bc0098525097a045403681630f621e0c98888190f3e158c1128227038a0ce41608f530efe3c1a063c0a9018e55dc00984bd00da39ca063c0c70026000c00681610006004c25e806d089a25a473741618052006ca3684bd00da058402487a882c301b425e8eff0a263dc422d84fd00e23d8c25b871f0a4a152408a81610fde078a0b0c09500da01c47b182c11ece0c3c07f862102be1b742b1907f1029057e03680711ec6018c34e8663057a066c7b040c7801a004c00180a901e6010c25e807100da031c0af84fd2aee3d8c16082bd1ece3d84187816105de075c36e947682c312f403680711ec603cc0319589027b04f43d4415f896e031c014800d0026000c0548043022a006c251864d011e12f4038806d2aee3d8c32f82c11ec23d9c127830f05de09d43d18807298612a414d40c7801a004c00180a90b8e031a09ec24f061e075c19f876102be0ee2063c0f30086027c25e8549096e0454014801b094a1284063871f0cb204f409786370b6216e430186fd2b060df40f59533052d04f627e80dd019e) (q (ReplayFast.packedGroup 6 0x3dd630989e69ee30cec1114f6b804602c424d88769ecf05847034f61812e027406680db29ad3d7e00188909ebb15dc28d4f5b8c7e09f43304f598aae156463544f989f23d5e2a0854313593d4e2c4887e9e9f0db41b780369e9b18fc1324f4b8ab24a1a43bc8770a393d2628e81070b093d1e19d84389e8b103c3964f4386da18fc37e4f418aae154c6da4dc58aae154c6e24f3d8576198279dc12f0ef93ce6202872e9e6f04ec1bb4f338d261282798c33b0ab20bf2797c42b03a93cb609d821f0ee70cec3b94f2b82aa3ca61228e8c9e1753d45d64e5da616544c9434cb380aa02da34ac1750b890f6e34a8cb30e124f941ed4cb38d2a38fa56dc21f0c4d1a5634a8adb0bba0fbc34a8adb07e6162c2fa81b5116a0ebc78585730c6e177c12081030a3e11c424b8e5d197a27046594e5d9cba1c5442c88330f9e3ca45d0930b160d3ca6791930b1e4f53bc52f4f23a9de2b92790c21d039d2b6e34b86950b1617d4790870915b5397672e89a718593c8634a83ef075e394465f858b0bea068c6cd8e6b175a1c6c42c87930e6604d42e68af09e3f0d2c1634f1b80aa041405b4f198aa6189278bc21f0ee10f6e27d872d07b61f8278ac3672a593c4e09a842b03a53c4602e84a29e1f04bc1bb4f0d81465062322c70d0df90a8e151864504c93c2e78584f7006a00a401185df08853c2e06a853703ee18da781c471025e16ba77fc58b00be3ade02d85ae8d2b1a5475b8e009dfb0d9c38286fc9df709bc7044ef9866a088a760c36707d93ade34b86951c7a1a5464f83f51d571dfca6c4e9d8272167a749c47b0b393a0602f84a49cef11f4a2c4e75826e29f2737c6f30e591a567378694904b209442b4e6f8e12397e1398adb87be1cb2506c26f2a39280639787290de60f7c2fa49fd880a4b5a34ace1f07ea1a545d649f98e1e0eda34ac9f90d2a1a2c73549f9a9ea32fa34ac69513ce2eb24fac26f262527c634c8c7a8d2b0fcc65f94f51cbe30bc137813b1cd60dec09d87a508f61a546e449cb8ae618da4ddc35926e126e610f821b14e526b637f8728934f09bcac3499384de261ea2e865492d30fd4590496380ae02fa4a5c26f06e9207e137847d103d2526051850a91fb1a5c73548f988da192a469c13b10f123261338374918313dc3b2c5370ec922d62cc81b70be9229629b84f68f4b1e943ea48a388fa270244dc41f11271c2c39648898aa6141a29fc4650a7e13da43fc7090df921f629b858490f7087c10d8ada90f34b6438c487789f614dc28f4443813a00dc0a884428e8b1d145a84873843e291a438c499285d21be1e183b090db04740a8486b843e21a62ac862c90cf000c4da4865800626c2427c20b085d211e019802302ad21062c98036904711b427d4813883e204a40ac70d0cf9204e38587308b47168c405c81d10712006383867c8fff082409181ba8ff7099c23886608fe7043c2c247d184ce4c4a3dbc7d106ed1ec62a187a98fc213ea3d3c13b043e07523d2c81d0b451e7e42486e08f3b1c7c7b44791a9523c923c2c13b027229323c1c03706de1e062ca86fc8eff04ec5c647778b2a05c4a264775827604e451d477386ee51ac21f47718c6610fa3b3c5690ecb150c377476381c609223b0c48f0cc10a3624d828d0cc11d6610080e88e9f04e409d8a428e97000c48c4745843a2a7a39ec003117d1ce600189ac8e6b000c4ce4733843e073a36bc221146d0c9e12d832705c91b4e37f872c8da304ec35ad4e50b4919fe10082468cf30cac36b456181f21582329c5bd292917fe03492ec8bdb03e4aaa45a181e24d0a24ac4790929075e02281d68a470c8ca5842cb862e0b2a0afc52302bd02ee10680ba80270414009456380861d8a219c20f0865153619786788a97081c9e644e180ce211a26ac0ed108112ae33288d2844f0834113445b86521e1222cc6a12581113e193928c8893015c14744478d0a1a6425a444388be16ba218c1b10bed10ae96383768817155c31243c184de0bda1dcc85b0e2d0ebe0d881e2873f024c047826f07330bdc1c2c7bf06fb4b141ba434386ce0eca19fc4152a8d0cf6384872a860b040c9c742fd8dca0beea4c871a84eb03dc13a429b8df60eda14bc10701790a4e2a1832b0d461b5213ac3c10e6909ce309896a8497016c0ac40c580760312113c12b0bd90866127831b05310796028811b030e054a0f1c58b0be9069e106815a832b191401b415f88b213fc27041458ce2553a09ec10b09b6022a08bc25b2579031607693d500f5030621793ed085102ee2a085ef0c3d02a632384ed0d4d01e604e806f075e0e9c12f86fd08da00da023c6d101ce1b4a009c2fd001b016405b400b80a6135404540038152011c0018013001a12dc07080cf00e201bc036908100f211c425d804b0cfe3ce479a857f0582555c27e8f3d1e9603ec187853301761dfc2888f331e8a045c0e281ed001502ee036806f00e23ce41608f3d061e3cd407d84fd02be018c77d851d039621a409e8f33114a560c2f78f4880f3000c054908100de01b40238013001a12dc07080cf01823cd47a080bb1e8e15fc03c84fd0a1e3bec7a28043043102ee036804700de01c479c800300260034292887901fa0af479b8049049e0b0479e830f018a3bec3bf80bb1e6610040e288c8818b21e400681cb05de439c39e40c1a10201bc097803d097a) (ReplayFast.packedGroup 6 0x27404d86ac9f3f0fbca674f7b9e0a3dec1778f9ea3e700d401983708023125c0089446a3e300cc2cb91638bf2458c2f951ef813602749da427f8c7e09fca2351eb8c264e528f4c13106ed1f1617c87c50ca9479e9a484d4a3cb479403d429185220b1a8f2c11525ee05928f1c11502c9478612783748b03144408385370b01477e6d3813b16c1475615482c696d304ec5b451d38c364f928e8cb8502722c928e6c17500620aa2065c0ff0195471632086c50d51470e19d8fd688d711ac2f584fa834f17e40d385f2a377532c16f465788721ac4a87444b8896195a8dbc021275d46d6133928aa367042412147818f0200da873c54721cd46c636289aca35f13bc21851ad8e12187439651258b2242120f6c1f503da07e489251ab81ee03ec07f8f72a33b08ac20a954708a608e4510501f935a4de49654163a33a058c80f519f8ae6145a8cec1cb203d4656076807ea31f011c36a85470e59463619582e4a3034394396501fa05e071480f416383924602022c04505de058c0eb407d807e01f28c4c03102a146168138150a307532c16e517d84160fa49f9517b8a82552a8b6d4cb257d45ae18d882ea2cb03440728580a2bb007c8ae5163841a06e28b0c05f006e122c8a1501d8126024480e515f8cba450a065c3130195457601984a2a2af01140534d8f8d36013a5cec109040609225acc05125612b8e0288156949b29346c78aa7043a2d62526ca4d173a086c5714a4d8442087c526514d8a6a14a4312439780ce01a41cb514b89de17e28a2c6070be9450e02f828ea27f04dc2d24f8b8dee17d42fc846d1f1544f62a084f4a2771b84a89864ea2731614274851c845708ac89bc41308a544d607f852725d544ce02f908a8e831444a3140058c264ffa000c091000200143a04275861e09d2898c201037107660ec820103720094a08512f80ca4d8a893c2e105ba098c353511d83fa05a2270c563281e138233cc6a30cf1446631d86a8a22b27f4377480980e201b400d802706ae202416351138d721aa2888c4051f05442e07b807ea20717f431351018c8224c287fd2c7039d281650287090b92219a502c7090e06281451850fd82761692502c70912821c244ee87090e3221643e7800306ee04e445785d71369278650289e11f1f1c24039806f0b22184c2e247b380e201bc37c86f1076d13067c786651f81086612787b3043105e60bc84c0908b02d428e41d781e2075a2f6c45f295900560be85ed097a4aac4228015000a501287dc05d256e054a87cc6ff0e520cc436950f785f61b8287ac05101150d361a686eea1e7017425050f18c1e18da877c10f266943b619d8fd7261543ae11f90e4a1d304d43be4a218d822882873c3252955439620c841701d1437630386368cfb1aa4227867ca1ab025c04e851ca1a7026404e85f8a1a3129c9f48516a19f05c41db42ad876a0ab41dd50158132025c06680d72029433637d944aa1931bcc37a812c8f0341543c050c7815a146a862c2a104c942fe1db83b5054a10ba3c5c78b0ea542f6109842e8ec7034c3b150bb80ba055a85bc20503d53e663888f98a0bf417c37743a187421bf285ac60312d542ceabe8f692b0a3c92858c58b0bf2077c2d750af891616342d750ada45e54348fc508b813a422a855d0552151401e0d79006a1531644a9550a7a6fe17da84fc321064a1aa284ec32105b915fe068857ea12f0824847c12302e9423610581c0a117117c01b508988be1d9427a508588d613d2840c3310db541fe1af952aa0f316640d7907920fb3e2c2fc50798be617d427b81af255141de0d585f4a0eb154c2865073807a01f2837c1270df941b62d885b9254d1e063888780a0d71ab435e82dca0d30d8c1b28036a0ab0da482a500f80e2037c807506580b24e12831c5c10b6a1bf20b5c16b0341417e06980d50db541561b58036a0a70884820c5530c5940fe388859506d61bf281cc71125b940d605a851aa06705b41d85031a89e17a2816c173289940a66e685531bf1409e08f81210df9405e06a80e50491405612481eaa01f01bc06e842f0761401e2cc85f4a007321c2a98c769b4315647a08da09fff165c27b44e58a3646ac27292a49ffb0df43df82f291cf000c4734ffb836217e27fcc2a1076d3fde23889c09feb107c9f14ff38d624d727f8c40f27c53fbe30189e69fdb04e4a944feb986209bc6604fe98f7a0bda50eca1d0e5115d62ba856701d1190e38686fd032b190c0ca4fe7890e16ba7f2c27b050e00da7c2c7111f093f8e3de87e29fc3164ca3d4fdf8c361ca27eecf751c793f6e2fe86b10e613f6623c89c09faf20ec41987eb109210e47d186e29fab04e41bb4835906a20a27c0c33b1f013f4e3f18e7c8f8b1f1441d4fd1a8ca21227e7c33b10a7214c3724fcd8ab250fa3cfc5592a361e7a7e5d2cb0a8e1b4a7ddc0210062055a7dcc1b129c53edea2885069f6b15542834fb380aa055a7d8c1390d693ebe21687e68aff03942bf45838b060444073835c9f570cac19e4fa990a218927d2c7070e553e8e358840525953e762c9887e9f37000c4d74f998b261bf27cbc2210c4d3e566eb85591b3d214641688509f27155c2a98daa9f230cec3714f8d84e639aa7c5c54109ed3e2642f883d0cd13e1e2a485fd0c493e161e392dc9f0717f43964f81844210fa7bcc7091e893dde01080350941)))) (q (q (ReplayFast.packedGroup 6 0x180c8988636a44f2e8c65a8e1529ea3982912c5bb27fa25aa8f8ce1929ea2e9a8e9c1a3288946562c8861323d609cc38489fb27fa1714a9186c50a7d457e35c91ea9b43368477550f78c36525a83cc129037d4076236922c87230c6c1c841ef83de4d527d5c4eb23e131d60188c74997b04449124b598a4a489a266c19909991bae08886ea830f061c5ac4cbb84b2457a5cec03b2329062e0c58b9c8e8314dc3a046798a8619e2115c3c5045532a638491d29927023c80e4c75803e41e2631c4171f5502e608180b897830fd4200909c9643016422f8513094529de19586a328410a6e379829a935726ac934487390e608741108b5290e721cc55049338b0e4b7a371cbc1197a1b8c202893326f64e1a371ccbf0e121b8c3964933926632a49bd8c63043e32ec59049699066547a371c613193d0ce619c86b30dc5067e5e08cbd126632a49c48c9329b2313c38a8861105a25a442c881b0b3a18b41fa8b21026e29dc2ac8c7521ee4e2c0cf819d1cf54e2e26e8e7292d34dec63189331952087c4b44119843e04629c4d3890b9a29da9c4cbc1197a24cc654937b18c6088438d8861105a17244348c74a70b17e40f0851a97832f0465dc3f5189d2f065e085d518e92f0634b8cbb26f6318c4998ca91642087c2ac862d1056313c21683f317814dee65f8709193e50946275379aa3650da87bd0f7097e31d42e48c930e36216440d8c4f07ea2c8409b859ea1ef12fc63a85d714ed2f069438bc092674de44994c85a9361c5a4e5c639288d24d609b94d8926732fc9bd89cb197643dc2a486370b9e4f8c63a8555190a4e142028217126624d48759387a85a318a9c2c7b5193d4e0e202942ca1ef272c65d935d0d6243da9bfd3e324e24d729bec54326b9272e4e585c71925272e4e5937b8ba232f24e5c9cb190a173c63a84770ba629dc9bc8cbf126624d4384871910b2206c2d28c9f026e42d459081ab1439272e9bc8c4f139615cc1f983db233e146c02c81032a85202e405864ea6f3182c65f53718276073a9b7c49f094a016428d52258a7a48929b6c6190bee17cc10586f30e614dae9b580e90c3246029b5c61727bd41de30a9076a6d304941b8536389de069c2cc815300ba0154a8c531b8d5a1a9c19586d8a28316b48a051298c6a4c6a802d129200a4022233d1f308cd4d8616d8264a6bf16ec3695349858e0cb619682a88dbf1ac436f9348a6b3184c9abc59128814d26a888730a68b09bca325343a4f21bdc8a55341a63e1ab2269c4d3093d4cde26b857ca66b1a2443340158a4a0052998c13502722d2a993d2af0c964b0c01081508603162c27781a70b5d0b7e31d9279247a546412a805706020b7a992d0e5235a2882990c7070c1a1b363668728a2cf54248b3514180ba211c2525129813e401489482ef228142b604f82eb21594c76010803102a54c3e19693c898db31cc635847d18d94c3602e93b887130e24a495309820602f2982c6b9067d4c06383872ca5f74e5c39652f999f60884672524da49a1494ac752f7854240e2420c12110814bce1e382a5082240ca978c6b9067936866d08f411bc13ede2a98fb7208118263049076a5db00d416e82e3065602a2975c4ef27b54ba63249278a5cb0fa411352dd8aae1b8296cc6b90e551aee35e86baa5af12642d752c786be0efc0a3838ca5830d7c1df8a22a57b0d7c1df9038a563147c28d845f09f54abe019802302a14a8e09b813916394a6e94d813702722c8a94dcb83026a325294cd29716fa04d46465297826e04e458d5159a2b2437c0bd8fc4a19b4334a26443d87f610f2946c6410c761a721c2c111252d0bc61c282f0a4ff1ac488c42d585aa1ab293ed519090e49ee01b864905b649e627786ac85bf02dc069810725760b7a93bc5170a3a49d608380b6a4e7149c0ff882ea4e30cc4a57526782ee0554859524981f64922266c051099942de10590b68dd70c94375835c8b8316d42e0825ea4ab01648455253808e1b642a186aca4a3010425f9220a49f01943b5524d897a4882925c07301d200bc25a524986264c8a12ec25d074e0aa291ec63b0cc1051633884c7028a1a742348660a46f07cca5d522b822248aa91ad52f266d0e461c88298a46317d427d467b8e421bf233bc6770cf61bf2917c3f3022e0fb2916c5430d3e52f21d0c36b024e0e82915c325266948a6011808aa44f12e49e052258dd61612897c0f9225d488e04983172645205e9b3947e8ff312c433287f925e6205a910c0f900fd11ae2a0846a8963199422b85330961209631885c48f1b4c5c3c694908cdf19bca70466b8e2e2094335416382c653ea895cd411382353a805c5bd0b661bf2802d00505da0ba48055005a00a0bac895521f8f0a2b3290ed0552895486e90d921d15fe04e457a521d826a04dc5dc521b94ae28d409d8a4ea42f01740ac4e75841604b23c2c7851cea2c9a90ac6fd07ca1ab2909c61f214e03a2908c1290371483608590f4a4170fdc1fd8154a413008401a84a48c8b162432252078aae18b2902c0a3027607528fec49721a947ee8568ebd05d20bb4828479ba1be429486590c301fe1e6a853c0db01ae027404c90a6a1470bb417590a2a1af10549f146af813a026c3574f7d814614327bdc17b21ad3c1e7b0848f21a93c067bd8f7d1e020ba47834f7d85d60bb47be51f78136026420f8ec0a3eb) (q (ReplayFast.packedGroup 6 0x231446d89b52a6a53624dac3f1117126c6039806d1d72493c73948018006470c400497d8df616ba400c0df0f6620041ec89b50e22171c00189b10e32218441687b300e601bc4f0897d0b12440c2e249b5800620044d887b30e963d7ca7c873492b3180ca9148018e3e037a39cd33510021a2439c462b844218aa4abc3f312b122be1f98956912f101490c48678b9e27823d9c5d70f65037e06f87b30bae22bc7c7889681bf037c0bb87b3004a006c43381570b9e556206fc86701be27747c789c681bf037c4da8295025e536206fc0df13d727ac7c78a30936b037406781772939219e2e487b3800626847c789b4850301bc03681a121663d7a06fc0df00de01c414d87b31dfa000c34d895081bf037c34d886681bf1a4434b869b130a037c067807100da000c7cd89a905020b1c1ae83f30dfe037497d85fd0ba205728e1c3f112a10a06133865110761f5c1ba874b0502470c473480180e601c432086c51001265e4e986f7288126164cb8f8f1309501e37e83eb2305501635386ad0656460aa01d40319ea155c68054038aa6156468853258ad215dc9094fa39f4610e28bbcf430f0545be99290e50679414620f92d88eb302643ac40cb8a52032a079c0f320ba03fc82840f381e203cc9235023811e025481145eb8bd61504842442f81ae0fc42174f99a51216ba3c0cf990f0114ae295916f0a5a45ca295c5310a5645da8bac6fd22cf16642cb8036a02754248b390130a0a45d290bc5fd08151b1e31d86c72635092e12592170cc14ffe07284f4a71f18ec9c7478b8af61bba0d2c1a50f164f32262c4c5094d4fee94286a89ef73dec7de509ba1360fb29fbc44f25de0eca9b2c09126c9484610583e724214c1e07b8065062614cc98353f181a6039ca3453e581a203942c24f87a5763e1ca2053dd87b627ea9ecc3a90659292694d8a49027629e2851d0a31d05181630285f6a1cf1cac873872ca7af129c29f93d58c82402a9e6c03d01ea05fc03d420382ea080c8ee430d81260c3499153cb822216129e3c093011e412a9e2c47d0b4653f29d4c51b001a145a9c7c2850cc14a662a490dca18b0b4c32490c4a20b1c2c303872c9477192413240afa71e02bc51d9104a2231f3c8884a3b815e10041f98b3b07e6172c0578d1707fa10042e585d902aa4ea409d93c52532087c1fc8a3b1e514f160578a3b07e634929dec70908ba43dc25a53bb8aae1b929d9c16d078e512a98ac31103af075c98a87aaa71f4ea49c7877ca0f31cb441685fd15b540b6362940a8ceb115c92641bf840a46b2095c1bf025600cc3889079037a1ffc072820d205a082c33a84b4a5a7415401b86492a592a5e5a48135152d444641387e304424b4c8888626a7631014978538f87e61004057938f0b9a4ea459d90e915154ea61f983fd015e31229c7c3f307fa02bc624938f07e602bc200813b16754e3e1f980af1a2d28e662385d714714e36247923ca43f1de40bc4add840a4bea3c2c785243e2b745c3537180560542981c6f90dee4b260b8812ca53302bc1f983f919d51b1e363940aa17f036482a90bea43b31545a3813b1a4528ee2e98a3aa3a351f49cc428384f20a0c01b518ba56e485a85fc71126064872560d299158204ec538500fa01e28e4533500f826a04dc6234a3b9476171c2e880af07fa0fcc8078c49217e04eca6c80af220b0fcc69650bfa17e10149f18d22a17f2b0410d81350f6d403e20080af1ea30fcc59d4a3b8b8e1744057840107fa0fe47a88b4b16ae2c4ca7c8a3a9ea3171c62e8f5129ea35aa7a8c5d11b05325e09d842b26e12b7609a8c9886070c0c8e88137026a325a181cacb149604ec53d42e584ce353c9458d40815f0fe41f983fd080202cc62a8b4707f20fcc20080b3015e0c0c17290e90b9a2a52181c3f907e60ff420080af01664ea462a42e59a9e02ce30982730e1202ca057c40107e60fe438185d1015e184c13980b38e5a11b49c640af87e60ff462a83f907e6100405785cb1a4633cc5a38591027610ac68a8d3706ee087c39987d50f4a07540d1882d0a0a54442fa40af8d220fe41f983fd08021a6c05785d10bb209142e581550e3e48943da8fab0e06164434395230bfa18540ae830315ba4d6c0598f512166013c15f82b70612532c32582e50dfa007c1b840b3a1a60fcc1fc80b3217d3d462ec83f315290c0e90892c9037102be2e885cb0f6a1c0c2c890d308020fcca20914b09de17f430a92110372057437e801f0c764ee4a8c92bb060602bc35586bb0b09210e8c8917f231644144218f5081670fe41f9900f08023eac2779055271e02cc1418308a75f2deca7a8dda9f17198491e8f8a8cef329c58f821f18c119d633b83ba88db1c442c8861323d609cc3969355084a109c2f9854327fa11b434f81b9289a00c432986750c961a3436a53a9968e348ca7a8d4e967b088410d8b3c94734ea459c813914714ea609d813515114e869d08d1ea72f4e5c37153a1968604ec628539b843e04ec3db5397968204ec68e53919a363cdc59f538fa8720c9c1d8538d84164bea172c309058e0b94069808aa71745742d7520f86360c5c9074add868e0d44909487390e636245cb821b15b94e2656f8aa3043e292251eca3d169208845b05387a50a0aa41979118a6f754ec2f953558b22184c13987090e5a21fc1059210a5bf4894a91522da16a) (ReplayFast.packedGroup 6 0x1c643f5812f10b216bc40684710c26009a036ccff19f253d49898719166a099c42c881b0b3a11c491e8cfd08fa27d467a8bcf016a5462014c5cd19ed009e67c858b19fe34144fd944109be33d4283854928061ae488a9218804b17446818a8529f2171c67b401b87ea005e2008bce800f4b543164003800e1744001800702ba17f400b807300de1c0c2e285911341005e2ea8006801309bc7e84007804e001c1fb801b004a005c0a88009000e00a445488db127604d4432806d08a2173c4f0821d1d1901b606e80cf052a173c12140298052005c7af85c90052005c0368884805300a44a08f8f124900a603885c9005101c600b806daa6a1df200bc00707a6173400b85d70e69005e00b85cd0bae1c5442c881b02ae167a00bc5d710c9002600383fb002e002426b818110ca3d7c3a58029a1d21cf200bc00909ae06042a48007004e005c10b823d13c250f4432401780520384067806f00da068450d80170b0900a61e98006804f0fec0034009830227ac01480090e2e216440d85c9124216742388693125a11f448e86e325762492004c02913d6060c38b88590b921f3c2688009139a252c4ab88ec80131c5c42c81850f9e001c038806d0036009c00481fb095e0a3c16383d3045e3f5444f422f929623cc95d890683f726f44a588af11d100260038e7703f6099c1f7800883f7001c038806d058e0f4ca7c889e830b1c5c42c87cf030a1a4c38b88590f9e233c4a588b107e622e20c2c37529de3cdc13385c9000e01c4036889507a60b1a0c1c6930053060c2e38183000e01cc03789e1030a21941e58a050e9616242e285fd1e76000c00383d31ebe0f2c3a590e9117e1c64430882d0b5e00a424b8401135227d447340298052006c4cc84a308161a3c4d74185830606142e695770501061643281830006173409789e101ba033c038806d11220b1c133871910b21f3c1bc874b029a090c45f821d1d69060e4328183000e000c1e983cb1ebe246487489a10e7a25447f785e883072194003807100da0fec001899d117e0b1c0c0826711a624620c0c3f7000d055e0018007025e0a04117894707ee1d2a06fc5fd0a924ae2061c40b25ba02e62fe86b10e5102967b48fc70c463f1203fc1372789018e05182f8802f001c1fc83f7101100269458964800f001c3d9888b07ea1202003c8010b9e261446289e104420294061898513c2088406e87b3019e0924400806d000e13447b64007930a278411080dd0f66033c124807f0902070c001817b002e001c3d187470fe21e243a98b9d0012426481b81dd2922461a004c8010b921ecc06f800300e600949108009007e018c84a8389237d018e29284ac802f01fc0bd88010b9226144f0822101ba1ecc067824901722314001807300da018c012801b06e6055c3db877129b2425484c81fb063646ac43a85250ed5001e03f817b100217244c289e1044203743d980cf049202e406f8003004a24340c08017000e093c9269099071247020c0c9e101ba1ecc0678249130a088406188010b9201fc0bd80df004a06040c1838909a2424a0c1c80109a246f20c0c0c3118a00fc4e08276818726144f0822101ba1ecc0678249017201fc462880101be01cc03680250e36218c3f580c31ede47b40bd9251212a1d4440385c9071246fc12783910875030e4c288c500da1c6c43187eb10c220b43c389e1044203743d980cf049202e403f80c31ee6061408a8b590fee4aac7cb88d72239030e0208457130a231438d8861105a27841108003249a18b205cc7b30006261406e80cf00e601c403689b113c2092411091c91ec602e48e580c3238e010433a40c389a2200205cc9e1118a02962a4943c80ff01c4037807f10021ecc06e80cf0ac202e488b407f930a20044338275018603240c180a5118a1c4c24087b301be000c2b288610f0e060401e807f0ea2201c14e838f07fe0f622b2c715118909d60c180a5118a1ecc00180dd019e01cc03785611362092489082750e324d344c24561930a219c4004183930a200443388010f660374067806f00da3cd405cc5cf04910296400898510ce23144c2871910c61fac430878710be10b424081c30f66000c06e80cf00e601bc031801b0302060c01e87392242092499686310c4245c48b980f90a4e48842b087510ea61d6c27e875f1032159473e80a5067240449b280b922191ce606e87b3019e037c462871910c21e1c0c18181007a26d41248631265a2004001806f09a21ce48bc91690a620b048a7910b0ea21fc49e0473981ba1ecc06788c5130a1c6443087870306060401e8665136a09243108631265a218c3f5885f085a12040e18739000601bc00d80f90a4a48842b087510ea61d6c27e93330ebe20642b286dd1cfa029419c8855202602e44eb89c7225d275e04a8091221d271e462898500de4e0c884485590aa01bc4e381e72031271e037829303ce40224dac801000601bc26b84d1224619d488f49b18b9e2002433c22110cd231640085d513d5120640087b30006261406e80cf00e601b4012801b048217542e485cf02a62784462821f136222a44eb81371e3a425434984d709a2284c84c909308ea120492649b19002173c4f088c5130a087c06e80cf0f66090400187710e32216443088630f2620b43f5941d15b618b421d852701fe0c440ff89b0918b20042e485d50f66))) (q (ReplayFast.packedGroup 6 0x9bc3e2401b813e0b24a15400783f6033c036801b000e36a405a8d59002e10140c086e3038a36ec9cd82f8838b17440fd400783f61a5c0678613000d067600183f523de18ec12482de800f07ec37f80cf002e1b4c8d8889b0846001c31d859110fe48541b784a70b8a17640ba415789de49e48be85f6800f07ec36981c5030210144d686b1002e033c1fa801b26b21744003819d02ad001e5ae8dab1b4e367c10f8557000d06760ce8b6716c22d8c5ad855708fa44ea0abcc7318da055a0fdc1fb003636a46e3801729b20fc4371813b05f107ee1bc868f03f61a0c1bc4249a4f2126c16d83e122e907ee124801b019e17a438486130e5a033c30987090b220de431d801703f648540c895208493033c00b860700de226c2e9824886f3033c30980cf002e0de435c8a0086f301bc34e429d8c0e1bdc37885f30d3e0572124c60700e1006e2e5801a845f1bfc2c589ad0da6078c4fd869f24221bf200dc0cf0b1608bc2d78249093a006c02c801707e2173405a85c71eea184c12289fb053a0f647488e891d6a072c51e429d9e2a1a7c40942498006033c2c5822f0b5e539c00b829d003642bc7a782491b8e1bfc13bc6590df90926067822f0e321c24124401b8b9a2abc00b81810dc6171c13b86ff003604d417cc3f516c909de6e382770e310a7600180cf0b1608bca738017053a18ec8578f4f10fd0a7600b80cf0b16539c11785af052a117c30989fa82af31c4635815718ed0a5600184a3229606dc93d4281847a1bf2124d4e70b16092213bcdc1019e162c11785af04eb11c4a9842498006216441985af08e2005c3278dc1215e127432c8f4f0df9006e05a8d59155e36ec00d86e2845f172c117423d80064c7a117c5cd025e033c2c580170e1209cc0da83f1045e08f41f991c50c820b64a03423d8dc61df46e3422f8c261c24a91889b272507ee0e28181002e10140678f7503f631e458a942d0436087c53585d318e107ee06786130e12164400b8f750302108c20f80b503f608bc097939302aa1df42e2827313f6371c2539471238908be001841f29be184c38485911eea3a44117827313f622d490890970dfa1714a9193d725ae0652117d33d00de01c20fdc1fb025e0ddc3ea87d7103a173409794f30b3e36b20fdc0cf002e3dd474885cd045e07ec6d5813b16cd08be5b48dac83f7033c2e68e91002e3dd40e284050ba653cc8ef87eb08724b3c19d83f315f507160c080cf016a005c6ad8c57045e07146ae8f7503f62a5a117c0b506ee1f5440e877d1aba167c2e58d5283f702d406780171eea2d242c887190efa218409d882d1aa602d46ac80cf002e177c6ab83df2296078c90b8d50838b060405a8c57016a005c0678f750b962d246a9819d82763cdc3ea881d0b3d06061f8801682bb181c39441578aae44ea06ec00304f63f943239174819f36cc06e8db5019e05746d880b51aaa06043f2882902ae0cd43778549033a101421b9511243106760c087e502ba36c405a8d550876087c5af819787ea005a0c0c0dd1b6a216c38b818082af36cc06e8db5016a35549d8843881bb02d46aa80dd02ae005a06ec017019e03749658405135a17f40ae8db1016a355421c87e9105a0fd456d8b5e81bb1b74067815d1b6202d46aa8db31346267c00b8db701ba1c5c42c885f10c61ef421687eb251a24c45f9833b250e39f421c8f410aa2157c0f8821f063e1da4354875f05924a0c8ab82f4819f065c0678db6832f36cc35c8db50d620372004c0091f21033e6d9815d0d7236d43588db1016a355400b85d9155608840c180ce82bb1c246d98017030a057430693de830b1084365872a830739f47d78f9082bb05742e88db683031a5c6db415d800602d46aa8db3134a005c0ae8db50d724b64202842301d23be43c5415d816a355400b871710c61fac06e86b10e56101421c81578676033a070c6472279037638b885f085a02d46aa80171f22033e1f98bf2816b0fbc00b4073859249fa038c70912d6425ca91406f8d8a54ba036c6130da500a627794410bee0fec2cc81b8802f341467f8cf9002e1c2430991eb244a1b14a914017802e0fec6724017802e310c1ff80291a06005c6218b3500da33ec38c8859103601bc10b821b150a177c67b859f025e07140e583cf07fa3aa474493fd0e920682037c0291a06341467c806d19f653cc3f58607002e310c67f87710876101490c8d0106760ff45e7406d966a087c0148d03002e310c4a7895300de05dc0368cc70e321dc4a168861080e102441683cf0c4e18b475a852701fe065c0ce882f1d2239ec3a8907280db01bc00b8c43077e01b2037c621005233fc67c8d050bd24d648ca406d802e310c1af8b35043e188421a8eb5048a01b421d8405144501b601486331a0500a62ec801718860ffc54285d1086a4be400b8c43048a0f4475a40278c5a214494340258272006e8888376802f009c67b80251a06005c3e7837506ee04ec59a801b04de1a4467e4017805233ec68280251a0633fc67c89550fc6209c03685fd0c2e186456d8625166a152403792cb080a10e419a86ef1a020cec00b406f8006152436586b901d2500c27790c680db00a467d8d05004a340c67f86d3135a101435c843b0872340410f833b00362cd2014c0250ba2340a013c0250b96340a012ccf91a0a01b467b80290b16009467d94f30efa) (q (ReplayFast.packedGroup 6 0x33bc5a08a8f1a66086c2ac802698ef16240a68c770b5d31e61b189a325ae200256ecadd0e5931de238871b10b220cc3278d3a90ab0cf430d885498e7181c990952f0d9e22d2636c21d0c5931ae10f920698af4f8ca0d935c966b2cd470d4c438dee1be4378812d04230844107872c979f18749ca4b9d9c3e32fc79b8bac96d706d42fc4b6987b617da4e3c9c70c264bea5b0ce1329ea2e82509c6f71426224234ac9c70b22401c34a4b5f87ea352258ac6f11629074e0d181d296b7181c908872c8383122c1b189a2835707040d5860725f52d660aa8e8296934f8c305953d10a92cd6371877d02762ea2500c65d14012c5637b860726f6057257dc0d506b92ace88c93b50d9213d2557d02702a52aae09383b4952f11b46944a858c26548a51ec0052a7647aa518c6131a51288621286c32a8d2876145827d006d286e09090ba8c7f18f431f89a2942705042d74a078c7640fa502c21f208128062d386fc93f715dc2b480e893d7129c9f4851893cf0354072824693c34b0c81349258e16109c49249dda58640fa4ebc5890b8927360f185411375271e2c89076937b449c35549bb8b16069a4dbc0d101aa187a4dac58b0df926c602885ae935f4ebc64549a9884a03a220dc41b083a03a21d3c6fb074e17124d1c14f1345267e2c5899e934b54942a3833e9347050c01b49a186761dc24cfceff274526760a080028827104c0744999850e4b1a4c2c7f70f01259632086448e9b08143a6824292af516c371495586ce0844106922f0775038635c80e125b1254e1ad92cc92a30a9419942f98e12508a070c2f901c1253e8c7872a8c8716243214947843639f2313c12d25ae00da1a8c6130c4d0d1e1a3835101d1250631b916525f524ee069929492631c1c36287308a070354072824083ef07dc12345018c3603a227fc5031262140427f90569263497c282905a8a074174937850324c124b6a678854838342340e089258c1e1cb2366c7090c361b32490c4ef1f7123ce37f89ad21f223cc97d491d89de40b248cc7f7076d243697d90b70e59241e10785c491e7039436a48b1995222c2442c355110923b608280bc8007000c7cc475980061d62474c00322cd1e06001878091cf000c8bb48db80064b4a46bc00321cd0a0e001828291a7000c85f48cf80064dfa462c00326d522fe00189ba9173000c9a048418006210245ac0032a71065600181948c87000c32146bb80061aea458c00322dd22be0019254902f000c40b48a9800644ca44fc0032455225600192709123000c503488b8006484a3c1c0030f052216001937290eb000c8ce486780064602432c003203d216e001916090ab000c8724851800643aa1a6c003069920a60018a209033000c8454809800642aa400c00320d115d600185748fef000c82a47f180063f923e2c0031e9d110e0018442890b000c24247b780065222291c0030a451ece00194108453000c11447a38006505a3c4c00326ed1e1e00192a081d3000c074456b800615aa01bc003006d1dae00192888ed30aec377475b843e39f23a5c6471f391d1e1b3841f14451cf61b3841f27651ce630394408e6b181c8a28fff0bed1c0623e8b5a8cfb1ae427792eb13a6449c378832925b119d635c92190e521bcc378870b0bea51c488946278e124b7a2b2c0030e161cb42138a1c8ac31ae4303815d053a4864379870b222651c48a24525a7e617da256c1a304e5120694c86e088a3184ca9243cb84ce04bca2443bf8dea1be41b183afa5b24afc88943898c8219f21b7c6e316ca53d46e3430580b20c1217cc329224e0be48b640e1a7b6038488942f98de642142f593de833b1b244d641979fe63e4204fc09f0de6067204fc4ef0c761ab41f1914a800f027c34780068303065c00bc48709320a52003c0070302005c6e183f317ea0fc463d89f50b96373a0cbc003229606d4a2084ef233e4aec2bb93250d760b6435540cf8156146a04fc0071b9236e400b809f019e0fd40cb849705bd071624e95410b5d033e0038db9013e162c6e489b7002e370c0cb9441229606dc1f98bf5038a033c17c823d00aa4b5a0e2c00324fa1264a8c4197800e37346d281c51b7e15f42ab8197000e36946dc809f0b16005c1f98b6b17ea028c74580bf817e545c02a85ae838b001c6dc86030389033e0038dcf002e4a2c13780ce838b001c6dc809f002e0ebc5b585df0bba2acc6e790e9019d027e00180071b9236e44db8017030218ec04f84ef0d5a0fd416d82df093612248b38037036e452a04fc0070302027c6df8dcd1b4a155c0e2869106dd0de605f951700ae48f21b7c5fd000e36fc95c8dce838b060434880071b5e36e400b8dcf13ce2dac0e294d88303001c6d78dc3002e0fd41f98bf516d6060463d813b14190be68a584ef0d5a274c16c94070a8e1c0436c4249800643bc3758eb2813f001c6dc86030006001c6e68dc91b7226dc00b809f0c7609242779441235e1ab437986fb05be0b6c24d91748493001c6e48dcd013e36e400b83ef1abe18ec45a8daf1b4a0fd41f983f116d6092c5fa8c7b02760cec0518e8f1d0607ee84f810506b9071600380170276033e1f88c7a813f000c0038db91b9226dc00b8dc3013e13bca2085f70dee165c0da86ad05b215d405ad36f2575027e0038daf002e369423e83f507de0fcc1f88b6b1abe2fd463d833b0146) (ReplayFast.packedGroup 6 0x13c4a004ef9899617124cdc09d012e13fc4cd4eb99ef64542663c097013a033406d8cc69d673d8411e40d7819a035c1214e8fa72617126d6c49f1c7501060208dac9b7b4d7429e8c569b47129caa7944295bf552c98d4abb80661292558c0ad0b092ab66e58da30aae36f2554cab11552155c5564ab795762b7c2aa8ab69ce705ec8aa4e3b9356001a709cd5908a52aee2a985591575373e91e88192769372692986a89b8f0cac16e4dc38d521aac04e823c9b1301745574d7f80ba129218ed201097a480a076c0ed01ea40ba18dd243248212ec7d64315862a0c7418d92389acf00cc01181529ab3034c07182429a8b14e49e54c09807a00ec74146e58ab21b924d5c9ab18123d947e24cff9cae08745d94cef8aa637da604d03d09723efa5cec0e726551b967d486e497330c9436a479f8aaa11dc7be45a98b521bf205cc79f01723f322d1c5a30c9d2e5e3058564942722443f7c7f72a5913ee8fe8497142509fe00891fd092e42bc43b8057000609fc05b80d5020e13ec3f74b55806606e25a9c70b02b92d062c58b5508be17e24e3cf75138d2cd613382f692770cbc395436f83e24bfa174cb07027630220cbc2e90ba6065a174c0af12760ba459a836f0e2e218c3f58bdb168234cc10f8e7d0d1e351259accef06df0fc41b7493b87fe0dbe057871706de0ba4256ccef10be10b45ed8d330d1e351494385590d2633fa1b7c197015e0ba437187170efa04bc42c880d0f9e0dd413383f512761e4c6e38b99173a0dbc79b8e0b1c0212b45a9436f815e0ba438986e30e2e21643e7837504ce065c3be812f101a24ec6e3885f085a2e5c5c0869306de1a3c7a58b34973317340cb4b539e2e0bbca0c493b97d636245a994f51ae600446b380a31afe51542f0847120ea3562174cb991276065c5cc82e907e21c5ca9885df1a3a11ec2f2800685d32e646e180af032e3724174893b87e234ea174c3f10e2e218c3f5885928ca2f6c5a08d33043e10fc1e782e91d6a3b4449d82e09b930ffc5ccc197015e1b8c5cc871710b21f3c1fa8dc917423cdc2e68e129b9327d46e3cb0729ea17346044b998e2e21643e78b9917b5370e6c88dc3015e2fac4fa86e29b870fc46774dc1825e31ca6cdc693000d365e1fa8d3a9b0f155c96e920708161b948a6831303e64bf26afc6831ae1271e38489c69abb51c43974d0195b6474c3994c79917e1bba639c47128a92fa6303952e96cb125ca2a4b558b1641f40f14af188e239c2576c21d17d12b2610d887a958f374c2ab8e0890eb122c40047758eea4cc454c44af8296050444841bf895e206481a41978e2a216443187cf0fd606fc43a8197015e2d54371802715e22b1c9ae8c5727c614f4281840521ba31e471d4ac795921c5443187eb10b2206c4398ac70b3e2bb473e8a5f126a2c1a576caed026e2ea2564c5c715912bc638a88630fd639a46178bad128e2bc2564c71510c61fac68083f115912d566ae837716aa39f499e85c710e52d5657694ef1751065e43a81bf015e065a563cac71812386c7c08e0a832f1c5443187eb16aa1c5442f842d07ea35145ed81971a912d561fa8d4515932f6c5478f811a652a8668e94f9151d2a1626e84cb09ae39ec7738eeb08ae36b243ac1bf0e2a21844168aa11b2e21d45a98935150a35ca286c0a30a192ae6961887e950b171c6c488730c5a15642e48d5890eb0fd467741bf90ea2b24542868f07e206fc55c8d3a837f15cc6a493e30c16240c0df93989593171c542cac9150a21d438a88630fd621844168873087610141f88b411a66352456d87091f052ae655c8d1c950b21d40138d7f1b361a645424ac987fe21d6057871510c220b442c87cf0dc60ddc0978b5516ca357c99e8a2b0b9221d42e38ac896cb2d941fa8a8f1faa34725ccc94b1a752d962e385c907ea2f6c4a58d3b151e34cc67f8a2b044241046874b558dc62fac4a5868f1b2127864f0815295932d945238b9720a62dd255cc8a31a1d2926524929b159114362aa850c950b1c24542909704e5140630e8500937311dc2ce46d793721b5a43ac71307b21b8c6ae8d5f26261df48748267025e004443a80a31d122b4ca8b94548c7f511c8fe863f0021291635886071e7121ee5aa8221173121d655c90e916e91d16522887b0e8a361a1e2c3c510e9194e6dd865292ab53a4639441d883a25521d3c6f5074d24b6207892c802b03d400a4b5b8dea2d6a50dc5ab143536fe2b9851e9b771c2487b4c75806631d26d9c091204536c62c68fe6843301a410c41458a8a05126d6c4bd2499369e19a90ac948b2d44522822117291b5e36b8b1c9b4b15549434d9f990e39f45db4d5f8e3621643e78d5d13ea3c8c5d04d5d9e4e2c1a6adc05510ed009e1fe80268c87053c3214c77a9b238024e6c6fb06fe31da27bc9bb09ee03940ad89cc96b71bec5ad9144804f1a0c0134d578c7219126aac6fd26ce16ac8794d518df6163c2c687f10719009e34280269a0711ec23c8d0699fb10fc67e8a94804f009c680c3f11a8910be06c842e8e1f0d7c38783bd054e0edc0b88fe10fe133f610d8b4699f7387c5d6893515e133d61f88d48998f161428c4c799afe3d1c60b4c779fce31e232bc8630fd6217c216833b0cae3e42013c3f10d12009c2e68c76804f0fdc1f880270d1231de0038d3b26f23472013c3f10d12001c63b85c717b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53cc3f58a8d19da34f46988f8117b12cf61fb83bd079e0e1c1f883ff1fca53cc3f58b3d19da1d1469e8e7d17b12cf66888b3d19d2228c6734b3d9ffe228c5448bd3167a39f27ffcbd1166e342c543821d1cf9344668888a31a3d3f967f28fe7a6b2065a7f2cd171fbf2cec49a8a8a9f731ae49ae4fa98d8a4d72038c5cf00e13c760a7823d10fd3c0610d81ce9de7086c5814cfd8aae066a4bdcd631b0235ec5a68557043a4cdc75d438799fa1a3c1f88cfd010a0f446a78d41138211c434c897b070e34ba6c6c47106010e1e1c394549aff1a640034b579b1a2d5c1108b9a9ab714dc3534d43847a26d25abcaa51b1a2d5a682c7b509de4c6a67ec08507a20fc46a783fd07e235341fb8085079e0fc438b88630fd62f84679833b07fe33f267ac85910be20cc2168d2f17c235346918cf31a82270494394fd08e2152495d8d1496c716747114b5d8b5a1a825a3c4a7273e1a9a525d00502f63c0209bcb431a3e04dc5484a2980aa49d225cc4b9000d1c0623c8d0885233ee45254085810a1a6414885d907e20214380868f12f7001c6918d4f26f2350243ec4a71f3600d47cc47018b9a0a42172c81707190a46042869705221a3c1724291810a1a5c14845ed96ba1c045b1429187e217b414883f707e225f47d44291810a1a5c042868f05210b961f882e48d43359c6bf429187e20a44172c47122550a460428699010a1a5c1f880850d1e001c43e83f707e2021434b8fa9010a1a5c1f88d4f010a0fc43478699000e0ff41ff82911d1e1c5442c88331a82547c68a4291829e050c1f8897b047a0b94042838b0d32001c38a885f107a0ff46a182911b861a9c22784a7058e1bb44d542918d621ba414886688bab014c04542e58d0a021604282e50d3617345a342e5810a175417283f10bdb0ffc51442e587e20b940428471092644aa172c0850baa0fdc7d7808507e20ffc67a897d05ca022451442e587e2021434986a119ea0b942f64b4787e20ffc5a380848bdb0ff41f883f70bd925f64be85af04f60a1c7e64cf599ea0fc40978f1c99eb17240424b478bae28a67ef8a948d431a2404245ed871a1be41b18f41213e28a2042c0070d4217b4144808507e217441338ffe8bdb02142e885ec9453407c9fd82c68bdb0fdc67a85ed1f5d21d624e88748bdb0ff41f88d050c7617b41c686fb0dea0d8c1b28a288bdb341431d8b47010a0ff41f883f70bda510c9da931b01b24044227853d0a8e0b1c0c986368bdb0174682863b0d422d1c04283fd07fe0fc422f84a10a1e17b40c98637033216e46c445ed8bda174c98e46798cf2494c14f82648bdb18ec9c385ed1e8134165a3869c99eb0fdc7d78b4720321a724bec97d07192d1e1f886830d42021434383ff0ba6001c5a38d231de63f9243ec12f1fc91a862e3808488973c6c74782c6810b33d4042828907e2112c1338d051a82348c3288839103a3a4a225c3f1010a09ec14382890716099c35084710b96112a350cfcd0b5d187e251915d1032191c3504085810a33d20cac1a113ce1fca042c3fd010a06541c683f10dea1bec37c902d2809156e3a4805301063fca1c0c87d0a3906560ca8381010a0ff41ff83f107ee408c2ad86910e0617649868d67263a187c32586fd155e16446ad461f9d1e359c868931d26c63f9c30f4e8f8e92483428f461f9fa2187c7474fe79ec21bdc4208f4100aa034c7f9455b87e2352481183f11fce48f409784710ab540b62778d2e9fcf04bc1f88fe6a0470654042863f0b961a727f9d1390a3d06561fb83f10d0e1a0c003812f032a3f9278dcf1b06ba044428f4195870225940ca4047847a011c04d8dc2810b0ffc04286910bb20fc42e58b471a463fcc779c137152902161f880851a9128a6341923d270e3f847a080530bdb427c163408587e20ff4514838d0df21bd437d940506ca0d8c1fb83ff20463d0484f85ed0bd23bcc9c38fe1010a0b1a811c68307ee0fc41ff83fd14520e3437d836306ca1be437a94051de7001c2be8d410bda127c691847b1a6e500c77945ed8b5e173440c8245152a014c859909727c205d407285ec94530fc48118d48832b065c1c08645029e050c514819484b7039c06a8dc906ba096c1635023870204bc1f88d05204604bc34e923d08e216b42ad50238d0625947f24f4f9ed23d3c8eb501f81b23dee8088f7b065e0b1a0d8c1b10b2e13cc2fc5019851248f2809c6471e4f4bb479146a1a636039c7a040d981a6035436c4047808e08f435080d91e4d3e663238f98a0230c941ae444b9a82112c6a74fff9a82353c691847b0895156e6a7855b1a453fce6a08d231a0a11ec2d14fe7800e3f966a08d4f1a4611ec2ad4dc78d5a371c3534aada5022ab27f0d23d103250126c6c21d043636327efcb471a9e24d4691461f9fa2187c4db80e71ef53f4607180d11ef53f3637b91f50ed53ee6570821f15493c7678e8d4e9f5f065c7354fa9832e353a7a7c4bb23b12bee0738afa90031a5c2f4436186c220049768f4e9f3712d4aa784a701ce26f27ccd06b0d4d3e3e0198f3a9f07038c068835c9ef70d748ea4f6f858e19cc36c4f6d8afa26aa7b2c6c90e5d3d8e27989ba9ebf1c243648fde9e9f1be479188009e830b746e44f3b89e6458a79cc1fd2351241e37a86fb0426241a79ad1f50f013c9e3238dc325521b62791c4ed0d593c76a6c8d229dfb) (ReplayFast.packedGroup 6 0x253c31e813727b209dc4cc813f006d09de389827689bb21dc02a9275016e145c06a8822879f009c3478027051207041de94490292096c1e7848900ba0a241de9449027e4af415080372552315c78343cf85120ef4a24870b0c7e0ffc32c8d8884b705241f88d490292009c14481c1077a51241af83f10e1639e412d868f129e109ca9f8f8b1a5109de37b85e90ca636f4412890284b707041af80270e164d9c14483bd2892017479985ab04ed0526013828903820ef4a24835f07fe0fc48f790190c76010431f871100ba2abc81392f7075d010614483bd2892406402e869307fe0fc412d8149027e3ddc0208dce84b70d7c14483bd28924064349863b1aaa1c2c02e868f23de0ffc1fb90fb0a82122c4d18adf01aa022c12d41c187e207041fb8197004e0e1c38493590d1e13720e0c3f1004e0fdc0cb863b0d2640648f783870e2607041e788751f1e0ffc7b24f8fa6ba17a27b2cf770c761b2c36482dd276a4494aa5887f16b617a243ac8751ea53d8e85190a08383009c1fb81970c760a24349901923de0e1c1ff87091e4e21040e085ab10fd210602e863b23de3ddc95b88411fc13c9e384838d0df602cca028f5f2a953c76390913d0d4d2a5e27a917b1ec9009e1f8802681830ccc97340278182009c6a4478b8e220d7c1fb8999258205b421790bd0f02210401b84690b890dfe21788e90331030606083ff152e009e3c5802701820dfc78e8f1f850e09ec1af83f70e223cd41db83b30c8e05c421787f09e3b0abc3c54ef38946457440c8f9899eb11dc23d8b7295e3025c04e8dc30dce146a3c5c0c106fe51241af83f1004e1c443c5814f028633d4697478b81821c441af837f07fe0fc401383f70e5e1a84697472f86be0ffc1db93511de51a862c882a50a970664912944a8a8351240a1814f047a0d7c1ff83f107ee162c7c789a30542099416b81992631132e15986ee877f00bc04e80cd21aa4ea42b884a4875f08f479380368083113c95f909d00820ec20ccc84f217a17d20a3c4cb23e9038601b84f31171009e01380c107e21c2c51086b929b64b6421380e10ed227ec3b840e1804e536c1bf80c107e20d7ca2483ff01c2051c0a781431a85051e38592d9084e1ae439494db14424c7416e93db0a8203a445f878b0d322002070d4490d720fc41af8999027e370c227903881830fc41fb8197004e0e1c35c80c10ed20a1c13d94db15e203843b5838b0e120cf42d7916d25224f6a070c02707ee065c07080c1070e1ae43b481470d3215cc40041478ee20e1a060c0e1004e0e1c1fb819729b61ae41bf83f1077e0e341ff8147029e050c6e1823d089e1a9c0cc80c10d3213a41d7834b979e22fa060c44f0d721a641d7834b213a00d406043af8dde483416341998d72536c0a78143047a1a9c6e183f107ee3d8c33a84f11346186416b88bf01d21bbc08582c6828f065c35c8709067a2f3c3b88729261e10a434c8f1f0d423a3a070c027070e0fdc0cb94db0d720dfc3848ca922be2f3c39483f1117e038437783ff0152152c0a382bf0fe20e2c0b54147870e1ae419e83f7179e10a419491130c92051a060d13d09ea1cbc07280c0828f0fc435c83af071a051c0cc813f1b86113c78f82dc875f1bd437c83ae92c347dc4b04ef386be0ecc1fb944907e24d1c09b4e798e16109415283b288db09ec4748f3b0fe1079668a93c51a4504de1db804183ca0b1a013c13706be11b402080270c8254b26a8c2211de50b966a880030dfa4b0c1724d43847a54b267ad4e71a8511b61ff846c939b151c98d446d87e211b249ac4710adf152495d43cb9066206c6938651079624d2236c3f708da352467a871a88db04dc1fb870b08da137638d8d2b19d6195c5ea44d9a20a24943038b53084a5054292446d88da04da265c6f721a504de1f883ff07ee0e1c26581971f520fdc26583870b8e1c4c34e85e509b215bc09b44cb87fe2732020c37f0e261a7426b84dd099613447758e7b1dce3b9422b8040939b0e1c1f8871510c61fac1fb80b3139939be31989cd9a562f546758b3b0eb634924bdc57d1b42349239cc3ff07ee0fc4059838686ff0ffc1fb83bd032e0e1c4bd94db0d721ce41f88e6f0e120cf42c4877106fe2f3c394916d25ae27340de85bb025a370a737c3bd15e3457c1c3437f8b120dfc0a18f1c92f70ffc1de83f7032e39bc1f88af10e720e1c1e7897b167a34463838641136a09cc309921112612cf62e4835092f7091459e897b15352bc61f88e6f079e0fdc6888e6f0e720fdc1de8387032e17242c48f61139a1c6c3a5887f10b2192441989a315e2193a737c5c70e712cf638c88630fd634ac59d8a8b128e2f523b8c6b90e12457c3b849358b3e345a3b8c0e10e511ce63b88739079e1c4c34c85e88ee30fdc1de8197070e3ee439cc3bd07ee0fc41c383cf167a1ce426cc935151a33b46868d3d17b2346c38c833b29e621643b887eb1036085c69384391372167c86e8607080a001c0bf84d90af21cbc8088e78926b065c1ff81571a4d1ce639c8137a9e61c643f5885910360ffc09b89351fc904de68f81370b3d24d67ef88a3166e24d4543473987fe15ba0abc607053a1ce40ab8e6e8adf15bc38c8d1f026e534a2b7c19729e61c6c3f588592a6211c47f2856f1fbf2a2459c894717a515bea8d80070ade4aec7ef4fe596662a0c49a8ce89a23)) (q (ReplayFast.packedGroup 6 0x9c384887f27c6182c2e981850f06286c202842307ba15d49b086370566085ca16879b0eea167462d42fb832e48f41bf8471004e134417d871b10b2206c1c68dd716ee43f4643438d804e065c91e847106fe134431d82fb0e36217c21688590f9e21fc9ae85d30b221ac46b18f9117ee2edc7ea8a5485f70bec38d88591036174c524859d0efa325217dd35d0d620bec1c6438b8e26174c1ec42d9a47a18ec7bb92b705b21b2c31f82dd1b9d0dfe01381970e260e1c1bf863b247a511c24e83bd0de6122c8f785ad20c617341ec838b22324ed406c867900163dea1dec6fd136a3f3456f82db01ce37221b1c83f25ba137c1b143b397862c24a778a60871b542c003438b85b60f8c0968036870f009c201437f832e18ec7a94365832217121b1c6b128850d866bc8e23181e376c6d28dae86bf37640518c0c85b34464a2182dd01ce552a156c42713510a9e3178575084a1cb2144c4a72a9e1aaa143c2d901d109fe95393ee84f7471449886c5246909de8e2916d1261096e36586c901d1070638480050c26268a0a9c21d19f904de5b2827e825739245d2821f1b25037647682970ddd02de56d821f0bfa225c21d40b383822a5a023c25b2231010663194a6804f0fc4020868700821c341fb8047077a0d7c15383b3004e0f3c05994df085d02ce1ff804106be0fdc38683bd054e27e40b892bd07fa1c3c321872f0e1a0a9c09b89f902e639e436686890d0a03a49498111120617a2013c041008e0ef4013944912ea1c3a042d3e3216a082c8e8404787fe1ce41c3404187fe0fc406e8041010a0e1c1af80470e060f4455c82a507ee0dfc69740478b960372020c085070e0d7c1fe80dd07a21a5c2e886910082011ca24827b050e1a6c4ee8f610b55021606e83d10bb2172c042931d01660ff41af80410d2213dc6b3869b16ba04bc00386970ba20fdc8688e8f016e015409540b786be13dc28f854919d617442e581530bfa02da0a9c5cb135a1ac469586e107962122095c12f02a61ddc2fe8ceb1356152405bcd2b016e1b94a1a833b17a502de1e58849250e2f5a059c08507160ff406e83d10bb2172c042931d0e061a5c34883f701662adc4f040b381ba0f442ec85cb010a4c7438188751ace1a4434d8b5d07ee174400386971f3602cc0288fd1058e4bec1c289aa8167010406e83d10d2e17441fb80b701a6112a042c0dd0d360f4434b85d10d2201041fb83fd010a0d7ca2480b3025609ec1438f610a9616aa042c0dd07ee1a5c0428a3111e50216042828701ba0ff434d87030d2e174402083f720264d6413b8f610fe20d842ca88d310fd021606e83d107fa1a6c38186970ba201041fb838d06c602cc04288f31282186c30e874910464ac40698584810b03741e883fd0bb21a5c2e883f701661a6c0208f61071a0d941b1824520260ebc7af84b50ab602142dd90b3151502de05b8ff281bb0fc406e41bd8b2221fa0b7c0ad0a3903762368288808f0e1c388835f077a512406e827b050e3cd437b8047260606f40b78e7505591a8635c94db13f631e22d5c781006e0ebc47c846324ed152e98187808a83126c33044f7a6b23eac2c8864b10fd11b602080271a5a4d646a342e5a1f21b520a7c0cd011501061ff8040810b1c24369890725f501061f880271082010434d8d4e808326642d58841010a0d7c1fb82e50e0a01040a786a115710dfe2c8854a85cb2104144c0271a9d053e042835f21521644a24827b051203744ee88f922c5037604294d528920a1c13d871106be0fdc78f80dd054a05c41bf944a808316ac42080850e2226641af94e70082050c0a7846d09ed01062d5808500820b92236d4e7010a11b42a04ab9810a0e2c39742e586be512413d8289050e0b924ccc8411a5d25f67a080e715bd187e15082a51e8101062d5808507fa0104a24827b050e25f4779861e90830ff442080270ee21a5c6a348419082266434d83511a512ade0288940933321040138d4692831c2443a8fd1058e4bec30d8b99291a1caa39cc02707ee1ce2420c9410bae16ac55b884112821a6c013899892830fdc05989410b5625ea420c70907ee0a24349863b203221047934ab7804e2cf42e58d2c92830fdc305894118ae36f42e985030c6d25062e785d11282010434e49418b9e0fdc305870915ba25020a4c6b902924b62557c5590aaa2dc24ddc6ad0d4e1b2ca5344f789ee1f844dd4aa99566117c9da49a38a7e1a524ccca931a26348469f807f1689253e2c485c9271524ee2ca8ab891a7310c09685bb25f521deab5957a90eb0aa4196893a904b4a3c977872a904710a44a7478b840a1cb239cc0b31a5918fe01180210d961b2416e84f50d5916ae2d583bd0e7118f635486ab0c8e13d22d5c3f107a20f3e0138d2c84ef06f4105820d0e59096e6ae85f483834afc1948429006a4ffa013c3fd004d066636486a682934f24394413f8e261a72090cab71551009e0138683004e0a241fb81c1077a0d7ca2483f107fe052412d863f04ee048433086f70de218f426e872f054a06641da93fd0b7617d2090c277004e0a2412d81c1077a0fc4a24805d0912048409f83bd02da4af446982a10f1504860138659004e0a240e083bd2892096c31f805d07fe054c090907e84ef009c144825b0c7e1a4c0a481c106be0ef41ff944907ee1c2c73c83cf0d1e19847ad90d51e36) (q (ReplayFast.packedGroup 6 0x187c819438b808e0dfe1b393b286c71bdc25785ae86ab12742458a128497409c125434f8b6218da0d0c1a1058e0e8c6aa418383060fbc694804703060fbc2288d4886930fbc6a44183808e18ec0c1923d091647bc24e87ee830748f4349863b0d063ddc34791ef008e0d240c1909f06aa0d3c38588c4869f0d3c31d909f1e820d9c85443498d061a4c34783f9247a3ddc31d84a10895060e38986930306011c91e863b0d1e1a0c5a392b71eee0f0c854859106ce40c43088613263620641fc80530c3e0b1a17dd3650eb9060e0c1829f8c7648f424e91ef008e08c624587ee83070fe41fd863b247a47bc023868f0d261a0c1f78183082a070688282d883073ddc1e1861f12fa3d041c5834900a60b1a0accdc51c99011e0ac8401008e060c0ac804987ea34a2023c159008e060c1fa85cd03823522023c027008e060c0ac869307ea065c21a8c4f0e2e1df442c885f10c21f3c40687fd105a0dd4024800717b634746998d0f08ee130a0c1d23d0462060c14f849d09160dfa14fd23d03060a7c34784710d261c5c42f842d10b2206c1e582fa830708c491e863b02b2060c2498683168e184c38485cd0d29060e118923d0c76056401386931eee4adc1fa81828463011c91e81590d1e0fd46a6847104610a7e1fd815884631c5c69b83631a2902ce6458da518f5011e023840102b1011e0238159010b0fec0cb40478d1e0564013871323de48f431d83fb008e021455483f5089e134416c85cd09160f6405994430d921b2c11483d122ca133c44f82c6810b011c0ac83f51a5d011e0ac83fb07ea02142e381590e261a3c38a88590f9e009c0238377025e48f41fa83fb0c761a4c341829f256e3ddc7a080d301ce427c36394cd1032014c16383d9046207ac2f793f0808f05641fa83fb0e2a217c216868f004e16ac2c58c510c7e181c8a2804703b61ac4240463f804e31522d5c159247a0fd423885ab07f602122d5c71510b2206c01385aa86c7217c2168859101a0d8a2d5c59d1931152e6058f371611130e2a990411e32130c7be81f302fe4d2a286cc450dc6322c27bc40f25e110be11f86ba82a7054c38d415982b20fe43478693085e13dc0ac80270a1a15f42a586e30c7e190c38d8859103616ac4dc8b828b571f3c79b8e1a8a97067c2d580070a9615646f345ab800e15542a5c77d1dd60f4c99e450d89ee009c286854b1c4637e45d88cc31b9a11dc368454b8a1a13dc01385ab0a95190e6eb94f516ed18fe6d594f516cd16ae38d88590f9e0ddc2e98a488a97152c650450d885e13dc013850d0ab732fc7858e1e8a1b13dc21780270a1a152e5ad8b15037914360cf8eab1c0113de347842f09ee39a42e384f7085e37d4013871b175a216471f880d0f9e32fc6178e5106ee155c0978c731ef913de28681590d2613da286c42f171a171c2178159004e1a4c2be86e31c5243a46d083d315a510be347802702b218ec349923d085e3ddc95b854b0ab611c438a885910362d8c01381590c761a4c91e842f1eee4adc2a5855b0e2a2164238881b101a001c2ce8c0f170e14346ed455b8e12184c0de8f4506e1152e91e847102b23d9c250c3ef05b110be21786830d261a3c2508efd0c76056427b931b09be48f4238871510b220342a58df91caa2224003454b8b9a1c5442c923d08e2009c2a5429f8c764a149c3829f1b91152e40680071f6a322c55f90e916f513de1f791948943173491e848b093a0dfc013846d972632948748ad886ff162431d91ef0e123d4c473837e885f1a4c347923d02b2171c95b842f216a0fbc9169165087910be01381590d2648f434786830b8e10bc7bb863b08970fbc4be442fa47a4adc7bb863b1fe2060c16c43ffa99645b484e845287fb295409a8bb687a318dc2d38f1d23050f3e63f90e915690b5627789d305aa4c6c2a380e50a490b4e27789d324f20b4c01b88e90bf25104094867a877b479c9e9438ba56e3ddc25088e91e75063692b925b097a3ef20c1c3710379056605786830d1e065c91e84710c760ef40ac8183071a3d9a0c1c1590e2a217c21688591036065c91e8471077a1a4c0c1415982b2009c0cb923d23de0634244849b0715063634983bd032e48f431d8b4702b21bd437d84710e261c6c42c881b031a0bec5ad857d0bd2184c1b2859d000e3bac6eb85531c190bee17d8e02831b0ef40cb923d004e462c31d8b472a2e056437a86fb08e21c4c1e78b5b0afa17a4309800706ca17147758e891d22063455781cb1d690f3e38d885f085a216440d83cb8b3a001c6e88c031b4a35aa1dec159004e065c91e91ef091612741c5c7c508050dfe37d86f50c76501455984f501ce460a0acc197247a11c431d837f02b23d9c1c5838d89de274c98d80d90a7a4ea21c5c15906fe065c91e869306c31c5442f842d10b2206c238818285f737844dc8db4830716741b04159832e48f41c5837f08e24d6438d88591036167470181970c760dfc17d8713247a0e2c247887f08e24d64013871b10b2206c2ce8861105a122424d91ef0b2a00dc0ac90630bd20e3415a9285056e068488c82170d620ef40c18d6a877b30144348bf0871b065c9b08e6e87170bec1bf8197247a11c431d887f0b221c6c42c8861103620b42ce8dfd1c0637445be8c6b1ad50bee013819706fe0bec1c584030e36216440d863b247a126c244847123de) (ReplayFast.packedGroup 6 0x332c3be81350b9a29fa06ec07f079e0374013848513ea190c225807f0e2e218c3f58861105a065c41183f310262cda411cbfb016e2bf2409c71710c61fac430882d032e02dc685464380fe2f8c1f98ce6890b065c62c8c81162e087ca16840525e2322a205cce907e62f921e7c40b079d112e68a83f309090f3e225802700fe190c38b88590f26270423888130efa04bca2a85df079d204e62c8b17191631fc30381e328aa068c09785df1e0229b2321c44b1382190c2e780068e632cdc1f98afc8c87009c681847b18fa27d41f98bf68897009c38b89c108fa11e4003844b0c861df42ed83f31672179434a46438bb6009c398444b80fe112c4fa877d0bb6179490d444b90be10b422585db0c851ff632b8bba8c87326464a8bb9191a3dc45228f908897176c62d440b8896102a236c9f517f1112e1f980270d3201fc0cb8fb90c8650da205c07f032e03747dc8d1481bb1a647ec800680ff05643fe840b00fe03741e9844b07de34f42368d0c88970fbc69840dd82b2112c3fe83f908160f4c1f78d3b17b2343459f86b90146037474447fd82b2102c01383ef189a2a348748b3e8f370fbc533440b87f2102a286cd2528aa3462205c79b081601fc28687fd07a64a2c13792b3251609bc1f7846d17b91ff601389c10ffa11e400383ef0fdf1784281450d8d3214341f780071fb2204a3cdc07f0fde0fbc3cd47ef80fe102c0138c81004e228c3f78c8e90274a2c1378bd08817102c4118813251653e41378a549047228c409d28b04de204c8748a570efa2704097847128aa2962409caff0efa2704097847128aa2c023cdc9f517ad102e225802700fe14343cd871510be2184216882d08161ff61f78c4488171ff44098a7914ce4b74205840f29fd204e10e920707de31423fec3ef16211e6e1f78c4a8a1b009c38a95310d32001c23c850c8cf30fbc9828c4e8897112c0ac867888db155c409444b8ffa112c1f98d1488971e6c225846d0fdf1c5442c89690fdd11b6013871b0efa54c4097847128aa11b23fec79b090a01fc3cd87fd251609bc6198c25161a155c8748a6507a6204e99b8eea8ffb4a2c13786991fb22fd23f8c9f515f90f3e1e78b6e8fdf178400345878b0e481a3cdc02707de3152225c159089647c430fc0271971112e30f844b275e228c3bfc3f31a45187e013861e8a07140c623473982aa1e14748407f8b8e01fa1d9c027194907963e79345076501fe2e9807e83431df4607813b161901fe03f81e5004e06820f2c02702b20794397d5370efa536464841e58e5e3ea439c802708961e141f981e48e73009c3978fa90c3f32644518c8a80ff056430f802700fd112e4fa844a80ff01fc524877c80ff32d464a8b23190e01fc53c41a18342067a398c3f3188d1cbe30f85cf02b204fa387c9f519491b96045800b00a2515230fc3f90c3e1b9437386c10c164f8c7f894cf10a218da372d35d0c3d1b363238f228c4f36c431346c781ce1b1a34ac1c3201d19ee0e18ac08c8720cc33d93450c8519ee645951f000d187e34c871510b220cc0ac86790c3e190a33cc3ef1a81187e38a88591066187a321cbf52a3e300216cc2d91c31187e9a280271916547c4f845ab87de34ba2c7c23908a5156e5aa88a48a07228c62244938926321a268cbb711462ee2261c6c51f4912be5d194f51c29128623e8c988927228c64a448593ea3002240c47d188d11de3eb894a889730044518c0e874f11e400343619efe12ec90042d9974e53d465c4183a3e61f820b6c9ab1335056634180478d26056416c816d07ea011c0c1896f06c20d8c330436187ea1c2c694848b093a539c3fb8c75112226d216cc16d02b2009c0c1804707ea34a46278361154105b60ac8401008e08c40ac816d030648f4389804707ea0e9c16c418382b2060c5af416d8896011c0b6868f1fea315c9ae8543280234a2225c16d1a9205647f78e3f02db056402391ef03060fd4200869302da1c2c31d82d9053f44142c893b712b1060e0238231247a11c40c183f502b1060e0b08d2282db1c2c91e863b093a122c3fb8d430b1e1bf20acc04702da0a7c1e882311bbe05b42e4868f02da060c02382310b8e17340ac43d1967a184c0028f152a76204a0acc007048a15f44398ebb0aaa056214fc16d0b920a7c6fa844b03060a7c0b685cd0e3621844168007149a0f42225c5c702d90f468208e50853f0a7c0b64231a3de48f431d849d04610f2e1509360874f281c31d91ef0c2616440de8369090a2d1c818438b8e2248944ac41c18b4a4a5c5608a4082db02bc0b641a1a67a1df20b6c1a102da009c0e0804686c3184ca9341c18382184c371889b272e1df20e0cc77193e1dfc70041a182da009c2ad416d8d261c4c0e085e90306011c013836102da107c201416d8d260d840e0923d0c76060c0238b470d1e1c440b681a10df60d9ca26916d275a44620d0c16d0e220f1c7c290a905660adc56f89e703410d86349836086ff1a9c2f5873086c30d84023923d0c762d1c1e3903314460d9c1d3861305b10d8631d80470d1e0dfc1e541c18d2607021a7c0e725c107060c180270382100c3478047083e0d8491e41c18c7648f4023868f069e070495b8f771e8225f407181b921690d3e023818307161a3c91e863b1fea0d9c38890a90dfa2b7c281834f0a7a356a1c5c02703060e2c20143cb878e)))) (q (q (ReplayFast.packedGroup 6 0x312438b8861105a055c4e084711896310495d821f0a9218b210cc2e903423f9c03f41a1802e0ba40cb807f092613444fa83f304320682268ccc318d213441f98bc689a31c5c42f842d10b220cc387928709de1524a18851689270ba40cb807f18aa1df4249921c879f0f3c62a4017815e005a257cf371699005e03f82e9032e005c20184a18d724bc46548bcf08421a820c0c71b10b2546c601401785d2065c03f80170942060410c8bc683031c5c42c88330c9a1c3c25790a70b1617240c044a185d2065c03f84a10ae213447fb92ba8a1b2c34a7a8bc68a07546c00340178d320ba403f81970a06100ca7585730c9a005c3878c1c802f162c00b92ba8a071a6425044d18e2e21643e7870f181e2c3479b8bc68943001c38b8859094206845e344a193ea546c64c42e9804e0ba2249c9c11b1a34ba174c3f905d112167af8b4885d30ba4242849313ea1df409789c118e6305a249c21913ea01fc1f78492890b0ba437183ef09421212257d4310601128603f93591891121603f89c108e23294a8c92bb14525152174c3ef090a0ba2249d35917a912164fa877d15ee04ec5e942e985d21b8c1f7807f138211c438b8861189220b462584ef257654647c392750dee00846e342e987de01fc24289f503422f540ab82e90ef9121603f86e318aa055c62444818d72254c458447393ea2f52236d465189210be1378bd4845b08b421743fd80b64eac0a843d1a36e450a03fd1b50033009c0a98159003237ac0a981590032320c6f8807f16e653d46e983d11bb901fe0a98159003201fc6b28b7307fa37946f890e9032e53d46e9821f1a1a0fcc2508bfc87fb009c0a981590032320c5b9877d0276171c6e94153804e00640ac83fd02a611b43be8473026a17345724473803205645d0446d8dc6054e1fe846d08e602bc0a9801902b212042428493095e43a42e68a5c892700640ac807f092512be0518f2f026a1286319843b1cfa101497885cd15cd121600c815900fe2c1424284938b9a1d12242c633285a39f420292f1174512065d390e90b9a2baa239c46d02a6006403f81590cee11cc5df8cb9285a18cc2028e7d25e232d2239c15900320fcc626446d8b8e0ff61fe801902b2101e5b086e287fb0ff4236815900fe00640a9840708e61df4257813b158e0bf419d8d1b07e6301a239cca70cee161c65a43fd82b200641fe8b7f0e3221640638cf50bae17b2236c5d307f9101e20394f51c12087ca16840525e23862203cca70e3621844318cb9105a1fac05b43fd82b200643974153804e0ff42e6815287fb056403f801918c22d448748a9e82a7009c03f8159003231845a894f51add04c6057840280fb2494385825b0e52551c30689a88033009c03e801913ea11b409883f3080e1df42e683fc803311b403f807d02a6006462c8b171902087c645870b083e18cc37183f325b2367a236c07d0262311468489c11b821df21e8cd1107a1054e2e38131804e01f409886e316ea53d46ea413182a601f400c807f135e1c2c098841f07e64b64203847318b232045db8c87043e2682098c07d166e04c4281415380fa00640a983f3080e11b4239c9f50efa04ec5fb446d9fea322a203c7f1162d0e5e385905082a72cdc62281318efa04ec683407d804e270423c80070b9204c44fa807d13820e9c1f984070ef904c603e8019026201fc4e0847d18b61b8c58c841f0e164b6464a8153072e3fd4647415386760fcc5dc413180fa01fc098815307e608664e084710efa04bca2a89f51839054e5938c69138211c423c8007194a1c5c2c5945510b221842ed812f0f2620b46808cae826308643be8481138101f60a9846d0032270423e847908e6001c24289c108e21df409785db28aa4a2c1358271092604d40988a8b1a4a25744af8f17078e022439b8e7b0ea603dc03e44938efa04bca2a8b3a890b001c51c877c89030e9c23fc5d70f0911b60a9846d162227042388479000e1c5c624885910c2162ca2a8793105a176c0978d01189511b624089c0880f175c90d43cf93ea2f821cbc21f0aae214a10cc4a11381054e03f8c41166627043be8479026a33942eb8a8281bb316c4fa8be4803300641e780dd004e054c4fa877d025e2704238873129ea06a4a2a846d07e634220d4cbf707e6341a0a9c07f18b232046438b17043e1c5c62288630fd639f41f98bb6814317f42028930803301fc1e780dd004e2704945847108fe11f423c8473000e006438b88570fb20e5c0a989f50efa09ac0978219090a028424994551ea22c02050c71710c61fac430882d10be10b442c87cf0f2647a478b821f283a4b3c3a1873f0e76102420387cd0f1e06a4a0c80a10f56141499192dd0a6a18a2249caff07e62ce2242c9f50a1a112ca2a83f31821112e1f98c048433102ca2a8ceb07e62f9a0a9c07f0e261c5c43187eb02a608643f7844b090a087c1f985e1092639f426844858bc22c62225c5e1191d086612283d90dae3ad20a9cc6518be316c58985e102a629a200cc0dd00fe0f3c4e08479000e4a2c239847d08fe11c4013844b090a1df400c8219026a1a2466a85cd150108663448b30803304bc13589f50e2e216442f88630f2620f43f58643102604c4a0e92cf043219ac334806b0a664fac00c481396565154596464397960fcc2864485804e30fc61d8b0f043e161a225cc371652) (ReplayFast.packedGroup 6 0x1a5c1bfce0f1a320d9c7058e110e16107c01392d9191e38344fa833b1c1218ec37e8dfd06fe32124fccd19134e112a4f8c22902bb181c0ae83310e59279e8968f7f02fa46e242ac8552729151e2a38727210127860138150939b046c4bd415389fa054a262d3d5098926d6561821f147d26c637f89ad27921caa3dad3590f6a184c16941af835e16648a549af8262184c72f468d8d1a4e224d1c7f726312686216928681c306dc070499b82520dc24ccc135043a3cba2eec50f0afa177424f49978cbe127a4bece7d177d04b637b86f9025925ee2d690ba8b4f169c25249759f121c5a315c5490c5525a652587d98fb23d8a4aec0212311256601386e289cb024c9e8446d87f211b4503895888db18ec8f783c307de1a3c97984e508da1a0c7a04959a3de1a4c348893512ba2874347895892bb08c42f44959940e18ec8f78711126a0f0c1f780350046164c1fc83af280a13cc4bd4941806e1fdc7fc49358ba60f0c1fd90d70b8e009c39c4931893648f47b54921848a42420a7c01d029d2466782904b097a413a447c115111d242e42986fc90f71f141f6485384ae4da2346c87b043a2b246c54491812e027428d40578ae21a34363849100ae147a422c2bd1c751b1e12a8027051d0e361fa84ef108a214a16ac2d507191a069da86c7294d0b46247863b0d1a1a0498d85ed28850a369c784890d0618ec93c89d309de0a3416a82d1110a40d2483c0d301a210a2481c4ef05be0fd44228642914b042c080851887cf0f9c1b847e18fc22292479c01f1575238680b87f291a7034c9e748c586464b2a44fd0991ee605ec8914897a0b23c2425d905691233d548d384bd2345222682c8f09097a4172035c06500d63f0229ac5350a6649aa432ccbd10c9061e0c38051255e24621b0c36123fd221629e86d8808f004402343098116002c4d842e58f9a5132169c2e51359036606c858485070a0c18442078e22081a146c63b051a0b4a43acaab0df90d0e1b5834290e70afc3304857854e4372429c63b247a13bc4dd437f8d6221241bf48519a9e391473583670c7642a2424c63b13a521061598088907f19641b14823851e450c75b481393f6147a402cba7100a32e2405c48909361fda402c13b1c311fc65d5813b1c391fbe606813b16150e061c0857c8ecf27ec3b385188fb33a0c85182ef21811f362da93b68f572c2c09a8a62840f0dac867417382e6081c866478fa55e36c23a1cc2314c60874585436981d21aec3b289bc84f30da413c456781aa13a42b393a88e7f0da415092a7299628ea39dc641096613b4243846e816b404c05a4643aa32190c55892ba8e63015c93a472f800e1c3e4058e9281131c2c044466b955a394c6778dca84f309e48624133a88213bc099466989de4aeca8c8dc7004249d229dc05b051d13969798415134a46b4442858f01d1138e27489bc88eb15ec05684e488db0da497b43cb86ce0f2a1a1c59525910a9e492870b054d055e35c94d125b21ca410989fa8113107c1a14081802e100400b83f503ca065c04081570e2e21644198017011213bc37389d30dee17e40f094312a310f3e939875c870b121c27685168697014c25241578e2e2164013801707ea055c0f2871710b2065c95d846c85af534435c8ca929b60d2a044c0270cd1020600b84010102171c0f2802705ae001c0cb808128b6022217fc28f04aa4e9216bc5cf010102d627780b4826727343534081804e005c20083cf03ca1c4c04083d9002e065c33594e70b162484277813310e2452ca2085c9035e0ebc75990b1270a4ba416b89d3099e14ec1c282ff1edd0e2636282770b6e0e221e7c1e50e2602041ec85e90e362164a3289c1009a2a120c0c401002d020600b84010102005c1fa83ce8103173404041338b1624842778871229651040d7823d13a61c84a024081802e1004040800703ca065c9ac80898e362164a8d818113ea3232040c0170802022425b8177002e19ac1fa928b03ca1c6c42f842d032e02044e08471257615245da8c41250e3142040c1e5032e13bc27e89f504e209ac4e0877d11c22f4c471847502661cec39b88050ea6138c0408e7e8cd7005c1fa86698e3611b442c464381ce13a44de85ed89d214f428b454b8a96022a0fcc76b050107d60fa8f39220d07d60fa81f922b5152e08592da892732644fa8c0e85d30fd45e8427587ea311210cc861105a217c2168859101a507c6c341e587f6005a0d0c9f517a5055e2389458802f009c03f82e9032e005c0d081570432124c38b83f303ca09d438b8861105a1df409a813b13ea2f9c6018a590bc2177c003886b182109d642f842d04e9079603f82e9032e08640ab83f30e2e21643e7877d025e27d400b864d121607942a585e1183213466d8858b28aa4b5c14a44938e2e27d442c885f106610b41f98b09160250c414342198926055c0d082e9032e01fc10c935909a21df438b8861105a04d409d8a8b1a2e178400385df10d63492268c2e919d5086600b82191a55124e0d082e9032e01fc9ac8b3a82af0ba400b81a100fe065c0ab849326b2328438b88630fd60fcc62e8bbb1ee239f4202821f27c6326a13ac275050f13bc95d951921aa152408386e10d62265c9b686ab0c2e0a1a249c15705d2005c38b885f085a01fc0cb8b1316362c8c1f98af5250e24d44e0415785d206840cb807f1622)) (q (ReplayFast.packedGroup 6 0x4c4c62541ab8faa207474e407184ce06ac1bf807102ba34d40ac871b10b2206c2ce8d371a6611c41c68d248357057469a8071004e312c023c6830e2a21643e788c91e1e011a0aec69100e334c40138c4b134e02bc5eb406f80e201bc01382370e0e26ba037c07117d21b3c303806f26021c1c11b94e9200e25541fa815d0df617cc8a28609035615d41d2853f200105760ae80710e0e53a41fa8955046e181c9fa81df054e144448641dfa7ea01c44aa860700de1c1c3f0415d804e01c45f485d303be2d6c0aa858b0cdd01c62e980710452437449294e90e1605742b58857162a0a7a120cbff092a30a20efc59103be4512114d4e90c0e08a4385889b048227c41c586070452226c49294e90e1609044f8852516b644140ae87b30a460a0c2f8869909b20a7437e4283804e45142cb85990c0e226c492852516a608dca74869905260a0c201424184522d4c2a193f484534d749f18229040a009c11b85610c0e0cc421483df16d108a611493e2847f0c0c00b9536845308a411d80718c0e01c2114c205045208dca74860726ba22541988543085210c412085e50bce1a72114d3f526ba1a3ca748543047e08a415186d485a31dd458942a38c760b4211fc54329d2034c4674237a9d208dc151823f119d0a8e1fd90dd046e0fbc30382a301a254f41ed806f06661cd21edd0dd054615e41fd83ef06a10a8e15182378c0e0fbc072823721ba14dc1fd8524846f039430383ef046e4df429243bf8aea22d215dc13517350a36a23815884331e6c0e0ca7d0432286c53483ed14f611ac53a8715077e218c3f581c1044610fc20293e30dad070653e8219143629a41f68a7b08d629d41df82bb033e29bc38a885910361ba444383db067648f4527828d03810aee1f68a7b08d629d43418a7d0432286c1f68a7b08d629d434983bf0f1e125c5358a6921a21b8c91e83db05760afc15e831a87db0fb43488a748433086453a83ed883629f210cc2190d1e29e210cc2190d2229ea10cc159043229f49ae86b1190a0f6c5348ff114cd08665368a730aae056444183ed03861c6c17e83db043113ae2c585f528aa3bfc43641c188e2070220dc46b083629ea235c6e314e21c4c53e846b26b229b2273d5190b1651544fc914a88d729ec4e08fd908fa29ac2e48a6e8837106c34d8a6a8837106c37f85d114e602e42e58a6e88371a5c53c43ed82b20a145368a3702b2258c52780a314da29cc2ab86dd07c34cdc74543db86760a1452743bf8e2a217c21683bf0d621b8c4248a70877f10045278f9107f629a2199c55b27e50a8e49693e28393183c51087a28313222444881c902cd038686190cb0f72429204fc0d301a202ac409405787ea06241f883f3066613bc070809f0d8e015c2608eff05450cce1ed861307de1a5c1df83f303120fc434784c107b60ccc1f786970d0a11ac514827e877f0d9c7d7433387b60fcc34783bf03120fc426086850d320aec15782a30b163bfc4cf8b6b0bf21b1c1ef83e10dce0ccc4fd43e189ce1c843b442a385463a0428b43db83120fcc1f8868f09820f6c9ee8b690be61bcc1ef872d05461a1427342a38ae23a04398851c83131a3c1f080e10545051e0c489cc81c313bc0a3934325d21aac07081b50d7a1aec4fd80ce877f0074a7383be85470fbc1f082a30836065c1f6441b800a1a141f983f509ce15cc2b485770dda1b9c853841b1d8206d44a889fa89cf146c27593a887db1a1415183f307da146c28b805909ce550c275c10520bd139e151800487db1b9c8f588fc85470f841f8809d09ce13ac1ed85ef07de0fb447c802106da0a8c43d8547042622fc37786970aee27ec20d84211f5d0fb61ed809d0dea0fb41098725117e1a142a386ef0d2e15dc20d8fae91f31a1447c83f107b611ac2f783ef0dfa0d9c0cb86971f190f864ab84ef09d6266c23583e10d0a28ec37e94cb0c9528ee4ab83e30d2e0fbc1f0827314531bc427790a91f5d266e1f883da92af0f8c9ad493986062d62119c20107de08cc0dc4903a71a0562473cca10dc60b261648cc28aa70fec9aa42d196b606f2164c55318a20fcc47393b505922f0c168855302b2099c64383f50e2a2c8c42c80a31fd1239e2a982d102b20a2c27989390aa6314431d88098f8a06f2168c6e326b2255c37184ef0aa618ec93c893905a2240c24d84890b222024682935b0e1a239c37e94cb13350e361c682de8aa732d43718cc30aa632544518c8726b232822a9ca29147600641338553251632d22a9ca29147600641428d9b14762c8c5148c871786028c00c89630b8e32ac25b85530afa3a2a51dc3f518a128e631d8f14945328a46614a318fbe1032514cca126b21b8a511c21f285a1c6c202907910c1286e3748a78942705d4092893a93f3015408e81dd02a1210620f836721351ba6420870b14421ba444381570dc5210634b88408dd31a5c374884194f602043478a748dd31ba419a8697067e551c53d8a69080a088a260c03500460a3a225c4c11f910dfe68c844b06fe35b41f78d1886ff21047078027191e27e4706833b14260dfc4fa8e0894271ac4642437f86fe383c21a819722320b246fe884902b2099c7fe49f9804e323c4fc868f1c11210642086971c19210642082bb004e0b043488ebd1df6323a420c33b0e3e3b621bfcd1906fe284c706833b07923b644208e109427) (q (ReplayFast.packedGroup 6 0x483c018906d09fa08cc0ba9571031245641e780a6801b05dc005869707f61a6434785e906ae008c34283f910fa162403594cf086a1b7445880790b5e003404192ad1ab24e043a6875925ce25acab881f51d7203c42e290c906221bc406080210196529c17f8c93252203cc8ac9273265d032e16392850d52324c4b486e7226a4562060c85b23a9020e0bb84532166083c2198175058e00c48a140798d1e0d5c060895d08a614ec9a4402380461624184402382160424a68884d08a5002e1fd80e502ee1a5c0058023019603dc06b8589010616bc34786990d0a020c4ee91311ab202bc2c48711255a131c0b982430f66043c0bd92d71b62146c22289a300f225020bdc3d1168200646db8189175503de2e380cb82ee1a5c34c86850016008c04180e50d1e0d5c0bd90cb1e4a03dc03281770bd20e3c21a86350c620fe486f90e113ba44c484180cb20e216fc0b380068197024429381fd262e032c98890e3061a4a3c861417b82ee4cfa072c3fb0d2e1a3c34c800702ee002c01180830d0a0d5c07286350b8e08fc3c88167093e131c2a2933881cb05dc1fd80231ab24ab434b800b01061a1434c868f06ae10d436e85e90b120fe422285af05c20c14263806b01ca0b1c1548031006a09342e091b704be44c475c896909fa16e40fa92312ae203c418883410f921f1c994875f02f60b2c7d0417b81ee1354a5d905a81cb05dc95685890b5e131c6ac82e1055e13044118cbb1d9200c4126825720da44c47a9906303ea48c464986db1d720c5407280f1a19645240bd8fac81cb01ac07280f101ee3c22072c3450f961f1c3d7882f072214aa041c08301831a1434c868f06ae0fe41fd895d0a760b1c15480e7065e356426593392251020e34286990d1e0d5c1fc83fb2416257495793270a760b1c15280510e2240fc2e3952d12f64ab412e844713ae1e2471d4051803a4dc2011c00b0d0a1a3c1ab817707f2114c1fd802312ba482c993853b058e0cb41d583a30b51008e0bb90b300460ea41d283ad058e13042da827e8047083c0ba8a130062007c219852e80171a1434c868f0d2e0d5c0bb82bf009e0fe4011808301ca114c1fd92ef001600645d5805101822f7a028d32721ea48340289185109a1c8c377400b87f6002c99390f500a24614426872312a5002e0278193099e002c95883511099064e02781a681cb1a640bb804f0d2e04240c9800b01ca069e6df82cc81cb0afc34c8177009e0fe4084808b00420b8c00581930d2e1a3c003835707f600645d580c1178a2ffc61487ab08f24362060c5470fb1020e0bb869700460afc34c814f01aa002c04183fb01aa022c00f80e701ca013c0a783570ece46cc898856d0eca181427f8576810703541ab845311622e72011c699009e053c15b82bf0d0a0d5c1a6801f00a60144041802301ce03943b381a70dce150c060804f00a613fc2228578834f03941ab81a708a655d42b686ee834f039c072804f029e0d5c3b3844501830fec21e80190ad5008e34c83f906ae1a141a6802105c6020c0a782b70046030420884128183114c06083b080470d5c34c8685069a014c011804f056e0afc373851f118213fc0d384530af30ec41fd929f0aef00646f1434d829e04f404580d101aa0424229834d034f1054840405d80ba3c4414a84ef034d15c65bc8d69043e37a22b5c163175515a643b889e83bf009c0ef4561a9a21a722adc52d0c01151e09a8c528a7f0fcc6a043bb856a0eea29bc303212102ee05d851a85232d5c1484525901619743c04501800a423206dc0db0e12219c42a86cb0a01148e70294271a4114463d58bc489b3034c9a744958ab231b2034c06922d5120629188d688d70af491e44618c1e1e2c8784323905203a439583230ddd0c9619288c48837106c51a8a53043e296a20dcd5115da2be2180c9b51531075e18d81d7112d036e06a80db0d922152172ca95045f08bc20d8070845f2a3c218822f0d222a32117c4310d3608bc5439359151508be003846115220b942188479060220ac545872f1512485c11744618d2e10c2172c4310d2e1184218846b09020b941fd8a8285cb10d45458005147a16440368613138e129c172448188c210c43da8a8a88d71a6c21844618d0e10c21ecc02707b110c654a83e79526009c10c83e7151a27d40578a5088531724003441b80de2a2a1f3ca93004e08641f383ed8fa205621f3ca8b26b22a3a1efc659204d0f6ea6d8480879711842d3412982520f9a102c5890e7505ce1028172871b19241e5438b80ae19f21b2c8e719810cce1b285e8866304d4790431da9ea0dfa180c8372a3d0a9e96c89fd02ad08a611482a387e601c2114c229195a0a8c34d8c7085470a8c10c8229195a172c1bf82a70d22329a153c47b0b4632bc64d80711eea4a8a14fc29f18e208a46568691194e0a8c10c85cb06fe11ec3278839103a16941fd92a2854708a42ec8cac853f08a434d8cac85070c747bf42298dc632bc114829f194e005c3858bbd054632ac14187170cae317a151ccaf04520a7c6538017072e01c214fc6e304522c746578bbd19364d64640815912c6028c15e8e88853b1c5c42c885f0f7a10b4039d28300e63e42149c58b28aa546418081dd22950a0e1f78070846f4aec083951884530fd403841dfa3e61d2a0d5c63511c105760d58fd480e301c40ae8d35004e) (ReplayFast.packedGroup 6 0x22cc01388b7019a023c04982f104de1a4446840f780da0304048808f117a245ca14898081e70fcc4a640e587e6256a070c02712450336060899501c228b403688dd011e024c072890f28561f0c3cc80cc81cb0fcc4b940cd8122023c0e8941d0436280c45585df019903864f6806d11ba03044ca80e1140650744b9805701ca285451389c312e61e5c40787c100da237404a808f01260fcc31d890f05ee1fec4a440e580da2374060899501c2280ca0e897300ae270c3cb880f012a023c28584790d3226ca070c0e113d903364ec9429019903860378a3280db01b41fa897280db03042e8806c819749648ed8437248902c609c837e80db0fd40368978815b023c04980ca80db100404680910126009c37f80e11eae039403686d3135a43e480e80b1233602b44838183112a45fca5e8c930122024c35c874103f646648c88623131223ec19d89fe815b109c05640b18d462092056c08d01d20e3c04880931926464c3d98101020a0e741cd884280db02c496580e5080203840798c931eae1bfc013808d00da46b407b80ad0f6247cc95240ad84b6077c05684f481ef024c04883c9232502c6072840101c203cc6498f570dfe009c04682130162184c27c87a9254a02b44d491f28163038420080e50e4e03cc6498f57011a184c354863d0c9202c41d781e90b7604b2079cf570dfe0244047844f104a1a9435192cb042645b43db85eb015a406c81285c3102a12ac81040e581c21bfc20080e5104a1a8c4d692cb25ca45b2072c1e1011e0392070c40101c2078404a80910e3e4692078c6911315038637f8095011e024c8268db3104a038436992cb044e1164a0240e1811e0254049904d1b660384a3840e581263a12070c3c920b5035e0138916819750ac7f18e7c818303042e883ef12e5030606580c113da009c2ec808f124e22644af899907ea231a065c0cb07de25e2066c0271279032e06080cb284e25ca065c0cd004e032c48a40cd87f60334047899907de176444640cd87de22ea065c40f00d903060138091011e280c11483fb11963c4c2ec889c817f02fc00b8023010202bc17440bb8176001c9bc8081004606a405fcfd90176001a05ec02718b502ee05d80bd0b92008c451877f181d02f605d8081002e0fd468a40bb830202ec0118081002e2fe47ba8bd08177008c00b88a30b922f4c7ba8c02813f11e4214407981ce138a011c079004627d40138b2701170fd462a407993ea01e2041c6e11fb6189203cc079004e020c1fa8c488107009c03c805101060fd4620408380a200c438d885f085a01e401386e326b22184416808311ce19d4a6d85fd0c32185c3128549117e5342041d2870aae09d203cc0310e362184416885f085a009c01182e70e262c6c4e0928b08e2099c371802d0031014638b802703ca0cfc358803113ea1c4c028836510be10b437183ef0dc2152496e89c108e2312495d8c4480a307944fa80270cf100c601389f50451008e0e1801713ea4a2c13380190046009c11486330e261b8c9ac86e318920e5c1f783650eb63172016c38b1f0e0d9437b82870cd1008e01382290386270423880190046326423d94d908fe001a011cca50b161c6c43086e3105a3e1a006ca9302723482005c3ef06ae002c0068935005a1a5c1fc8022805b533ca6886ef045a114c31b884d0f0d008e005800d0d321a3c49a817707f60d5c2a486e70ada15cc2bd8023057e44a40458021003243d405e800708a64afc355863d09be1b9411f87d90481008e1ab800b0d0a0034347869902ee1b9c2b6857300460fec16383d1225218bc229845b0d5218f437b84eb0bea4ff49334023926a4a143548649065a44a4229400d804605dc1fd800b0d2e003423693050d320fe439c868510fa0d5c03c805100620264016801d0056025c04e814f1f9a0a3c04f40798822384a018c357001a002c342869902ee0fec34b83f910fa020c388846d260a1ce42c4873f00a20da406a807925ae27ec1d783430eee00c40ec80ba80f3253c0bb83f90b1202fc41185af0dba034c06880eb05ba10f403c805301c2027c84492251496144204fc9bd22c61b9c6db818905062c2c592826f174901e622188b880a31a5c23693050d320fe439c868510fa0d5c4ae80510a761c442c485ad00f202fc003809f01a60b7406082b7030d03064d588970636043c6d387431e9d027e87a82c713560a942bf836880f31b7427e829300f236dc87a8cb313560c6c1b086e703ae0c4ca8a402382ee0fec005800d08da4c1434c83f90e721a1443e835700462574028853b003216b4149807921ea32cc163851f054a27ec041c173226d01e6028809f136e1ddc0a84023804605dc1fd800b001a11b498283f90e721c442c483ff0e7e208c00c92d700622bc41d7403182e2081c15b90b2804705dc1fd800b001a11b4982869907f21ce4342887d06ae4ab46ac87110b1205cc39f82430f66208c066810f00321bbc96b8db11eba1a7c4c2400d82ee0d5c00583fb0d2e1a6434785e900461a141fc800d01a600c44ae853b23a900c6006817700161a5c34c868f000e17a41ab80230d0a0fe443e85890dba16bc018808307b61dc2018c0d101a605dc222810f020606344448031058e0a0c15491cd236e03c427e93148063043c0b381031112010c047818d01d60344069806b02ee0abc8a194a707a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc570843505221724003800508f2137c7db408d95e64d64577406d82aa0914148853680ab322459280a31789004e0369437004e02bc02a80130f7a0304056806d011e024c46f942b126e0fd4347892f002e0e5c4a1405581c2004e05a87bd018201b40478093002602bc47183c112ce18ec0c3828c80271f3c464801300da0fd400c40138f9e2324009401589d217b43534013816a03041f98013093248f402a84ef0f7a023c049801480ab12643de808f0126147402a9455002b27941e088f4802702343e780b5019a03040098035006616342768647090e11bc2de81f880270fcc05a87cf0f7a03040468377025e004400986f70ed60b6c1c680c1015a01b40478093010223fca158a0f22262862009c0b50f9e02b40368377025e004404680cd07e6030421a87130b5e005416d803701ae144c00983e30c4e06441a183d8802702b40488095234a4e9c1f481ad0026032a06bc08d01821f3c03680cd012a023c06b905b0d4a3c540408f531431035e04680c105b600dc3e780ad00da0ddc09780cd086a1c4c06b86271b66064435283a107b1035e04680c105b600dc3e780cd0f260fa40d6812301ca035c1dd40e5815a10d4036871301020f6446885df283a27da06bc6f11e29005605a87cf06ee04bc2d7848d07e6035c1fa80c1011e0254049904d0f9e02b41bb812f0b5e023406684c50022123414a92911926411c00a823d006e06ec132820b04020ac4824902b086e411200ac093011e324c3ff9009278e413c05684350366005481581f70212246400340158126023c823808f012600541628f0481af03040468091012a024c2899065232e1ab491f93a70c8208f48e78289035a048c91d8749228e00547d340cd8df60ddc0978db125ae1f1205ac0cd016a039406680d701690386013891481af0fcc0138915080205ea05ac0b501e2035c0808091011e02b43de80932856009c3c980e1123e50a40c383f51185038613e828b0122030431d8793011a023c34789e9126e13bc47494291b8e3fec46c40d7816a1ef4056808f012623bca158102816b1ef4047809301c2035c07087bd018202b4036808f0126040401183c12856009c48f89270592015c2b986990169040608080910f26023c08740f18f260244047802701e204b2081c68f13a903c604780ad0f7a024ca1580c100da0564078868f26b227a2078c68f145d03863de80c1015a023c04988ff137e50ac4f28a0f07162862066c80d0f7a030403680ad012a023c04984fd019a0384078815911fe50ac17a8a0f0a120cd42a494d1143103c63e787bd04ce040c013837511bd038627e80f104ce0382078c06d02b200641fa896681c31f3c013837507e6245206bc8ef07820382066c80d031a01b407089f512b60fcc47740c180da030401386e313ea02bc48440c192da282c06088590f7a02b40478093019a50ac1f98908819b1a3c51240ad818202b406b80f1031203341f7806d03ca25b49828978831b0254047945682f71e4c048808f02f506261f7897081e30fbc078418791c61ef40478093166903c6347897081af02b406b83f901e105eea1488ba8207023c04982f681e301b40f288590f9e1ef4047809301e2282c48480270dc60ddc17b812f04ce0564081801113a1040e0488793011e1b8c4b6942907ea2352078c09100da079442c8793011e03c447f863b0206009c146812d91be23bc087d42911c60fd4459410391ea2164406810311d6507c47d806f1225040e31d884924f20cac1f794a681e3040c01380f0820701b40f288590f7a023c04982f704ce040c08787bd0126023c17b826700da0fec00c410f90b21ef4049808f05ee099c03681e50f9e1e4c0468091021e259c1bb83f5025e2344a148135139e22842f084d0821f01b442c863b051a198423880c707de256a081c06d13ca18ec1468661139203de238816081e301b40f288590f7a023c049892f166a18ec36e885f085a01b40ac86831206246c49388490d621b842ac829f00de341206bc06d015a035c07880f3926a008a078c0ad07f20fbc47140d7819a0fbc236896c819b0fbc4b340ad81ae02b44a6836701e62394036808d011e024c4fa898b018221643de82f704ce05644c8863b247a0e3424d878081831c5c03640ad81ae01b40cb8091011e024c07988e5073e262c31d83b90f2a1efc17b894d04ce0a344c0942907ea22f2036c02700da02b407b85cb019902b6060806d004e245c05788e5019a023c04987970f820f04078406d815e01b40568101804e237a056c06d020202bc04780ad11f6040c4cc888082070404057806d015a23eca0e8795258a033479b85e311dd02b60368101015e024404780ad025a2202056c5e7019901b608080cd0122023c0498027015a043c036942b0f861e64a0e82292852178c1bf406d819a02b4036869713fd01b6080821f019a043c1eb80ad00da0304048808f1d6a3a2475481030cfd043e0138187021e0864453839f0d1e2282087c027019a05ec0874187815a0404047809328561f0c3e087990fce50744a3889c815b033405681870bce0e7c34888a0830f02b40bdc1010122023c096c21b026a07343ca92c529dd02b60138101019a03042f381c1043602b4087c697126d04060368027116e030445e80af1166023c049810107320cec46c826f0d1e2342080c06d015e) (ReplayFast.packedGroup 6 0x6a62a08158834f1f4400c40b3816631a207ec1f10a5203f40d2c40d03431f7c0c341939a360684623416b82d634847ba8e0482d7148c0b5837f1aee1c245c2821f1c3a064c21d87e9105a069471086b90e5217f4314854905ad0696291816b1aee10ec3f3842d06fe0cec7029359277637620c9c40505f238120b5c06f1c09047e08f816a8027004c9834191802649220c6c0130e6d0626009882e830f004c3b7417ba4c2197c9014179a346468425d8f5482a7106c0118744825b3d6480141238416083436941178d2e0022087c6911939040e3488ad081c300243488e328013040c05c85cb01c200241f98d1681c30144060c47b0e1d002605a8027001203045dd833b016a014423d8fd70c9d030602880b5001211ec06080e1107220742ec958b14b10386028847b0c9d0306028847b21da02d2004c027191a002460140b98b9603840818051004e02e46b58c5d17ce11ec4c940b9822e014405a86ff004e02e42ec810f018201440918fec821f014405a86ff0172043a091c051016a1bfc05c826f0ba23042070c0e1020717640138ca100a2172c701847b1f622b52070c5cb01c2040c0288d6b08f6193c41c881d0bb2562c54d41038b96040c08bc3ef1a2d043e2e88ace820702d402886ff017211ec36885d108022e22070c051016a1bfc0138c8d017203062e8822880130cec9a280090fc63e8a028c05101c235fc0608e408203028c3d340e181c2001c34c8d2a81e337fca7a8b8a8063389c0188c1081c30fcc0138d9b000e1a64062cca1183227d4719406da6263282028c0af016a03040368db70d26030460d8051134e38d2036c0b5018a0384028806d13ea001c07886b10d2635f419d8c8481e303bc20f954681df27d43498d7d19b2004c19d89f513c64c4c111877d0e2e321417e8269063e102442c88630a521ef43f58e7d01fa1dbc3dd82cf2856072c1fa8b8a80db2fcc0368693182501b605a8051018a2f9c5f980e100da035c5f985cf083e1c2c5f98051251609ac13882670d1230544e083f50026304438b8861105a217c41e88590f9e23c40288b0102a6087c8f494f50dbe120c22b866680db18cc21f8439002607c44788c8505fa0c7c29480fd0ede1db43ef87a1081a0e3c05f806d0bb653e460140e1818234b40288cf90d262f544fa8d26818b02d402880c1000e1a4c06280c987de349a062c3ef08e634b2028c0c1004e328c63780c507f22eec3498c9d03ca435c02840c5804e3174062833b0191035e2e780be818b009c0608ca318de32143498c9d018a03265dd83f318910316358935d0045030634d8006816b026406b8e4481330ecc0628e3701321a4c6dc4099816a391404c86911c6d026606080b50132391205ac0b51c8603040138ca50d1e032205ac0c1004e329405a86830193032471b40b5804e32940608e39016a2e4ca7a85cd1c0d02d638d88630fd6217c21685ab1b0a03040bb89ef038602d4009833b1e964a1c73e8339044603f42a7836e8183009c65280d71c8a2b6438c88590f9e0304a778b928183035c722802701c232940608e370fa20392060c0d71c8a1c6442c8027194a4d1406040e582b224c427d828c81c3035c722802715b23294a7c8e0681af009c65286911c6e269c05a40cb827241ea064c0991c8a03164fa80b5815e307204cc0990bc6381a04cc027016a39142cd8ca5013227d4060c401183902d634d83b31b7211ec4c3826f183a10043688b928133381c5c98ca502761df472240698d4646ea021c17f016a07cc0e580ef279a1d5c3d082250c461d4441087dd2666010c9a584350eaa03141738065034a03249fc80990196035c07080690182045c351855b1dbd01a60098069125614c474d85bf1db9038600986eb05623b2c034892b0a6203842df8ef481af07cc07781cb018a4f343a88043269610d43ab87a1044a188c05a81a501924fe404c82e71dd61bac76c40cb85ce035c37580cb1dd5035e7678317244610341678531071e09341298edd0a9a0302065c2e70dd63b5417682b91d85026699982e71dda3b8c75780991dae0bb418b8ec5059e0aac1298ecc8133004c04c8ef702220c841588ecd00d224ac29080e1041203a2064c1a5016a072c9e681f301de1d443bc80c505ce010c9a5806501920bbc1758337246e05e406b80f10196039412a8eaf28de3bc2065ced31d4a032c74c40f19d7e3a8c0658e9681cb095453b8eef28de3ab206bceed1d7a3b4453b8ee8819302d40f981cb01de4f343ab87a1044a188c0628043269610d417380c91dd63b643758eec819307cc0e580ef279a1d5c3d08225018a010c9a584390fca1f6c3f187bd034a02d431187511042201c3bc843501ae487c1ca880305e64bd4064860081c33a843758e9e81af0b9c1c9888f01820ac474d8edb1d4e032e1ce8191041e423a060cec71d961bac76640b583e64f343a8882110b902b6131826120c50256013878481274c4c62640918ec20562047c35b0b1d0236110837e80db02fc00b862126a500369f4810b245100160028aa507de10c2002cad715de2bcc03783e7000a2ba401384350c760034046836707b23dd4036408d837a2bca006caf307ce0014574863b004e22b42c581c5101242bc0d892ae800b009c10c808d157a0014565847d0d6a0c0c1fa800c800b00145798f7505c900160468abd15e6)) (q (ReplayFast.packedGroup 6 0x30c05d8d2702920424038414980621c6c42f842d0016030c0a480d71c0601447a58c02829300c406181c10c76052407b86608293002c01381c10e26099c98981ca8063042406181c100161c2435c92d90e52084c2fe868f07ea5234a6885490e2e218441681490802189401841498016042406181c10e121ae496c83f502920ca43948213291a53449ed84ef0d32234a061c1df01860e5c0b087090d721ca42fe871710c220b408481cd0a92189403841cd86a653420b0c0c303be0e5c347802722be059a061c3f503be1c5c42c80c302c2100431d8193039a198423880c6839b030c0ef81610802009c31d8267137606ee27781cc8327347c005807d02120dfc38b885f085a21643de8bd31e9606ec67b4161804e064c0ef80c30212009c0b041e98d92138a0b0c16108e210040b3864309ae4aea061c02703d2099c06193131889030e08481e900e21c24133871710c220b442f842d004e030c98988e683d307a4084815900161004038871710be10b40fb8d0d03eb34f40fa93ba83ef1c5c42c8833004653f45e841f597b234f419d8cec83d31c5c42c87cf004e311c1ba826702b2064e200819283cf1c24a8d837f03c3156404141df880204241fa81df17b6008c69d41df8016042438b83f5095907660138c4e82130764200810883b30424005870903be1c5c0ec81e700de009c0f441d9801601bc0f081df03b21c5a0f3c06f07ea002c38b94f917aa01bc32b85d31535077e08481df00de0fd469541e19fea009c0378c4903c20fb4084892527c6182c9ae842503ea25bc2ba88b50c6e150c0f3851a83eb182c8f78f5f077d07a63fe8c5c83c3009c037816683bf077c7dc81c083bf01bc4b08b9702110746510892500de1a8423a418595fe3e445c141098212009c00580af1fea100a0b3c1cd189210bc693410983a202bc3898709038253dc2b3810902ce3ea42e7869c82cf1ae42b9933908c20d64191410983be4f8c0e086930d1e001c0e8800b015e009c20181e10e12061431d824b0ace53dc389842307ba03a42ba86cd2232368c3938637047604241ec8a4902cd07868e283dd0985077e057806f00161c24013871710b21f3c0ef81e10cae2eeca7a8b0083c312bc62e41df80de02bc00581d98e12035c32b8c0283a300641338027001602bc0378713034e07440e081d70d1e072e0e5836483af005c0138c9c83a33fd4013806f0032099c0e6d3131891072e62e829d177507060058196835b4c4c5dc807306c905b68fd8bda823f0fbc69640c9857608a2047cd3f04de314a014c4490a763a0a005c0af0052002c1f78d28810f1bf47a68595006d0106013885320dd002e005846d07de009c0148c49001601041fd863b051a00a459d871710b21f3c0148f371a2d0106005827d00160104043901323de165450e40878082002c8f7863b0e121c4c01386fd06e2409c3499453090a036c2f483d30472021c08f4041811e00a4005815907de010438480270c7626ec559846d0305023e1f780291a51002e1fd8029001612dc028400b8016023c20a9525067e19cc2dd886e811f079401480c880171c4c34e835700160f4c0d681c1134a105419f822b078a023c373801d005e40cc925849109460adc0b641c1804e00a41f781e5193a2cfca7a85cd1a35002e389869d0052009c00583c303ca32740f2871510b21f3c0e581c11519072e0f2802909ee38c20e0d4ef167d002e01387130d3a0fbc005822e8053184c014408f87a6023a014c3fb2a4a07940e081cb284e009c384872d083200a400c82670125072ea1381c12a4a079469d41c18382509c2eb83fb06a218e49aa41c18396070403787130bd21144a1386130b221c24013865b12163be20e5c159038201bc38981cb091e17a20e5c3ef03821c4c1fd86610dee1bc403785e90c26489477c41c1838205641fd89cb07de2cf20e0c3ef0cb6154a0ddc63b0ec2099c03941b3a02e4b9a0c3c1a3192d037641f828c80fb03746ba81871ac207046bb871710be10b405e807d1ae206cc1bf92dd0d6233a48808d72836735ac0378d78830f06cc0c38d6e836703740e08d771aea1c5c674885f085a27042388d791ad60a1c6b940bd80fa35c434381871ade2f946bb89f50179061e6af807d837635bc0d9807d004e316c35881bb1ade35cc3e88159109235aa07fc0ff0a4e061a03ecd79038201f46bb41c183761a446b7407d804e316c0dd8d6f03620e3c06e8d7512fe260c38b8975190a216442f830f0f9e20f421686670dc215240578be523c20a643d681c104da1a4c6a98d73095215640c6837f0c1647a403e8637046a2d2a0e0c0272626316a0ddc02718b633a41f989a717c906c60d880d70ba235da0d8c1b107ea33a20d8c37f01ae06c46bb41b38d2235da06bc1b3017a35e406e80d71aa635d40dd82fd190a1564358935d06fd06ee0cb81c1010235bc06e80d71aa635d40dd8d712626099c91e8be50e2e217c21682ef039615641bf806f1ad5072e31d8b470dc21ac4a21911928be143c94290430cca419a0e0c0d71aa61c5c42c88331ac2547c6b7802702b21f4462d41bb8d0635bc06b8d530d0e35dc0408fd91ac1035e349869b1aee035c6b740dd81ba06ce173840a81bb1a3c06e86971aed037601380dd1add06c631080270bb22a641bf8b4b18b605dc998821d1e5506b620b86c30679) (q (ReplayFast.packedGroup 6 0x65c989826700324f0c3be812f06e6005c40285c91a82134471b40a1871e009c00b8cb9163e32c40cb80df014208a206fcfa9032d035e085862f27cd030e1bf874f045102de085853d2a05024e0868246812304b411440878b8e0082041d447092e0a2c13e899d143901de041804100ee2b140108e170d36001c0438b7f0122271c6ff409187de346a043c37f0042385c0138c91006a1a5c70a40838042174470b40778042385c1e48d1b083e0d9c44d85bb2895010601085d91c2d00d6a779567092900ce1f78d46805b11ec3684021804e0084019802d29ea1b8a016c109006200b401180210e2e21643e7802701860fcc5834033804200c45c0800b0212008438b88630fd601f41bf821f0876101417c8e00805b00840188027080e008438b8861105a00c4084800b0d1e00b41bf807d1c362e0410f869310d236a2016c68f004200c40168ba900421a3c0138031005a067ca7c8a47004207041e3871710b21f3c01880270e8e030a016c021004e00b401394f511cd00b6a7a819e80431c4c0188109004e00cc38b83f310b2217c430842d105a0084011803504522ee473b951b13822edc0288471005900d603b81090042008c01a871710be10b4019839707e600c4a7a8c0b13824a2c020847104ce0a1c00c40778212008401180350e2e2184416885f085a21644198033072e0fcc20f80310e122bfc5818b091146193c0608afd010611c42b78050804300d438b88630fd6217c216803307e60e5c1c78713001600c401080b70212009c0438077173e2e545a888cd17462c140488f911e8e39f42af85510d6607c40d2408781ae0d9203bc31d29ea01f470a875b180d00d601880210212009c03b803307e600d2022c01726262c7a01ac021001604240188017004e1c6443187eb10be10b442c881b0e2601140439227006600d406f809316fe2c142ce80ef08e20a1a06fc01701af19dc4be8c608127024ca7a80d71cfa301a049d4f5043e035a048cb51250e2c1201ac0210069021e2508032808b009c0058021006204243848019008a1ae439480df0ed1011600b8713034e0d9464186770b0d00ce0188021004e00cc0224077802e08a41bf94f517290116022801702de1c5a022c017189900ce0188021004e00cc00c8267012500ce384803314424b64a6d8157084e0d4c0f488be806700cc68f93590042349c020c1cd00a100d605b813e80671c5c42c881b0b3e16743898031004202dc0139359006654dc23d80508067175c34e40218c761c5c42c881b0066008433084710b390086013800b00621a3c01080350c76099c13e82850376371a01ac7130032099c142931306ca310414e8bb4804300841b380330e2e216440d803501121674238846a806b18ec078802123de0a843c040338c7603c401091ef00621c2401982670032198440584890dfa00d420f838d006e049c43a82b500ed00d6018803304ce006434780af032500ce01380332626311a019c00b00fa1c5c42f842d10b21ef4389868f004e0fcc0d640218062002c013802102121a3c019837f01ae1c6442c885f10c210b441680350c760244623877d27422ce44358cf6806b1ef43898267050a06b2019c0f70c7603c4018800b004e008438981090d1e1c2412591ef016e48f434988731eb64e3c15e80071376060c2538037135601040ca85e8804300cc16d91190d921ac4018800b0d1e47bc384836d07e64ed47a1824d006a008438981090c7619340de912509fa09f47ad8693028a021c23892912a9a0adc15a871710b2217c003881b085a0a0c444859d008a0dfc06b8f17030900ce0d493b502121a3c8f7863b016e1c2434984a701e21e0c01986cd08be072c6e741a98d2647bc31d87090d1e03c43c18033006204240d484ed08ca206400c81cb8afa21cc42241a98062042438481a9034e12243e8923c8353510c35880270d1e1c4c11483650e2a217c21692dd0c76009c3a5859307d60f94a6e8c7f091211bc2db872c81e30a2c0d440a1843e028205bc6830062042438480b701e2072c5d0800b02121c2418e94f5144601f20e5c00b004e08a458f8a2318c103c605b81c102121a24003800b0e1203c41bf807d039a288c0188685170503c638b88590d12140a05bc689000e03c438b88590396546c08480230e2e218c3f58861105a1b14357803100161c241bf807d1fb207340ef8a21054e02dc5b641df98160fcc68f41cd8016042403e837f0e2e2184416885f085a2164018855903ce18b420f821f1671072e38b88630fd6218441681090d12001c018800b0e26009c0ef81cb045219dc58f81cd18c1077e005810900621c4c013837f00fa2dfc10f81cd816e18b42ac9226839703c401886c50d5e1a2400394d90276072c58283f3167d072e018800b16a204245ca871710c61fac42f842d10b2206c3898709004e3d2c4dc922716e6288415340f1839600c400b80f08397009c0058031002e0424114867718c20286a1680a10d6d05be42c87cf272103c638d88590f9e0dd41338019123a03c2049d28b0125058600c814984ce009c98986e28187313c9cb83768177096c351816e80630fd420080c3021202ec0b08149001600c438c885f00e2343421681f48293030c0a49359038105860a480c303824d640618149080207048f7863b02b226ec2798a1d0c26401a0a4c4010212) (ReplayFast.packedGroup 6 0x16dc1fa86f910e25014a4380991ce22c8494881eb0902158204cc0070b5a01c42a5862b135501b63848589278608144b287c50711018e2e3804880a301bc00440418022338c020801a80930044013802d00362cbc61e94f519a500b61fa80211a81004600881e50092002c1fd802c8093173400883f703ca012400588050ef901260f2800b00830fd46a0402d974e43a4575401187ee002c0f28cb880130044348802d0012018c008400987f60022018c48b093a1fda016c031004e01040168c9c8083045c00840318062176400840318022172c00885d100620dfc0ae8ace8063004408b8031005a2b42018c011016a1bfc012869100ed00b6348801180220024347802d07ea349a016c02d00121004013809900622f9c4fa8c5c8063014401680310012004405a84010d1e009c38b88591066547c020815718fe30e449489250aca072430681d10e160c8a020c051005a1c5c42c88332a3e218c3f580310012004405a840113ea23dc5e48c1717f2288438582a680630024016838f07ea014401880810e022702018c00900220fd43478d26802300440248008802300b40138031002201040624011802200b40138099016a01440368c5d015e2eec19d82fd0e2e155432b8c7f0e160202036c02d002227d400480af07ea2f52008c0310022349a018c027013200b401880a118b900c601680090802009c05a803101ca099c036829d26262eea036c009005a0394133806c8143061405a4099821200b2020c401001100b600483f51a5900461fa80098012174c008802d000a040c008802d022e001201ac47b000d00b605080408023014405780f70172004471a8035013204d45068c1a802300d407b811f0172360c10d8099026a1a3c720801104ce0dec3e787e31cfa0a1460d4011823e03dc05c80351b06086c04c8135005a009c0bb80111bc610ac69681d501460682008c78f092e0044a23923d015e137205cc03521d202660138035023e317410d80f71946047c0138c5d00121c6443187eb087610149f18098805b03dc013802d0082328a016c03521d200b42388177006a009c33d80f70d6a3812016c03501ee047c0208d831c0a086c06587e3005a38d43478e411cfa306c9c78e3c805b00d407b8041005a381201ac0350143171c004403581ee2e440138b1b027e53645be400980121a5c01a4063822e35f2020c021016900d6004868f006a38d402080af1835010601a8027134e328a01ac11f001200d40318d27004602bc5ea40358d1e002601a8d2b006a047c6758041006a2cec10f800900a2064c69686911a4d0026004821f00a21564a1e8d2c808301c401ac0df006a028400480de806b037c01a80270012043a01ac0ef01be047c05a80510012038401a80b9043e049c3e78f370206178c3488040817302e40c141278fc6209c21d8405016a014407086d30ab2544206fc11f004e03bc06f816f19b639044738127003505be08f802702de31746c18ccd29ea006c02381b082df01440b78cd7032a33720c9c559287905be028811f0336064c00d816e83430fcc60d419b804e328c11481958e2e087c2ac819a8327014405a818502df38b40b7855907e61f9c4d08c1a830b011c010416f9c5a087c1f98e7d183503be08f8b4d17122e3c0778b910772212c1f98b011e960142077c00901dd037e05a816f01be038472040df82de061406f8e2c830b05bc0c280510ab2064c10f819507e63f3c60d419580a2156420f81170da617f431488310fd639f41f986911825064e5c8811701dd061608f8d83022e060e3488d7c82df02bc05a870b083e047c0b78d811c56288c5c7416f80a21c5c430882d023e05bc5f38c1110d62c020b7c0510e161c5c430882d10be10b40b781e11af505be028871710c61fac42f842d071e4a1c7c88e7d1e8e3d2c294855d063e07c420689df0341055e5dd8023193905168f78a070c7616240e288da827f04d409c8b7c823f042407b811e824f011ca7a8e028213002c05a40f78ba2176408b80df0206045c013810f022e1a6c00380ef0d2200d434b8e3281df1a445c540df822e02863488e2680c702d4022c027004201141cb841f11260d9caa3870b0d7e10740318019014224ec78a80af08b22102050c3f3133d018e3858397083e224c20e91f72a8e20a436086bf14420d9c02b89fb25621ec40558517090e47dc1b3893b1e2a21041318036808b065c02284a100310116133801b002e009c9898c3c80370e3c00b801b16a2011403e802729ea3182022c71710b21f3c022802718c10116a7785cd153d006e1c781970e260284331801b0042011438b88630fd6172434e8709004e536c97882a7084204c2022c0af0032099c1c78197004e037c022801904ce009c1c780170e2e4c4c42c8bbf1906075c16487bd0676018a06fc0190036009c260896304ce0284331838f002e065c35c8699057a1da400383d127d24c4c15f8b1f177e320c051889680370e3c00b801b0032099c989861e80370e3c00b853f01320e3c00b81971856006c02b8d408037398c19d871705fa321442c85490d621ef404c84ef0d56006c28d40cd9d120ae474340a1871e005c0cb80a126261df4133812f003203345048e590042172469c84d11c5d03361c781972626099c00c80170e2e21643e780df0042247469393c30c8203347a940df871e)))) (q (q (ReplayFast.packedGroup 6 0x3cc405989f300de285a00dc021003602fa00bc0030032005c00dc71710b21f3c13380af0042009c011800906ea267c3858cb8802f000c00c80af12c6002c011801b002e2cbc6708bcd19a20cec05180cc8057000c00580af070d000e00180230056365a016c613001100ae010802d00221c440108073080200840168011008202ec24c802b0122022a015c04100061c5c42f842d0016008c04d802b131a24042488dc30a924a1c3738a1081770104010802d002202bc73885890e22052c0a080bb21aa022a05dc0210e2e21643e78e71025e0ddc1fa81d881171cfc1408367075d01ce2c5800880070104010802d004e02ec341849704ce09f4145868f000604bc039801510f21b8a039c5c700410106010802d0022022c039870b0082100405d91ef0c7603c413e876b00921bf44dd87f700d713cc004404180e601ac0458021005a0044039870b0b1202bc38987710082184c13b869c80e70fd40398021015e0fd4045802d0022001c05d91ef140e18ec34783550d02287423588730b8e11947b6408b8116008c6cb408b8042052405d404986ce1bf2016c5c90041002e1f7802d0016008c024846d1a8101260058d488083009c0b3402d80420044349800b00e5008605780bd00820084024802d07ea3c2a016c021008200b402487d1001218ec347868301160562024c02d00820124010802d0d1e3534010802d018a11b46a440c5818a008467940c5804225dc0598be0817b008469180410042303c016868f1c46276c1f780bd016601263e8804881670e3c38b885f10c610b43f58f91250e39f47a3831f01f9022e1fa82d480931a4c024407380463502016c023005a0084013802305b101060108027197e009c01080230c3e1c4c020868f06c9010601380210116326459380230c3e01cc236871910b220340208bc7018e0024238869305be001c3cf8c8a80e70084011861f0c7603c4013808b1932251463480b300e62f1c142938f04f205644058f348167009c011861f0e3202cc5e380418d260102059c85f085a216401380230c3e031c00484710d260b7c05940738c761c5c42c885f00121ef421680731f22099c35889d302b1022e0108027011503061028144817f172400840bb81ca539c06e40b5a6ae0022001d0d50005008e0578022812306bc004408789be01fe2f980088047008c1f7802300162f8401180f303c9008e03f89f5004502160f18008804701fc0118087010901fe013807f0e2e216441987cf012200845da80090b16193c7818376812301fc5f040858c7e01fe042807f0e2e193401180bb2a624a2c238826707ea00240a982450032546411b8cb307e2515490d8e8c810b01fc05f871710c61fac430882d071e193401180bb07ea054c5838a5f17d6241460f843b087e24cca19831103fe024203fc08500a202d405d85c700fe516c67d405d8f1e17242c584e700ba134205dc0bb004e173401084928177009c1fa85d30b360084011850c802f005c00d8cce813303040034091946203fa018c031140102067328081000a009c65b8091174a04d404c8d93043602e621581cf034602a613980088103173404040a18bc2281400340819c2e02041f98d3e81030284040409181220022050c027196e04ec0508def00a2392404c8d93185210ac08040a18ba6392400480a10b92001c0488ba50132364c0548e610ab2046419d80af185102a602b8d3e8143385c04c809102562e940138cb7030e09ca04cc3ef1a7d02467328f751a7d02167f7800881032e9469f806b9eea0022031c695167204e458840478dc6399c61687731b31004602482bf0b8e0042020c2850091004600880410afa012413380272626024415e8eea8023173402380490082009c008800103820d240cb40018f1e125c8fe84fd000e18ec15e828b050a09f43418f3d055e287493b800321a20c6c7649027023a046c27489ab00d60c3c0bc87310b8e0e0444b87f301a603ac2dc87091e9e07b436c81c72a2a14d400090b8808f17341fd8011008e18ec03180490082009c389800707b2171c2be865f1ce2050415f89ab2016095c1fa8370808f009c023819f0fa20122023c7130082009c1b280470021018e0088041010a171c3418015892e47f41b1801501060e1427680a90d9a4f9405d931a8093018c0e08b5f0091018e00480110c760a34010804102b249e4277804908020fd46e382610b22274c3378132809300440ac8041009218ec146802100121a0c16a40498022012401380470dc501260e08e1f0382009c78586e280831a3c008c027008200440038181002e02047ec871710b200841fa8c45268a3002020c0110b8e02fa008c0110082333c00d83f519d9010602485c700c60104008800719be02bc5e68f3119c233241fa804480c7018c008801b08020fd45ec406380921734008801b0082018c1fa822e80c7004438980630e32218441682e70092006c0208197000e1624050887101321c24173806d0b761a7435c872881330f6404c40a185ce02841fa87708143217c21680a11bca369472340a190c61fac430882d20a63e046f640998132536c7b040998b1221c4036870901321d2c1fa8f9b0b8a17f47cb807081331624438806d0e121be404c89d7168e129c738851d0d4e1ab4a0281dd25c60f9410a80ba81331624438806d26b21c242fe861b0c3a) (q (ReplayFast.packedGroup 6 0x16c018814d09f60fd402a8083002a47cc7ce8010812f172c2e4814b0b8e03dc2be812702820534077803102a2025c32d82bf143a0fd404d91f32015054615e80ee8297197c077412781de197c07785cd256a172c2e480310b8e15f407b810307ee4abc00b89651b46049c15e809a82070f64122811f23b903be07785ad247903be2e580168183172c054806e810b16ec0424055806216243868d57204e4a9c1c1837080630154348803081434fdc13082e280630154018846d002d00c602a80310142016c24e923d002d028602a8031093a39c2018c0550e2216242e680a10b8e03042d79015006208c400b40c180aa17242e680a10b8e28ac122811f0d1e15f407b8eba8143028402a8a07002d02862e68055004e054434780a10182005a04dc09b24c1030602a85c701820052050c0550b92173401381510d1e1c440578589002e47bc1fa863b0462236c1aa8267280a171c235812708ca4cdc07b817b01373f14003926880ab009c2e5809b025e000c02a81030282052c0d78017015e404c46d90d5014203bc2388a1e835f172405780550006026c0978047074e031450f8044830702f450f82288207015404d80af0b9a171c1fe8103048a047c758808f0089040e037802d2a49015602a85c90d3a0d9c4b2801680ab015404080af013604bc0d7409b8b12172c2e685af0136000c00284710102040c0db805504de195441d87d7030654020dbc5cb013606d604081a587ea01ba043c0870a0d040e2e5809b010202bc059409b8136171c05785c90b9a009c0d280bd033600841fa80448043008400280cb020655a463641a58b1216bc23885c90b8e173400280030136009c0d28229033603141fa801b0c9e20d463641a58b1216bc23889930005026e04580a90b8e026c05780030346009c1b281090b9a0df40028795066203341fa804082f3014404540f187ee002a00ac5c90029025e04b809d09fe03c20b7c159001205bc0bc888a822f02fc50683648127174400b83ef0ba201bc0498f9f0909024e02880930ba20fe41fd8297036a045c08cc073014602ca08bc0270ba20fec2e381188127171c1fc83fb0ba205ac0da80510c6e4c2401381a502aa0464049811706ee1e9403985051d2906b60d6800a836b1744028802283670114051804683634994003926c835f000c0d6ca0d016506a6792800721b506962e881a4834f002c09d8022834b0fec2e380270ba603ca031c06305c904d6072813501b9060e00581350045059e82e924705de480a0b0c711009100de01b809380a2002a02ac081001500de0d2801b0452087c0628055006e024a067c15900fd00de21a802101de002c37180810352061c1b28167030601fc19d86f702c21ab4353832b05b6096c12480cf006d024e00d8229043e069401080e51e1a1e643f4800b0102069a02ac229086a069401081a300161b8c0408365067606a407280550aae024c77082971d0d06a60c38196834f39f41b241a587e60312003c4bb000d068625e8006833f12fc003419b8ab2001a004c5f50011065e2fb8008832b17e400441938bf600220c3c4ef001106162788008830706d400441818bde00220bcc611001105be30a800882d7180c0044167836e00220b0c597001105662c8800882af1d8c0d94069865601a20a9c08105a502de26d80b6824f18ec439400d8992003203bc0771c31038663692d1227d024e0408f83004e006c02a80c7043e23b40498583206d037e07280e1024e01cc1bb80810f9e3f4c06f40818d2e020400441498e3e47620a2c617001104fe233954e8103457c00b40038006020209bc00319fd023e001808e8267000c0b540c98006032202ac00300a904ae0018510800b000c0024127800615c208fc003052104660018938822f000c1af410f80061d0a084c0031fd5040e00187aa81ff000c3f740fd8006214207bc0030cd503ce001830281e3000c4e240ef800624fa075c00319e103960018c8881c3000c6b440df800637da06ec00316f1034e0018b9a819b000c5d740cb80062c2a063c00318cd03160018c52817f000c61840bd8006308a05dc00317dd02ce0018c348143000c488409b8006394a048c0031b39022e0018e6c80e7000c6fd406f8006353a02ec0031cad015e0018e24808f000c689404580062f7a020c0031a9500ce0018d208057000c5a2402380062eca010c0031789006e0018b24802f000c00b8e6a803353bc09a90fe802f000c00b80331b31005e00180171c9e01bc71e40178006005c5d580270dc6006c70e8f370faa1e643f88019086a087c0578c2d240a37cc71e8057008d006e00185c71c9e02bc00180270dc6005c5d58c2d0036000c61680171756087c01386e3086a1a3c73380471cfa04bc09a87e9026e001441680a11be5006e001808104de252c71e87d30faa162c41b8799105a19542389455025e340200cc0031a8d005e0018d4700063f72008c0031cd5002e662800380221a3c001800b015e009c20180230006004400b801900ae002c0228e36802f0044347801a8023005c008802b004228e400b80030042010409b812f0efa2562020c00302c1004601086930021005e00b802b0016008c004805d00e63644015801700ba008c0208e5a80e700ac00b8023001201740578c2680bb0084a738003004e173402e4041804202fc2e480070046) (ReplayFast.packedGroup 6 0x3f602a901481ef01543ba40f380aa1d12078d35f000503be6c7800281d701540c540e7a1f2000a072c055109d037e02a901681bb3f2c00140db9fae000a069cf570005033602a932c8197176400140c98e0a000a063c7030005031637f8002818301545a7407d80aa01f205fc05506b902f602a82448177015454f40b980aa2a8a059c055153902c602a8aa68157015463240a980aa3182051c05518d1027e38f8002813701545f6409780aa3652049c05519d90246ab79432811f015457d408d80aa04340ab40538a3e014c47992091032146a045c5d10005021e00184cd0d0e0354042c4b50002211a041c97b2282000c38e83de80e7046c0008ae280df066c814406d80061c7c0a4879d000e475a035c0270002000c348837f0452392c01a898704de0a8c612405d800601542e8892080370154524801a80ab000c1ea805480b712e486d4057a40247fc0038f7e80ab000c1f785d907f6009c000815500c63a42010cf5f0041011e01a85a2808b1a4400140419f263e5201bc69b000500ce79281a121b500c60858380805702c4114402390ca000a010cf490af9006e01382450d1a055484840058006001424f401980fa023418040178d0e000a00ac69700050016345857c8007000c002800300290016002806e800700c4010801701d6014403880810082006402280470aae0cec00d800300463b841608eea8047014404086930af9006e0758081008201440388557008a009c062801b1cb9005e1fd808100420104023805100e2155c00c8045002e009c011829706f2258c0478ec28047008400c802b03660204020804700a201c42ab83e080430064002401b88fa027c0194019802e009c028801b0c761a4c341938f07e600649ce800102b200b495b8f7710fe40c41b8401b80060fcc023801b000200ca00dc05100e20204020855729fa11f441c8159005a20440434019830a0662008c1a11ce6436a005c57d09fa4f2c08880e706ba0b9c1de400983524362002c3f5000200140048011003215cc040837300ae002c35a84710042005a00cc0090d1e000c0408005000201cc1b980b300ae002c40f401187de0024040800506e6000400580050012020400083770faa1e6405980570046024402e81010e66056400880730346061c0ca40098012001405f80cd003205e400d808a8033002400c808a8043061c28b4009800a0dcc000800907de00847fa873d02aa03cc08f8f28804300141b9800100160024002837301fa06b40014009804202cc010800506e60fbc0008023006e0174005842b002205640b5807f030e002408c81d2806f008c0488f2d00ad008600283ef00a2000401080cb01fe02f405d821f017100860108031805a02d400b4021800a0fbc028802101a603742ab80010e121b740ac802d015201fc00b827b030a01ac4d380030d2615f425a83331dd50086028801b800204cc09d83730856056401680a900fe005c0d181872852028c06f400b834e015a002c027000a002c00cc02d1ef100160638037005a002a000c0af000a099c2e580010006006404080270016194441d84770165006601380050b120004411825704b2172c2e486450d3900162e580010006172400285490032009c00d80210b8e02bc07b83ef299e00c400b847101b6147c055806d0d390086013801b0042172c00c80050b92022c0cd805c806301544c9803080ab02fc0cd80bc806308a40cd83648043177c049401b8b9a02bc01885cb0002006c0018019000a172402a85c707b20084122811f033604248dc40558b96000400c801b000a000c2e483f50b8e00840cd80408037006400285cb0002000c2e484710b8e39c409780af022e066c05e89a7045100662e6805500320fd42e385cb0062025a002c0270b9a00c400285cb0036016c04185c90b8e0f6447080848037172c02d80050036020c01885730b9a025e12283d9010b047c75a401981020212002c5cd00b6020c2e480050b8e39c402a93e507de056c06040058126020c00d850f0b96001402d858900fe065401681a3004604dc00c800a80b70fec2c4801b10e2173404185c900b6133c2a5405b806217342e583d90b92000404180af036a00141fa80030b8e4f94470805b23723dfc4f3817f2726429202ac5cb01020fbc037401b8b9600042e480830b8e15f405780810006025c03983a70b9a015400d40978b9215f404085cb034902162e5806e810717342e5808500de172c0008083010a3b0c00180f104de0fcc05940858e120214016872c810b020c2208eea8107172c013803107b2480c04183f50b8e040a041c5cb0002000c057805b808a09bc06240218452264c05e401b800a060c0108a1f0036039202ac005026a032409583a71326006e00d8f7d28a231b200ac3f300dd00062e585c90002171c515868f01ee15f401885890b5e173432f8659000a01541ec80af002a013c94e82c302ce477405e8221017501561fd8055089a172400085cd0b9600c402a85c714561a3c2be80f7058a00142b49097010901562e580010b9a00142c485af0cb2197c2e485c714561a3c07b857d00620054027929d058647741fc8167021d005686f91591f8a418c0bf81250405000634785cd01de005495a80970b96172432d82bf1ea601540a18001002101562e680ef002a016c4f04015812e171c8fe85cb01de))) (q (ReplayFast.packedGroup 6 0x4e000845d00be4efc2928e80801f003401b8001001e38ec015865f11e5003e002801f00523c9400a8037071e025c2be8f6909fa003c7df850f0a2a004c78484e11e7d003e00280971ed2005401b84d9080202fc7d680fb110a3f241898fc10a6600c400682af07ea3b2422580e509623ef40f8800e806300a40068015006e000400f83430056025c0f5810709b205ba015c0271c76265c32f805f241206fc14740298196007c006800500020e3c01381552926070c0b8811d1e7e1e347aa401b804e00ac2be81231dd604e4020400d800a003473d4011806e066c038400d8196000401b804f008a003426984cf00a500360658037009e007c15b8ec90002009c1038ae305860114748800d002a004400d9243248212e40188eea8037070c0658037009e000400f838f003248048ff903b0972012c2ff8eeb23f2042c05b857d080201aa00cc30f019600dc027801f071e421c3d6875f2676416482b84b90ff23bac05b90608023032c01b80010032017486c801101e5006606580010129004601a8018801b003400a80cb006e11a425a80d50022013c2ea89eb00a9004601b846927d212d406580df0b6e0014023400d8b66001400f8161003600340088f7e803716dc2df80cb003e14e406f811707620adc0028037008d00462d9801f02c200dc25385b70b7e005400280cb071e009c9ce8085096a11540068fbf1e7e3f1c792804d00ce07f408a81690ef6063412782511d923e8498d8326801b00dc065939d094e0054027800d0a320152005d0b305c900160028037094e16dc0674007819600dc000802702aa006c03790d8800b01d40658037004e001401e80071dd638ec0418032800f007c00a803b007e00f401c80cb006e0004013857d000e1454604903b1ec23eec2929140800f01d406580370002009c004805700f201147dd83070051001601b8011000e0684775800b1dca025c01b8001000a143c0098075019600dc01380832165004e2dd80ce801700dc00881a11dd6025c00380750196000401380150afa13f4032807b0ea21d4c3bc875f008601a4005806d0a2a051c8179091014e070c3c2400b806e004400381a11dd6025c00a857d00ca01ec3a9875f0ea21de402180690b761fb426c8885011a06c493181f300e6004c0059240811b00dc008800703423bac04b80150afa019403d87530ebe1d443bc804300d216ec01b857d0a1e033a034c4fd019600dc013911b22a6020c28a90710ac64032032c07501da03d428a806c808701d406580370002007c1c7802723c607bc0b2806d2122044c85d4011803e0e3c02185bb22aa004404b91d901ea07bc0be93748023007c8aa8075019600dc1c780271dd638ec07c808321b600448f24043808a007c3bb926b00ea032c01b8001004e01a49368535011a025c8ec809924ba028402180791f6602740044043806e07cc07a8075019600040138043035205547dd8064814300542be40658386019427e840107ea029c3ae818906160c6416e9232813b007c0f980f500ca0e3c01393cd02fe1d443aa877909ca0644447923324861e148aa80ad1781026604b91d9019600dc00080272282127c28a90db0086416204bc0cb003e05cc066408d803e14d43bb926b00ca01d406580370002009c7758e3b013203e48a09209093e027445790db012e13f482c804323b202f404681c303b6490c05391a306260bea034c01f0eee49ac03a80cb006e0004064802701423bac71d80992282482404e88af1152436c04b9059240216d4057804300d2476491980bd011a09440e185a12485028601b853d0dce036204cd26b00ea032c01b80271dd638ec8a080970b6a01fa04bc01f21b603e41c7915500224dd44474079a0ae001c82c407389fa001c82b8581079a497a035c01f01920fd402980a100f21612023c0a500d5007e00a8045008e032c2dd85bf006e022c000801f002e01cc0ba812511e638ec2be9063016a4b0a039c0470196425c04580c701c60344108816e803f011c0c79097004e01cc07780370002022c07581eb0036007c775819b02c6025a00fc03727ca04f400f80c2812f009c114837f02ba290a049ce3b020601b2023c045008d02466dd84b4808f011c01b8017018a009c0ac802d131e4e542e284a70ca6402c09f819306da04a203ec08101ae02dc9ca40778afa36b2023c093008e01f4045803700d6005404b8e63033600040488076812f024c03e8001015e269c0ae8c0e812700dc04980cb15d5024e065800101322b3203ec037008e022c0138cb900fa032c10c407d80d6009c0bb80011002326466180350336193c41a9432808f022c01b8015000201f406580270162011c05180b3012d011e013800100fa032c02380a90272024c0aa80f300b9024e1fa8092808f01f40138035017208a4055819b008e3bac89d80e10212047a05cc07d016704e402340b180fa009c0598219016202e405d819b008e00d4775913b01ee042626c86b107ea0422010c0810afa061c01040558afa015477540bf822202fa00dc0270002032c00d4123804e15f40968eea8187032c0ba406f8336030a02ac06f00d5006602a8018823f0154168400b80aa002a001c3250005046e091800282330674001411780aa0d3a087c055035504362ee8002821301544d8800282070154470410182a6000a07fc0550261) (q (ReplayFast.packedGroup 5 0x3c003800111e648240048817074a03c2005c00f000e0004002801f069603c423187cc8007001400f80c9001e08440038027028e0034005800908e2014404083350902000c01182b3068e03a47758089020a07ac0b18b43033608a45ca80c11606036c985400f800a003c003801f002e4ef406483b7005a4002007c00500264e540038001003e032400783a3277201649b38017084a0abc159841f241201440408027019602bc2d882dd0dfa47ec32580110d55004e0038001003e0324002800f07464ee402c8017084a0abc159841f277a003490480510102009c39386d50196171405786f705ba371c8fd8011821a3bac0088c2114c2302c04d80251785003e002800f131d0036002861b000a034c0cb800b800e00044799209000a020400f80c90236002c06980dd028a01fc20f939502321bec1e581b9231a528402c8401011e05b2005c0050236001c00088f3003e003c005889b0371002e002800f000e000490483f50802002c03f86f7002e371c080400b800e000424f8005001e061c00b81008013001c00e802f008a000425240078196000400280510102007c004812f000e004c0498e3b042e15f426c80150b0a041c663800d0032107c1d4800a80330014040801f0192263c19e85bb0b6219cc15783b504be1b54030836b06ce02bc1d7400d800a007c00680f1076100360028051003e081c044800d0102001c0098e3b002a16140838093042e00240978027003214040f58062803300140408051002a1614083801f0192009c07f81eb03024fb401085c5020219b49db4013800a007c06486530b6616dc0148049207e263c23285010325001e004800500a2020400f814f00fa3bac0038dbb056e16fc01483b108ca0ab4452801b0241001e15f82c3000e0adc7644007800a014403e8eeb000e12e47734007800a014403e8eeb0102001c8ff924103860062004c00500a2007c013800900fa3bac009802b15c60adc103402b80b64362009c027010e3a42004c00500a2020400980091e4a43646dd85b70052067c073939509663bac36a80b50af9004e0138847005201140094029800a024433885b72729004e0028051010201dc71d8013002b186c29e93948027001400b800f016a0402007c02d000b022c002400d803e16d414d4005802e003415f80050196000401380291e4a1e14002801f00523c9400a80cb006e0e3c00785bf0b6e129c79f8fc71f86019c08a81fd02d214b498880131a8a043c26c88851f5a3da40c88fc88027001400f8037001a032c01480fd001e03242d992a700263efc1c78f250b7e3cfc08a85b71f8e07f40b4877b0fea129c7e1815f1dd5) (ReplayFast.packedGroup 0 0x27c01b80450002002c0078005003e000c16383a901e10006002801f0192)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38030 : (runProg 6 (evenMask 217) (s38030,get4 s38030 0) p38030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 34] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h84 h94 h107 h108 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s38030 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,Z6900,(R u1 Z3 1)⟩,⟨(R u71 Z733 71),Z4666,(R Z7524 u28 28),(R u71 Z733 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5267 u63 63),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R Z5764 u45 45) u53 53),(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R (R Z2427 u43 43) u45 45) u63 63)⟩⟩,⟨⟨(R Z165 u20 20),Z3983,Z7057,(R Z165 u20 20)⟩,⟨(R u84 Z901 84),Z4808,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1732,Z5366,Z1732,Z1732⟩,⟨(R u116 Z2695 116),(R u61 Z6011 61),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4232,Z7166,(R u71 Z361 71)⟩,⟨Z1108,(R Z4929 u45 45),Z1108,Z1108⟩,⟨Z1928,(R Z5529 u29 29),Z1928,Z1928⟩,⟨(R u121 Z3046 121),Z6717,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4431,(R Z7297 u28 28),(R (R Z569 u28 28) u44 44)⟩,⟨(R u94 Z1320 94),(R Z5017 u53 53),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2079,(R Z5629 u45 45),Z2079,Z2079⟩,⟨Z3428,Z6797,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3750,Z6925,(R u65 Z22 65)⟩,⟨Z777,Z4703,Z7607,Z777⟩,⟨Z1594,Z5295,Z1594,Z1594⟩,⟨Z2454,Z5786,Z2454,Z2454⟩⟩,⟨⟨Z262,Z4027,Z7083,Z262⟩,⟨(R u84 Z945 84),(R Z4834 u53 53),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1760,(R Z5394 u45 45),Z1760,Z1760⟩,⟨Z2758,(R u61 Z6231 61),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z422 65),Z4274,Z7195,(R u65 Z422 65)⟩,⟨(R u71 Z1158 71),(R Z4948 u53 53),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,(R Z5549 u29 29),Z1977,Z1977⟩,⟨Z3254,Z6735,Z3254,Z3254⟩⟩,⟨⟨Z593,(R Z4482 u45 45),(R Z7354 u28 28),Z593⟩,⟨Z1377,(R Z5043 u53 53),Z1377,Z1377⟩,⟨(R (R (R Z2160 u41 41) u44 44) u58 58),(R Z5655 u45 45),(R (R (R Z2160 u41 41) u44 44) u58 58),(R (R (R Z2160 u41 41) u44 44) u58 58)⟩,⟨Z3472,(R Z6819 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,Z6964,(R u1 Z39 1)⟩,⟨Z805,(R Z4743 u45 45),(R Z7689 u28 28),Z805⟩,⟨(R u94 Z1633 94),(R Z5327 u29 29),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R u121 Z2544 121),(R Z5835 u45 45),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4078,Z7107,(R u7 Z304 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4860 u45 45),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5415,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2859,(R u61 Z6375 61),Z2859,Z2859⟩⟩,⟨⟨Z473,(R Z4310 u63 63),Z7227,Z473⟩,⟨(R Z1204 u20 20),(R (R Z4975 u29 29) u53 53),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u71 Z2018 71),(R (R Z5576 u29 29) u63 63),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3324,Z6756,Z3324,Z3324⟩⟩,⟨⟨Z651,Z4542,Z7406,Z651⟩,⟨Z1424,(R Z5204 u53 53),Z1424,Z1424⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z5694 u53 53),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3531,(R Z6841 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z87,Z3863,(R Z7000 u28 28),Z87⟩,⟨(R u65 Z854 65),Z4781,(R Z7743 u28 28),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),Z5346,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z5860,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4197 u29 29),(R Z7134 u28 28),(R u71 Z329 71)⟩,⟨Z1073,Z4887,Z1073,Z1073⟩,⟨(R Z1893 u45 45),Z5496,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R u61 Z6515 61),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z514,(R (R Z4392 u29 29) u45 45),Z7258,Z514⟩,⟨(R u121 Z1268 121),Z4995,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2052,Z5598,Z2052,Z2052⟩,⟨Z3375,Z6779,Z3375,Z3375⟩⟩,⟨⟨(R u94 Z686 94),(R Z4622 u45 45),Z7454,(R u94 Z686 94)⟩,⟨(R u94 Z1478 94),(R (R Z5234 u29 29) u63 63),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u108 Z2283 108),(R Z5729 u45 45),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3613,Z6863,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3668,Z6905,(R u1 Z7 1)⟩,⟨(R u71 Z742 71),Z4676,Z7547,(R u71 Z742 71)⟩,⟨Z1559,(R Z5273 u53 53),Z1559,Z1559⟩,⟨Z2431,Z5768,Z2431,Z2431⟩⟩,⟨⟨(R u84 Z187 84),Z3990,Z7065,(R u84 Z187 84)⟩,⟨(R u84 Z905 84),(R Z4816 u29 29),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1744,Z5371,Z1744,Z1744⟩,⟨(R u116 (R u84 Z2702 84) 116),(R u61 (R Z6063 u28 28) 61),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4239 u53 53),Z7179,(R u71 Z365 71)⟩,⟨(R Z1125 u118 118),Z4934,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5534 u29 29) u45 45),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6721 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u108 Z576 108),Z4443,Z7313,(R u108 Z576 108)⟩,⟨Z1328,(R Z5029 u45 45),Z1328,Z1328⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5634 u53 53),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3441,Z6805,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3760,Z6933,(R u65 Z27 65)⟩,⟨Z788,(R Z4716 u53 53),Z7613,Z788⟩,⟨Z1600,Z5301,Z1600,Z1600⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5819 u45 45) u53 53),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z270,Z4042,Z7088,Z270⟩,⟨Z969,Z4838,Z969,Z969⟩,⟨Z1768,(R Z5399 u53 53),Z1768,Z1768⟩,⟨(R (R Z2767 u118 118) u125 125),(R u61 (R Z6255 u28 28) 61),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4284 u45 45),Z7203,(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),Z4953,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),(R (R (R Z5562 u29 29) u45 45) u53 53),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6741,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4490,(R Z7359 u28 28),(R (R Z625 u29 29) u45 45)⟩,⟨Z1384,(R Z5051 u53 53),Z1384,Z1384⟩,⟨(R u108 Z2166 108),(R Z5668 u53 53),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3495,Z6824,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,Z6973,(R u1 Z43 1)⟩,⟨Z809,Z4748,Z7698,Z809⟩,⟨Z1640,(R (R Z5332 u29 29) u45 45),Z1640,Z1640⟩,⟨(R u121 Z2551 121),Z5841,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4094,Z7113,(R u7 Z316 7)⟩,⟨Z1023,Z4865,Z1023,Z1023⟩,⟨Z1851,(R Z5425 u29 29),Z1851,Z1851⟩,⟨Z2865,(R u61 (R Z6411 u28 28) 61),Z2865,Z2865⟩⟩,⟨⟨Z482,Z4342,(R Z7238 u28 28),Z482⟩,⟨(R u84 Z1213 84),Z4979,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2030,(R (R (R Z5583 u29 29) u53 53) u63 63),Z2030,Z2030⟩,⟨Z3328,Z6761,Z3328,Z3328⟩⟩,⟨⟨Z657,(R Z4559 u45 45),Z7416,Z657⟩,⟨(R u84 Z1429 84),(R Z5214 u45 45),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R Z5704 u53 53) u63 63),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3546,(R Z6847 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,Z7038,(R u7 (R u1 Z100 1) 7)⟩,⟨Z869,Z4786,(R Z7749 u28 28),Z869⟩,⟨(R u65 Z1701 65),(R Z5351 u63 63),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R Z5870 u53 53) u63 63),(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u71 Z333 71),Z4210,Z7145,(R u71 Z333 71)⟩,⟨Z1077,Z4892,Z1077,Z1077⟩,⟨Z1900,(R Z5511 u29 29),Z1900,Z1900⟩,⟨(R u116 Z2911 116),(R u61 (R Z6547 u28 28) 61),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4402 u29 29),Z7267,(R Z519 u43 43)⟩,⟨(R u121 Z1276 121),Z5000,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2059,Z5606,Z2059,Z2059⟩,⟨Z3384,(R Z6783 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u94 Z695 94),(R Z4639 u45 45),Z7465,(R u94 Z695 94)⟩,⟨Z1487,Z5240,Z1487,Z1487⟩,⟨(R u108 Z2294 108),Z5736,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3618,Z6873,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,Z6910,(R u1 Z14 1)⟩,⟨(R u71 Z749 71),Z4684,Z7580,(R u71 Z749 71)⟩,⟨Z1584,(R Z5285 u45 45),Z1584,Z1584⟩,⟨(R u107 Z2438 107),(R Z5773 u63 63),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4002,(R Z7072 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z917,(R Z4823 u29 29),Z917,Z917⟩,⟨Z1751,Z5376,Z1751,Z1751⟩,⟨(R u116 (R u84 Z2707 84) 116),(R u61 (R Z6131 u28 28) 61),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4248,Z7183,(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),(R Z4938 u29 29),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1954,(R Z5539 u29 29),Z1954,Z1954⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6725,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4455 u53 53),Z7332,(R u108 Z582 108)⟩,⟨Z1358,(R Z5034 u45 45),Z1358,Z1358⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5639 u53 53),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3447,Z6809,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,Z6938,(R u65 Z31 65)⟩,⟨Z797,(R Z4730 u63 63),Z7635,Z797⟩,⟨Z1604,Z5310,Z1604,Z1604⟩,⟨(R u108 Z2487 108),(R (R Z5824 u45 45) u53 53),(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨Z291,Z4054,Z7096,Z291⟩,⟨(R u84 Z1001 84),Z4846,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1791 u43 43),Z5403,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2825,(R u61 Z6295 61),Z2825,Z2825⟩⟩,⟨⟨Z446,Z4295,Z7208,Z446⟩,⟨(R u71 Z1175 71),Z4961,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),(R Z5566 u29 29),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3263 u125 125),Z6747,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z635,Z4506,Z7378,Z635⟩,⟨Z1388,(R Z5055 u63 63),Z1388,Z1388⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5680 u45 45),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3503,Z6831,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3831,(R Z6982 u28 28),(R u65 Z63 65)⟩,⟨(R u1 Z817 1),(R Z4770 u29 29),Z7712,(R u1 Z817 1)⟩,⟨Z1649,(R Z5337 u29 29),Z1649,Z1649⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R Z5849 u53 53) u63 63),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),Z4099,Z7122,(R u71 Z320 71)⟩,⟨Z1053,(R Z4877 u45 45),Z1053,Z1053⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5458,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2872,(R u61 (R Z6455 u28 28) 61),Z2872,Z2872⟩⟩,⟨⟨Z487,(R Z4374 u29 29),(R Z7248 u28 28),Z487⟩,⟨(R u84 Z1220 84),Z4985,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2038,Z5587,Z2038,Z2038⟩,⟨Z3351,Z6767,Z3351,Z3351⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4575 u53 53),Z7436,(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 Z1435 84),(R Z5224 u29 29),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5709 u45 45),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3566,Z6851,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3927,(R Z7043 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z884,(R Z4791 u45 45),(R Z7760 u28 28),Z884⟩,⟨Z1712,Z5356,Z1712,Z1712⟩,⟨(R u116 Z2645 116),(R u61 Z5959 61),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4221 u45 45),Z7151,(R u7 Z337 7)⟩,⟨(R Z1097 u30 30),(R (R Z4900 u53 53) u63 63),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1911,(R Z5519 u29 29),Z1911,Z1911⟩,⟨(R u121 Z2955 121),(R u61 Z6599 61),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4411 u29 29),Z7273,(R u107 Z535 107)⟩,⟨Z1282,Z5005,Z1282,Z1282⟩,⟨Z2068,Z5612,Z2068,Z2068⟩,⟨Z3390,Z6787,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4646 u45 45) u63 63),Z7473,(R u7 Z713 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5248,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2339,(R Z5742 u63 63),Z2339,Z2339⟩,⟨Z3642,Z6886,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,Z6916,(R u1 Z18 1)⟩,⟨Z765,(R Z4691 u63 63),(R Z7591 u28 28),Z765⟩,⟨Z1589,(R Z5289 u45 45),Z1589,Z1589⟩,⟨Z2443,(R Z5778 u63 63),Z2443,Z2443⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4019 u45 45),Z7077,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z938 u20 20),Z4828,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1756,(R Z5381 u63 63),Z1756,Z1756⟩,⟨(R u116 (R u84 Z2711 84) 116),(R u61 Z6187 61),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4266,Z7191,(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),Z4942,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1973 u118 118),(R Z5544 u29 29),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),Z6731,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u108 Z587 108),Z4470,Z7338,(R u108 Z587 108)⟩,⟨Z1368,Z5039,Z1368,Z1368⟩,⟨(R u121 Z2128 121),(R Z5648 u53 53),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3456,Z6813,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3782,Z6943,Z35⟩,⟨Z801,(R Z4737 u29 29),Z7659,Z801⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5319 u45 45),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R (R Z5831 u45 45) u63 63),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z295,(R Z4066 u29 29),Z7101,Z295⟩,⟨(R u84 Z1007 84),(R Z4855 u53 53),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1819,(R Z5407 u63 63),Z1819,Z1819⟩,⟨Z2853,(R u61 Z6323 61),Z2853,Z2853⟩⟩,⟨⟨Z456,Z4304,Z7219,Z456⟩,⟨Z1191,(R Z4969 u29 29),Z1191,Z1191⟩,⟨(R u71 Z2010 71),(R Z5572 u29 29),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3320,Z6751,Z3320,Z3320⟩⟩,⟨⟨Z646,Z4514,(R Z7401 u28 28),Z646⟩,⟨Z1392,Z5198,Z1392,Z1392⟩,⟨(R u108 (R u107 Z2221 107) 108),(R (R Z5686 u45 45) u63 63),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3519,Z6836,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R Z6994 u28 28),(R u65 Z68 65)⟩,⟨(R u65 Z847 65),(R Z4776 u45 45),(R Z7735 u28 28),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),Z5341,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2589 116),(R Z5856 u63 63),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4111,(R Z7129 u28 28),(R u71 Z325 71)⟩,⟨Z1064,(R (R Z4882 u45 45) u63 63),Z1064,Z1064⟩,⟨(R u108 Z1862 108),(R Z5482 u45 45),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2876,(R u61 (R Z6495 u28 28) 61),Z2876,Z2876⟩⟩,⟨⟨Z491,(R Z4382 u29 29),(R Z7252 u28 28),Z491⟩,⟨(R u84 Z1227 84),(R Z4990 u63 63),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2047,(R Z5594 u53 53),Z2047,Z2047⟩,⟨Z3357,Z6772,Z3357,Z3357⟩⟩,⟨⟨Z680,Z4583,(R Z7446 u28 28),Z680⟩,⟨Z1443,(R Z5229 u29 29),Z1443,Z1443⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5715,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3572,Z6857,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z159,Z3955,Z7048,Z159⟩,⟨(R u84 Z891 84),Z4796,Z7798,(R u84 Z891 84)⟩,⟨Z1724,Z5361,Z1724,Z1724⟩,⟨Z2658,(R u61 Z5987 61),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z341 7),Z4226,Z7157,(R u7 Z341 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4924,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1921,(R (R Z5524 u29 29) u45 45),Z1921,Z1921⟩,⟨(R u121 Z2962 121),Z6713,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z547,(R (R Z4419 u29 29) u63 63),Z7284,Z547⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z5010,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2074,(R Z5616 u63 63),Z2074,Z2074⟩,⟨Z3422,Z6793,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z720 7),Z4654,(R Z7502 u28 28),(R u7 Z720 7)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z5260 u45 45),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5751 u63 63),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3649,Z6893,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,Z6902,(R u1 Z4 1)⟩,⟨(R u71 Z736 71),Z4667,(R Z7526 u28 28),(R u71 Z736 71)⟩,⟨(R u94 Z1547 94),(R Z5269 u45 45),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u107 Z2428 107),(R Z5765 u45 45),(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u84 Z179 84),Z3985,(R Z7058 u28 28),(R u84 Z179 84)⟩,⟨(R u84 Z902 84),(R Z4813 u29 29),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1734,Z5367,Z1734,Z1734⟩,⟨(R u116 (R u84 Z2696 84) 116),(R u61 Z6031 61),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4235,Z7173,(R u71 Z362 71)⟩,⟨(R u94 Z1110 94),Z4930,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1931,(R Z5530 u29 29),Z1931,Z1931⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6718,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4432,Z7299,(R (R Z571 u28 28) u44 44)⟩,⟨Z1322,Z5018,Z1322,Z1322⟩,⟨Z2080,(R Z5630 u45 45),Z2080,Z2080⟩,⟨Z3430,Z6798,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3756,Z6926,(R u65 Z23 65)⟩,⟨Z779,(R Z4707 u63 63),Z7609,Z779⟩,⟨Z1595,Z5296,Z1595,Z1595⟩,⟨Z2463,(R Z5787 u63 63),Z2463,Z2463⟩⟩,⟨⟨Z267,Z4030,Z7084,Z267⟩,⟨(R u84 Z947 84),Z4835,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1761,(R Z5395 u45 45),Z1761,Z1761⟩,⟨Z2761,(R u61 Z6239 61),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z424 65),Z4275,Z7197,(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),Z4949,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),(R (R Z5550 u29 29) u63 63),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3255,Z6737,Z3255,Z3255⟩⟩,⟨⟨Z599,(R Z4483 u45 45),(R Z7355 u28 28),Z599⟩,⟨Z1378,Z5044,Z1378,Z1378⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z5661,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3488,Z6821,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,Z6966,(R u1 Z40 1)⟩,⟨Z806,Z4744,(R Z7690 u28 28),Z806⟩,⟨(R u94 Z1634 94),(R Z5328 u29 29),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u121 Z2547 121),(R (R Z5836 u45 45) u63 63),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4079,(R Z7108 u28 28),(R u7 Z306 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4861,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5416 u63 63),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2860,(R u61 Z6383 61),Z2860,Z2860⟩⟩,⟨⟨Z476,(R Z4311 u63 63),Z7230,Z476⟩,⟨(R Z1205 u20 20),(R Z4976 u29 29),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2019 71),(R (R Z5580 u29 29) u63 63),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3325,Z6757,Z3325,Z3325⟩⟩,⟨⟨Z652,Z4547,Z7412,Z652⟩,⟨(R u84 Z1425 84),Z5205,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u107 Z2226 107),(R Z5697 u63 63),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3533,(R Z6842 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z88,Z3864,Z7002,Z88⟩,⟨(R u65 Z856 65),Z4782,(R Z7745 u28 28),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),(R Z5348 u53 53),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R Z5861 u63 63),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z330 71),(R Z4199 u29 29),(R Z7136 u28 28),(R u71 Z330 71)⟩,⟨Z1074,(R Z4888 u63 63),Z1074,Z1074⟩,⟨(R (R Z1896 u45 45) u53 53),(R Z5498 u63 63),(R (R Z1896 u45 45) u53 53),(R (R Z1896 u45 45) u53 53)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R u61 Z6531 61),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4394 u29 29),Z7262,(R Z515 u43 43)⟩,⟨(R u121 Z1270 121),Z4996,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2054,(R Z5600 u45 45),Z2054,Z2054⟩,⟨Z3378,Z6780,Z3378,Z3378⟩⟩,⟨⟨Z689,(R Z4625 u45 45),Z7461,Z689⟩,⟨(R u94 Z1481 94),Z5236,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u108 Z2284 108),(R Z5730 u45 45),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3615,Z6864,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3670,Z6906,(R u1 Z11 1)⟩,⟨(R u71 Z745 71),(R Z4679 u53 53),Z7549,(R u71 Z745 71)⟩,⟨(R Z1574 u29 29),Z5274,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u107 Z2433 107),(R Z5770 u53 53),(R u107 Z2433 107),(R u107 Z2433 107)⟩⟩,⟨⟨Z189,(R Z3994 u29 29),Z7068,Z189⟩,⟨(R u84 Z906 84),(R (R Z4818 u29 29) u45 45),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1746,(R Z5372 u63 63),Z1746,Z1746⟩,⟨(R u116 Z2703 116),(R u61 Z6083 61),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4244,Z7180,(R u71 Z367 71)⟩,⟨Z1129,Z4935,Z1129,Z1129⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5535 u29 29),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3057 121),Z6722,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z577,Z4447,Z7320,Z577⟩,⟨(R u94 Z1331 94),(R Z5030 u45 45),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u121 Z2115 121),Z5635,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3443,Z6806,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3761,Z6934,(R u65 Z28 65)⟩,⟨Z790,Z4722,Z7615,Z790⟩,⟨Z1601,(R Z5302 u63 63),Z1601,Z1601⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5820 u45 45),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨Z286,Z4043,Z7090,Z286⟩,⟨(R u84 Z997 84),(R Z4841 u45 45),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1771,Z5400,Z1771,Z1771⟩,⟨(R (R Z2769 u118 118) u125 125),(R u61 Z6267 61),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4286,Z7204,(R u65 Z431 65)⟩,⟨(R u71 Z1171 71),Z4956,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),(R (R Z5563 u29 29) u45 45),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6742,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z629,Z4494,Z7367,Z629⟩,⟨Z1385,(R Z5052 u53 53),Z1385,Z1385⟩,⟨Z2171,Z5669,Z2171,Z2171⟩,⟨Z3498,Z6826,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,Z6975,(R u1 Z44 1)⟩,⟨Z810,Z4749,Z7705,Z810⟩,⟨(R u94 Z1643 94),(R Z5333 u29 29),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2556,(R Z5842 u63 63),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z317 7),Z4095,(R Z7118 u28 28),(R u7 Z317 7)⟩,⟨(R Z1044 u29 29),Z4866,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5433,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2866,(R u61 Z6431 61),Z2866,Z2866⟩⟩,⟨⟨Z484,(R Z4370 u29 29),Z7240,Z484⟩,⟨(R u84 Z1215 84),Z4981,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2031,(R Z5584 u29 29),Z2031,Z2031⟩,⟨Z3333,Z6763,Z3333,Z3333⟩⟩,⟨⟨Z663,Z4562,Z7418,Z663⟩,⟨(R u84 Z1431 84),Z5215,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5705,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3547,Z6848,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,Z7039,(R u7 (R u1 Z101 1) 7)⟩,⟨Z873,Z4787,(R Z7751 u28 28),Z873⟩,⟨(R u65 Z1703 65),Z5352,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R Z5871 u53 53) u63 63),(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩⟩,⟨⟨Z334,Z4211,Z7146,Z334⟩,⟨Z1079,(R Z4893 u63 63),Z1079,Z1079⟩,⟨Z1902,(R (R Z5513 u29 29) u45 45),Z1902,Z1902⟩,⟨Z2914,(R u61 (R Z6551 u28 28) 61),Z2914,Z2914⟩⟩,⟨⟨(R u107 Z523 107),(R Z4403 u29 29),Z7269,(R u107 Z523 107)⟩,⟨(R u121 Z1277 121),(R Z5001 u63 63),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2061,(R Z5609 u45 45),Z2061,Z2061⟩,⟨Z3385,Z6784,Z3385,Z3385⟩⟩,⟨⟨(R Z700 u110 110),(R Z4642 u45 45),Z7467,(R Z700 u110 110)⟩,⟨Z1490,(R Z5243 u53 53),Z1490,Z1490⟩,⟨Z2332,(R Z5739 u53 53),Z2332,Z2332⟩,⟨Z3619,Z6875,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,Z6911,(R u1 Z15 1)⟩,⟨(R u71 Z751 71),Z4686,Z7581,(R u71 Z751 71)⟩,⟨Z1585,(R Z5286 u45 45),Z1585,Z1585⟩,⟨(R u107 Z2439 107),(R Z5775 u53 53),(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4006,Z7074,(R u7 (R u1 Z206 1) 7)⟩,⟨Z928,(R Z4824 u29 29),Z928,Z928⟩,⟨Z1752,(R Z5378 u53 53),Z1752,Z1752⟩,⟨(R u116 (R u84 Z2708 84) 116),(R u61 Z6143 61),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z387,(R Z4251 u63 63),Z7185,Z387⟩,⟨(R u7 Z1139 7),Z4939,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,(R Z5540 u29 29),Z1957,Z1957⟩,⟨Z3071,Z6726,Z3071,Z3071⟩⟩,⟨⟨Z583,Z4458,(R Z7333 u28 28),Z583⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z5035 u45 45) u63 63),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5641,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3452,Z6810,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,Z6939,(R u65 Z32 65)⟩,⟨Z798,(R Z4731 u63 63),(R Z7645 u28 28),Z798⟩,⟨Z1605,(R Z5311 u63 63),Z1605,Z1605⟩,⟨Z2489,(R Z5825 u45 45),Z2489,Z2489⟩⟩,⟨⟨Z292,Z4055,(R Z7097 u28 28),Z292⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4848 u63 63),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u107 Z1805 107),(R Z5404 u53 53),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2832,(R u61 Z6307 61),Z2832,Z2832⟩⟩,⟨⟨Z450,(R Z4298 u53 53),Z7210,Z450⟩,⟨Z1177,(R Z4966 u29 29),Z1177,Z1177⟩,⟨(R u7 Z1996 7),(R (R Z5568 u29 29) u53 53),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3317,Z6748,Z3317,Z3317⟩⟩,⟨⟨Z637,Z4507,Z7398,Z637⟩,⟨Z1389,(R Z5056 u63 63),Z1389,Z1389⟩,⟨(R u108 (R u107 Z2217 107) 108),(R (R Z5683 u45 45) u53 53),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3505,Z6832,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3832,Z6984,(R u65 Z65 65)⟩,⟨(R u1 Z823 1),Z4771,Z7713,(R u1 Z823 1)⟩,⟨(R Z1657 u128 128),(R Z5338 u29 29),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R (R Z2584 u49 49) u52 52) u58 58),Z5850,(R (R (R Z2584 u49 49) u52 52) u58 58),(R (R (R Z2584 u49 49) u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z4103,Z7123,(R u71 Z321 71)⟩,⟨Z1056,(R (R Z4879 u45 45) u53 53),Z1056,Z1056⟩,⟨(R u108 Z1859 108),Z5467,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2873,(R u61 Z6459 61),Z2873,Z2873⟩⟩,⟨⟨Z488,(R Z4375 u29 29),(R Z7249 u28 28),Z488⟩,⟨(R u84 Z1221 84),(R Z4987 u53 53),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2041,Z5588,Z2041,Z2041⟩,⟨Z3352,Z6768,Z3352,Z3352⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4578,Z7437,(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 Z1437 84),(R Z5225 u29 29),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5711,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3568,Z6853,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3931,Z7045,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z885 u20 20),Z4792,Z7769,(R Z885 u20 20)⟩,⟨Z1718,Z5357,Z1718,Z1718⟩,⟨(R u116 Z2646 116),(R u61 Z5971 61),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4222 u45 45),Z7152,(R u7 Z338 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4903 u63 63),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1914,(R (R Z5520 u29 29) u63 63),Z1914,Z1914⟩,⟨(R u121 Z2956 121),(R u61 Z6611 61),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4415 u29 29),Z7275,(R u107 Z538 107)⟩,⟨Z1288,Z5006,Z1288,Z1288⟩,⟨Z2070,(R Z5613 u53 53),Z2070,Z2070⟩,⟨Z3412,Z6788,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z714 7),Z4649,Z7474,(R u7 Z714 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5250 u45 45),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5748 u53 53),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3644,Z6888,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,Z6919,(R u65 Z19 65)⟩,⟨Z770,Z4698,(R Z7592 u28 28),Z770⟩,⟨Z1590,(R Z5290 u45 45),Z1590,Z1590⟩,⟨(R u107 Z2444 107),(R Z5783 u53 53),(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4022,Z7079,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z940 u20 20),(R Z4830 u45 45),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1757,(R Z5390 u45 45),Z1757,Z1757⟩,⟨(R u116 (R u84 Z2712 84) 116),(R u61 Z6191 61),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4267,(R Z7192 u28 28),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),(R Z4944 u45 45),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5545 u29 29),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6732,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z588 108),Z4472,Z7340,(R u108 Z588 108)⟩,⟨Z1372,Z5040,Z1372,Z1372⟩,⟨Z2136,(R (R Z5649 u53 53) u63 63),Z2136,Z2136⟩,⟨Z3469,Z6815,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3783,(R Z6949 u28 28),(R u1 Z36 1)⟩,⟨Z802,Z4738,Z7667,Z802⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5320,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),(R (R Z5832 u45 45) u53 53),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z296,(R Z4067 u29 29),Z7102,Z296⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4856,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1822,(R Z5412 u53 53),Z1822,Z1822⟩,⟨Z2854,(R u61 Z6331 61),Z2854,Z2854⟩⟩,⟨⟨Z459,Z4306,Z7220,Z459⟩,⟨Z1197,(R (R Z4971 u29 29) u45 45),Z1197,Z1197⟩,⟨(R u71 Z2012 71),(R (R Z5573 u29 29) u53 53),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3321,Z6752,Z3321,Z3321⟩⟩,⟨⟨Z647,Z4526,Z7402,Z647⟩,⟨Z1393,(R Z5200 u45 45),Z1393,Z1393⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5689 u53 53),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3524,Z6838,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R Z6995 u28 28),(R u65 Z69 65)⟩,⟨(R u65 Z849 65),Z4777,(R Z7736 u28 28),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),Z5342,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2590 116),(R Z5857 u53 53),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4114,(R Z7130 u28 28),(R u71 Z326 71)⟩,⟨Z1067,Z4883,Z1067,Z1067⟩,⟨(R u116 Z1863 116),(R Z5485 u45 45),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2877,(R u61 Z6499 61),Z2877,Z2877⟩⟩,⟨⟨Z492,(R Z4383 u29 29),(R Z7254 u28 28),Z492⟩,⟨Z1228,Z4991,Z1228,Z1228⟩,⟨Z2048,Z5595,Z2048,Z2048⟩,⟨Z3359,Z6773,Z3359,Z3359⟩⟩,⟨⟨(R u94 Z681 94),(R Z4585 u63 63),(R Z7447 u28 28),(R u94 Z681 94)⟩,⟨(R u94 Z1474 94),(R (R Z5231 u29 29) u53 53),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u108 Z2279 108),(R Z5716 u63 63),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3575,Z6858,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3963,Z7050,(R Z162 u20 20)⟩,⟨(R u84 Z892 84),Z4797,Z7800,(R u84 Z892 84)⟩,⟨Z1726,(R Z5362 u63 63),Z1726,Z1726⟩,⟨Z2659,(R u61 (R Z5991 u28 28) 61),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z342 7),Z4227,Z7160,(R u7 Z342 7)⟩,⟨(R u94 Z1104 94),Z4925,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1923,(R Z5525 u29 29),Z1923,Z1923⟩,⟨(R u121 Z2963 121),Z6714,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z548,(R (R Z4420 u29 29) u63 63),Z7293,Z548⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5011 u63 63),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2076,(R Z5625 u45 45),Z2076,Z2076⟩,⟨Z3424,Z6794,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z722 7),Z4655,Z7514,(R u7 Z722 7)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5261,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R Z2347 u125 125),(R Z5752 u63 63),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3651,Z6894,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,Z6903,(R u1 Z5 1)⟩,⟨(R u71 Z739 71),(R Z4670 u63 63),Z7532,(R u71 Z739 71)⟩,⟨Z1553,Z5270,Z1553,Z1553⟩,⟨Z2429,(R Z5766 u45 45),Z2429,Z2429⟩⟩,⟨⟨(R u84 Z181 84),Z3986,Z7061,(R u84 Z181 84)⟩,⟨(R u84 Z903 84),(R Z4814 u29 29),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1741,(R Z5369 u53 53),Z1741,Z1741⟩,⟨(R u116 (R u84 Z2699 84) 116),(R u61 Z6055 61),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4237 u53 53),Z7176,(R u71 Z363 71)⟩,⟨(R u94 Z1116 94),Z4931,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1937,(R (R Z5531 u29 29) u63 63),Z1937,Z1937⟩,⟨(R u121 Z3048 121),Z6719,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4438 u45 45),Z7300,(R (R Z572 u28 28) u44 44)⟩,⟨(R u94 Z1325 94),Z5019,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2081,(R (R Z5631 u45 45) u63 63),Z2081,Z2081⟩,⟨Z3434,Z6800,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3757,Z6931,(R u65 Z25 65)⟩,⟨Z780,(R Z4711 u53 53),Z7611,Z780⟩,⟨Z1597,(R Z5297 u63 63),Z1597,Z1597⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5788 u63 63),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z268,Z4038,(R Z7085 u28 28),Z268⟩,⟨(R u84 Z948 84),Z4836,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1762,(R (R Z5396 u45 45) u63 63),Z1762,Z1762⟩,⟨Z2764,(R u61 Z6247 61),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z427 65),(R Z4282 u45 45),Z7199,(R u65 Z427 65)⟩,⟨(R u71 Z1165 71),Z4950,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),(R (R Z5559 u29 29) u45 45),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3256,(R Z6738 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R Z620 u29 29),(R Z4484 u45 45),(R Z7356 u28 28),(R Z620 u29 29)⟩,⟨Z1379,Z5045,Z1379,Z1379⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5662 u63 63),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3489,Z6822,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,Z6971,(R u1 Z41 1)⟩,⟨Z807,Z4745,(R Z7691 u28 28),Z807⟩,⟨(R u94 Z1635 94),(R Z5329 u29 29),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u121 Z2548 121),(R (R Z5837 u45 45) u63 63),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4082,Z7110,(R u7 Z314 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4862,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u108 Z1846 108),(R Z5417 u63 63),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2862,(R u61 Z6399 61),Z2862,Z2862⟩⟩,⟨⟨Z479,(R Z4312 u63 63),Z7231,Z479⟩,⟨(R Z1207 u20 20),(R Z4977 u29 29),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2022 71),(R (R Z5581 u29 29) u53 53),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3326,Z6758,Z3326,Z3326⟩⟩,⟨⟨Z653,Z4548,(R Z7413 u28 28),Z653⟩,⟨Z1426,Z5206,Z1426,Z1426⟩,⟨(R u107 Z2241 107),(R Z5702 u53 53),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3534,(R Z6843 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,Z7011,(R u7 (R u1 Z89 1) 7)⟩,⟨Z859,(R Z4783 u63 63),(R Z7747 u28 28),Z859⟩,⟨(R u65 Z1698 65),Z5349,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,(R Z5862 u63 63),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z331 71),Z4203,Z7138,(R u71 Z331 71)⟩,⟨Z1075,(R Z4890 u53 53),Z1075,Z1075⟩,⟨Z1898,(R Z5509 u29 29),Z1898,Z1898⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R u61 (R Z6539 u28 28) 61),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4398 u29 29),Z7265,(R Z517 u43 43)⟩,⟨(R u121 Z1271 121),(R Z4998 u53 53),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2055,Z5602,Z2055,Z2055⟩,⟨Z3380,Z6781,Z3380,Z3380⟩⟩,⟨⟨(R u94 Z690 94),(R Z4627 u45 45),Z7462,(R u94 Z690 94)⟩,⟨Z1484,Z5237,Z1484,Z1484⟩,⟨(R u108 Z2286 108),Z5732,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3616,Z6866,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R Z6907 u28 28),(R u1 Z12 1)⟩,⟨(R u71 Z746 71),Z4682,Z7558,(R u71 Z746 71)⟩,⟨(R (R Z1579 u29 29) u63 63),Z5275,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2435,Z5771,Z2435,Z2435⟩⟩,⟨⟨Z194,(R Z3995 u29 29),Z7069,Z194⟩,⟨Z909,(R Z4820 u29 29),Z909,Z909⟩,⟨Z1749,(R Z5374 u45 45),Z1749,Z1749⟩,⟨(R u116 Z2704 116),(R u61 Z6111 61),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4246,Z7181,(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),(R Z4936 u63 63),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5536 u29 29),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6723,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u108 Z579 108),Z4448,Z7324,(R u108 Z579 108)⟩,⟨(R Z1338 u122 122),(R (R Z5032 u45 45) u53 53),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2117 121),Z5636,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3445,Z6807,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,Z6935,(R u65 Z29 65)⟩,⟨Z794,Z4723,Z7617,Z794⟩,⟨Z1602,(R Z5308 u53 53),Z1602,Z1602⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5821 u45 45),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z288,Z4044,Z7092,Z288⟩,⟨(R u84 Z998 84),Z4842,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1787 u43 43),Z5401,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2770 u118 118) u125 125),(R u61 Z6271 61),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z436,Z4290,(R Z7205 u28 28),Z436⟩,⟨(R u71 Z1172 71),(R Z4958 u45 45),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),(R (R Z5564 u29 29) u45 45),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6743,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z631,(R Z4498 u53 53),Z7370,Z631⟩,⟨Z1386,(R (R Z5053 u53 53) u63 63),Z1386,Z1386⟩,⟨(R u108 Z2177 108),Z5670,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3500,(R Z6829 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,Z6976,(R u1 Z45 1)⟩,⟨Z811,(R Z4750 u63 63),Z7707,Z811⟩,⟨(R u94 Z1644 94),(R Z5334 u29 29),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2560,(R Z5847 u53 53),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z318 71),Z4097,Z7120,(R u71 Z318 71)⟩,⟨(R Z1046 u53 53),(R Z4867 u63 63),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u108 Z1853 108),(R Z5435 u45 45),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2868,(R u61 Z6447 61),Z2868,Z2868⟩⟩,⟨⟨Z485,(R Z4371 u29 29),Z7241,Z485⟩,⟨Z1217,(R Z4983 u45 45),Z1217,Z1217⟩,⟨Z2035,(R (R Z5585 u29 29) u63 63),Z2035,Z2035⟩,⟨Z3335,Z6764,Z3335,Z3335⟩⟩,⟨⟨(R Z673 u30 30),Z4566,Z7427,(R Z673 u30 30)⟩,⟨Z1432,Z5216,Z1432,Z1432⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z5706 u63 63),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3550,Z6849,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3895,Z7040,(R u71 (R u65 Z115 65) 71)⟩,⟨Z881,Z4788,(R Z7753 u28 28),Z881⟩,⟨(R u65 Z1704 65),Z5353,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2640 116),(R Z5872 u63 63),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4214,Z7147,(R u7 Z335 7)⟩,⟨Z1082,(R Z4898 u53 53),Z1082,Z1082⟩,⟨Z1903,(R Z5515 u29 29),Z1903,Z1903⟩,⟨(R u116 Z2923 116),(R u61 (R Z6567 u28 28) 61),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4407 u29 29) u53 53),Z7271,(R u107 Z529 107)⟩,⟨(R u121 Z1279 121),Z5002,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2064,Z5610,Z2064,Z2064⟩,⟨Z3386,Z6785,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z707 7),(R Z4643 u45 45),Z7469,(R u7 Z707 7)⟩,⟨(R Z1499 u125 125),Z5244,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2334,Z5740,Z2334,Z2334⟩,⟨Z3620,Z6877,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,Z6912,(R u1 Z16 1)⟩,⟨Z754,Z4687,(R Z7589 u28 28),Z754⟩,⟨Z1586,(R Z5287 u45 45),Z1586,Z1586⟩,⟨(R u107 Z2440 107),Z5776,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4010,Z7075,(R u7 (R u1 Z207 1) 7)⟩,⟨Z932,(R (R Z4825 u29 29) u63 63),Z932,Z932⟩,⟨Z1754,Z5379,Z1754,Z1754⟩,⟨(R u116 Z2709 116),(R u61 Z6151 61),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4259 u29 29),Z7188,(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),Z4940,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1963,(R (R Z5541 u29 29) u63 63),Z1963,Z1963⟩,⟨(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),Z6728,(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z584,Z4463,Z7336,Z584⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z5036,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5642 u63 63),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3454,Z6811,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,Z6940,(R u65 Z33 65)⟩,⟨Z799,Z4734,(R Z7647 u28 28),Z799⟩,⟨Z1606,(R Z5312 u63 63),Z1606,Z1606⟩,⟨(R u108 Z2498 108),(R Z5826 u45 45),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨Z293,Z4058,Z7099,Z293⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4851 u45 45),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1814,Z5405,Z1814,Z1814⟩,⟨(R Z2848 u53 53),(R u61 (R Z6311 u28 28) 61),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z452,(R Z4300 u53 53),Z7212,Z452⟩,⟨Z1182,(R Z4967 u29 29),Z1182,Z1182⟩,⟨(R u7 Z1997 7),(R Z5570 u29 29),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3318,Z6749,Z3318,Z3318⟩⟩,⟨⟨Z641,(R Z4510 u63 63),Z7399,Z641⟩,⟨Z1390,(R Z5194 u29 29),Z1390,Z1390⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5684 u45 45),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3506,Z6833,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,Z6985,(R u65 Z66 65)⟩,⟨(R u65 Z843 65),Z4773,Z7715,(R u65 Z843 65)⟩,⟨Z1659,(R (R Z5339 u29 29) u63 63),Z1659,Z1659⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z5851 u63 63),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4107 u53 53),Z7127,(R u71 Z322 71)⟩,⟨Z1058,(R Z4880 u45 45),Z1058,Z1058⟩,⟨(R u116 Z1860 116),Z5468,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2874,(R u61 Z6475 61),Z2874,Z2874⟩⟩,⟨⟨Z489,(R Z4376 u29 29),(R Z7250 u28 28),Z489⟩,⟨(R u84 Z1225 84),Z4988,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2042,(R Z5590 u45 45),Z2042,Z2042⟩,⟨Z3353,(R Z6769 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4579,Z7439,(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1438 84),(R (R Z5227 u29 29) u45 45),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5713 u53 53),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3569,Z6855,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z141,Z3935,Z7046,Z141⟩,⟨(R Z887 u20 20),Z4793,Z7777,(R Z887 u20 20)⟩,⟨Z1720,(R Z5359 u53 53),Z1720,Z1720⟩,⟨Z2651,(R u61 Z5975 61),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z339 7),(R Z4223 u45 45),Z7153,(R u7 Z339 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4921,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1919,(R Z5521 u29 29),Z1919,Z1919⟩,⟨(R u121 Z2957 121),(R u61 Z6635 61),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z540,(R Z4416 u29 29),Z7278,Z540⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5008 u53 53),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2071,Z5614,Z2071,Z2071⟩,⟨Z3413,Z6790,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),Z4650,Z7493,(R u7 Z716 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5257 u63 63),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5749 u53 53) u63 63),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3645,Z6890,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,Z6920,(R u65 Z20 65)⟩,⟨Z771,Z4699,Z7598,Z771⟩,⟨Z1591,(R (R Z5291 u45 45) u63 63),Z1591,Z1591⟩,⟨(R u107 Z2446 107),(R Z5784 u53 53),(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4023,Z7081,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z942 u20 20),Z4831,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1758,(R Z5391 u45 45),Z1758,Z1758⟩,⟨(R u116 Z2713 116),(R u61 Z6207 61),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4270,Z7193,(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),Z4945,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5547 u29 29) u53 53),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6733,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u108 Z590 108),Z4474,Z7345,(R u108 Z590 108)⟩,⟨Z1373,(R Z5041 u63 63),Z1373,Z1373⟩,⟨(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R Z5652 u63 63),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3470,Z6817,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3784,(R Z6961 u28 28),(R u1 Z37 1)⟩,⟨Z803,Z4739,Z7668,Z803⟩,⟨(R (R Z1631 u28 28) u64 64),Z5321,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2541 121),(R (R Z5833 u45 45) u53 53),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z297,Z4071,Z7104,Z297⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4857,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1825,(R Z5413 u53 53),Z1825,Z1825⟩,⟨Z2855,(R u61 (R Z6363 u28 28) 61),Z2855,Z2855⟩⟩,⟨⟨Z462,Z4307,Z7222,Z462⟩,⟨Z1198,(R Z4972 u29 29),Z1198,Z1198⟩,⟨(R u71 Z2013 71),(R Z5574 u29 29),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3322,Z6753,Z3322,Z3322⟩⟩,⟨⟨Z649,Z4530,Z7403,Z649⟩,⟨(R u84 Z1422 84),Z5201,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5691,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3528,(R Z6839 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R Z6996 u28 28),(R u65 Z70 65)⟩,⟨(R u65 Z851 65),Z4778,(R Z7741 u28 28),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),(R Z5344 u45 45),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2596,(R Z5858 u53 53),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z327 71),Z4115,(R Z7131 u28 28),(R u71 Z327 71)⟩,⟨Z1070,(R Z4885 u53 53),Z1070,Z1070⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5486 u45 45),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2878,(R u61 Z6507 61),Z2878,Z2878⟩⟩,⟨⟨Z496,(R (R Z4389 u29 29) u45 45),(R Z7256 u28 28),Z496⟩,⟨Z1232,Z4992,Z1232,Z1232⟩,⟨Z2049,Z5596,Z2049,Z2049⟩,⟨Z3372,Z6774,Z3372,Z3372⟩⟩,⟨⟨Z683,(R Z4586 u63 63),(R Z7448 u28 28),Z683⟩,⟨(R u94 Z1475 94),(R Z5232 u29 29),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u108 Z2280 108),(R Z5726 u45 45),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3606,Z6860,Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z163,Z3974,Z7052,Z163⟩,⟨(R u84 Z894 84),(R Z4798 u63 63),Z7809,(R u84 Z894 84)⟩,⟨Z1729,Z5363,Z1729,Z1729⟩,⟨Z2665,(R u61 Z6003 61),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z343 7),Z4230,Z7162,(R u7 Z343 7)⟩,⟨Z1105,Z4926,Z1105,Z1105⟩,⟨Z1924,(R Z5526 u29 29),Z1924,Z1924⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6715,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z551,Z4422,Z7294,Z551⟩,⟨(R u94 Z1315 94),(R Z5013 u45 45),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2077,(R Z5626 u45 45),Z2077,Z2077⟩,⟨Z3425,Z6795,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),Z4662,Z7515,(R u7 Z723 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5262,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2401,(R Z5761 u45 45),Z2401,Z2401⟩,⟨Z3656,Z6895,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3666,Z6904,(R u1 Z6 1)⟩,⟨(R u71 Z740 71),Z4675,Z7541,(R u71 Z740 71)⟩,⟨Z1558,Z5271,Z1558,Z1558⟩,⟨Z2430,(R (R Z5767 u45 45) u63 63),Z2430,Z2430⟩⟩,⟨⟨(R u84 Z184 84),Z3988,Z7063,(R u84 Z184 84)⟩,⟨(R u84 Z904 84),(R Z4815 u29 29),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1743,Z5370,Z1743,Z1743⟩,⟨(R u116 (R u84 Z2701 84) 116),(R u61 Z6059 61),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4238 u53 53),(R Z7178 u28 28),(R u71 Z364 71)⟩,⟨(R u94 Z1119 94),(R Z4933 u53 53),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5532 u29 29),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z3055 121),Z6720,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z574,Z4442,Z7302,Z574⟩,⟨(R u94 Z1326 94),(R Z5020 u63 63),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2082,Z5632,Z2082,Z2082⟩,⟨Z3437,Z6801,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3759,Z6932,(R u65 Z26 65)⟩,⟨Z783,(R Z4715 u53 53),Z7612,Z783⟩,⟨Z1598,(R Z5299 u53 53),Z1598,Z1598⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5817 u45 45),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z269,Z4039,Z7087,Z269⟩,⟨(R u84 Z952 84),(R Z4837 u63 63),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1764,Z5397,Z1764,Z1764⟩,⟨(R (R Z2766 u118 118) u125 125),(R u61 Z6251 61),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4283 u45 45),Z7202,(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),(R Z4951 u63 63),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),(R (R Z5560 u29 29) u45 45),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3257,Z6740,Z3257,Z3257⟩⟩,⟨⟨(R Z621 u45 45),Z4486,(R Z7357 u28 28),(R Z621 u45 45)⟩,⟨Z1381,(R Z5046 u63 63),Z1381,Z1381⟩,⟨(R u108 Z2164 108),Z5665,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3491,Z6823,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R Z6972 u28 28),(R u1 Z42 1)⟩,⟨Z808,(R Z4747 u53 53),(R Z7692 u28 28),Z808⟩,⟨Z1638,(R Z5330 u29 29),Z1638,Z1638⟩,⟨(R u121 Z2550 121),Z5840,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4091 u45 45),Z7111,(R u7 Z315 7)⟩,⟨(R u84 Z1017 84),(R Z4864 u53 53),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u116 Z1847 116),(R Z5419 u29 29),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2864,(R u61 Z6407 61),Z2864,Z2864⟩⟩,⟨⟨Z480,Z4322,Z7232,Z480⟩,⟨(R u84 Z1209 84),(R (R Z4978 u29 29) u63 63),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2023 71),(R (R Z5582 u29 29) u53 53),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3327,Z6759,Z3327,Z3327⟩⟩,⟨⟨Z654,(R Z4558 u45 45),Z7415,Z654⟩,⟨(R u84 Z1428 84),(R Z5207 u63 63),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5703 u53 53),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3545,(R Z6845 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,Z7017,(R u7 (R u1 Z99 1) 7)⟩,⟨Z864,(R Z4785 u29 29),(R Z7748 u28 28),Z864⟩,⟨(R u65 Z1700 65),Z5350,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),(R Z5869 u53 53),(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u71 Z332 71),Z4206,Z7140,(R u71 Z332 71)⟩,⟨Z1076,Z4891,Z1076,Z1076⟩,⟨Z1899,(R Z5510 u29 29),Z1899,Z1899⟩,⟨(R u116 Z2910 116),(R u61 (R Z6543 u28 28) 61),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4399 u29 29),Z7266,(R Z518 u43 43)⟩,⟨(R u121 Z1274 121),Z4999,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2058,(R Z5604 u53 53),Z2058,Z2058⟩,⟨Z3382,Z6782,Z3382,Z3382⟩⟩,⟨⟨(R u94 Z692 94),(R Z4631 u45 45),Z7463,(R u94 Z692 94)⟩,⟨Z1485,(R Z5239 u45 45),Z1485,Z1485⟩,⟨(R u108 Z2287 108),(R Z5734 u53 53),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3617,Z6869,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,Z6909,(R u1 Z13 1)⟩,⟨(R u71 Z748 71),Z4683,(R Z7568 u28 28),(R u71 Z748 71)⟩,⟨Z1583,(R Z5276 u63 63),Z1583,Z1583⟩,⟨Z2437,Z5772,Z2437,Z2437⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3998,Z7071,(R u7 (R u1 Z195 1) 7)⟩,⟨Z915,(R (R Z4822 u29 29) u53 53),Z915,Z915⟩,⟨Z1750,Z5375,Z1750,Z1750⟩,⟨(R u116 (R u84 Z2705 84) 116),(R u61 Z6127 61),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z369 71),Z4247,Z7182,(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),Z4937,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1951,(R (R Z5538 u29 29) u53 53),Z1951,Z1951⟩,⟨(R u121 Z3059 121),Z6724,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u108 Z581 108),Z4451,Z7325,(R u108 Z581 108)⟩,⟨Z1341,(R Z5033 u45 45),Z1341,Z1341⟩,⟨(R u121 Z2119 121),(R Z5637 u63 63),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3446,(R Z6808 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R Z6936 u28 28),(R u65 Z30 65)⟩,⟨Z796,(R Z4727 u63 63),(R Z7633 u28 28),Z796⟩,⟨Z1603,(R (R Z5309 u53 53) u63 63),Z1603,Z1603⟩,⟨(R u108 Z2485 108),(R Z5823 u45 45),(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨Z289,(R Z4046 u63 63),Z7095,Z289⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4845 u53 53),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1788,(R Z5402 u63 63),Z1788,Z1788⟩,⟨(R Z2771 u125 125),(R u61 Z6291 61),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z440,Z4291,Z7207,Z440⟩,⟨(R u71 Z1174 71),Z4960,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),(R (R (R Z5565 u29 29) u45 45) u63 63),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6745,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z632,Z4502,Z7377,Z632⟩,⟨Z1387,Z5054,Z1387,Z1387⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5671 u63 63),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3501,Z6830,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,Z6977,(R u65 Z62 65)⟩,⟨(R u1 Z814 1),Z4768,Z7709,(R u1 Z814 1)⟩,⟨(R u94 Z1646 94),(R (R Z5336 u29 29) u53 53),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R Z5848 u53 53),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),Z4098,Z7121,(R u71 Z319 71)⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z4876 u45 45),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1857,Z5437,Z1857,Z1857⟩,⟨Z2869,(R u61 Z6451 61),Z2869,Z2869⟩⟩,⟨⟨Z486,(R Z4373 u29 29),Z7243,Z486⟩,⟨(R u84 Z1219 84),Z4984,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2036,(R (R Z5586 u29 29) u63 63),Z2036,Z2036⟩,⟨Z3337,Z6766,Z3337,Z3337⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4567,Z7428,(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1434 84),(R Z5223 u29 29),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5707 u63 63),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3564,Z6850,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3915,Z7042,(R u71 (R u65 Z125 65) 71)⟩,⟨Z882,Z4789,(R Z7754 u28 28),Z882⟩,⟨Z1706,(R Z5355 u45 45),Z1706,Z1706⟩,⟨(R u116 Z2644 116),(R u61 Z5955 61),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4215,Z7149,(R u7 Z336 7)⟩,⟨Z1088,(R Z4899 u53 53),Z1088,Z1088⟩,⟨Z1905,(R (R Z5517 u29 29) u53 53),Z1905,Z1905⟩,⟨(R (R Z2928 u118 118) u128 128),(R u61 Z6579 61),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z531,(R (R Z4408 u29 29) u53 53),Z7272,Z531⟩,⟨(R u121 Z1280 121),(R Z5004 u45 45),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2067,Z5611,Z2067,Z2067⟩,⟨Z3388,Z6786,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4645 u45 45) u63 63),Z7471,(R u7 Z710 7)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5245,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2336,Z5741,Z2336,Z2336⟩,⟨Z3632,Z6884,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,Z6914,(R u1 Z17 1)⟩,⟨Z758,(R Z4689 u63 63),(R Z7590 u28 28),Z758⟩,⟨Z1588,(R (R Z5288 u45 45) u53 53),Z1588,Z1588⟩,⟨Z2441,Z5777,Z2441,Z2441⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4018 u45 45),Z7076,(R u71 (R u65 Z221 65) 71)⟩,⟨Z935,Z4826,Z935,Z935⟩,⟨Z1755,Z5380,Z1755,Z1755⟩,⟨(R u116 (R u84 Z2710 84) 116),(R u61 Z6179 61),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4263,Z7189,(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),Z4941,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5543 u29 29) u45 45),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z6730,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u108 Z585 108),(R Z4466 u63 63),Z7337,(R u108 Z585 108)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5038 u53 53),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R u121 Z2126 121),(R Z5647 u53 53),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3455,Z6812,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,Z6941,(R u65 Z34 65)⟩,⟨Z800,Z4735,Z7653,Z800⟩,⟨Z1614,Z5314,Z1614,Z1614⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z5827 u45 45) u63 63),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨Z294,Z4059,Z7100,Z294⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4852,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1818,Z5406,Z1818,Z1818⟩,⟨(R Z2850 u63 63),(R u61 Z6319 61),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z453,Z4303,(R Z7217 u28 28),Z453⟩,⟨Z1184,(R Z4968 u29 29),Z1184,Z1184⟩,⟨(R u71 Z2007 71),(R (R Z5571 u29 29) u63 63),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3319,Z6750,Z3319,Z3319⟩⟩,⟨⟨Z644,(R Z4512 u63 63),Z7400,Z644⟩,⟨Z1391,Z5197,Z1391,Z1391⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5685 u45 45),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3517,Z6834,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R Z6993 u28 28),(R u65 Z67 65)⟩,⟨(R u65 Z845 65),Z4774,(R Z7734 u28 28),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z5340,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5852 u63 63),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z324 71),Z4110,(R Z7128 u28 28),(R u71 Z324 71)⟩,⟨Z1062,(R Z4881 u45 45),Z1062,Z1062⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5481 u45 45),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2875,(R u61 Z6491 61),Z2875,Z2875⟩⟩,⟨⟨Z490,(R Z4378 u29 29),(R Z7251 u28 28),Z490⟩,⟨(R u84 Z1226 84),Z4989,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2044,Z5591,Z2044,Z2044⟩,⟨Z3355,Z6771,Z3355,Z3355⟩⟩,⟨⟨Z679,Z4582,(R Z7445 u28 28),Z679⟩,⟨(R u84 Z1440 84),(R Z5228 u29 29),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z5714,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3570,Z6856,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z156,Z3947,Z7047,Z156⟩,⟨(R Z888 u20 20),(R Z4795 u53 53),Z7797,(R Z888 u20 20)⟩,⟨Z1723,Z5360,Z1723,Z1723⟩,⟨Z2655,(R u61 Z5983 61),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z340 7),(R Z4224 u45 45),Z7155,(R u7 Z340 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4923 u29 29),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1920,(R Z5522 u29 29),Z1920,Z1920⟩,⟨(R u121 Z2961 121),(R u61 Z6687 61),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z546,(R (R Z4417 u29 29) u63 63),Z7280,Z546⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z5009,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2072,Z5615,Z2072,Z2072⟩,⟨Z3418,Z6792,Z3418,Z3418⟩⟩,⟨⟨(R u7 Z719 7),Z4651,Z7494,(R u7 Z719 7)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5258,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5750,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3647,(R Z6891 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R Z6922 u28 28),(R u65 Z21 65)⟩,⟨Z774,Z4702,Z7605,Z774⟩,⟨Z1592,(R Z5294 u53 53),Z1592,Z1592⟩,⟨Z2451,(R (R Z5785 u53 53) u63 63),Z2451,Z2451⟩⟩,⟨⟨Z247,Z4026,Z7082,Z247⟩,⟨(R u84 Z944 84),Z4832,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1759,(R (R Z5393 u45 45) u53 53),Z1759,Z1759⟩,⟨Z2757,(R u61 Z6215 61),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z421 65),Z4271,Z7194,(R u65 Z421 65)⟩,⟨(R u7 Z1149 7),Z4946,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5548 u29 29),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6734,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u108 Z591 108),(R Z4481 u45 45),Z7346,(R u108 Z591 108)⟩,⟨Z1374,Z5042,Z1374,Z1374⟩,⟨(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),Z5653,(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3471,Z6818,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3789,Z6963,(R u1 Z38 1)⟩,⟨Z804,Z4741,Z7673,Z804⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5324,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R (R (R Z5834 u45 45) u53 53) u63 63),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z298,Z4074,Z7106,Z298⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4858 u63 63),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1831,(R (R Z5414 u53 53) u63 63),Z1831,Z1831⟩,⟨Z2856,(R u61 Z6367 61),Z2856,Z2856⟩⟩,⟨⟨Z469,Z4308,Z7224,Z469⟩,⟨(R Z1203 u20 20),(R Z4973 u29 29),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2016 71),(R Z5575 u29 29),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3323,(R Z6754 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z650,Z4531,Z7404,Z650⟩,⟨Z1423,Z5202,Z1423,Z1423⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5692 u63 63),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3530,(R Z6840 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,(R Z6998 u28 28),(R u65 Z71 65)⟩,⟨(R u65 Z853 65),(R Z4780 u53 53),(R Z7742 u28 28),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),Z5345,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2602 116),(R (R Z5859 u53 53) u63 63),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4191,(R Z7132 u28 28),(R u71 Z328 71)⟩,⟨Z1072,Z4886,Z1072,Z1072⟩,⟨Z1871,Z5488,Z1871,Z1871⟩,⟨Z2888,(R u61 Z6511 61),Z2888,Z2888⟩⟩,⟨⟨Z499,(R (R Z4391 u29 29) u45 45),Z7257,Z499⟩,⟨(R u121 Z1265 121),(R Z4994 u45 45),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2050,(R Z5597 u63 63),Z2050,Z2050⟩,⟨Z3373,Z6776,Z3373,Z3373⟩⟩,⟨⟨(R u94 Z684 94),(R Z4621 u45 45),(R Z7450 u28 28),(R u94 Z684 94)⟩,⟨(R u94 Z1476 94),(R Z5233 u29 29),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u108 Z2281 108),(R (R Z5728 u45 45) u53 53),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3611,Z6862,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3982,Z7055,(R Z164 u20 20)⟩,⟨Z897,Z4800,Z7824,Z897⟩,⟨Z1731,(R Z5365 u45 45),Z1731,Z1731⟩,⟨(R u116 Z2693 116),(R u61 Z6007 61),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4231,Z7164,(R u7 Z344 7)⟩,⟨(R u94 Z1107 94),Z4927,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1925,(R (R Z5528 u29 29) u53 53),Z1925,Z1925⟩,⟨(R u121 Z3045 121),Z6716,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z557,Z4429,Z7295,Z557⟩,⟨Z1317,Z5015,Z1317,Z1317⟩,⟨Z2078,(R (R Z5628 u45 45) u53 53),Z2078,Z2078⟩,⟨Z3427,(R Z6796 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z725 7),Z4663,(R Z7523 u28 28),(R u7 Z725 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5266,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z5762 u45 45),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3658,Z6896,Z3658,Z3658⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38030 ok38030)
