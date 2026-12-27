import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s28628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 1026915284114751620) (lf 981883683269722164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 8781316788803793485836) (lf 44535120453641) (lf 44535120453641)) (lf 16040911075)) (node (node (lf 80999653353768227677749252) (lf 136348771008632) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 1035933475868033088) (lf 7449468971) (lf 7449468971)) (node (lf 13758931085) (lf 7674584206371291693076) (lf 13758931085) (lf 13758931085)) (lf 811091)) (node (node (lf 1466515) (lf 1026915279751708712) (lf 1466515) (lf 1466515)) (node (lf 2023609) (lf 9150639019429028773972) (lf 2023609) (lf 2023609)) (node (lf 14564368533) (lf 7969849211738563002400) (lf 14564368533) (lf 14564368533)) (lf 3293467)) (node (node (lf 88521223348365) (lf 126452293746728) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624272048) (lf 7010483398720960593928) (lf 106115624272048) (lf 106115624272048)) (node (lf 999919527894007962) (lf 6789194546121779052586) (lf 999919527894007962) (lf 999919527894007962)) (lf 3457357))) (node (node (node (lf 1335435) (lf 900814492802809900) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 900822186498523194) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564270279) (lf 7305631306099873546252) (lf 14564270279) (lf 14564270279)) (lf 1892581)) (node (node (lf 385041) (lf 7379508363183486566428) (lf 385041) (lf 385041)) (node (lf 35737416622125) (lf 8486466154184659615816) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040730831) (lf 7453367392674450538516) (lf 16040730831) (lf 16040730831)) (lf 16712130791)) (node (node (lf 810733704834072708) (lf 1116994970222805032) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524816023593) (lf 119855223930970) (lf 66524816023593) (lf 66524816023593)) (node (lf 14564384967) (lf 8191102056431446442020) (lf 14564384967) (lf 14564384967)) (lf 3195179)) (node (node (lf 1302683) (lf 8412580083304722071596) (lf 1302683) (lf 1302683)) (node (lf 14161633475) (lf 6494001586253917896712) (lf 14161633475) (lf 14161633475)) (node (lf 69825364418639) (lf 8191237175415384080440) (lf 69825364418639) (lf 69825364418639)) (lf 3424599))) (node (node (node (lf 11074084997) (lf 105559559241739) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431523) (lf 1053944575842664506) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291233317385855918090) (lf 8191183108030599725068) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1630363545428901930)) (node (node (lf 1695903) (lf 8043681221830785957916) (lf 1695903) (lf 1695903)) (node (lf 1482931) (lf 1035937873914544200) (lf 1482931) (lf 1482931)) (node (lf 14027448521) (lf 7969732114849716273178) (lf 14027448521) (lf 14027448521)) (lf 1040481)) (node (node (lf 5973155873) (lf 1117002666804314152) (lf 5973155873) (lf 5973155873)) (node (lf 105015911276699) (lf 1053967665586847844) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973401673) (lf 8781505953182282924068) (lf 5973401673) (lf 5973401673)) (lf 3506485)) (node (node (lf 88521290514576) (lf 837768493180338228) (lf 88521290514576) (lf 88521290514576)) (node (lf 125908377215173) (lf 7674674271766769500168) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332287299617) (lf 7674755369545411149892) (lf 53332287299617) (lf 53332287299617)) (lf 3375461))) (node (node (node (lf 9664798852) (lf 981902372551442443) (lf 9664798852) (lf 9664798852)) (node (lf 1351104630041640972) (lf 954868682575216704) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 42336231399437) (lf 6125039689778361270292) (lf 42336231399437) (lf 42336231399437)) (lf 13503516619794991923246)) (node (node (lf 11879456909) (lf 981870489130188828) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740197) (lf 1035940072937799756) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569923) (lf 8191093047033168429088) (lf 14698569923) (lf 14698569923)) (lf 3178765)) (node (node (lf 8043492070650799079562) (lf 117656200593448) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405487) (lf 7969624018563054534664) (lf 106115691405487) (lf 106115691405487)) (node (lf 119311374647496) (lf 7969786164642314584102) (lf 119311374647496) (lf 119311374647496)) (lf 3162439)) (node (node (lf 12013887651) (lf 8486421107193269551156) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821732469624815622) (lf 8781587002582412951560) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1876069) (lf 3285391)))) (node (node (node (node (lf 548871) (lf 900805696709787676) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 1116991671688233012) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 6789095450437302304780) (lf 48933166948361) (lf 48933166948361)) (lf 16040911047)) (node (node (lf 95117487743109) (lf 900805692213231644) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702699) (lf 918844281589432392) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 6494001592850987663380) (lf 5436465223) (lf 5436465223)) (lf 2023651)) (node (node (lf 1220629) (lf 864790088797028392) (lf 1220629) (lf 1220629)) (node (lf 1564839) (lf 981902374967394390) (lf 1564839) (lf 1564839)) (node (lf 1761367) (lf 8191237162221244547104) (lf 1761367) (lf 1761367)) (lf 3522845)) (node (node (lf 720662262378037388) (lf 7379508371979579588652) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115221553312) (lf 7674566185375712411656) (lf 106115221553312) (lf 106115221553312)) (node (lf 1745101) (lf 7305739412282139934768) (lf 1745101) (lf 1745101)) (lf 3244369))) (node (node (node (lf 1597603) (lf 963869282075574283) (lf 1597603) (lf 1597603)) (node (lf 31338833158153) (lf 9150503897146556252218) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564270277) (lf 7305649320498383061004) (lf 14564270277) (lf 14564270277)) (lf 1892553)) (node (node (lf 385055) (lf 8412526031313100505116) (lf 385055) (lf 385055)) (node (lf 11215908654132681342992) (lf 8634058121173113978952) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972615) (lf 7674755343157132083220) (lf 14966972615) (lf 14966972615)) (lf 2023655)) (node (node (lf 7822230220957683957892) (lf 981890277923356712) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622837) (lf 8634112174264247173210) (lf 16711622837) (lf 16711622837)) (node (lf 14430134471) (lf 7969759141945038684196) (lf 14430134471) (lf 14430134471)) (lf 3326251)) (node (node (lf 1826975) (lf 9150503889449974857772) (lf 1826975) (lf 1826975)) (node (lf 46734412161093) (lf 7674593206973476683784) (lf 46734412161093) (lf 46734412161093)) (node (lf 105785658223678075989245982) (lf 7969885253729721565240) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3440987))) (node (node (node (lf 13221601413) (lf 918844284475113544) (lf 13221601413) (lf 13221601413)) (node (lf 129205167022243) (lf 8043681241621995257920) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314784459) (lf 8191264172823892541452) (lf 129207314784459) (lf 129207314784459)) (lf 131407411962027)) (node (node (lf 1140957193) (lf 8412634117704157593628) (lf 1140957193) (lf 1140957193)) (node (lf 1532083) (lf 954875279644983372) (lf 1532083) (lf 1532083)) (node (lf 14027399313) (lf 7231952423892539605018) (lf 14027399313) (lf 14027399313)) (lf 794689)) (node (node (lf 50029725442067) (lf 112156629106728) (lf 50029725442067) (lf 50029725442067)) (node (lf 104466155454618) (lf 1117021358905032810) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510288981) (lf 8191237164420267802660) (lf 6510288981) (lf 6510288981)) (lf 3506491)) (node (node (lf 105563922071696) (lf 8412580087702768582708) (lf 105563922071696) (lf 105563922071696)) (node (lf 125907840311429) (lf 7969849198544423469064) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181475939) (lf 8191327255104513048646) (lf 7181475939) (lf 7181475939)) (lf 3506533))) (node (node (node (lf 13422952585) (lf 125351037239307) (lf 13422952585) (lf 13422952585)) (node (lf 97318390243469) (lf 8412697187890150195264) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495239061920104460) (lf 7305631310497920057364) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16040943847)) (node (node (lf 14026940553) (lf 1116978477548699676) (lf 14026940553) (lf 14026940553)) (node (lf 101167217918100) (lf 963886874932985940) (lf 101167217918100) (lf 101167217918100)) (node (lf 48933972254741) (lf 7305658338692754096160) (lf 48933972254741) (lf 48933972254741)) (lf 3293453)) (node (node (lf 1286173) (lf 1053962166686400552) (lf 1286173) (lf 1286173)) (node (lf 12819325103) (lf 6124985639985762959368) (lf 12819325103) (lf 12819325103)) (node (lf 1794139) (lf 7453313359374526644262) (lf 1794139) (lf 1794139)) (lf 3293511)) (node (node (lf 55528357437477) (lf 8043735278220454035508) (lf 55528357437477) (lf 55528357437477)) (node (lf 118211393167559) (lf 6051198665889813790732) (lf 118211393167559) (lf 118211393167559)) (lf 1603336999258325028) (lf 3359091)))) (node (node (node (node (lf 548883) (lf 105562444922920) (lf 548883) (lf 548883)) (node (lf 10847144907794593103878) (lf 1026919679543509044) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12101460473106039095304) (lf 7453178237092054122508) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 15503777959)) (node (node (lf 112711552835717) (lf 85768349745180) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 918844283602698312) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 7969759133148945661972) (lf 6375989323) (lf 6375989323)) (lf 1859763)) (node (node (lf 46732801187861) (lf 98962489376808) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 117656200675414) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 7969930276531855818784) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162407)) (node (node (lf 6375612447) (lf 8486313016404165951532) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 6272631650169745866760) (lf 5033746499) (lf 5033746499)) (node (lf 1826911) (lf 7969885249331675054128) (lf 1826911) (lf 1826911)) (lf 3375445))) (node (node (node (lf 2483101701) (lf 98964502642699) (lf 2483101701) (lf 2483101701)) (node (lf 10920724719606218129416) (lf 963872581281824826) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 119311039013001) (lf 6789167508031340363788) (lf 119311039013001) (lf 119311039013001)) (lf 16711983305)) (node (node (lf 1187979) (lf 837755299040804892) (lf 1187979) (lf 1187979)) (node (lf 12953460911) (lf 1035937872303882312) (lf 12953460911) (lf 12953460911)) (node (lf 1712209) (lf 6051252716781923729434) (lf 1712209) (lf 1712209)) (lf 16712130777)) (node (node (lf 14362591378) (lf 1116998268757737512) (lf 14362591378) (lf 14362591378)) (node (lf 1531963) (lf 1053967664244621408) (lf 1531963) (lf 1531963)) (node (lf 16577650887) (lf 7231952429390097743908) (lf 16577650887) (lf 16577650887)) (lf 3178801)) (node (node (lf 6509830173) (lf 1026915279752134700) (lf 6509830173) (lf 6509830173)) (node (lf 97926090784102505085681668) (lf 7674611221371986198536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610177982622) (lf 7969930289725995352120) (lf 122610177982622) (lf 122610177982622)) (lf 3162463))) (node (node (node (lf 7231862348606289805445) (lf 1053952273296474184) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633913990596238000266) (lf 9150485886046581620800) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8043708269824413548682) (lf 6125012668180596998164) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 130857656139946)) (node (node (lf 2214731785) (lf 8634031075386093895708) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 8634058123372137234508) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 8191183115727181119514) (lf 6107619411) (lf 6107619411)) (lf 3252619)) (node (node (lf 85232590831888008332066826) (lf 981901273039798312) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 6051162634893771505672) (lf 1564735) (lf 1564735)) (node (lf 66526963769417) (lf 7969903257133114802212) (lf 66526963769417) (lf 66526963769417)) (lf 3277119)) (node (node (lf 2886000675) (lf 7896107282434980642868) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 7969876220142187741192) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15369789635) (lf 3424615))) (node (node (node (lf 352267) (lf 136348770959456) (lf 352267) (lf 352267)) (node (lf 96768634421388) (lf 1035933474257371200) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027432139) (lf 6125057704176870785044) (lf 14027432139) (lf 14027432139)) (lf 1076488969238724782)) (node (node (lf 7674638256168252833928) (lf 1053928083168247836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819308723) (lf 9150566961834990714964) (lf 12819308723) (lf 12819308723)) (node (lf 1531272257522401300) (lf 8191102054232423186464) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3244303)) (node (node (lf 18143888187405) (lf 126450683084840) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356228145) (lf 7231790284410349322248) (lf 35738356228145) (lf 35738356228145)) (node (lf 1558297154224209946) (lf 8781478932684030279718) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162443)) (node (node (lf 125905692565667) (lf 9150539922645040398388) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035945575462789314) (lf 6789068428839538032652) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 125909316706469) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 126453166161960) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 1116991672091082804) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512069) (lf 6125039685380314759180) (lf 13490512069) (lf 13490512069)) (lf 135805726941383)) (node (node (lf 7527046280383705464964) (lf 6641602571436743295004) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 954873080621727816) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 7674674278363839266836) (lf 7449862223) (lf 7449862223)) (lf 8121147495)) (node (node (lf 99516339626117) (lf 864793387331960872) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825639465) (lf 1117010363788755030) (lf 3825639465) (lf 3825639465)) (node (lf 14564384979) (lf 6789149506826970382372) (lf 14564384979) (lf 14564384979)) (lf 3326247)) (node (node (lf 10805829787) (lf 9150422824656682041388) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 7305649318299359805448) (lf 15235326147) (lf 15235326147)) (node (lf 53332690001951) (lf 7305793459875714990136) (lf 53332690001951) (lf 53332690001951)) (lf 3490133))) (node (node (node (lf 4630618117) (lf 954865381221548043) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 1035930175722487866) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 7305739392490930634764) (lf 1663051) (lf 1663051)) (lf 61030076604459)) (node (node (lf 1302667) (lf 8412580074508629049372) (lf 1302667) (lf 1302667)) (node (lf 12953460881) (lf 8486529204579442917448) (lf 12953460881) (lf 12953460881)) (node (lf 12396644407632502292496) (lf 7231844337501482516506) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 8523735135)) (node (node (lf 3825377289) (lf 963880277192015912) (lf 3825377289) (lf 3825377289)) (node (lf 1414164371814629418) (lf 126452293746784) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 48934106603593) (lf 8191183121224739258404) (lf 48934106603593) (lf 48934106603593)) (lf 3375413)) (node (node (lf 87046201075363972919820304) (lf 1026915281496997932) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111478853827) (lf 7969786148149640167432) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690018385) (lf 7969930293024530235454) (lf 53332690018385) (lf 53332690018385)) (lf 3342687))) (node (node (node (lf 1122313) (lf 981901273039798283) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 8633995066380284166208) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478159274122) (lf 7305604288900155785236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1957999)) (node (node (lf 5436088337) (lf 963856088607408156) (lf 5436088337) (lf 5436088337)) (node (lf 1387139475112869908) (lf 1117004865827766348) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14295916691) (lf 7231862355198526914592) (lf 14295916691) (lf 14295916691)) (lf 3211529)) (node (node (lf 102814874558611) (lf 116556688949288) (lf 102814874558611) (lf 102814874558611)) (node (lf 96114251527134608856825886) (lf 7231754255613330292744) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 119311441764553) (lf 8781623046772594769956) (lf 119311441764553) (lf 119311441764553)) (lf 3178821)) (node (node (lf 15235063971) (lf 9150485879449511854132) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 8191246156226359771144) (lf 1630279) (lf 1630279)) (lf 15504007331) (lf 3457387))) (node (node (node (lf 1400971) (lf 125352782102539) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 8486529200181396406336) (lf 4228259887) (lf 4228259887)) (node (lf 13758980237) (lf 7010501419716539875348) (lf 13758980237) (lf 13758980237)) (lf 15973613744)) (node (node (lf 10403094675) (lf 918828887084204072) (lf 10403094675) (lf 10403094675)) (node (lf 1564857) (lf 1117009263874277460) (lf 1564857) (lf 1564857)) (node (lf 14295916741) (lf 7305739403486046912544) (lf 14295916741) (lf 14295916741)) (lf 3408153)) (node (node (lf 10805813403) (lf 1053967664244621352) (lf 10805813403) (lf 10805813403)) (node (lf 106115691389105) (lf 6789095448238279049224) (lf 106115691389105) (lf 106115691389105)) (node (lf 14698569931) (lf 7674737338654227218470) (lf 14698569931) (lf 14698569931)) (lf 3342667)) (node (node (lf 125905692565637) (lf 963869284760207412) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 7453151215494289850380) (lf 44535120453701) (lf 44535120453701)) (lf 61029808136231) (lf 3473785))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 1026919682161262724) (lf 1026919677798645812) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933166964745) (lf 6051225687487578062860) (lf 48933166964745) (lf 48933166964745)) (lf 15504007367)) (node (node (lf 81000833945388945089052676) (lf 774704900767809564) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 9150639008433912496192) (lf 4228243495) (lf 4228243495)) (node (lf 936861435992506508) (lf 7969732111551181389844) (lf 936861435992506508) (lf 936861435992506508)) (lf 811059)) (node (node (lf 1728659) (lf 1053936877918584872) (lf 1728659) (lf 1728659)) (node (lf 12819259559) (lf 1117009264277127252) (lf 12819259559) (lf 12819259559)) (node (lf 119311307415701) (lf 7305793446681575456800) (lf 119311307415701) (lf 119311307415701)) (lf 3326235)) (node (node (lf 10805813397) (lf 128651317035048) (lf 10805813397) (lf 10805813397)) (node (lf 106115624272032) (lf 7231844327605877866504) (lf 106115624272032) (lf 106115624272032)) (node (lf 1794261) (lf 7969822195638356869162) (lf 1794261) (lf 1794261)) (lf 3490125))) (node (node (node (lf 1597579) (lf 900818886352863243) (lf 1597579) (lf 1597579)) (node (lf 31338833174537) (lf 9150485882748046737466) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512009) (lf 7674566187574735667212) (lf 13490512009) (lf 13490512009)) (lf 16711999717)) (node (node (lf 647185) (lf 7527082315773431414812) (lf 647185) (lf 647185)) (node (lf 35737416605737) (lf 9150548940839411433544) (lf 35737416605737) (lf 35737416605737)) (node (lf 13893198023) (lf 7674728321559367811092) (lf 13893198023) (lf 13893198023)) (lf 16712130775)) (node (node (lf 954848892909928580) (lf 102263037575208) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120705081) (lf 8486529214475047567450) (lf 8120705081) (lf 8120705081)) (node (lf 16577667287) (lf 8781397866791225835556) (lf 16577667287) (lf 16577667287)) (lf 3244331)) (node (node (lf 12819095707) (lf 864785694911365164) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 6789149491433807593480) (lf 15235375299) (lf 15235375299)) (node (lf 105784551419033653416149022) (lf 8781532985775163473976) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490135))) (node (node (node (lf 13221568645) (lf 1026926277485690944) (lf 13221568645) (lf 13221568645)) (node (lf 129204227498147) (lf 1116994970625966138) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233317385788735498) (lf 7674737324360576057356) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1630361895557480490)) (node (node (lf 1695919) (lf 900805693824106524) (lf 1695919) (lf 1695919)) (node (lf 12550840499) (lf 1053952272424058952) (lf 12550840499) (lf 12550840499)) (node (lf 14027432137) (lf 6789149501329412243482) (lf 14027432137) (lf 14027432137)) (lf 1040449)) (node (node (lf 5973155849) (lf 109959619084328) (lf 5973155849) (lf 5973155849)) (node (lf 105015911211163) (lf 1117018060370149476) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901719) (lf 7305793448880598712356) (lf 8120901719) (lf 8120901719)) (lf 3522869)) (node (node (lf 105563922088092) (lf 9150422829054728552500) (lf 105563922088092) (lf 105563922088092)) (node (lf 117111478853765) (lf 7969822176946659196936) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738332016672) (lf 7969930296323065118788) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3391845))) (node (node (node (lf 109960827576452) (lf 117654187327499) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318390292645) (lf 963875879816708160) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 6789122476433113088020) (lf 44535388872717) (lf 44535388872717)) (lf 13503584176538449985582)) (node (node (lf 14026940557) (lf 1026906483659112476) (lf 14026940557) (lf 14026940557)) (node (lf 99517816152213) (lf 9150639015030982262860) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569875) (lf 8781388857392947822624) (lf 14698569875) (lf 14698569875)) (lf 3195149)) (node (node (lf 8043618172539944263818) (lf 119853210615848) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405471) (lf 5682263782215928414216) (lf 106115691405471) (lf 106115691405471)) (node (lf 136354006221012) (lf 7010591501604692099110) (lf 136354006221012) (lf 136354006221012)) (lf 3211591)) (node (node (lf 15235113123) (lf 8633995059783214399540) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768226848774) (lf 8191327221019652587528) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 195719848542276) (lf 3309935)))) (node (node (node (node (lf 286731) (lf 954848888546885643) (lf 286731) (lf 286731)) (node (lf 10846892702916925472774) (lf 98964503003188) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 48933703852041) (lf 7010456379322219577356) (lf 48933703852041) (lf 48933703852041)) (lf 16040911015)) (node (node (lf 95118293082253) (lf 918820090991149084) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 8486421118188385828936) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 6789149498030877360148) (lf 6376005711) (lf 6376005711)) (lf 2023635)) (node (node (lf 3557007381) (lf 900818886352863272) (lf 3557007381) (lf 3557007381)) (node (lf 2023615) (lf 1026938369496318038) (lf 2023615) (lf 2023615)) (node (lf 52232775721031) (lf 7674737335355692335136) (lf 52232775721031) (lf 52232775721031)) (lf 3178785)) (node (node (lf 1302559) (lf 7527082324569524437036) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 7969714090555602108424) (lf 1597507) (lf 1597507)) (node (lf 1745053) (lf 7674674293757002055728) (lf 1745053) (lf 1745053)) (lf 3260753))) (node (node (node (lf 873787397950750852) (lf 981883680853491723) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 31339370061833) (lf 954865382027067450) (lf 31339370061833) (lf 31339370061833)) (node (lf 119310502109321) (lf 8781388846397831544844) (lf 119310502109321) (lf 119310502109321)) (lf 16711999689)) (node (node (lf 647199) (lf 8633886960198017777692) (lf 647199) (lf 647199)) (node (lf 11215908654132681310224) (lf 9150566955237920948296) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16040714439) (lf 8191264177221939052564) (lf 16040714439) (lf 16040714439)) (lf 2023639)) (node (node (lf 954862087519248516) (lf 105559559241768) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16711688377) (lf 1035947769519194202) (lf 16711688377) (lf 16711688377)) (node (lf 135804653068487) (lf 6789194542823244169252) (lf 135804653068487) (lf 135804653068487)) (lf 3391789)) (node (node (lf 14966841503) (lf 954857685445673004) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 7969741112153366380552) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610245099727) (lf 8191246182614638837816) (lf 122610245099727) (lf 122610245099727)) (lf 3473755))) (node (node (node (lf 11074183301) (lf 954873077803057163) (lf 11074183301) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 900825485033406528) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129206509461699) (lf 7969930265536739541004) (lf 129206509461699) (lf 129206509461699)) (lf 131407411765419)) (node (node (lf 2214731789) (lf 918820094346887196) (lf 2214731789) (lf 2214731789)) (node (lf 1466531) (lf 963882478899740748) (lf 1466531) (lf 1466531)) (node (lf 941365585509941392) (lf 7305739400187512029210) (lf 941365585509941392) (lf 941365585509941392)) (lf 3162371)) (node (node (lf 50031738724379) (lf 1026932871938015272) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466155389082) (lf 5460866824533992112136) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526426865737) (lf 7674737337554715590692) (lf 66526426865737) (lf 66526426865737)) (lf 3522875)) (node (node (lf 1335331) (lf 864790092957876276) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 7305793433487435923464) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181492323) (lf 8781650096957661364312) (lf 7181492323) (lf 7181492323)) (lf 3539301))) (node (node (node (lf 109960827576452) (lf 126450683084811) (lf 109960827576452) (lf 109960827576452)) (node (lf 96768634470564) (lf 9150566950839874437184) (lf 96768634470564) (lf 96768634470564)) (node (lf 1495237412451287052) (lf 7674566191972782178324) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16040943823)) (node (node (lf 11879587985) (lf 85770363469852) (lf 11879587985) (lf 11879587985)) (node (lf 828761849185206420) (lf 9150548947436481200212) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1531272257522516036) (lf 7453232291282698944544) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3326221)) (node (node (lf 18143888236565) (lf 1117012562409111592) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325087) (lf 6272559592575707807752) (lf 12819325087) (lf 12819325087)) (node (lf 52232909840411) (lf 7674674288259443916838) (lf 52232909840411) (lf 52232909840411)) (lf 3342663)) (node (node (lf 55528894308389) (lf 954862083492184116) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023060679) (lf 6124985642184786214924) (lf 127008023060679) (lf 127008023060679)) (lf 195719848296484) (lf 3391859)))) (node (node (node (node (lf 548899) (lf 109955994943499) (lf 548899) (lf 548899)) (node (lf 15503515811) (lf 8634112153373526245428) (lf 15503515811) (lf 15503515811)) (node (lf 12101460473106039078920) (lf 7674539165976971395084) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 131407143526599)) (node (node (lf 112711552966797) (lf 1026906483658653724) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226795) (lf 954873078608461896) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 7231916391796985692180) (lf 7449731147) (lf 7449731147)) (lf 1728691)) (node (node (lf 99516339626131) (lf 1053941275965161512) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953542185) (lf 1026938371241181270) (lf 35737953542185) (lf 35737953542185)) (node (lf 12618104419557713788998) (lf 8191327234213792120864) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3211559)) (node (node (lf 4228112411) (lf 9150395803058917769260) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 6493992579054663139336) (lf 13356277955) (lf 13356277955)) (node (lf 53332690034775) (lf 7969930285327948841008) (lf 53332690034775) (lf 53332690034775)) (lf 3391829))) (node (node (node (lf 4630585349) (lf 900822184887795723) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 8486484160886587736122) (lf 1400875) (lf 1400875)) (node (lf 14027399305) (lf 7453250294686092181516) (lf 14027399305) (lf 14027399305)) (lf 2040009)) (node (node (lf 1302673) (lf 837755301054070812) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 1053952271081799752) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395977) (lf 6125039693076896153626) (lf 53331750395977) (lf 53331750395977)) (lf 16712130745)) (node (node (lf 2214764553) (lf 105561572507688) (lf 2214764553) (lf 2214764553)) (node (lf 34638576115755) (lf 1117018059967332448) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798002144061571270) (lf 7305739405685070168100) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211569)) (node (node (lf 53328528777233) (lf 1116987273641721900) (lf 53328528777233) (lf 53328528777233)) (node (lf 97926681079912863791333380) (lf 7969759126551875895304) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610177917086) (lf 8191291218610912624696) (lf 122610177917086) (lf 122610177917086)) (lf 3277151))) (node (node (node (lf 73735) (lf 954875276826345483) (lf 73735) (lf 73735)) (node (lf 8633913991695749628042) (lf 900825487046672448) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634004080183119200394) (lf 6789095454835348815892) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 130857655943338)) (node (node (lf 3288473609) (lf 9150539909450900865052) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 9150566957436944203852) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 6125057710773940551712) (lf 14430150867) (lf 14430150867)) (lf 3318163)) (node (node (lf 85232590957989897477251082) (lf 116554675683368) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956091) (lf 6272523563778688778248) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288969) (lf 8781559996377811468324) (lf 6510288969) (lf 6510288969)) (lf 3309887)) (node (node (lf 11208532131) (lf 900818887963639860) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 8191237149027105013768) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15369789603) (lf 3359083))) (node (node (node (lf 614411) (lf 8456503307) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 1053947873035288640) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 6272631656766815633428) (lf 114912724082829) (lf 114912724082829)) (lf 1958097)) (node (node (lf 1204243) (lf 1116978477951549468) (lf 1204243) (lf 1204243)) (node (lf 12416606375) (lf 981901275455766612) (lf 12416606375) (lf 12416606375)) (node (lf 14564368595) (lf 7969759139746015428640) (lf 14564368595) (lf 14564368595)) (lf 3260687)) (node (node (lf 1279039888305635348) (lf 128649974775848) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356228129) (lf 7453151213295266594824) (lf 35738356228129) (lf 35738356228129)) (node (lf 1558295504352788506) (lf 7305793449980110340134) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195211)) (node (node (lf 125906229436579) (lf 954862085505450036) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035945575865450695) (lf 7010429357724455305228) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 15369543845) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 128652189450280) (lf 1335429) (lf 1335429)) (node (lf 31338833174565) (lf 864793389479493690) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 6789122472035066576908) (lf 110514274869385) (lf 110514274869385)) (lf 135805726941351)) (node (node (lf 7527046286980976582794) (lf 7822194192156302082076) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040583343) (lf 8043744296414825070664) (lf 16040583343) (lf 16040583343)) (node (lf 14027448523) (lf 7969822183543728963604) (lf 14027448523) (lf 14027448523)) (lf 8121147479)) (node (node (lf 117108525670533) (lf 981886979388424232) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524279119913) (lf 1026940568519573594) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610110881991) (lf 7231871364596804927524) (lf 122610110881991) (lf 122610110881991)) (lf 3408169)) (node (node (lf 1319071) (lf 837764097147093036) (lf 1319071) (lf 1319071)) (node (lf 13624729795) (lf 7674584199774221926408) (lf 13624729795) (lf 13624729795)) (node (lf 69825498701855) (lf 7453367412465659838520) (lf 69825498701855) (lf 69825498701855)) (lf 3539285))) (node (node (node (lf 4630683653) (lf 981886979388424203) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 1116994970223116346) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979623499) (lf 7453313345080875483148) (lf 58829979623499) (lf 58829979623499)) (lf 58830516477995)) (node (node (lf 1433739) (lf 9150449837458353291292) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 8634103157169387765832) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396644407632502259728) (lf 7305631313796454940698) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 8523604031)) (node (node (lf 5972860937) (lf 109957605818408) (lf 5972860937) (lf 5972860937)) (node (lf 1414164371814629402) (lf 1117021358502264928) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 5973401685) (lf 8781478931584518651940) (lf 5973401685) (lf 5973401685)) (lf 3391797)) (node (node (lf 106113677910173) (lf 1035922480751755308) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111747289283) (lf 7231952413996934955016) (lf 117111747289283) (lf 117111747289283)) (node (lf 6510338137) (lf 7674737355146901635140) (lf 6510338137) (lf 6510338137)) (lf 3408225))) (node (node (node (lf 2751602697) (lf 116557561462868) (lf 2751602697) (lf 2751602697)) (node (lf 24741897609229) (lf 9150503900445091135552) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 7674539170375017906196) (lf 1679437) (lf 1679437)) (lf 69826438324327)) (node (node (lf 5436219409) (lf 963856090620674076) (lf 5436219409) (lf 5436219409)) (node (lf 11363446580124630417428) (lf 112158642536524) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14698602707) (lf 7453223284083444187168) (lf 14698602707) (lf 14698602707)) (lf 3227913)) (node (node (lf 120409073901723) (lf 981902372551442472) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732696719620923834398) (lf 7305541231908302716936) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 136903762043093) (lf 6789167522324991524902) (lf 136903762043093) (lf 136903762043093)) (lf 3195205)) (node (node (lf 11476983971) (lf 900818889976905780) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 7674755336560062316552) (lf 56630687899719) (lf 56630687899719)) (lf 15772442819) (lf 3506539))) (node (node (node (lf 1663115) (lf 126452293746699) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 9150611986836148224064) (lf 7449485359) (lf 7449485359)) (node (lf 14027432133) (lf 7231862348601457147924) (lf 14027432133) (lf 14027432133)) (lf 974947)) (node (node (lf 12013707411) (lf 954857684640038952) (lf 12013707411) (lf 12013707411)) (node (lf 16577454265) (lf 116556689047636) (lf 16577454265) (lf 16577454265)) (node (lf 14295916693) (lf 7453313356075991760928) (lf 14295916693) (lf 14295916693)) (lf 3195163)) (node (node (lf 86322065875085) (lf 1117018059967332392) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389089) (lf 6051252706886319079432) (lf 106115691389089) (lf 106115691389089)) (node (lf 14698504347) (lf 7969885243834116915238) (lf 14698504347) (lf 14698504347)) (lf 3375437)) (node (node (lf 125906229436549) (lf 981883681256456244) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 7674512144379207122956) (lf 48933166964805) (lf 48933166964805)) (lf 13208400242012121219142) (lf 3539321))))) (node (node (node (node (node (lf 286725) (lf 810733698323546123) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 1035926877187604532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852101) (lf 6125012663782550487052) (lf 48933703852101) (lf 48933703852101)) (lf 15504007335)) (node (node (lf 81000834017446539126980612) (lf 810733698323644444) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 1053947874377547840) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 8191093040436098662420) (lf 1695823) (lf 1695823)) (lf 679987)) (node (node (lf 12013756563) (lf 1116987273641295912) (lf 12013756563) (lf 12013756563)) (node (lf 1564851) (lf 8412697199984778100822) (lf 1564851) (lf 1564851)) (node (lf 14295802005) (lf 7674728328156437577760) (lf 14295802005) (lf 14295802005)) (lf 3440925)) (node (node (lf 10805813389) (lf 136347898544168) (lf 10805813389) (lf 10805813389)) (node (lf 106115624206496) (lf 7305631303900850290696) (lf 106115624206496) (lf 106115624206496)) (node (lf 1794253) (lf 8191327239711350259754) (lf 1794253) (lf 1794253)) (lf 3178833))) (node (node (node (lf 1335443) (lf 918833285130780683) (lf 1335443) (lf 1335443)) (node (lf 31339370061861) (lf 900822188511789114) (lf 31339370061861) (lf 31339370061861)) (node (lf 119311039013061) (lf 7969714092754625363980) (lf 119311039013061) (lf 119311039013061)) (lf 15504023753)) (node (node (lf 385035) (lf 8043591149838238384156) (lf 385035) (lf 385035)) (node (lf 91880723694654925561987088) (lf 963880279876485192) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14966972619) (lf 7969876226739257507860) (lf 14966972619) (lf 14966972619)) (lf 2040055)) (node (node (lf 954862087519248530) (lf 900825483422728232) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8120639529) (lf 8634103167064992415834) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631495) (lf 6789167521225479897124) (lf 122609976631495) (lf 122609976631495)) (lf 3260715)) (node (node (lf 14966579355) (lf 9150485875051465343020) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 7231871349203642138632) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 105785658228184424664121374) (lf 7453376419664914595896) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3359067))) (node (node (node (lf 10000375941) (lf 1116998270033264704) (lf 10000375941) (lf 10000375941)) (node (lf 129205167038635) (lf 7527172407557188288576) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206509478091) (lf 7969885229540465754124) (lf 129206509478091) (lf 129206509478091)) (lf 13355938164155175485482)) (node (node (lf 927837191354318986) (lf 9150485866255372320796) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12148170915) (lf 1117002667207360584) (lf 12148170915) (lf 12148170915)) (node (lf 114912724066449) (lf 7969741122048971030554) (lf 114912724066449) (lf 114912724066449)) (lf 991329)) (node (node (lf 10330573028833030733832) (lf 954875276826345512) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 102816351084699) (lf 1053968765098475622) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287332425) (lf 7453367401470543560740) (lf 53332287332425) (lf 53332287332425)) (lf 3359035)) (node (node (lf 864779649745649808) (lf 837768495193604148) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125908377247941) (lf 8191183105831576469512) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859683) (lf 8191291225207982391364) (lf 1859683) (lf 1859683)) (lf 3424613))) (node (node (node (lf 109960827576452) (lf 117656200593419) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318390292621) (lf 963875881829974080) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495239061920104516) (lf 7010483405318030360596) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 13503584176538181550126)) (node (node (lf 10805715081) (lf 1035913683048071196) (lf 10805715081) (lf 10805715081)) (node (lf 101716973625493) (lf 1053954471447314508) (lf 101716973625493) (lf 101716973625493)) (node (lf 8043744303020015894674) (lf 6789149504627947126816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3244301)) (node (node (lf 8043618171440365453450) (lf 1026940568519524392) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575599) (lf 5903624711100845686792) (lf 12953575599) (lf 12953575599)) (node (lf 136354006221000) (lf 7231952430489609371686) (lf 136354006221000) (lf 136354006221000)) (lf 3227975)) (node (node (lf 1351717) (lf 9150503893848021368884) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 5682263784414951669772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 195719848542244) (lf 3342703)))) (node (node (node (node (lf 548875) (lf 963856087935844363) (lf 548875) (lf 548875)) (node (lf 88859811084653856798556166) (lf 8634103146174271488052) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101460473106039095364) (lf 7231817308207136849932) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 16577781959)) (node (node (lf 112711552868493) (lf 954848888546983964) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819243183) (lf 8633995070778330677320) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 6494019607249497178132) (lf 7449747535) (lf 7449747535)) (lf 2023603)) (node (node (lf 5704491029) (lf 954862082686615592) (lf 5704491029) (lf 5704491029)) (node (lf 2023591) (lf 1053959967663194198) (lf 2023591) (lf 2023591)) (node (lf 52232641470535) (lf 7969885240535582031904) (lf 52232641470535) (lf 52232641470535)) (lf 3277089)) (node (node (lf 2214846491) (lf 7822230229749414133804) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 8781370829800298774536) (lf 4765294659) (lf 4765294659)) (node (lf 1679517) (lf 7969849220534656024624) (lf 1679517) (lf 1679517)) (lf 3293521))) (node (node (node (lf 1089541) (lf 98965375418420) (lf 1089541) (lf 1089541)) (node (lf 10920724719606218145828) (lf 954865384040333370) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 13490495625) (lf 6789149493632830849036) (lf 13490495625) (lf 13490495625)) (lf 2040037)) (node (node (lf 647215) (lf 9150395794262824747036) (lf 647215) (lf 647215)) (node (lf 106114751783085) (lf 981894678385999944) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845519) (lf 7969930269934786052116) (lf 16040845519) (lf 16040845519)) (lf 2039929)) (node (node (lf 1761427) (lf 1026926274868150312) (lf 1761427) (lf 1761427)) (node (lf 136902151184565) (lf 1053962168028708954) (lf 136902151184565) (lf 136902151184565)) (node (lf 14967038151) (lf 7231916400593078714404) (lf 14967038151) (lf 14967038151)) (lf 3457325)) (node (node (lf 1318945) (lf 9150539918246993887276) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 6494019600652427411464) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610177982670) (lf 8781541992974418231352) (lf 122610177982670) (lf 122610177982670)) (lf 3490139))) (node (node (node (lf 13221666949) (lf 981894679258415176) (lf 13221666949) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 8486403099391829803072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314800843) (lf 8191327223218675843084) (lf 129207314800843) (lf 129207314800843)) (lf 129207851638955)) (node (node (lf 3288473613) (lf 8043735265026314502172) (lf 3288473613) (lf 3288473613)) (node (lf 1466515) (lf 8412697194487219961932) (lf 1466515) (lf 1466515)) (node (lf 5839167571) (lf 7674674281662374150170) (lf 5839167571) (lf 5839167571)) (lf 3187075)) (node (node (lf 50031738740763) (lf 1117004865827602472) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816283967642) (lf 5682227753418909384712) (lf 102816283967642) (lf 102816283967642)) (node (lf 5973385289) (lf 7969885242734605287460) (lf 5973385289) (lf 5973385289)) (lf 3162431)) (node (node (lf 2617548835) (lf 7527172400960118521908) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 7453367386077380771848) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15504023779) (lf 3359079))) (node (node (node (lf 106507) (lf 128649974775819) (lf 106507) (lf 106507)) (node (lf 96768634470540) (lf 981890280339488832) (lf 96768634470540) (lf 96768634470540)) (node (lf 1495239061920055308) (lf 7969714097152671875092) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 16040943791)) (node (node (lf 14027071633) (lf 1026906485403975708) (lf 14027071633) (lf 14027071633)) (node (lf 99517749035156) (lf 963886876946251860) (lf 99517749035156) (lf 99517749035156)) (node (lf 1531272257522515988) (lf 7674593220167616217120) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3162383)) (node (node (lf 18143888236557) (lf 119855223881768) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299262110) (lf 6493920521460625080328) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1558297154224275530) (lf 7969822193439333613606) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3408201)) (node (node (lf 55528894341157) (lf 8486457135990288580660) (lf 55528894341157) (lf 55528894341157)) (node (lf 963883583378350274) (lf 6272559594774731063308) (lf 963883583378350274) (lf 963883583378350274)) (lf 15369789637) (lf 3424627)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328918568) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 1035926878798266420) (lf 15503581351) (lf 15503581351)) (node (lf 114912455614661) (lf 7969687071156861091852) (lf 114912455614661) (lf 114912455614661)) (lf 131407143526567)) (node (node (lf 6346382602072256233604) (lf 1116978477548240924) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 8486457146985404858440) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 7231952420594004721684) (lf 6375989319) (lf 6375989319)) (lf 135255098540210)) (node (node (lf 117108525670547) (lf 1116991671687872552) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543157) (lf 1035945570495938646) (lf 4362543157) (lf 4362543157)) (node (lf 12618104422856315822150) (lf 8781650066171335786528) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 3227943)) (node (node (lf 6375596059) (lf 810742499382820908) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 6789140484234552836104) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701915) (lf 8191327243009885143088) (lf 69825498701915) (lf 69825498701915)) (lf 3424597))) (node (node (node (lf 1409392645) (lf 900822189384204346) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 981886981804605498) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564270217) (lf 6789194529629104635916) (lf 14564270217) (lf 14564270217)) (lf 136354878750920)) (node (node (lf 1433745) (lf 7896071240443822080028) (lf 1433745) (lf 1433745)) (node (lf 12953460909) (lf 1117002666804510792) (lf 12953460909) (lf 12953460909)) (node (lf 101553310987325458780586000) (lf 6789122479731647971354) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16711884985)) (node (node (lf 3825475605) (lf 918844280247222312) (lf 3825475605) (lf 3825475605)) (node (lf 34638576115739) (lf 125352782102624) (lf 34638576115739) (lf 34638576115739)) (node (lf 1777753) (lf 7453313358275015016484) (lf 1777753) (lf 1777753)) (lf 3260721)) (node (node (lf 53330676293661) (lf 94566456492076) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926681115941660810297348) (lf 6789194527430081380360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 122609909481630) (lf 8191327247407931654200) (lf 122609909481630) (lf 122609909481630)) (lf 3293535))) (node (node (node (lf 319495) (lf 1117004867103031372) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 8043699256020504772672) (lf 1417261) (lf 1417261)) (node (lf 8634058124478226456714) (lf 7010456383720266088468) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 129207784521898)) (node (node (lf 5435957257) (lf 954848891365916700) (lf 5435957257) (lf 5435957257)) (node (lf 31339638579237) (lf 981896877409255500) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698586323) (lf 6789140497428692369440) (lf 14698586323) (lf 14698586323)) (lf 3350935)) (node (node (lf 85232590957989897410068490) (lf 1026937269984591912) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956063) (lf 6493884492663606050824) (lf 69823350956063) (lf 69823350956063)) (node (lf 8120967257) (lf 7969930278730879074340) (lf 8120967257) (lf 8120967257)) (lf 3350935)) (node (node (lf 11476967587) (lf 8486403092794760036404) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 7674737322161552801800) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15772475619) (lf 3391851))) (node (node (node (lf 1155211) (lf 9329164384) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 1116998268757999680) (lf 3288719403) (lf 3288719403)) (node (lf 13758980293) (lf 6493992585651732906004) (lf 13758980293) (lf 13758980293)) (lf 1958065)) (node (node (lf 1812111379) (lf 864785690750451752) (lf 1812111379) (lf 1812111379)) (node (lf 1515699) (lf 1026937269984690260) (lf 1515699) (lf 1515699)) (node (lf 119311307530437) (lf 7969786161343779700768) (lf 119311307530437) (lf 119311307530437)) (lf 3293455)) (node (node (lf 1279039888305586188) (lf 136347495694376) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356162593) (lf 7969660047360073564168) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070923) (lf 7674728331454972461094) (lf 14967070923) (lf 14967070923)) (lf 3244363)) (node (node (lf 99517413499013) (lf 8043744285419708792884) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575865442498) (lf 7231790286609372577804) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 125909249589412) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 136348770959400) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 864793391492759610) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311039013063) (lf 7010483400919983849484) (lf 119311039013063) (lf 119311039013063)) (lf 135805189808295)) (node (node (lf 7527046286980775231620) (lf 8412490002516081475612) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450033) (lf 963880277863219272) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 8191183112428646236180) (lf 14027448519) (lf 14027448519)) (lf 8523800679)) (node (node (lf 117110136348821) (lf 102261024309288) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639541) (lf 1053962166686449754) (lf 8120639541) (lf 8120639541)) (node (lf 14967054551) (lf 7674593222366639472676) (lf 14967054551) (lf 14967054551)) (lf 3522857)) (node (node (lf 12819112095) (lf 8043645201829859950636) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 7969732104954111623176) (lf 14161600707) (lf 14161600707)) (node (lf 52232909938767) (lf 7674728341350577111096) (lf 52232909938767) (lf 52232909938767)) (lf 3359063))) (node (node (node (lf 9463472261) (lf 1053944576715079738) (lf 9463472261) (lf 9463472261)) (node (lf 102816082665643) (lf 102263037886522) (lf 102816082665643) (lf 102816082665643)) (node (lf 99739700883462732043010058) (lf 7674674273965792755724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1630363545429098570)) (node (node (lf 1695883) (lf 864776898818342940) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 9150611991234194735176) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 7674566195271317061658) (lf 114912858317001) (lf 114912858317001)) (lf 69826438225983)) (node (node (lf 3825475593) (lf 1026930672914726952) (lf 3825475593) (lf 3825475593)) (node (lf 1414162721943142426) (lf 128651317035104) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287348809) (lf 7231979450987862016036) (lf 53332287348809) (lf 53332287348809)) (lf 3424565)) (node (node (lf 106113677893777) (lf 1053936879261270060) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182403) (lf 7305739390291907379208) (lf 125908377182403) (lf 125908377182403)) (node (lf 6510338129) (lf 7969885260326791331908) (lf 6510338129) (lf 6510338129)) (lf 3440993))) (node (node (node (lf 4899282953) (lf 1026937269984591883) (lf 4899282953) (lf 4899282953)) (node (lf 26941055082509) (lf 918839885556187200) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 7969687075554907602964) (lf 44535388921925) (lf 44535388921925)) (lf 61030076833839)) (node (node (lf 9731940489) (lf 981870487116922908) (lf 9731940489) (lf 9731940489)) (node (lf 1387137825643986964) (lf 8634103159368411021388) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134467) (lf 7674584212968361459744) (lf 14430134467) (lf 14430134467)) (lf 3293449)) (node (node (lf 120409073868947) (lf 117654187327528) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732696719070832476190) (lf 7453115184498247565320) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 136903762043081) (lf 6789194543922755797030) (lf 136903762043081) (lf 136903762043081)) (lf 3227973)) (node (node (lf 12013854883) (lf 8043699249423435006004) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 7969903241739952013320) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15772442787) (lf 3244399))) (node (node (node (lf 1155085) (lf 128651317035019) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 1026926276613275712) (lf 3154468903) (lf 3154468903)) (node (lf 114912724033677) (lf 7305649324896429572116) (lf 114912724033677) (lf 114912724033677)) (lf 974931)) (node (node (lf 14161191059) (lf 981879282806915112) (lf 14161191059) (lf 14161191059)) (node (lf 1515687) (lf 9150611997831264501844) (lf 1515687) (lf 1515687)) (node (lf 117112149942421) (lf 7674674284960909033504) (lf 117112149942421) (lf 117112149942421)) (lf 3244315)) (node (node (lf 10537361557) (lf 125352782102568) (lf 10537361557) (lf 10537361557)) (node (lf 106115691323553) (lf 6125039683181291503624) (lf 106115691323553) (lf 106115691323553)) (node (lf 122610245066955) (lf 7969930279830390702118) (lf 122610245066955) (lf 122610245066955)) (lf 3391821)) (node (node (lf 810742502000967812) (lf 8412697181293080428596) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 40136939708425) (lf 7969660049559096819724) (lf 40136939708425) (lf 40136939708425)) (lf 13208400242012121219110) (lf 3187075))))) (node (node (node (node (node (lf 548869) (lf 837755296490422283) (lf 548869) (lf 548869)) (node (lf 1026919682631049348) (lf 1053941275965521972) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535120437257) (lf 6272586616372495335436) (lf 44535120437257) (lf 44535120437257)) (lf 16577847527)) (node (node (lf 81000834017453136398098442) (lf 864776894657396764) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449600047) (lf 1116998269160849472) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 8781388850795878055956) (lf 5436465227) (lf 5436465227)) (lf 1666396739890462770)) (node (node (lf 14161240211) (lf 94566456066088) (lf 14161240211) (lf 14161240211)) (node (lf 1466535) (lf 9150566962934502342742) (lf 1466535) (lf 1466535)) (node (lf 972894631594852500) (lf 7969876233336327274528) (lf 972894631594852500) (lf 972894631594852500)) (lf 3490077)) (node (node (lf 10537312397) (lf 7084360466799689891884) (lf 10537312397) (lf 10537312397)) (node (lf 869299194036617376) (lf 7453205256490795139080) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1794205) (lf 7231952435987167510576) (lf 1794205) (lf 1794205)) (lf 3211601))) (node (node (node (lf 1597587) (lf 954862082686615563) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 918836585008037946) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027399365) (lf 6789140486433576091660) (lf 14027399365) (lf 14027399365)) (lf 2040039)) (node (node (lf 385031) (lf 810733701276532764) (lf 385031) (lf 385031)) (node (lf 11215841098488869093392) (lf 981894676372734024) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16040714443) (lf 7674737328758622568468) (lf 16040714443) (lf 16040714443)) (lf 16577781975)) (node (node (lf 954862087049461892) (lf 963875879145439272) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953526453) (lf 1026940570264436826) (lf 12953526453) (lf 12953526453)) (node (lf 14967038163) (lf 7231889378995314442276) (lf 14967038163) (lf 14967038163)) (lf 3309867)) (node (node (lf 1564831) (lf 7822338316140471222316) (lf 1564831) (lf 1564831)) (node (lf 1613893) (lf 7305658325498614562824) (lf 1613893) (lf 1613893)) (node (lf 105785658228184424395685918) (lf 7674737348549831868472) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3391835))) (node (node (node (lf 11074117765) (lf 105561572507659) (lf 11074117765) (lf 11074117765)) (node (lf 129205167055019) (lf 7896107289032050409536) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206375243971) (lf 7969903243938975268876) (lf 129206375243971) (lf 129206375243971)) (lf 131407411962059)) (node (node (lf 1187857) (lf 900805695837372444) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 9150539935839179931724) (lf 12148170899) (lf 12148170899)) (node (lf 14027432081) (lf 6789167515727921758234) (lf 14027432081) (lf 14027432081)) (lf 991297)) (node (node (lf 1269787) (lf 981896874993221672) (lf 1269787) (lf 1269787)) (node (lf 104466155454634) (lf 1117019159881777254) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526963769429) (lf 7674728330355460833316) (lf 66526963769429) (lf 66526963769429)) (lf 3473723)) (node (node (lf 105563922088080) (lf 864790090944610356) (lf 105563922088080) (lf 105563922088080)) (node (lf 117111747289221) (lf 8781478916191355863048) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913040483) (lf 7969930297422576746566) (lf 6913040483) (lf 6913040483)) (lf 3457381))) (node (node (node (lf 13422895236) (lf 119853210615819) (lf 13422895236) (lf 13422895236)) (node (lf 95119232770189) (lf 981890278326222912) (lf 95119232770189) (lf 95119232770189)) (node (lf 12248998395249496195084) (lf 7231844334202947633172) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 110621361574202983892762670)) (node (node (lf 11879456905) (lf 1053928081825988636) (lf 11879456905) (lf 11879456905)) (node (lf 101167217918116) (lf 1117004866230616140) (lf 101167217918116) (lf 101167217918116)) (node (lf 1744981) (lf 7231871362397781671968) (lf 1744981) (lf 1744981)) (lf 3260685)) (node (node (lf 8043618172539877081226) (lf 1035947767908483112) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575583) (lf 6051198663690790535176) (lf 12953575583) (lf 12953575583)) (node (lf 136354006204616) (lf 7305739406784581795878) (lf 136354006204616) (lf 136354006204616)) (lf 3260743)) (node (node (lf 29140078370853) (lf 918833288486420532) (lf 29140078370853) (lf 29140078370853)) (node (lf 118210990497987) (lf 5903624713299868942348) (lf 118210990497987) (lf 118210990497987)) (lf 1603336999258325028) (lf 3482023)))) (node (node (node (node (lf 286739) (lf 981870486713761803) (lf 286739) (lf 286739)) (node (lf 10847144907794660253702) (lf 9150611980239078457396) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12101460469257547055112) (lf 7305604284502109274124) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16577781927)) (node (node (lf 95118293049477) (lf 981870486713860124) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040468655) (lf 9150503904843137646664) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 7231889370199221420052) (lf 5302214727) (lf 5302214727)) (lf 1859795)) (node (node (lf 5704687637) (lf 981883680853491752) (lf 5704687637) (lf 5704687637)) (node (lf 1107989974287270054) (lf 1117010363385905238) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 65427317907527) (lf 7674755349754201849888) (lf 65427317907527) (lf 65427317907527)) (lf 3326241)) (node (node (lf 4228128799) (lf 810742497369554988) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 6125057697579801018376) (lf 5033730115) (lf 5033730115)) (node (lf 119860996178076) (lf 7674737344151785357360) (lf 119860996178076) (lf 119860996178076)) (lf 3342673))) (node (node (node (lf 872488965) (lf 1026919677798285323) (lf 872488965) (lf 872488965)) (node (lf 10920724715757726105608) (lf 8043744288718243676218) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14564335817) (lf 7969741114352389636108) (lf 14564335817) (lf 14564335817)) (lf 1876169)) (node (node (lf 81605370723245044590002182) (lf 810733703289798684) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 1026930672914923592) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125297862) (lf 8191327227616722354196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1693419988264353848)) (node (node (lf 1761439) (lf 1053947873035026472) (lf 1761439) (lf 1761439)) (node (lf 136352328261812) (lf 1117012562812010586) (lf 136352328261812) (lf 136352328261812)) (node (lf 16577716439) (lf 7969786163542802956324) (lf 16577716439) (lf 16577716439)) (lf 3522861)) (node (node (lf 4362346525) (lf 981879285223211052) (lf 4362346525) (lf 4362346525)) (node (lf 55531042086981) (lf 7231889363602151653384) (lf 55531042086981) (lf 55531042086981)) (node (lf 1004422578034032798) (lf 7674755362948341383224) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3539291))) (node (node (node (lf 13221798021) (lf 109957605818375) (lf 13221798021) (lf 13221798021)) (node (lf 8633913991695816810634) (lf 8633977051981774651456) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314768067) (lf 6051225691885624573972) (lf 129207314768067) (lf 129207314768067)) (lf 130857656139978)) (node (node (lf 5435957261) (lf 954848889352650780) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 8486484170782192386124) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 7969822186842263846938) (lf 6107603027) (lf 6107603027)) (lf 3227907)) (node (node (lf 85231410240267290920763402) (lf 112158642372648) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855786745484361882) (lf 5903588682303826657288) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120901717) (lf 8191246171619522560036) (lf 8120901717) (lf 8120901717)) (lf 3211583)) (node (node (lf 2885984291) (lf 7822320306140008218676) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 7674728314962298044424) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15772459235) (lf 3408231))) (node (node (node (lf 221195) (lf 136347495694347) (lf 221195) (lf 221195)) (node (lf 95119165653132) (lf 1026926274868412480) (lf 95119165653132) (lf 95119165653132)) (node (lf 114912724082885) (lf 8191075026037589147668) (lf 114912724082885) (lf 114912724082885)) (lf 16040911023)) (node (node (lf 14027202705) (lf 1035913684658733084) (lf 14027202705) (lf 14027202705)) (node (lf 101167217803412) (lf 8412697198885266473044) (lf 101167217803412) (lf 101167217803412)) (node (lf 1531270608053633044) (lf 7969741125347505913888) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211535)) (node (node (lf 15944730714125) (lf 125351037239336) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 6789068426640514777096) (lf 1581121) (lf 1581121)) (node (lf 1558297154224275482) (lf 8191183122324250886182) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490121)) (node (node (lf 99517413499043) (lf 8634031088580233429044) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035941177416278210) (lf 6493920523659648335884) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 15369789605) (lf 3506547)))) (node (node (node (node (lf 1138821) (lf 125353654517800) (lf 1138821) (lf 1138821)) (node (lf 126455515504802) (lf 1053941277307781172) (lf 126455515504802) (lf 126455515504802)) (node (lf 119310502125765) (lf 6051252709085342334988) (lf 119310502125765) (lf 119310502125765)) (lf 127008828350631)) (node (node (lf 7526974222789667537028) (lf 85770363011100) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 9150539933640156676168) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 7305739396888977145876) (lf 7449731143) (lf 7449731143)) (lf 8523817079)) (node (node (lf 117110136283283) (lf 98964502642728) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524816023605) (lf 1053959969005453398) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311441748167) (lf 6494001601647080685604) (lf 119311441748167) (lf 119311441748167)) (lf 3309863)) (node (node (lf 6375858207) (lf 837764095133827116) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 7231862342004387381256) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701911) (lf 7969849224932702535736) (lf 69825498701911) (lf 69825498701911)) (lf 3473749))) (node (node (node (lf 2483134469) (lf 918836587893719098) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 1026922976333529146) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7969930299079227113608) (lf 7231952416195958210572) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1925227)) (node (node (lf 1695889) (lf 864776896805077020) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 109959619280968) (lf 11879686289) (lf 11879686289)) (node (lf 12396576851988690042896) (lf 7010483408616565243930) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 136905708208312)) (node (node (lf 5972959253) (lf 954873077803057192) (lf 5972959253) (lf 5972959253)) (node (lf 34638576050203) (lf 1117019159478976608) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348821) (lf 7674674287159932289060) (lf 53332287348821) (lf 53332287348821)) (lf 3309873)) (node (node (lf 6510092321) (lf 9150611975841031946284) (lf 6510092321) (lf 6510092321)) (node (lf 112713432342723) (lf 7231916385199915925512) (lf 112713432342723) (lf 112713432342723)) (node (lf 1004422578034032798) (lf 7969885257028256448574) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3318163))) (node (node (node (lf 581639) (lf 963886874261880843) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 918839883542921280) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058123378647646346) (lf 7231817312605183361044) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1071985919098699946)) (node (node (lf 3288604689) (lf 8043744272225569259548) (lf 3288604689) (lf 3288604689)) (node (lf 1387139475112869924) (lf 1026932871938179148) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14295916739) (lf 7010501426313609642016) (lf 14295916739) (lf 14295916739)) (lf 3178761)) (node (node (lf 102815008792731) (lf 1117009263874179112) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732417495893935505438) (lf 6789032397843495747592) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8120901705) (lf 8191327236412815376420) (lf 8120901705) (lf 8120901705)) (lf 3547567)) (node (node (lf 12013838499) (lf 8633977045384704884788) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 7969885227341442498568) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 15504007363) (lf 3441003))) (node (node (node (lf 1269899) (lf 1117018061242564708) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 105561572769856) (lf 3288719399) (lf 3288719399)) (node (lf 112713566560397) (lf 6789140490831622602772) (lf 112713566560397) (lf 112713566560397)) (lf 1712305)) (node (node (lf 1220755) (lf 900814488306286632) (lf 1220755) (lf 1220755)) (node (lf 12819308711) (lf 1035944469373648980) (lf 12819308711) (lf 12819308711)) (node (lf 119311307530389) (lf 7231952427191074488352) (lf 119311307530389) (lf 119311307530389)) (lf 3326223)) (node (node (lf 88521223397525) (lf 8456503336) (lf 88521223397525) (lf 88521223397525)) (node (lf 35737953509409) (lf 5903651732698609958920) (lf 35737953509409) (lf 35737953509409)) (node (lf 14967070875) (lf 7969876236634862157862) (lf 14967070875) (lf 14967070875)) (lf 3260747)) (node (node (lf 125906229502117) (lf 963869282746941492) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 7305577262904345001996) (lf 1646665) (lf 1646665)) (lf 1892455) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 9329164328) (lf 1204363) (lf 1204363)) (node (lf 31339370061863) (lf 7896107285733515526202) (lf 31339370061863) (lf 31339370061863)) (node (lf 14027399367) (lf 7231844329804901122060) (lf 14027399367) (lf 14027399367)) (lf 9076870067985174806694)) (node (node (lf 253969) (lf 7084360458003596869660) (lf 253969) (lf 253969)) (node (lf 26941189365801) (lf 8412679177889687191624) (lf 26941189365801) (lf 26941189365801)) (node (lf 14966989007) (lf 7305793440084505690132) (lf 14966989007) (lf 14966989007)) (lf 7986798679)) (node (node (lf 117110136283269) (lf 1053944574500093992) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543145) (lf 1117012562409160794) (lf 4362543145) (lf 4362543145)) (node (lf 135804250415303) (lf 7969741127546529169444) (lf 135804250415303) (lf 135804250415303)) (lf 3162411)) (node (node (lf 14966595743) (lf 864785692898099244) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 8191093033839028895752) (lf 15235342531) (lf 15235342531)) (node (lf 69825364451415) (lf 7969876246530466807864) (lf 69825364451415) (lf 69825364451415)) (lf 3408215))) (node (node (node (lf 10000343173) (lf 102263037575179) (lf 10000343173) (lf 10000343173)) (node (lf 129204361732267) (lf 1026922978078392378) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291179273090748661770) (lf 7969822179145682452492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1630363545429098538)) (node (node (lf 1433759) (lf 7822320292945868685340) (lf 1433759) (lf 1433759)) (node (lf 3959857203) (lf 1026930674659786824) (lf 3959857203) (lf 3959857203)) (node (lf 14027448525) (lf 7969714100451206758426) (lf 14027448525) (lf 14027448525)) (lf 1040505)) (node (node (lf 5972959241) (lf 1053952271081603112) (lf 5972959241) (lf 5972959241)) (node (lf 105015911276715) (lf 136347898544224) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288983) (lf 7969849213937586257956) (lf 6510288983) (lf 6510288983)) (lf 3473717)) (node (node (lf 864779649745649808) (lf 1116987274044571692) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 112713432342661) (lf 7453313342881852227592) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332689952801) (lf 8191246189211708604484) (lf 53332689952801) (lf 53332689952801)) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 116556688949259) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1351106279510458404) (lf 954868680561950784) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388921869) (lf 6051252713483388846100) (lf 44535388921869) (lf 44535388921869)) (lf 69826438291503)) (node (node (lf 10805715085) (lf 8412697168098940895260) (lf 10805715085) (lf 10805715085)) (node (lf 1387139475112755220) (lf 9150611993433217990732) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14430134419) (lf 7969732118148251156512) (lf 14430134419) (lf 14430134419)) (lf 3326217)) (node (node (lf 6862900449933387776138) (lf 1117010363385823272) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575611) (lf 7674476113383164837896) (lf 12953575611) (lf 12953575611)) (node (lf 136903762026697) (lf 7231916401692590342182) (lf 136903762026697) (lf 136903762026697)) (lf 3342661)) (node (node (lf 15235080355) (lf 918833286473154612) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 7969930263337716285448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8634112179769926238370) (lf 3260783))) (node (node (node (lf 42334217805837) (lf 136347898544139) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243499) (lf 8634112159970596012096) (lf 4228243499) (lf 4228243499)) (node (lf 14027432077) (lf 7453223277486374420500) (lf 14027432077) (lf 14027432077)) (lf 974899)) (node (node (lf 1269907) (lf 94564442800168) (lf 1269907) (lf 1269907)) (node (lf 16577405095) (lf 9150621005030519259220) (lf 16577405095) (lf 16577405095)) (node (lf 14564368581) (lf 7969822190140798730272) (lf 14564368581) (lf 14564368581)) (lf 3277083)) (node (node (lf 10537361549) (lf 1117019159478976552) (lf 10537361549) (lf 10537361549)) (node (lf 106115288670369) (lf 6789122469836043321352) (lf 106115288670369) (lf 106115288670369)) (node (lf 122610245001371) (lf 8191327237512327004198) (lf 122610245001371) (lf 122610245001371)) (lf 3440973)) (node (node (lf 1026919682631049378) (lf 8486484157588052852788) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933703852103) (lf 8191020978444014092300) (lf 48933703852103) (lf 48933703852103)) (lf 13208400238163494748198) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p28628 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4128409780ea025a04dc0750135041e03b810682c301dc0b0415f80ee057a0b2c07702c937b61cd8dec9e1f01046f04de381d2378a031c04300c539ee14d8e7a8e3f1c7c11c4f0d8bb600aa396c7e70e593c2e1108eb89d6709e406b837505491bfe0388193066e1bfc0a7459d8b3e1674759835c8dff1bfc11d4e938306070a37fce930dfd1d4e3db87528ef31d543bc4f0980da033412e803701013c1e14c8eea9e0b066c0624f0396421b0c5334f0183a60802390c72104753bfe14a86709dfb010403246f38d8222f2057c6f3015d395601e8e549bcb01046f24e0f8082383a77dc0ef093a031277cc0ef093e031277bc0e71deb006c0304ef38e220212778c42300c93bbe09880191bc901ae021806a9ddb100425b4eeb8c16085a72fc7610dad1bb60578e5f0dd93ba602980730da63b2a6ffc0531bfd3b9e28485b69d8f107c76347eb8fd61f3a772c7850b7a12ea771c3911d813b861bf81c69cd339a40574e4f84fa393a76fc0ef1db53b763b187738ffe1dca76dc0790512031222ac07b08a93b6602980af0dda1ff436b805f000a081a76bc2b701893b5607581c08b531af42d4445980f61162769c28b01893b4620384b49d9f00bc04246658f6e1f8c3324dff844237fa765c48700a60e447654ecd80a63b2e20083de9bff37fc72746f18de202ba764c7110101394e72980ae8de31bc436d805e9d8f18441f946f78dee02ba762c6bd06b93b0e28185669d8318e42214ddd8b7e3772368c0530da13afe37680ae9d7b09541534207840e0832759ceb3015d37fe6ff82aa8fd720043f586869d770ad41c24eb986ea0aaa75bc5bf097539a6734820e9d6b1af41ad4eb38de61d463f087509d63095415d47278f6e1c9a730c0791cc13abe0c78ea18b7e3a82756c1a90a3a04c2380c19300de1c023aec7f10eb93aae1018ea983aa09b2753c429079d1dae3aa876a8e030d5c0a787530f6e1c0271bce371d151c4638880ae9d4b011c1338ea383aa07f2377c6ef015d396e19b80af1cb6053a750c48b1bbb02bc25d8ddd0dd90bde17b83849d3f1b6c3724237866e08da74ec6c5156d3a6e26885930add3a662c98b349d2f0a341b64e9580e208da749c7e10e4927be3c787550dd5234639387b70dd1025603a80e104d20252455c8d113de043445548d18216043c4684e899d122d22748c0b31cdd3a3e3608a068f4f20043d34e8d8d922cf23fac7f70fe91bd637a80ae8f2720043c94dfd857e0b6219dc2bf06751c7e38f8dfd05493a2e15f82d69d131b1459e4e878d8e2d22724c38901be392273dc4a101891b5606e86d49cb3052c15f8e7a8e4302bc72c87209d0b1ff438f4e0d80823832741c0e91d0310cc0344e7f83a217e410847158fe21c5236dc7f10db539f61b782aa9cf70b5c716833a8e8b200c3a24e7981da071a541ca830d7e2a12371c7ff0dc539de72582a68fd3179434387e90f81025602380949ce31ffc3904e699cd21c52733c0551ce11c5e0c6816d015e020c388c6ed0ffa1b8236ac075007a0252369c76b015e1b5437b46cd8e221c5c36686d30dae1da473347658de202ba368c0af0dda1bc436686d10dae1d94733ce6700bd39d63f887649ce71c5c3db87689ce307441064de38082378a737c03f00c139b603d8e6b89360312734c7f10de11cde36987369ccf001c1ef4e4980ea06047244e658fc21bfa4bcc1ed12f1398e3fe87108df71ffc37d4e6183aa094a72fc6cd0f0a12da3b0c7fd0ec139760578e5b8df639663ff86ee9ca7394c37a416380ee058a72bc0b30575395606e80608fd3200c3f44deb80f637aa729c20b1ca31b4c38b47d590021f52103c717015e1b4c37a41ff83fe006c103442b8856019a0b3c07702cd393e0e8820a82cf03fc0b34e4d854a392e05787310ffa1bb2724c0450129391e48286bf120d391614b8e4383a6085a720c01d005207f271fc07702cd38b671687449c7b156c35b4e3b83ba077c34a4e39829605ca71bc7f30e77200439d45118d3e0f6c2884e3585820ba2719c6a506561ada718cdef005538be02382009c5b200c39c4e2b899e13b23f6c7ed0d0d38a626386788e0b1c143cac7f70f29389e3c887a590061e923cec8030f39389670f86948e7b1c143fb873c9c470e14710c2b90562031270fc025004e177a70ec1e3052a093270dc29304953866148824c8d970ec400a87590ffa1b2a70bc539099a13aa70ac019004e0f3a709c1d703aa0d32708c349069a01e40ea82930499383e07380609c1b10d40334e0b838607040ce83809c130b8c07d81209bb70e6c6ed4e0780f6128c1cd84589c0b03dc0904e03824200941014e01854e37fe3888dfd8ffa1cc26fdc0b3016e16ca3a6c7fd0e9937e605b80c1038137de1f78df58c06183434a4df385860b9a6f8c0bd005537be0eb81d90d2937b625183ec9bd7129422c4de9895a03122d7c19f0b5d379e0cd81c09bcb0394030406381ca10ac03147b18ffa1ec20e4c0f70245070e0e480b30385378e21980649bc3039c0324ddf885a01926eec7fd0f09376e03d84a308a1374e03d83951ba5376624e84150b630e4c1f745ad8b6203042d64dd7833e375624f85b29ba711bc24d84509ba307ec0f9802a9b9f076c12547c390021f0a26cc43b0ae5041e083816089af135c26c802a9b9b164c268856c881b14f425983db0819) (ReplayFast.packedGroup 6 0x3072605cc0b196d40ae2ca856e98ab1a8c35b4c1382e205ac6094c0b98aa05c4605502982d605b45f94c2582de3092369c6d307b9409e14881db042d25561458e42928b012404c493792aa25141d58936a04b07840f18694a04701c413a86f49eaf0e4c7ab502181d60dfc15d501f89260e442fc83e4a03b17e41f1501b88a6161422c501980e612443b850178506065c3b250158b72169a809c1a30686057a808c0eb201f0674062500d81d6067c062500b9b3e101c6d8500989560fca803c2890c9e0932802c28904c6400e0ea824aa00317242f44fff809e3cda7fecfed018a01dc1a64ffb88be11745fa4ff981da037c5fd4e5f8912100472f83e29fef00bc22f80829feb15ac21e4ff38096049a7f8c6e101011b9e73286e701053a1624986390502033c22f80830dc23a143ab843f088200240098f99029a08ea7f7c6390cc53fb603c829301893fae3288e069fd3013c0154fe78bae3f9635486949fc70acc046826c9fc309d40e7825704713f7e06180b7042e006c0324fdd8a363f6e25483f290f7128c43d4fd98686386a7ebc6a506521ada7eac0e101313f4e0c183829fa306141364fcf86be0b241a34fcd8b8e179229bc4cd0a6e13b27e5c7b90f811fa62e387e8825703e40af412582560064092487b87360fba435c87b0d8221aa1ebc7bf0fad0f361e6801d07ad3f2607180989f8f012423b8395079d3f163a182d69f871a442fa4fc185860d327dfc7930f86178c34084ea9f7b134c2834fbb85820baa7dcce2d1bf93ede122834c9f6b173c32745718b2a15c27d9c06f00e63e6c26787a90f2a13b27d8c29306d93ebe36787869f5b174c2e8802a9daf0abc76b4fab848a19427d4c7810f553e9e15a86789f4b0afc19e4fa383aa09327d0c07300e23e727cfc7f50fad3e762e486429f37133c2b9400b80aa1da473a8e510eca002c1064f9980e6124c3b84f9780ea037c0624f95803207f220bc393082e0fb23f5c7eb0bf93e4e024809686bb0cdc1ae4f9185ca012c1014f8f8dc61d8a7c6c3df1cbf397c02f4f8b82e202027c4c27906ea0d5a7c3c5d50c9d3e1613c83751f071bd43a983569f030334230803901093dfe01e80969efb068407f815e9ef7013c10081ff005204741ea4f7981ce377e0218dde9eef17cc2c183d49eeb03e40cc817702bd3dce0ff8201058a0ba27b8c0cf0072118c0424f6f808210d40324f6d81ce3a027b4c06f00aa0a0c0c98e529e1b066c7b44431886201a230cc5dd1e19184e30986190d293dae2ef86949ed30df40e34f67873e0e7434a4f658ed60f7272dc07104fe396a390c07104fe0cdc3904f63893a0fba7b0c41d07e53d7e14680eb06fa0aea7aec19b038d3d6e16082e69eb312a41fa4f5788320fba7aac48b0ee13d4e0d380c49ea300940904f4f803201827a6cf4906d93d2e06184ca9e5301147944f4985920d327a3c363018937a60d58de89e8b170425a4f43871a0f727a0c66b01893cfe28481309e7b399c38c8f3b8eaa198273dc1a71cf53ce6098802707d93cde77683d29e6b0c2c18286949bd30a6c6f44f338b9e195219cc2bf06713cc623180829e5f00a41014f2d893a0fb2170c2e104053cae24e84ca9e53038c0c3847f012d3c9e01483d09e3f1dc437b86d70ed63c7a792c5ef04013c8e35a85890acd3c866f782009e3f017c00383dc9e3b1ecc3314f1b87260fd20a7c331029d3c6636d805e8b6312ac2d84f17872610641e94f158f0a12d2789c7a30d0d3bf6071847d01311c7e0388257039e1c7a75cceb90db93bce07681c09ddb0e641cb86949dd306543b84ee38b16049a768c4231df93b3e73f81309d9b03b42654ec18a4210841f94ebf8082018275cc737054d3ade093858b024139fe355830e9cd3083c705ce7307bd1c7e13a871e9c0701b4779420780aa081a6ffc0551cd11c5e06587169007036c7764801891e3ba23ffc2771bfd1b3602b86cc8dff09fc37f423780e208da3fec0d51da11fde2458eb68fe309e475c47ef80e63b023f6c0731dc516a624c85a88fcf015c73f47e58b1a382a3f1c04b1c051f862448ecc8fb301b4767405f80a6017a0a7c06f029d082e02a820a810b01b4042423980e208e20a8c06f02a10556037815487c3015c1f043df80ae0f7a040c06d010110fe039843e87bb015c1ee43e580ae0f921f1c05707c5054e037815284230154108420d80aa0832107c055041d10f6039843c888301cc220408380da020a043c06d010d08ee038823a888701cc22147d18fee1fb23e2c7f70fa11e863fb87a08f7f1fdc3e2477d90021df2395c8010e5500563f880148ee31ff475f47578ffa1dc23a5c7570e951d0e3ab87428e5f1d5c397471d8eae1c72384c7570e111eb63df87ac8f471efc3d147998f7e1e623c1c7bf0f051dbe3df876e8e0f1efc38347d38fce1f623c0c7e70f011f1e3f387c68f9b200c3e947b990061f323aac7550fc91ede3aa87b88f1f1d543c7475f8eaa1d7a3d9c7b70fc51d6e3f087b28e1b1f8438646cf8ffe1d6a343c7ef0d0d005636780149e230cdc0c9827f06ad393e02a8e4e9d8f12747634e3d8d4638f270ec0791c39386603c8e189c3701e470d4e0980963822228c07b08a1027603a809c813301d404c445380f6114a22bc07b08ad094e03c8252849701e4125424d80f20932127c079049d373e03c8dce84a3)) (q (ReplayFast.packedGroup 6 0x12fc8b8c4a70cf145be1598270a2db45b436186c9166945b653e86c114dd287650e86c1143538b67d28e2d1d150f5e1eb8642a2d7075476b8270a2c7458c3224a6194c245a636186c915f5298652f86c114c119162e5865b0c89459e53286c114c545660ea85f49d1b456450586c3138d385e1d68e16950b2a143618e8c950b29cc3608a84a2cb07e42fa51638fa21f5a8b0c1990189457e59a86bf1665457651e86bf1475456e1eb85e4a2b31b2436089caa2af076c1488252a2ab03e409451538cf20a543108670a2a30754101514f95f21afc57d514d8d7e23aa8a5ca0922931afc5054caf98da32b42df8caea28f15142a389d8a10f035484350a38062428a7bbc04f1eed396e0c98e5a8e43064c39050f381ae43ca8a2c0e500d1427e1c7909ea12301b4848506b875641aa155c0db0555405e02a9016a02b122c80a4e5f81aa397a1aec27f06b9200e24688029003035440047ff81a61ffa882c19922093c360758f0ca1d300dc87450b9844642e2847c195211d407624b901c9e63033c7985011851a404288ac19f0b693e2e01a8f8a846f09fc11b47f781b21fda3f8c0d70fe11fbe24987ee8fdb123c3f645a9832e16a23f3c2810fcd441e0279114913b121c88341a5834a22728a1c1a521ed43be01a90eea283066c09850ad81fe42b289fc0e71de11f6606487d88d9f18143674e1d8c9238726e7c2911b9d44f62fc90b2a27701bc0388fa4a27302d405b824d0052114a89bc295018944d61a18384a26707b4130513185920c3a38dc1e9045e3f343e1871aa25f009400c8202a25b1dc400683dca2570dfc881512985860d22893c0e3013542ce7c690b2a24b073410d820aa24712b4890c1ab0b6542260e89088997f012c0944c25875e400260acc15184a32fa88fc6ab223b1aa41f8511b869a098c7084935875e0eb449a5119839a0a0c1054f7f81ba3dfa88bc03f0391445613191138be644460ea8200a21f01744c2510d819e1234701510b8bb200aa884c3931e59441e1c7845d0879435e304909a9c33076c70c50b7850637fa454c0e5216d227625290d69127224c454889903d62272454c1e703d222a2449c883112607b4442510582f20702881c0eb038d440600e908d05823ada7d7c24504d51b3e344868f1c760a2c10b453b880a118c01c80cf09120e3429d90a90ec639d436787890762152425a453b880a118c01c80cf0a7614fc1d88faf096943fe29d853f0a862be287ec0e7216d43ee0348067016e00741f650a58bf24292879c17121e543e626784eaa16b073485a50f78afe058287ac2fb05e21a52811c1fd0be93a5674a8727204530560b8816b182943ce12e8080a1e31b8c04050ef82e2032c04150ed8aea16ca791cf23099543ae5c18b8907f22e12874c25d0109439e2f982eca1cb073410550e38f361d0c16f50e1a1c22ef42048d98a1c3100c1fd8bba998b07441034c2f998a05b461750df83da437616f90dba09217aa733c27d1ccd42d610c90b496bf2f6c2308b5ea1b333f42008cf89a07340c2008d048dff074437f50d78afe16ca38bc06f0e2d32ee39d82de98430ff46ce4c0f981e32ec0b78c20981f05c40b58c0ea1ab060c0e050d3872210f2868c1eb1d152d8e5a68b65169605b45b14b4d969a2d3c0b78b76969b05c40b58b4ca19f07b42f550cda18e2ef27c6c013000a3e32865c5c70bc5432615a8388a18f10042038d98993f10042038c9ea18b0c6464e50c39f1e020a860c58907a142fe10c821d17713f167e28fcca17b098c15d503b821e37f43a08799207542ee8198dfca173088410e8d2a9e271a7c7898510a16f10d40344f89831e3e2285ac277040d42ce366820ca163094c857c2c9069142b60d090ab8a4204c2854c38d07f60f72853c1cd214b0a1410650a3819212442b5838f08c210f43ba87790db61d74375805f076607a40425087896a3c6678c8788807b00f4843442b808610aa850c01d004600a426b8506a13f121c22e843d07621d743ba509d9be20fba84dc4ab07dd426606080b7038d425e05b80b50ce1425623b9093872a1142848c27b019a1d92847c56b02a93b160cb82871d89423626e908b87461a52844c27d042104ae0bd812aa10f03740324f3b84723cec3945047a08e1982842c4a70c8e0e8c22947fb8e861fec35750838262007c0625081842e0084062507f89a641f63558694a0f700fc0335079875a13c43cb879b0f8e1d0c2f4868305b541de1d690758b92178a839c67d0cfe40da838c3ab0bc541be0ce8feca0db0eb47df506b8b8e178c23290698f061f22833c6ab0a654196163811705d9418e049826ca0c3012404e4dad9b462f1c1fe8daca0bf2e8c6b283fd1acd41762e485e51f8b3f143e5505b80ea01e40fb826ea0b307a42f550578cee0e2282ac55d18a9414e25983a91b8941463198560a09f1a1c826c79909d5314e6318c5302da2fc2825c5e520931f1c39f50478f661bd2822cc5f02da2fa2821c6bf103d41060f48cb690b71b1442d503f887615b2715c5491c5540f620f83eea077133429d84eca073133c2a4810f206f13b481ac2d920671d0c3cd4ee380ea007c00b80771dc60622818c07500f209ba817c8710d822202300c6010d2940b63e385e2a05307a47e64cb78b921792632c07500f20ad41364c1d80420802605c07500ee302c8148c6502de) (ReplayFast.packedGroup 6 0x1cb435f917a8e5b0b7474445bb85ba2a121ebd13902d2384c22b84550936129c7d383a307420b748d58a8285bb44e421c91ef022229741eb85bb204611648b886210c5a0a7431791b305ba1b0459b8b1f156a172c32d869d2382133c3e242dd965e2cfc4c28ac5099e079c2a284ed0f2e1e443cd872d0f4a1d0c12f8f9b05ba08cc8f545bb87ae24c452e91ef0b7610e470c86c123662ccc0f691b1075a2ad42e48629166e47642f245bba2720f5c4988a5d23de38640888439165e46cc5998b3f03da17242f284cf0f821f243d287990ada16ec276493187ae44e4498902323721162498c3d723de044449886c30d8245b4320899f0b9207b48e986a523a924c68f683d723de44e42388169237211640148027003a0814094811122da24c40f68c85190216f48e88a769263268c36489b48f5b02dc06182ba87af29748f78169227210e4709845508ae030424d84a722e2009c1d083a3072a3e9c8d1823304c617d474386c31262462c8c291890c660af419f87ad07ae291c52684cd22c51eb653487ad14f124c652d893118fa29ea743c45707460e848d58a5b130a2d0c63ec3af03d646c252ed1ef022244e435686bf0d8a297432089b51642133c63e862f12ee2adc0f3831b0a96438a63ec6c50d7e26d421c8b350b9207b48ad8b35136a07b48d883ad156e04440b48e070c523f3c8c8902716723a1c8aa81ff18e2321c2fc8c7c94bb05a489c84391c26115422b80c10936129c8b8802707460e547d391a30466098c2fa8a5ca3df05a48a491ed1c2647bc74651f1821a13b28f7ce19234d47b60b491390b1d47ae0a382bd069947a61198f9ca3cf153483c5035a06a13c28f2d0b517d546c608891b12001478e1198fcea3c3043c8d6d1ad0f91241e0f589069c330b247e7835f0d4a0cac70c830ea3bf1a94195830e8bc70ebc2f151398b0a44e28eed04905bd1bce37988b6a38b1b0c8e251db8b92189c2f288e523b31f043e691c0a3af386489851d585be0b7418886850d6e14d4276918f0bc9474e2e4904aa3a307b44bb831305be1cfc3e3900120520eb459c8629156d473e1898984a2b719648ad863ca39b096c7ce51c38b92470a83ac7c720e9472e8349074a39318b48a751c7808e0272479d14d11e5471636488eaa1170e8484551b3937e1b044d95139a27246ca47fc1eb11fd470e3e385e49573189c3198ab8a04700a400e9022a373030c05b91b8a383172c32d863ca2931b148a448e78d82239a8dfc8ed0d82238a8a6c6c5229944e689c857b232146f656c86c115cd2cce5a186c116653a3e7478a16a37728443608a02a3230b241af8348a273464432091392376114c014824d05120a5433c8633099546ee06191b9857645c2811c3a3072a408a8dbc5f50c5e0f3a8dac047012d46468c891b38af63d228d8c7c90f961d0c3cc82dd0d0a13ba8d7c0e3012d46b63cc84f0a29f453c8d4c6c10d8a2c0a8c8d1910af218b43138241235246ae164918aa3530e8c2ef4a7d94fa2d248bdc6c1167529f636286bf1679296e52d86c315cd297635f86c714ba45ec53e5191a3221902479c8f30d8223a28d3ca190d8228228c8c241047a15ec8c85171893645c28d2c1eb1f9941ae259906aa2f70ebc8bd51738736128c2294e138a7245cc70991a18c5a1902709c5390b0a468423c826f225e384a8d0d17308f21904137862d2341384e8d180c103461164709919aa34705847a451a1868e0d2c1678e87040545fe164917586d60d1a8b9c2b508f209b229cc5850a71211e36486c1108d45ae0d888b8960b165c5824e87803200740b080c108b129ae3eb87bf20e914e62c685388fb71f4436186bf14d51f4653686c7165d14e629c87db0fa229843e88641046610e431987d1124b45b47468a850b923e741eb87d70f7e17940f5893b0d9224923e8c7d122a601ec15a8fa722e611cc22c916b233609c229cc53922ea298229cc23322ea14e47464a8395061b0c74345399c0e2a1429c86418c82389e36286c70d7e29da320c6410d861b2459f4641950e1b0453a4539887211c423a86411c4e1b0c3648b21162223ac26781110c4e2ce42e586430fae1e5427685390c662ada713d167099a389c53b8a670b3e15b43d587d30c4e19145384e278d8222f453681111c4d190609281c322fe14d42ae86410d861b240878ab711d606bc6338c6907f231aa320c1c3234229dc533810f099e13b43cb87910fa61e9432086b90ad945fe097917ea3431b0445e810f036231bc2de8c6a8fa302fc06087d0a33f0a4c0d1836ca33b009c00e8126a33700741015199804a38fa262c4c50189465e26e802aa32b1a8c29951638b961a748b1518f8f321f228a9c4a7052a1f423edc7db01860a2423891528fb7094c0f181d508ea17d23e8c253005211623d6c4cf0b961a7432287d70fb61f443d682bd231e3e6a8c9c1a101fe058216cc7f30e761e4c16c868509d9389e6e68e270a6d46461af90b0a31f051c1a450e3a1c613b23e2c7d70f2a1f1427784ed07f617ea8c6c6b516fd462e3528694a3131a841648694a30f018421b51858d460b24846518380560b448c0c4df0d2945fe35186b70a661a4c08382f906910f5e2e483d720ed45f62678f9b1c4e13aa8bdc5c907ae178a8bcc0db0dd945de8058bc2a2eb0ad48b98459003a11e41388471056a09048a98202a2e7))) (q (q (ReplayFast.packedGroup 6 0x3562717c39307e138ae3f986ae8a730ebc29c4e11821e41e2547d03321f111961d591cb08c912e64f784b88f2b1dcc3c34539875a2a3a26cc3ab20b10f5e1eb84d90f2a14e48af4d4583aa38ba1ebc2c907ad1c0607a8700984b38841c44a89863225d24cec6a70d2a175e2eb910a87af0f5c35f899c948b2cc4015499d8b160f5c3ca8afb0b1a161c2a78a4487af162c1eb47d7a39e2a1a3cac58b0d8a0f5e29c84d9166614e44ce89b307ae28240f68b3b0fae1e542c39191028e30924cec53923661e543eb83d70a721f1453e81ed0b0e31f48c881470b1a46f4544902a8f2b14e432043d78a721f5c53e91b30b9226742c68ad9075e161c8e6843b0f2a051c1eb917a933b0b0c29c8a7d0fae1b042c38b2f0b1a26745734c258b1a2b648bd8a89a3a6309226ec4dd1fcd1f5e29c914e8f7f27bc25a43d78f521eac3df83d68f2b0b0c8718b3b069a384411982ed0c8604243eb879521392a168c790f894e71d5c3704a6b94d618fa52bc2751d2915b6267856c94ab40cc277456f8ade1ce2522ce2b1679241e0f689068edb157c55645399c32136429c916c8adb043c2a690368a73136429c858d0eda161c7818e8d0c6623fc2c591c1150a29841e684cf075e10ec80087c10f4a15b42c88205075e10ec0ff8d44941b0ebc506476d8b1a14e4161876d0d86161c2c58b3d14c238ac319854d156d28361d68a888edb0b0c2c6853914e6295c2c3858b14ce297c8ea854d0c66292a29cc58b0a7117a67d484648a73161c530858d0d9214e4319876c8a731b242e486330a9217a426785388bd317a452a45398d92283429c8a44a387017411850cf815e1d6c2d14fbf821e479a715cb2115b6475457d48fd83d623f252cc76f0f91241e4838994940f38ac8e187968bd317a4524499d8a92475231fc5c90c7d24be0f690cf04c21cbc3e544c5894e422c22c44bd897a13123b6ca070a92293c52c892f096601747df876d082517a625983ab133a24a42a985e900ba1f243b78412a3ab10ec1d790f922fa1e5c0a387d323d20d32506c545141926764ce81e91251474e3d287c0924b463c2f544d98b16163431684d90c820b0c492817d23a30c9c17451cd96421afc63e51c194ae1b0c56d51bf808a049a8dcc0b70b6946c62a98a96a34f030426549258c5e24928d1c4dd1ba1465626e86948adf1e942b744d98b0e13628c5c4a508a524961a683490526249226cc62f09b146260ea8e86a2b7055c8ad51858c422ce28adc1791c454556267843b0a8a0ea425984eb08ca1e043cb44d98f8a16348aa858b22b6190453e8c7d237a4644267814709b22a643d48a5b8f2a296a8bdcad921c62c7c26c8b3aa05740ac7cd8ae708762d228add1a915f145562c686412322051c8aa86bf14fa1b14590914715b6153c21d917c924b24941269159803600a41e751558b16453a7f2c5cd1fc940ae267902aa28f2b6c1d48ab6953315242a68ab48aa32bec2a88a98a273155457d50e3963e133c57c509d89de2be283ad07513b228242a289f0a0eb41d48a38551139d41d64e9854b13d527d64fa8a010b2627e24fac5970b2a27d2190c9cb0642245a829c349069601e4744504d80ee01e41a54f4d8a86155c54e4e89859e0b440154e8785120932709c3a5005537161ca84529b7f06f41c24c818ba6173484e4b1d9bde07f2568cfcf06be475a541c4d3190105ce0d88172840b2c741028ad10b122a0a582c595160923fe0f688fe9903156c8ca4c7d963e1b045974bd3804e00740904b318d52176434a4b298b3e165458742138d1e1a2c1094b25869a0d24149824c963b2b4410286410b16162422a8457004e03040b0919091fb07b447e42138426187a586c0c102c12c2e2cf8b0a95bb1a441a34ad18b06081255dc04d07a12aa64da81e712ed2a36353869494bb47748004931a0960b7a102c93114ba386410249319262297489c8a8388ae0e841d191aa94f32bd44d5902912a508161028a60924b24941264a6988aa115c24d84a71f4e408a52ec205229d284e14e8678941b0eb483b904d0f91278e1d4917c91eb07b40f588f493af45f458f48e78d8a1b1c537472d875e45f21ebc7810fa630948e6846a85bb1b1459a420587ae18b489c872d07ae0b744f18a0d11ce163422a849b1c0e10e422a8457016e00a400e8395040a189c319806513ad283621c88f10b1a189c3198a5c93c744e439683d71c0e10e4498845508ae02dc24d8029003a0e5410186270c66019452e89d794d2275c4f18a07141a167c2ca9185161928366a48dc51b7e2f4c0f58401127d281e1d783ad1519278e5988add1576165482949d7941a281c4f18a1320d6275a534cb25163a2b44594906b155129765a08b3d15ca2d148358ac294b7043c27649258ba64562396c3d705ba44e421c872d0b1a384c31691bf0b9218cc44985e50f921e6449286c123b5249647588e1118e133c2a283ad09d51cb61eb91390872115422b80c30182126c2538029003a18b431982030e5a38648dc472d9f4e163c492823304de05fc39649318b1a384a1ebc2dd22720f5c479858d1261293656286c1156924c6320845508ae030c014824d1f9d1f168a491a687af0f5c3cdc2b50c810f5e89c917107ae11523c8c04f07a51cb67a6834a8b770ebc7df4539875e41d43cb84ea87af384c29c906285bb0f5c2dd8e1905ba) (ReplayFast.packedGroup 6 0x1c043608a89141134a68028701199f1afc5544701999e360c64d87011b2d2a3e54781fa987f0d8c0624af985860ba21b1c66b22e23ed20fdc58d0b0e15b404c836303f607e415a81f1219209b41c2829304a6173c03382fb05e20d9c34a8af90cd619cc0788fec95f33e9c7da849b1f9107ee54c83630b1a161c2b6809915f207ec033832707122ecc61f8d130ace17cc3608d29156a25d402e8bd0987f159c35f8c3e9a6b16cc8334c3f83f6019c2f98677187e32be362832512ed30fe61f8db11b3e45dc2318a9097bb02d406184cb0cf12ece8028afb8b9e19d43284af98ada2b4c7f9856d15a60d8c2c380990312068471f4ad3804a3e521b1c363056a278e1af838486c72a641eb856d13c60d8c7da8ad305ca19d41c4436395a60b94089838307120d841b182b900f60b0c6e8844b1ff92b4e16191d093c70f5c2e7858d0b0e15b404c8d3f1d460754027804b008206240a38343070a19dc33a9007087206945698af90d8a278a57ccafb1642451c8be4ad38ace1afc5698af8928b25146574af995f22c7c694917c94d30e54015456d8ada060c8bd8a6896770e548b8845094d315b40bc81bd0b1a161c04c8a6895530c74192891694d30f3c5344a8f82f24642534c621232229a45d98a9900d2275e547856713ad15b62b68a87864e3d6a4ebcbdd1a2515b62c6858701320f3c310856d07060e244eb8a6917662a1a2a2c5470a8a41d2543ca8f1a261b14505897715522a1c18d8d34951f1b0435f8b3b147626cc5478a0897673a947da49d78b1a161c1eb85cf1a7e17d412483430cea401c0c49023009a46da2b6c09913ae15b42a38bb30cea47d25d9d075079e161c2c68a690c423ed42a2c6c10d7e151459d8a3b151f438c56c8b37163e08d415f8bb28adb02641e785870b1a275c5348311151e3f1c752856c9f8f0f3c2c3858d14d20c447da856d9a261b145058a3d15f62adc59082bf0ad9344e5818d13167d3a962e791cf1907006c01491b6951f02641e785870b1a275c18886c10d7e320c5474a6994d2408c2e78d3f236e114400d8d518186092a4ebc58701320f3c1eb85cf0bea0e9c8c8835f028e0e1433a8fb508722a644eb8d510d8a2bec8be8b209aa32c0c8be8b2e93af1b0435f89d715f134fe2e786510caa19ac612d02308a10f3e15a827081330f3c3208d3f030a07dc02380750b1a026405980b7064e309269fc3cf030e45ea569ccaf15a62512694caf915b20ea455a43cf879e19040bf91909a272d245628ae722aa2cba5d9c43b22c525165f181331a250f3e2c583ce8dff245c35f8914879f190401e83cf06221bfc2c3858d030e0614864838901c2251404c85f5003600742e7867504a2115c2b38a991a5234fc36091d3176534fe59d8c831aa134a635f8bdd8d8a2f7237fc3cf06221904023858d030a43247ea8388879f190403a81691d4a18842c3858d030e06140bf86ff00923f1c1e780290ba234fc04582b504d634a41c282931f6a19ac7a94d3f935a42e44a2865519ff038477e46ff807a17d42e885d30b9e34a437f8567153233fa694c2b504d60e14660c29304a51bfe22b803d04a20be41c286750d9e1bfc54cc5470d7e2a6237fc5670dfe2ecc2b38cc117ba1b148e94cc18d7e1b04641c9b312ea079c50446ff9a52347c6a88c8319821bfc69f42398c7208e2752c6210c8247f42c3858d030a3a9415a90c9070a17bc87a4a8f95f22b645048ab5163e28ec1d48a8f1d1547fe2658fa69d4b011c0fe85d31d4947f631086410d1e16342c381851d4a4324310868f1d4a47ee15a91f585f20e125eec977156e2a1c02e8bdc9f930e842284ea59d4a011c0fe80991f9200a4070867923ea195484b51a3861e069c0984cf399e647b24f1cac516062b9c4f18b2e99e746048d1470184fe1c02648c297042d2ece5d98c91026633ca380c3370e0147e614d8670a3ef12a41f751d3a3a626fa8fac099016e11428f9c5cf1f6a19540ea91cea3df0b0476751ed858241f28f5c44f1f6936165f18d851b2a1ffc6bf46ff81ea1bfa86cd0d916fd47a68b88454a3cf1b0449d51dd928225d4259894ca3b71aa48c78694a17309448e78fb48faf1f5c5ca90b91a313d362aa8f4ca3b3079c74551d782061a528eac95921f225b28e9cb49046a290a8c0c6ab2301473e32a866d0495472e089802aa3830b14163802aa31f0b2c8c74efda12e19e24d6c0491df9269617a86948a8b26944d98545135946c629190db8a321a523ebc7d721b5463e166802aa2ff127c265467d8532085a275c67d09d52c1e2cb8b06a2f70b041764a99953246c457c515f834e0db2885d06505da0b140154a87967a272e56d843b16411f5e11382191745104e259841289bf1aac26f82cd0d291546268859f0a21151e88585470aa10c86349830e862f0c8418b87d714310c86543831d13950c5e18b8320a2172b145818545167d151e2a58547156d33d61b8837319e9256e2cb859512b5436e6ae90b9176942763529036a0f303ec07e8694a06f0b341875033833a0db2578c1c703112b4e2ca8af1155640cc569472183a21c82819c4b3206540ae2e782450ca21954253902a99ff2f0c67f8133193540ce1d485451b8540ae12282c922fe0d1c1b48ffd0cea022c1364f4786c23d1a7d4c08b056609b274ad0db05ad35660f681eb120935466948d510c72)) (q (ReplayFast.packedGroup 6 0x1a52295c5250a5638ea639d1b30d7e2d5636289b48e3f1c7c6468bed04ba31ca38fd26116aa2fbc069871e913714c434a4899a506226c0878898a507042c086898ca5033fec651527fa4fe32a42308bfaa4ff118c22e8bf8a4fb09e43784f1981aa3c64904527b891217041ff84baa4f312643b85277809e0f52939c38f24e504a60228128a4eb49c425b527388ba482431c92718f0e1dcc21f526f809a04a2904c45d241149b64f784b6a4d7409c4aa826e9fdf0a047f75269821e04344574887a4d206dc0d88886a4d324ac0d78890a4cf1b2436089329213242447a892c94a7499c52986c9156d499e36186c1149547c607380688aeb11d42ba921c98db134c5464c33899e47c2603c23500f601d403c807700fe30cc603843b029620f260acc1518d949966328d8107ae1a4491b5263802e0084101526184b6096463a504580ea01e41364c4fa08a313a92fcc17196205bc62f4f4980f201dc7a44c5982de3062607cc0f18b12d4e5a98b55a4be2d4412b8b54a4bf096412d8b92a46f01ec03c86549f83140c1e94bad8ed648da5c8c07900ee3f025a9cb53172209745d6513589b61602168d13504d905762e78027048a0b447d58f33069a129c0ae8450a4bb01e403d8f32a2cb0f2c8b2525b848a3ebc92cc26f01c2025a92bcdf315f2012c9235255a04e1b3c32852539c1e0e22927d24f13e149460278202a49f0ebc4f2506982d2234a2d7c57f0b5d3cbe4888a0303d2263a4d8c04f1e5e0f4a47fc8ff1362079c4b7446d88da41a42f551198d060b5a066c283019a4462926c2451f9d492e009820ca4930234138447d88fa3e4a469c0cf049e117c86144e991a6043c456403b807613a2155c0db05550cf615f82350679491e122824904010c0e30f83030d2949161d0857d08b1490e18781a723ae41fc0984d4b9736100c6a54f2780363c9a920c045013948fe07281c09a0334040155067895a419a7c3c4ad094a3e1a91dc4db1f9145ee8bd832ea45f16fc0dc503f80a6034c13a80ae9c03134481f4d958baa365265ad23b245e05bc65a40cd84ba0334700523d8cd23e1a91dc171245d30160b8816b18090c863458320a27b125c89e52398192017a91bc18f01b21bda91ac29504a532e624e83f2983f06a42db4c0d981a05bc0b58c1e981b30340b88cb898b331645fb4c5198a22faa919c01d00c931b65fe8c5d02da31b2918cc5702da319a62ccc6902da3162628cc5102da318287acbf517d62fdc24b81cd071a0fec87a522f983605ac604522d92f624540f68904941f079c0f48a0ea45718e4428522985ca1f8a913c1b90e1a1cd217fc21705fe38ea912c02307a1488e83c8120a44337bc7c8521fa04a092a90ec4a52125486e0ed8eeaa21315a40b04f5da04a386a20ac4152211371624d8dc49c9700647ae4c43891a125c62142ab84f6392c155471f97de2fa438f8bec9ebb009c1e84e4d80e209d412b8e4c8ebf1d7c375443181d210c2461c0e51eb9230646388c30b2a23026eac1a91ba91c0607f8700a43300fc7025217807e049a90ac4a307360fd2909c1ff1e024846160832700960ba2907c00d0026081a45ac1b7036222d245ed20f14ee06c445e520f836e06bc475520d8d9e25542fa4f4587fe3d12905c3952315199e24c86669d73034c75c805ea413121c25b5207821a13c2902c11d1c69480e25284508b4316840575201a2e219ac32751638b921f1c3e991630bc947fe0278a68a0a7414c07f802a9cd7066403b80ed1cd547f606d84b6a3d305ec0b046f180a61bc28e8c64b23a20a5432584a7228e094c014858508a547468948204a34f18447ab519980f20a44062424f891e0e441ee41e3849e092c0f1864ea28703fc8a144e9871a0fec27483b0a32b173c328518181a6017a8bbc64b08a51ed63a987b4a2df2e8c2fc8bbca2c718fc0f2823304d5454e7d5824515b943ce01a90f2855709ec155435d83260d728a3c64b22a543a606690e89f17032c7c5501f81ee45027c2c18f1f0939ce2fc901f1ce6083a87ac5f91c164292156c2b3055a0312871c69b0d5d1fee3fd8dfca173013470a8122a0fb1f0c2f550759c721cf46fe4705899e043427687051c71419e147900ca00f09c413782ad04a53ff67e7835f04c60e126c6c08b22dd34068c7918099eb0bec34a437799ea36341bb8d009fab1b0c422461b8c361a527e3c49b099519be334866f04a52c7e0268126960f2ca45838b1e9907174c6414f958d564652798c9eb21f227ea752c26f04e20abc1294ea385823f9a72bc3010d292ece3368bb30cf1365e02581fc9b2b19a43284d5183aa35426c0c07700f20d32692cd811a4a09746184d57a332092a534c07b14d131366ab8c4d04ba365269fd18f184934a624f85b49a2702c405d82ba942f271450a8a17132a172c11a8642987f0a241274c2589b641f25d9c289051e1942547c28904952a26021806693af02cc8d34701834204c22b6c0bf1cad0266320858b01310d8e01c8f3083f7075412840998ada02642c681fb037a06ec5478363056a07c413689d70e02094a4ebc0c3052a47fa380c2b518ca08fc61f4363951e15b40fd8de5030616342c387010c420d8c2a2c3271c690d8e1b1854523d2275a1b1d1f306c63092380ca8f03f615b40bc81830b1a161c0b4837f06fa38d454c836f176640142b38d291a26) (ReplayFast.packedGroup 6 0x66c5f380d9034e2fcc14181a917fe0fdc75052cba5962d2c21992cf816601a2966c1a717e54b2e76092c98ce63002069c0d3258f19dc5f752c5a04a094a961c0d701a64b065f387331695492e0cd8be725822d2c17e8bf1016601a40a0924aa583066c95fcbe7257b04f42cc527d8c22085a925c43517f93b067608ef797fa04fc77b4ec19d823bde0cd8be69d8304f45f8927d01824af409e8bf10d6a4afc5fb80d10316014c0d38bf3050e06845f2806f0eca1c5473a8ec1249614242b283f708523bdc1ef524ba03a0f9402e924aa57f108429085649d8317dc2fc8ec117ed4af624c92bb83522ffa95cc0d50de14ade0308b4aa56712ac1fa52b18cee2fea954c955250e2fa287ac0eb1e0942a6243838f087d3a063998be701b20f641fb8435085a2ff45fa90f524f61f761c680d90912015c3c4878f1cea0f7c2fb902717da01c414092a90ded1cce95b8bf70e6630049598733180222a45fe87dd091219cc5fd47dd81ca377c5fa8e8117d61ccc60090ed0fba42a43b48e5125614ade2119144a56b146c88a52b1a56207341058219256719d45f752b19bca2fa2957c5b517fd4ab619b8154a55701945a552a9831e489a953c10123ad4a960e7827d043a0832951c52d17fd4a8620f8bfaa53f06ac2da529d8c6e094a94dc04117d208648f88beea533108c0344fdf884618447ef83eea52f005c03d80b117f201942198bfb084637745fb529581ce0312594c6bf16514a4e0c782790ee14a465f2833102bd4a3e14c81db0c9613142bd90b0a51b01c413f87649dbf09dc13e8bef1dbe2fb2943c229043a2fc493ec2fd17d5491611586cf17dd3fa67768fe89dcf050c90d4ddd9e76036402b848700e63b9c5f790ed1bba1e243b28191031a2ffc5f280ff24f6486e7568bfc9dcf3b9c5ff8f791ff6039c06c848721fa01845fe80191e8a1e2473a824f0a1247960d481309dcf3de47fd80d9090e16fc25a87891cea093c28590fd17f9377624380d900ae01cc8768ee717fe06446ee4ee79cea093c2848ee7031a1c045f24ee7a1da015c039848701b21bbc3b987710f0a39d477380d9090e2ff47a28ffb231710b45444ee7890e01cc21a8e0d17d2462c5fb842b00d22fd405980b707f2227412785691dcd462e7ee85f70c224792876c27304ea09dc13d8bed17d6486c6004f3b87f22fd402192869ddf08640e682770912015c06d80b7095a129c5ff8bf900e63bbc5f381910b7e1dc43c28f3b07f2377c5fa4f3b891212d46ef8ffa9ddf018c77787691ca2082a77ac06317de036c113803100be1b5c7318ef517d609dc8724ef580c62fbc06d82270062017c36f878f0dba1cdc36b8761090a3bd42fb82a71802129c5fc8073049e1424380830917ca2fcc0c9927c854f2fbc11380db04f6409c153825717d93bd624280db1d962fe42538c01034b069425d4e818e66300407282990c163bd410b47338cb203943998e8117f51cce60080e51bbe2fd41c6873303361f7424b806307ba1d9c3b4875b1ca23cec5f790fd1c1e2ff45f486ab22060df41bf8bf317e20a1c8928beb060e1b3c34a852717fe065c35e90149f0f3b4c76d8beb18862fb279dcc01092e1f740728ddf17ea0e3403183dd1cea1e24258819b1152036c8fe8bfd097649fc2dc8bff094a43b277bc38d17e93bbe12787dd8a121cce0cd8eee8e53162c2b0466f81aa017a031c40107fe0fe45a58bfd00c62fd22ccc2fd17e1069620084970fc23b2c1f1918b17f216640d28bfe86ab18e413a80711fc2095c3948e710eaa1ccc3778fef06aa0aa21d0c2811e7502861d0864b18022ffc24c828905761a4c13182ed0cde02845f48beb039a18dc14286610fba1c5410843a185120aec349826305da19bc0508beb17d21a3c34582530742030425384a3094a30045fb861f17fe17e41b68bf30d7a260410e8ef716950e861d0901a8cdf091410284a524890286813867717f6184481381db0cde300424691570c6e17dc1d08bf70af23e1c060845108b611d45fa838d07f20f7c3b48e750f661e2433080a1096d3e1e144902722ae076c337862718021a4c15d826305da3b6c7d88f8717e62ffc35e831722f62fc2035c391071e2fdc5fa841b00d533160388cc4a51708641108be91696378e9448de317f54a2614285f9092e036c9428b4b1c1a37945fe8be724f60ffc3c4878d1cea1ecc1ef83e30cc20e2c1c8918b0a1618dc5fc8bff094a450c229528787ee019a942c0db050a0884941c401227937162378dc49fb311bc5fa4b2584ee015410386f51cee072c0e887b304aa2fb43308fd91c3618dc19f8b24a4c3065c0c98bff0afe2f928a1c18d17ca16348a141a5834a2f940c9922786122fca8c5c39117f20e345fa8007001a0e2c13d80db0912015c37b86f50dda1e3c3aa872708b612ec8c586610cc617dc2fc8beb244e2ffc90e8f7717d23f848138beca44f036c25d827b0b721fdc35e8bfd17ce2fcc03182971696390c378822717d1462e22d839117f20e2c31b918b0b7a2ffa705c4970bf2382a621d1f107ee3de45fa842308662fdc62185f9071a382e70587e69d6717e41c6849707c9181e7598375031e489a300c6070c01370e20c90d697bf2f7c5e884011b852f7e1fc83fd17bd32d602581229927453c647c7c5022223ca629ccb518a531ee63d8c8f04ae324a646c51f0a2e)))) (q (q (q (ReplayFast.packedGroup 6 0x3bdc06284a117f5028e07f8be503260d440528beb02020054079801f004a1bb46008211018e3bdc0628bfb093a127c24d8bf717fe2fe42fc86bd0ad6028c3ef87770cce1fb40d9c637015a2fb2051cef717f6127c5ff849b17f215ac0518e650eb605442d28169036637e45f34211980203fc5f28193014a2fac02a806f002a0acc1b980af0eca1d6c73a82110a120c045fb85f91d6640741f28bf507ee004c1038a8900ba2d2a180c50901fe2f940c98027003e1bb4296852117fe2ff435e85a9202a15a42b58bfb17f23d8c25e8dda842303fc5f2806f002a064c0528beb00aa0dcc37b87790dea1ecc728802704222ffc18085f917ee48541f892c117f210645fd856b113a2fd2180c6bd06a202945f5810101fe005401286670c6e02b48448bec842302945f5805501fe2f94037801503260dcc3b28e750dea39440138f5917ee17e41808bf1216e0844892928b0446004c5f48bef16960f7c1fb8f0e860302945f585f900aa03fc5f2806f002a064c37a8e5106a2040c0808019004a0c0484482111bfe1a545f681cd251642c45f48bef0b9e491c80243738932125c2498bff17ee2fe4186c52d24290ace35485f7180203fc5f2819306a202945f5805500de040c080801501e6009c00c80250d2a17542e680ad17da0d3c0e88337056608dc11d82550c722fe418680af198a39940aa82010ad22fa46f581e917fe1af451f430d804e007c37684850932123424b845317fe2fec5fb84bd0a5a3cb2159c06f002a03cc3928e711cca1bbc0aa8497092615a45fb8e0717f102b61a48252814b03fc5f2806f0206040400a86ed061a0c2417e869517e62fc40c9861717ee015c05680a50baa30041599157092e2fb419b87b70dea1d4c788836f06e20dcc5f7910317cd1ede8ab8bed0032007c37680c71dee03140308bfb09362d2c5fc92450c72247a30bc10102060c3434a80250c2e085a30ec6170c3a1a5230dc44306624a72056c025042d005600a80ad18020a1c913461588023cec5a542b3859a03fc1848348815b005413980251dd5029630a861a802b09cc00f80250dda2fac13b827d17de2fb400a80a51dae0932052cbeb04fa2fb41418bf3014a009c00f8019002a0a1460080250c9202b45ff929f0a5e460a056cbeb04fa2fb41428c010c962fe431b828317e602941a18be5066209dc5f786ed003e09cc00a9295169640445f38edf17f602b405480f30b7e15ac84787030ef21edc22184410b460e447fd850917ee105c053c13f17f902965f5827717de1bb400f8273002a0a0c5f980c504fa2fb40128e1b05663ec200acbeb04fa2fb41418bf3050a30041398025002a094c16686490616475a00ac2851802129c5fc84ab17ee0e442568bff1dbe2fec13e8bed04ee2fbc1418bf3015a029c05280f3004e006400f83311d120d0c5f2856b211e1bf438187790886227431b8bf522362fa40e6801500623de45a54edf850a300437684a11dbd3fae2538647203532360cb82f917e51f9e0cb8bf3028614ae17c8bf087d3014c2dc848b1dee1dc43c287fd0fce116c03d839b0946376c2b490cf0a120fd40ef86030032138c8ed41df8dda04c20eed2cb0a562ffc0ee81df191a2ff42dc8c0103b62fb4014801b07d20fbc8d383f717ea49c47f584db0a6238ea938c48d09622fe493f87e70c720e3c93843e998022fb405b84a307d22fe432b863925562ace2dc840b15654b2e01483f5242a4acc1f8848509522fe46008bff25962fac0ed8bed0c721084211841917fa2d2c5fa8ffb0b720e3c93887fca59712a45ff848525953a860c88ea0a5970fdc210842308322ff45a58bf51ff616e41c780330ffa421c3c3821d0ee62fa421f81d50c722fb2960c41f1e594aee246849709262fec5fb8bf900f63bea954c48d050e1d92770cbf3031e2f9c0758ee0a02f07440388ef704463da47278be50e2a405c5ff80ff1dcd3b865f9818f17ce1bb47705181844246023eecbf707ee4aa42fc8beb0fba1fda954cbf7071a12241fb83df1cea1e243fb4e57859a040c72b47e79dee12c45fc927f090e12d2368c6d1032e06445f98be724961bb488146d188023bdc24b8057050201c43b886d725761b442fc8beb12aa2fa401892a900bd1b460388281092e4aec02b8ef70dea394420086d125521f9c5f552bb80ae3bdc37a8e510dee1dac20086ed0bee1b443f083e30026142409882cd02064a1c7f2821117d244bc5f582fd1c69492e1be837917ce04f45f84239850208e2760c0e900d11bb637692cf16951bb637692cb17f64b445fb80c1080e2fd47ab86091d823002376d2cb17f61bb424592ba8ddb1bb496652338f1e1fda376d2cb17f63bdc91986ed17ce492c5f5805503160a0c0d48ea117fd48ce03781a117c91bb69658bfb1dee1bb49258beb03161ccc0cc819d16962f945f9806f05063b641108ec117de19d46004ef781aa036496046ed8bee4b445fb86ed1696108c9688bf7018202cc91983ee8ddb17dc9688bf725962fec9258beb00aa062c06092d51dee0fbc43d839317f201cc7fd86eca5ab492c5f5828325993bde96a8ef6a5af3d5c5fa52d5a5a210845fb52d1a5962fec9258beb00aa062c0d381a10352066c5f98be517fe2f9c141806f01b24b3c5a584011d414b3e96892cea5a70fe47a152d1a5962fec0d08be500de062c9258beb00aa) (ReplayFast.packedGroup 6 0x2f94037801501a6027c07f8be500de005403580c30206040401380a507ee37da052ced90de217dc01992d68147009c051848d092e2fec2508bf681470154961809f00d603fc5f2806f0206040400a80270dea1cdc72880a317e602945a587330fe22f9a052c09f01fe2f94037801500d6030c01380a501a72fdc2fc8dfe814b14b41fa83ed0bee0fdc76c40a381860a4c5f681d1214a02945fb409f80d6030c05a80ff17ca040c0808015004e007c04f8195031a064c5ff8be717e637a43999011052e30045a58bef17d608840528bf7227a4a141fb840317f62ff48bf851d0b0a307a035c0ff17ca040c080802700d60acc5fb80a3032a2ffc052c52d1bea0fd2051c01f0dda01ac062844117ce3fe40d98c0121ea2fbc24680d3018e028c5f980a517d603fc5f2806f04222c92220c2b317ee06cc6008027088212642468bff17f6128629692c084230acc5fb821117f201ac07f8be500de005401385f7242a0fbc290852d07ee3d5c20f842317fa2ffc5fa8bfb07d22d2a220c0ff17ca06340378015003e1bb403580c5018e02945f580550dee1e3c1598bf704222fe401384410bee48541f7852d07ee107c5ff87f717f511060528beb01fe2f940378015003e1bb403580c5018e034c6ff42b383663004069801f0dda01ac06280c7014a2fac07f8be500de00542fc849705662f9c0c68dfe8567031c3998ff900c644f45a54211825a0acc5fb81b31802124c069801f0dda01ac06280c7014a2fac07f8be5002a009c1fa85f704224aba159c1b3180202945f585f9056506ce069801f0dda01ac06280c701462fcc0528beb00aa03fc5f2806f0206040400a8027088218dc2958bf90c26185c25086950c922fb409681d11c9e1c4c38a8e710ee61d9411d814d0365185e051830b17e5184e080810301462fcc220852b17f217dc30982b317ed14ae323830b0d29110603580a317e6040c080860123f10ace069801f0dda01ac06280c7014a2fac07f8be5002a123c159818d17ce1ccc7fc806321662d2a159c06f1bfd084603781951bfd06ce31b85d508864acc1c88bf681a701ac0518bf3014a2fac0818101004e034c5fb8df708460aca069c01f0dda01ac0518bf3014a2fac0698c0125162fbc94a82b281a702945f580a317e619d417c8bef043e2fc2035c0a317e602945f5805501fe2f9400a801f016e121406981b3042201ac5fb8441180239ec25684a717f62ffc5fc81950c2a4064772444197da4a2c5f78c43056501ae10880a517d6034c0d98bed090a02dc0518bf300aa03fc5f2806f002a12a425184ab17fe2fe460081950ad61bdc3bc87ef00d60ace2208b4a842302945f580d303662fb407f8be502060acc5fb84a9094612ac5ff858117f230040ca856b0c7208444b442b38a562fec0528beb01a606cc5f6848500aa03fc5f2806f002a0acc60084ad17fe065437a8e511c9d0ace0e8848501fe2f9400a8019214a17e438c8cc50ed606541598bff072214c62528bf88a57034c0d98bed090a02dc0518bf3014a2fac07f8be5002a007c24e8e7b093e2fdc6008bff0bf2065466240d39dee2fec29580d3169514ae77b8bfb0e662f9c06b8f6d17dd06ce24280a317e602945f580ff17ca00540d98195031a2ffc5f384ad0952127c3998c0117ee2fec5a585f900c642cc220c2230a5506ce24280a517d6015407f8be500de005400c80af0dea1d9437b8e650f6639d43bc81b318021104251849b17ee2fec2fc82b3071a2fd429885b78c6e1982298c0f3004e0094129833102aa15a423a84568567121405b83df0fc20aca220c0ff17ca01bc00a8485014a2fac02a80af1cca1bdc3bc81b318021d9473a80b701e600640128bf90422094c198908f17fe12a424f8bf717f617e41c88ecb07be0ace5a583f700c908465fc8c01090a01bc00a80550dee1de437a87b30c6e3ed4108856b17fe12a45fb85f90cc1084624280270032110c2208391071e116c5fb8bf508320f420d9c48501e6009425584ad094e2fdc5ff8bf90ad6423c1c8861a814702945f5805501fe2f940378101002a03cc01283510326028c10882b31cca14c424284ab095a129c37b8bf717fe2fe43bc856b211e0e4419b81b3088514c605181030202180400f86ed018a0acc73280a3042203fc5f2819306a202945f58103020203cc0138025094214c42db8bf90cce02b46f58bed0ad24ab22dbc027014614c41808bf7042203fc5f2806f002a064c0528beb00aa0404081801f0dda031425086f70ef20e4433880550dda18dc22185690b6e1a5432486168b6f14bc2db45318146084407f8be500de00540c980a517d6015401381010206007c37680c509421bdc3bc82b31cca0d44079802517fe1c845fc856b211e0cdc5f680ad0c9218dc34a844307222fdc29892b28e432f9480d866780aa18dc32586178e422fb2250c4a117fe12542488bf717f216969598feb11351286376830117ee12245fd84a1091e2fe2250c4c7210a1a5429785b4860314b495942b38146084407f8be5032602945f5805500de040c0808015004e02bc1598bff060212242438bf717f214b430992148603009c0808103014603fc5f2819300de00540528beb00aa0844057801f0dda121406282b317fe1cd45fd8ff91df203a45f38bef1e162d2a159c48b092a2fdc30992a12135084600f86ed018e)) (q (ReplayFast.packedGroup 6 0x8ee12a848502822d2c14283e9043a2fa41318bed0da2074411d43e982822d2c77b928286b30ad4186c06b090a05045a586750f5a300433b8bfb1dee10041ac86cd1f1a42945f5830d17d200c41558e5e86b305045a5867717f61eb41ac8beb061a2fa4114859886b305045a58401090a0a141118bf106fe0de45f38bf3031e20045fc84a517fe1fdc35e86650f190c364aa8621242508ee1d08bff0c7214c2057c4010cdd01ae95880af0cea30040358beb0bf22fdc2fb823b10f62fe42498073050a05045a580530dda3bdc18682891db60aec254826317fe2fa410e81cd1ca6064484c8be6861b3bdc33a8c0100d62fac2fc8bf70bee08ec43d8bf902822d2c5f68639061a2fd41c983f123ee2ffc3298ab3068314845fe430d8926101c939423b87ee01ac5f580af0cea300414286ed083e108420c8bfb17ea0d0476d823b17da2ffc03883e884771bb476d8bed17fa17dc1868bfb0dda49c42e0823a815f01ac5f585f70dda19d433b82b1056a30045fd82850bf22fdc05783f7084210645fe8bf506823b6c0628bed095a01ec938837d0b822f9a1a0c4a909462ffc5fc807307d102be77b86ed25760dbc0a08b4b00a60d0443d84a917f22ffc039924b17e61af40cb80af0dee1d443aa83590cc63fbc1988637187e2fb2256cbed17e605045a5841f08422fec5fe848d202e04fc5f8837f17cd0fa620c8bf508422ff41fb814116961f9c1f44341818a008c1f7406ba56217dc8138bed0dda19d4600828b210201ac5fb814116961b3c20086d117fe129432a8bf90c720d0493587ac868305045a5895517d22a1c15a9287127e244c481862f12f101ae14581411696169403541b99c76085a0a0c1411d062fea0a0c1df0e662f9c00a86ed028206440c7818d17fe2fcc5f2852d0a5e2fdc6ee8bf9094a450c2bf84511c7e0d0484641418e662f9c376814117de039c94b81b90a1612b46008bff094a3e1a0dcc73317ce2fe46ee81b917ed12b60a08bef1ef22fd43998be7252e12b40ef86ed0a16300430984230a4244fc1cd8bfd1fbe101449d929b17d5184e0a08bef1ef22fd4073873317ce1f74034450b894e0a3c94a41b982822fbc073929882831ccc0dc8bf70a162fc45f380150dda04c4290814117f9142e211806921f6019c05b852905ea00746fb41b98372462c5fa44ad8e662f9c00a85bf0b82486c5ff41b98912015c876873317ce3bdc00a86ed07f20e3425684351c1a3ab40988be917fe14242df83dd037239d45f88765044a204a256c38d07f21ccc5f3848921da3bdc5fe85c1037205045f841b980ae1ccc5f380150dda04c417c850917e60f741ba87671cea1c343a8876503723e24037816925210cce0208066800b2fdc05b8beb000a2fa41998c01250a2d2c7408068800b09dc02b8ef7090a02dc9448c01094e12b45fc8bff00e60e4430a86130dea1dc43b28e510dae39d41ee850b17fa00147b78b4a8c2706445f3873305562d2c12787690ed6394436f8004866709dc14e84a717f212b45ff861500e63bdc2428eef169600c477a86f103b706445f341cb9802129c5fc84ad17fe18541c880730396015c77b84850412074c0ed8be917da09d412b85af0dea1d9452b87271cea3f841ee83df0c76143c28687eb0666489a2d7c197244d16962d284ab03bb077493e45a58b4a1bb484045a581d64afa295c031018e04fc02f8be7044e03ac5f744a184ee1b6c38a805a88b34b0c25d444197fa09ec961840305fa2fac945913c87eb100c2048bf71bb22fd21b9c5cf0be90d3e1c98dc286030a64305908085671d8412782ab8a12077e00a81de82ab064480c40d3894a16ba051c64b2469027e2fc928b0017002c90783e480d712745fd4005800a017a02dc22123020016002820a802b0054079802701fe04040818be500de01ac04f805b18020a3c14d829505322fbc5f98bed17d64b0c19b80550146034c5fb830117fe16945fc908f09223972069c06b00b6300414c8beb01a60a545f68019016a0a3c5f781551c9d08ee0e38be682ab088495b40d380d6016c600829917d6015407f8be505362fcc14a8bed066e07441478bef2586027c061806f002a03cc01387130e2a39c437d876504760554247863701a5028e02d8c0102060404300405b813e01ac07f8be500de040c080801501462fbc14582ab00b60acc6fa8bf685672fac02a84970dde3bdc958405b85561c4c03580a317de0a2c5f5805501fe2f941448bed03a2027c037801506e61bbc1598bf7214a310c02d8b4a856701ac0518bef05162fac02a809f01fe2f94037801505560dcc3778ef717f6030c013903c855703fc5f2806b01462fbc1468bf305122fb419b828b17d6074404f80c3002a03cc0138e710df608ec0aa86370c72034e2b4845917f1028e03580c30206040401380a317d6034c5fb861d025a0fd2069c0f301fe2f9403580a317d60a5c5f9829117da0cdc04f92c300de00540698b4b00a6125c0578e6502aa15a43a8810103660d3c14e82fd17e20dc41ac82ab12321af45fd83870423375c5ff41b384561662069c06b016a3d3a051c06b016a0064051822125162d2c7788bf681474b0c04f806b018603fc5f2806f004e028c5ff849901a62d2c0d98bf7042217dc21183ee842306cc5fb92c3016a42d47688be883674b0c2fc90b51bc62fa2069c09f01fe) (ReplayFast.packedGroup 6 0x2fac04f806b04ee05045a582211e7902960e88bf900e6081c03580a117d609dc96181d117f201cc0a08b4b013e00145fb849d044202940d985f719720fd41a04207813e01ac0508beb04ee05045a58221258637fa0eecbf3093a1bb40cb8bff0a5a16d20d9c005036507460028bf7083e00145fb8ded0a422ff4294839b093a37dc0d2c1411696050c17a8bf081571824804409f800a2fdc00a86ed026214b45ff848b09324b245fd4005802a1bb400280ab013d00160028bfb02822d2c03592c301422fac13b822101a619cc60090b307fa2fd410787190eaa0aac7398bf90b6e371204fcf3f013d034e2fc92c8813f027c247849517f2034c5ff409f800a2fec03580a117d609dc961809f2591034e0028bfb093e05045a580d307ee0ff47ec84ca81a700145fd806b01422fac13b814116960884961913d259100161ec806b01422fac0a08b4b04421bb494280051802034c5f68079226d034e0508beb03a212240a08b4b080201ac0508beb04ee088400a86ed04161c6473186d72302001c09885091ec9028603580a10532284c0508299180201ac0a08b4b034a034c1158bf1083e10bc2208bf681a70fdc1488bed00e20a5c5f98299180209cc96181411696107c2138bf717ea125c1c6803300be1bc436b81970326063c3b082b317fe2f945f383dd17f2142406941b3883e2fda0d2c1a517ee18447638f63073e0c1c7ca41a581420a445f68071052e2fcc14c8c0104e601ac96181411696014c24b81b3034a2fe46e2839508de374c31b919507a2498402786f517d21c9c7f041a581420a445f68299180206cc0d28497052e2fcc03592c302822d2c02981dd06aa2fa20eec1d3009e17cc31a820303970b0419482e8836701ac961814116962fd401983fd03962fe415986d70366017a0e5c14116962fd41fe803301420a64600849705222fb4038829717e609cc061806b257a2f9c0e5822b17e23c8c22041cba58605045a586f10b5e498410841a5842a02820a6c04f0be60b847f440a180d605045a586ed01422fec7368bf9036602845fd86ed087205345ff849f233203145f68673180218e43398653103505360508bfb00d619cc60085af04f64b0c0a08b4b00a63e6439886ed257e09ec73e8e78814301ac0a08b4b01422fdc0a685f70c16300413d81a503664b0c0a08b4b015e00b4003803300621f845fa8be90ed217cc0e987371d7a08020d2c48902822d2c20092c30dae1b7c3b0878f034905360508bf700d60a740a08b4b0dda390c5f48031044e02bc36e8737054e085c0e59080814318440ee86110dda12ac840406b82822d2c5f780a1258e2fec0358beb051618442d2406ba58e2fec5f786ed047201ac246848718022fe4147807b018901ae5f7806b040e2fb413e92c717f63bdc0a08b4b00a6053403887650e2a42220a6c239040e2fb40e88141169605341118bf117de01ac37680ab1dc20a341bc80c50cea0aec03d8c0104aa2fe431c83a08473081c5f6827d02822d2c0a6822317e24b1c5fd8ef717de02840358053090a12a425184ab17fe2fe46008c8d0c7201c4823420782822d2c0a6822317e208745f492c717f63bdc5f780a100a61bb476d823b220e12a425184ab06fe0de45fa8bff17f230045f38bf3080e01cc1428eae829b4b1c5fd8ef717de028403586ed029a2fc411c8edb05e6121425484a309562fa45ff8bf9180207340398285191a081a11cc14d17e24b1c5fd8ef717de028403581411696014c3768bed00e209f473387151ca208e418080c5090a12a437a8c8d17fd0c065f6807b10320c045fc423997da01c477b81411696014c147828d18022fcc77092a8829b4b1c5fd8bef00d605045a586ed029a2fa41798bed1cce1c4c738823906062fe403d80c5051e0a346008bf3091a405a181c14d17d20bcc5f68bef00d6399c3898e7104724b1c5fd80a102822d2c3768439090e405c5f9828d018a2064180c6030c12195c6008639103508e60e892c717f62fbc05081411696030c24284a30956405c5fc8c0117e608e49258eb085e74b1c5fd8bef014205045a586ed1db6441c2518bf517f200cc2038f18829b4b1c5fd8bef014201ac0a08b4b0dda053436b8e63254a429c5f68c0109563b6a0a6c141169600c400a86ed0cde102c8558bfc814319dc0508bf700d605045a586ed17f63bdc200848905e62fe47658e750f1205345f680791da62fac33a84b718023fec14283e9220e08745f4414d97ee01ac0a08b4b17f60bcc5fc8ecb0ed239440a6908917d50536181823317ee01ac0a08b4b17f60bcc5fc8ecb0ec61dcc05086ed0d9e0c0476986571f9e300403b82810c721fb45f28801029a20f2181c23305e62fe45fb814116962fec20080a10dda0c0c5f586cf051642041808ed30cae18a49158c00860701ac0a08b4b1d961da472887631ce2074413e8e671002088c33a8bf118023b8411c828d1d610bce05086ed00f63b4c5f58bf71c4219d46008bfb02822d2c14283e9043a2fa411d8bed0da22ffc200857517ea0e34705423b851242f2050cbf700d605045a58485061a0d6433a867718022fec11d8beb0d9e49ac30786290c42189c2568bf9094a2ffc3688bed01420c0c34a8bf305e60b0435e831717e112b60a08b4b08023bdc3768ecb1cea1e2490484b717ea116c1e684ff0b162ff40e2927b17cd))) (q (q (ReplayFast.packedGroup 6 0xaf607c8160855701148d7426181f206640b0420581be050e022809681a7160c2c482610556081415e80d308762cbc2ad8b0881a716241308205057a050c27f85010b060b8458c8881167e156456284b305fa37e422a8ecd1952370408583ab14322d0c0698333221e2f6a17ecb3f03622b1418182fd08a90c0e59f81b1158a343c8878431170d0bf606080b71c0e115c24d8027003a31ac6828d0b02c2025c03283fd16990b862c48261040a0af42af855b16222a943168627162641ac58a42bd95ce156c565420584c2050c28085890b0614242d6820515aa2b9c56d859315b606c40e589e7021631bc0e1832b193a0c644a742058b0614242d682ab04c2050c28082bd05c210ec17e8b3f0b2637343d781b10e1219042a287c5021638e4655820514850bf62af8ab70b26294c0e5832b13b6250c08590c485c31db459742bd855614240a1858309fe14042c4853507ee0b842b282bd164206c425983f703962804085862d164e0eac6338ca305e737e476642bd8876134417985931672172c1ed869f05fa15cc0a3814b147a144c3cf87a30faa190c119834d057a1a1a180cf6707e10bf634f83db0f521e8428942f389a238043d487a70f421eec2888b39096606c42e142e187ee14243138564855709840a184ff0b12160c29a8b3d15ca2cb45a4855f0ab62b0c2d68b17096606c42c984d10b861eec3de87a70f423a6c288814702962d14520862323222d040e183ab1a1109863568a7d0b06162413086c51395098635681430a0209843628641156e0aac2a28a0b063a042c3178b3512ee0aee0f58930855717243178b3484c3162413082a78d8a2b6a130c5010a6a1b1435682ab0962098459a85c9075641c43e087c90f9a1e0c31e846b0cb201fc33c879b1369098615584b110ea1ab43108b390d32172c13089b5054e282c3208fa712ee196418d863d1f3e1aba130c6ad00fe19044bb82610a8a282a130c6990636079c35787f30e561cec13091d9056708cc7e78a3c85571ab43208465166a188459c82ab0d32172c4da807f08d21dfc3bd87f50f9a1abc3218311046a28f44bb8af90636282a155c465166a21d41538a0b056a188459c86990b960aac3f986af063625da155c77d0faa11a4321807d046609b2153c1f701a5050e47888f30b12232c2c188e1087623ac29a855f0ab6231c46d84b309a2164c6e681430f520eac3d088ed0c42144447740d381a63f0c17642998caa09bc2539094852f2c1c59f420f83d6083c16f42918072032c0b686e702a10a3e0128019040109f6122826e84770e8c22b420d8d8a083435742398cda3d0210ad1c105d908469088a86841f41242f3420d8d2e2c82105c10d021e229a103c10d021e22920efd0ff03be153c2aa8ae883bf43fc58790ff0a922baa0eec0bf042d076e15a838083a32f7c2038bd6834b1a9471991df07021b3c86d8700828710ec2f48e008283044485d84f081a70ef41e585052215029e1228654814b112432a40a183ea047c176409f8d221a24187406b8916065c3b840638536403a02dc0f923d1005606c8f54801714642918e3a800b11cc04d4003800a031c0a08b4b00a6077c284800301de03ac5fd8be700161d8400a813d027e4af45f88bfd17d60be42908bf317ee063c141840122590056002800301de2fec0ef848909164a8c5fb40138b7e169a005c785000a000c0758be702822d2c0538005000603ac5f380ef17f6077c0a08b4b0a4214745fb8bff08021fda001c1df00062fdc2908bfd02822d2c009840b00162fea009c1df00062fdc2968bff0a422ff40a08b4b17de027c5f58005018e12843c4800b17f6122c2dc84ba8017077c0018bf70a422ff40a08b4b000a03b409f8be680072fbc04f8beb04ee05045a5822103be142400186d70ec2398c005801501a6083400983e0802b077c28480030dae1d840058bef013e2fac13b8141169608847318bfb09120f74009820a8017000c36b8bef013e2fac13b81df0a1205045a5840108062fec5fe80d30a3a01ac5ff400382822d2c5f7809f17d608840ef8509000a031c05880150d56000c5ff85270a3a2ff4201852b00be2fa401981a51bde3fa45fa400384ee05045a58221000a1254001819117ce3fe403180af00b6001c7b287188007001406381411696014c00580d317f61004001409f97de077c2848005018e05045a58053002a0c2417e8bf317e209e4115809f17ee028436b8ee7257a2ffc5f384950b5e3fe403180039e3e000c05740a1813e2fdc5f7830917e609e418381df0d56142405085f70c0a01ac34a852717fd02863a681411696005417e8bf104560c245f9837104f20c1c0ef86ab000a031c05a80531c862fa40508bfd1d5a2ffc24a85af1c9a40641ad8bed17f21af49478c00814305040a18b4a813f05045a582fd17e2077c290814317f901ae24a8761000a031c0a08b4b00a60f8c1f28401001a3fe40ed8770800b077c0528bfb013e00145fb80a117d601ac0a08b4b0a4214b45fe8bff081616e4250878908b106ce01984070cdd0296339800517ee12740a08b4b00d602845f582210dda02940ee8fed17da06cc3ba87151c9d06ce0d9800517ee127410385f707de0e2c0e88bf918021bb405281dd1fda2fb431c809f087e116c795420783a22fe4600800517ee127437680a503ba3fb45f686390142) (ReplayFast.packedGroup 6 0x181a145c28b05fd2ffe2448f4497fb06449174bfba09a414a170d05b05c12fe60cc8f96917322e40db88e2914f06dc45347538d161d4a1b6c0bb06d92fde6f292528bd315642f44b058ab23ef23d1cb050f452d2e5a5865697eb31446028c5919652fce17382ef023247025f8c9cb23820ba25f7c2e705d20a3c65a4bed8a9e233a5f5c07f184d2fa60928c7697cf2d2c1354be581be09b25efc0e323692f6e3618aa497af479c4a14bd58d5a453a5e7c6bf179b1b144bb4bcb81ee47924cfc6c70d8a267a5b6d02716d92e4e83c812281fb03f458f4b6d842e0a2c1354b5f8b9e137a5aed0270cfa19425a6cc1522992d2e8da826c96932a1c2a281171ba124b66e885d1095912fe26384bf01890c8e192832312592d16014801d04012d0e35f8b1b8d8a2ce23d1c7a316352d060dd838283c7078c3294b31950e08441004b258b0e3df489a4b17816646e258ac63b122d2c2e26084c901890dae022827086d30da41b580c496130b0417c813101ee0ba2572c11f15c92be608581af18c52ace1648701069115d61358ab304d9150e2a1857495db150c2aa8b10835706ac0624aeb846a360a574d193232115be2b78dfc95cb045c0154adda54e468a565c367018929365618a4c94ab133c52a8dfc95871afc74e4a9d8c3616542cf8a9c955f1b045574abd84da37bc559c04704052a9e81282509537160c8c94a979ece37da546c2b91c511fee08587fa8adf052c2b7463f8f821f3431f4a5989a62672156c157055929165228a5908be117461b4a599b36118c61d4a579bde080a1b8c37116be11742318b5c948b30f46d784611b391d4e34786930ea5290612e88f6947f038404d4a1da0921eca509d1270136038433c45bb8b7638aa4fdc22b174927d60848e3493e3060c1c449ef848a2b7405348d1813a418402383728a732a5c29c8abc8ecf186434a453f8a7e1d9a0b1c34302c5073e01b825b039e02044688236939704648e549c581ee04c24bcd2a702610dc61b88b5892d30ff46ba494b871a0ec249fc2bf1f8924f611482231a4124de5bf8bc50b7e2f0249acc8916da087463a493187fa342a48cc1832191244e24483dc920f15a422848ff8d260ba2477c8ef1a6523c610f8b9291df17e469d48ed8b8e46b42f348dd844e2eaa26ac4d5020d0d1634a8345243d236635f80d291ab193c32a8295243d232e14986d6918f34ac35a8d2e9167117c3ec42dd8d7e0b72452c8ff1e5d206640c8c4e9137226c0b7816d18d5226e001816b184520f646e88d90b3e23aa40dc07722c1206692f817102d6300a3d3c9f50f4e27ea409c0b100c9095e12b8c26900301b40398c108afb15f42528fc882ab16fc0aa436d81722e441b647f5892e0f8a3f8c48708be12d44f780848e9f1afc4bb46fb9f2a34021aec19306ba0cdc3a786fb02a51fbe34a84e189c6138401547eda1e21d8a3f5c48d09751f9e07b8e9102611f762408f928fab029c2538faa8f7b129c8bb47bb8cce3e3c7b847b780de3ba20aac48701b2055478a47b38b8e07ac2f347a79416167c4fb47a396162cd23cfc5950b262a923cace370d5d1e0e31d89170eff07a40f589948efb12348bc477b9606152459f4779a31e33d22b6c1a703360e0c2b6477780e209d43b2453f8a123d3429f8ab48edb123c76e824e8ed30ebc8d685e28ecf3d345518553161d1d862e786348eab171c838475387c2187a29ec53d09a2164c789431386264342382c1b10a921c123a6c01724491c4e06787128e6b129c2284733a4d2235408589f28e570abc33c4725938a22cc0888a2c8e43013c2f98f168e333854937471388be121c70144e989d2043408589f08de7287436186c914791bb68e286f282830eb40a046e7836e06bc458427f850609fc6ad46dd930a1b044ba46d78d1a1a4c96246d18d822c62367cb07165d184e0cb86128b4f1a742d340d38b16034a366c0d924f51a9e038903e833f067c0e34697891a47f2247c48f21a51a1e22e90a88ccf1224969466584ce3512254c4a92569195e15a826a840b00bc91c418183020812130c17704c1059e0d0816688fb038c23e46438d56440231ec0d71f0918ee16989068c731744640461d85962cc230dca9b155a165c553461781be3e4a30ac04b1c611246248845d0b7e22743ca87fc8c270a1c75a460f852a192c7d145af850a16ba0e8c1d117be100c1ff83fb179d07460e8860f081210145ea460f9b76102c5e541d183a236f2305d0cd1b4d18262328270881b296420645fd856a11941e745e987d61a9c26985328bb31ad486445cb8c5a0f322e1d02d0f2d07460e88dc68b6f07642f78f908b5f125c2fc8e688b4f172c32d85fc8b4b17542ec82528b3318bc04c45758a9e2bb21f4c50307d114c60268fc08a572b4c65f45138b9a2a32285c3291eb512b61608cf28943122425b446f80720ec43af808288d707b43e1873b22321792232ceab03fd116630c86548893147438044418236140c70944278b0e448a1fac2bf1d290dc65e7845f17990d661ac837112950fa6026919d07a501f603e82591a490f867b383ec8743006c012812286e324dc1ac83a912790d6e0268f3686b324d449b435581be026a1a0c0e520dd0c766ed8437062f126c228430d89223fd20e2c0b101720712183c0fd232d0c0e77f91f9068d0bf61608ea314890b867d681f70be9)) (q (ReplayFast.packedGroup 6 0x43ac681840712612d861dc8ae48b6321ec2d8864e9607341c688840717150cfe19f8b6095fb21ec60e802915f92c065bf8c5519ed2bfe5808aff0cb62c0a2fdc5c70bf63f2c2f24afd8bb62cc21d2c44f07492b7e92c826a958f2b1c57e83a9075a2b7a563c3ab075a2b1a53ac1b1035e29d2631c68f246e135a5e4cdb9179210046db4c5587fa33e260ec3ef213621ec06181e2966f318c5bf4b31a39e193a583ce99164d27c680f8386906b111c32a46cfa37a1afc15342fd8d822cda14bcb07052e1b3c2c98b1884271afc57641c983922cc419381c90a8a24645438211183a07242a2811305fa1aac1608a87064e084c62a85191069084e17e86ab0392151408982c104222a1c1938201106a18d429482130cea27c25f8cbf303de07d45f84a0d941a2a4a0e4c32705fa072471e8cb48e0b2564491897712da1c1444b4d1792a616544a84d0f875a2eea653c2c10b123162263c4c701be120a625cbcf0db92ea61718f6697372e6c11482231a392e6e5cd821b1751072619382fd03920ad454382110582316435582c109a641fc6f78f24958b3a745624bab9a662eaa0e4c1c90ace14042a241c9864e0e041c4819d038202c46fc82fd150e151410882c10d560724096830909a6490c30a839f0b0634d219fc33f1895328e2c58566901320245b14ca1823e2962633c6710cf1315e6078b6307fa30340018c6702da315a64fc87b21363ed2636cc9f19460ff46534c69a4fe4a046504c6798ce0ff46344b698baa31b24bacb6704322da23a7c74f12e92ee652c8634974f2ee46c984011b212d262c584e58b1a0f3217ec4e505fa2cc6316809889cb0c9c71a8327150e0bf42c685870b16044c08c81831fa60e24864828d057219d433b8b45222208042728cf5004237bc22b911d0b5a12bc7a9490193ae3bea47fc5d30be90bf619382fc9013206410e8bf485fb32a417e433f8816100462242fd950e240417e85050a890bf6480833f0b122cc45d3856511fe047c08b84fb05fa159447f84fb023e14fc2c1836f0b5a202492e85cf0c422d2427b838b1a1e0e940e88d4d0c1e186c33a8d849a1f37b48048fb490133c0440442fd83ee319417e8634974f24042a285011c6525a668b8ba290132e9c31a44f79c8a25541c04455812a392219fca87120213dc2b28589067e2cc468786210be6160c47f811708aa0fc46e881d11011115648084f70aca343c2f988ff09f617bc31085891662358422a89690cf135861c5890109ee343c2f985890b06188459889550cea24042b288ff022e14fc6a68d5587e603040984d4d8b5a074430d8db51b922f8c6e58d7f044616ba687c9010b120cfc5a28d0f1a8b013c1e84d0f89ee18d419f89010aca162459888ff023e080427d8def0c1a3422598c67713ae3bcc1c444f79c660cfc31689010d622cc400d8def09ee3dca598c62d16612e466fc85891d9920265c8880899571b044a1453f995614fa19fc33f1a1d253e4a486c1129d308665c83868c03155c610433f867e0ad486481db033a07040768efc88ab160c2c484551bf20e22174d1c105d10cfe0fa81ef12020ad463290c903b6135c0ce8cb91bf207047cb80ed04da19e419f860099573d3465548ff91fe141a69dd2b90de2032461e4d339a662ea42048d749a67102c2028ba49a5f36548ca86349a3f444467a4d179ace10046b54c3f987e253267ac6510ca601ec30c437985620de4126834691bb237485f8b9d044234ba46ecd6111ba347a481cb9d1aaa10046a6490199ea2a1a47dc04d07a5220e48089031106322447d4d0f8cae076c19f82e69a1307445264d01a322094a67ac54505ca32d2603c4711f8d2eae67a8baa90a311ec1e6484d9a66100469b4835809637bc34a86150ba20802410c9430d7e2502404c851109220d44108809180e213267acd77080e35f2631cc6319f92afe68c8c2d04b6356a557caaf157d33ce5d58d7b080235f2662cd891b0e0ff45da4969a0120e923cfc9690f3d32fe30683e0997302d405f81c0996b0b0462c4c6f84c646225d3c2c10d520c3c1b38b08956f08ac11482231a2d2a765cc8b9b07f22e5a3cfcba71751186e54e861b0f3e2ada5d3cba507f22e9a4b4c969080e10046b9496992d235e2177c04d009e0bba610c54112bd182e3058c6f18422f02655c5530a822c3a654d07b06660bba646cdf907e50ba657282e898a331446cf4c89821a32061d691ad20ed31be86383f91775318e2038cf698b30b9c174804b039131465e183fd1b51313e1d689251c2d311e8c68b8a98873eb48c7907e987f1afc4a745d79fce175c8ed4c3b88ba118c6234c1f8aaa153c52f46818bea1a3c283434d8d0213ba167c267090508560f7821484830b3c120834d22ea0af2170c1f707820b8233fc2d70cfe1aba5ffc5cd18d9261e00d80668827017420948f591ea24240f4898697fb04348d64a6f82160b7a45cc10d021e2282453c1af114d0b8683282e10bea1a4405047eb917206bc8b58a6e81b7036c3f540138916004a599c0d917fd232e06c8bfc83470b7459940fd89fa03f20b1c1a302c5067e076819e900301bc400433f867e232a608c1830a020492220c4f708810a6614c8650834b0cac0d24643804e190a18dc31b05751df613d877c980b49948ad407d853a01f2600c0d7252500560c8801480270644009460781ae) (ReplayFast.packedGroup 6 0x162427f85010b5a28fc7be85af173620244498ab7112e16fc41e4897927a2e7a2d7c5ad0bc207fc2d7881916be224444b8595111d16be2d688a51126303c5fa8c0d18ae06c41c685af0c3634524a7c311071213ce71986330ac20c4431385e103fe1a9465c88a91bf22e3c1b3837d1f2e16247798c1109e613fc33c8ba111e2253c629908512f1314e634813906e12e8671d8bd4971f2e3c10b819b16812e3e012914091e32e844784ab799a6088c5bd48f1956e23c45c74c458d82245a5d0c225043608a45d04c218a323cd25fcc89902722d4a5eac217192230824f0cfcd13c217aa5e7c4d11e250cee0a5833a95a32b4435585b0979b1f14087914e97931b043994bad92f2387c09841a585920d7c0d2919096bf321409c8b9e96ab09b413881d50c492d36062823922e2078a5a0d09d02612b761b38b408bcf1a3c3498adc85ab133c82790f905aa1e5c3e385e6881b0eac2068754969716241e88506968f350c6a3840115392c268128ade85fb0bf45a3453d857e14f2570ca750472091c6b0864e959303dc8d148f58bc223d2561ccf50caa129c0314aa9864a410a25ec3b70566111c133823f09792a4600f80b9026119f633e89550cf129767218ece945b08e468349ef8d7e32ba049d097012607024f6c0bf018219c22a7c54f2271187e210861e93471854499c029233515562aa8d3291af2a044999029134514f62e3853c86970ad4261834a906b229431f47d58eae3c52392cc53112518ee0ed8629219231940ce8cb91bf22c2c3388fa68b77165c46b454b95523a92277c3af09dd11062208e2689d70eac1fa44d989d60f3a220c159150e333a16ec1a716110ace2ed8834822b045422040d981b23a82156c2b516950a460c68290854f1afc399427d8a960b620acc27d0b16056435f85bb169a2f3415381eb0d5a453c53e83af021e297213ec1590d7e16ec1598821179a09f416e81eb0d5a18ec15f905d14f909f632b83cf047a13620acc6bf0b760acc5a6827d02b2162c1538bcd055a18ea13ec6bf169a16ec15982b50cae3ebc119827d0b0618ec5e686ad03d638b4362914d0296473231dc6c5147909f6153827d179a0ab635681eb07ea0ebc8a7427d85a6248c3928a2d03d60ebc86e41599f5e09f46c68075011e0ab47a387d50d2218640ac8fb689d743240ed8df901be41ba26cc35f23223aec6fc8bf886973e9c32c9162855b09144f7834b22a6129c15644138752104a159c6bf054e1afc5a68a8709d6162c2dd8b4d0d7e18ec5aa86c5179a23ac03f84d90f961cbc3a191331d160aca26cc6c50c763f3426c8b390c522b0a2ddca87229113ae275863b0b762b244f687cb0e86043c16f49ed9f9a17ac57083ad0c522a422ddc4eb16aa2f541d7810f21bd13ae48b89f3132a279c1d790590f921e642a783af09d616ea4f0c9e1075e27b25aecbad07b92d3641082dc8fe3033c3f8451587b6145258dc3db18892aa60228dc2953749741b98b5f0e3120864108e26840f13c487c8206904318bc06647fb825a1c62066c0cd0aae2b0a38cc3cb077a310a066c6ad013218840668da90e321afc55487fb0d322c6a3fdc6ad0d7e1b143e2914d0ff628f238cca9b2321033641082b51b52208451f80cd0e322d343568567024a17d4906809f06fa2d725a6c0cd0d5a20847be8a3f1b5204941bf856716991c6635688210ace36a438c80cd0572379c51f8b5da29a3df460a40cd904203347e78e8711ff456447f48218c4237045ae80cd10420e225aec0cd23ea208665c8df91d9a319a312c35f198116c63809190819b49741b985cf019a0f041de83cb231e41fc7a6862106e603342e783bd24ba0f2c8c7907f0c4a16c415a86750c9e424c06088211b3e04c2410c675232a0dcc1de83cb06be09245fd45b186e6173c3128b3b0caa409c2e780cd06e60ef492e83cb231e41fc1e086ad151215942d846258b06033606686ad1b09185e3128a98819b18bc35680cd0b32185a066c62106e62a24356856722b2173c5ae80cd151e16c646e8bce819b1ab42cc858f11a2173c1b9915916ba16c4544856706be46442bd8fb50cea19cc46e882119e62e9c4818bc9019a0cfa30bc5cf06e60f3c30b804921923aec8db82f105f63bb26e5c9eb13be274c1d48f3085b3044483982d90d5d372607382708533091414c4dc7a4b6012413e4dc58392389a6e1cadf028602d41294dc18d5a16626dec7ad0cf136ee54386409427026c84b8a129b732a1c7134afb8a0a0bb2547ca8f15f536de360896e9b532b1c7134d9f804e00945988651062e2ecc1254d9389f61d9a578c07501622bc26c8ceed1a69362633981d09b0f395474184829b0b18bc54c4d838bde41fa6bfc0210046177a6bdc4c3086d35e65ef826c983b027404d8019183935d672a8e0f04d935ce43d909b0ca5241644a894d00fe24126b0c4450189353690a8d4c8c7f18fc65b4d4da566194a69acdef1ed5085610a802a9a67153c5154bed8aaa2fb268fc4391e650abe05a82af05262f9c136847f0cf1347631481c8897b12f424142e981420b9c0f782e89a0f2c2c7d34d03851e347a62accb907092b1e31781c88a732b1c29c446d80fe11b21d2c3a500553036606923100053076059815e815f03dc0154031806202ba53ac2390ca10e9627083a4917729d445d81b711d122ee53a88ba9263))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb040ee8e35027a07bc7ad4063862a29da005c31100c6024c00586a51c6a3d6c0f782c10271018e31380630622024c0058e351eb607bc112813504560a3c0fa81e502120b04352813d060e32d408986b70ece14d418f82b114950a3e18f8a5e845704d4188800b00c6024c71a8f5b03de08940fa81e502120b04352822b060e189c35b8cb50a6a044c2c3876714c20c7c158828f140e2922158cc81075a23b453f428f863e293a115c3110d4a158435b41358622002c0318093026a3d6c0f781f503ca38d408482c10d4a24ec4a983ad0a9a13c43cb87c7200225cc14783070ece044c65a41358622024c0058e351eb607bc0fa81090582018c3528135060e1adc29a8cb502261d9c11586c1128632044c1422b8d82256209ace351eb607bc16086a50269089616086a5039204e682a862b0279024e31982b10016018c18886a50d6e189c29a85e1056a076c86481a511520b5404983cd02720c644f589d3075a017411241398bc20f3415a8319081a273c4ea89cd0b8e0ebc3b48139044b0c445db8225043e08ac27b8ba481270d9c1b282b5097e3e9c21c809316a910e625f8fa70cd608e47cb8fe30bfa0f3c12180a3009e131a206c6c113e628541d690cb0f921e6427890f90e66161c50042d586221adc3138535081a24ec488895312e225dc08783ad0b8e1a743b482d5129216144b1440d988a32ac18886b70c4e14d4360895913020eb4174d1e12195018e005831100c60b0471a82e900520b043528e3d026b189c09e40638d4a0c4409a800b05620c4435286270d6e14d471e90c90b0616c4454843900c6103418c8a0a881b0c644ed8a1513f210342c489e680c7018c4bb4439862238f42c185ad219210e4360831913a628144fb87a700ba0f6c5ec858b191910e6360893b122225744b8891d12c6171c15f859f179d0e863618b10851f24ec4a98c4f12b9002e319800a83bb0b041d081dd05d60a3c208d1a31c8602fc09843a185823d6c71a811902263c048d141358abe1ada005c13500161a9418883a10d6e189c21c8411095e0c7c2b085350bc2292c52f8a7108960eb47e68bfd116d12be21c8311063e38f435286b70a6a189c5258a7114c629dc7e687c10f3a15442c18a6688230e8418884110582178435286b70ac22fbc225c2c11eb638d45a289cb03b246c2208c00b0d92294c0058135074210e41888e3d0d4a1adc29a86270d82017446b8a8114ca1f043e4869f07b61e743b784110b7a145221cc3110d4a1adc29a86270bc2499c49d89710b8e3f343e087c90f721e642258953075a10e2225c62712e20b043528e3d12ba1a7c1ed85ff0412468c08b828f05d510e64fa84f08743002c158c2b106323a32158d26705620c7c18c89c68563244418a892a84370c7c18c889e826b0c440f28f5b0269081e09e811709f638ec8d141358016178409a41dd874204f609e8c91159104f618781dd138904d647a86c91149018e491898112da258448b853d1285002e35285e10622002c1608a8703920a3c90990552345002e719831100c6386400586270c6604f41c490fd0e5238f410d83110bc238cc319838921fa1ca471e81ff026a16342d7413d8c660c44313800b00c6386471988a9027a38f4103821b8b1a178429a831104362b740ff851d0a420ac433a86771c42161c2578439063227843e087c90f9a1e6450b86c11b950ac61888381061223c210dc77f03d2086c0f589911d1e26244c685a720da1f3a103c311027a38f431985e103fe04d42c683cd06b217ac3e487991c6622a45cb8e3d1c3214d4352851d0a3235245538d27040e3d7c69e85870d764752103c36f070234b418487ff1a3504f671986330e5104d62f0871e8017018c70c85e103fe38cc10390fd0896189c31982b10cea19dc3f281250ac204f43238319026a14740058b5f0d72282a005c51d0016225c5cd85bf156d002e0058216827b158409285e103fe14d409e8f7d0a3a14845af81351106161450983cd06b220645a3888891071ae4382413599c604d464347e58bc20c4471e86270d4a15b45d64647824a1784452889303d208a40d8889916c9112e65c8df921e9081e1888207071104f62f0813d112607b44868e8f1912242a103ccb91bf2189c03186710c660c446fc82070cf104f644188f680c717840ff8e3306220694313863315fa018c2c68add0b160f3427982b10cea19dc87e92551c42078c252844b0c8e1f945cd879f156e225c09e85bf153a28345cb479f83d2086c0f5879f13111f962f081ff0b5e1c7e45286c11629191e719818518223d7c028864689e72b741c48381037a0d945a64063862206942798e3d00c60ac433a81e3025e3884222844d0b1d191e8c791de8b5f17841e6835919b204f45cb406380c60c441c4422b9a5a08ac5cb406389e6018c0978ed480c738cc45485e103fe16bc47883111c6618cc31381a515fa13cc65c8df9040e22a471e81250c6e17840ff836f0d4a018c09784db1f2e487c2c283cd06b22fe438f8b7118da23da103cecd01da1f92031c31109e638f40d287051bf238cc45485350cf224f44a7912100c6163c10383a7098e191c610494f86220e02103c1250bc207fc5af8d17124a081a49ec5e10d8222922d7ce33062213cc313800b17a913ce31381a50c662bf42f081ff1c661584279894f0cea19dc87e92550b06) (ReplayFast.packedGroup 6 0x4942c28159053213a46388b6718ea088436e40cd8fae3f3c1238249059249348c8835f034a173c2cc8107247a193c1a3866b0c5e19cc33a83850332206c7cb80e508ea17d47ab80cd0b66058426f879f0f9e23747238c4d0c361ee419f825d174d03362c28583184a033454c856711ba145223acad302c2309438041079f9e192c92687d7204646442bd8107016e2a342284107a32215ec92687d720463f3c12482c91b020d7c08380c108a218bc0348621193e16242388475034a159c68441078b9e0b240838ae11fca0d1c25f47d79f9e0724193862f24ad0a669168299141e35644c947cf8c5e159214cc97b141e26da052c5cf205609141b98299014a371a3e0c7c113a207245ed8a468f9b042c0d890748f832a943e087cd0c5a2a7a3e6c7cd03d624e23e6c00b0f9a287c3e7893f15411f3655287cd154a06943e047cf954a1afc3138aa28f9b1b0c52347c18d7e2a8a3dcc9031a96102c1ff8b988f5b005c40947a393b63a2c51244bf8c5a18bc04c807b2046115c22885cf018602dc0608a75097e1e8c8579002897f18b43178099097e1e9e8c990ae897f408c22880b708ae0dcc6ef8821062e1e9c2e7807b018229d4061862d0c5e02644688d570496320c59d90210a0a12fa3d3c0b70b9e01ec0608a75018618b43178099232642bc125802505963b3a25fc4bf101223ca25fc89523ba12fa3d1ce4115a62c34228479f8c5e14fa3cec1f903e200aa3bdc54f0ef51dfe69f81308e9b1b044b0473386323aea152c0df2369086613b821921c906be06b825d1e1206bc15244a18dd61e3c25047299dda185238fcf5b163d06de45281b70d7323d448489c903ce2682323c8f10fad185e1948fba8c1b013c0248ea48c03498c4d145ff977e2f142b58b788b9b151432045258a4a07ec0ff91110096151431986408b7716ec3d18b128a4b18bc0fdc5870b9a07ec2c680990c6a2d140ff85d5247a072422887ad24010f861f7860d1bee14941f041fb87ae07ea2e6c62d0b9a07fa2f3c6c115011736888804b039511ce15a826d0cae3e9c329847317bd0c4e50e8312829b1d347258f27029916f6243845d0ff912861fc84a08b771e8c58345b18816100c1108d8e8b5f19dc13845a78392294a2cfd08b08a1154672a8dc900d113c605a8f4a895b4384628445598722d5c1fe8c3686ef29444628af913b10c96029805717790c8e24c84971b550c7e1668e248437162441041f38b5a0a5c6da41c78d16179a09ecd67092a35ba09cc64b0ce104d664c8c9507f2325a005c13d043602c405c800b026a416c689813903e60db41608a9117fe17348d8831f038e185c1bb431f908a0c9440841f38272188c0054139858204f405e80bb017202c400f831121020db47674135843604f4188802102722aa4817400b827a002c0f98135108507ce18f8816826b002c09e8021062204d440b8139064a21da09ac00b026904f610d8311064604f47ad8e35009607cc22a84ac864704f410d800b06220c8c8b644119f623a5c1364323950e0724158c2b1045504f609e86210016104409e86270645135e2f98f5a8823086c2a281c9150e04f4160831105620b5209ec21b05820c4409e8f5b1c6a044c20886a509ae166427844d78622086c09e8f5b058238d408984110d4a002c0e4862f034504f609e862f09ad04f610d813d0a7b07243204515928225fc4af89050c022c6a27bc1f71eb504f626b821b06221a941608e35027a07cc7ad44d78436135c278c00b0622081c191c32312f60c7c53d420785821a9404982071c69135e188821b150e135c0f7800b0272068a26bc1c90582002c1888bef0346131e2af8e32897f226c65e889b1826316a257cf9704e10d1e8138c91068d0c5618a85f483bb07741c144558ba210e2225c5950b750f2600d81f9079202441b99006887304b4015440d8ba607c42fa43d38d1e459426b431d97a6428218ccbe517cd086e667821b0f8a0c6436e821b801618b409ac21b026a0c643608a10862b01447d6421b94060c644b741359b6e25f2005c1350bc2086c0108017062227bc0058f5b040222046328fd4860f045c650421b8016086c32042d58d522b2210dc1350bc20c4454381c9056208ac10d42b18c5213da115c5450456246409781c905821aac187836516162a1c5fb8545042208040ec858d1ef60b048f691b10a5210da147c2b914e908ae16086ab025a2a1c2a281c9042231646c984d30c763c82114d01f0705086e18881350a8a002c4f7821b02262b74098421b8a8a086c80f90c884372a1c5fb85450392084416085e1040244445a28bef08aa07642c488f3236646f403f821b14fa160c63e85ad052e115c112c43b1891086e32a85830a02141418e4135801604d43e241dd9daa0e0209ac00b13de0c6436e400b801617841888135003e005c0108f5b040202e403d807500f21a9413686b70c4e2a4433a89550ca647bc6bf8c20827308942a24135826a178400592630162005c03080b900ea007c03b8139024e07740e38af1043620641148b6283bb002c00b8139026a178493180b100c202f405d807b0046008403b83111c66077482a83d318ca189c10b83ef11e219dc3cf822b0a3a44d2115cb9b017a02e42d98897063216f441641dd9c66414409cc00b016202f405d80b9062238f4841413580162054360881e8127)) (q (ReplayFast.packedGroup 6 0x31c00684ba80bf10140748d6b0916017a006c0df19ca015c0748d6b0916101406387890f0a39d40d980150f6e003466183dd084b142438041b381c2357406e8ba301d235ac05b827b04ea35c46ad864b0366114c014838b01461f842fb8302836703846ae82751ab609ec6b880dd174603a40d98d6a82c703a46b58d6f091612e40b18d690736109461680dd01c22e8c6ae827b04ea10fc6b88d5b0f121ef436d81b3811a11dc3078d650c8e06ca212cd6f01d235ac24584250dd61e3c21f44259ade12e40b18d69073610945d180e71aba09ec13a8d711ab61ef432585851c0d10960b18d6901d235ac24587311aba03ac67284250266322a398c39b080a09ec13a843f1ae2356c3c487bd0db6116c102829f0fb11b760b68cc2884b3394059842482c703a46b5848b01661b743c487870db61d743b986e302c6357407080eb01ce30b46728ba308be43bc6458425827e35b429089c482c703a46b5827904f609d46b18d711ab61cc46168425113a0d8c2b4856b02d2058c661473181ba2e8c6b8840501d235ac1a78d65006611740d9838f0d0e0ecc113863e8dbb10140748d6b018e12d422f845d185a35940708d5d04f61b7225cc0e91ad635bc2458009185a037406f843f1746014c67280e91ad6122c06387850f6e04fc66190ad1ad910fe20280e91ad6017e06384ba801303a46b58d6f0916101406380b7016a02c40048ce501ca43d45d18d5d00a600bc20b8d69073610fc3db8cc30972017c84386df08c61e3c6b280db0dbb0d3c6b844b9974602c432380ff0e021aac29085291ada185409d8c8a887f10140748d6b018e1e1425a80db08c635c4212c34f1ac9105e5d1802f00a6357403680e91ad6122c20280c7016a117c3f884b5210e095412c87850c8e356c3db806b2006330c1a18d62801301b40748d6b1ade122c20280b50972142420b8757002a014c00080091746039c6ae84251ad2117c3f8843f04aa097412c86371a323e8c6ad442580a62e8c2118dec882f10140748d6b018e02dc3c284b508c6117c6b28d69082e37b46b6841b084912e66b7819100da03a46b5848b080a031c25c8771219e1e142b484b508b6117c36e44b9880a014c5d18423109d10160748d6b016e0fdc25c8d6d080a0ffc6b28d6707260fb439885291bed1d4664584491ad11cc60748d6b097235b42028d6508162e8c02183ff1ace0e4c058918e8dbb376c6b444b98dba0fdc25c8521015512e636e80b71ae212e46b28521082d12e63988d6f01d235ac24680c7080e2e8c07380dd01ca35746168ce508c6198c2df84b88e631b741fb80b70166146c1f6802721551b761fb80e91ad625a46b383f91512359235ec3950f7a114c1e88d5b0c6e17cc7f08d188cc743a47068d1889330d3c6b3444982d205b466180f921ed03be3078d5a81d303a43398d7081d303a45d180ed19ca11246b680ef1ade06be099851d1796322a077c4491ada06bc0778d5d0cb203a45d1805301c630b40768ce5016612640c890911cea10bc0ab905f016e02cc2908f3882af2e8c672813319162714284852102ae359a298c13f19c9112607480ed19ca109609f8ba2883f107c6fb4415810a020c12c81692026356a0d7c0e9174603b4672865d082a359c24b80ef1aba09ec0748ba300a6038c616806d01da3394063842508921bbc3718531035d19864e28c8a8a63013c01785f30a622d1412a80851f16116c645850308e906be0368ba300a61dc439886ef0dc6357432381af1a3111260768ce5032206346b78449198514c61e8853108b643bc6454415882a14840748ba301da339432ec13f1ad9186e8248e8a8c272d541c045f9835234a22d4c0270b0611422bdc88d021624322bbd18f1cfd0d363cc834c8a2b09d406c45118466347c2b944bf9f2e0f3a1ebc3d702f23aea251c545064e2a1c63789f081270ca435281c9065a18ac2638092865b07241969054893f127c450810d139d127e45c810b117d11d62f983cc889b25344f281e7135111162a0851087c715fc9014357871e11841868a73010506ae24f81aa867f140c58f433180363d42124c24906622e241ff8b8a866310042018d108493342c5c2840b1a19091e32e843e831f15a42d6417f820e0f5a0adc5671532326a0abcf4307c6368c2fc8d64820f46447e78247059236041af81070c96055c0ad81a11c41056e33c8e6b0709055e0ab8107089a2ba20abcfcf020e192c92687d7019a07fc1238249059236048c8835f034a18dc1b7800b02ae162c0628485094612942228159053205e40be817f02b62f34643417f979a31e20adc331050e056c3ef875106ae184c0c78ce082b70a1c33186610d7a17dc6a783470bf23482062ce23037a0312083c2c91b0246441af810702ae056c33582391c4236fa0adcfcf04920b2491e834706be041c2c59191249a1f5c06681ff034a0cc41b7800b0b1a05640bf817d180a05e414c8485067e348c6a98d411856338c02a828300e6056a19fc48506de2f3463c8c7f18e2000c62f828700e601540adc18f01963e0a083cfcf249a1f5c06681ff23220d7c0d283310016041c70e8ab3232614242b485830b0a15dc0928159053213a463c8c87190a3b143da85a8820f3f3c12482c9247a0d1c92687d7019a07fc1238d8123220d7c0d2800b0c9e19ac574815b0b063884062838501ca) (ReplayFast.packedGroup 6 0xc14003400d800e02dc05a80b11ac600ec616800d19ca03948068ba31aba09e428e8d6d00ae064c661813b19160b247ba4057974600bc0368007080a031c378864703ae013c2f9813b04060b8c645400d9ac600345d18043001a2e8c0738d5d04f200ec616806d0a12001c20280e91ad602c42968d67231e015c1c58b5c8077037406f8ba319ca003628e865c800f036c6b680071746003461680df0a6100360038ba301b635b400680e91ad602cc01d8d65027614ec6458d670a5a271201dc0f3016202dc00680b50076339480680071746036c6b680e91ad602cc09d8c8b138a03dc297852d0a4e3bb430a80311acd03ce00680e91ad6116c22f84631ad235941ca920b243a001c5d180db1ada02c409d8c8b009a03cc07b861881e702cc058804d01ee1dfa01dc0071746036c32e400781b635b4006840501d235ac06380b301ba03946168ce50b8200ec6b28463000e05a40b8816d1916330c22482bd1ad215a424387d51139001e06e8c2d01d235ac01d8d6508c6001c6b380e71aba003420283630dd61e3c34b8d71084614b4055403b800e359c00680b70726106c1f0400781ba30b40728ce501b635b400680e91ad602c401d8d650086001c22d845f1ad20e542be920b243a0f8c2b48cc302da06340aa815101e61d9c29791e482ab1c0c3c786cc800f03a46b5848901ca339406e8c2d01b635b4006840501662ccc3c487871cea1dcc37190ef1916055400383dd0a1227120aac0dd185a039467290ef1916031c059808302c605a40b6856901df0af4661403b81ca339406e8c2d080a03a46b580c708c600e459987890f0e1d74371894b0076020c2738c8b02d2445a06dc00d01b6359c0aa8c2d01de06cc6b280e91ad6118c0738d5d080a091c6b886970f0e1b8c331424780ae03a46b5848908c60a446b1824722450a460728ce501ce35740368c010dc2198a123c0e91ad6118c1c6848900ae10142b48247198615fc6b4876d0a122c5a123c03901d235ac23180e519ca039c6ae8405018e05b438b829108de09e407980f509ce358c6458427007e048a0d9c42b01dd00c66ae8d1900623a7c87441afa1821e42077c00d016e03bc672851d2229058e06380b321de020c247875082ab003406e80df01ff3394077c1af1745036e00680b70a36108465f8fda801b03a46b580b71ade00342dc8d6d00be359c21080db01560fcc3a98df481b7108428f8517152d017e05980b5016e03a46b58d6f0b7e33947cb8c2d01ca2e8c01780eb1aba16e46b6840500be35a4077845b08c6036c6b28d71072a09ec07f8eb90c8e17cc2148d4481ff35ac2318d651aba095412e82591a32356c027911281df017c6b480b3016a02dc0748d6b0b7e33947cb8c2d00da03945d1805301d63574245840501de095412e82591a32356c3078fa31ae218dc13d877d1006166c78e878c81df02cc05a80b701d235ac2df8ce51f2e30b40728ba309161014063926d0fb1017e0748d6b0b7e33940758d5d016602d405b8f97185a03945d1848b080a0e4422f805f11661b943708e750eae093c2c9843c80bf03a46b5845f080a031c05a825504ba096468c8d5b1f4618dc93a400d81d235ac6b7848b080a058c6b3800d185a017c67280e501d62e8c6ae802f002635a422f84170fe20a7c843401381ca2e8c01780eb1aba004c0748d6b0916101406380db096a421c3c386470dc61f6412a825901dd036e0758d5d01ca01b402b80e91ad6122c06380b7016602c422d846301b242146b28d5b072a424c13a84530c6e036c3918e710db61bbc0188195009e330c07f877e81b70e547f08f771a31017e009806d00ae03a46b5848b080a031c05b819101b600543b286ef0f0a017c73884b51746116c22f846301ce35a46b28d5d008610b435e40db802603a46b5848b00d62e8c0738d5d04f209d46b18d5b087e1e1c3b986e301b635a41c8845f061a10f466185690686059a06dc0e91ad6031c05a864b01b243a468c81d51f46028c12a83430dba021a06cc45b08c61ef41ca8d6480d703a46b5848b080a031c02f87890975017e20280e91ad602cc0588e75027e04cc6b68c8b01ee271428486ab0a32199c4898d650716140c30a871e8027015c0748d6b091610140638d7100be357407580e719ca2e8c0098d690722117c25a81550f121e1c06d8773048d004e6b8805f1aba039c5d180eb19ca015c20280e91ad602cc03587f70f121e1406d87b10cbe036400941578ad2424a06dc405016639d43fa80d98a1204cc330406b974633940c8806d01d235ac2458405018e02cc00a87650f0a39d409f84b5026635b422d8c8b02ae013428183951d4d017e036805701d235ac2458405018e02dc14e827b01b603643c487870f0a339436d86e300d61edc07280311ac6330c5d18417005e35a407f841508b6118c3808d65061648ec6f791fe801b058c6b380571ade10140748d6b01c2037c6ae8ce5001a35a4039805f1ae209ec06c405f9ad20e4406f8ce501c2357406e8ba300ae03a46b58d6f080a19640d9805f1ac906ce24580330b7a117484387890f0e0554113875d0ee609d41d9863f0d0d017e6b4807301be33940708d5d00ae03a46b5840500be14546ad405f8092038406e80e91ad6017c0188267222500c65d1864700623462006c00d00bf1b7c3c7805e801b03a46b5848b080a))) (q (q (ReplayFast.packedGroup 6 0x14643558cc3027a359c6b7819101a200bc0b6800d00b6330c1738119240a017c011807b0b1a35a41ab85ef07aa3592006c02f01ee04c4284806f00a6000419f80131aca3d0c1ab87631cea00346b4405f9bde18547f483a31aca0d5c6b4405b80b2016c02f8c591ade140c2ac905f1181017e6b38d6f01ee0cfc0098121024a359402584e70ab22a0c1c6846f118a116c220405b8b0600ee62c8124802b01640d6813f1ada03fc09e80071ade06440998c8b01ee0344029800100ee06843808ecf0a1200ec616806d002a05a40d8919302be404c2b483691ab6433c2d182810eb635c43c58e7b094e35ac4b48d6908be12d201dc17b00b616140a140158e0214642848d6701ee016401780151ad200ec19f80131aca093c23090c28077142435580771ace0b9c6f7804b125a3fa47908d6520be09543f68f42802b1c0428c86ab00ee03dc845861505ce01b43808509034203dc0298001067e004c6b28f430ec639d4006c6e30eca0d8c1398e6d1ad5001e02c81ad027e35b407f8d6f032204cc64580f701a2014c349868d0d22001c616806d005e0c1416482cb0582358c19f8d65002600546b3813d0076003466181670b0e3df2006c02f1ade0644068816d06ae00346b4403b817e09cc4bc87650a12004673a8f42801b01ec0a38d63005e35bc0298011006e356c13f800c806f01b412580a304aa35c404082870e21005607b852102621c0405c8cc302da0d5c6b4839b242a37b430a861f1a32028c0e78d5a802703dc19f8d65005e01641fb905f080e14846f68d6b1e5a1c046b48bd3198605a41ab40119986358c6b780091aca0134281812705c60b0c8e08d1907160e540e783dd1ad2356c3b1856b0dae1dcc31b84428013330c6b1802f00da35bc02983571e8635a473a928d0eca356c14391d11ae1001e02c81ad027e35b407f8d6f032204cc64580d100a60024003400f9ace01bc6ad827f1cb64a3437a8011001e39d4393823707ba09544b489ad20bd00260d08cc300de069c6b180bf008a01d46b7819101ee0b2416582c1231e04bc0908127071605a42c385030012356c13f8337001a28bc2b58d690736359c09e905f0da5003619b806f0b3a0cdc037815306ba39942d040099ac606b4125825504ca099c6ae83870c8e0dd430389290b26249a003c04500ea1a4434680ff01ee25e418282c905960b042bb85090a42358c0958121024e0e2c6b3813d1986140c08a806f20be0f7473a928d0eca356c14380a31ae10006003801319ca000461680dd174600240b4813319160b040228e048013001c0008c2d01ba2e8c0708d5d01d235ac0068d6f0916004c672819100121c343538d5b03c2040405a813319160b2416080450496022c0904009800230b40708d5d001a35bc0098ce501d235ac00388cb06ea039a000c00d1ade004c67280e91ad616fc2458405018e01b401d84b50f0e1e143c586e30e1a00244658083000200dc01780151a322e8c7078d5d0542021a004c05f1916004c6728009016605a40b680ee807703a46b584630076359202fc0e91ad600346b7801319ca16fc2458405018e00d40b880db1aca00ec3df8082807700240748d6b016e116c22f90931ad1004e0068d6f000e02dc05980b51f2e03ac6168d5d00d6322c00986fd00be095412c803b1ab6330c0ca81e1049605bc07a814e80bf004c37280b3016a02dc7cb8c2d01ca2e8c017800901d235ac0638f71116602146b28d6908b6424a009c06b191602cc05a80b71f2e30b40728ba3001a35bc00384051cea04ec6b681012282015c2848d6700be093c009406b816602d405b8f97185a03945d1802f001200346b780070d1a1a4c20280e91ad602c407d82611986065403580a903ae0b8c30a838b040607f42f085f304aa35942318f710ebe0eca054c0b3016a02dc7cb8c2d00da03945d1802f01d635740748d6b001a35bc2458405018e191c68c82051a76097436c827b04ea1b8c6b88d5b1166021406c8d6880d703ac6ae80b3016a02dc7cb8c2d01ca2e8c20280e91ad6012c02686471a323594102825d1d3e3dc2004c0e91ad615a4004806b198616140548c2d02da05bc6728c8b01ca03ac6ae80f3009601343238d1904e2359412e846311f103ce0038569001201ac66180a9185a05bc645858302d21a443468b928153003400386930ad201ac2c285830b02330c00481690162037c672816b191603ec022924102520b8c16191c1058a113c2a5406b801205a400380b3020a0b240af400981d235ac0068d6f000e01ac67280090b72017c6b68d6700af04042909140801301ac67280eb01ca015c616800d1ade03cc0548009082e359c009c0131ad103ce06380e91ad610140068d6f091601ac67280f3000e168c2848101228103ce3ad878b097501ae003806b01cf0c146b140db88c61efc1b1406b801a35bc0748d6b0b7e001c05980db11960dd46ae80e7174604fc08081311ada14840358d6681b700346b780e91ad61014919870e80af03a46b5800d1ade122c00380c701ba038406f8ba31aba339402985bf03220c146b1837504f2232c38587b10f6e168c2128cc2801b02cc00680070d221a344bc403b800e1a443468693016a095412c8056801b00346b280e91ad614b46b3851d1ada14ec01d8c2c801b03a46b5800d091a122424c8d7080af0d146ad400d801a) (ReplayFast.packedGroup 6 0xca417384f703ca07bc01982b70c4e18cc03486751fae19dc57b82070cfa2a4c02e8521006f45bc5e340318062472457a403194c2254c0f5914f0c4e453c719801513560cac4a982b5219200c413588a9204e191a01ac3330aa100ce5308031a29e00c41958388806300c4005914f0656254c71988a907020d4400a89ab034a28ac54981c90ac201744f5812d1d163fcc39c8b6f0e8a042c19c88cf04663f42018c633229d00be0ce923e802b453c8e4895322d2297c12a801513d6002c0d2862714562bdc8ec904914f100568b48a5f002318cc0e4400f938a04c40818506801b10647174009893a107a003c5ed20f10006000800719ca00445d18009033635b409d90d5191500260038ce50002379c0068169001e30b40088ba3005e0324029806d001235ac0038ce50ce619dc6b88d5d04f6005404086e10dd21cdc154836f1cf2067c0c592791add005612a825904ba356c0fd8d18802300040348009086635aa007c00719ca0614008400d801210bc6b5400980220024003818519c90026007800719ca005480f8c8b00122e8c09d800d1ada15940cd8f0d168100260038ce5033604c400c8008801b001c6728015203e322c0068d65027610a46b64015985a00346b2800f002a00c40b48c8b006a1424067806d0962001c67280011bbe2e8c029813b1ada148428c851d1ace25a46b7813d11a635a403d839500663c346b18577032e09fc0278771157e3fc2019c169185a322c01a86ab000e33941449025006600dc1be8343206500de6b19131032e00da019c28902d230b46458035000e339466181951e1a358c89880368063001c672819b1da900560968509000e33940cd800f001a35946168001009a377c018801500ee01e403d8cc31ab635a40198169037e04841be91ee80672e8c01780cf09623fdc74286e51ae239d41a78d6712d2093a018cba3005e013428484b1072e0e641ca839323da35a46b3896920d2381200ac04d1e1a15da007c00d1aca30b40038ce50002377c5d1802f002205a40078d6d081604ec645901f002a142432183931ad2234c6b34015800e33940088001001a35946ef8ba3001e35b409d8c8b02ee330c80f86ab0a12013407b840b02d230b401780531aba033c03680150832359c4698d6900f615dc8c780310d1e134c29384db01fa135c6b78bf117e649dc0ca911108b61df456184c51ae100c603d8d67009a14cc30a87670062116c9054015809a05a46168ba3005e005447d83d1023a13f422d80830dca1b6c10286010c8d003e000800d1aca377c258800719ca003c1fb89690726015c29083f1038e37d2007c01102d230b4000800d1aca377c5d1802f1aba003c68c86471e123a7c337400f806600440068d65001e35a403d8395009e10a42f98f7307a22fc48a89062801f00440b48c2d000200346b28ddf174600bc22f8487001d00ce0088169185a00040068d651bbe2e8c01784b1000e339480f80f7009a004c28485230a4214647ad8def1ace25a453488d31ad100566ae8c2d0be6346432382711481004e07b833e802300040038de719c9003e067926d01050036000800d07ee101c0348ba2801b30b423183a70962001c672800f002200347868012801b001c672800d08c6033c00a816924da0d8a00ac00719ca003423180cf096e1e3c0038ce51e1a358c5d1805300da3b540c586f7050e19d46b840139ac601dc03c807b209a330c6ad8483066e20da008c00f174630b46ae80330eba003c5d18d5d185a00cc36d82050c8e39d42318039074e12c4009807900f6356c6b48483002209641c78849002a1fc41d88d670a9210846b6403388c61b943ba87890fb243a434b825504b234646b88d5b03aa183c14a824d1ad218dc85440139746118c01c800719ca39d436d82050c8e0044645804b002600546b3901f0d5614a46f780af17523ada00acc8b000e33943338509203d004e07b8c8a8023001c6728109027635b40088d670842015c2909141004e040c6fa83f080230e3433383b30a1217848a08e35225d003e616800100d210d42118d6d0a76359a006c48d091635c48338d6e801300040304007800e2e8c0048c8b026e35b421a800100d100260038ba3000239ba003c1ad00b204cc09f8c8b1ada03dc07f8d6f000e002429081310e020b540608cc31e3648541f98d651ad210742b584911ad500260038059035a04fc6b680ff1ade04cc64580f701a2359c09e801519860034004803b09ce140c2c18d6520be00cc1c6800f02422f4c0228c2d02da0d5c23784631ad2116c18b8d6a801f00cc0d38d63198601bc0c880d100a644a417381e5001e02542b69005185a095413f816d1d91003e1c6803300de064406880531aba09e460087650eb239d41da83dd07be143428787e9066a18f2004c1a7017e02e46b7819101ee03440b4800f05ce047400885190a461ca400440118ac61a94187400f834e05a405f80b91ade064407b80d1067e002418786a50a02158a004c05920be35946b18cc3027a359c07b80530a1214642918009185a01140078767204a02b2006c01500b206b409f8d6d01fe04f40038d6f032204cc64580f701a2014c09886ab0a1214648d8800d185a01d4022899d1f5a00448df8559150618d2008c0751ace0b9c6f786651e4209a47f48d5b1aba359482f80110eed003607b81312362)) (q (ReplayFast.packedGroup 6 0x40c406a812d07861d9a07cc55901ab03cc01dcb690ec241fa01cd07f16d200e42ac855b0ec100e607c86ab022e41fc2ee85db025a075c01d81090b9e17145b4800b09a609543008b6d20621d9c016804d007e011408d858904de070c7be86490c9a07bc71e867705f2035401c87eb057604ae07488a70362227a01cc05300722e2410e8cec80731624284812b1756339c60c80390f7633a2095c055043a2d3c5c68b7706e22e0414281932219014e6588cd7182e2dec66d8cd319ba064c141805281ab002c2c481ef1002070c44380d51962335c66f8b7b19b6334c66c8ce319ba064c141840909264ae206ac0c9039a04ac581840b01a907365be8b8d170e2ddc5c081cd09263da20f7c44103860cbc45d800119ee33545bf8cfb18360874230894c83af134c82287670236075a07cc12d0d56045c83f85cf01f1078655589d914462ad43e688c481f3134c30090310ece01141e7403b89a636047db824501f200ec30a826e822f078426991ed0bb617741608b690142045c5728df1016202e405d903118ca0db484082e51d9d07860e585cc83af41145e9861506d604820eac6bf1589074e74580a8839f25ac4ab892114aa24520dfc6d704d901ee03d8075148a182c42441b583760e120d9c2f7071100be1c0802f071106b60c283888343108c87d41718a1220f42cb8170833f16340924151821e0ea42a6903482931d344ae403989ce067c0a481510362068401c414981d207ac56b403990022e0c5be8b7717122d3c5c3803900aa073484f838f02921b2a0d0c21d0342339c60c8cb319d6428c2968cf0834304fc617419f86e208740cf813f19ce30642308cea833f35dc61d8d7c82a305440f588c88337318410e8b64832f17cc02785fd03fd05ee1f88e2f214102be0bd8685015d065686b8f631f4d062e138804108c9060645286c100c105ee1d7892509dd05de36080e482e70ad486486130b120602093c2c906f2049a0b8c59311c105be49a8975044e0884638416da00a495c637416b83ee0b9a0b4ce0d20f63eea06acb031712102468240c9819203540678b4e81932e240648c2282cf222c259889082c7013c790415582aa058c5db82231abd058e10f89fa82bb14740944155998a00041108bba82a70b0c6f982ef1dda06ba0a8c5891145053e36080a8828f07ac16f820f069a1d020a1c1eb20f904f62bd810d021e2212003c04d17a604840038aba825718cc5eb41298652081a02bd25d00ad049e0838ad08233462c6c34115a46e29d2002c0e30009044e076917e810b1a6404241058aa6104a081c29b055d03fe085817281fb15242f183af15090346160830f03a603445fd40fb8f52133c2a48a5a81eb146479040f3865638f2077c5f30fba0f3a075c27d002903a68a580e59d1a002c7198e8d01ca18b450185d911521ad431989d3122201746088b6f01d2277c1d58bbb09fe0f32074c5890b1a082c00a40e7909a2e52072c0e7140a03948a48a090c5a18cc5018911114a07fc07a80e90caa193c81386590cea282c34e85fb07b203ac19581a50c8e261c59840e9a29228243168a0301ce28144c7891120521f2c38e81ff114a002c31989d301ca1a442ee85db01d203bc14e805d045e082419581a523be191c70d803d01e503a607a9149141218b450180e7140a263c48890290f961cbc38e81ff114a002c31989d301ca271c151825f045a08c41198d7301d2194a07ad149141218b450180e7140a263c48890290f961c74452800b0c66274c07a89c70546470a07ac0e722922824319862d001624444e98a03140a263c07a805d0e3503d6077829d01ce4524504863310f6263c31681ff114a002c4888a0501ca082419588ef0c8e395432580f380fa309a077d149141218b450180e7140a263c48890290f961c74452800b0c66470c4e940eba29228243168a0301ce28144c7891120521f2c397871d03fe2294005863313a603944e382a304be08b411882330ca203a633986750b62231a072c0e5140a039e8a48627141103968a48a0901ca18b450140e58bc23a3c8a48a09131e282c746865b1c3202a411a883481b72a1c1938e350422149456e84f30226186414740a586be190202bc0570149036665181c281a30b0c1a3830909ba2aca029c0530e2502be0f585eb20920b6a054c0a90c664572056cc990d6a32b2054d15d0c5a457405480af144202b44e08a37001624740f5805d01a232ec08785890029034651b86271472270448e81eb1c6614d4195800b0df21634458810b05be051439f81ad0f8e43248148996815302a451d8a21146e289c1d580af1382002c48e81eb0bd61f243b7862714721bcc719832b0a6a384402e8015081e38f41ed8a30815f03440e480ae81a3002c0e48a1b123a288419480d9240a070c373805d16fe0ccc06840d98652288448e8a37001600541d6805d1fae031c5dd8e0d01a341ec30b40c786521a94160835b1ffe0baa057ca1b0d8e28ea056ca1b0d8628f2054c6bf1479029e08588e8814718b42cc40958266325a043c69b0f29021634e869f1631020e2e885f4810302ec05e867080d7231451189d91cb22aaa030c78312fa26e40f38a1080bf224c45281b50d71016e0f2863e80af173c05381f103f20574227802a8077011407c817b024100ce7b38532802b00544a9914f1356002c01889eb0582) (ReplayFast.packedGroup 6 0x24c06d40c5858246c2049cf5b1c6a012c0058fd70d4a18cc0b48e3d018e024c160868f1e4203dc097852118b2182c0c384f10822297202ac2c1001621ac7a480c505fa0ca428581cb0d4a0424025862d0c6604a40688fd702a605a471e8e450a6a00040ae812d0a3246c42908c590c2a3c843b385c50746163412a8187030605f488d80db0c162c0422a8cc50ce6035c6d6832300aa03860c6819119a101560058cc504ee01543778dff0dc608840aa8f81177d036e3198ab9152a1da454540c9805a04a2062c6c7018a041c5438211064e3f3c1af84a30d560342062c5e714e1021e06486ad11e6162c35686410d7e032412a86ad010e05fc4794087818a150c06d800b0d5a1b143e280a9162207b404340db8016031406482550bc21ab454383270422080488880211f9e1afc2a186c5229a036c0548b3d0ac62baa062c2550bc2389c0628a870422080401080e0818b032435688f30d7e0954713817f00161ab48a481ed08d61b143f980a9018a0afc2a38fc50c522ce2064c6c50d7e002c12a85e10d5a25dc43a864101922cf482087c70ff20444070811b8426438c58841118d8a1afc4bb80c9167a172435682550bc203a40ff831b0882044408bc589229d0386543832701b3484c11540c98d8a1afc4bb81e90d5a190443a800b04aa178408380a901922ce434c90290f961f1c3a187f91d161abc0748a87064e484c1158aec81931b143568641020e02a435f897703d2002c12a85e11b2a18a411981c901d207fc7168441029616148e640c580161abc33f867b209502960da80c481430d8462a409186ca2b2a047cabd04d501ee15a8319219101d6754827080a7098c6608c5504a500ee01485dd0075012610181d90077090c0294033856a1cca016c03b005a01d403d804700661aac26986291b2100ce2ac86ab09a62c142c1804b1bde012469a83e7006637ec6ea8ebf086d012626985e91fce04b40978df10b65011e01d807b019200b435584d31bde012400c81f50b06011c2c5864115d2059415a8b550aea3aec65c90b08093032429e84d300f61aac52b803b8b16012401d85590b1201ec03a802d0d56134c2c18505206241fc06c8241011e177c00e839f006637546fd9186811f15641f585e9060e375490c84368077162403d8075005a1aac269803b160a41fc2c583c3025a40c452c80e080930324024879b04d50126818811b00ea41fc30284d31bea187406480a1005a04b452c804904ca3a9405286ab061e04bc8958ebb22f5012608d807501420bb4064802d001609c401e8049011e02440448583088204ac3d38de70b4a07841c284f1022d04ae3128640823701ec0648634822f22ec49840d981b2152a050c58b025e03240168583057a028400d80451d4a035605290ae814304b4818807b019201d45dc407b80ea41fc06a9031025a174462180a10b1601ec17c812f0ba6032401685830f4e3a9404481c10235035603a8d8280f718bc27b807520fe17442e984d30a260324016800b025a16242c58583047601ec21c87190f3a2db401a80d5008a05cc0f740d580ea41fc2e980c90ba2002c096858900f610e401a879d0e32162c09784f71f7a086c290831501120704864837711762c0203dc017016202f43d690310c72132c2f8807a8193032406a807520fe17c481887fa819303542ad8075005a1aac26985890b16160c2828e3d20fe3bb4070861d0c5603243068b4a81c3177c69a80d980362c2206ac55b00ea00b42c585891f7a160c7eb8e3d20fe0cc42db854b01930be43d340758d220b04166807501aa4594064858b0ab604847de40c98192190486482f11d7503562c48075059a0b2c16482c1005a036406a8559160a162c08b812081b3162403a82cd05960b24160802d0ab6045c75b8fbc81ab16242c582cb05920b0401680e10406045c46c80e105820b24199926300ea160c064800b03c2035406c82f102373aec19740e180160b04164802d00ea160c22081e101920b2c7529031007a035413280e101b20ab419740d981b2432445d40d9966e2c04278890081ab0b2c16482c1005a1aac2698575258a48d45ee40758b06162c06a82cb059a036403a802b07260eec269809709fe1aac6fd853281b300b416482cb1d4a17cc165802d05923a94160820301ab0b2c164802d0c19032601682c9059603242c481170ab61564348916501b20ad406a41178b1618347de8e090a95032606480f98b16070a064c58905960b24160802d0192162c65c86d704062b7a06ac2cb05920b0401686ab09a6162c2ba8cb9258903260648589059a0b24348802d0b161c642fa82a501aa0dfc65c81be81ab1a4406482cd0e3217d42c4858b054a00b415a8612819331942c581c480a7194439a865480770ee4582402d8b1600b417a8e3d060a04bc0ee864080730b5c074402d805a156c2ac803a805b035401c907f0bb6173c2ee85c516d2045c00582550b163ef42c1858903860e9c096812f23263edc9289031005600b41e18049008609c413786490c9a3b5c5b684851d2e19dc02988870fd604ac10781eb026e04cc5ce40538192014c07c811b0336059c5a78b7d16ee2e045c3805503260a0c22f8e0282cf087409d8cee82372f5c0e6840b182a059a07ccd11171204ec63540d5807241fc2e785dd022e03e47de9251007203e47de84d30d56)))) (q (q (q (ReplayFast.packedGroup 6 0x4e202bc62f0b0e05742c282b518ca015c32b826d00f60ab40aa81f903e217bc3108cff09c23ccc227877880af015c0888673158e161c2c1862d2192057408185850062054c33583410ace0494063411185f2057202bc15f219205847d3858702ba161463285cf00ae47ac7da81110af207e43bc41618b0a160c2c3815d020600c40a9415f8b0a3e9c4eb85871de5057615a85870b0a076c75d815d0c5e0bcc33c80330c42057c2d58eff0b9e0bd4612415f856a161c2c28ebb02ba18bc17986790c4200cc6f3909700ae192c592415d8c5e16142c380331d76076c56382b518ca37e465c8ecd0cf2188433890090b9e090c6f380df079e065c0fc8e57074904461e7847d0221055615a8d790cad054e6608e6111fd05160858144823b18ac011411b8c66008a07ac3bd010503864048c0f16c630542018bd6819b1afc030406fa32201bc06640cb8d7e1b1c3628a770d7e032c07086ad0d8a26d404381a30aae18bc52640e18d5a1b1400586bf019626d404381a30d5e1a648c240cb81c21b1400586bf005a005407a86af0d322ce468e80cb01d103d6016854e81c31b1400586bf0235032e0879072800b001437b40c780162a640ad8bc309d2127c22084752015015657189a9046a28a2011c0230b4d00de2b2802d0acd008e0aa80c7004607240058ca91c6a00dc7498b00806f38d4063800b004632a430580371e52115201bc0051c6a057c08e815301963d6c02580c70016008c65484ad0c160c942b085670c5a03d412a862702fa19dc3398e4302ba01546628dad0646038401b827b00ba39da07ac6ab01e9057e71a80c70016008c65484ad0a0232d20a9c0c70016008c654860b02a6329c2784153818e002c0118ca90c16163427840c782a618840634153818e054c16086a91dda057c16080c702a62bea0afc8fb05d9054e35482c11dda0582063c0230392057c063862d013236a445d815282c3013c0d7415f82be031e31a8329018e38f4103415f8582439a0a9c1c903862a2476182490a0a11ec85c402382a6009c1cf801d0582008c01486fb073a175c6aa415382a60556194853c82a7054c79682c10a5200220a9d11f0582054c0aa90d70582072431a83ef02d636f20aac6271fae14841f841539bea180c30892a70642069c2948130825709940d640af875e07ac00580ae82531d143d2814b0a223e92088c40d06e63302086c14b18b903ee03686c11e05036e01e818a819b44bc0b0406d81b62cbc0368633155901b6086896d01f62cbc005820d0fe61f0c39d806d164e044450081eb1d1632dc51a8b2d020e1f6a036c00b01f62cbc0868111140201b406688e105b2086c57940cd81f60fdc04c406d8222280407d8b2f021a002c10687f30e760fdc0f28e8b146a04a40668099006201b2088c0fb165e0fdc0e48110825303ec3e841118d8e29b207dc62712da01743168b2712da044450081eb022228043168b2712da2cac07d873f0f8e1ecc3aa83ad15aa162457940fb801603ec57982df0b16042c4704111801604444d7862d164e0fdc0648329018e3f5c0b48d0f15e504463168b2712da2cac1fb81e920521f2c38e8743001608c41518a6d0392069450091d9146904362a98b2081ff192c24140fb92da002c3198aad075a043c0a340db8d8a2c8203ecd2500fa096c69540d183d6186c8d240cf9b4231046d58db31ee2118c06784a0813f1b04074407393ca22b403f8992800b001435f80050d8a21ca037cfcf232208441938545222205b4332826105a101b67e78c6f01423e8a018d191019a0d7c1eb82c9056a3aec0cc8df91de619e43108302800b001442388410d8621ca002c0050062036c008809f01a203ec039806f00da37342b888651c66156c42f406d9c6601bc039806d0f521eac3d787a10f021c243a580ff227604344358129025604442ad880b1096163442984b308d104ae2688593088a069441941299c66157c0d28838821b04a43158e33109604342ad87c0825338cc039806d07ee0434088855b1016163442984b308ce0eac311885c8223215c2c5880c821b38cc2848561034a162c40340fb9c6601bc413855b0abe20a441184d10b263a6c3d487a1088a189c43540d19c6614d47d980d1021a201407d858d104903ee719853500e601bc8be83a90e5a208c318882e81a301cc03780fb1f35027e719882b00160344430855b10b2043c04f8fb922750346005882b00de034442c81a5107644ec3a4870701fe162c40740d1a076027e0d2883a8063001443788670062218c268806f00e600442b980e50f5e1d2c89d8071834a02a2018ce330a6a0cb42ad80e50062043c7d9400581a206940888011025238cc35a86b10b0a161c037806d00e2002c0028c31183a331a002c5871b9e001405f83670642487a002cdcf001601bc036812b206e027c190815f11aa487c6048005176504ae037806d1eba386c271801b02be027460441298c5a161c71985850d6a43240ed807b033a002c26c806f00da44bc133815f18110446008807300e204440728873015221b489d87470fa619147d0886b0c4621a2088c1110d8220fa088c62d02221b04418411180e601c489d87470d821f4c43c8f9d10f9036e360887e81a321fc360886e818b0154049cb4305f901561038e3d058201542c68c5880ab3f5c06285c51c6a042471e853500aa) (ReplayFast.packedGroup 6 0xad403a80a502ab0be41c440fb834618fc0aa8a6a814b01d41bd82b50c6e196401881a30c76061413683cf00b708cc02d40758c6e18a484b8ebb056a18dc31480a5018603040e0818502f209b403a8d00814b3aec63282b501f602940c2829504d903ee77f8be6807300c47e7919106be08f475d80391bf2066425f401f803e03ea0dfc01f0da1029e00f80a680ab007c02a4073803e01ca0dac01f039d06be00f844c835b007c8ee41a5803e07ca0d0c01f0a71066e00f8296832f007c57f4193803e474a0c6c01f10a9061e00f88708307007c587417d803e2b620bbc01f112905b600f89c282b3007c4c24151803e2072091c01f1365045e00f89be81ff007c57340f3803e2c62071c01f167d034600f8a288197007c4cc40c5803e248205dc01f12ad021e00587cc80df0d0c8cf4041807a3c3c0208eaa80cb08a42a2401f80de162c00f858300dd007e04380bb01961fcc39d801f13de031441081e500c903162c4806e817736a400f408795d2389a037c01f1b52007c4f780a30c5e05b2032c6c50155007e35681a30016007c7134039a322160c7fe819900dd007e06587f30f86007c0ac8065003e056406587f30f8607942f28683007101960f285e1064e34747e680c4803f007c169806500e216242c680d080cb16342c4801f01961fcc0328e27020e16140438cbb03d61afc382408785a60a9a032c4c30b12007c16980cb0fe61cec3fc80871c4e0ad433c834b0c52425c4f688ab038232ec6fe8ebb03d60d7c48f401fa292032c3f987c3003e32dc0f28db8803f1ab453e80bb003e45246e284c3010e162435685631b72054431480e3098603cc1338483018e0192079cd4d1aea10da071ce0f04c635ec6ca8d4c8177452404385e10d5a05a432040b981e604b430c401fa292371404385890582178435683a701c618a40b4858500d603fc010801f017202ec7a4836d208a40c410b8ecf0b1a3b5408b855524522fb4605877b06a6307a08bc0cb0fe61e4c87c885a81ff0edc1df85890b1a04b4091821481c716240718585074e032c3f9879300d643e43568116810f1afc04340cd8b0e01aa043c0cd01fe032c3f9873b0016178404389bd020e266c0bb80611d1626520bbc0cd01fe021c4de80cb0fe61f0c2f08a870422079468186691f9a26ea066c0ff01961fcc3e185e1196e079454380cc82e7160c03540ff8bc203fa0b8c19d202212ba0b6c0d100e1044e03884a90226182a0b3c3a900e105560f281590346493c0f5815482c3157471940c98192008a0a8c447059e0aca0a7c05d00e105066d08d9b0ad6332208ec1ed05bd04160e8843700e103ee50c82bf14850326170811d019103ae160832705a9039635589a481a31ab436287c501d64532036c58500d70584316816700d605840b6802300e2163403689fd13ba243c3aa87c90ede05044f4810501c901b60b080fb034a03440a7806c81a301ac0b6858d001601c415f80d1159a05040a88aee81a30584035816d01f61634195800b00e203444a383ab07ea079447e812b8cae04ac1e740d182ce002c068416780d616340b080fb02ce06940b68023001601c43138b2313fe28cc4b38acf03d613aa0b6c63302c105ae2a9807082d32a1c19381c9056a41141584049926601220a0c58b00d504d61d6807080d703ec035816081e7137c37d824300ea11e422c406b82d201ac092816d1c6614d40d2832b001618b43198071232605c40798b6f00ba259444789510282246a079c03d066645141e7872518ed01ae0b6832b1c66002c07984c70c5a01ac2d6806d00e205a408581730b7605ac02e81eb026a41ec3f18b9482e7140464e406b8b5a01c4035888f11be01740f58bc5066634e20b8c10b021e233209acb6f0342462c741813482db01b404f816982c218cc0b4416182c231f20b5c95b12c505a60e480fa82cf05843168c7c82c31afc036415f8c5e008a0aec015021e03a20aac957075e25320a9c21d000104e6066829880e32934313807102722b02038ca4d0c5a169c526807102ee276a038cbd7155e07ac5298aaf149a2f5c00591a50f961d0c74580710d82054a038c0711499054e0d287a282731b0455840ff933e021c47340ef8a3a25e2053c0a701d101f6692807d04ae30d201cc73b0d8a00e2071c6ad03bd02ae0e980e880d705c441e844b11b50196238867880af19cc07f4053856e492201dd1a100630ad402b862d0c4218bc05181c900a619e4018803b0b1e03bc01b831d032a019201dc031056a014c33c862f014618b402b858f005a02ac01d8065806a00dc6c48a4c8077188415a80530cf2425c2e780a30062015c2c7916518ca00ec1e980b3016a01942f983bd079e463c7cb86951d760bec8644031856a014c33c803100ae01ac7f1808d228e0f3c2f9848280d7319403280a301223aec65c8f0480cb0ad402986790c5e00c4051862d00ae02dc33584ab01c60f2403280ef081a48d432b81e500d637e48fd406b8392002c0ed860b06a2075403540e397ce48d404bc01b012e01d2029c62f0062028c15a86730272103402984f101c602dc8b88be71f6a094a071c62f1d9a038c864405382721034339803101460ad4238847f1f6a0f3c029826c81c719cc3178057056a3b342658ebb01c60bec1788b550b3e3ed209cc0a30be611f41e74111807a0f3a063c29522e2)) (q (ReplayFast.packedGroup 6 0x424639914f0d9e02bc0d1859924822fac47940179b76029c00b81df002e19042a28109005601d400a81230e9e060c05884cd0346484c01084ec80eb46a400b86410a8a042401586c1022e056407980b10a6e068c90980218f2e1f1c81480750125005e320802b016202f4010801704023d6a05ec0b10c8200ac06c8a8681632b1c32040a7864e1902046c0a30345021e3a284cf029604a407d408381a2050405d85fe810301540394079988e2e2406e8b8480ef0344035c5ff018a016e6d58ccb0ad6369202ac055177603146cc405580e202ec5de405381de325201bc0370d5619048c88fcf025a04bc884806b204a016a028cc730d9e0144479804908d901463e281ed005b00ac6394009801218b43208009005a0144029805507820f14544808300ee01e405880bd0c42061c0c681510102464426580930072053c06a40838ff6002202ac4d3005a1aac004815f00a2162c58e80530c8217d404185d300b6021c5828fbd00ce0152043c58b00a200240af812d0241014e004815f0d5600b42698b1d153501462c580090c5e00241e5801d003619040af802d00b6014c1b980510daa011402a8fbc80a700241e5802d0036190402d801d02be0ccc6cb81730b123ef402a85cf1662241c029917080ab16240b982510116034c0438c4b029e0152043c6c1014d015653e8b6b00aa2dca028c3cb00360dcc12880511d8219dc625814f16a631ca028c15f0796006c1b98251010e1884049801d011a0144065867501aa053c62540d594fa2f845d8865b0325032e046867921361404082408786e618842588589035a053c043808da3e23bf40344087810e2e5c5d78b59035e096c01c8122810f0dcc2588071010e2d445ad81af22e60dc2043c4630d9d01ce6ce8bc1019e369a004c6ab005a134c00480fd023e3c845438009004615647eb8640801301cc71e855b02e6162c355802d09a6021c0658009025a14cc0d482f922120d2406a84a50119035604680c30cd6078a004c4d3005a01cc2ad8e3d01962da4355858b014238cc004863307de435c6de40cb8d220392043c0731c7a0bd404380730ab6162c35584d30d2a028431385de81433bb418e408780e6156c2c584d3003600a4198811080e7190404380250036134c01685890b1602743558def204a05cc7e7808900e5021e01681ff010e162c01686411efa016e7e7810700b6028412640878b1200b42c580870daa0d5451f92410c8223cc0d98c4b0f8a042c0b7407398e623cc09c8072810f162c47980ff0346021c0f687c4810f1624016858b02e631cc039c1a300e60354005816d015206c408580cb0e7a0472039c14b180601cc03f808702f904463198b4a81ff00b463940fd8d5600b426982c100462c140b182ec81f70cf453e40f1875e068a02ac43b00a900de320803702fd03ae253890681a303ac6d740cb9c7205d4065807f01a103be5b780cf192d03ae6d9856b1999039e0df818281bf2ca4071859301e501c61fc807081bb0ffc03840cf87fa01c2062c40100e102ee20380708173153403840ab87f601c2052c40b00e1025e2a0807081230f6c038408d8ad216ca045c56908ad02262b4816480d7136c03540858be6053203dc00b015501d6075854480bf06a4077405d8036183202dc107024d015e24e8f6080a700ec547404f80e207fc00581c31512039c02f90d880930eac038404799f21ad468640418016049409e8c94807312cc038403780561902018c1c900620104088402b806600ac0e480710062068c0058567153200d401b8c93024a2dd402e86ff01763efc1d681e5194a0f3c24083cc806f00cc0158a990ace00d400581c900e200c40d182b50b0e16345a4806b03422f4402e86ff0e9e02ec61f8fbf021e45540f281b51f5e29f2019c5830056162c02380390b5a066c03581c900620ad406d87c5001601c401b853f00a601745f1402b80b629f4019802b047e012402740538e9e03143e68176809f319451640338066012606080bf005631947a98f051d7500ce015805b14fa319411c811508e63e9c32985db0b0e163426084508057016c53e802b009e3ea403d8327056a09b40448fa900f600cc1358c65006215d44998049225e17743bc857908b1013e01882b500b629f4632805300ae132433c8649048600ac03a83cf01e206f43f1805b14fa014c01882b518ca02cc02b84c90c5200ac12186790c9201d407881bd079e44bc2fe804f018e02142c18c9318d21b3a042c58f005a04c203ac08b01be02241c4838505f60bc434a87ef18c6163a02bc0dd0315014e193805b14fa319415a84c90cf202dc00586290166409c0638243048a00ac32c80930062068c12a90c9150e151406f81bd03ca05a47ba85b5010a071c2fd858107b2163c0cd8b61019d00ae15a84c90cf202cc632805b14fa00c42c485851fc60234029824300ae12f400583bf085200ac2fe82c7064e02e40ef81a480b700c40d182b500ea130c33c865901223f8c02d805281230ad403a80910182025c0aa8075012216346fc40978b1a070475d40918c5201d4261858d056a19e431b91f91d7627b40e040758c5201d47d384c1099218dc63282b50016024475d81db064e02945f381c11972066404b90b0814b3aec04980310346172431b82b50b16161c0c2806b04da08cc07d865b032e038c07e80fe80eb) (ReplayFast.packedGroup 6 0x44461402d800614d435a8047188e033c67b402b8d92000c3168b350056012456d8589005900ae0018011005a002400b80e900c618b459a802b12ee050c0a786f90b1623ac45e8144805b000c00b80e90c5a2cd400a8977021e00da015c09702d62c42010ca610023000c71986b50006008471980110a124142008c0030c66000c0108e330ac200c40088021005600b45e4815c805b000c7198011001600ac01081250a6a00b401780ac805b000c0158011004204940058e33007600fc5b786a3017600b464a85171eae1c840618c770372054a01fca89086201a40338c95193202dc00e807107de325a018c003006205840a44031800600443168031001600ac010813d024a07fc0c08c768063000c3168011001600ac0108125027a432401882b503b641145b7819d020637e47798171193226c405d8040806f002c09a8146805f415c0768de700571634001801f0c4e18b400880211c660f34005802b007e45140dd81bd022600dc0ff8933030a0ad40ed8195220a09b40668081052639b42ff802f028100de1e68036807f000c008800b0c5a00841e690c9071207fc8f880379a6200bc5ca402b80060044005862d0042007c1e686271c660794095806100560e0c1c48ee323e20a3415c80cd007e00dc2ca88a4807f3f740d580808057000c316801103ca04ac030800b0042007c1e68e33228a044c452802b006f0f346d08bc5005f053c1ac402d96de031464b400f88f6003a015c595019900860018e3309fe000c719802121fa1ad42c5802e8043000c0b986271c661ad42c5855f0012002c0c78021010237b41f983f10182009c88480828043000c719855f0b162e440018e330d6a415a006c00d0281005e08d800280230044001400f8b96000a006c5ff019e016a003c0030c66000c3168003007e000c003858b00120ca418e8017001a0fb4060800e802f000c2c5800700120ca418e85890c4e0fc483d8016801b000c00385070b1638cc0e18589001a3dfc03480b309aa0134022400d8012141c015800e800f000c0038e330b16070c0b9858920c213e42828e4b1e4e012c3598085006e1a44006803b005a2a248d58089004100ee3138002801b000c0048627001900de27c8009006e37d400640378006141427c804b0d663bb45a58043000e162c71980090b12021479390610386189c0168701004100b62c482ff05163c1c5ee4007800e000c004803b09f600dc01d8009006a00b2026cc0d182a02ac60740378c4e05ea003c4f9000e162c01b403b8b12141c2c580070076012c01982ab009a19dc304404d8652000a01dc03b0097000c01fc6a50d6d00ee001803f0a0e1acc01d9220807f007c0118003003e141c2c58007001200fc34486a10bea012c6f080da809704145e983f0807f007c283800920f6041401f8df5060100fe28380070b161a44911401f8c66000a003c0030c66000c00e8009000e141c01f801f0c4e0fc2003c0030c4e010c0034045800638cc3764007801238bc2c58006803f013402580450b5e0412003c003005a1c04019805100321624098817313ae032435281a7020a1adc00390af074e017417a801f0baa1a52028c589006e04144eb800e806f000c2c483d101921a9405082f50d6d00ce3168002805b1a3c345802b12f1007e0018e3303861c04005818f003e459c1d0816b116a011c03c80c51a21007e0018e33012e007c05480e9005a042c086402d916e2244471831311c900ae2c484f913ae0412010c0e10dd9007e2c98944802f04144eb89c4800719040018589003e18a4001858b0d9e00840d18017000600cc09c802d009217ac3e587c500fe01443a1892f0072478c03d40218c42007e015801f002e008401b8ad30096028c09040378006162400f80030c5e026400480f507e20084049924101ce024400b8c7318961f140f3807f1851008600181730042007c00180370d0200dc0018009003e063c06f862f18962a2429f814f17c500de00180090f9e007a010c021020e0084001801f02e618bc00b8e4123e6162407589071aa234ba010c003003e05cc00b8e410146162404591c714fa000c004818f01be01fc11286ce803f024c0018017006604e40d185c70006162c0058017034617943e587430f8a29bc47940178006002419382dd00c9000e8a7801f021e005c3e28003229e312c01086cf015e0232010c58d0007005c0928002803f005c3e24003802e324c47980170f8a453c320802b18e600841888c4b03ce0b7c3a08799000630cc00f803703bd007e8a78003099e005c3e2802111e60c4400f8591014e15bc054400380da000a00fc8f3229e008432080170f8a0c440158c731896079c16f87390e8a000c00f86c100ea02a464281ff010e01b200fc01f01c640e403640758d821aec054833b00d9000e05880bd0c8200ac03f8075000628fc4f140758c8200ac639914f0d9e01fc0019061147e027404d91c7003602d41258c7b00ea03c205ec64100560d54058807f000502c600b8c9280ff31cc479807f0d9d008600b8641005600840ff80170c8200ac05880210a56324c005862f02b502c6320802b0042005c05181fe814f40e4360801e8043005c01087c480eb18bc0b3402198961904015802103ce31ca010c0210b1a002c00b914f191e2fa2010cc4b0016005c0108bcd18ed008600586410056))) (q (q (ReplayFast.packedGroup 5 0x409c135805a8027012c0068049006a012c00684310026012400b8009001641ec01f815d007201a405a80670036085c8a291f1007a011400c8189008e01f41258051226100660068009002e2f2200ac00f0006012c00680490012002c00b8015086200f48f8907b023216341388679007e031c03e8898802b00cc02580490016005c0408b950cee00445bf805b08fe09c2007c00d025a000c0258017067e005c005804b08562dbc004803300920f340ae858d10a2010428e89368007012c0068049029e012c006852100b2012c00680490012002c00b8003019e031400980150266003c029812d1fe646fc69880330cee09c402d400f80960124004800e802b004402c804b00920024005800f0059000e006804b0a3a00cc006800b009601240048003002233e400a8d9906b2012c005804900b2002400b8133033e03ba00ac00b002233e40258049002e0fa404a4011825e0132001c00b1b56016402580490012005c009808107d20f3464b858d0082000c0ae400d803e003402584ff0ac10036025801100ae01542b0800b0e0217e40b9800d0936005409884710b51005600580550096004402b85f90e0215840b9800d0166301a008c05500961584022800b00220054012802905960fc48d1808109ea06e2008c055005e1784022800b002e02fc06183f301022eb4027866d0e56004200ac2170032071c025856100aa00bc2f080450016005c380801d004e040418f801507e23edc2c5801101010076380800b02624794060817307e6020453480768033012c2b0801300aa01140058019003a468c1f8869101020f1c380813100be05cc03580c102ad0156034806701660064098402f806600ba027c01316920152023c98b021e269a001c5bf00ba0294062804700050046008804e80bb01e4001405b802206da028c01100dd01360088e788093157400140458d4a000a021c01114e1010600881c2806f1ad4001403180222a02017c01122d900560018011004a085c8af909c8027007c0058013001200bc6d880b902d60052017c00b00260024018802f003e1484039803309c9004e008800b002633f40178bc1203e326409d8db101f2007c2b04013803e005c005802f178204fc0998db11932004c07b80811d5a14846f68701138a03440608173233a0fb2018c011002e002c0178bc10386049467e8133193100be00b800b005e33f40188db1026e326407b87e70012485a018c4350006002c72a8c3d005e33f483d8a8900ce0ccc03491f11932367400c8d37016a02cc6c5813721e636c48558ead02621b943528da71b66142428c8e750e2a0e3424a83e5043217dc0dc8000805f) (ReplayFast.packedGroup 2 0x84000c007006e00ec025800d0a42003c0198003009600340248509008a002c00b8009066607fc1928bbd17760204339867700222f1c5da8b7f092e035c13d851d0a322f140478191204e0014000876b1d65002600780330006012c00680490012002c00b801500262eec0408b9506b219dc008864716fe)) (q (ReplayFast.packedGroup 1 0xec00086c10061000601780030002007c09a80b905d1000601991bb000200ec00f809f13e6285409a85c70172170c00089f321f2481c06688ae8007) (ReplayFast.packedGroup 0 0xf802300021b0c01540018002000c01d80428007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28628 : (runProg 6 (evenMask 217) (s28628,get4 s28628 0) p28628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h64 h75 h76 h84 h91 h94 h110 h112 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u27 := (R u91 Z1341 91)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s28628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z913 u84 84),(R Z5396 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1825,Z6900,Z1825,Z1825⟩,(R u116 Z2640 116)⟩,⟨⟨Z268,(R Z4732 u127 127),Z268,Z268⟩,⟨(R u7 Z1145 7),(R Z5646 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u110 Z1968 110),Z7090,(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z5067 u84 84),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u91 (R u75 Z1377 75) 91),Z5784,(R u91 (R u75 Z1377 75) 91),(R u91 (R u75 Z1377 75) 91)⟩,⟨(R u110 Z2175 110),Z7457,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3447⟩,⟨⟨Z689,(R (R Z5186 u84 84) u127 127),Z689,Z689⟩,⟨(R (R Z1654 u94 94) u128 128),Z6784,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2347 u125 125),Z7633,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4208,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z976,(R Z5525 u112 112),Z976,Z976⟩,⟨(R u116 Z1852 116),Z6939,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u120 (R u116 Z2693 116) 120)⟩,⟨⟨(R u7 Z305 7),Z4940,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1184,Z5675,Z1184,Z1184⟩,⟨(R u71 Z2013 71),Z7146,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z487 u76 76),(R Z5113 u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1412,(R (R Z5822 u112 112) u127 127),Z1412,Z1412⟩,⟨(R u75 Z2224 75),Z7498,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3519⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z5241,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u65 Z1703 65),Z6807,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2418,Z7745,Z2418,Z2418⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4443 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1054,(R Z5583 u127 127),Z1054,Z1054⟩,⟨Z1895,Z6998,Z1895,Z1895⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u71 Z331 71),Z4994,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5701 u127 127),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u120 Z2062 120),Z7316,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u12 Z565 12),(R Z5136 u84 84),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1485,(R Z5859 u127 127),Z1485,Z1485⟩,⟨(R u12 Z2251 12),Z7538,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3569⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5333 u112 112),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1752,Z6843,Z1752,Z1752⟩,⟨Z2472,Z7803,Z2472,Z2472⟩,Z3775⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z4591,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5616 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1931,Z7069,Z1931,Z1931⟩,(R Z2848 u56 56)⟩,⟨⟨(R u71 Z363 71),(R Z5035 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1316,(R Z5746 u127 127),Z1316,Z1316⟩,⟨(R u121 Z2126 121),Z7408,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3372⟩,⟨⟨Z647,(R (R Z5164 u84 84) u127 127),Z647,Z647⟩,⟨Z1581,Z6727,Z1581,Z1581⟩,⟨(R (R Z2290 u76 76) u112 112),Z7584,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3642⟩,⟨⟨(R u65 Z854 65),Z5368,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1789,Z6877,Z1789,Z1789⟩,Z2560,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4076,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,(R Z5401 u112 112),Z917,Z917⟩,⟨Z1833,Z6922,Z1833,Z1833⟩,(R u116 Z2645 116)⟩,⟨⟨Z285,(R Z4909 u84 84),Z285,Z285⟩,⟨(R u71 Z1158 71),(R Z5656 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),Z7096,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2955 121)⟩,⟨⟨Z440,(R Z5075 u84 84),Z440,Z440⟩,⟨(R u91 (R u75 Z1384 75) 91),(R Z5795 u127 127),(R u91 (R u75 Z1384 75) 91),(R u91 (R u75 Z1384 75) 91)⟩,⟨Z2189,Z7465,Z2189,Z2189⟩,Z3458⟩,⟨⟨(R Z699 u94 94),Z5196,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6788,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7690,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4279,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z984,Z5540,Z984,Z984⟩,⟨(R u116 Z1858 116),Z6952,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u120 (R u116 Z2698 116) 120)⟩,⟨⟨(R u7 Z314 7),Z4946,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1206 u56 56),Z5683,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2021 71),Z7158,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨Z491,(R Z5119 u84 84),Z491,Z491⟩,⟨(R u91 Z1424 91),Z5828,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u75 Z2230 75),Z7508,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3525⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z5266,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1723,Z6813,Z1723,Z1723⟩,⟨Z2427,Z7750,Z2427,Z2427⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4472,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1067,Z5590,Z1067,Z1067⟩,⟨Z1905,Z7024,Z1905,Z1905⟩,Z2758⟩,⟨⟨(R u7 Z335 7),Z5006,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5716 u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u120 Z2075 120),Z7354,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z606,(R (R Z5141 u84 84) u112 112),Z606,Z606⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5871 u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u12 Z2255 12),Z7543,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3595⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5346,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1757,Z6852,Z1757,Z1757⟩,⟨(R u57 Z2512 57),Z7827,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3782⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z4651 u112 112),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1114,Z5626,Z1114,Z1114⟩,⟨(R (R Z1948 u46 46) u54 54),Z7075,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u120 Z2852 120)⟩,⟨⟨(R u71 Z367 71),(R Z5040 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5754 u112 112),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2151,Z7416,Z2151,Z2151⟩,Z3378⟩,⟨⟨Z652,(R Z5168 u84 84),Z652,Z652⟩,⟨(R u91 Z1590 91),Z6735,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2295,Z7591,Z2295,Z2295⟩,Z3649⟩,⟨⟨Z877,Z5374,Z877,Z877⟩,⟨Z1796,Z6887,Z1796,Z1796⟩,(R (R Z2585 u54 54) u58 58),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4140 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z943 u27 27),(R Z5407 u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1843 u52 52),Z6926,(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u116 Z2649 116)⟩,⟨⟨Z292,(R (R Z4914 u84 84) u112 112),Z292,Z292⟩,⟨(R u71 Z1167 71),(R Z5662 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),Z7114,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2962 121)⟩,⟨⟨Z459,(R (R Z5081 u84 84) u112 112),Z459,Z459⟩,⟨Z1394,(R (R Z5801 u112 112) u127 127),Z1394,Z1394⟩,⟨Z2210,Z7479,Z2210,Z2210⟩,Z3498⟩,⟨⟨(R u7 Z714 7),Z5203,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),Z6794,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2401,Z7714,Z2401,Z2401⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4311 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z996 u52 52),(R Z5552 u112 112),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1862,Z6972,Z1862,Z1862⟩,(R u116 Z2706 116)⟩,⟨⟨(R u71 Z318 71),(R Z4972 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1217 120),(R Z5688 u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2030,Z7293,Z2030,Z2030⟩,(R u116 Z3105 116)⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u76 76),(R Z5125 u84 84),(R (R u75 (R Z541 u67 67) 75) u76 76),(R (R u75 (R Z541 u67 67) 75) u76 76)⟩,⟨Z1447,(R Z5839 u112 112),Z1447,Z1447⟩,⟨(R u75 Z2235 75),Z7523,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3545⟩,⟨⟨(R u12 Z771 12),(R Z5292 u112 112),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1734,Z6824,Z1734,Z1734⟩,⟨(R (R Z2450 u112 112) u127 127),Z7759,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3750⟩⟩,⟨⟨⟨Z87,Z4500,Z87,Z87⟩,⟨Z1074,Z5596,Z1074,Z1074⟩,⟨Z1919,Z7055,Z1919,Z1919⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u7 Z339 7),Z5017,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),Z5728,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z7359,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3322⟩,⟨⟨Z621,(R Z5149 u84 84),Z621,Z621⟩,⟨Z1553,Z6717,Z1553,Z1553⟩,⟨Z2259,Z7553,Z2259,Z2259⟩,Z3610⟩,⟨⟨(R u1 Z823 1),Z5354,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,Z6859,Z1761,Z1761⟩,(R u121 Z2541 121),Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4668 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5633 u112 112),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u110 Z1952 110),Z7082,(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R Z2877 u127 127)⟩,⟨⟨Z386,(R Z5053 u127 127),Z386,Z386⟩,⟨(R u91 Z1368 91),Z5766,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7420,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3385⟩,⟨⟨Z663,(R (R Z5173 u84 84) u112 112),Z663,Z663⟩,⟨Z1611,Z6740,Z1611,Z1611⟩,⟨(R (R Z2319 u46 46) u61 61),Z7596,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3661⟩,⟨⟨Z897,Z5380,Z897,Z897⟩,⟨(R Z1815 u67 67),Z6891,(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2596,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4172 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,(R Z5417 u127 127),Z971,Z971⟩,⟨(R u116 Z1847 116),Z6933,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2656⟩,⟨⟨Z296,Z4921,Z296,Z296⟩,⟨(R u71 Z1174 71),(R Z5671 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),Z7132,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z483,(R Z5102 u84 84),Z483,Z483⟩,⟨(R u12 Z1408 12),(R Z5816 u127 127),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u75 Z2219 75),Z7491,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3506⟩,⟨⟨(R u71 Z733 71),Z5233,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),Z6799,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2408,Z7741,Z2408,Z2408⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4383,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R Z5567 u112 112),Z1046,Z1046⟩,⟨Z1871,Z6994,Z1871,Z1871⟩,Z2735⟩,⟨⟨(R u71 Z324 71),Z4985,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1228 120),Z5693,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2054 u56 56),Z7299,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u64 Z3219 64)⟩,⟨⟨(R u12 Z560 12),(R Z5129 u84 84),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5846 u112 112) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2244,Z7528,Z2244,Z2244⟩,Z3563⟩,⟨⟨Z782,(R Z5302 u127 127),Z782,Z782⟩,⟨Z1740,Z6835,Z1740,Z1740⟩,⟨Z2459,Z7787,Z2459,Z2459⟩,Z3757⟩⟩,⟨⟨⟨Z141,Z4559,Z141,Z141⟩,⟨Z1079,Z5604,Z1079,Z1079⟩,⟨Z1923,Z7061,Z1923,Z1923⟩,Z2825⟩,⟨⟨(R u7 Z343 7),(R Z5022 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5736 u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2119 121),Z7403,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3352⟩,⟨⟨Z631,(R (R Z5156 u84 84) u127 127),Z631,Z631⟩,⟨Z1577,Z6723,Z1577,Z1577⟩,⟨Z2270,Z7563,Z2270,Z2270⟩,Z3632⟩,⟨⟨(R u65 Z847 65),Z5361,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,Z6866,Z1765,Z1765⟩,(R u121 Z2548 121),Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4691 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),Z5638,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u110 Z1959 110),Z7086,(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,⟨⟨(R u65 Z418 65),(R Z5062 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 (R u75 Z1373 75) 91),(R Z5772 u112 112),(R u91 (R u75 Z1373 75) 91),(R u91 (R u75 Z1373 75) 91)⟩,⟨(R u110 Z2167 110),Z7446,(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3433⟩,⟨⟨(R u110 Z682 110),(R Z5179 u84 84),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1637,Z6769,Z1637,Z1637⟩,⟨(R u110 Z2326 110),Z7613,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3670⟩,⟨⟨Z909,(R Z5389 u127 127),Z909,Z909⟩,⟨Z1819,Z6895,Z1819,Z1819⟩,Z2632,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z914 u84 84),(R Z5397 u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1827,Z6918,Z1827,Z1827⟩,(R u116 Z2642 116)⟩,⟨⟨Z269,(R Z4904 u84 84),Z269,Z269⟩,⟨(R u7 Z1146 7),Z5648,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1973 u118 118),Z7091,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z5069 u84 84),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u91 Z1378 91),(R Z5788 u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2177,Z7461,Z2177,Z2177⟩,Z3449⟩,⟨⟨(R u110 Z691 110),(R (R Z5189 u84 84) u127 127),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6785,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7648,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4267,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z978,Z5530,Z978,Z978⟩,⟨(R u116 Z1854 116),Z6941,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u116 Z2694 116)⟩,⟨⟨(R u7 Z306 7),Z4941,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1193,Z5678,Z1193,Z1193⟩,⟨(R u71 Z2016 71),Z7147,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z488 u76 76),(R (R Z5114 u84 84) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u12 Z1413 12),Z5823,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u75 Z2225 75),Z7500,(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3521⟩,⟨⟨(R u71 Z745 71),(R Z5246 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z6808,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2423,Z7747,Z2423,Z2423⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4448,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1056,(R Z5586 u127 127),Z1056,Z1056⟩,⟨Z1897,Z7017,Z1897,Z1897⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u71 Z332 71),(R Z4995 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1268 121),(R Z5704 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 Z2068 120),Z7322,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u12 Z566 12),(R (R Z5137 u84 84) u127 127),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1487,(R Z5862 u127 127),Z1487,Z1487⟩,⟨(R u12 Z2252 12),Z7539,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3570⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z5338,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1753,Z6844,Z1753,Z1753⟩,⟨(R Z2476 u46 46),Z7808,(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3776⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4595 u112 112),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1103,(R Z5618 u112 112),Z1103,Z1103⟩,⟨Z1937,Z7072,Z1937,Z1937⟩,(R Z2849 u56 56)⟩,⟨⟨(R u71 Z364 71),(R Z5036 u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1322,Z5748,Z1322,Z1322⟩,⟨(R u121 Z2128 121),Z7410,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3373⟩,⟨⟨Z649,(R (R Z5165 u84 84) u112 112),Z649,Z649⟩,⟨Z1582,Z6732,Z1582,Z1582⟩,⟨(R (R Z2291 u76 76) u112 112),Z7588,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3644⟩,⟨⟨(R u65 Z856 65),Z5369,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1790,Z6878,Z1790,Z1790⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4083,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z938 u27 27),(R (R Z5402 u112 112) u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1836,Z6923,Z1836,Z1836⟩,(R u116 Z2646 116)⟩,⟨⟨Z287,(R Z4910 u84 84),Z287,Z287⟩,⟨(R u71 Z1161 71),Z5658,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),Z7097,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u12 Z452 12),(R Z5076 u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u91 (R u75 Z1386 75) 91),(R Z5796 u112 112),(R u91 (R u75 Z1386 75) 91),(R u91 (R u75 Z1386 75) 91)⟩,⟨Z2194,Z7469,Z2194,Z2194⟩,Z3469⟩,⟨⟨Z705,Z5197,Z705,Z705⟩,⟨Z1659,Z6789,Z1659,Z1659⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7692,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3692⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4283,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z987,(R Z5544 u112 112),Z987,Z987⟩,⟨Z1859,Z6958,Z1859,Z1859⟩,(R u116 Z2700 116)⟩,⟨⟨(R u7 Z315 7),Z4948,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1207 u56 56),Z5685,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u71 Z2022 71),Z7160,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨(R Z492 u76 76),(R (R Z5120 u84 84) u112 112),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u91 Z1427 91),(R Z5831 u127 127),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2232,Z7512,Z2232,Z2232⟩,Z3528⟩,⟨⟨(R u71 Z751 71),(R Z5270 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,Z6814,Z1724,Z1724⟩,⟨Z2438,Z7751,Z2438,Z2438⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4475,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1070,(R Z5591 u112 112),Z1070,Z1070⟩,⟨Z1909,Z7027,Z1909,Z1909⟩,Z2761⟩,⟨⟨(R u7 Z336 7),(R Z5011 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5724 u127 127),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2078 u112 112),Z7355,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3317⟩,⟨⟨Z609,(R Z5142 u84 84),Z609,Z609⟩,⟨(R (R Z1497 u94 94) u125 125),Z6713,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2256,Z7547,Z2256,Z2256⟩,Z3596⟩,⟨⟨Z811,(R Z5351 u127 127),Z811,Z811⟩,⟨Z1758,Z6856,Z1758,Z1758⟩,⟨(R u57 Z2518 57),Z7850,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3783⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4655 u112 112),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5630,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7077,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u120 Z2854 120)⟩,⟨⟨(R u71 Z368 71),(R (R Z5041 u112 112) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1338 u122 122),Z5759,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7417,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3380⟩,⟨⟨Z653,(R Z5170 u84 84),Z653,Z653⟩,⟨(R u91 Z1591 91),Z6736,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2310,Z7592,Z2310,Z2310⟩,Z3651⟩,⟨⟨Z879,(R Z5375 u112 112),Z879,Z879⟩,⟨Z1799,Z6888,Z1799,Z1799⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4143 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z958 91),Z5408,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1844 u52 52),Z6927,(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z2651⟩,⟨⟨Z293,(R Z4915 u84 84),Z293,Z293⟩,⟨(R u71 Z1169 71),(R Z5665 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),Z7120,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z472,(R Z5084 u84 84),Z472,Z472⟩,⟨Z1405,(R Z5806 u127 127),Z1405,Z1405⟩,⟨(R Z2213 u11 11),Z7483,(R Z2213 u11 11),(R Z2213 u11 11)⟩,Z3500⟩,⟨⟨(R u7 Z719 7),Z5206,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),Z6795,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2402,Z7723,Z2402,Z2402⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4375,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,Z5561,Z1023,Z1023⟩,⟨(R u116 Z1863 116),Z6976,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u120 (R u116 Z2709 116) 120)⟩,⟨⟨(R u71 Z320 71),(R Z4978 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,(R Z5689 u112 112),Z1222,Z1222⟩,⟨Z2041,Z7294,Z2041,Z2041⟩,(R u116 Z3106 116)⟩,⟨⟨(R u12 Z557 12),(R (R Z5126 u84 84) u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1458,(R Z5841 u112 112),Z1458,Z1458⟩,⟨Z2236,Z7524,Z2236,Z2236⟩,Z3546⟩,⟨⟨Z773,(R Z5296 u112 112),Z773,Z773⟩,⟨Z1735,Z6825,Z1735,Z1735⟩,⟨(R (R Z2451 u112 112) u127 127),Z7760,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4515,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1075,(R Z5597 u127 127),Z1075,Z1075⟩,⟨Z1920,Z7058,Z1920,Z1920⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u7 Z340 7),Z5019,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1288,Z5730,Z1288,Z1288⟩,⟨(R u121 Z2112 121),Z7398,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3326⟩,⟨⟨Z623,(R (R Z5150 u84 84) u112 112),Z623,Z623⟩,⟨Z1557,Z6719,Z1557,Z1557⟩,⟨(R u12 Z2260 12),Z7556,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3611⟩,⟨⟨(R u65 Z840 65),(R Z5356 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,Z6860,Z1762,Z1762⟩,(R u121 Z2542 121),Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4671 u112 112) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R Z5634 u112 112),Z1129,Z1129⟩,⟨Z1954,Z7083,Z1954,Z1954⟩,(R u120 (R u116 Z2910 116) 120)⟩,⟨⟨Z387,(R Z5056 u127 127),Z387,Z387⟩,⟨(R u91 Z1369 91),(R Z5767 u127 127),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u110 Z2163 110),Z7430,(R u110 Z2163 110),(R u110 Z2163 110)⟩,Z3386⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5174 u84 84) u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1612,Z6742,Z1612,Z1612⟩,⟨(R (R Z2320 u46 46) u61 61),Z7605,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3663⟩,⟨⟨Z899,(R Z5381 u127 127),Z899,Z899⟩,⟨(R Z1816 u67 67),Z6892,(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u116 Z2602 116),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4176 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z972,(R Z5514 u112 112),Z972,Z972⟩,⟨Z1848,Z6936,Z1848,Z1848⟩,Z2657⟩,⟨⟨Z297,Z4927,Z297,Z297⟩,⟨(R u71 Z1175 71),Z5672,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2007 71),Z7133,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3021 57)⟩,⟨⟨Z484,(R Z5107 u84 84),Z484,Z484⟩,⟨Z1409,(R Z5817 u112 112),Z1409,Z1409⟩,⟨Z2220,Z7493,Z2220,Z2220⟩,Z3509⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z5234 u127 127),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u65 Z1698 65),Z6801,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2411,Z7742,Z2411,Z2411⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4391,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1049,(R Z5570 u112 112),Z1049,Z1049⟩,⟨Z1879,Z6995,Z1879,Z1879⟩,Z2738⟩,⟨⟨(R u71 Z325 71),Z4989,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),Z5694,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2055 u56 56),Z7300,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u64 Z3221 64)⟩,⟨⟨(R u12 Z561 12),(R (R Z5131 u84 84) u112 112),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5848 u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u12 Z2246 12),Z7530,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3564⟩,⟨⟨Z787,(R Z5306 u127 127),Z787,Z787⟩,⟨Z1743,Z6840,Z1743,Z1743⟩,⟨(R u64 Z2460 64),Z7798,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3759⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4564 u112 112),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1082,Z5606,Z1082,Z1082⟩,⟨Z1924,Z7063,Z1924,Z1924⟩,Z2836⟩,⟨⟨(R u7 Z344 7),(R Z5028 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1312 u58 58),(R (R Z5737 u112 112) u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2121 121),Z7405,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3353⟩,⟨⟨Z641,(R Z5157 u84 84),Z641,Z641⟩,⟨(R Z1578 u27 27),Z6724,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2271,Z7568,Z2271,Z2271⟩,Z3633⟩,⟨⟨(R u65 Z849 65),(R Z5362 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,Z6869,Z1773,Z1773⟩,(R u121 Z2550 121),Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4707 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),Z5641,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u110 Z1961 110),Z7087,(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z421 65),(R Z5063 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1374 91),(R (R Z5773 u112 112) u127 127),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u110 Z2169 110),Z7447,(R u110 Z2169 110),(R u110 Z2169 110)⟩,Z3443⟩,⟨⟨Z683,(R Z5181 u84 84),Z683,Z683⟩,⟨Z1638,Z6779,Z1638,Z1638⟩,⟨(R u110 Z2330 110),Z7614,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3671⟩,⟨⟨Z910,(R Z5390 u112 112),Z910,Z910⟩,⟨Z1820,Z6896,Z1820,Z1820⟩,(R Z2634 u52 52),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4059,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z915,(R Z5398 u112 112),Z915,Z915⟩,⟨Z1829,Z6919,Z1829,Z1829⟩,(R u116 Z2643 116)⟩,⟨⟨Z270,(R Z4905 u84 84),Z270,Z270⟩,⟨(R u7 Z1148 7),(R Z5649 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z7092,Z1977,Z1977⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z430 65),(R Z5071 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 (R u75 Z1379 75) 91),Z5790,(R u91 (R u75 Z1379 75) 91),(R u91 (R u75 Z1379 75) 91)⟩,⟨(R u110 Z2180 110),Z7463,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3454⟩,⟨⟨(R u110 Z693 110),(R (R Z5192 u84 84) u127 127),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6786,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7682,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4271,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,(R Z5531 u127 127),Z981,Z981⟩,⟨Z1855,Z6942,Z1855,Z1855⟩,(R u116 Z2695 116)⟩,⟨⟨(R u7 Z309 7),Z4944,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1203,(R Z5679 u127 127),Z1203,Z1203⟩,⟨(R u71 Z2018 71),Z7148,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R Z489 u76 76),(R Z5115 u84 84),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u12 Z1414 12),Z5824,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2226,Z7502,Z2226,Z2226⟩,Z3522⟩,⟨⟨(R u71 Z746 71),Z5256,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,Z6810,Z1706,Z1706⟩,⟨Z2425,Z7748,Z2425,Z2425⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4464,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1058,Z5587,Z1058,Z1058⟩,⟨Z1900,Z7018,Z1900,Z1900⟩,(R Z2745 u61 61)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z5000,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 Z1270 121),(R Z5707 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2069,Z7328,Z2069,Z2069⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u12 Z572 12),(R Z5138 u84 84),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1490,(R Z5865 u127 127),Z1490,Z1490⟩,⟨Z2253,Z7540,Z2253,Z2253⟩,Z3589⟩,⟨⟨(R Z808 u112 112),(R Z5339 u127 127),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1755,Z6845,Z1755,Z1755⟩,⟨Z2507,Z7809,Z2507,Z2507⟩,Z3778⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4619 u127 127),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1105,(R Z5624 u127 127),Z1105,Z1105⟩,⟨(R (R Z1945 u46 46) u54 54),Z7073,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R Z2850 u56 56)⟩,⟨⟨(R u71 Z365 71),(R Z5037 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1328,(R Z5749 u127 127),Z1328,Z1328⟩,⟨Z2131,Z7413,Z2131,Z2131⟩,Z3375⟩,⟨⟨Z650,(R Z5166 u84 84),Z650,Z650⟩,⟨(R u91 Z1584 91),Z6733,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2293 u76 76) u112 112),Z7589,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3645⟩,⟨⟨Z864,Z5371,Z864,Z864⟩,⟨Z1791,Z6885,Z1791,Z1791⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4087,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z940,Z5404,Z940,Z940⟩,⟨(R Z1839 u52 52),Z6924,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u116 Z2647 116)⟩,⟨⟨Z289,(R Z4911 u84 84),Z289,Z289⟩,⟨(R u71 Z1163 71),Z5659,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),Z7107,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u12 Z453 12),(R Z5078 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u91 (R u75 Z1387 75) 91),(R Z5798 u112 112),(R u91 (R u75 Z1387 75) 91),(R u91 (R u75 Z1387 75) 91)⟩,⟨Z2200,Z7470,Z2200,Z2200⟩,Z3472⟩,⟨⟨(R u7 Z707 7),Z5198,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z6792,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7701,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3694⟩⟩,⟨⟨⟨Z35,(R Z4288 u112 112),Z35,Z35⟩,⟨(R Z992 u52 52),(R Z5550 u127 127),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u116 Z1860 116),Z6961,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u120 (R u116 Z2703 116) 120)⟩,⟨⟨(R u7 Z316 7),Z4950,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1210,(R Z5686 u127 127),Z1210,Z1210⟩,⟨(R u71 Z2023 71),Z7163,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3071⟩,⟨⟨(R u91 (R u75 Z535 75) 91),(R Z5121 u84 84),(R u91 (R u75 Z535 75) 91),(R u91 (R u75 Z535 75) 91)⟩,⟨Z1433,(R Z5834 u127 127),Z1433,Z1433⟩,⟨(R u75 Z2233 75),Z7514,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3531⟩,⟨⟨Z758,Z5275,Z758,Z758⟩,⟨Z1726,Z6818,Z1726,Z1726⟩,⟨(R (R Z2448 u112 112) u127 127),Z7753,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4484,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1072,Z5593,Z1072,Z1072⟩,⟨Z1911,Z7031,Z1911,Z1911⟩,Z2764⟩,⟨⟨(R u7 Z337 7),Z5013,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5726,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2086 57),Z7357,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3318⟩,⟨⟨Z615,(R Z5146 u84 84),Z615,Z615⟩,⟨(R (R Z1498 u94 94) u125 125),Z6715,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u12 Z2257 12),Z7548,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3606⟩,⟨⟨(R u1 Z814 1),Z5352,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1759,Z6857,Z1759,Z1759⟩,(R u121 Z2535 121),Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4659 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5631 u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7078,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u120 Z2855 120)⟩,⟨⟨(R u71 Z369 71),(R Z5046 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5760 u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7418,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3382⟩,⟨⟨Z654,(R (R Z5171 u84 84) u127 127),Z654,Z654⟩,⟨(R Z1603 u127 127),Z6737,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7593,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3653⟩,⟨⟨Z882,Z5377,Z882,Z882⟩,⟨(R Z1813 u67 67),Z6889,(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u116 Z2589 116),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4164 u84 84) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z961 91),(R Z5411 u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1845,Z6928,Z1845,Z1845⟩,Z2652⟩,⟨⟨Z294,(R Z4919 u84 84),Z294,Z294⟩,⟨(R u71 Z1171 71),Z5667,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),Z7129,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z473,(R Z5086 u84 84),Z473,Z473⟩,⟨(R u12 Z1406 12),(R Z5810 u127 127),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R Z2214 u11 11),Z7487,(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3501⟩,⟨⟨(R u7 Z720 7),(R Z5207 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z6796,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2404,Z7727,Z2404,Z2404⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4376,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,(R Z5565 u127 127),Z1032,Z1032⟩,⟨(R u116 Z1864 116),Z6982,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u116 (R Z2716 u84 84) 116)⟩,⟨⟨(R u71 Z321 71),Z4982,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1223 120),(R Z5691 u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2052,Z7297,Z2052,Z2052⟩,(R u116 Z3117 116)⟩,⟨⟨(R u12 Z558 12),(R Z5127 u84 84),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1459,(R (R Z5842 u112 112) u127 127),Z1459,Z1459⟩,⟨Z2242,Z7525,Z2242,Z2242⟩,Z3548⟩,⟨⟨Z774,(R (R Z5297 u112 112) u127 127),Z774,Z774⟩,⟨Z1736,Z6829,Z1736,Z1736⟩,⟨(R (R Z2452 u112 112) u127 127),Z7763,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3755⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4548,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,Z5600,Z1076,Z1076⟩,⟨Z1921,Z7059,Z1921,Z1921⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u7 Z341 7),(R Z5020 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1290,(R Z5731 u127 127),Z1290,Z1290⟩,⟨(R u121 Z2115 121),Z7401,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3328⟩,⟨⟨Z625,(R Z5151 u84 84),Z625,Z625⟩,⟨Z1563,Z6720,Z1563,Z1563⟩,⟨(R u12 Z2261 12),Z7557,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3613⟩,⟨⟨(R u65 Z843 65),Z5358,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,Z6864,Z1763,Z1763⟩,(R u121 Z2544 121),Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4672 u112 112) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5636 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u110 Z1955 110),Z7084,(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u120 (R u116 Z2911 116) 120)⟩,⟨⟨(R u1 Z392 1),(R Z5060 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 (R u75 Z1370 75) 91),(R Z5768 u112 112),(R u91 (R u75 Z1370 75) 91),(R u91 (R u75 Z1370 75) 91)⟩,⟨Z2164,Z7440,Z2164,Z2164⟩,Z3388⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5176 u84 84) u112 112),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1614,Z6744,Z1614,Z1614⟩,⟨(R u110 Z2323 110),Z7607,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3665⟩,⟨⟨Z907,Z5382,Z907,Z907⟩,⟨(R Z1817 u67 67),Z6893,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R (R Z2611 u118 118) u122 122),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4184 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,(R Z5520 u127 127),Z973,Z973⟩,⟨Z1849,Z6937,Z1849,Z1849⟩,Z2659⟩,⟨⟨Z298,Z4931,Z298,Z298⟩,⟨Z1182,(R Z5673 u112 112),Z1182,Z1182⟩,⟨(R u71 Z2010 71),Z7134,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3029 57)⟩,⟨⟨Z485,(R (R Z5108 u84 84) u112 112),Z485,Z485⟩,⟨(R u12 Z1410 12),(R Z5819 u112 112),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u75 Z2222 75),Z7496,(R u75 Z2222 75),(R u75 Z2222 75)⟩,Z3515⟩,⟨⟨(R u71 Z739 71),Z5239,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),Z6802,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2412,Z7743,Z2412,Z2412⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4408,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1051,(R (R Z5571 u112 112) u127 127),Z1051,Z1051⟩,⟨Z1893,Z6996,Z1893,Z1893⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u71 Z326 71),(R Z4990 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,Z5696,Z1235,Z1235⟩,⟨Z2057,Z7302,Z2057,Z2057⟩,Z3231⟩,⟨⟨(R u12 Z563 12),(R Z5132 u84 84),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5849 u112 112) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2247,Z7531,Z2247,Z2247⟩,Z3566⟩,⟨⟨Z798,(R Z5309 u127 127),Z798,Z798⟩,⟨Z1746,Z6841,Z1746,Z1746⟩,⟨(R u64 Z2462 64),Z7799,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3760⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4567,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1088,(R Z5607 u127 127),Z1088,Z1088⟩,⟨Z1925,Z7064,Z1925,Z1925⟩,Z2838⟩,⟨⟨(R u71 Z361 71),(R Z5029 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5739,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),Z7406,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3357⟩,⟨⟨Z644,(R (R Z5158 u84 84) u112 112),Z644,Z644⟩,⟨(R Z1579 u27 27),Z6725,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2276,Z7578,Z2276,Z2276⟩,Z3635⟩,⟨⟨(R u65 Z851 65),Z5365,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,Z6870,Z1787,Z1787⟩,(R u121 Z2551 121),Z3821⟩⟩,⟨⟨⟨Z247,(R Z4719 u127 127),Z247,Z247⟩,⟨(R u7 Z1141 7),(R Z5642 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1963,Z7088,Z1963,Z1963⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z422 65),(R Z5065 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 (R u75 Z1375 75) 91),Z5777,(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩,⟨Z2171,Z7448,Z2171,Z2171⟩,Z3445⟩,⟨⟨(R u110 Z685 110),(R (R Z5182 u84 84) u127 127),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1640,Z6780,Z1640,Z1640⟩,⟨Z2332,Z7623,Z2332,Z2332⟩,Z3672⟩,⟨⟨(R Z911 u84 84),Z5391,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1822,Z6897,Z1822,Z1822⟩,(R Z2635 u52 52),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4067,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z916 u84 84),(R Z5399 u112 112),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1831,Z6920,Z1831,Z1831⟩,(R u116 Z2644 116)⟩,⟨⟨Z271,(R Z4908 u84 84),Z271,Z271⟩,⟨(R u7 Z1149 7),(R Z5652 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),Z7094,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u65 Z431 65),(R (R Z5072 u84 84) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 (R u75 Z1381 75) 91),Z5794,(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,⟨(R Z2186 u122 122),Z7464,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3456⟩,⟨⟨(R u110 Z696 110),Z5195,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R Z1657 u128 128),Z6787,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7689,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4275,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,(R Z5535 u112 112),Z982,Z982⟩,⟨(R u116 Z1856 116),Z6949,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u120 (R u116 Z2697 116) 120)⟩,⟨⟨(R u7 Z312 7),(R Z4945 u112 112),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1205 u56 56),(R Z5680 u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u71 Z2019 71),Z7153,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z490 u76 76),(R Z5118 u84 84),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u91 Z1421 91),(R Z5827 u127 127),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u75 Z2228 75),Z7504,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3524⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5258,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1712,Z6811,Z1712,Z1712⟩,⟨Z2426,Z7749,Z2426,Z2426⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4467 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1064,Z5589,Z1064,Z1064⟩,⟨Z1903,Z7023,Z1903,Z1903⟩,Z2757⟩,⟨⟨Z334,(R Z5001 u127 127),Z334,Z334⟩,⟨(R u121 Z1271 121),Z5715,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 Z2072 120),Z7333,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z599,(R Z5140 u84 84),Z599,Z599⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5868 u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2254,Z7541,Z2254,Z2254⟩,Z3594⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5345 u112 112),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1756,Z6847,Z1756,Z1756⟩,⟨(R u57 Z2509 57),Z7823,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3780⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4623 u112 112),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1108,(R Z5625 u112 112),Z1108,Z1108⟩,⟨(R Z1946 u46 46),Z7074,(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z2851⟩,⟨⟨(R u71 Z366 71),(R Z5038 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5752 u127 127),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2136,Z7415,Z2136,Z2136⟩,Z3376⟩,⟨⟨Z651,(R Z5167 u84 84),Z651,Z651⟩,⟨(R u91 Z1585 91),Z6734,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2294 u76 76) u112 112),Z7590,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3647⟩,⟨⟨Z875,(R Z5372 u127 127),Z875,Z875⟩,⟨Z1793,Z6886,Z1793,Z1793⟩,(R (R Z2584 u52 52) u58 58),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4091,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z942 u27 27),Z5406,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1842 u52 52),Z6925,(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u116 Z2648 116)⟩,⟨⟨Z290,(R Z4913 u84 84),Z290,Z290⟩,⟨(R u71 Z1165 71),Z5661,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),Z7110,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u12 Z456 12),(R Z5080 u84 84),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u91 Z1389 91),(R Z5800 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2206,Z7474,Z2206,Z2206⟩,Z3475⟩,⟨⟨(R u7 Z713 7),(R Z5201 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),Z6793,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u110 Z2396 110) u112 112),Z7713,(R (R u110 Z2396 110) u112 112),(R (R u110 Z2396 110) u112 112)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4291,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z994 u52 52),Z5551,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u116 Z1861 116),Z6967,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u120 (R u116 Z2704 116) 120)⟩,⟨⟨(R u7 Z317 7),(R Z4951 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1212 120),(R Z5687 u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2024,Z7167,Z2024,Z2024⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R u91 (R u75 Z538 75) 91),(R Z5123 u84 84),(R u91 (R u75 Z538 75) 91),(R u91 (R u75 Z538 75) 91)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5837 u127 127),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u75 Z2234 75),Z7518,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3534⟩,⟨⟨(R u12 Z770 12),(R Z5291 u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1729,Z6821,Z1729,Z1729⟩,⟨(R Z2449 u112 112),Z7754,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4485 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1073,Z5594,Z1073,Z1073⟩,⟨Z1914,Z7054,Z1914,Z1914⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u7 Z338 7),(R Z5014 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),Z5727,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),Z7358,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3321⟩,⟨⟨Z620,(R (R Z5147 u84 84) u127 127),Z620,Z620⟩,⟨(R Z1499 u125 125),Z6716,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u12 Z2258 12),Z7549,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3608⟩,⟨⟨(R u1 Z817 1),Z5353,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,Z6858,Z1760,Z1760⟩,(R u121 Z2538 121),Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4667 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5632 u112 112),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1951,Z7079,Z1951,Z1951⟩,(R u120 Z2858 120)⟩,⟨⟨(R u71 Z370 71),(R Z5050 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5762,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7419,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3384⟩,⟨⟨Z657,(R (R Z5172 u84 84) u112 112),Z657,Z657⟩,⟨Z1606,Z6738,Z1606,Z1606⟩,⟨(R (R Z2318 u46 46) u61 61),Z7594,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3658⟩,⟨⟨Z895,Z5378,Z895,Z895⟩,⟨(R Z1814 u67 67),Z6890,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u116 Z2590 116),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4168 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5414 u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1846,Z6932,Z1846,Z1846⟩,Z2655⟩,⟨⟨Z295,(R (R Z4920 u84 84) u127 127),Z295,Z295⟩,⟨(R u71 Z1172 71),Z5670,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),Z7130,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3019 57)⟩,⟨⟨Z476,(R (R Z5087 u84 84) u127 127),Z476,Z476⟩,⟨Z1407,(R Z5813 u127 127),Z1407,Z1407⟩,⟨Z2217,Z7490,Z2217,Z2217⟩,Z3505⟩,⟨⟨(R u7 Z725 7),(R Z5228 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),Z6798,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2407,Z7737,Z2407,Z2407⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4380,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R Z5566 u112 112),Z1044,Z1044⟩,⟨Z1866,Z6993,Z1866,Z1866⟩,Z2719⟩,⟨⟨(R u71 Z322 71),(R Z4984 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1224 120),(R (R Z5692 u112 112) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2053 u56 56),Z7298,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u12 Z559 12),(R Z5128 u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1461,(R Z5845 u112 112),Z1461,Z1461⟩,⟨Z2243,Z7526,Z2243,Z2243⟩,Z3550⟩,⟨⟨(R u12 Z777 12),Z5301,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1739,Z6831,Z1739,Z1739⟩,⟨(R Z2453 u127 127),Z7778,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4555,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R Z5601 u112 112),Z1077,Z1077⟩,⟨Z1922,Z7060,Z1922,Z1922⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 Z342 7),Z5021,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5732 u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z7402,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3351⟩,⟨⟨Z628,(R Z5155 u84 84),Z628,Z628⟩,⟨(R Z1574 u27 27),Z6721,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u12 Z2262 12),Z7561,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3620⟩,⟨⟨(R u65 Z845 65),Z5359,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1764,Z6865,Z1764,Z1764⟩,(R u121 Z2547 121),Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4688,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5637 u112 112) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1957,Z7085,Z1957,Z1957⟩,(R u120 (R u116 Z2923 116) 120)⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z5061 u84 84),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u91 Z1372 91),(R Z5769 u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2166,Z7445,Z2166,Z2166⟩,Z3390⟩,⟨⟨Z679,(R (R (R Z5177 u84 84) u112 112) u127 127),Z679,Z679⟩,⟨Z1623,Z6764,Z1623,Z1623⟩,⟨(R u110 Z2325 110),Z7608,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3666⟩,⟨⟨Z908,(R Z5383 u112 112),Z908,Z908⟩,⟨Z1818,Z6894,Z1818,Z1818⟩,Z2613,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4188 u84 84) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z975,Z5523,Z975,Z975⟩,⟨(R u116 Z1850 116),Z6938,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2665⟩,⟨⟨(R u7 Z304 7),Z4939,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1183,Z5674,Z1183,Z1183⟩,⟨(R u71 Z2012 71),Z7145,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3032 57)⟩,⟨⟨Z486,(R Z5111 u84 84),Z486,Z486⟩,⟨(R u12 Z1411 12),(R Z5821 u112 112),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2223,Z7497,Z2223,Z2223⟩,Z3517⟩,⟨⟨(R u71 Z740 71),(R Z5240 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),Z6803,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2413,Z7744,Z2413,Z2413⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4419 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1053,(R Z5576 u127 127),Z1053,Z1053⟩,⟨Z1894,Z6997,Z1894,Z1894⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u71 Z330 71),Z4992,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1242 57),(R Z5697 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 Z2059 120),Z7303,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u12 Z564 12),(R Z5134 u84 84),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1484,(R (R Z5852 u112 112) u127 127),Z1484,Z1484⟩,⟨(R u12 Z2249 12),Z7535,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3568⟩,⟨⟨(R Z805 u76 76),(R Z5312 u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1751,Z6842,Z1751,Z1751⟩,⟨Z2463,Z7800,Z2463,Z2463⟩,Z3763⟩⟩,⟨⟨⟨Z164,(R Z4587 u127 127),Z164,Z164⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5610 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1928,Z7068,Z1928,Z1928⟩,Z2843⟩,⟨⟨(R u71 Z362 71),Z5030,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5741,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z7407,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3359⟩,⟨⟨Z646,(R Z5163 u84 84),Z646,Z646⟩,⟨(R u91 Z1580 91),Z6726,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2282,Z7580,Z2282,Z2282⟩,Z3641⟩,⟨⟨(R u65 Z853 65),(R Z5366 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,Z6874,Z1788,Z1788⟩,Z2556,Z3822⟩⟩,⟨⟨⟨Z267,(R Z4731 u127 127),Z267,Z267⟩,⟨(R u7 Z1143 7),Z5643,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u110 Z1965 110),Z7089,(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z5066 u84 84) u112 112),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u91 Z1376 91),Z5781,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u110 Z2173 110),Z7449,(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3446⟩,⟨⟨(R u110 Z687 110),(R Z5185 u84 84),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1649,Z6783,Z1649,Z1649⟩,⟨Z2336,Z7627,Z2336,Z2336⟩,Z3674⟩,⟨⟨(R Z912 u84 84),Z5392,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1823,Z6898,Z1823,Z1823⟩,(R Z2637 u52 52),Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28628 ok28628)
