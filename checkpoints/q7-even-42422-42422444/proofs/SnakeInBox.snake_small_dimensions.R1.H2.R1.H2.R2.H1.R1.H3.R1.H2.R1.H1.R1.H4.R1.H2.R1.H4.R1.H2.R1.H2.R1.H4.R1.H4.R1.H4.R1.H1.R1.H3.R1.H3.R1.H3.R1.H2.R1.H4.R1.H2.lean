import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s18995 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 981886979388473402) (lf 286739) (lf 286739)) (node (lf 7583834161) (lf 8560009900915381501960) (lf 7583834161) (lf 7583834161)) (lf 1062977070778040484) (lf 1026915279751708683)) (node (node (lf 1728659) (lf 123153758814272) (lf 1728659) (lf 1728659)) (node (lf 9224218816401005428890) (lf 7010483400919983849484) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 16175177961) (lf 774704902110019612)) (node (node (lf 8117288054694580748428) (lf 8855491117547673960538) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12175256454401242972170) (lf 828750297064472608) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 3260681) (lf 837764097147093036)) (node (node (lf 7046750217) (lf 1130500274633703462) (lf 7046750217) (lf 7046750217)) (node (lf 1777877) (lf 882796791127900198) (lf 1777877) (lf 1777877)) (lf 3244363) (lf 8486511179185817124916))) (node (node (node (lf 4630683653) (lf 981886981804605498) (lf 4630683653) (lf 4630683653)) (node (lf 12282388643) (lf 7969741112153366380552) (lf 12282388643) (lf 12282388643)) (lf 1108013067185963174) (lf 100064014286859)) (node (node (lf 1761463) (lf 117656200593480) (lf 1761463) (lf 1761463)) (node (lf 1564854) (lf 7969786150348663422988) (lf 1564854) (lf 1564854)) (lf 1859763) (lf 837755296893321244)) (node (node (lf 15100813469) (lf 1080990362862747750) (lf 15100813469) (lf 15100813469)) (node (lf 1728595) (lf 6789167521225479897124) (lf 1728595) (lf 1728595)) (lf 3277083) (lf 954857687458938924)) (node (node (lf 58827831877675) (lf 1130507971886301232) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832853149) (lf 7969849220534656024624) (lf 14832853149) (lf 14832853149)) (lf 3473755) (lf 8633913996089433210934))) (node (node (node (lf 9740205138888510980100) (lf 131948912115776) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 846776247694688404) (lf 8560117987306438590472) (lf 846776247694688404) (lf 846776247694688404)) (lf 16175145189) (lf 131948912050187)) (node (node (lf 14563844233) (lf 1026932873683042380) (lf 14563844233) (lf 14563844233)) (node (lf 55531042086981) (lf 720657308937617428) (lf 55531042086981) (lf 55531042086981)) (lf 15638143161) (lf 8412670146501176623132)) (node (node (lf 3557138469) (lf 1130488178260787212) (lf 3557138469) (lf 3557138469)) (node (lf 1531272257522515988) (lf 7969849213937586257956) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3440941) (lf 8486322028001467220020)) (node (node (lf 11068262641749675245580) (lf 16845094982) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53332690018337) (lf 101160036384824) (lf 53332690018337) (lf 53332690018337)) (lf 3457383) (lf 7896125297933001785398))) (node (node (node (lf 112161730035853) (lf 981902372551442496) (lf 112161730035853) (lf 112161730035853)) (node (lf 3825655861) (lf 6124985642184786214924) (lf 3825655861) (lf 3825655861)) (lf 16175177933) (lf 117656200593419)) (node (node (lf 981886983818403986) (lf 981902374967394390) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 48933166964805) (lf 6789149501329412243482) (lf 48933166964805) (lf 48933166964805)) (lf 8523735135) (lf 6715425585324827770924)) (node (node (lf 1368103) (lf 1130507970409906202) (lf 1368103) (lf 1368103)) (node (lf 1777753) (lf 7010555472807673069606) (lf 1777753) (lf 1777753)) (lf 3391803) (lf 98964502741044)) (node (node (lf 8707709976289488486540) (lf 8559919828922833928200) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772442819) (lf 1044942872669372484) (lf 15772442819) (lf 15772442819)) (lf 3252619) (lf 8634058111277509328950)))) (node (node (node (node (lf 1335429) (lf 1053944574500143162) (lf 1335429) (lf 1335429)) (node (lf 1966257) (lf 7231862342004387381256) (lf 1966257) (lf 1966257)) (lf 1892455) (lf 837768490630152203)) (node (node (lf 10182981046450943836164) (lf 125352782102592) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685058221) (lf 7969732107153134878732) (lf 12685058221) (lf 12685058221)) (lf 811091) (lf 810733699129049116)) (node (node (lf 8117414157133615890572) (lf 1026943868799320160) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 182524098199620) (lf 8560172043696106668064) (lf 182524098199620) (lf 182524098199620)) (lf 3244301) (lf 981879282807078956)) (node (node (lf 3825508361) (lf 137999849963558) (lf 3825508361) (lf 3825508361)) (node (lf 1558297154224275530) (lf 1044926379994955814) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3375445) (lf 1026919679543509044))) (node (node (node (lf 13221568645) (lf 8634112156672061128762) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 6789194527430081380360) (lf 1482805) (lf 1482805)) (lf 57731273498697) (lf 102263037575179)) (node (node (lf 1515669) (lf 1053965465221333064) (lf 1515669) (lf 1515669)) (node (lf 35738356162593) (lf 8560117989505461846028) (lf 35738356162593) (lf 35738356162593)) (lf 8523800679) (lf 963856087936139292)) (node (node (lf 2886000675) (lf 1130491476527284232) (lf 2886000675) (lf 2886000675)) (node (lf 14430150867) (lf 6789194542823244169252) (lf 14430150867) (lf 14430150867)) (lf 3490077) (lf 981879285223211052)) (node (node (lf 129205167038635) (lf 138000521347120) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832804045) (lf 882802290296651824) (lf 14832804045) (lf 14832804045)) (lf 3277151) (lf 918834384642506806))) (node (node (node (lf 352267) (lf 1008918473160097856) (lf 352267) (lf 352267)) (node (lf 93696104730989123407855654) (lf 7969849198544423469064) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1630363545429098538) (lf 131948912115723)) (node (node (lf 972878685320413320) (lf 8634040113371674230868) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 125908377247941) (lf 8560036929110215540756) (lf 125908377247941) (lf 125908377247941)) (lf 135255501242552) (lf 8486466129995403804700)) (node (node (lf 99517413499043) (lf 137998105133068) (lf 99517413499043) (lf 99517413499043)) (node (lf 117112149942421) (lf 7969876235535350530084) (lf 117112149942421) (lf 117112149942421)) (lf 3309873) (lf 8264979113515059462196)) (node (node (lf 1351104630041640972) (lf 16845226058) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123709823844512) (lf 101162452303928) (lf 123709823844512) (lf 123709823844512)) (lf 3457387) (lf 8265096208204882935862))) (node (node (node (lf 1140957193) (lf 1053959967663112256) (lf 1140957193) (lf 1140957193)) (node (lf 12416639157) (lf 7231790286609372577804) (lf 12416639157) (lf 12416639157)) (lf 15906480301) (lf 119855223881739)) (node (node (lf 18143888236557) (lf 1008923972731666518) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933166964745) (lf 828746998529589274) (lf 48933166964745) (lf 48933166964745)) (lf 1040497) (lf 8264952087519248678956)) (node (node (lf 15436406946) (lf 137999044952090) (lf 15436406946) (lf 15436406946)) (node (lf 53332287332425) (lf 8560081975002093977638) (lf 53332287332425) (lf 53332287332425)) (lf 3277119) (lf 98964502806580)) (node (node (lf 3288719399) (lf 6493920521460625080328) (lf 3288719399) (lf 3288719399)) (node (lf 57731139018789) (lf 1044953867785797702) (lf 57731139018789) (lf 57731139018789)) (lf 3416479) (lf 8855446061760190873654)))) (node (node (node (node (lf 1597603) (lf 1053944574500208698) (lf 1597603) (lf 1597603)) (node (lf 3959857203) (lf 738665111987978248) (lf 3959857203) (lf 3959857203)) (lf 61029808136231) (lf 1053941275965161483)) (node (node (lf 14295408787) (lf 128651317035072) (lf 14295408787) (lf 14295408787)) (node (lf 35738356244535) (lf 7010510422517748121612) (lf 35738356244535) (lf 35738356244535)) (lf 2056439) (lf 6863008536317934354460)) (node (node (lf 4228112411) (lf 1080987064327864416) (lf 4228112411) (lf 4228112411)) (node (lf 15906480325) (lf 6494001601647080685604) (lf 15906480325) (lf 15906480325)) (lf 3244303) (lf 1080958476085624876)) (node (node (lf 7046897713) (lf 1130504672948715562) (lf 7046897713) (lf 7046897713)) (node (lf 121510733439131) (lf 8560081977201117233194) (lf 121510733439131) (lf 121510733439131)) (lf 3490133) (lf 837769590544482358))) (node (node (node (lf 11074183301) (lf 112155286896704) (lf 11074183301) (lf 11074183301)) (node (lf 1387137825643986964) (lf 7969786148149640167432) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 7047274569) (lf 117653516058631)) (node (node (lf 1777825) (lf 128651317035080) (lf 1777825) (lf 1777825)) (node (lf 5033746499) (lf 1044912086746726412) (lf 5033746499) (lf 5033746499)) (lf 7986798647) (lf 1035913683047809052)) (node (node (lf 12013838499) (lf 1130500272620437512) (lf 12013838499) (lf 12013838499)) (node (lf 14698602707) (lf 7969786163542802956324) (lf 14698602707) (lf 14698602707)) (lf 3244321) (lf 8486529189186280128556)) (node (node (lf 128655344107691) (lf 138001058218040) (lf 128655344107691) (lf 128655344107691)) (node (lf 53332690034775) (lf 855785088968278072) (lf 53332690034775) (lf 53332690034775)) (lf 3375461) (lf 1008906378532094006))) (node (node (node (lf 80999653353768227677749252) (lf 963886874261880896) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819308727) (lf 7969876220142187741192) (lf 12819308727) (lf 12819308727)) (lf 137454793089250) (lf 1026932871938015243)) (node (node (lf 85232590831888008332066826) (lf 8412724220483030745172) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 954875284410613892) (lf 828743701605318676) (lf 954875284410613892) (lf 954875284410613892)) (lf 2056379) (lf 8412724189696705167388)) (node (node (lf 125906229502117) (lf 1130491477332590612) (lf 125906229502117) (lf 125906229502117)) (node (lf 990910679573217428) (lf 1044925280483328036) (lf 990910679573217428) (lf 990910679573217428)) (lf 3473717) (lf 954862082686713908)) (node (node (lf 103915460059301) (lf 5460866824533992112136) (lf 103915460059301) (lf 103915460059301)) (node (lf 7181492323) (lf 7969876249829001691198) (lf 7181492323) (lf 7181492323)) (lf 3285391) (lf 954863185017077814))) (node (node (node (lf 3288473609) (lf 1026940568519524416) (lf 3288473609) (lf 3288473609)) (node (lf 1414164371814629418) (lf 8559955859918876213260) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 69826572574823) (lf 123153758814219)) (node (node (lf 1279039888305635340) (lf 1080981566769725526) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 57729259970569) (lf 6494001599448057430048) (lf 57729259970569) (lf 57729259970569)) (lf 925761) (lf 819749694476828716)) (node (node (lf 3825524773) (lf 137999447474208) (lf 3825524773) (lf 3825524773)) (node (lf 123709622509781) (lf 828753595867791398) (lf 123709622509781) (lf 123709622509781)) (lf 3211591) (lf 8043744285419708792884)) (node (node (lf 7449468971) (lf 6789095448238279049224) (lf 7449468971) (lf 7449468971)) (lf 1603336999258325028) (lf 85766202163211) (lf 1026920779055136822)))) (node (node (node (node (lf 1409359877) (lf 963872583295090746) (lf 1409359877) (lf 1409359877)) (node (lf 12550840499) (lf 6789149491433807593480) (lf 12550840499) (lf 12550840499)) (lf 108203214782563847118569510) (lf 954863182198259723)) (node (node (lf 14295408773) (lf 1035944469373550664) (lf 14295408773) (lf 14295408773)) (node (lf 69823216672799) (lf 747674511339733004) (lf 69823216672799) (lf 69823216672799)) (lf 2056419) (lf 8264961085922410414108)) (node (node (lf 53330676293661) (lf 8855491123045232099428) (lf 53330676293661) (lf 53330676293661)) (node (lf 1974477) (lf 7969741127546529169444) (lf 1974477) (lf 1974477)) (lf 3195157) (lf 8486421102795223040044)) (node (node (lf 10920940896786177097736) (lf 1130522265135022122) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 137453652033690) (lf 828759093157494832) (lf 137453652033690) (lf 137453652033690)) (lf 3178841) (lf 8043618185729653817398))) (node (node (node (lf 319495) (lf 123151745351744) (lf 319495) (lf 319495)) (node (lf 103915996881045) (lf 828737102924939272) (lf 103915996881045) (lf 103915996881045)) (lf 7584161865) (lf 123151745286155)) (node (node (lf 10805747849) (lf 963882478899740748) (lf 10805747849) (lf 10805747849)) (node (lf 1613893) (lf 693635711173345300) (lf 1613893) (lf 1613893)) (lf 2023607) (lf 954848888547246108)) (node (node (lf 15235080355) (lf 137997836697608) (lf 15235080355) (lf 15235080355)) (node (lf 1744981) (lf 828752496087728164) (lf 1744981) (lf 1744981)) (lf 3457321) (lf 1080958477025542188)) (node (node (lf 26941055131685) (lf 138001460740158) (lf 26941055131685) (lf 26941055131685)) (node (lf 12913288357932669026334) (lf 882806687000985656) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3506533) (lf 1080963973643763766))) (node (node (node (lf 112711552966797) (lf 1035944469373550656) (lf 112711552966797) (lf 112711552966797)) (node (lf 16577454263) (lf 1044909887320539144) (lf 16577454263) (lf 16577454263)) (lf 15906726117) (lf 1026937269984591883)) (node (node (lf 120409073885339) (lf 8486529211176512684116) (lf 120409073885339) (lf 120409073885339)) (node (lf 56630687899719) (lf 6789122479731647971354) (lf 56630687899719) (lf 56630687899719)) (lf 1941725) (lf 1026906485403975708)) (node (node (lf 1026919682631049378) (lf 1130494776270176282) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1761367) (lf 8560262117887677497380) (lf 1761367) (lf 1761367)) (lf 3408183) (lf 1026919677798383668)) (node (node (lf 97318390243469) (lf 6493884492663606050824) (lf 97318390243469) (lf 97318390243469)) (node (lf 15369789603) (lf 8560262132181328658494) (lf 15369789603) (lf 15369789603)) (lf 3391859) (lf 8634040096878999814198))) (node (node (node (lf 1220755) (lf 1026943867054456896) (lf 1220755) (lf 1220755)) (node (lf 105015911211163) (lf 7231817308207136849932) (lf 105015911211163) (lf 105015911211163)) (lf 69826438291503) (lf 126452293746699)) (node (node (lf 88521223348365) (lf 1026940570264436826) (lf 88521223348365) (lf 88521223348365)) (node (lf 99135754527523827993837576) (lf 8560036935707285307424) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 3318163) (lf 8486322023603420708908)) (node (node (lf 3288653833) (lf 137999715713060) (lf 3288653833) (lf 3288653833)) (node (lf 15101272279) (lf 828753598283710502) (lf 15101272279) (lf 15101272279)) (lf 3457353) (lf 8265123228703135580212)) (node (node (lf 1450033) (lf 6789122469836043321352) (lf 1450033) (lf 1450033)) (lf 130307766132901) (lf 85770362912779) (lf 1080963974583681078))))) (node (node (node (node (node (lf 548883) (lf 1008908577555349562) (lf 548883) (lf 548883)) (node (lf 91882494649641645491191824) (lf 6125057697579801018376) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1044961022799544484) (lf 1053936877918584843)) (node (node (lf 1220629) (lf 1035953265466703936) (lf 1220629) (lf 1220629)) (node (lf 12685107381) (lf 7231844329804901122060) (lf 12685107381) (lf 12685107381)) (lf 132507057856689) (lf 7822194192156302082076)) (node (node (lf 8117414157133615939732) (lf 1053962168028708954) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12175328519691862294538) (lf 7969822190140798730272) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 3326217) (lf 94562832351276)) (node (node (lf 3825606693) (lf 1130504672680280102) (lf 3825606693) (lf 3825606693)) (node (lf 1843417) (lf 7969876236634862157862) (lf 1843417) (lf 1843417)) (lf 3457357) (lf 8634085131775761973300))) (node (node (node (lf 9463472261) (lf 8486511182484352008250) (lf 9463472261) (lf 9463472261)) (node (lf 12282388627) (lf 8560036922513145774088) (lf 12282388627) (lf 12282388627)) (lf 135255434215590) (lf 102258876825611)) (node (node (lf 14362787986) (lf 1035947767908483144) (lf 14362787986) (lf 14362787986)) (node (lf 12819316918) (lf 8560081960708442816524) (lf 12819316918) (lf 12819316918)) (lf 1728691) (lf 8264979100320919928860)) (node (node (lf 15033704604) (lf 1080992561886003306) (lf 15033704604) (lf 15033704604)) (node (lf 5839167571) (lf 765702101572861988) (lf 5839167571) (lf 5839167571)) (lf 3375389) (lf 8265105209906579554348)) (node (node (lf 90067113590792198824411146) (lf 138000521019440) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101305045) (lf 8560145030894435418160) (lf 15101305045) (lf 15101305045)) (lf 3490139) (lf 8855274924974350483510))) (node (node (node (lf 1122436) (lf 8456306752) (lf 1122436) (lf 1122436)) (node (lf 846777897163456660) (lf 828737105609293832) (lf 846777897163456660) (lf 846777897163456660)) (lf 131957033582820) (lf 8456241163)) (node (node (lf 12416458889) (lf 1035940072937799756) (lf 12416458889) (lf 12416458889)) (node (lf 117111747289283) (lf 8560027921910960783380) (lf 117111747289283) (lf 117111747289283)) (lf 16510681304) (lf 8486457122796149047324)) (node (node (lf 6778363941) (lf 1130491476795719692) (lf 6778363941) (lf 6778363941)) (node (lf 1531270608053633044) (lf 8560145024297365651492) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3457325) (lf 8855256909476329340980)) (node (node (lf 1351106279510458404) (lf 16845226054) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6510338081) (lf 972878680487936056) (lf 6510338081) (lf 6510338081)) (lf 3539303) (lf 8633995060882726027318))) (node (node (node (lf 918828892453707908) (lf 1008923970718318656) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362543159) (lf 6493920523659648335884) (lf 4362543159) (lf 4362543159)) (lf 16175177901) (lf 1053962166686400519)) (node (node (lf 119859250946194) (lf 8412724221582542372950) (lf 119859250946194) (lf 119859250946194)) (node (lf 57729259987013) (lf 7969741122048971030554) (lf 57729259987013) (lf 57729259987013)) (lf 8523735103) (lf 810742495222071340)) (node (node (lf 6912663591) (lf 137999044657178) (lf 6912663591) (lf 6912663591)) (node (lf 53332287348821) (lf 7231916401692590342182) (lf 53332287348821) (lf 53332287348821)) (lf 3473723) (lf 918833285130944564)) (node (node (lf 8707709974640019669132) (lf 5682263782215928414216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772442787) (lf 8560262135479863541828) (lf 15772442787) (lf 15772442787)) (lf 3449251) (lf 981884782781349942)))) (node (node (node (node (lf 1597573) (lf 1080966172667019322) (lf 1597573) (lf 1597573)) (node (lf 16107577516) (lf 738665110377365512) (lf 16107577516) (lf 16107577516)) (lf 61029942616135) (lf 98960341893131)) (node (node (lf 10182981059645553156100) (lf 1080990361923141696) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12685058205) (lf 8560027917512914272268) (lf 12685058205) (lf 12685058205)) (lf 811059) (lf 7896017197248293535772)) (node (node (lf 2214846491) (lf 8855473106447699329120) (lf 2214846491) (lf 2214846491)) (node (lf 182524098199564) (lf 972865486348402720) (lf 182524098199564) (lf 182524098199564)) (lf 3260685) (lf 1008900880973955116)) (node (node (lf 7046897701) (lf 137999850127398) (lf 7046897701) (lf 7046897701)) (node (lf 1558297154224275482) (lf 8560262118987189125158) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391829) (lf 1035926878798266420))) (node (node (node (lf 10000375941) (lf 1035930177333149754) (lf 10000375941) (lf 10000375941)) (node (lf 1387139475112869924) (lf 7010555456314998652936) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 7047274597) (lf 112155286831115)) (node (node (lf 1777813) (lf 123153758814280) (lf 1777813) (lf 1777813)) (node (lf 4362592305) (lf 855760899980902412) (lf 4362592305) (lf 4362592305)) (lf 8523800663) (lf 981870486714056732)) (node (node (lf 3422871587) (lf 1130493675550572552) (lf 3422871587) (lf 3422871587)) (node (lf 14698586323) (lf 7231916400593078714404) (lf 14698586323) (lf 14698586323)) (lf 3522845) (lf 8412724198492798189612)) (node (node (lf 129205167022243) (lf 1130507972423172152) (lf 129205167022243) (lf 129205167022243)) (node (lf 14832803997) (lf 972874282441424944) (lf 14832803997) (lf 14832803997)) (lf 3318163) (lf 954863182198341686))) (node (node (node (lf 614411) (lf 1026932871938015296) (lf 614411) (lf 614411)) (node (lf 11437512784544570728498) (lf 855758702299824136) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 1630363545428901930) (lf 954875276826345483)) (node (node (lf 1269787) (lf 8855401042256591503444) (lf 1269787) (lf 1269787)) (node (lf 117111747289221) (lf 8560081965106489327636) (lf 117111747289221) (lf 117111747289221)) (lf 15571026104) (lf 8855401011470265925660)) (node (node (lf 125905692565667) (lf 137998105296908) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510599237829) (lf 8560172045895129923620) (lf 121510599237829) (lf 121510599237829)) (lf 3375413) (lf 837768495193604148)) (node (node (lf 1351106279510409228) (lf 138004279394398) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1859683) (lf 1044936275599638584) (lf 1859683) (lf 1859683)) (lf 3506539) (lf 8412670160794827784246))) (node (node (node (lf 2214731789) (lf 1080981565829988416) (lf 2214731789) (lf 2214731789)) (node (lf 1515703) (lf 666609715362562060) (lf 1515703) (lf 1515703)) (lf 8855504637150434525356) (lf 1026943867054456843)) (node (node (lf 15944730714125) (lf 1026938371241181270) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259986953) (lf 828747000140202010) (lf 57729259986953) (lf 57729259986953)) (lf 1040481) (lf 8486313016404165951532)) (node (node (lf 126456052375714) (lf 1130496975696117792) (lf 126456052375714) (lf 126456052375714)) (node (lf 12691792317210438565960) (lf 7010591501604692099110) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3350935) (lf 7822338320538517733428)) (node (node (lf 4228259887) (lf 6789068426640514777096) (lf 4228259887) (lf 4228259887)) (lf 1603338648727339076) (lf 3383707) (lf 1008906380545622070)))) (node (node (node (node (lf 106663500726404) (lf 102263037689914) (lf 106663500726404) (lf 106663500726404)) (node (lf 3557187603) (lf 8560027915313891016712) (lf 3557187603) (lf 3557187603)) (lf 108203214782563847118798918) (lf 1080962874132037643)) (node (node (lf 12147990677) (lf 131949851967552) (lf 12147990677) (lf 12147990677)) (node (lf 69823350956091) (lf 7969741114352389636108) (lf 69823350956091) (lf 69823350956091)) (lf 2023651) (lf 819740898383806492)) (node (node (lf 6375596059) (lf 8634112179761805312100) (lf 6375596059) (lf 6375596059)) (node (lf 13758931085) (lf 6789149506826970382372) (lf 13758931085) (lf 13758931085)) (lf 3260687) (lf 94566456229932)) (node (node (lf 7046832137) (lf 1130507971483648042) (lf 7046832137) (lf 7046832137)) (node (lf 137453719216338) (lf 7010591503803715354666) (lf 137453719216338) (lf 137453719216338)) (lf 3539285) (lf 837769591081353270))) (node (node (node (lf 13221666949) (lf 116553870278720) (lf 13221666949) (lf 13221666949)) (node (lf 1387139475112755220) (lf 8560081958509419560968) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 62129454227529) (lf 117653516058635)) (node (node (lf 1515657) (lf 131949851967560) (lf 1515657) (lf 1515657)) (node (lf 14161584323) (lf 6789095454835348815892) (lf 14161584323) (lf 14161584323)) (lf 7986667575) (lf 1053928081825726492)) (node (node (lf 15235063971) (lf 1130504670667014152) (lf 15235063971) (lf 15235063971)) (node (lf 14430134467) (lf 8560081973902582349860) (lf 14430134467) (lf 14430134467)) (lf 3277089) (lf 1026915281496997932)) (node (node (lf 1053944578930204834) (lf 138001460543550) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 69825498701915) (lf 7969849224932702535736) (lf 69825498701915) (lf 69825498701915)) (lf 3391845) (lf 1026920777310011446))) (node (node (node (lf 81000833945388945089052676) (lf 981901273039798336) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416639143) (lf 882780300064096264) (lf 12416639143) (lf 12416639143)) (lf 137454793089194) (lf 1053954470104891403)) (node (node (lf 85232590957989897477251082) (lf 8486511196778003169364) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1026932878448541828) (lf 8560117993903508357140) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2056429) (lf 8486511165991677591580)) (node (node (lf 125905692565637) (lf 137998642298900) (lf 125905692565637) (lf 125905692565637)) (node (lf 972894631594852500) (lf 90166262317092) (lf 972894631594852500) (lf 972894631594852500)) (lf 3506485) (lf 963869282075672628)) (node (node (lf 95119232770189) (lf 5682227753418909384712) (lf 95119232770189) (lf 95119232770189)) (node (lf 15504023779) (lf 8560172060188781084734) (lf 15504023779) (lf 15504023779)) (lf 3309935) (lf 8265105215404137693238))) (node (node (node (lf 3288604689) (lf 1035947767908483136) (lf 3288604689) (lf 3288604689)) (node (lf 1414164371814629402) (lf 666609718046916620) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 62129856897071) (lf 1053967664244621323)) (node (node (lf 1279038238836817932) (lf 8486511200076538052698) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57730333745161) (lf 6789149504627947126816) (lf 57730333745161) (lf 57730333745161)) (lf 794689) (lf 7822239236948668891180)) (node (node (lf 2617548809) (lf 137999447605280) (lf 2617548809) (lf 2617548809)) (node (lf 14564384981) (lf 7969822193439333613606) (lf 14564384981) (lf 14564384981)) (lf 3227975) (lf 8265105214304626065460)) (node (node (lf 4228243495) (lf 7969687068957837836296) (lf 4228243495) (lf 4228243495)) (lf 1603338648727093284) (lf 1026906483658555403) (lf 1035927978309894198)))) (node (node (node (node (lf 4630585349) (lf 8265123232001670463546) (lf 4630585349) (lf 4630585349)) (node (lf 12148170915) (lf 7010510420318724866056) (lf 12148170915) (lf 12148170915)) (lf 128108608643239) (lf 1008906378532012043)) (node (node (lf 14295670933) (lf 1053958868151468104) (lf 14295670933) (lf 14295670933)) (node (lf 96114251527134608856825886) (lf 765688907433328652) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 2056403) (lf 8412535038512355262492)) (node (node (lf 10625612834976808796176) (lf 1053967665586847844) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1974497) (lf 747687704405524516) (lf 1974497) (lf 1974497)) (lf 3227925) (lf 7896161321232462676012)) (node (node (lf 10920940896786848202760) (lf 138000118562858) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 15101305051) (lf 7969822198936891752496) (lf 15101305051) (lf 15101305051)) (lf 3277145) (lf 8264979114614571089974))) (node (node (node (lf 581639) (lf 125351037042752) (lf 581639) (lf 581639)) (node (lf 846777897163571364) (lf 828737103193374728) (lf 846777897163571364) (lf 846777897163571364)) (lf 132506789404901) (lf 125351036977163)) (node (node (lf 12416458901) (lf 981896877409255500) (lf 12416458901) (lf 12416458901)) (node (lf 46734412161093) (lf 6789122476433113088020) (lf 46734412161093) (lf 46734412161093)) (lf 16577781975) (lf 85770363273244)) (node (node (lf 15235113123) (lf 137997836861448) (lf 15235113123) (lf 15235113123)) (node (lf 48933972369429) (lf 7969822192339821985828) (lf 48933972369429) (lf 48933972369429)) (lf 3522857) (lf 819754092523339828)) (node (node (lf 26941055131661) (lf 1130531062570352702) (lf 26941055131661) (lf 26941055131661)) (node (lf 12913288357932668993566) (lf 7969876246530466807864) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3539301) (lf 100064014368822))) (node (node (node (lf 94568470126724) (lf 1053958868151468096) (lf 94568470126724) (lf 94568470126724)) (node (lf 9076653869361651925158) (lf 8560262102494514708488) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15906726093) (lf 1053958868151468043)) (node (node (lf 102265051635858) (lf 1026937271729553492) (lf 102265051635858) (lf 102265051635858)) (node (lf 12027664485213765386246) (lf 7010483408616565243930) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1941693) (lf 8855473069064303984668)) (node (node (lf 1026915284114751620) (lf 1130496975293464602) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 52232775721031) (lf 1044925280886259748) (lf 52232775721031) (lf 52232775721031)) (lf 3473719) (lf 1035926877187342388)) (node (node (lf 130304007577741) (lf 6789032397843495747592) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772475619) (lf 1044939574134685758) (lf 15772475619) (lf 15772475619)) (lf 3424627) (lf 963870384271835190))) (node (node (node (lf 10403094675) (lf 1035951066443415616) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 693631313126834188) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 13503584177088541540398) (lf 1080992560946429963)) (node (node (lf 103914654638221) (lf 8634112174264247173210) (lf 103914654638221) (lf 103914654638221)) (node (lf 12101532535098123517960) (lf 7969786161343779700768) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 3547567) (lf 8855256905078282829868)) (node (node (lf 7046832167) (lf 137999715745828) (lf 7046832167) (lf 7046832167)) (node (lf 1777879) (lf 7969849215037097885734) (lf 1777879) (lf 1777879)) (lf 3490121) (lf 8634058110177997701172)) (node (node (lf 4362477615) (lf 7231844327605877866504) (lf 4362477615) (lf 4362477615)) (lf 128108474179749) (lf 810742494416699403) (lf 102259413745722))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1026922976333267002) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450156) (lf 6493992579054663139336) (lf 1450156) (lf 1450156)) (lf 1062975421309026468) (lf 1080958476085461003)) (node (node (lf 46732801187861) (lf 1053967664244621376) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107373) (lf 720652910891106316) (lf 12685107373) (lf 12685107373)) (lf 16175145137) (lf 7895981168451274506268)) (node (node (lf 8117414157133615939724) (lf 1080983765792981082) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1679437) (lf 7969849211738563002400) (lf 1679437) (lf 1679437)) (lf 3178765) (lf 954857684640202796)) (node (node (lf 3288637449) (lf 1130507971215212582) (lf 3288637449) (lf 3288637449)) (node (lf 1794139) (lf 882796792738512934) (lf 1794139) (lf 1794139)) (lf 3490125) (lf 8855446060660679245876))) (node (node (node (lf 10000343173) (lf 1008908579568877626) (lf 10000343173) (lf 10000343173)) (node (lf 12550824099) (lf 6789167505832317108232) (lf 12550824099) (lf 12550824099)) (lf 1908841) (lf 1026922976333217803)) (node (node (lf 1319061) (lf 119855223881800) (lf 1319061) (lf 1319061)) (node (lf 35738356228145) (lf 7231952416195958210572) (lf 35738356228145) (lf 35738356228145)) (lf 1126035161941164210) (lf 837755301054070812)) (node (node (lf 1335331) (lf 1130480481410842632) (lf 1335331) (lf 1335331)) (node (lf 6107603027) (lf 7969759141945038684196) (lf 6107603027) (lf 6107603027)) (lf 3440925) (lf 8412679162496524402732)) (node (node (lf 90068884532267569981440010) (lf 138000521052208) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101305037) (lf 882802288686039088) (lf 15101305037) (lf 15101305037)) (lf 3539291) (lf 837769594705231926))) (node (node (node (lf 106507) (lf 954875276826345536) (lf 106507) (lf 106507)) (node (lf 1499191) (lf 7231979435594699227144) (lf 1499191) (lf 1499191)) (lf 61030076604459) (lf 112155286896651)) (node (node (lf 14563942537) (lf 1080976069211586636) (lf 14563942537) (lf 14563942537)) (node (lf 125907840311491) (lf 6494001592850987663380) (lf 125907840311491) (lf 125907840311491)) (lf 16510681272) (lf 954848891365916700)) (node (node (lf 6778429477) (lf 1130494775330652172) (lf 6778429477) (lf 6778429477)) (node (lf 1531272257522401300) (lf 882795691616272420) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3506477) (lf 819754096684089396)) (node (node (lf 11068262641749675245580) (lf 16845094986) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15101304993) (lf 101161378562104) (lf 15101304993) (lf 15101304993)) (lf 3359083) (lf 918834387998048310))) (node (node (node (lf 385041) (lf 1026938369496236096) (lf 385041) (lf 385041)) (node (lf 4362543157) (lf 6789068428839538032652) (lf 4362543157) (lf 4362543157)) (lf 15906676941) (lf 1053962166686400523)) (node (node (lf 1286173) (lf 8634085150467459645526) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 8560036932408750424090) (lf 40136939708425) (lf 40136939708425)) (lf 8523604031) (lf 810742495758942252)) (node (node (lf 88859811120685952352403462) (lf 137999044821018) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48934106603593) (lf 792724798580326438) (lf 48934106603593) (lf 48934106603593)) (lf 3506491) (lf 954862082686779444)) (node (node (lf 8707709976289488437388) (lf 5903624711100845686792) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8634112179769926238370) (lf 1044942873072304196) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3187075) (lf 8412724203990356328502)))) (node (node (node (node (lf 1335443) (lf 102263037624378) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 738665110645800968) (lf 1466419) (lf 1466419)) (lf 61029942616103) (lf 918833285130780683)) (node (node (lf 10537312403) (lf 126452293746752) (lf 10537312403) (lf 10537312403)) (node (lf 12684992669) (lf 6494001588452941152268) (lf 12684992669) (lf 12684992669)) (lf 679987) (lf 8264952078723155656732)) (node (node (lf 4228128799) (lf 1035951068054077536) (lf 4228128799) (lf 4228128799)) (node (lf 1495237412451287052) (lf 1044923081460072480) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3162383) (lf 1026915279751872556)) (node (node (lf 7046733833) (lf 137999850258470) (lf 7046733833) (lf 7046733833)) (node (lf 1558295504352788506) (lf 6789194546121779052586) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424597) (lf 1053941277307781172))) (node (node (node (lf 11074117765) (lf 1053944575842664506) (lf 11074117765) (lf 11074117765)) (node (lf 1387139475112869908) (lf 7231916385199915925512) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 62129454243913) (lf 116553870213127)) (node (node (lf 1319049) (lf 125352782102600) (lf 1319049) (lf 1319049)) (node (lf 35737953509409) (lf 1044912086343794700) (lf 35737953509409) (lf 35737953509409)) (lf 8523800631) (lf 1008892084880932892)) (node (node (lf 11208532131) (lf 1130494775062216712) (lf 11208532131) (lf 11208532131)) (node (lf 14295916739) (lf 792723699068698660) (lf 14295916739) (lf 14295916739)) (lf 3178785) (lf 8486511174787770613804)) (node (node (lf 102266125508770) (lf 138001057923128) (lf 102266125508770) (lf 102266125508770)) (node (lf 14832738461) (lf 1044931877553094704) (lf 14832738461) (lf 14832738461)) (lf 3342687) (lf 963870381587300406))) (node (node (node (lf 1155085) (lf 1080976068271767616) (lf 1155085) (lf 1155085)) (node (lf 11437512781245968695334) (lf 8560145008904202862600) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 1630361895557480490) (lf 981896874993221643)) (node (node (lf 50029725442067) (lf 8265123246295321624660) (lf 50029725442067) (lf 50029725442067)) (node (lf 125907840311429) (lf 7231952420594004721684) (lf 125907840311429) (lf 125907840311429)) (lf 2056427) (lf 8265123215508996046876)) (node (node (lf 125906229436579) (lf 137998105427980) (lf 125906229436579) (lf 125906229436579)) (node (lf 121510330671253) (lf 972867685371658276) (lf 121510330671253) (lf 121510330671253)) (lf 3391797) (lf 98960878862388)) (node (node (lf 97318390292645) (lf 16845226078) (lf 97318390292645) (lf 97318390292645)) (node (lf 6913040483) (lf 1044936276002537528) (lf 6913040483) (lf 6913040483)) (lf 3539307) (lf 8486457137089800208438))) (node (node (node (lf 3288473613) (lf 117656200593472) (lf 3288473613) (lf 3288473613)) (node (lf 1515701) (lf 7969660049559096819724) (lf 1515701) (lf 1515701)) (lf 62129856929895) (lf 1053965465221333003)) (node (node (lf 18143888187405) (lf 1035945570495938646) (lf 18143888187405) (lf 18143888187405)) (node (lf 57730333745221) (lf 972862187813519386) (lf 57730333745221) (lf 57730333745221)) (lf 1040449) (lf 810742499382820908)) (node (node (lf 15436529831) (lf 1130507970812559392) (lf 15436529831) (lf 15436529831)) (node (lf 1549287205854937160) (lf 7231952430489609371686) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3547567) (lf 8265096207105371308084)) (node (node (lf 7449485359) (lf 8559955857719852957704) (lf 7449485359) (lf 7449485359)) (lf 1603338648727339044) (lf 810733698323546123) (lf 8486529194683838267446)))) (node (node (node (node (lf 1089541) (lf 8265096210403906191418) (lf 1089541) (lf 1089541)) (node (lf 3959873587) (lf 738665113061720072) (lf 3959873587) (lf 3959873587)) (lf 108203214782563847118798886) (lf 98964502642699)) (node (node (lf 14295474325) (lf 1035940071326974024) (lf 14295474325) (lf 14295474325)) (node (lf 69823350956087) (lf 747674510265991180) (lf 69823350956087) (lf 69823350956087)) (lf 2023635) (lf 7822239228152575868956)) (node (node (lf 1318945) (lf 8855473108646722584676) (lf 1318945) (lf 1318945)) (node (lf 15906480269) (lf 7231871364596804927524) (lf 15906480269) (lf 15906480269)) (lf 3293455) (lf 94566456295468)) (node (node (lf 7046897673) (lf 138000118366250) (lf 7046897673) (lf 7046897673)) (node (lf 137453719216282) (lf 7010591507102250238000) (lf 137453719216282) (lf 137453719216282)) (lf 3359063) (lf 7822257256844736544822))) (node (node (node (lf 13221798021) (lf 117653516124224) (lf 13221798021) (lf 13221798021)) (node (lf 101716973740197) (lf 7010591485112017682440) (lf 101716973740197) (lf 101716973740197)) (lf 7584161893) (lf 119852807749643)) (node (node (lf 1777801) (lf 8486457149184428113996) (lf 1777801) (lf 1777801)) (node (lf 15235326147) (lf 7010456383720266088468) (lf 15235326147) (lf 15235326147)) (lf 2023655) (lf 1080949679992602652)) (node (node (lf 11476983971) (lf 1130507969201946632) (lf 11476983971) (lf 11476983971)) (node (lf 14430134419) (lf 7010591500505180471332) (lf 14430134419) (lf 14430134419)) (lf 3227943) (lf 8855473077860397006892)) (node (node (lf 128655344099490) (lf 138001460576318) (lf 128655344099490) (lf 128655344099490)) (node (lf 69825498701911) (lf 8560145035292481929272) (lf 69825498701911) (lf 69825498701911)) (lf 3424613) (lf 1035927976698970166))) (node (node (node (lf 81000834017446539126980612) (lf 1008922871206674496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819292339) (lf 8560172030501967134728) (lf 12819292339) (lf 12819292339)) (lf 1126029664987136170) (lf 1080976068271767563)) (node (node (lf 85232590957989897410068490) (lf 8634085149367948017748) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026937276495052932) (lf 8560172037099036901396) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2056413) (lf 8855446047466539712540)) (node (node (lf 125906229436549) (lf 1130491477735243802) (lf 125906229436549) (lf 125906229436549)) (node (lf 990909030104334484) (lf 1044925280483360804) (lf 990909030104334484) (lf 990909030104334484)) (lf 3522869) (lf 981883680853590068)) (node (node (lf 130303739125925) (lf 5903588682303826657288) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772459235) (lf 972881979022819390) (lf 15772459235) (lf 15772459235)) (lf 3482023) (lf 8412679167994082541622))) (node (node (node (lf 1204243) (lf 1080983764853276736) (lf 1204243) (lf 1204243)) (node (lf 1414164371814563866) (lf 6789095450437302304780) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 69826438324327) (lf 1080989262411497483)) (node (node (lf 88521223397525) (lf 8855446081551400173658) (lf 88521223397525) (lf 88521223397525)) (node (lf 12101532535098123534404) (lf 7010510433512864399392) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 3195139) (lf 7896026213243641315372)) (node (node (lf 7046750245) (lf 1130494776941264932) (lf 7046750245) (lf 7046750245)) (node (lf 14564384981) (lf 828753597209968678) (lf 14564384981) (lf 14564384981)) (lf 3260743) (lf 8634040095779488186420)) (node (node (lf 7449468967) (lf 6125039683181291503624) (lf 7449468967) (lf 7449468967)) (lf 128108474425541) (lf 1053928081825431563) (lf 8855491097756464660534)))) (node (node (node (node (lf 1409392645) (lf 8486484160886587736122) (lf 1409392645) (lf 1409392645)) (node (lf 12148170899) (lf 7231871349203642138632) (lf 12148170899) (lf 12148170899)) (lf 135805324288167) (lf 1026920777309929483)) (node (node (lf 7822230220957683957892) (lf 116556688949320) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819316918) (lf 7969759128750899150860) (lf 12819316918) (lf 12819316918)) (lf 2056371) (lf 8486322014807327686684)) (node (node (lf 10625756950164884652048) (lf 1080989263351119972) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 16175079629) (lf 8560036937906308562980) (lf 16175079629) (lf 16175079629)) (lf 3162395) (lf 8412670155297269645356)) (node (node (lf 10920940896786848186376) (lf 138000118693930) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 14832853205) (lf 8560118009296671146032) (lf 14832853205) (lf 14832853205)) (lf 3359067) (lf 8412553067204515938358))) (node (node (node (lf 1122313) (lf 126450682888256) (lf 1122313) (lf 1122313)) (node (lf 846777897163571348) (lf 7969822176946659196936) (lf 846777897163571348) (lf 846777897163571348)) (lf 15638257893) (lf 126450682822667)) (node (node (lf 14563942549) (lf 1008918475173527628) (lf 14563942549) (lf 14563942549)) (node (lf 55530505183301) (lf 7010483405318030360596) (lf 55530505183301) (lf 55530505183301)) (lf 16577798361) (lf 7896161312436369653788)) (node (node (lf 1351717) (lf 137997836992520) (lf 1351717) (lf 1351717)) (node (lf 48933972254741) (lf 8560118002699601379364) (lf 48933972254741) (lf 48933972254741)) (lf 3195179) (lf 8264961099116549947444)) (node (node (lf 24741897609229) (lf 138001460871230) (lf 24741897609229) (lf 24741897609229)) (node (lf 12913288357382577635358) (lf 882806688343162936) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3359079) (lf 1008906378532159542))) (node (node (node (lf 112160656171140) (lf 1080980466318344256) (lf 112160656171140) (lf 112160656171140)) (node (lf 1515577) (lf 5903624713299868942348) (lf 1515577) (lf 1515577)) (lf 15906726061) (lf 1080980466318344203)) (node (node (lf 119857237680274) (lf 1035944470984310868) (lf 119857237680274) (lf 119857237680274)) (node (lf 12027736542807803314182) (lf 7231844337501482516506) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1810621) (lf 1035913684658733084)) (node (node (lf 1026919682161262724) (lf 1130500273828397082) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 103367511432038939215151174) (lf 6789167522324991524902) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3522871) (lf 1053941275965259828)) (node (node (lf 103915460010125) (lf 7231754255613330292744) (lf 103915460010125) (lf 103915460010125)) (node (lf 15504007363) (lf 1044939574537420862) (lf 15504007363) (lf 15504007363)) (lf 3506547) (lf 8265123229802647207990))) (node (node (node (lf 1269907) (lf 1053965465221333056) (lf 1269907) (lf 1269907)) (node (lf 9224227824150620029082) (lf 693631313395269644) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1974385) (lf 128651317035019)) (node (node (lf 121506840682637) (lf 8855473103149164445786) (lf 121506840682637) (lf 121506840682637)) (node (lf 50032947060803) (lf 8560081971703559094304) (lf 50032947060803) (lf 50032947060803)) (lf 3178761) (lf 819749698637578284)) (node (node (lf 3825524745) (lf 137999716040740) (lf 3825524745) (lf 3825524745)) (node (lf 15101272277) (lf 855775194974240806) (lf 15101272277) (lf 15101272277)) (lf 3162443) (lf 981883683269722164)) (node (node (lf 4362477613) (lf 720650711867850760) (lf 4362477613) (lf 4362477613)) (lf 130307497435301) (lf 94562295316491) (lf 954865381221597242))))) (node (node (node (node (node (lf 1204357) (lf 1035930175722225722) (lf 1204357) (lf 1204357)) (node (lf 16107577516) (lf 6789140484234552836104) (lf 16107577516) (lf 16107577516)) (lf 1062977070777794724) (lf 94566456066059)) (node (node (lf 10182836931262867980292) (lf 1080989262411497536) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12685107357) (lf 738667309669056524) (lf 12685107357) (lf 12685107357)) (lf 132506990739632) (lf 774704906270769180)) (node (node (lf 8117414155484147122316) (lf 8486529217773582450784) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 42336231399437) (lf 882793492593016864) (lf 42336231399437) (lf 42336231399437)) (lf 3195149) (lf 963864884029161516)) (node (node (lf 7046832165) (lf 137999849930790) (lf 7046832165) (lf 7046832165)) (node (lf 52232909840411) (lf 972868784883286054) (lf 52232909840411) (lf 52232909840411)) (lf 3539277) (lf 1008905281033994292))) (node (node (node (lf 11074084997) (lf 1026922978078392378) (lf 11074084997) (lf 11074084997)) (node (lf 12550824083) (lf 7969759126551875895304) (lf 12550824083) (lf 12550824083)) (lf 62129454243941) (lf 1080966172666970123)) (node (node (lf 1220745) (lf 1035951066443415624) (lf 1220745) (lf 1220745)) (node (lf 35738356228129) (lf 828739301948194828) (lf 35738356228129) (lf 35738356228129)) (lf 2023543) (lf 85766739329052)) (node (node (lf 2617548835) (lf 1130488177992351752) (lf 2617548835) (lf 2617548835)) (node (lf 6107619411) (lf 8560054952304818077732) (lf 6107619411) (lf 6107619411)) (lf 3473693) (lf 8855401020266358947884)) (node (node (lf 129204227498147) (lf 138000521216048) (lf 129204227498147) (lf 129204227498147)) (node (lf 15101304989) (lf 7969876242132420296752) (lf 15101304989) (lf 15101304989)) (lf 3162463) (lf 100060390490166))) (node (node (node (lf 221195) (lf 963882476215304256) (lf 221195) (lf 221195)) (node (lf 34638441930791) (lf 855758700689211400) (lf 34638441930791) (lf 34638441930791)) (lf 1630363545429098570) (lf 128649974579211)) (node (node (lf 14564139145) (lf 8412679184486756958292) (lf 14564139145) (lf 14564139145)) (node (lf 125908377182403) (lf 6789149498030877360148) (lf 125908377182403) (lf 125908377182403)) (lf 16510550200) (lf 8265105201110486532124)) (node (node (lf 55528894341157) (lf 1130507969470382092) (lf 55528894341157) (lf 55528894341157)) (node (lf 119311307530437) (lf 882795691884707876) (lf 119311307530437) (lf 119311307530437)) (lf 3522861) (lf 837768491032854580)) (node (node (lf 1351106279510458380) (lf 138004279394378) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15101272225) (lf 1044936275599605816) (lf 15101272225) (lf 15101272225)) (lf 3441003) (lf 7896161326730020814902))) (node (node (node (lf 9961448981879765155846) (lf 1035945568885194816) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 12416639157) (lf 7010429357724455305228) (lf 12416639157) (lf 12416639157)) (lf 15906676909) (lf 1080983764853276683)) (node (node (lf 18143888236565) (lf 8855446079352376918102) (lf 18143888236565) (lf 18143888236565)) (node (lf 57730333745223) (lf 7231952423892539605018) (lf 57730333745223) (lf 57730333745223)) (lf 69826438225983) (lf 7822230229749414133804)) (node (node (lf 12215181474) (lf 1130531060154433562) (lf 12215181474) (lf 12215181474)) (node (lf 53332287348809) (lf 7969786164642314584102) (lf 53332287348809) (lf 53332287348809)) (lf 3522875) (lf 1008905279020531764)) (node (node (lf 3288719403) (lf 6124985639985762959368) (lf 3288719403) (lf 3288719403)) (node (lf 1876069) (lf 118753564753990) (lf 1876069) (lf 1876069)) (lf 3219847) (lf 8486511180285328752694)))) (node (node (node (node (lf 1597587) (lf 981886979388538938) (lf 1597587) (lf 1597587)) (node (lf 3691421747) (lf 7969732104954111623176) (lf 3691421747) (lf 3691421747)) (lf 57731273252903) (lf 1026919677798285323)) (node (node (lf 12147925139) (lf 1080992560946430016) (lf 12147925139) (lf 12147925139)) (node (lf 1564735) (lf 6789149493632830849036) (lf 1564735) (lf 1564735)) (lf 1666396739890462770) (lf 8412526031313100505116)) (node (node (lf 6375612447) (lf 1053965466563592288) (lf 6375612447) (lf 6375612447)) (node (lf 14832738501) (lf 1044923081863004192) (lf 14832738501) (lf 14832738501)) (lf 3211535) (lf 1035922479140831276)) (node (node (lf 3825606665) (lf 1130500274902138922) (lf 3825606665) (lf 3825606665)) (node (lf 12765570287405265141786) (lf 7969786166841337839658) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3473749) (lf 1080962875072053300))) (node (node (node (lf 13221601413) (lf 1080966173606936634) (lf 13221601413) (lf 13221601413)) (node (lf 11363446580124630417428) (lf 792708305905909768) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7584161895) (lf 116553870213131)) (node (node (lf 1515681) (lf 126452293746760) (lf 1515681) (lf 1515681)) (node (lf 4765294659) (lf 76972122783756) (lf 4765294659) (lf 4765294659)) (lf 7986798679) (lf 1026906483658850332)) (node (node (lf 11476967587) (lf 1130496974085505032) (lf 11476967587) (lf 11476967587)) (node (lf 14295916691) (lf 792723699337134116) (lf 14295916691) (lf 14295916691)) (lf 3211553) (lf 1008900882987483180)) (node (node (lf 128654404575394) (lf 138001058086968) (lf 128654404575394) (lf 128654404575394)) (node (lf 8265136760400524181660) (lf 7231979461982978293816) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3514795) (lf 981884780365217846))) (node (node (node (lf 42334217805837) (lf 112158642372672) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437512784544503578662) (lf 882780298453483528) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 13355938164155175485482) (lf 1008918473160097803)) (node (node (lf 50031738724379) (lf 981901275455766612) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026937276964839618) (lf 828743699994705940) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 2056411) (lf 981870489130188828)) (node (node (lf 99517413499013) (lf 1130488178797658132) (lf 99517413499013) (lf 99517413499013)) (node (lf 990910679573217476) (lf 90166262284324) (lf 990910679573217476) (lf 990910679573217476)) (lf 3424565) (lf 918833285130879028)) (node (node (lf 97318390292621) (lf 138004279443560) (lf 97318390292621) (lf 97318390292621)) (node (lf 7181475939) (lf 882809985267433534) (lf 7181475939) (lf 7181475939)) (lf 3244399) (lf 8634031089679745056822))) (node (node (node (lf 2214731785) (lf 1008926169741606976) (lf 2214731785) (lf 2214731785)) (node (lf 34638576050203) (lf 666609716973174796) (lf 34638576050203) (lf 34638576050203)) (lf 69826572574827) (lf 1080987063388209163)) (node (node (lf 1279039888305635348) (lf 1053959969005453398) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 48933166948361) (lf 6493992592248802672672) (lf 48933166948361) (lf 48933166948361)) (lf 925793) (lf 6863008545114027376684)) (node (node (lf 3288653861) (lf 137999447310368) (lf 3288653861) (lf 3288653861)) (node (lf 1549291054346977352) (lf 828753595599355942) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3162439) (lf 954862085505450036)) (node (node (lf 4228243499) (lf 5903651732698609958920) (lf 4228243499) (lf 4228243499)) (lf 13134550210374361710628) (lf 837755296490422283) (lf 8634103147273783115830)))) (node (node (node (node (lf 872488965) (lf 954865384040333370) (lf 872488965) (lf 872488965)) (node (lf 12282405043) (lf 6494001586253917896712) (lf 12282405043) (lf 12282405043)) (lf 108203214755541699262988326) (lf 100059853537291)) (node (node (lf 12147925125) (lf 112158642372680) (lf 12147925125) (lf 12147925125)) (node (lf 69823216705591) (lf 8560036924712169029644) (lf 69823216705591) (lf 69823216705591)) (lf 2023603) (lf 7896026204447548293148)) (node (node (lf 35736342749213) (lf 1035953267077333092) (lf 35736342749213) (lf 35736342749213)) (node (lf 1062970472097415308) (lf 747687702794911780) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3326223) (lf 7822338316140471222316)) (node (node (lf 10920940896786848202788) (lf 138000118399018) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1126020867820241050) (lf 7231952435987167510576) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3408215) (lf 7896044233139708969014))) (node (node (node (lf 73735) (lf 119852807815232) (lf 73735) (lf 73735)) (node (lf 101716973625493) (lf 7231952413996934955016) (lf 101716973625493) (lf 101716973625493)) (lf 7047258185) (lf 123151745286151)) (node (node (lf 1777849) (lf 954875279644983372) (lf 1777849) (lf 1777849)) (node (lf 124258908405955) (lf 7231817312605183361044) (lf 124258908405955) (lf 124258908405955)) (lf 2023639) (lf 85770363207708)) (node (node (lf 12013854883) (lf 137997836664840) (lf 12013854883) (lf 12013854883)) (node (lf 8043744303020015894674) (lf 7231952429390097743908) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3408169) (lf 1035922480751755308)) (node (node (lf 1417261) (lf 1130522266477199422) (lf 1417261) (lf 1417261)) (node (lf 69825364451415) (lf 882806686732550200) (lf 69825364451415) (lf 69825364451415)) (lf 3457381) (lf 1053942375476887606))) (node (node (node (lf 95118293049477) (lf 1026937269984591936) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819292327) (lf 972852292208869384) (lf 12819292327) (lf 12819292327)) (lf 16175177963) (lf 112158642372619)) (node (node (lf 102814874558611) (lf 1008922873220038740) (lf 102814874558611) (lf 102814874558611)) (node (lf 1026937276964839556) (lf 972858889278636052) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 2056381) (lf 1008892086894460956)) (node (node (lf 810742502000967812) (lf 1130493676758532122) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 990910679573102740) (lf 972867685774458916) (lf 990910679573102740) (lf 990910679573102740)) (lf 3359031) (lf 1008905279020466228)) (node (node (lf 103915728511141) (lf 6124949611188743929864) (lf 103915728511141) (lf 103915728511141)) (node (lf 15369789635) (lf 1044939574134489150) (lf 15369789635) (lf 15369789635)) (lf 3359091) (lf 8486466144289054965814))) (node (node (node (lf 1812111379) (lf 119855223881792) (lf 1812111379) (lf 1812111379)) (node (lf 1414162721943142426) (lf 7010456379322219577356) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 61030076833839) (lf 125352782102539)) (node (node (lf 88521223397517) (lf 1008926171754922074) (lf 88521223397517) (lf 88521223397517)) (node (lf 12101532526851584983048) (lf 7969741125347505913888) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 3227907) (lf 8412535047308448284716)) (node (node (lf 3825606695) (lf 1130507971080994852) (lf 3825606695) (lf 3825606695)) (node (lf 15101272279) (lf 8560118003799113007142) (lf 15101272279) (lf 15101272279)) (lf 3342663) (lf 963869284760207412)) (node (node (lf 7449600047) (lf 6493974564656153624584) (lf 7449600047) (lf 7449600047)) (lf 128108474425509) (lf 1080949679992307723) (lf 1053942376819408950)))) (node (node (node (node (lf 4630618117) (lf 8634058113476532584506) (lf 4630618117) (lf 4630618117)) (node (lf 12550856883) (lf 747672309632122888) (lf 12550856883) (lf 12550856883)) (lf 135255501365474) (lf 1080963973643681803)) (node (node (lf 1499283) (lf 1053959967663112264) (lf 1499283) (lf 1499283)) (node (lf 1564858) (lf 8560054939110678544396) (lf 1564858) (lf 1564858)) (lf 1859795) (lf 819740902544556060)) (node (node (lf 10625756967207516209168) (lf 1053968765098475622) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 16107962572) (lf 747687705479266340) (lf 16107962572) (lf 16107962572)) (lf 3195163) (lf 8486457131592242069548)) (node (node (lf 1400875) (lf 1130504673351368752) (lf 1400875) (lf 1400875)) (node (lf 14832853197) (lf 828759095841849392) (lf 14832853197) (lf 14832853197)) (lf 3440987) (lf 8486340043499488362550))) (node (node (node (lf 4899086345) (lf 128649974579264) (lf 4899086345) (lf 4899086345)) (node (lf 828761849185206420) (lf 828737104535552008) (lf 828761849185206420) (lf 828761849185206420)) (lf 16175145191) (lf 128649974513675)) (node (node (lf 12416360585) (lf 8486529206778466173004) (lf 12416360585) (lf 12416360585)) (node (lf 55531042054213) (lf 7231844334202947633172) (lf 55531042054213) (lf 55531042054213)) (lf 16577798329) (lf 8265096193911231774748)) (node (node (lf 3557072931) (lf 1130484879725854732) (lf 3557072931) (lf 3557072931)) (node (lf 1531272257522516036) (lf 828752498772082724) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3375405) (lf 8412535051706494795828)) (node (node (lf 26941055082509) (lf 16844931142) (lf 26941055082509) (lf 26941055082509)) (node (lf 1843297) (lf 8560172056890246201400) (lf 1843297) (lf 1843297)) (lf 3408231) (lf 100064014434358))) (node (node (node (lf 112161729912964) (lf 116556688949312) (lf 112161729912964) (lf 112161729912964)) (node (lf 35737953558581) (lf 6051198665889813790732) (lf 35737953558581) (lf 35737953558581)) (lf 16175177957) (lf 116556688949259)) (node (node (lf 119859250954395) (lf 1080980467258097748) (lf 119859250954395) (lf 119859250954395)) (node (lf 12027736550504384708614) (lf 720660607472500762) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 137454792966332) (lf 1080949680932519964)) (node (node (lf 1026919682631049348) (lf 1130504671874973722) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 135254427492562) (lf 6789194543922755797030) (lf 135254427492562) (lf 135254427492562)) (lf 3359035) (lf 1080962874132135988)) (node (node (lf 130303739076749) (lf 7969624018563054534664) (lf 130303739076749) (lf 130303739076749)) (node (lf 15504007331) (lf 972885277557702724) (lf 15504007331) (lf 15504007331)) (lf 3539315) (lf 8486484158687564480566))) (node (node (node (lf 1466515) (lf 1080987063388209216) (lf 1466515) (lf 1466515)) (node (lf 9224227824150619963546) (lf 6789122472035066576908) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7584210993) (lf 131949851967499)) (node (node (lf 6936696433977169445004) (lf 1035947769519194202) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 58829979623499) (lf 7231952427191074488352) (lf 58829979623499) (lf 58829979623499)) (lf 3227913) (lf 837764092986343468)) (node (node (lf 7046897703) (lf 1130496976098770982) (lf 7046897703) (lf 7046897703)) (node (lf 15101272277) (lf 8560145025396877279270) (lf 15101272277) (lf 15101272277)) (lf 3195211) (lf 8412724202890844700724)) (node (node (lf 7583703085) (lf 7969714090555602108424) (lf 7583703085) (lf 7583703085)) (lf 1062977070778040516) (lf 918828887084204043) (lf 963872580610555962))))))
set_option maxRecDepth 524288 in
private def p18995 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x266c2a481649053033426784d1139a0694408c26f09ca208217ec5e70afd0aae27383bc8367033426784d11382261c4e184e7104209bc4ca81b302e625e214dc97f12ca25120f9c94712ca264a0f5c99d12ca25320d8c4cd09a206d4097818512e906964ce86b3131a05cc601412983d607cc4c040cd853627344e280cd00e201a44d3894b188626e44b2899b088a09bc26684d1007e2042092c98b139a126424884cd09a2270421184111051033614d89c509a2033414f89b8819b0a6c4e680cd0d6620b44cd40cd853627340238111006e07dc033850f0bce14f44c580cd1336111413781290349033614d898b139a011c088803703ee019c0668179134d033628785e709ea14342f285050536011c01b84cd09a225940d881b5129606dc09280170556014417e80cd000915a662189bc8a2b31244c642ab802e015214dc387139225ec4cb81f10226011c01b829b00ce01c44d28c43136a09bc2738209137e1344242894f138e102c415429b870e25ec4cb84d118ea14542d585d30a2617442b489c903e2044c13784e705360aac4df89c9041211f4242847b0816271a62cc9c9093212442688c5892f70e1c4bd4c598846316441542ab855626924bdc4cd09a21acc0da8989025e05cc4bd4c75853e26d21dcc4e7077231ce27988768a2f145c033482d84de1334268882c83df07bc4c981f1137931c6070894112d125264a4894d070e31be22283029397133c27383870d9d07be0f789ca905b1114271882c98d3143403341e783ce07ac4c941f598d207d40fb898498d326340f989bc98cb25640bc895c92af06cc0b989568bd3133c4c9899709ce0e1c47f45d98bd217642474799899e13443cc8291052a208262ec4cf09a21ebc43b82971001300e4ce81b312f9079e0f781e71341272e0fb899c8f33133c26887e305261e624bbc485139525564aa8808836704bc0d94967825e07822bbc56b0aed259626684d1039e06c24afc50f00cd06ce26684d1039a06ca4a7c4990922107a2a6c5e90a991f6661a807b02111e363c684ed0eb91ace26684d10fb103860af80e08ac317a42b040e18d66253c07080a7124d0386359894f01c225740c780a912bd0386359894f01c22586012804281c3249c070896710b7121410441d983b20812070c0e1032a06044af825312b11ace359826b01c11dee27c89568eeb13a444846b38106135c26a84cd12be1dd4132877b0162040c3598381010a216a3f0c1d918ad1dee24884c68eeb020c24e84d7047a133c266877b0f1a1244263837b0eea0edc4b247d9826a06d23c1c5510a73175429c455f8922126c058835e81c303844aa8c6881c3133426880e1180613b440440e1899a157c3db855f099a134410a87d90fc204f414e80e104ba1e0c62e875c8f0709b4070c96109ae133c24e84d113561e0c070823c8fc3135c24e87e10482133c268829d12c20386047809301c11f863ec855f0932134c26684d1053a1d744bb8145110a100422084e9111d1e0e24884cd04ba0984263838309d61e0a3ecc55f099a22422afc49909a61334268829d0fb226ac3f0821504e6157c2f5854b04da13b43c6822b027a051448d84010882318a3fbc4f3121d1f862668c648fb3134414e84cf0922133412e82630fee1f84263837b0fb20edc4dc4c6d8a2a019a2c5c5e90b1531ae108822c98cf08441394955899a13446338955180531a626684d11012319e2668c6705220a5c4484c67899a1fdc14987b698cb13b43fb4c6389e2248a4aac2950f412546108822a9287085414b82729283256c222896282ab0554493493f9286254449f80e71281254607680e9129d250e4a8895501d6250a630c21118b9317e29884ff8bc213fa62ec22b184609ca62dc5eb0abd15362a6822a98b3262420889be8a0f179c2834c3f891e30fc2d84c57805a016a497c0ad125d315603380530a1a17942824c538046016a628c4d709aa008c0128106989f14440334c4d8bc215ca2a4c1250369080e101806689f3009c02142038a2a080c27c85489897011c024895a8a43174429042a384ae0a8a2aec2570ab931260bc89a88adf17942b74c478a5a0472622c0230085310e268829e988314bc28cc5e70a3130fe2f585d682bf13442678c3c82b30564004815e84a31344128829c987b01f40714c399872010a61dc12d02cd30e62698499004e00a42024c378052010a61ac4d1099e038a2aec4d1053913ee27d855c9847308c2af4c3386e6131a09bc13702721292618c0cf01dd30be2f4854c985b085c11e4c2b850e024c61445578bd6155a614c219184f09b411e4c2586520dd41d5809506a1308e2f5854a98430c941a04c1f841e058c12445db8bb6123a2c6c5e30b1916762ce85eb0a45307639984ed0e19306e2c48c198bd6167260bc43f098516561ae85890bd6165260ac5250a9f178c2a74c13895a0a541244c1186ca303e191833e981b001c00782d0826304c40978c069817301c604c12f035d0a0626882850501301e2688280980b0a0c10c823a826704c409984a48b4f17942d34c03899a13444164c0188862ffe25a84c697fb023c0a4801282ab24e41c3893a829b05540a6801297f70eb414684de97f30eb426f45b38bd216ca5fbc3a509bd2fd617f838c97e709ac5f8c383098d2fbe196832f00252fb610a829104e12fae0b18263032d) (ReplayFast.packedGroup 6 0x17ac2de448f8ad616b222ac5ab0ba5114e2e8859a88a3174429943998bce0e62211c5df091d0f862ee848e8773175c247400589ee00121ccc4f500090e5e25b8c32872b0a0c614427d89a209f21c9c4cd08a90aae26783948547133c1cb429b899e0e4a13fc4cd08a509ee266845084a3134413f41f589a209ea0f7c4cf073107ae25a8c168367000449941b1800224b20d2c0011255068e0ee84de82cb0f84009415f839205562a881258baa150a080c46509bd03fe08084dd01fd044e2f2851c8073057c01c4067899a13440da403980721acc638811302aa019a089c067022602b40008939105a24f2089c06700721acc000892e81c323dc276886e819b04b40ad406780721acc6258001099e133408980cd126a26d44c9896d13720e1c2b481ef088a198c4d981f50afe179c287806700d631144a340cd80721acc00084d1019a24e44b789c5132e09bc4e484e7101a0a9c05989ac819b00e43598125019a27344cd825301c1033635980cd024b05944b8899b135e09bc153812482cb0e1c0b2826f054604944b982a713610596267899d12d6264427382a710ed03361c385148073033401c895912ba0004493816f0ef5055600080ad126900e601c80cd134226140aa81771355055600080b3126904a64058893052e1ee2070c4cd09a209bc0b2403980720334000849d092204a449c89a51392271427380c304b626b407082a50f7504a601c80cd00021274248812903d6068c49d898b0186096c4d782a5048e05520d1c387015e068a094c001127a06944e64125899e1334268880110120e1c22289cc807303340948125131226944b78039055201cc4e2896f1392044402384cf09a2139c0338877101a143406785e50a5a046a092c0cd024a06ca0aac4e30f7504960928c450002133c49e892902aa24ec15484e710ed049626b84d5020a04940d884d709aa0414092897312e20e1c4e581a3017e24fa0d8c2a904a206c44a580e909c61ada128c4cf139a25341c380e90d550496000893d1252049449d41b3800206cc49841f389d61ada0f5c001126206944d341e78a26019a0d9c9a703630e1c05981a2834b0e1c06181a3893a124412d825082cb11144aa412585562492066c165000224d406684d1099a04940da416589a2033426681b5024a124424c84230002133c496893d126e05542d4893a824b003424e8491093602cc12d80a3016a0d7a06ac691052a1a82066cc71019a059424c84910846068c06a89b5138a272413784e718b1035606a89b9139a09bc222812481ab124424c8423070e14d40d280d5088a15a20d2c4cf09a209bc151881d131a103c4e741a3890a30e422141658002133c26684d1126a24e449e826f088a055440f40cd92b6267424c8491132a03344cd84230bd103864c482471359000600086b302be0382069c2a902350006069815f00023192069c0d30d66038426784d101c600340b484990922216c20f40e1800231c2069c15f000203844b4895912ae2502066c99d082225fa001c56f09f900066218047019a000406980030ad226cc4da81f50b0217842b9806f056226e44b68037007e0b6c058835b136d000e00180d281ab26142b484cf0932124426684231366104447d40d3800201c406989a1135203544d340d3819a0004034806f03d607cc06986b312d6266c27385351336133c2af80b111c20d6c4cc40d3800201a414d80d303d503562738001019a133c01f88a481a7033426784990922133421181b3082223ec47f80d308de139c17589770a91034e26788a2800709bc00080cd099e134401f880e80030694000855d1051000606681b10d6614d43cc8113008e00dc0d2816503621acc0f380670a1e179c2bf80cd07721e640898047006e06940b281b10d66079c033850f0bce15fc29e851f019a09bc06a80d30006000403b80e5034606dc0dd81b909a2133c066826f1042011c288894909ce016c4a9803112f91e660d281b10d661e640c789908f3306c43598993019a145612982518f3231720d8c1a50362145413782508a2b124424c842302ca033426784cd09a2207c410881d08ea14520d8c1a5102206c44bf481182f20692128c179130906960b281a50aba26040be8251133d06960b289a302ca26840888047006e26a40fb80670a1e179c2bf80cd10221acc4c781a50a2120a60c7817904a2260a408c4910932108c26789a1130226a44d385a989ce104447f4549899e1334482890108ea23f20d2c9a1054626a20b2c1651886044a0b2c4d1053e06940b286b3019a14d64ca89c313662704151c4cf09a209bc2738820834b059426882a302ca1acc0238037034a07bc033850f0bce15fc0b286b30a2106960b286b3019a011c01b81ef00ce143c2f3857f034a264c1dcc56903ea26d20d2c047006e019c06684cf09a2204428985d10b52033426783b9034914460668047139a266c4e281f5856231ba089c111022626e20b2c4d1053e05944dc811302ca26140668047006e133c24c8491099a26d44d9842303ea15a4158841100ce23ec47f851108de178447e8573090a0b7417589ba855703a44e5416583ea06cc0888047006e019c28985d10b52033426784990922108c0b2898b131a139c15588ff05b222920b2c111008e00dc03385110bc214d406684cf099a13444148411103a23fc137829709ce)) (q (ReplayFast.packedGroup 6 0x14fc24d85dd0ced150602280490a821844322846108b619ec30285b7028e17142e646458c22011402486550bfe115c0a386530392177c2db461188c611a432a45418a82192c22e84690c22194a2a0c541008a01240a381c90a7e126c2db864508b6191a325c5ff08b6180c308c5b7079e171c2a385fa8c1b087c12d45fb828a252a2a0c5410bf6117422d85fe8bf71504219860d08d217ec329460d8c0617ee2db83cf0b8e151c0a283ec8a8310cc023804b008a01240a381c90a8214fc2a785471832126c1f683f30b6e122424582bf071a08c427780830bf6116c32d86650bd219b22fdc64d0c9617a432743e987d22a1430943e988ae184422f860f0b6e172c28a804b008a1184306830d08c617ec02485cd0a662acc1f481c89567118c2fd845f0c1e115c30885b70b8e151c1e7814307d92a16274861495030a0c0fa493b885624ea53dc42b028629de0cc88a314cf16cc29b4a55801a001c0ae49f7825a05aa064c57301910276018809c93eb0b0449549ef87460d424e6c12f02b50f7e1ef8012934b26940bc89cc8cc70a2433149e984da13124f2c3a713c70a344df49d5864a0cfa297c01d0a5d274e15f836517bd273e24f8392939b05cc596405381da01ac029452f81da14ba4e5c5930a6a08ca4e4c9c914720bbc5db49c985d20b8451b49c785ce0bb452742f3938e2f7c1798be0938f0bbc1788be8938b0b9417582e917c5270e4aa83f2938329641708a54937f118c26f49bd89ea0bea4ddc5510a7206624dcc3d30801266e4cd8a22936f26dc0b98185090a2d9a4dbcb1902f2121459849b5936a2b7c0758a84936b03b40738a7a86030ac418049b3828a25424d8c9b113ca274407489e2936326c44ea80eb13dd26c607680e713a515ae0a383f2811315ac0444103850e040a4d7c45f07fd26b61e683ea9357119c26f49a98972269e13584c680370abc00d49a5962e06145b249a382de05cc51846798cf2228a4d0c20f028a0f3445184b1187d267e25c84c6933b12e4262499b82de28ca47ec28d11f9040e1d080d90205266614184de932f27d40bd89f6932b06040c98af0932707341024991959627a40c08ac4931f251c635498d82f205cc594466388ce0544331823a931705e45cc4989850a09f24c3c3a10211261615782e105b526061d5834e92ff2bf40bc8af892fb04dc0b3497b850e2fe24bcc50f0b4116762ce80f092ef0afc4bac3cf07d52496133892492e7051411785510aa6127428e83ed09120d024b8c14303fa072a4b7ca1916da0b945b7496d879e0fb433cc6790b7525ae1c084c692d312d4262496586ee24f21f0c3e112bb147419f495b88be137a4accabb156603a4532493f927e154a4abc3ed12ab12742a84953841e08b21b8c3a306e2178a4a7c3cf07d9253617f8446929710d41f64949845a251e29a8592928b1104261493b8286228a49cc93b12722af40758a80928315842ac493b92762b6a49fc51d068124f625b84c692772ad40768a769273039c0748a66926f12dc1bd84c6926b04d40b44933805e017a2a1c04b0a8524c6242820a925f07340d6c12f035924b64968a3302fa2da2496c19102ee063c51145d586621752495c3cf07e10ee601083b8925300d4009492780fa028a492c217051608f2480c4b904d2131a47ec3ad00b2042247dc3830995228e1e683ec905b0c8c1b18340905312642d848218706207e1d383c8903b09b4049823c90230e8c1a7480f89721104262479986620a8a3bdc32b069d17a61be85e88d67115c26f42d788c6110a167c2cf00160b5a348c4c30926100233cc535045518f633c84ed0c79198e25084048bd7168427b830c8bd30e7419583508bcf0b04186438f876e0e3a13ac29304e91796194835285a3127c20083ff006a0acc16845e386520d422f0c217047d177e24d853e8bbb11bc22545db87aa09ea2ebc3a10bab036415145d387b2004a2e8c28509bd172604280f28b8b14cc0e445c183520e4a13bc21104ed16f60258045061516de02580490b5d16d60238045023203c22d7c3cf089916b6192838c8b57001c0ab45a9873e0a8a2d1c02f00b908de11b803102b9166e07680508b230f6c13d4585874e042200dc01b05ca0b7400180408b07160c5d582ef1749160e17282e9174d1606011805c8aff01f406d456d88d20c5a1f2c4590ad905961f1816483b70f9425240fb83b603ea2bec59f071115ee10b823a8af3116c1c9457380f2028a297c11d00a6141e283852e84b3077c16a425584b20954252456d87aa0e4a2b5c51b0a1109c61088270846b08d40ae45698902137a2b3c01105a5157e2a18c4687730cf404443158262055a0eec3b90a9503ee18a805e80b700b40ee80fb00b50ad622e81e081fb03ec07e84de83bf0ad415984a48347077c0d1455d8aae152a2aac09717f9010601b804080ab011402a40d1808e034216ec03b05b90146022805085b700ec16d42df80760b7a180c04b0601014e02280528607012c18145498bc6176a2a3c5e30b6900162f080048a37178428d45438bca31a229ec5e50af914ee2b685668a6b15b42aa45338ada151a295c56d0a7514a62b6852a8a3f16bc2d1451d8b5e164228ac5af0b09144e2d7857a8a2316bc294450f8baa1722286c5d50b8113de2ea858289eb17542bc449d8baa16da1dcc5eb0771126e2f585c48933) (ReplayFast.packedGroup 6 0x13ac27987130ec2051c43b8657076205645a9457d98460eac14384d10af9308e27984eb1902199406c8c2299030a1c26883ad0afb301c2ff45498a9215f20eec8f70e5e0f3c3f588e90f0e051c10783270966077455d4c7f841e07722a4c20f096615224b9c43512e531ee1b985e298e705143764c69857e22da565c4b51595312e25c826915b52ff61b98c590bc60ae40418bfc812b02541c08350980f118426f4bf983922fd629985ba95572aec4aa894e92f30afc2c6477587a212c4236877182c61052223c979088d16362c68c708b5f10a4451459f828e300a2a7c37303d5032e17f82c113aa1dd42c780cb0a1e16bc603443b92220fca18acc73189631a414384d10c2217fc332895b074203841928c7b18fa0bfc6158653062a032c5fa859f0b42153c287843b0eea0d845fc443b8bfe0ae43bb843b15550c5661585ff0882117c143877106292fe60f58aab17f21faa63ec84909da22f263dcbdf0bfd23d627888f498e731a43328c4b01b213cc2758c238c22308c4278c73108531e616c8be898ef14642b8458d8b3e16344ea4c1b841e050460d4c75854209f25fcc20f1852306a18acbf9062a10024cac45f13290c5601a831498e70c9417f836905760cfc184c30909ee163a638c32507151dde45e82bb11551dc625083d9035d089611281f4844f089c3be83b10eed089e1da83b30ee108961128227002531be27887b09883310408e4c69850e13441d584df08be312c18f4c6585fe0c224b4c43d12d1318e24a8347098531760a0822a97f30ffc5fc840698b30ca41b9834e989711944bd494b8652252a624c4630ba1311e4aa88a2955713b4555887a92970dcc4a541af835e301a621c3b711c530e625081f49867020c0794c2982821cba21dc45f07a610ec1ff4bfd97fa24aa533c03500620d524bbca67032d257615f897712ba16e2611cc7311ed306e130822a92f713444bd45af833e16ba60bc6d909da1aba4a4c949068920ee276883a98230e0c0f5493f864624fa605c16305b22d922e9c40708020b342e94c03841e08aa5fec95504652fe62508c0a97c70dec25b84c297c324fc4a94bdf84d6203a4a2c4b712892c8e18e8afd95e207cc3564af189da13cc36b48c98a9e1634464823095bf13ac41c4adb887e1312565c43f157b09ac26249cb93961d8255dc20f04be08aa55ac20f04be051c1154ab3857a2272557c39b09bd2a660b18a9895570f4423a844695371d642768788950f14d41184a858f1213ac3bf4a81849215744a94a7d8b7216ec29a851d138a08c24e5c4750eb527162468342932b0f4c21d8400931b0514451497f89e613ac32145d189a217424b1c00b02b9252e25b835e9267308c13849258686244628e85b8827704ec0978400893f127c249835e91af01f406e48c9891a0d0240ec43d07a62072410c4c113f1207625a841e8fef099413087b8866b0cd42524775864a16b460d833e8cfb19e427684f3121119e6444867389d621e2336c80d09d6200a13bc27718462542333c66710be13a442e466789da13c446f46658cb6197627684f311ad196e42a84eb10bd113e1e88475089d17fe32d84f109e617fa32dc65b09d613a443f465b912613bc440465790da195627588628ca717343c384ed0ead194615f8c108c9f13c427987848c9b1d5c325c4ef0ebd192632484ed18c519263ba888e8c23184427687f68c23184443e464786c2131a322c36906c6227a308c4eb1121180e301860589d213c43b046038f1e13b43af4601904a13b440145ff922213b443f45db93960d122eac3671191173627984eb0ec1109e21386788a5f01ac29745c7932a25fa2e2c06f023916f60be898c85e72714179459b824220822c3c01d0b350e3e193838e81b30e8406c4053803a014a2a0c28b1039139621388a289370e842ea444b808e012c4b143e9899e134406f430d84322a02185c4590bb50aae049892480c3018422b830b08b219d41f4849b008a012c024845d08961812030c30b07d2011c025804500920c340308aaf153629f415585410c0a17142b185150c4e09e455584e50cfd1506022804b0936119c2c342ab80c20114025846308be0fa41558159150d0aae22f84630b7901861f4830b061a150424d830509b2011c025893300c2017c01582ab0c0a17142b185a10a2a189c06c8667071a16b419083550cb90aae24d845f060a017c016804b00920aac2de8b2285570c1402f8009035d036606c82aa8b7b05140a086008a8316f424d430d8936012c022804906191456023804904ed0c3633d854108be19cc0a381c90a8a145418682bd0c8d17160228049024a05040e445bd8096011423384630b0f19d42db85cb0a2a0c3415e86488a8319ec231860286170fa42a0830b09d219f22a0c45908ba0fa42de85870a6613a42a045bd87d216f424d454789d213c43214541808a0124303867708ff051c0e4444b828e15040e4430b89360c2c0258049089616dc2ee860708ce19da225c49b0616171c2a384e90c0e119c33b83cf0bf50c2e0258045009211fc225830b0b9511fe02280490b8a11fc0e345c5809601142a0c54506171454185449b8096012424d845908ce117c23286530caa17fc2a085dd0cad150602280490b9a14cc2e2449b8a820114024865108d2118422d86010cea19cc24d85c583fe071a24dc04b0092))) (q (q (ReplayFast.packedGroup 6 0x1c0614a82930f391bc6403829505261e7a377c6ef0de21bfc14b87128ddf1bbc37e82910e010e263d8829710050a9e1938388854b0a94153417582ea2cf45bb8173148105d64f0818102ea281a4f0cb13031a28624ecc9d9163a065450149d98312062c51149d793c2279c4ec817b13ad279e0c08193151927865518cc313c1265e4968c7f15f5171e2e389971401266e14982950f3526464c8899b13da05e4564499b958a05ec4f341879336061c66d8cdf1336061c66d8a048f270a543c948178fa2205c148885e903320643ed829110d9061e4cd8187031a05d450b4cdf82f6280a66ec76909da1d32455ccdd108613cc4554cdd89da2b7a667c009199d25361e8894c888f099c2f0435d876a0d721c4c2ff088e0e22562c18103262b125fdc46917f5107e24b84a1083d336e0c08193031a2c42111c22302aa070a53ac425157926d64da8a7499b302dc26145d388ca174a4ddc9bb045d332e23283fe98a701740f141cf980a323c0188cca8257073c6294127824e04ac11546e98efe050c374472b828a05043954cd7891608aa630c14518c115362a6855899ab13ec2e14cd380de0102668c03502ba333e00882d48007000c6524ccd8626168a665c1a90356056a3b8c4b10ee13326134880e998f1e0c6454cc5841e12c40b1826118ba105464dc4990a952e760a28261041e25b22b3c0090acd2da610d823a9373119c0a889b895bb119c200424982c60854124499b95ba266c5094add95ba05e40b98b3295bb2c740c28b6895b3133c1ce84de8bc7136426e81e080bf008c02f40a98152178a560c033069d165660783230b291bde56086f701d62b62560c0ed0ded2afe5d8840f16d5096e24a825a900f223440382970f692ae62588163193506460c88abf15722e740b78b76957f2afc0c3817516bd2afe594817b1625064655f8191031605fc5884abf957205c40c18b6895732ccc58e817716792ade15e83ea95070df42614a7994f203ac0738a8294f329e40768adc94eb29d45354a7f956e03a455f4a75958203a455c46f794fe039c53a46e1801e028a283c5070e7e050437b4507828a050c370411f80d603b40298507023d330e0bc8a968837106c2524cc185620b7200bc017008132fe04080a2997b001c65e4273842a09ca65ec00f05a532ee23383fe9973311418b831e996f098c1308756996b1a640b186d299670f4c21e8400826b04d40b34cb1810a254a657c09b048532b61b984c299570874009808f047909061418240933b09a44ce4ca9882210345e34ca7994e098413287ba994f1d841318744994b0ac416d40d180ee042c0684ca38782043c2e2482d92a6251c4164427828a109a1edc3db0b8132861488c66993f28642088a38993b20a420b4c9b842a0a441244c398b8206a461c4c9982ba056c649c289042e099c11e4ba1896e2e82642c059190902561d580948b0f01ac2c3479987361e621ecc46707b1323e1418c928ef70e743bd4bf389722fca5d0c37709852e3e2d983f2960b02146354a518512137a163c2f314a2323c52d42ad87ae0b1c1ff42a5854a2e841568b04964b20f423a883e87b30f640a58400827704ec0da4aa196d605cc51a4a9d86fe0f220e1c1a1038512ee268828718450cd625d833495132a245c78aa1037a2cc2544ca89037206fc54e4a89951206ec59246ef852a0a4c37747d985221d12082c4df0fb2041264bc03507fd32560fe819c9927086411e45ab801a16aa648ca3d173605e45b94c8f85c6295a3c9c2930f252c0e00c80408b7b2c0c50385bd1625322e0a08196844705044a8421d8436087400942218442088a14dc33105352c0e5818c8a8447088c0094c8d974629340bc8b7e93971edc23a87b48ebb272c3ae4b03830a05bc50c4afb94822e740bc8b768f2f038c083425b8946096a154c293052a1e5a153cbb317360aa458142a5854a0a9c57d4c8b96be16f45144c898ffa0a5c3d5492d925a06540c8817f142d321e22e84cd09bd31fe63f8b5f030228a205ec105017a041a642c3ad0ad92af625c8abc85370e8414d493392a20a4c4994c838422083c3cd4c1382c6304a417c7f9052220ba63fc17b0326286261fc73b052e1d1a615c3d50b8311742e04c2988ba0a342668c23874e137a5fecbfd09da13a43884bfd8e7213c43894bf5938608aa5aac38309852d4e2768714908322cc2768840968f308c4ea4b2f8b36032a56dcbf5039525c64b88ab589da269e278890492e321dc495c4e910e91cbe49d8bf512e1139661f84e4890712cc63f8ab487bf120c11543dd897612941ee83de86ab0b0c1aa457d8022056a2a4cc1918e1126e230897a88d712d456d4315895a12cc47441dd928e0d0a06cc14718e5032e18a867d062a15f46408c2b0196126c30880e10ca6051406c83ab17f9036663e86110cca0b3c16082ff02b22d1a065cc2b190215f418a828709a2032c1d584df08d603643088c7d01c2194c17f81590a9213b43978c2903ba22aa2a4c863110205141db8b528907255449541dd83fa10dc597848316a9032e6158c810afa0a1c06c86110cca31f4070832505fe077410f84b901960d844d341dd879e194c07081dd09da218c3d883b70a9107760ee888098472444495457d862a13ac2798c23075615f406c8877109e184438982ff18561d840a38c8317fb0e5c12e8bfc9907) (ReplayFast.packedGroup 6 0x144428e85ad07162ae42e48343060e007c02a83bb0b4e1412026c3b306f2094c146828509ba136c1e1880310de1ab40678b2710aa013452e8b04809b021419285530a2214742e48343009a0ae418b8b908787094c14683b30a9e0a1426e83c30d5621cc4008b2710a602142a48871079a05142158a708a930f0c1298be3088232e21e1c3c309ba2c9c1bc866487870ecc1bc828d05120a142a48afd09ba021461085890b263064294858d019e30c41e18c708a930ecc1bc828d050a0d841b4893d04ba1a9c3fd80cf01de2c141e085490a9516364e8837b16a61a8460a87d9128e30821d9c37905120ecc326828907660de432743b386f2094c144828d050a0ecc2c6866d09e61a32336c289051a0a1412983b30b1a0de433684f30e9119b6144828d050a094c1d9858d06f2033c656458d8eaa1a2406787468767153c1bc825305120a142c6866d0efe0ecc3aa477f89e619b63ab87490f02274439e82730c9725044c2458d86f2094c144828509ba192c5938a850cda1d5c3a4858d0ef119b627987550e9a1d441b489788c9711045f1458d8eda0c941c585a50a7609cc4e8873c8a9f0de42a7836103d617fa2a7c58d0a9e326447a837909ba192c3bf8083010a31ec42a8be3087e19b23bfc77f042227445f187b1084a10fc21e887f10f2051413089730eca215415c8c588eff2f8c1bd843f127a09743cc8b270cdb13bc42e464b91ea32642c6854f06f2192c2798be3019e10fc4e8837b127a0974635854b18b609cc27887e88c9723d464c858d019e153c1bc84dd0106021463d84f313a22f8c3e4843d04be0a4463088d08b1b0de4142866c8a9f0de414482850a9e1d2427987468a9f0de4144854f0ece13cc3a6454f91ea32641bc82890a9e192c2c687588c970a241bc8c9911ea153c279877f0b1b10f45f1454f8a9e0d840f5864f06c207ac326454f819e1e143ab854f0ea20afc2c683b387661d822a7c54f0c951e1626e8b27086e13cc3b6832512ba1e342c884f10f0923d61bc825311ea21bc5f1843f197313bc43a48f586f2094c5f1843f09e623d2656c4f30ef132661468379193232b45f1843f0dab13c436a4cad851a0de42798c998d5a2f8c21f84ef0d6931fe3c9881298fb30dc65c4c2396762e6c0b78b72982b020c3508747010a31ec3fe4bf589e21b7a427c84f0ec1263e44484e9110d03be0678b05182a03ba427c4e90ebd1f663c88cb10e8d035619880d486f30de449e837909ba02bc1e4433186621adc14b86928f33263c61043458fb21d2a02ac06b00a909ce148827286630a4c148869e84a70a3414282530afe1e62129c4dd050a0a241468331164e12dc33285ff0ca62bf433680851156094c49b825d18d615442a9849d0a3a213c1a2834306c20da424484c3128a31f421282dd0cf9213e45582bb17221dde275884e84a713b427988bd0eee094c52ec25d126d094e04285ff096e094c63583610aa2130c4a281eb093a109433e8a5d12192e4642482bb10711a9e35383690d5919b633684ed09e62092198c285051a0cc22d4c21103790cc6198857f0b511a3e3bf868f02321d625a9c25d12791e7e27988828f3b1e743cf4ab98526319a04cc0910132004a4c2c26315710d5622b827a80d30ea41aa401780d2005a07cc35b1309034607380d081eb03e402e407b81ea01ea2c8c4570b21036611480d88bc705640ae812f0bc5209e41381e4964f0dcc054839695f712dc65644b3886e12cc16c83cd02c6105a124c4b104912b6e15f8594958b04940e54aa397e6028a54fc3a306fa2fcc2b9ccbf0ae60d42546c4690ba12a2e1e6877088270f34214841294e710c40b18b88868b02141a240ef810a03ba538c3ed12aa08c2537c39f08ca0b1418b4a6d90be021435b4a6b87520d3a04ec5ab01391dd6217877494d311045314231842208c2532cc470465298e22f840094c32d4c381457b84da24da134c2690af5297e11d8497098d29761e682dc88b7116c4bd43d588b20f524f6c5370331279e5b282e116c527860a385b3185e335c1f649d184d624da413c15902ba118c4b3417582ea209a211c3cd095e108a3b2c21117e90a2e1458c228ec71d8c16087648ae302142ed42db8ae20b6a4b6c291052e210a4acc24919aa1dc203dc07b01b90176015805c90570aa43d6417582ea05fc4ec482782ea27640be81711425056e0a282af04650036006800702b5107656d83ec880b11845fb42dd85820faa04bc21704ce025c11f42af92aa0fba047c013011e32620dec14512d906e60de8aa3151606e454f4253810a263c1a241558382055411541bf88ce10120dec1bf172206f459941bf837e06ec5934241839a082a0c6c2190481062e0c6818b083908d601a83fb046a20aa0c5c18d031627440c2818f04a50636531818d10b629c20c6c18b13a206040c6819504a6298209bc13702d1062e539882714e2062c2058a6a8317209c5388a6b186e29a4171818b14da0abc16e857508a602b452e8a6f06b60f041b7418b904e29c406384f914ca062c52f48278166299427c8a5f10b6060c53143d587aa10122a1c10f0a8510764138a608837107420d425394be29941298c3a92530a24616482b83be24a22c2c2870b09209e0b7817914be13e44e846f78dee2562403c80710560a443f9479f8fe2222414888268f3b1c043d982971009)) (q (ReplayFast.packedGroup 6 0x274412e84b9098a109450b8a8b915613cc3328947150f13ac4364a17913e09943b38773128e1db244fc83910aa251c43146cd87ce116c27986a08307060c44f86cd1405060e0c181710312285a3b5c2bf0ed516be2d985ae94db0afc1b484a905b216561da8594913329b4634441d87ce10741608898908b0afc15e884492c7124426f40118022258a542ca9708222ab253fcbd708222dfa3abc76109d61d5a53cc00f01b90a9e1db82a694e30b041a14899857a22624d1c3cd134525562158a8a91eb098447a479984be23d2196c32d0f3101a604d8068818b02e4062454d84221534124456b92aa15aa536c2c115650e4e16083f2827304e41c9476982da061a06cc0d90ed1298e004816a94bb03b456a4a4f94da1d824d5c9a51356282a0eec08503ba32c2502cac50aa127e659d8a3d030a2e6a4e3c2a90b3a0b6437849c589ba07924e0cb3516d605bc5ca49b38aae09322f2caa116690dd61ba85e49357269450f816f145d0e7e1cf810083b704cc0ed49a38962058c2158c9d127526860b589f716d1266e16c8a72871313c448e418b94f229fc0c541a7834e314a148c29113360e22492c293052a1e8a16ec2c1124a0b724c3cc0903eb0a840fa42e7979e0b9c5e848d389da21ea44dc4e9105713c442148259056209444d482b979e29141748bd0904b0bbc1708a46859b2f641718bd4843b0b3410e454981aa167415485490de106ee0dd8b92903327e44698afe856f125424982b68523209444082910fd50aa640c882b052e0aa43ff48b989e2222240bc8170f2b322414982950f291d263a488dc916713c427688b28f8322e43e08295108d25e627487b891a70b94580489b94920b945ea446f88da11ba3a4c4eb11a51c5e25b84c48afb0af415f871685e700d42be42c7858e0bcc4e3889a866b1d244c84333866a0ccc009497387560eb4167440f826a0f92206ca1f05c22872205c40b081a103c5e4440b96de102c5bc496d939a09fa353c6a71346283c0bc8b308d4f2d9c3538b1885ab00cc16a495d992225664ac817702fa28c24acca21031e2d9a472c8e5144125265cc8b9705ca28a22bec57d05a9160e2c1817911cb2e0c1728b8691ab0c3c16748a9839a302244fc18f031205f4588489b85e62702184c2c9063d0bfe17f83088c8b25245dd4589893216222eacbc916f2103c5e643638baa227c44d8363115117562ea864506ca23922eac5d511a9252651e82e51785251e15f843b0ca1208629b819c86e3280441089fe839304f40e442c586e20b123e4c48906851af61e884750ee11ae615e87c886ff0a7401c432f8d7a1b0c16c86b8858b0dfc4f7832f01450876162821c91eb0514601466f8cde16d42fb472783fa1c9a479c1ff0e0d1b5610486d4916b058c3ad45d3899e0e6c35544d582f22e5222dc14502861b8a1ebc3ad08b5078e2e983d71169008e0118c5080cf135c269806703c5008e00383e909ae135426884cf004600943cb408f811e0572468c4b112b1201e33d85b70ce911be23789168de31bc4403435d86460d72466c08512910ebe18783ae917f0a344d548b5858a332a44ac2c9199521761d8890c8d4b134435242cb9046004a161c4db090d02661d482cb06a20d3c161809885970ea41968bef01320b2c1ab482395820d423c9c4d9090d0f761428c3886670ccc1ee4469874a11a22cec59d0f4e16744b687fa8b3b31fc14887930f7d0e362ce838c90372fbc1a84069851232bc11e814f0292128c0348caa89cb0c8c2724815809e094a401c95500a9200621f89e888d311a4528416582ca170222dca8d08b62cba1f0c323095e0f341f044e5879a12bc27247dd831e28723eccbf30f4d1f2616088328f37048c0644799858629aa3c3ca1d0822293a3c2c45d07251dfe21589a08ef310ac4d647498b8e03b44eb472b938a08b2374c5b3185e335c2fd46d5851a016423481e48d7f1afc59c46cd82ee2812363cb3916261afe2088b3e8d57118c52846a7830a2882352c28308091a8e59484c1166116361e684370b19100e2618493080503160628c3706ad176622f844107021a422aec55d04990f2e1088c2f12a2176409e83cb14c51a8639586e887871b3436383b70dad089e11383c30ef1038e07f80cb01c51a6639c81fd11251a3614281f48d130e8c1ab466d852e202a327c09906a5193643684e910d5192e27688f0819b04b4066815d0b4f0a2411e4593961e2c342088af88847051454384228b1b127427a850d07de0be40b984168a9f09ac25c896a8a930b644da450588ba0f8c0d38392856b0a140d482b4883b225445a82bf117d0cc63de87e705b21f4a06ac0d506621a9202ac3cd028a01521e1c787076e1dca1ddcc4312110ece0a18c728717323c616829c86f303fc4c38c3c862f1e0c0ce425383fa050c20e4117828a01342158c4681df051421a8764819f10a41e68ab680ab10ac1f7404d84ca26ca00fc04d09e6094c1bc828d09ba0a142a78b27009a0ecc0db801f11e6206c36688cd04ca2c142a58557130a27443ee401f89ba2c9c00f86a3102a208c04289d119061e6c52e822d0a96155c6098824803f007c35f86d3064a08444e88699096226142ac8c2f0bb22aec1e583cd027a1b4453486d4803f033c00f88d313a21f243258ca0803f033c1ac8325010a29740778b05022e152c2a98c1918b6) (q (ReplayFast.packedGroup 6 0x414510818916321f84549857f01d22b8a082c171048e05f43c88a0f125e289c137857f13e503f615080d104ba03f44ae80b9054903f64b080d101fa28840ca885b171503f60bf817d10b6296a07dcaf702fa27fa07ccb7b02fa292207bc2a104ba0c34602899304ba323c06880a712b903d622b816512d9039627887f881a70a0c4c9877280af015c0f040d184ba2ffc0b640bd86ca2a5a046ca4302f22e7a037cc9f148501960b68b1c8007000c65485d480832afc5da40038006034a00bc00315e602b40018af316de286400b82e901622dca00bc0f5158e006403280e500822dc45b782b10076000c579804b1306005c65282db151e15dc28c80f70a062b84581807700e20e640438b5f027e03f4589802d01f50196020800315e62dc45b780f5158e02b450c80b116e6035c1748a8f194a33342ba8b6d08a60db2020cb6f008202f45b94041800602c4579401b84f206d2001c01b00de2dbc545800301ea2b1c0378b6d00422dd40878b710f2e16f462684ff008232940328a1880372dcc00d859901ea2b1c5ba806f16da0cf41e0808d06d60b845b7408d86b62dba00dc06f16da2dd42b780f916dd000e001801b14322dbc032c6d516e9006e01e806f12de01bc5b68b6f00ca006c5bc840b08e62ddc06888408007019407a8ac700de2db40108b71011a28645b7896f000502360378b6d01ea2b1c082807715c2023461e857f16de0a6c2e382e10b4504160828b5d03e22de2082c10516be01bc5b68b7501ea2b1c5b781130772168a089c0f5158e0394076812b151d04160f68b7881a312140ec406f823a0dbc5b88b75021e012c4c18c37143200dc0688ae1020a2ddc037838511ae30f4143808d0abe0efc640831f0ad211044b9408d96f207dc0f8808d16d501be08e8c37143204145bb806f006e0dbc5b88b75021e012c5b7811b05b2044c2af895f18da0efc1da82fd08aa0c04182831f08fa11ec5bc411b823a30dc50c810516ee044c5b882b1186e2864037803716ea043c02585bd12be145c62682fd091e0b7c18183bd08ea2de2089cb7903da216c5af410585d62dba068ca1900de03d45638019006e0dbc5b88b75021e012c1c380d10a42044c28581e70a5a046c0fd8b5f10b6081408281b700a22a3a08ec36f03c62dcc5378b7116ea043c07a8ac7006e0064037804109fa14042b7853d0a86114408e8b7916de0ac46528cc1076211dc18141e386de2dd408780f5158e0f040f1801919a6317c2e2436f81ea2b1c07280ed06dd2a2e05a896e94df02d450c4977808e042c073855e86db0cf41b6479780de01ac50c8c45151d000e001804081a702b4579407380e6034a1dcc0f918ee0ee236ac35b0b4702d45b943ad892e2fc21b7cccd151d078e61b8a1883b32de40f68b5e820f219c2158864820b07640ba40f581562dd45b980a515e603d45b683c106de2dba07ac03316de03d40558b7316ea0d6c08240f581560d645b78b73020e286407a8313151e035c5b840f596de0ba45b880d7194a2a3c2ba80f50b46114457980e519462dd2083c033008504162e382e900862862080c4850305035e17480178006005a05ec35b16e9023613c8b5c80b325dc49d403989822eaa007c28d00b2041400780bd08821b52007c00f03c601641d6828d011a041c06b829f0072040205ec3fb1909003e02c83ad051a003c537810109a2124461a8797017a02ec2634a0583fe306c0a08a0494570fc43e4c51d0f91157e037855e8ee708640fa441f810a1dca1b7c35b05c203e42ba845306dd095e12b8a188667107c19949fd91662104274884293af12d4221455d841e058c2ae8c1a88430f4c21e84b51876108245bc1631143097c60d81fd198d025e04b8042906b10bc0ff8163198e306a400c2970491088e0fe82228d8b12d440045c7914213b441a42238282088a2c3c7f909e21eea26ac4d51469052e0a9814b00250cd60bf81951435060651a8b6b03022ed20c9c6c50e42013c45b40898b8e0cd44c889d7003a02242c3417b93fa064c52c817b143d064e0c98179171127f65d68a2f03022d924fdcc8d13f6064c0c08b6093f728ac0bd8a1a8b7b00ec0258c4e88b7116c3ac81410e19060e0c185bc85e328ec51f838713e10b8e4fd82e305e227f253ec87b100713ac446404d900601323bac7751936254a525c42b079a105a098cc8f02620572479cb8702de2d32393c72711e621aa50bc13503e927ee58382eb13f5276e268837e93932df4525818117b507be06d81ee928f03740d7472784021c9a322c9c90c8924a655389db05ca2a92407cacf13d60b9456646cd97e61b320f1c3d90026054c0f146cd84ba1b3440785fe8d9b1b3433e4105875a11940824101875a04023c0c6d90f021e2242ac47112351e0604288da8ee729f41f94767859e2d2a366cbf30d991b960a281430dc91b36366825d0ece24a425c8a168edb09944404767897209742a785ff1596131c4e8836110aa1db43b9876704ca20e23b9c2bf128e1dcc3c0858d8ca20b64257858c928f0afc132887b10c6227e02a89110ca12156455889f0ca6097425c84c5084a27441328855150d227e2a7866490ab05144a3476d8eda099442a46cd8d9a2af4212854f13a22a2c44f88ab0cca251c27688e8952f19442c6c58d0b1d1b3612e86cd097204f42f08a178156131a366c6cd0a9e) (ReplayFast.packedGroup 6 0x55431e872f0c1d055600e81c318961e3430781fd0389043e25c804b17e6153c13584c706c2043a089c25f041e011402481fd02820552025c521009617c2079c63d084a0f34129404b89da17e200ec01d0a42011c025804512fe044c33485f90ce2094432f85ad0b4a14a42e480f30c2a020c144826d075a309a128c97f022619c429085f9003a19a4023804b008a0e8c5938661064e0e3408a81b4822725fc08984ed0c71044e089819509da151c3204113803a09cc089897f04a209d427680470096011431d852d089d09d6023804b008a0e3c2d084f704ea321c1d184ed0c76179c3174275808e012c1c785a50a760a2414284ed0c161454311425188ba14841288047009613b43158bf7050a007c2b486330aca147c1c74113808e012c08985cb0a3e09d42d6838f09da113e31781f10c6509d600e827389da18d2089c04b009209cc08985dd089e201c608863c84e70654139863f09e219ea139c04b0092113c31e8061896a10f45aa401d803a149400e80610c2a174c2a3867e80c300742928273003a18a414282290a4209440308aae84e7007429085f904ea007402380450ce20e6c13985650a2203c408a833284e70074321804704e62fcc3104275803a13cc321401d92fe007422e852104a2011c02284ed0be218e41cd85d114a2188c30585150aca14442e4862f186617a200ec01d022713b431f401d8a86151c00e811304ea25fc2af4275808e012431382750c81157e02380490abe09d431c85d30c15157e30485d30c01044e00e85430a2a13b4311401d8a86151c089804b0092158c2b2850f0a2216dc227863d0abe09dc00e86270c4a2f7c0fb455f8abe18ec33a85b50ba619aa2afc4670abd09de309860f032a194a00ec4b5008e01142e4801d0c7619d432c85b5087e2a0c335401d808e01242338cb3027a09dc12e846b0039044e2908047009601242f785f50bee15ac23185630a1e16dc22785f30c7a110465984b51372044c09e82770bd915ae2908047009217bc13a85f08ad3148412886230c5618e428a84690c15150e27685428abf05446594543850a148412885470c8226fc1cd85428a43166c290455d89d618e22a1c97f0c7114f614a82970c4514864bf85208a5b16b416085ea8a4b25fc33845218c721466276867088970654278861287d313b4303425187d2112a0e2c0450092050c2db85df0389043e02380450cca02142e488c90a49042e085810f15d5069e10c8a168027119c0a581a7002508961128a7904a111464b381e487870474037402986ae00a440d43b594a62e140bc8ba886b30d641e183b508a1145e2b5859e8a1710ac53b43f98962157216bc3f905ae0562117c145058208bc2a88553093a28aa281c4ef120d06c610784b11365009e0f280270bc5008e0d8802300850ef60b18261077914062e087a289ff0c4418f440d91ca103417782e9170113f647687f311ba22bc191836504c22f82247c6dd010a237216fc2df0da511fe27587e488ef0d94239c2bf152d115639f80850d35114e276886688a30ec4367444d851200320e7c92f039e22a2224c28902a208ea210c1630731102e0b18058865f1b0419786c30d2a268c34143d387a628b40be8b6287a705dc3ee43cb937a163a1e0c8fb13ae2fc21dec20f15010ee61e688f5028a10ac4ab4059885607f40a180588733268400b436f810a056e0a2823302b61f242a9436d8d9a09843d5436b828a2e3a171c3a9164d09be1d388be821b0b8c1374073821a01ca02bc28d00ad0cf613088348447099411143358d9a329a00ec6cd0fed006600c801c86670e0c1e4432d89a20f4c23383d903b20cca0c0c181066a29340be8b7e865713b43d34301907622b2147c4e910810106036881d0081092e19587b080830c04220865317c6010412584af09621f4a125c601051e320c1ec816b065a0a74125833d086229fa125c48907961564125433d88622342196c601051e2f8c1988431053a2f5a195c4ed0fd50a3e5f187bd0b8e229c25882490ab230bc1e58951064604f42ec8664808311045f1804108ce0a3c05b8690851f0a44142828f08ce0c5e181892704a10c1e41c899b10c501061ec816b08ce131424b849314d20a8402082910d1a0c0e0e6848680830104180c8d3121907de21089948387115c21f81a1840a121a088c42b127620a435e406d8d9a32dc3d882650e7900860a383cf042206844a8827707be15442a58021024a143c62d847f03861124226827100da03ac18381f70222315217ec141062e317216fc0850cc90b6e51484c114650b460a28201033a1ba429b42cb828a07f44f08820854b0af421b8145138623d214dc26d12d50a1e0a285ae84f32a14558401d803a00844ee426f961a2c241728a0083f7194448880ce83e30e8c59341e7874a2a320f1c32b05a1065622083830329076664b8400832b117c0ec83ff063a06541e483a3181a2e8455141d98926130a0dac3a31539065622083c7015e132a0c6c4d1133105fe5128b8d030a2c820b2cb9f167e0614521413f805600b40c6412b97be249a08ec1730d7d046e1d9873302821e22089c25d0989041619682ca81fb1b3427587ba81f713b43c740f982da265a07bc0850da103a615080d116f603e40b884f91681024e06889610126029407d409381a20a844b080f901fa03dc049895901aa))))) (q (q (q (ReplayFast.packedGroup 6 0x5b405e84eb060e21ea05ec843111a266c436409389da1fe202ac0550d9a01ee19587be80b730140e7830c80ab1b34049807b077e016c02a84ed0e75024e03d825d12ca1b345f88383012212d404987d70f9a0d9405e86f101d1024e12e807b00b62594366809305b203d205ec6cd05060a8405e409384ba01ec02d89650d9a024c07a40bd84ba2fc424b89650d9a249c13e409384ba01ec05c83830d9a034404940b997e2125c05c84f9021d02e627c80b9047d024e03d838304ba23ec049818f031205f45b28b17081a12141fd83c0812701ec04883830d9a295c50f836502ee05c45178a0b01a60a7440b8a4680b701ec366825d017a25945f8838301221f6c24b84b50fa20d942a087f301a2024c34f82d9047e309c26e892706662b5c5c38aed00b613e40be80eb13bd02f636680690e8901ee3668069017a1d1405e807b0d9a09743fc846b0fe610c4062844113d21c5c0b684930fb626bc16c80fc818b1b3405e87eb01221f441b4825d00f61fe423587f30fe224dc15f858d0fb502f603d86cd04ba031404884eb0fd2199423587e7086212a40af87e5126e0afc3e983310179057e12e846b0d9a11044f4871702da124c19889af01fb2e240be8c3714b103d627687ac818b01a42e6806c81230e0414d809b092a125c1a884dd184d01ee36684ef18dd01a602a826104ca03f202ac26104ca08a4366825d00da1eec1c18bf112ca132c24a84a7096a1eb4034839b066601ec13286cd04c21ed43d382d9084a09743d98c0100aa11dc1b6405584ca1b3413087b50f660f340a2839b0f4e17a44088823018a020c04882b900aa16c42dd84990a6a105c209823102fa272c3c880f5141501a613286cd04c20974114806d0f760e0c265806900f711044bc406984ca1b34130825d045201b44b287ad17e212d43da87a705b21eec03483b7064e129c2498497092a0e0c3d9815f06da0e8c40882c506660ae4041807b00aa108c2d8821109321e442098c751396136c13d415f86ca2b6a09fc4eb0fe101a6366806902771ebc08cc4ed00b101a613180591256098c41b806904c21d5412e846b0276046424b8493096e08ec5348861051221c416c89a30e1101a612e806917e2038209dc26304ba2fc4130875512d6214c437805908d627a4263811908820dec4388a6d10c101a613182610eaa1b3412e8497096e12d443089f7023204ec4388449106e0b64034844114e501a641b886110ea082c0348c0a8277098c41b84b5023210ac1e684b7092e04f412e813b04c60984430875505b212cc4d185bf0e1216cc14483ef047a0afc04d88528277016436684ed0f5d0466366887304c61f7a070c05909d60382013cc45004d00e601c8bac822705bc5cc40f3886222da078c45f027501a60ff82010e1101664528059096a01a41c088cf01e22b2c21f81f713d223e4089887681e32414034838301e101a602c81eb01e5016603488ff023223e402c87e30d9a09ac49b88e105b204fc1c08bc2827f0b64257806908e6233a02cc11911f223fc02c877d050e16fc09f405991fe058c08c88f902be21dc394826300b1057e47f8163048a09b4144887704c60e620aac16308620a1c0a289ec827f12cc09f88e082730b6c518411991fe05544828441157a2f8c0b687e313362382078c4ef11ed01a61b0887702721f8c131811911f203c4467813f11c2055448281eb11fe12cc0b185bf00b216cc1438729019e1df445d826d00d105562788876827f21dc07888cf096e0a6c3be82a505c622ea08cc36110ee04fc4708367023223da09fc877128a269a09cc361135104660ca8ab481e3046409e8ab50286044c39480f1051209a44528139117604fc47086c503f623fa09fc26d12c904e64ed846882330464452412584da132a08ccab502260afc21b8119087619441bd88e0823307ac48088ff0fc6058c13180590e520456144826d0731044e3be88a5057e044c3f18acb13a223fc44f88e0822710dc0a288f515561544481849d0b22015447f40f3956a21da078c4f311ed037e05a84ca81bb07544e64097920e058c3f2406381be03740038224809724d409c816a809310ac4c6404789f2025a022c13f00c5007602380f10c1603cc30b801d0bfa01140248c1b0282057a023c0f101e6185c00e85fd008e0114024826d0c86012c2938523024a316c4a1862303923012025c04b01e2011c022897f0c7230cc07880f30c2e09b45f884b50c7a058c24b8643003a14840228395047e0a7429e89f718ae2a42079c0f10c8603c45f9855c81e300741f48045009207f407980f1038d03ce02581190a3203cc09e8141022a050c087844b0c1d043e1c1826d14be137419940f383fa043c0258047008a01240e085450a2216d4078811501e61724089861b036a1862078c04b0a8a1444023804501e103ce07984ed0c2903ce02581fd008a01240e085450a2216d408784f104da0554079853f18b601245f684ed0cfe18a42358283084218f2079c04501e50556022825d04c603ce30d861f032a23ec23580f30c39043e278810f038605540a0861282ab2f7c0e1810f028205520e1c10f038a33240a181c2838b13b433f410f8a420114024810f03fa07042a2851117e619ba087c0450092043c6648c4b133a18f421281c3079a2fe41f641c389da19da087c10f02aa0f9c13b4155808a) (ReplayFast.packedGroup 6 0x210422b88ab09da20fc03e83df041e1f6203ec457107e0f3c26c82b90d722c9c1be85c703d61dec59282a7106d018e26d84d309b226fc03180759166210a035c04f1409018e26d84d309b226fc1474053818e037a020c36518f10086278808a8027008400982048043110422f84868027110404f844108ce100400981d7090d004e23384411976014c03e80130042133c1cf81e3181a07ba010c01300fa110465d8195075e119c5ef805306fe137a009c44108ce004c4b180208027119c2208cbb069607ac03e8895080207640298c37069a01ac1ec8169098612e40098ccd01e20a7456c81950246018c2a4844108ce10040a88053053a065449c89c9044e0d6402040138882119c1568339032a06dc00983e500ea24bc0e98123011101f62208cbb00fa2af45f18441001e32ec60680a280fb318c04a40418452065403e84f317be010203ec1950cad014e02980a100f9014e03e844107b2014c196816a80a701f4220846701822b74029849f016e05d2060c07d0182110414284d108ce03163c984de81830a1422081cd03ea128c24b835f016e1c5a03ec0c10882119c200828500fa0c5c150807d8882030465d84d1018a01f4159825480fb087c23384410802052c067807d0501033e220846706061002062c21f018902e605c878a8183128406080c582562622060cbdf054102f622988ec8173123c27e409f89263364262409b97e61992045c667010f199401fc833032a215c043808b00d22fcc42c87ab02c604543a88145096210ac0db83cd08fa18b40aa828710be00fc29b85590b7e065c040877103da0a64028408b832a215c382808b0ea2021c42c893b0b7614d460d8bf30f55022e0ca870510ae021c42c885f00d210ac0a1893b0b6216ec2ab84990a5620cc00c87ab02c6200425989a314f6065c3fe885105d207e414182190d4a285c1bb82cf0b05021e6088664810301a460f4077916a1cea039c6970d521a1434580f30d9101ae1b9894480a713e461b840680430e04261401d803a0082002c01d0009014600e8202808f1a640ff82010e25006600c8901070622aa00cc2670d9a0204023809b055602e400c809f1926203c62b892901da048c40c401981021b3402386450156020436680470c8a006405888188033011c04086cd101e026c1558c9318ae00644948c8f045215fc02880530a12146c043807715d22b9c17289f080a301ac114808b0a3608140d6829f0a1214c44a4805100e606ea05cc2ab01021b340238645013608a41df83c71032027c649880f191e15fc0858c571252006437b852f011601ac620408b8116021c15d807715cd027e04086cd008e02ac322409b808e0204366864501561782040c081013e099c10b86cd006a13e40d980b9013612e412c40b9813e324c2a782f2813f30dc13382170d9a06cc04f84b903bd027e04f814d0103111c055890080ff0b040a28069045e122c24683f1122229c2034c25d017201fc24b806880ff00343668167017a1b34006825d025a08fc05580d0801b05dc00640798cda224a034cbf10bfd015605a84c6801b097400689370d9a028a006c05500d201e412e807f001a08fc040400d80f201fc12e800d0b4e02f602a8069010302e4131884e801b01e4040807f017a02e402a825d0b56003411e83f707f6135c25284f9097a05c44fe40bd818a097405c80bd018213e449640c5817202f410340c1840e064205ec0b904ba02f41048190817b0154131806904ba02f447d8756817b1b3412e8289017a034c1c580a7125902f61448055017a091c12e8181014e08f405a8497099102f6060803d04ba265c05c820b13b201a447d80bd0ca50306034825d018223ec32940c181821b3412e8717124d03060608a230d9a097457280ad014e2be46478ac9053a039c5bf80d5016a132424b85408183031405c805504c601a4060825d017213e40c8820b0512029c12140c584ba27644cb80b900aa098c034820b017a03063af84390e9902f60eb86cd04ba05240a787170dc232aa05cc0cf04ba03d424b80b9099602f406084f9047d02f612e846b01ea12dc05c80cf012203f436680f9019e031402a82630d9a09740b68175017a034c02d818102021672069c0d305390406366816d019e031402a825d00b6060415486f101d61e5205cc25d019e05f405c80f50d9a031424b84b7021e057c07e8491012211ac0c482390201062606780c500aa098c366825d1342101442282cf090a0f4a0bec0f5019e031424b84b7021e029c06780f5092e12f425b85410d9a09743cd41778d9a0a820b8c40d048e2092080c16d0201057e45580fd04ba11ac02a8263107a0f3407a84b70b8e033c04888330646109424b80c5021e020c16e831d1061043e366825d047e028c2268c2681fb03141808055018a098c12e846b1106058c07a84b710ca033c04888570d9a0b641b280fd070603445c340fd80aa098c062867881eb09740628bf10cfa09745f8846b00aa098c53e825d098e0dec5f8805504c6195c02a825d17e2033c04882630cb6015412e8bf1115603ae25985890ca1033e02a8069018a098c12e87590e9a1d842358937095a1d6c3a9816305b212cc4d185bf0b861b8c2d9858b09f6118c067874f0ca21d441d485d10e8e085414b824e81d31d8c15e876a818b065402a82630d9a097423584410e2e)) (q (ReplayFast.packedGroup 6 0x18a08cc4f300a1040e0998102816f074c0ae8031016d0446231882680f710a4031407580ea01ea087c10f0e6a0804387410f83fa07fc445410b858e018a081ca6702b903f62f4872081f3220c07ac4ed122d023e0088133011d03ce48380131215038615d8062816f078400d80fe81530d94031403b8206016200ac34905a900160318437028a0af405b8005169630dc509400580c6051415e80b700d2001459b80b3141100160318437028a0af41f985b90a2602dc17d80690b7614ac0ce819903d20bdc01d8305015214d41f38c37034a281c25f80e100a20b441158127041a084c0ef82d3141a005427682b1000a173c079847b142903861ad8a10816f05140318437060a0af403483e701f20ba407080b701ea13043518b37090a03f416740f596960e0416740b781c20514031843700d203d405b8b3c81eb03840a28063057a01a407a80b7166d03d60fc80e1007a0c141f3856701ea1304083c169030503f61be831e81eb03841f38305059e0d1c0bc814500c610dc15e83f30b7614d403480010456083420d80b7002d038603180f905d200f40a28437060a0af4054806907ce03845ac885b0d4e2cec2b380fd01ea0b3a07cc063007a051421b8305057a0fcc2dc8513015201a41f38b4516722d4417a856710b626ac07c80fd84d605aa07cc2cf06c203d60f58a9f063d02a60a28063086e0af41f985bb0a5616e4289830500d20f9c07e810101f203d4504819d05f6281c16781f906c230940548ccd00e104060348c3701662cda07ec14500c60af40348101166e02cc0318437028a0af418283e701f904060a28063086e0af418283e7186e03f207cc3e7028a08a40ac8063086e0c1415e80f901fb040418f843f01f9040603181f106ee0b3c07040f9828a018c21b82bd060a08a41f3815901ea28244a582ce81eb03d42218ba1063d03d603180f505d201a407e80f9072e0b3c59b40fd95f61d9a07cc063098226dc070856702d103d625b81a5168a2d441678443090a0ca409b89aa81e701a450a8a0b0822142a070c0e1141103c637687450ec2102c3c540e780c6039c15d88c500262302075cbbd17720e1c57340e1968a0ba45a4407189b22712028c06901e201443d6807110da00643a980f30ca901c6075886b00a22b2c3d6405181d621ac028875300e21b1405e407180a21d4c436804501d621ac078886500e21c1c54380e110c6156435280f480e3058c20480510ea6091408a405181d621ac07888650c6223d42a8854b093a14e4286855710da01c405e893b00a101c6608865480a312b40a2842b02c625540408199032e07b414c807100a103d640087fe808b195c42380eb10d603c443280f50ea60064362886d0f5a02f40b180f90e0e03840888a7b0ab216fc43480011002255422b828b0ffe138435482190506285c022804f152903e6075886b01ea1d4c00c87ad0d8a02f40b1811481eb03ac43580f1182203ca070c5b3028624ec05e80e10b66253c43485910c99038607a8753084a038207ac0d100d230bc0a289510ffe16cc4a789e110d20f6c38340f3820e02f4432814500d203cc02c80f500d2020c2f4808b010a1aa40908bf302061eb4154854d0ffd03ce05e886501e6022c1be80f9010627bc190877f0a9e1eb207cc865020e051403480f594ca02f2079c0bd064a1dfc5f987ac81e3004c32640eb89d221b2073c89900c5038625a89e881b310b403140d5857a018a02cc11901c201643aa8bf307061ebc4b8819503d621c41dc887281a310dc03140cf80d2050c64a4059812201640448063019e09b402c80d509da24dc43080eb10e612d45f880d081ab006409d40d189d621ba067c0d1019e0162068c01312e1033e276887081970f8c0d5857881830ba403140a185de018a04fc2eb00c5025622a87ca811313b4045407d857e018a03ac07508ea11b448e407b922611bc48a407590aa2462031c06313fa3044455406380ea018c04f407580c622bc25a807b087e01d203dcb551155018e031801313f9018e204806306020f3404a8019115601a42158089074a06342ce80a109da1e9c03d88d110022c942ac807d0b6624ec38140a1812a0064180806908120282044c301012a01a400c84090112028642187bf0816058c08a871481130c0404a842b00d222ac00c840909da20c43d381630142228c28585b10b7600f42ab84990a5620044aa81970ff601ec27081f9050602241d182cf0d720ed2050c0690032050c08a8702812b0c044558cdd012a13b41dc87d8812b3374455830107722fcc3df407d899a11a456f407b80c606343fd406391362104231807d00c60254530406380c6006403d407d80fa22bc04fc4ed10790256034889b1082004c1808457081620fc031889b1082006403e80130602210c3d381111079022600c81a680fb226c42086c500c7337403e884309b2136c26980630602256c147407d89b2136c26980630602256c459406380fa210c03186cd04be1efa031c07d108622cc031807d0e2a02243df859f0aa21274107822901b2210c26d84d909a6301c22b8897116227d41e783df113a0ae459385c709060c841a7837d11550226031807d1086136c26c84d3011221046038457112e29d438a88b10446204c1e788150d762fcc0654089905601f603e84ed10621184147407d8452018c372806909d2) (q (ReplayFast.packedGroup 6 0xa0c136823b191e00c402d80191956155406589868147016c188830f0319016e02e826d11f60864141826d0476323c018805d09a2006418f801303ea016c06e80c4805f00bc167409785e205340c7405d80ba13040558c8e80bb0064136805c80d712ec4bd831e80bb15ec64780a7014a032202dc219050608ec00c80d300b500ae02e84c3092a00ac02e84c3097202440bf801302b212d40b68003040a061a02ec05d0056153c4a58cbe80bb02442a783ab07460ea402e8097014621e4009806a8147252c028811d07460ea41d8813b063e07ac009888300362f9a04bc4f3129604741d180910a9e05fc0f5801302da025c0ac86a107762c6a035c70b0ca621fc356884900d61ec202ec425074601742ff80910756153c08e83a30752252c0f58afd066a03c405183b9079a1bf43dd88150f89028e19a83b307ce05640c480b9169e03045ab405d8122153c1d1817f03d6011632984eb09da21ec1dc87b08057153c0bf801300560ea44a58033997a028a015c34f09ba13644088a6b06a62604015805d005e00cc022820908a208dc0f24045805e017426e801f012206540884033805e017426e84d90996216c0f280910bc500be009831e8057208c1d18009000e01140178353004a00aa017c823074600240038045129600bc01a8071063e121426184b9014500ae0198031005601c418f8195890a042a0c9ca3d177605345e1417d810a05f20c8c0e1026e27520c7cbc515d20e1c5e04189817a0edc42e417782ee2b320c0cbaf029a2ec20bfc3a30bfd00160ac800482fb0c8c1a1417793d605345674171815201f41f0412b89da1b7207cc4ed00a1036606c80f90612052c068891481b311f407c80d902560c7c164850282cb052c06887ec81f303e40a5812d02bf2484276888a81f306540a580d101f105564d280c10d4d018e17c8062829f0bd4031414d85ca018a0a5c43100c50526170806282770d9c031413786d2018a096c43900c504ae2198062824f0e1419b405985460162092c39100b1048e1d08058823b0e7402c411387360162082c4cf00b1040603481bc81fb01a417e40f380d205fa077c069191503b6009856681d301a42d4408189620202073c06907f1038e03480ee81bf01a412440cf80d229ea063c069032d02fe034819a802b0acc00a4037806e25da056c0690239021e034877480e701a44dd405580d21352022c3a9020901060348164807f1b3412b402980d2109a006c06913f1002e00685e4800730dc02a80df0006121402184f90012002c0128029007e193c1ba8cbe807f30dc02a801f01be000c24284f900860024014816b00c6004c01e803f00d20114020806300260d94332808b063a031a022c2d900e623cc1b2808b03fa0112039c2d900d2302c5cc80bf1659011603486f30e3a058c0aa801704da1b9a01fc01300aa007c06f8003090a30dc27c8043001200a4022831d02d6018c212803d00d201cc01f80c7010e24dc13680cf015a15f416580e8819f13b446d40c78e3e23640a181fd083a2caa039c06900aa037c0018485186e13e40218009005205ac020801300aa007c06f8003090a30dc27c8043001200a4022831d02d6031c07c80cf00e61c92067c06900c630dc0678163002e279c13681fd08b6212c15d8b14819f1fc427687b2818f015400f80df0006010c004816b00c6004c15f80ad00e602f2056c4f9084a00f405687790b7614ac0638051019e1bd2063c937020202fe1368506815b01a40b180b3002d0116021800902d6018c022806900e602f4028808706d2238c3e9840b0e45021e03488c70e36102c3e34073816624da022c4f900d201060598c22805305ac0318425002600f41b084c107020dec1c18069002e00a405e86c702c605bc3e387d5057e2e5a014c069002e00a436382d9022500a6009847d01e61d2432882bf0795000e034800280370b64031400380aa037c0568003099602fc61b84c3092a0d4c2498be3003e004c031804309f2311409280c30012001c0b584310b2609e400d82a10052048c063804106aa175c071401b82d6018c21882790b260494261849506a6004c18e801b02461614020c06308620114020832f032603b414a85071585010602087c100e60aec52e401b898612541a98013024a018c24b847d00520a74102848705861e4c22b8109035e006c4a381b9008a13b408d80fd01ce1bb4399841f0d0d011604380410089031e23081a08007031c0218a630005037e0f580c708d502b65f1801f00aa30dc00980bd015a0c7402f8063008613e41c18009004a049434480df024e00a409588830fda0a5448b412b80c610dc20e81431695049e261849700260a7410284870586115c0d7801b03722a2421b836511b1037e37c86eb0e620a9438c402980522f645eb82e117a502b605e80ad00c502e6078873705962232056c01f002600f427c80df018e09b4056843701720d9c275811b16b102e6329872d059621ea056c01308fa03ca036c2df0ca5019e27580b8803f007c02980b3099500a617382ed0599007e2318055002610fc242804309f23114004802500e207940b4806718921aac00f80b5005201b461b8123053a02b2091c0630552271c40b89d30f3902b605989c080db0cd403680ad066501b6275806c80ab12e4135805481e71e7c079412196021304585410d821a) (ReplayFast.packedGroup 6 0x341c086cd013609fc51d807d088a246a00ac00b0d9a05340c28b988023002c3668a37030a2e5a004c0b50019001e08e8007001a0e0400586cd002a334427c8abd08860b5c05580b1090a05dc06d8011001205a40048015002e0062008c00d0016005400884b909f21b340d98a550702023c11080cd024e00b200cc68f0f0213ac02d4007801a0e04005801507ce004452a8abd088602ac00c84a3024e001c066802d84b60a7c00a815918920a140928130800f00341c0801507ce29540088019024e002c36680b101562af42218159005a001c624803b024a1bdc57e4007805a002400683e70016005427c838119a202c40558abd0886121416b8007001205a200cc00b097213e436681b3026605a400583e7002a056400886cd001a12e427c81b3157a0e046688443090a023c0168019026602c405582d7000f005c0038afc803312e410f82b503b5005e016801502b2002c25c828d00ae0de40d480b70c19002e034806d08d600340b680b513b602c405583830702004c00a8017003200bc029803b0246278c0ac800a805f00341b0801513d605dc02a817302f2043424286a2803301b4235800d06f605b400b8927016202ac05a83830702004c00c80ff00a62b44031804280330064189802e80db0034033c3830bfd016609189e280170a740054043801a0d8400a80c502ca194c048804280a7005c49b800d002a019c02c80c5012a059403e8053177e33440ba4067801a0d8400a842500b2031404a80670ca601f4042836b196a1a5c34f8597003612ac1ae40678e82021434e405982c6019c036404380861f9404b88e2808704fc41681188067060451a400d811a24f4034800d0066132c4988bff00b20294021801b0636043a052c069014a2e6a021c043127a03e202cc033099624c40348bff127a267c00a805917321c9c009800302b2036202cc069127a2f142638495133e010c0a883b7078a249c02c403380d200ca005c01700160f0c378403397fe00cc00184f9186e131c2658493037e110a019c93d099600cc242831b001900ce1048bff01ae132c22183fb03062ffc01940d78272064a021c043011b216c265404397fe005419a8043111a0234009892104022e6c5cc80a5829203045cb8c37145102362658443098e124c0218917084a00543c584b90fe62e741aa891e80df045c3d240438066010c00a8335002e058c00180f7133e1f6c052801b1731010e00a8335002e02340378411131500ce4cf816c801b035c18f80d70066003461b8043188a05245de8b9709f20d6c39380710ad9010e06b8033001a2e640218009013204840b3820100a1035e0018033801a035c00984c7097204e4019831901ad03660b6818281af2ffc006831f027213fc18980d90242059c05e814b01ae110c1fa827b06c611b45e480c11485035e5e58aa9178e035c52040d982720b2406c8443178e030452041678242232c09b88e6801b2ffc2ff800d090a132a006c5ff098e12e4001895d13ee00320adc4e9111905461db8113079103ae01580ea827304e451c80a1176d04e60a480c1146d04b606483450ec10486054866480730974090812d0272053401c412d829202845174121945a2e940608ba6823b004c2ff4115902e01f43ce40e180fa038427688c0822310d448b410d87f6334207bc9650bfd03ae4a5857281bb04b40a5892081b70d840868425098204841b8814d15fd034e0ac811b008e082c59840cb89e617fc009890901a217fc0098909015a194c06580d30572035445e83a90702153c0f5834f0fd62434190877e81a7032c4a588e9015a194c2ff801312120e042a781eb0fd624341b583150036058c2df8a4a819702b4329876d0bfe004c484866500fa032c0a2836f0dae126c45e83930b7216ec28e8535180608ac3f5848d097209ac323833e819717fc00989090cca01f405686530c02004c4848881009a03a44868591121d03262768c3e818b022c32e809f813602243e880ad0ede008446f80131822027c46d40b982261742056c26d0029027e1dc88dc812f24fc4a9409180d201f40ad405b81ee199202ac9eb159e027c5694007800e036c0c589b5029a26c2018cb39166e05345034025895212ac05e4019812e03aa00ac01900d2016c0128031036628d404884b500aa30ec0b3897d12d2086c11f801503010156048846b0062016c012801704120152048c05b00622ec40b680170062016c0128a35013e2ed442d8054806300c414e406382c6062202ec8ef123e246c272892280b700640318969004a016c0318013006201a4378805d04160544056811480bb017401882910122205c012813700b605b4034801712ba05e41bd89c71731016e031805b0cc6112410e80b880b7018c009803100d2082c377805b145102e6031801300ba0c7a031c03100ba018c37880a788d617fa031c93700621e7402e8091055212bc148813b0812271c1e680d1102e01f4191833f0b1e127427a850d07de018c0b98a4a814b1eec10087f880bb017400c803100d22594154809107062fc440b84b50152271c5e140a38146029452380a117a902960a4814d1491028e5e88a4501822f3a02ec02507060064018829d00d228d45d980c11761016e0ff81fd02510096136800309f2010c0128243047e136c26e849717e231f2018c26d00ba028c26282b70432)))) (q (q (ReplayFast.packedGroup 6 0x5c00880090bfe13b45f1806103ce1ee435a8025111600dc04283bc80a7003c004404d896a2d542ff40298052005c023804d09d2221c0a5888b00c217fa026c0d10051011e2768016805302b40148602808302b430140298082005c008802909d200da014c5ff16aa12d4008802903ce05b42cd80470412061a023c383008616041048071079100a60148041808217fc5aa8493096a011c0268b43028a014c5bf816f04122e8a029c011026a1e1403a8bdc809b0044150404796aa12d4105801100a61da2020c5ff16aa124c25a838300222b74201820b186e1da2014c01717fa138c0a08b5a802f02b430185ff009a01040568ba116aa12d400b820b008e056408d8b3300aa016c031833d0221005e00a801716aa12d45d0804d0082018c45c8041009a2e845aa84b500c600a4614820f028a10d45ce805c80c723c4490891d06461dfa014c01516aa12d45d0804d0082083c04f8063012a02142a8849d00ca00a4478892108462472014c4b5041e22e4278802911190196244832311d617ec47840638db21b7c01486dc809b00540208067009a119c2ff8ba116aa01843488491092604f41378cbb013e0ae405085510aa614e428e806300ca01dc0b180c7040201440be86b680ef02f40be86dc80c7154c28e806309e20196478817d0dbd018e449842f1119016e00a88df085e2372026c04d0bfd015639c842f0e6d013603080dd0bfe0184020804b09e22ff419e888c8097224c49088b70e7101060088586807b13b436f4039974200e40284037806e04a201ccba10c9500de492882e806b0344048401b8d961b6c00d817a805b0054062402b89de1ec2004c009131d0056008838101d5001e608847e80073044329859109da1e443db80d101d10006001803d002200b4017803708ea11c4204800100261fd420780ad00b608240aa4001806e00442048015005a1024008800308860004020802f08ae02b4025800700561acc01c8159020607444e74007805a004400180ad0812110c01e802f084a0134668803502f21214003404d8812004401680030886115c0258039807a00bc2428154806b00f44fb815900720a740518115170203045c1401589da272a001c015002200b401b847508e2102401a804d0006110a026c13d00261fd461b83d4806b0054008803708ea11c401a80130f721fd420780ad0e86050437d8c2b053a1e8c1498076806b0054008803708ea00d43f78145015a1e3201ac015002200dc20480350f6602b42838505007205ac14e870100ed00d600a8011006e051401a80ad0a0d00d62048505007205ac14e80ad025a01da00ac065015a10242388475006e00b400884f913ee00bc02d801302b200544e587ef0f1a00d402a82b9021a03b4026802b151a1e8202ac78701aa01f43e187cf0056276c0d1856c806b1fbc20489f702ba00d43c380d500fa1f0c04c87ce802b004c52a8159081227dc020802f099a141401c805500c60a740518787002a045202dc4f9005e10943dc84430fea0fdc1fd83e5033e0904097805b000e054c0fe86fa80cb0044016803708ea11c4204807908861fd420783d5186e019203cc003081205b40324077948e104450d406594061044505402d89da00b202dc13d0e86055c02d8500805b00dc238803f005a052c01b8be30026022c2548051003602a45f4808b015200441c187b30f6201f42ca403f80221ee2016c94b00a2006c0a5838117d204ec01580370986125425c83510f6200b40da4037815a13b401b84710ebe11d43c6801f80261d6403d82450952102403b803f0dc6141401c816b053a03243a38b7f01be00bc2ad8b7b0a1a292c060801f143500fe03d8013048a10240db80cf1346050c0ac801b029a03040328051005e252c58c8b49199e05aa01bc4ed006e1dfc03c802f006e083c1908097011600ac1a8834f01060ae405a85bb0a6a00fa04bc079006e0c8c0288097082202ac2d880b1016b10944d64097879a01f421283eb0b7216ec289851d0a6a025c19d814e81670abc050407982c601e2058c94b00fa022a03cc4ed006e083c03c808b02e22f8c0284079806e01ec1e6820f0952252c028801b082e170c27d8030806f039c23a847108f213b401b8013111e1c441f28c2b033e01e440582711282020201bc24502c61024442870d0a0a05ac01c88050f3a037c2ac8c2f0ac21c344428245041e00fc01c829d100a1e74633802100a613ac57a8037143500e615083dc800f00e4003406980d2145a057c06901e102ae03481b0803b01a400e40a780d20dba052c06903b902860348c02813701a4466409780d21caa04ac0691961023e03486a2811b01a43b2406d80d215c2031c235000d016e034893280af01a42ed4055846e001a029c0b3000d010e0618006808312fc003403f80d208b2019c069046500c6034824c805f1304003402d8176001a010c0af000d00660098602802f008446f401580560d5a008c26b000d00361c1810a801701a460d85510a7207f40a084ed041e02b407e8beb12420184069891d0142145a004c4ed0711001e0068383014e00341bd811d0012002c0068abd000e0e0422184850022333c083401180161b34004800700622af422184850022005451f80070012002c55e8443090212143668031008200440c18935002a03cc00b816109ce00fc01940178016) (ReplayFast.packedGroup 6 0x344046880d10122e740088002803b00540a2808b084a10fc03e80a70d6a0f5c046880a8037006400280011116000444684eb063a21ea00cc015001e022c03e8017001e001423e800d084a05141f985bb0a6a008400c8015028a022c47a80330106021447e80368033005423e8021001e00342128017028a0fcc2dd85350a66038c00283050116082c0ac8033010a006437f83d70d01006600a847d001a022c0ff81cb011e2bbc09b811e800b0054007800508fa0034212808b00fa005c0a283f30b7614d427488f50071001600a800f0116005c03e800500320034212802f0042029c40f86b48033003c2cd8c11002a022c03e8001002e1ac406880a6800b0c7c00a800f011601f40008017000a21ec42481eb0b220d8443e8019003a1ab400d82ff13a9007600a801f0115006600a887d004218dc04580170e16051c02b806d168e020c00e86ad00761802002c777001e001400a808b002e006400fc08500fd006600a808b00fa00642c8801f003607ca00fc015011606442c784f718ca1842002c00f000a005a00cc0011005003e44480011106002460886728003004400f80010062006400787b302c61024012816d0046279433e400f803e000401884090026003c013801102da01243dc40278022007c000802713b622fa013c031003e000401383a70055009e009800f081209140b1816d008d00060008027002e00c401f801302c613a400a808b00861ad201fc0150002004c0138031002e293c449808706162242000c015003200c400b802701161abc04280950aa214342a9851d002a022c444800102c612c40a58040804f00c400c80270062004c008803f09d21eea01bc0110d2500c60228031006e13b40098bf4808b007c008803700261024007816d008a01260b18047804609bc18f404589e200dc00884ed00261fe201bc4ed006e00c400c859b0db100de00c867c806300dc00b801109e2024c00a80310189010e04a80ab0a95010620a841909120d040a48342806f005406280170032004c27680110fe200c610784b102c602542a585570061007e00f8017006e010c0088041008a1a4c19e86b4808b010c01b800d084a005c45b8041003e0044276869e8083005400b80430282031404280330aa214e40088037001a109402081fd17d613b40724041802a005c02180c5002200dc02280410f7501160a0808500661544286800d084a12a400084e90f72083c0b18cc500e61064244814d0149010e5fe80378032004c60e8015003e004400c8013018a005c0a580370952000402181fd0f661abc0b18c1b198a02142a885530912143428e80a50682052420c4043829600440098019002e010c3d9816318361e0c0774043802e0064008814b09da00de0098889116e1fc200fc011006e2ff400f8017006e161c020c00d084a102419e804a806f007c00c801700261ccc44487f102c6052c450401f89da007c01b8013002225e201bc019003e009e00887b2803f0004204824502c613b400f815908b605b458f401f802e006400f800109da0914009800d084a009c662833d07a200dc447845900d5009e0098bfc803f13b427480810ab230bc60d870d00261c4200cc02d0022005c0138085003e006434f84ed0d25006600f801700321eec02083d700dd010600f80190f76010400b83e70f8a045c3d284f309a2092c4f28004803300540208017028a10ac00f83e7081200040218019058213b404680450f2212ec167848117c90066021801f0031010e0208409063a0112020c01f008200fc27680288083007c2748586807300443dd402980221fe2013c0170092005c0a285bb0a6a00ca00fc01f002d0096221800c803f01f403d83cd028a02ca00cc4ed0f51005e00b86050032004c07d40199536180c008801500520094231801f0ede01f400c878b01a20f9c00b874502c600e42d885bb0aae14ac4c280bf0e9607e41428c4902da009c46a8a1c8073005400f80190f160f343b7807d01a20faa014c0150032007c3c583cd0ede01f406883eb002a006400f878b00221d142588163004a0f343b7807d01a2005c2d885b90aae126428e8985082e1d2c0608c4913aa044c3294025803e006400880ae803f13b400b401983d60e0c329401780321d8400b86030b221d6c008801f0e75005e30180150eb21e34068808b00fa25d42dc851d004a07ac3ad875d002d009600a808b06c2303c1bd80508037041402c4017802a1d64068808b00fa25d42d88499079e1dc4008873a801b005c27480ad0c06005400b80890036005c023800d004a005c276887f17422d5402884b506461dfc445401b89d6005a006c5ff0036013401480ad02b2005c008806113ee00e426c84db07fa0034021896100be0424276884d0d6a1c44445804f00022a6201cc015002200a4056815900c227dc5aa8493009a082c00b83ff057200e402080c5064613b400a80c50ebe029435a4041802212ec61b829d006e27ea00dc0ad00520564105801108ca006c2ff84bb00c20a7401b89f709f227ea00dc5ff002a00a4056809d018a05641058011174201844fb84f9003626440428040809b011c00b4025802e0094023c4ed007d00960268041004a011c4438011005204f4050854b0aae011c4458081006e005c000884d0aa2143c2338c2b111e253405c85fe804b010400a8053018a)) (q (ReplayFast.packedGroup 3 0xa002c0170006001c0168005001e00040954015802a2372002c00700060074002843f0035001625a801716aa001200ec017001f021401a4007802a031400780030022305c004800701c20072003c0010fda001c3f8401d8006000400b820f003e026a007c00f0cfa0c7400e401f86c207ac07a401d801e000c00e84ed123900762788002801f003c0068425002e000c016807d014e006e278803c801f000c18e800e803307ac1c18003001f13b4065400580fa03440538af08007005400b808b001e001400c801b003a0034001807d01a2029c5914003802a001400783d70036005c00c801d001a16440a2808b00fa) (q (ReplayFast.packedGroup 2 0x4c006843d000213c40ad4003800e00640048005002e000c007800d005e109427684f10bfe30a45fe800b0051003e006842509da13c43248b9d0051001e0018001000e13b400a4007800a005c00180010022001c48b87f300fa083c3cc814501a204042a88069123e127439b84cd07262fec461400789da) (ReplayFast.packedGroup 0 0x2b400080030026003421e815f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18995 : (runProg 6 (evenMask 217) (s18995,get4 s18995 0) p18995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h20 h64 h75 h76 h84 h96 h100 h103 h104 h124 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u11 := (R u75 Z493 75)
  have u12 := (R u76 Z546 76)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s18995 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5513 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z1200 20),Z6791,(R u20 Z1200 20),(R u20 Z1200 20)⟩,(R Z2608 u122 122),Z4231⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z5637 u96 96) u127 127),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1498,Z6937,Z1498,Z1498⟩,(R u104 Z2916 104),(R Z4924 u96 96)⟩,⟨⟨Z700,Z5832,Z700,Z700⟩,⟨(R Z1893 u39 39),(R Z7446 u99 99),(R Z1893 u39 39),(R Z1893 u39 39)⟩,Z3355,(R Z5234 u127 127)⟩,⟨⟨(R u20 Z980 20),Z6408,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u124 (R u76 Z2284 76) 124),(R Z7605 u99 99),(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,Z3665,Z5398⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5565 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1276 121),Z6814,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2663 u99 99),(R Z4367 u127 127)⟩,⟨⟨(R u76 (R u75 Z529 75) 76),(R (R Z5679 u100 100) u127 127),(R u76 (R u75 Z529 75) 76),(R u76 (R u75 Z529 75) 76)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),Z6988,(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127)⟩,(R u121 Z2962 121),(R Z4966 u96 96)⟩,⟨⟨(R u76 Z797 76),(R Z5867 u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z2083,Z7502,Z2083,Z2083⟩,Z3446,(R Z5276 u127 127)⟩,⟨⟨Z1032,Z6500,Z1032,Z1032⟩,⟨(R u126 Z2384 126),Z7701,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3738,Z5427⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5595 u96 96) u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1339 u122 122),Z6846,(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R u124 Z2703 124),(R Z4459 u96 96)⟩,⟨⟨(R u76 Z587 76),(R Z5742 u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1729,(R Z7075 u99 99),Z1729,Z1729⟩,(R u124 Z3117 124),Z5015⟩,⟨⟨(R u20 Z875 20),Z6040,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7535,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3530,Z5322⟩,⟨⟨(R Z1097 u30 30),(R (R Z6644 u99 99) u111 111),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2461,(R (R Z7748 u99 99) u101 101),Z2461,Z2461⟩,Z3789,Z5455⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5617 u96 96),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u20 Z1396 20),Z6888,(R u20 Z1396 20),(R u20 Z1396 20)⟩,(R u126 Z2812 126),(R Z4619 u127 127)⟩,⟨⟨(R Z650 u69 69),(R Z5795 u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1820,Z7322,Z1820,Z1820⟩,(R u64 Z3219 64),Z5193⟩,⟨⟨Z917,Z6260,Z917,Z917⟩,⟨Z2242,Z7579,Z2242,Z2242⟩,Z3591,(R (R Z5351 u96 96) u127 127)⟩,⟨⟨Z1126,Z6729,Z1126,Z1126⟩,⟨(R u121 Z2550 121),(R Z7801 u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3854,Z5484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5517 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),Z6798,(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,Z2613,Z4259⟩,⟨⟨(R Z462 u12 12),(R (R Z5642 u96 96) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1544 126),Z6955,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u57 Z2945 57),(R Z4939 u96 96)⟩,⟨⟨Z704,(R Z5842 u127 127),Z704,Z704⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z7466,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z3375,(R Z5239 u96 96)⟩,⟨⟨(R u20 Z984 20),(R Z6428 u101 101),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7616 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3707,(R Z5407 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5577,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1288,Z6829,Z1288,Z1288⟩,Z2669,(R Z4419 u127 127)⟩,⟨⟨(R u76 (R u75 Z575 75) 76),(R Z5689 u100 100),(R u76 (R u75 Z575 75) 76),(R u76 (R u75 Z575 75) 76)⟩,⟨Z1614,Z6999,Z1614,Z1614⟩,(R u57 Z3029 57),(R Z4982 u96 96)⟩,⟨⟨(R u1 Z823 1),Z5972,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2112 121),Z7512,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3456,(R Z5291 u127 127)⟩,⟨⟨Z1058,(R Z6532 u119 119),Z1058,Z1058⟩,⟨(R u126 Z2391 126),(R Z7709 u111 111),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3754,(R Z5432 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5601 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1363,Z6852,Z1363,Z1363⟩,(R (R Z2741 u54 54) u61 61),(R Z4503 u100 100)⟩,⟨⟨(R u76 Z598 76),Z5757,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1755,Z7105,Z1755,Z1755⟩,(R u124 (R Z3121 u122 122) 124),Z5024⟩,⟨⟨Z895,(R Z6080 u101 101),Z895,Z895⟩,⟨Z2171,Z7542,Z2171,Z2171⟩,Z3550,Z5333⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z6672 u101 101) u119 119),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z7753 u99 99) u119 119),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3806,Z5466⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5621 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u124 Z1424 124),Z6893,(R u124 Z1424 124),(R u124 Z1424 124)⟩,(R u126 Z2818 126),(R Z4647 u127 127)⟩,⟨⟨Z654,(R Z5801 u127 127),Z654,Z654⟩,⟨Z1827,(R Z7355 u99 99),Z1827,Z1827⟩,(R u64 (R u62 Z3266 62) 64),Z5201⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z6292 u119 119),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2253,Z7586,Z2253,Z2253⟩,Z3610,(R (R Z5362 u100 100) u127 127)⟩,⟨⟨(R u7 Z1135 7),Z6737,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2576,(R Z7828 u99 99),Z2576,Z2576⟩,Z3875,Z5491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5528 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1242 57),(R Z6803 u111 111),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2632,Z4299⟩,⟨⟨(R u76 Z470 76),(R (R Z5649 u96 96) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1554,Z6962,Z1554,Z1554⟩,(R u121 Z2954 121),Z4952⟩,⟨⟨(R u7 Z719 7),(R Z5851 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u104 Z1962 104),Z7490,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3385,(R Z5244 u96 96)⟩,⟨⟨(R u20 Z988 20),Z6456,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2328,Z7641,Z2328,Z2328⟩,Z3713,(R Z5418 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5587 u96 96) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6835,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u20 Z2676 20),(R Z4433 u96 96)⟩,⟨⟨(R u76 (R u75 Z579 75) 76),(R (R Z5704 u100 100) u127 127),(R u76 (R u75 Z579 75) 76),(R u76 (R u75 Z579 75) 76)⟩,⟨(R u1 Z1672 1),(R Z7036 u119 119),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z3033 57),(R Z4986 u96 96)⟩,⟨⟨(R u65 Z845 65),Z5988,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2121 121),Z7518,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3471,Z5298⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z6568 u119 119),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2402,(R Z7734 u99 99),Z2402,Z2402⟩,Z3775,(R Z5436 u96 96)⟩⟩,⟨⟨⟨Z268,(R Z5608 u96 96),Z268,Z268⟩,⟨(R u75 Z1373 75),Z6859,(R u75 Z1373 75),(R u75 Z1373 75)⟩,(R (R Z2766 u101 101) u119 119),Z4531⟩,⟨⟨Z621,Z5768,Z621,Z621⟩,⟨(R Z1760 u100 100),(R Z7134 u111 111),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u126 (R u121 Z3157 121) 126),Z5036⟩,⟨⟨Z908,Z6112,Z908,Z908⟩,⟨(R Z2185 u122 122),(R Z7550 u99 99),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3568,(R Z5342 u96 96)⟩,⟨⟨Z1107,Z6713,Z1107,Z1107⟩,⟨(R u57 Z2518 57),Z7772,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3823,(R Z5472 u127 127)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5626 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6899,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2830,(R Z4671 u127 127)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5815 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1834,Z7412,Z1834,Z1834⟩,(R u64 (R u62 Z3279 62) 64),(R Z5209 u96 96)⟩,⟨⟨(R u20 Z972 20),(R Z6340 u111 111),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2269,(R Z7591 u101 101),Z2269,Z2269⟩,Z3644,Z5382⟩,⟨⟨(R u7 Z1145 7),Z6769,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2585 u54 54) u58 58),(R Z4071 u96 96),(R Z5498 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5558 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1268 121),Z6808,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2638,Z4331⟩,⟨⟨(R u76 Z481 76),(R Z5667 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1572,(R Z6970 u119 119),Z1572,Z1572⟩,(R u121 Z2958 121),Z4959⟩,⟨⟨Z774,Z5857,Z774,Z774⟩,⟨(R u104 (R u103 Z2059 103) 104),Z7497,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,Z3413,Z5263⟩,⟨⟨(R u20 Z994 20),Z6480,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R Z2347 u101 101) u111 111),(R Z7690 u99 99),(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,Z3725,Z5423⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5591 u96 96) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1331,(R Z6841 u99 99),Z1331,Z1331⟩,(R u20 Z2685 20),(R Z4443 u96 96)⟩,⟨⟨(R u76 Z583 76),(R Z5724 u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1712,(R Z7061 u99 99),Z1712,Z1712⟩,(R u124 (R u121 Z3048 121) 124),(R Z4992 u100 100)⟩,⟨⟨(R u65 Z853 65),(R Z6008 u101 101),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2136,(R Z7524 u99 99),Z2136,Z2136⟩,Z3512,(R Z5311 u127 127)⟩,⟨⟨Z1077,(R Z6592 u111 111),Z1077,Z1077⟩,⟨(R Z2425 u39 39),(R Z7742 u101 101),(R Z2425 u39 39),(R Z2425 u39 39)⟩,Z3782,(R Z5440 u96 96)⟩⟩,⟨⟨⟨Z293,(R Z5612 u96 96),Z293,Z293⟩,⟨(R u75 Z1386 75),(R Z6867 u99 99),(R u75 Z1386 75),(R u75 Z1386 75)⟩,(R u126 Z2803 126),Z4567⟩,⟨⟨Z635,Z5774,Z635,Z635⟩,⟨Z1773,Z7297,Z1773,Z1773⟩,(R u126 Z3207 126),(R Z5046 u127 127)⟩,⟨⟨(R Z912 u84 84),Z6244,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z2189,Z7562,Z2189,Z2189⟩,Z3574,(R Z5346 u96 96)⟩,⟨⟨Z1114,Z6720,Z1114,Z1114⟩,⟨(R u121 Z2542 121),Z7792,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3835,Z5477⟩⟩,⟨⟨⟨(R u75 (R u65 Z415 65) 75),(R Z5632 u96 96),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1487,Z6924,Z1487,Z1487⟩,Z2843,(R Z4707 u127 127)⟩,⟨⟨Z689,(R Z5827 u127 127),Z689,Z689⟩,⟨Z1842,Z7421,Z1842,Z1842⟩,Z3326,Z5217⟩,⟨⟨(R u20 Z976 20),(R Z6376 u99 99),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u76 Z2275 76),(R Z7596 u119 119),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3656,Z5390⟩,⟨⟨Z1182,Z6783,Z1182,Z1182⟩,Z2599,(R Z4119 u127 127),(R Z5507 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5514 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1206,Z6793,Z1206,Z1206⟩,(R Z2610 u122 122),Z4239⟩,⟨⟨Z440,(R Z5638 u96 96),Z440,Z440⟩,⟨(R u126 Z1533 126),Z6938,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2917,Z4927⟩,⟨⟨Z701,(R Z5834 u127 127),Z701,Z701⟩,⟨(R Z1897 u39 39),Z7449,(R Z1897 u39 39),(R Z1897 u39 39)⟩,Z3359,(R (R Z5235 u96 96) u100 100)⟩,⟨⟨(R u20 Z981 20),Z6412,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u124 (R u76 Z2287 76) 124),Z7608,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,Z3675,Z5399⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5567,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1277 121),Z6816,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2665 u99 99) u119 119),(R Z4371 u96 96)⟩,⟨⟨(R (R u75 (R Z545 u67 67) 75) u79 79),(R Z5682 u100 100),(R (R u75 (R Z545 u67 67) 75) u79 79),(R (R u75 (R Z545 u67 67) 75) u79 79)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z6990,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,(R u121 Z2963 121),Z4972⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R Z5870 u127 127),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R u57 Z2086 57),(R Z7506 u101 101),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3451,Z5278⟩,⟨⟨Z1044,(R Z6508 u99 99),Z1044,Z1044⟩,⟨(R u126 Z2386 126),Z7703,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3739,Z5428⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R Z5597 u96 96) u100 100) u127 127),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨(R Z1340 u122 122),(R Z6847 u119 119),(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R (R Z2715 u84 84) u100 100),(R (R Z4467 u96 96) u127 127)⟩,⟨⟨(R u76 Z589 76),(R Z5746 u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1743,Z7093,Z1743,Z1743⟩,(R (R u124 (R Z3118 u122 122) 124) u128 128),Z5016⟩,⟨⟨(R u20 Z877 20),Z6044,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7537,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3531,Z5324⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R (R Z6652 u99 99) u119 119),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u64 Z2464 64),(R Z7750 u99 99),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3792,Z5460⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5618 u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u20 Z1399 20),Z6890,(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u126 Z2813 126),Z4633⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5796,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1821,Z7328,Z1821,Z1821⟩,(R u64 Z3220 64),(R Z5195 u96 96)⟩,⟨⟨(R u20 Z926 20),(R Z6272 u101 101),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2243,Z7580,Z2243,Z2243⟩,Z3594,(R Z5352 u100 100)⟩,⟨⟨Z1127,Z6732,Z1127,Z1127⟩,⟨(R u121 Z2551 121),Z7813,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3861,(R Z5487 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5518 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R Z6799 u99 99),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,Z2619,(R Z4263 u96 96)⟩,⟨⟨(R Z466 u12 12),(R Z5644 u96 96),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u126 Z1545 126),Z6957,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u57 Z2946 57),Z4943⟩,⟨⟨(R u7 Z707 7),Z5844,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z7470 u99 99),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,Z3376,(R Z5240 u96 96)⟩,⟨⟨(R u20 Z985 20),(R Z6440 u111 111),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7628,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3708,(R Z5411 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5580 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6830,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u20 Z2670 20),(R Z4427 u96 96)⟩,⟨⟨(R u76 (R u75 Z576 75) 76),(R (R Z5692 u100 100) u127 127),(R u76 (R u75 Z576 75) 76),(R u76 (R u75 Z576 75) 76)⟩,⟨(R u64 Z1615 64),(R Z7003 u101 101),(R u64 Z1615 64),(R u64 Z1615 64)⟩,(R u57 Z3030 57),(R Z4983 u96 96)⟩,⟨⟨(R u1 Z825 1),Z5976,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u121 Z2115 121),Z7514,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3458,Z5292⟩,⟨⟨Z1067,Z6536,Z1067,Z1067⟩,⟨(R u126 Z2393 126),(R Z7714 u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3756,(R Z5433 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5602 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1364 u11 11),(R Z6853 u111 111),(R Z1364 u11 11),(R Z1364 u11 11)⟩,(R (R Z2743 u54 54) u61 61),Z4515⟩,⟨⟨Z599,Z5758,Z599,Z599⟩,⟨Z1756,Z7126,Z1756,Z1756⟩,(R (R u124 (R Z3123 u122 122) 124) u128 128),Z5026⟩,⟨⟨Z897,(R Z6092 u111 111),Z897,Z897⟩,⟨Z2173,Z7544,Z2173,Z2173⟩,Z3563,(R Z5339 u127 127)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z6704 u111 111),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2507,(R Z7757 u101 101),Z2507,Z2507⟩,Z3808,Z5467⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5622 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u124 (R u76 Z1430 76) 124),(R Z6894 u99 99),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,Z2821,Z4651⟩,⟨⟨Z657,(R Z5806 u127 127),Z657,Z657⟩,⟨Z1828,(R Z7359 u111 111),Z1828,Z1828⟩,(R u64 (R u62 Z3267 62) 64),Z5203⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6304,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z2264 u12 12),Z7588,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3613,Z5363⟩,⟨⟨(R u7 Z1137 7),Z6738,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2581 u54 54) u58 58),Z3881,(R Z5493 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5531 u100 100) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u57 Z1245 57),Z6804,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2634,Z4303⟩,⟨⟨(R u76 Z478 76),(R (R Z5651 u96 96) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1557,Z6967,Z1557,Z1557⟩,(R u121 Z2955 121),(R Z4953 u96 96)⟩,⟨⟨(R u7 Z720 7),Z5853,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 Z1963 104),Z7491,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3386,(R (R Z5246 u96 96) u127 127)⟩,⟨⟨(R u20 Z989 20),Z6460,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z2342 u101 101) u111 111),Z7643,(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,Z3715,(R Z5419 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5588 u96 96) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6837,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2678,(R Z4435 u96 96)⟩,⟨⟨(R u76 (R u75 Z580 75) 76),(R (R Z5706 u100 100) u127 127),(R u76 (R u75 Z580 75) 76),(R u76 (R u75 Z580 75) 76)⟩,⟨(R u65 Z1694 65),Z7058,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z3034 57),(R Z4987 u96 96)⟩,⟨⟨(R u65 Z847 65),Z5992,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2123 121),Z7520,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3472,(R Z5302 u127 127)⟩,⟨⟨(R Z1074 u69 69),(R Z6576 u99 99),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2404,Z7737,Z2404,Z2404⟩,Z3776,(R Z5437 u96 96)⟩⟩,⟨⟨⟨Z269,(R Z5609 u96 96),Z269,Z269⟩,⟨(R u75 Z1375 75),(R Z6860 u111 111),(R u75 Z1375 75),(R u75 Z1375 75)⟩,(R (R Z2769 u101 101) u119 119),Z4539⟩,⟨⟨Z623,Z5769,Z623,Z623⟩,⟨(R Z1761 u100 100),Z7135,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u126 Z3197 126),Z5037⟩,⟨⟨Z909,(R Z6168 u119 119),Z909,Z909⟩,⟨(R Z2186 u122 122),(R (R Z7554 u101 101) u111 111),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3569,(R Z5343 u96 96)⟩,⟨⟨Z1108,Z6715,Z1108,Z1108⟩,⟨(R u121 Z2535 121),Z7774,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3824,Z5474⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z5627 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6900 u119 119),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2832,Z4679⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5818,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1838,Z7413,Z1838,Z1838⟩,(R u64 (R u62 Z3280 62) 64),Z5212⟩,⟨⟨(R u20 Z973 20),(R Z6348 u119 119),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u124 Z2271 124),Z7593,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3645,Z5383⟩,⟨⟨(R u7 Z1146 7),Z6775,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2586 u54 54) u58 58),Z4099,(R Z5502 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5559,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1270 121),Z6809,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2643,Z4343⟩,⟨⟨(R u76 Z482 76),(R Z5668 u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1577,(R Z6976 u101 101),Z1577,Z1577⟩,(R u121 Z2959 121),Z4960⟩,⟨⟨(R Z779 u12 12),(R Z5859 u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z7498 u111 111),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,Z3415,Z5268⟩,⟨⟨(R u20 Z995 20),(R Z6484 u111 111),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u126 Z2377 126),Z7693,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3729,Z5424⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5592 u96 96) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1336 u122 122),(R Z6842 u101 101),(R Z1336 u122 122),(R Z1336 u122 122)⟩,Z2693,(R Z4447 u96 96)⟩,⟨⟨(R u76 Z584 76),(R Z5731 u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1723,Z7072,Z1723,Z1723⟩,(R u121 Z3058 121),(R (R Z5001 u100 100) u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z6020 u111 111),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2140,Z7527,Z2140,Z2140⟩,Z3515,(R Z5314 u96 96)⟩,⟨⟨Z1079,Z6596,Z1079,Z1079⟩,⟨(R Z2426 u39 39),Z7744,(R Z2426 u39 39),(R Z2426 u39 39)⟩,Z3783,(R (R Z5442 u96 96) u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5613 u96 96),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1389,Z6879,Z1389,Z1389⟩,(R u126 Z2806 126),Z4575⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5778 u127 127),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1787 u39 39),Z7298,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u126 Z3208 126),Z5048⟩,⟨⟨(R Z913 u84 84),Z6248,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2194,(R Z7566 u119 119),Z2194,Z2194⟩,Z3577,(R Z5347 u96 96)⟩,⟨⟨Z1118,Z6721,Z1118,Z1118⟩,⟨(R u121 Z2544 121),(R Z7794 u111 111),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3837,(R Z5480 u127 127)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5633 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1495,(R Z6925 u99 99),Z1495,Z1495⟩,(R Z2850 u39 39),Z4711⟩,⟨⟨Z692,Z5828,Z692,Z692⟩,⟨(R Z1844 u40 40),Z7440,(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z3339,Z5219⟩,⟨⟨(R u20 Z977 20),(R Z6380 u101 101),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u124 (R u76 Z2278 76) 124),Z7601,(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,Z3658,Z5393⟩,⟨⟨(R u20 Z1187 20),Z6785,(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2602,Z4191,(R (R Z5509 u96 96) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5515 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),Z6795,(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,(R Z2611 u122 122),Z4243⟩,⟨⟨Z459,(R Z5639 u96 96),Z459,Z459⟩,⟨(R u126 Z1535 126),(R Z6939 u99 99),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u104 Z2923 104),Z4928⟩,⟨⟨Z702,(R Z5836 u127 127),Z702,Z702⟩,⟨Z1924,Z7457,Z1924,Z1924⟩,Z3372,(R Z5237 u96 96)⟩,⟨⟨(R u20 Z982 20),Z6416,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2295,(R Z7609 u111 111),Z2295,Z2295⟩,Z3677,Z5400⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5571 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1279 121),Z6819,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2666,Z4399⟩,⟨⟨(R u76 (R u75 Z573 75) 76),(R (R Z5686 u100 100) u127 127),(R u76 (R u75 Z573 75) 76),(R u76 (R u75 Z573 75) 76)⟩,⟨Z1611,Z6993,Z1611,Z1611⟩,(R (R u121 Z2964 121) u122 122),(R Z4978 u127 127)⟩,⟨⟨Z811,Z5956,Z811,Z811⟩,⟨(R u57 Z2089 57),Z7508,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3454,Z5279⟩,⟨⟨Z1049,(R Z6512 u101 101),Z1049,Z1049⟩,⟨(R u126 Z2388 126),(R Z7705 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3741,(R Z5430 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5598 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1341,Z6848,Z1341,Z1341⟩,Z2735,(R Z4471 u100 100)⟩,⟨⟨(R u76 Z590 76),(R Z5751 u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1744,Z7096,Z1744,Z1744⟩,(R (R u124 (R Z3119 u122 122) 124) u128 128),(R Z5020 u127 127)⟩,⟨⟨(R u20 Z879 20),Z6052,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7539 u99 99),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3533,(R Z5326 u127 127)⟩,⟨⟨(R Z1099 u54 54),(R (R Z6664 u101 101) u111 111),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u104 Z2495 104),(R (R Z7751 u99 99) u111 111),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3801,(R Z5463 u127 127)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5619 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u20 Z1405 20),Z6891,(R u20 Z1405 20),(R u20 Z1405 20)⟩,(R u126 Z2815 126),Z4635⟩,⟨⟨Z652,Z5798,Z652,Z652⟩,⟨Z1822,Z7330,Z1822,Z1822⟩,(R u64 Z3221 64),(R Z5196 u100 100)⟩,⟨⟨Z943,(R Z6284 u111 111),Z943,Z943⟩,⟨Z2244,(R Z7581 u99 99),Z2244,Z2244⟩,Z3595,(R Z5353 u100 100)⟩,⟨⟨Z1128,Z6733,Z1128,Z1128⟩,⟨Z2556,(R Z7817 u119 119),Z2556,Z2556⟩,Z3866,Z5488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5520 u96 96) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1235,(R Z6800 u101 101),Z1235,Z1235⟩,Z2620,Z4271⟩,⟨⟨(R u76 Z467 76),(R (R Z5646 u96 96) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1546 126),Z6960,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z2947 57),Z4945⟩,⟨⟨(R u7 Z713 7),(R Z5846 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7472 u99 99),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3382,(R Z5241 u96 96)⟩,⟨⟨(R u20 Z986 20),(R Z6448 u119 119),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7633,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3710,(R Z5414 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5583 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6831,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2672,(R Z4429 u96 96)⟩,⟨⟨(R u76 (R u75 Z577 75) 76),(R (R Z5697 u100 100) u127 127),(R u76 (R u75 Z577 75) 76),(R u76 (R u75 Z577 75) 76)⟩,⟨Z1623,(R Z7020 u99 99),Z1623,Z1623⟩,(R u57 Z3031 57),(R Z4984 u96 96)⟩,⟨⟨(R u65 Z840 65),Z5980,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2117 121),(R Z7515 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3469,Z5293⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z6548 u101 101),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u126 Z2394 126),(R Z7716 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3757,(R Z5434 u96 96)⟩⟩,⟨⟨⟨Z247,(R Z5605 u96 96),Z247,Z247⟩,⟨(R Z1365 u11 11),Z6854,(R Z1365 u11 11),(R Z1365 u11 11)⟩,(R (R Z2744 u54 54) u61 61),Z4523⟩,⟨⟨Z606,Z5761,Z606,Z606⟩,⟨Z1757,Z7129,Z1757,Z1757⟩,(R u126 (R u121 Z3155 121) 126),Z5029⟩,⟨⟨Z899,(R Z6100 u119 119),Z899,Z899⟩,⟨Z2180,(R Z7548 u99 99),Z2180,Z2180⟩,Z3564,(R (R Z5340 u96 96) u100 100)⟩,⟨⟨Z1103,(R (R Z6708 u111 111) u119 119),Z1103,Z1103⟩,⟨(R u57 Z2509 57),(R Z7768 u119 119),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3809,Z5468⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5624 u96 96) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u124 (R u76 Z1436 76) 124),Z6897,(R u124 (R u76 Z1436 76) 124),(R u124 (R u76 Z1436 76) 124)⟩,Z2826,Z4659⟩,⟨⟨Z663,(R Z5810 u127 127),Z663,Z663⟩,⟨Z1832,(R Z7379 u99 99),Z1832,Z1832⟩,(R u64 (R u62 Z3268 62) 64),(R Z5207 u127 127)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z6316,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R (R Z2266 u12 12) u60 60),Z7589,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3620,Z5375⟩,⟨⟨(R u7 Z1139 7),Z6746,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2582 u54 54) u58 58),Z4059,Z5494⟩⟩⟩,⟨⟨⟨⟨Z35,Z5544,Z35,Z35⟩,⟨(R u57 Z1248 57),(R Z6805 u119 119),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2635,(R Z4311 u127 127)⟩,⟨⟨(R u76 Z479 76),(R Z5658 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1560,(R Z6968 u111 111),Z1560,Z1560⟩,(R u121 Z2956 121),Z4956⟩,⟨⟨Z758,Z5854,Z758,Z758⟩,⟨(R u104 Z1966 104),Z7493,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3388,(R (R Z5257 u100 100) u127 127)⟩,⟨⟨(R u20 Z990 20),(R Z6468 u99 99),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z2345 u101 101) u111 111),Z7688,(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,Z3716,Z5421⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5589 u96 96) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1316,Z6839,Z1316,Z1316⟩,(R u20 Z2679 20),(R Z4439 u96 96)⟩,⟨⟨(R u76 (R u75 Z581 75) 76),Z5712,(R u76 (R u75 Z581 75) 76),(R u76 (R u75 Z581 75) 76)⟩,⟨(R u65 Z1695 65),Z7059,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u124 (R u121 Z3046 121) 124),(R Z4988 u96 96)⟩,⟨⟨(R u65 Z849 65),Z5996,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2125 121),Z7522,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3501,Z5304⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z6580 u101 101),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2407,Z7739,Z2407,Z2407⟩,Z3778,(R Z5438 u96 96)⟩⟩,⟨⟨⟨Z270,(R Z5610 u96 96),Z270,Z270⟩,⟨(R u75 Z1379 75),Z6861,(R u75 Z1379 75),(R u75 Z1379 75)⟩,(R Z2770 u101 101),Z4543⟩,⟨⟨Z625,Z5770,Z625,Z625⟩,⟨(R Z1762 u100 100),Z7150,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u126 Z3198 126),Z5039⟩,⟨⟨Z910,Z6236,Z910,Z910⟩,⟨(R Z2187 u122 122),(R Z7555 u101 101),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3570,(R Z5344 u96 96)⟩,⟨⟨Z1109,Z6716,Z1109,Z1109⟩,⟨(R u121 Z2538 121),(R Z7778 u99 99),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3830,Z5475⟩⟩,⟨⟨⟨Z387,(R Z5629 u96 96),Z387,Z387⟩,⟨(R (R Z1471 u30 30) u61 61),Z6922,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2836,Z4683⟩,⟨⟨Z679,Z5820,Z679,Z679⟩,⟨(R Z1839 u40 40),Z7414,(R Z1839 u40 40),(R Z1839 u40 40)⟩,Z3319,Z5213⟩,⟨⟨(R u20 Z974 20),Z6352,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u76 Z2272 76),(R Z7594 u111 111),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3647,Z5386⟩,⟨⟨(R u7 Z1148 7),Z6780,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2589,Z4107,Z5503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5561,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1271 121),Z6810,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2648,Z4347⟩,⟨⟨Z491,(R (R Z5671 u100 100) u127 127),Z491,Z491⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6978,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,(R u121 Z2960 121),Z4961⟩,⟨⟨(R Z780 u12 12),(R Z5861 u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u104 Z2070 104),Z7499,(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3441,Z5271⟩,⟨⟨(R u20 Z996 20),(R Z6492 u119 119),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u126 Z2380 126),Z7695,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3733,Z5425⟩⟩,⟨⟨⟨Z141,(R (R Z5593 u96 96) u100 100),Z141,Z141⟩,⟨(R Z1337 u122 122),Z6844,(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R u124 Z2694 124),(R Z4451 u96 96)⟩,⟨⟨(R u76 Z585 76),(R Z5737 u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1724,Z7073,Z1724,Z1724⟩,(R u124 Z3105 124),Z5012⟩,⟨⟨Z864,(R Z6028 u119 119),Z864,Z864⟩,⟨Z2151,Z7529,Z2151,Z2151⟩,Z3519,Z5320⟩,⟨⟨Z1082,(R Z6600 u119 119),Z1082,Z1082⟩,⟨(R Z2427 u39 39),(R Z7745 u111 111),(R Z2427 u39 39),(R Z2427 u39 39)⟩,Z3784,(R Z5447 u100 100)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5614 u96 96),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1394,Z6886,Z1394,Z1394⟩,(R u126 Z2807 126),Z4579⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5782 u127 127),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1788 u39 39),Z7299,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u126 Z3209 126),(R Z5050 u127 127)⟩,⟨⟨(R Z914 u84 84),Z6252,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2210,Z7568,Z2210,Z2210⟩,Z3579,(R Z5348 u96 96)⟩,⟨⟨Z1119,Z6723,Z1119,Z1119⟩,⟨(R u121 Z2547 121),(R Z7796 u119 119),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3840,Z5481⟩⟩,⟨⟨⟨(R u75 (R u65 Z424 65) 75),(R Z5634 u96 96),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1496,(R Z6926 u101 101),Z1496,Z1496⟩,Z2878,(R Z4719 u127 127)⟩,⟨⟨Z693,Z5829,Z693,Z693⟩,⟨Z1876,Z7442,Z1876,Z1876⟩,Z3351,(R Z5221 u127 127)⟩,⟨⟨(R u20 Z978 20),(R Z6400 u119 119),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u124 Z2280 124),(R Z7602 u111 111),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3661,(R Z5396 u127 127)⟩,⟨⟨(R u20 Z1193 20),(R Z6786 u99 99),(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2605,(R Z4203 u96 96),(R Z5511 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5516 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),Z6796,(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,(R Z2612 u122 122),(R Z4251 u127 127)⟩,⟨⟨(R Z461 u12 12),(R Z5640 u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 Z1536 126),(R Z6953 u101 101),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R (R Z2926 u119 119) u128 128),(R Z4936 u127 127)⟩,⟨⟨Z703,Z5838,Z703,Z703⟩,⟨Z1931,(R Z7461 u99 99),Z1931,Z1931⟩,Z3373,(R Z5238 u96 96)⟩,⟨⟨(R u20 Z983 20),(R Z6424 u99 99),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2310,(R Z7614 u99 99),Z2310,Z2310⟩,Z3679,(R Z5402 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5576 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1280 121),Z6825,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2667,Z4411⟩,⟨⟨(R u76 (R u75 Z574 75) 76),(R Z5688 u100 100),(R u76 (R u75 Z574 75) 76),(R u76 (R u75 Z574 75) 76)⟩,⟨Z1612,(R Z6994 u99 99),Z1612,Z1612⟩,Z3018,(R (R Z4979 u96 96) u100 100)⟩,⟨⟨(R u1 Z814 1),Z5968,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2095 57),Z7510,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3455,Z5282⟩,⟨⟨Z1056,(R Z6524 u111 111),Z1056,Z1056⟩,⟨(R u126 Z2390 126),Z7708,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3750,(R (R Z5431 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5599 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1346,(R Z6849 u99 99),Z1346,Z1346⟩,(R (R Z2740 u54 54) u61 61),(R Z4499 u100 100)⟩,⟨⟨(R u76 Z592 76),Z5755,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1746,Z7097,Z1746,Z1746⟩,(R (R u124 (R Z3120 u122 122) 124) u128 128),Z5022⟩,⟨⟨Z882,Z6068,Z882,Z882⟩,⟨Z2164,(R Z7540 u101 101),Z2164,Z2164⟩,Z3534,(R Z5327 u96 96)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z6668 u101 101),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 Z2498 104),(R Z7752 u99 99),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3805,Z5464⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),(R Z5620 u96 96),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u76 Z1423 76),Z6892,(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u126 Z2816 126),Z4639⟩,⟨⟨Z653,Z5799,Z653,Z653⟩,⟨Z1826,Z7354,Z1826,Z1826⟩,Z3231,Z5198⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z6288,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2247,Z7584,Z2247,Z2247⟩,Z3596,(R Z5356 u100 100)⟩,⟨⟨(R u7 Z1132 7),Z6735,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2560,(R (R Z7827 u99 99) u111 111),Z2560,Z2560⟩,Z3868,Z5489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5524 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1239 57),Z6802,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2623,Z4291⟩,⟨⟨(R u76 Z469 76),(R Z5647 u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1553,Z6961,Z1553,Z1553⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4946⟩,⟨⟨(R u7 Z714 7),(R Z5849 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u104 Z1961 104),(R Z7488 u119 119),(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3384,(R Z5242 u96 96)⟩,⟨⟨(R u20 Z987 20),Z6452,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R Z2321 u61 61),Z7639,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3712,(R Z5416 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5585 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1312 u58 58),(R Z6832 u99 99),(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R u20 Z2673 20),(R Z4431 u96 96)⟩,⟨⟨(R u76 (R u75 Z578 75) 76),(R (R Z5701 u100 100) u127 127),(R u76 (R u75 Z578 75) 76),(R u76 (R u75 Z578 75) 76)⟩,⟨(R u1 Z1663 1),(R (R Z7024 u101 101) u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z3032 57),(R Z4985 u96 96)⟩,⟨⟨(R u65 Z843 65),Z5984,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2119 121),(R Z7516 u101 101),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3470,(R Z5297 u127 127)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z6560 u111 111),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2396,Z7733,Z2396,Z2396⟩,Z3763,(R Z5435 u96 96)⟩⟩,⟨⟨⟨Z267,(R (R Z5607 u96 96) u127 127),Z267,Z267⟩,⟨(R Z1367 u11 11),(R Z6856 u99 99),(R Z1367 u11 11),(R Z1367 u11 11)⟩,(R Z2745 u61 61),Z4527⟩,⟨⟨Z609,(R Z5767 u127 127),Z609,Z609⟩,⟨(R Z1759 u100 100),(R Z7130 u99 99),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u126 (R u121 Z3156 121) 126),(R Z5035 u127 127)⟩,⟨⟨Z907,Z6108,Z907,Z907⟩,⟨(R Z2183 u122 122),(R (R Z7549 u99 99) u111 111),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3566,(R Z5341 u96 96)⟩,⟨⟨Z1105,(R Z6712 u119 119),Z1105,Z1105⟩,⟨(R u57 Z2512 57),(R Z7769 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3821,Z5469⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5625 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1461,(R Z6898 u111 111),Z1461,Z1461⟩,Z2827,Z4663⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5813 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1833,Z7400,Z1833,Z1833⟩,(R u64 (R u62 Z3278 62) 64),Z5208⟩,⟨⟨(R u20 Z971 20),(R Z6328 u101 101),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z7590 u99 99),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3642,(R Z5381 u127 127)⟩,⟨⟨(R u7 Z1143 7),Z6764,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2584 u58 58),Z4067,Z5495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5550 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1265 121),Z6807,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2637,(R Z4319 u96 96)⟩,⟨⟨(R u76 Z480 76),(R (R Z5662 u100 100) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1566,Z6969,Z1566,Z1566⟩,(R u121 Z2957 121),Z4957⟩,⟨⟨Z761,(R Z5856 u127 127),Z761,Z761⟩,⟨(R Z1975 u101 101),(R Z7494 u99 99),(R Z1975 u101 101),(R Z1975 u101 101)⟩,Z3390,Z5258⟩,⟨⟨(R u20 Z992 20),(R Z6472 u101 101),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z2346 u101 101),Z7689,(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3718,Z5422⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5590 u96 96) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1328,Z6840,Z1328,Z1328⟩,(R u20 Z2682 20),(R Z4441 u96 96)⟩,⟨⟨(R u76 (R u75 Z582 75) 76),(R Z5716 u127 127),(R u76 (R u75 Z582 75) 76),(R u76 (R u75 Z582 75) 76)⟩,⟨(R (R Z1706 u99 99) u101 101),Z7060,(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,(R u124 (R u121 Z3047 121) 124),(R (R Z4990 u96 96) u127 127)⟩,⟨⟨(R u65 Z851 65),(R Z6004 u99 99),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2131,Z7523,Z2131,Z2131⟩,Z3509,(R Z5306 u127 127)⟩,⟨⟨Z1076,Z6588,Z1076,Z1076⟩,⟨Z2413,(R Z7741 u99 99),Z2413,Z2413⟩,Z3780,(R Z5439 u96 96)⟩⟩,⟨⟨⟨Z290,(R Z5611 u96 96),Z290,Z290⟩,⟨(R u75 Z1384 75),(R Z6865 u99 99),(R u75 Z1384 75),(R u75 Z1384 75)⟩,(R u126 Z2800 126),(R Z4551 u127 127)⟩,⟨⟨Z631,(R Z5773 u127 127),Z631,Z631⟩,⟨(R Z1764 u100 100),(R Z7154 u99 99),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u126 Z3199 126),(R Z5041 u127 127)⟩,⟨⟨(R Z911 u84 84),Z6240,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z2188 u122 122),(R Z7561 u111 111),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3572,(R Z5345 u96 96)⟩,⟨⟨Z1113,Z6718,Z1113,Z1113⟩,⟨(R u121 Z2541 121),(R Z7780 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3833,Z5476⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z5631 u96 96) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6923,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2838,(R Z4691 u127 127)⟩,⟨⟨Z680,(R Z5822 u127 127),Z680,Z680⟩,⟨(R Z1841 u40 40),Z7419,(R Z1841 u40 40),(R Z1841 u40 40)⟩,Z3321,Z5216⟩,⟨⟨(R u20 Z975 20),Z6368,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u124 Z2274 124),Z7595,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3651,(R Z5389 u127 127)⟩,⟨⟨(R u7 Z1149 7),Z6782,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2590,Z4111,(R Z5505 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5562,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1274 121),(R Z6811 u99 99),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2660 u99 99) u119 119),Z4359⟩,⟨⟨(R u76 (R u75 Z522 75) 76),(R Z5676 u100 100),(R u76 (R u75 Z522 75) 76),(R u76 (R u75 Z522 75) 76)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),Z6980,(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127)⟩,(R u121 Z2961 121),(R Z4965 u127 127)⟩,⟨⟨(R Z784 u12 12),(R Z5865 u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),(R Z7500 u119 119),(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,Z3443,Z5272⟩,⟨⟨Z1023,Z6496,Z1023,Z1023⟩,⟨(R u126 Z2382 126),(R Z7696 u119 119),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3737,Z5426⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5594 u96 96) u100 100),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1338 u122 122),(R Z6845 u111 111),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u124 Z2697 124),(R Z4455 u96 96)⟩,⟨⟨(R u76 Z586 76),Z5738,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1726,Z7074,Z1726,Z1726⟩,(R u124 Z3106 124),Z5014⟩,⟨⟨(R u20 Z866 20),Z6032,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7530 u119 119),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3527,Z5321⟩,⟨⟨Z1088,(R (R Z6632 u99 99) u101 101),Z1088,Z1088⟩,⟨Z2454,Z7746,Z2454,Z2454⟩,Z3786,(R (R Z5453 u100 100) u127 127)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5616 u96 96) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1395,Z6887,Z1395,Z1395⟩,(R u126 Z2809 126),(R Z4587 u127 127)⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5787 u127 127),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1791 u39 39),(R Z7300 u99 99),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R (R u126 (R Z3210 u122 122) 126) u128 128),(R Z5055 u127 127)⟩,⟨⟨(R Z916 u84 84),Z6256,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R Z2236 u99 99) u111 111),Z7578,(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,Z3589,(R Z5349 u96 96)⟩,⟨⟨Z1121,Z6727,Z1121,Z1121⟩,⟨(R u121 Z2548 121),(R Z7799 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3841,Z5483⟩⟩,⟨⟨⟨(R u75 (R u65 Z427 65) 75),(R Z5635 u96 96),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1497,Z6936,Z1497,Z1497⟩,(R u64 Z2887 64),(R Z4727 u127 127)⟩,⟨⟨Z699,(R Z5831 u127 127),Z699,Z699⟩,⟨Z1879,Z7445,Z1879,Z1879⟩,Z3353,(R Z5222 u96 96)⟩,⟨⟨(R u20 Z979 20),Z6404,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u76 Z2281 76),Z7603,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3663,Z5397⟩,⟨⟨(R u20 Z1195 20),Z6789,(R u20 Z1195 20),(R u20 Z1195 20)⟩,(R Z2607 u122 122),Z4211,(R Z5512 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18995 ok18995)
