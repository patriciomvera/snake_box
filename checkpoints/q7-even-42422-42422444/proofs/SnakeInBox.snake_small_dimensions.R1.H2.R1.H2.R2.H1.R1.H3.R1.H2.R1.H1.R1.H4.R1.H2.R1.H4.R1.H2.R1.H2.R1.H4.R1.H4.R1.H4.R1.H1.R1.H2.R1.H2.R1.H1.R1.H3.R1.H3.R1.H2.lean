import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s15723 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6863008549512073887796) (lf 155653) (lf 155653)) (node (lf 1417373) (lf 81368826675212) (lf 1417373) (lf 1417373)) (lf 62129856929895) (lf 131955086458956)) (node (node (lf 18143619768329) (lf 8265096208204882935862) (lf 18143619768329) (lf 18143619768329)) (node (lf 5167996941) (lf 7969714097152671875092) (lf 5167996941) (lf 5167996941)) (lf 3293449) (lf 7527082313574408159256)) (node (node (lf 55528894341157) (lf 1026932873280389196) (lf 55528894341157) (lf 55528894341157)) (node (lf 66526426882121) (lf 792721498568998944) (lf 66526426882121) (lf 66526426882121)) (lf 3211615) (lf 8486457122796149047324)) (node (node (lf 4228259887) (lf 7010429355525432049672) (lf 4228259887) (lf 4228259887)) (node (lf 128658297356515) (lf 7969849220534656024624) (lf 128658297356515) (lf 128658297356515)) (lf 117659019165736) (lf 8855491090059883266088))) (node (node (node (lf 1245321) (lf 954862082686779444) (lf 1245321) (lf 1245321)) (node (lf 5033746499) (lf 891800691847462924) (lf 5033746499) (lf 5033746499)) (lf 16175186096) (lf 128657491050586)) (node (node (lf 88520954912905) (lf 8412670162993851039802) (lf 88520954912905) (lf 88520954912905)) (node (lf 131956429430988) (lf 8191075027137100775446) (lf 131956429430988) (lf 131956429430988)) (lf 3293463) (lf 954846689523990552)) (node (node (lf 1384489) (lf 8855491114249139077204) (lf 1384489) (lf 1384489)) (node (lf 123709622493337) (lf 972865487422292000) (lf 123709622493337) (lf 123709622493337)) (lf 3375481) (lf 774711502937882664)) (node (node (lf 131953275011240) (lf 891787497707880456) (lf 131953275011240) (lf 131953275011240)) (node (lf 131407143526567) (lf 7969885257028256448574) (lf 131407143526567) (lf 131407143526567)) (lf 126455380754476) (lf 8633895976193365557292))) (node (node (node (lf 1812111379) (lf 8412670159695316156468) (lf 1812111379) (lf 1812111379)) (node (lf 1884359) (lf 96764002959372) (lf 1884359) (lf 1884359)) (lf 8523800679) (lf 139653412798566)) (node (node (lf 18143888187405) (lf 1080980466318344264) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531272257522401300) (lf 7969930271034297679894) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195179) (lf 981868289704280088)) (node (node (lf 3288670217) (lf 8486511200076538052698) (lf 3288670217) (lf 3288670217)) (node (lf 69825498701911) (lf 8781623046772594769956) (lf 69825498701911) (lf 69825498701911)) (lf 810731499300257799) (lf 7896026211044618059816)) (node (node (lf 4228309015) (lf 747672311913824264) (lf 4228309015) (lf 4228309015)) (node (lf 62129454243881) (lf 7969930296323065118788) (lf 62129454243881) (lf 62129454243881)) (lf 131953475846196) (lf 7822338316140471222316))) (node (node (node (lf 116560313417877) (lf 8855464075059188760628) (lf 116560313417877) (lf 116560313417877)) (node (lf 44535120437257) (lf 675621314945531924) (lf 44535120437257) (lf 44535120437257)) (lf 1720444884563640382) (lf 6641584554839210524696)) (node (node (lf 2214846493) (lf 125352379449416) (lf 2214846493) (lf 2214846493)) (node (lf 119311441649815) (lf 96764002959386) (lf 119311441649815) (lf 119311441649815)) (lf 3227975) (lf 8412490002516081475612)) (node (node (lf 58827831894059) (lf 1053967665184194660) (lf 58827831894059) (lf 58827831894059)) (node (lf 1585320401457315872) (lf 96764002959402) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 94568469331996) (lf 8633995053186144632872)) (node (node (lf 434201) (lf 7674728314962298044424) (lf 434201) (lf 434201)) (node (lf 61030076604459) (lf 8781623070961850581072) (lf 61030076604459) (lf 61030076604459)) (lf 12483231802) (lf 8855419034664868462636)))) (node (node (node (node (lf 9518817198302440767492) (lf 7896026217641687826484) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8523341879) (lf 87963077918732) (lf 8523341879) (lf 8523341879)) (lf 110620845065368920025317422) (lf 123159530176596)) (node (node (lf 18143619751945) (lf 1008906380142968886) (lf 18143619751945) (lf 18143619751945)) (node (lf 1704141) (lf 747678908983590932) (lf 1704141) (lf 1704141)) (lf 3260685) (lf 8486313005409049673752)) (node (node (lf 98967590600869) (lf 1053954471044661324) (lf 98967590600869) (lf 98967590600869)) (node (lf 66526963769429) (lf 792721502327144480) (lf 66526963769429) (lf 66526963769429)) (lf 3408225) (lf 9371954881531346681884)) (node (node (lf 7449468971) (lf 7969660047360073564168) (lf 7449468971) (lf 7449468971)) (node (lf 15369781444) (lf 7674737344151785357360) (lf 15369781444) (lf 15369781444)) (lf 126455112319016) (lf 1144006672785539112))) (node (node (node (lf 42334217805837) (lf 1026919677798449204) (lf 42334217805837) (lf 42334217805837)) (node (lf 55530505183301) (lf 855774093314916364) (lf 55530505183301) (lf 55530505183301)) (lf 679987) (lf 125359358771296)) (node (node (lf 720660063086346376) (lf 8634103149472806371386) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16107962577) (lf 972859988790034454) (lf 16107962577) (lf 16107962577)) (lf 3277083) (lf 7822338305145354944536)) (node (node (lf 57727112241189) (lf 8486484176279750525014) (lf 57727112241189) (lf 57727112241189)) (node (lf 123159866687640) (lf 747687705076613156) (lf 123159866687640) (lf 123159866687640)) (lf 3506553) (lf 810740296735686696)) (node (node (lf 3959840803) (lf 7231844327605877866504) (lf 3959840803) (lf 3959840803)) (node (lf 131407143297191) (lf 7969930293024530235454) (lf 131407143297191) (lf 131407143297191)) (lf 100067638165556) (lf 8412553061706957799468))) (node (node (node (lf 29139004497941) (lf 8265105214304626065460) (lf 29139004497941) (lf 29139004497941)) (node (lf 44535120453701) (lf 104460584468492) (lf 44535120453701) (lf 44535120453701)) (lf 7986798647) (lf 17046683768)) (node (node (lf 10805813397) (lf 1053959967663112264) (lf 10805813397) (lf 10805813397)) (node (lf 118761551708356) (lf 747685501624123418) (lf 118761551708356) (lf 118761551708356)) (lf 3211569) (lf 1008889887468552216)) (node (node (lf 97318121824421) (lf 1053962167626055770) (lf 97318121824421) (lf 97318121824421)) (node (lf 105784551419033653416149022) (lf 7969786164642314584102) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 10201137176) (lf 819747499211669544)) (node (node (lf 105015642742935) (lf 7010555456314998652936) (lf 105015642742935) (lf 105015642742935)) (node (lf 62129454227529) (lf 108858631077958) (lf 62129454227529) (lf 62129454227529)) (lf 102266795671606) (lf 8855355984270085161004))) (node (node (node (lf 84023517438318590189256710) (lf 1053941276905127988) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 57730333810761) (lf 855765297221812244) (lf 57730333810761) (lf 57730333810761)) (lf 140204243271902) (lf 8633832914803465977880)) (node (node (lf 6509830173) (lf 128650914381896) (lf 6509830173) (lf 6509830173)) (node (lf 9076798002144061571270) (lf 972881979022753818) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293515) (lf 6715425576528734748700)) (node (node (lf 10994736881380318609451) (lf 1080992561483350122) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 123710025113761) (lf 104460584468522) (lf 123710025113761) (lf 123710025113761)) (lf 117658213859356) (lf 8634031081983163662376)) (node (node (lf 991257) (lf 7969885227341442498568) (lf 991257) (lf 991257)) (node (lf 1925346) (lf 1071975465952804952) (lf 1925346) (lf 1925346)) (lf 14362001480) (lf 1008900882584829996)))) (node (node (node (node (lf 73735) (lf 8633895980591412068404) (lf 73735) (lf 73735)) (node (lf 12819316918) (lf 107756703137804) (lf 12819316918) (lf 12819316918)) (lf 140203773485287) (lf 123159664394326)) (node (node (lf 5972959257) (lf 1026920778652483638) (lf 5972959257) (lf 5972959257)) (node (lf 7449731147) (lf 855765300040679444) (lf 7449731147) (lf 7449731147)) (lf 3244303) (lf 6863008534118911098904)) (node (node (lf 88858040197222780681601030) (lf 963886876543598676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 66526426865689) (lf 855771897110446112) (lf 66526426865689) (lf 66526426865689)) (lf 3391845) (lf 1035913684256079900)) (node (node (lf 1450033) (lf 7231799291609604079624) (lf 1450033) (lf 1450033)) (node (lf 1892455) (lf 8191327243009885143088) (lf 1892455) (lf 1892455)) (lf 98967589650476) (lf 8486313016404165951532))) (node (node (node (lf 9887797121271134814221) (lf 7896125296833490157620) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 14228750533) (lf 972868784883023884) (lf 14228750533) (lf 14228750533)) (lf 2023603) (lf 126459138850916)) (node (node (lf 972865490711117960) (lf 1026932871938015304) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 6107619411) (lf 7231979443291280621590) (lf 6107619411) (lf 6107619411)) (lf 3490077) (lf 8265096191712208519192)) (node (node (lf 2751782921) (lf 1008923972329013334) (lf 2751782921) (lf 2751782921)) (node (lf 1558297154224275482) (lf 7010555471708161441828) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3359103) (lf 8264952085320225423400)) (node (node (lf 1482805) (lf 8191075019440519381000) (lf 1482805) (lf 1482805)) (node (lf 1071983720075411622) (lf 8781623061066245931070) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 116560312827956) (lf 918828887084433452))) (node (node (node (lf 46732801187861) (lf 9371909858729212428340) (lf 46732801187861) (lf 46732801187861)) (node (lf 48933703852103) (lf 999917870841004044) (lf 48933703852103) (lf 48933703852103)) (lf 17114783927) (lf 702645109585575960)) (node (node (lf 6375612447) (lf 1008926169741606984) (lf 6375612447) (lf 6375612447)) (node (lf 1761367) (lf 891800691847462938) (lf 1761367) (lf 1761367)) (lf 3440955) (lf 1026904285978066968)) (node (node (lf 96768366002340) (lf 8855464099248444571744) (lf 96768366002340) (lf 96768366002340)) (node (lf 140202699612375) (lf 7305766428382346068006) (lf 140202699612375) (lf 140202699612375)) (lf 119856968712216) (lf 954855485617012776)) (node (node (lf 1107986125593821334) (lf 7969786148149640167432) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 57731139051561) (lf 972886378143219782) (lf 57731139051561) (lf 57731139051561)) (lf 139650191573046) (lf 8412670155297269645356))) (node (node (node (lf 12215058583) (lf 837769594302578742) (lf 12215058583) (lf 12215058583)) (node (lf 99135754527527676485877828) (lf 972858889278275604) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 3187075) (lf 7822194189957278826520)) (node (node (lf 10805805208) (lf 8634031101774372962380) (lf 10805805208) (lf 10805805208)) (node (lf 9076798002144061472918) (lf 118753161986074) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3424597) (lf 8412526031313100505116)) (node (node (lf 26941055131661) (lf 747672307484426248) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709957996704) (lf 108858631045162) (lf 123709957996704) (lf 123709957996704)) (lf 128653330300956) (lf 981877085797302312)) (node (node (lf 1414164371814629402) (lf 936823496263729160) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 876589) (lf 15435874376) (lf 1026915281094344748)))) (node (node (node (node (lf 1122313) (lf 8412553066105004310580) (lf 1122313) (lf 1122313)) (node (lf 516145) (lf 747685501624123404) (lf 516145) (lf 516145)) (lf 139654017663206) (lf 139652339056726)) (node (node (lf 119307280507029) (lf 1080963974181027894) (lf 119307280507029) (lf 119307280507029)) (node (lf 53331750395977) (lf 972859988789903382) (lf 53331750395977) (lf 53331750395977)) (lf 3162391) (lf 9371765728147973521432)) (node (node (lf 127005875314855) (lf 8486529211176512684116) (lf 127005875314855) (lf 127005875314855)) (node (lf 66526426767385) (lf 7969885240535582031904) (lf 66526426767385) (lf 66526426767385)) (lf 3482023) (lf 7822194198753371848744)) (node (node (lf 132503030833321) (lf 8191029983444245594120) (lf 132503030833321) (lf 132503030833321)) (node (lf 61029808136231) (lf 7969876249829001691198) (lf 61029808136231) (lf 61029808136231)) (lf 112161729380396) (lf 6863008545114027376684))) (node (node (node (lf 3288473613) (lf 918833288083767348) (lf 3288473613) (lf 3288473613)) (node (lf 56630687899719) (lf 118753161723916) (lf 56630687899719) (lf 56630687899719)) (lf 135255098540210) (lf 139653278580836)) (node (node (lf 1286173) (lf 963886874261880904) (lf 1286173) (lf 1286173)) (node (lf 119861130461395) (lf 855766399552307222) (lf 119861130461395) (lf 119861130461395)) (lf 3211559) (lf 8043744270026546003992)) (node (node (lf 26940786647049) (lf 9371981935014948159574) (lf 26940786647049) (lf 26940786647049)) (node (lf 14899962066) (lf 7969849213937586257956) (lf 14899962066) (lf 14899962066)) (lf 3539327) (lf 9371756729744811786280)) (node (node (lf 12148056213) (lf 7969732104954111623176) (lf 12148056213) (lf 12148056213)) (node (lf 66527500755045) (lf 7674737355146901635140) (lf 66527500755045) (lf 66527500755045)) (lf 123157382692916) (lf 1026915279751938092))) (node (node (node (lf 117110136348821) (lf 9371927873127721943092) (lf 117110136348821) (lf 117110136348821)) (node (lf 48933166964745) (lf 7010438369321756573716) (lf 48933166964745) (lf 48933166964745)) (lf 1693419988264484952) (lf 8633778871607937433624)) (node (node (lf 4228112407) (lf 123153356161096) (lf 4228112407) (lf 4228112407)) (node (lf 119311441748167) (lf 87967909806106) (lf 119311441748167) (lf 119311441748167)) (lf 3350935) (lf 8264898035527627112476)) (node (node (lf 96768365985928) (lf 8634112179761805312100) (lf 96768365985928) (lf 96768365985928)) (node (lf 139653010940118) (lf 972868785957175334) (lf 139653010940118) (lf 139653010940118)) (lf 128653061865496) (lf 1080956277062434856)) (node (node (lf 450585) (lf 855758700957646856) (lf 450585) (lf 450585)) (node (lf 66527500509225) (lf 999917870841004106) (lf 66527500509225) (lf 66527500509225)) (lf 123157785346106) (lf 8412679162496524402732))) (node (node (node (lf 1253401) (lf 100063611781174) (lf 1253401) (lf 1253401)) (node (lf 12175256455500821782594) (lf 7010483405318030360596) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 3318163) (lf 774702706844860440)) (node (node (lf 15033704600) (lf 1008918474770874444) (lf 15033704600) (lf 15033704600)) (node (lf 48934106603593) (lf 122052770775066) (lf 48934106603593) (lf 48934106603593)) (lf 3490135) (lf 837755300651417628)) (node (node (lf 11879686309) (lf 666607513386516488) (lf 11879686309) (lf 11879686309)) (node (lf 7181492323) (lf 999917870841004074) (lf 7181492323) (lf 7181492323)) (lf 98967321215016) (lf 8855464068462118993960)) (node (node (lf 1532077) (lf 747678904554258444) (lf 1532077) (lf 1532077)) (lf 827469) (lf 17046683720) (lf 1053936878858616876))))) (node (node (node (node (node (lf 286725) (lf 819754093060210740) (lf 286725) (lf 286725)) (node (lf 1564735) (lf 972858889278226444) (lf 1564735) (lf 1564735)) (lf 69826572574827) (lf 13691191372)) (node (node (lf 2214797335) (lf 954863184614424630) (lf 2214797335) (lf 2214797335)) (node (lf 5167947789) (lf 8191075026037589147668) (lf 5167947789) (lf 5167947789)) (lf 3178765) (lf 7822230218754297856024)) (node (node (lf 88253503491431971867082756) (lf 9371972922318135263308) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48934106505241) (lf 972865486348173344) (lf 48934106505241) (lf 48934106505241)) (lf 3277151) (lf 954848890963263516)) (node (node (lf 7449485359) (lf 7231790284410349322248) (lf 7449485359) (lf 7449485359)) (node (lf 1876069) (lf 855780693203468336) (lf 1876069) (lf 1876069)) (lf 119858042454056) (lf 1053934679835361320))) (node (node (node (lf 1376393) (lf 963869282075738164) (lf 1376393) (lf 1376393)) (node (lf 1613893) (lf 87965896540172) (lf 1613893) (lf 1613893)) (lf 16174940336) (lf 131956025983066)) (node (node (lf 119307817394325) (lf 954865383637680186) (lf 119307817394325) (lf 119307817394325)) (node (lf 15034097868) (lf 720658410730946582) (lf 15034097868) (lf 15034097868)) (lf 3326231) (lf 963853888912949272)) (node (node (lf 26940786663461) (lf 1053958869091172436) (lf 26940786663461) (lf 26940786663461)) (node (lf 123159866687700) (lf 8781623044573571514400) (lf 123159866687700) (lf 123159866687700)) (lf 3408249) (lf 9371720700947792756776)) (node (node (lf 3691421747) (lf 6125039683181291503624) (lf 3691421747) (lf 3691421747)) (node (lf 127008828350631) (lf 891817186803892286) (lf 127008828350631) (lf 127008828350631)) (lf 128654404042796) (lf 8855256905078282829868))) (node (node (node (lf 1812127763) (lf 8486457135990288580660) (lf 1812127763) (lf 1812127763)) (node (lf 15436792007) (lf 1071953475719790604) (lf 15436792007) (lf 15436792007)) (lf 8523800663) (lf 131957099724906)) (node (node (lf 1279039888305635348) (lf 116556286296136) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 119311307530437) (lf 8191327228716233981974) (lf 119311307530437) (lf 119311307530437)) (lf 3244331) (lf 9371927857734559154200)) (node (node (lf 7046832169) (lf 1008926171352268890) (lf 7046832169) (lf 7046832169)) (node (lf 69825364451415) (lf 855775192826593318) (lf 69825364451415) (lf 69825364451415)) (lf 98966247473176) (lf 8043600163634562908200)) (node (node (lf 3691307031) (lf 792708304429465608) (lf 3691307031) (lf 3691307031)) (node (lf 66527500755017) (lf 936856481612562500) (lf 66527500755017) (lf 66527500755017)) (lf 98964099989511) (lf 8043699245025388494892))) (node (node (node (lf 954862087519273109) (lf 9371972909123995729972) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 57730333745221) (lf 720657306387431444) (lf 57730333745221) (lf 57730333745221)) (lf 1720444884563509310) (lf 6715371531134182948888)) (node (node (lf 2214830105) (lf 1080990361923141704) (lf 2214830105) (lf 2214830105)) (node (lf 135804250415255) (lf 1071953475719790618) (lf 135804250415255) (lf 135804250415255)) (lf 3342663) (lf 8633850931400998748188)) (node (node (lf 58827831861283) (lf 9371999957110039068772) (lf 58827831861283) (lf 58827831861283)) (node (lf 1585320401054597152) (lf 1071953475719790634) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 98966515908636) (lf 8855355982071061905448)) (node (node (lf 991285) (lf 7969876220142187741192) (lf 991285) (lf 991285)) (node (lf 15973834978) (lf 1071971067906293840) (lf 15973834978) (lf 15973834978)) (lf 139650460008506) (lf 8412724198492798189612)))) (node (node (node (node (lf 872488965) (lf 8043600170231632674868) (lf 872488965) (lf 872488965)) (node (lf 69823216705591) (lf 91262015455244) (lf 69823216705591) (lf 69823216705591)) (lf 132507192090855) (lf 126458065109076)) (node (node (lf 2214797333) (lf 8486529194683838267446) (lf 2214797333) (lf 2214797333)) (node (lf 1679556) (lf 792714905257377812) (lf 1679556) (lf 1679556)) (lf 3293453) (lf 8855247886883911794712)) (node (node (lf 125355869667493) (lf 8265105231896812109908) (lf 125355869667493) (lf 125355869667493)) (node (lf 53332287332377) (lf 8781442900588476366880) (lf 53332287332377) (lf 53332287332377)) (lf 3490145) (lf 8634103132980131954716)) (node (node (lf 4228243495) (lf 666607518621007880) (lf 4228243495) (lf 4228243495)) (node (lf 15369781412) (lf 8781541988576371720240) (lf 15369781412) (lf 15369781412)) (lf 128654135607336) (lf 6715425585324827770924))) (node (node (node (lf 9887652997286160605188) (lf 1080962874132201524) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 55531042054213) (lf 972867685371379724) (lf 55531042054213) (lf 55531042054213)) (lf 1666396739890462770) (lf 126458870415456)) (node (node (lf 972865490711134356) (lf 8855464078357723643962) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1728595) (lf 7969786155846221561878) (lf 1728595) (lf 1728595)) (lf 3293467) (lf 8412634115505134338072)) (node (node (lf 3288670247) (lf 981902374564741206) (lf 3288670247) (lf 3288670247)) (node (lf 123159866671256) (lf 855774093314965540) (lf 123159866671256) (lf 123159866671256)) (lf 3187075) (lf 7527082322370501181480)) (node (node (lf 12282405043) (lf 7305631303900850290696) (lf 12282405043) (lf 12282405043)) (node (lf 135805189808295) (lf 936853183077679166) (lf 135805189808295) (lf 135805189808295)) (lf 102266661453876) (lf 8633913990591875072044))) (node (node (node (lf 46731190542357) (lf 8412679166894570913844) (lf 46731190542357) (lf 46731190542357)) (node (lf 48933166964805) (lf 114354578604044) (lf 48933166964805) (lf 48933166964805)) (lf 7986667575) (lf 6198808653873847435288)) (node (node (lf 10738704532) (lf 1080981565829988424) (lf 10738704532) (lf 10738704532)) (node (lf 118761551708308) (lf 87963749056538) (lf 118761551708308) (lf 118761551708308)) (lf 3522869) (lf 9371954879332323426328)) (node (node (lf 92919941079177) (lf 1080983765390327898) (lf 92919941079177) (lf 92919941079177)) (node (lf 105785658228184424395685918) (lf 792724800862027814) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 112160387203096) (lf 9371765736944066543656)) (node (node (lf 855784546461073558) (lf 7231916385199915925512) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 62129454227497) (lf 7969930297422576746566) (lf 62129454227497) (lf 62129454227497)) (lf 125356540198966) (lf 918828890037256236))) (node (node (node (lf 84023517546408279848181766) (lf 1080962874669400116) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 48933703852041) (lf 882786895388688404) (lf 48933703852041) (lf 48933703852041)) (lf 140204243271870) (lf 756688308335345688)) (node (node (lf 6509830169) (lf 131949449314376) (lf 6509830169) (lf 6509830169)) (node (lf 8191327264458147414166) (lf 999903577189629978) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3342667) (lf 810733699665920028)) (node (node (lf 10994736881380318601250) (lf 666607512983797768) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 123709622460577) (lf 1071961172301299754) (lf 123709622460577) (lf 123709622460577)) (lf 119857237147676) (lf 954855488033030184)) (node (node (lf 8120508441) (lf 891787499989942280) (lf 8120508441) (lf 8120508441)) (lf 925803) (lf 14630469704) (lf 8486529189186280128556)))) (node (node (node (node (lf 188423) (lf 8855256909476329340980) (lf 188423) (lf 188423)) (node (lf 139650796044470) (lf 108856348983308) (lf 139650796044470) (lf 139650796044470)) (lf 131957436268774) (lf 125358687682646)) (node (node (lf 5972893705) (lf 9371972910223507357750) (lf 5972893705) (lf 5972893705)) (node (lf 6375989319) (lf 8191327227616722354196) (lf 6375989319) (lf 6375989319)) (lf 3260687) (lf 7822239225953552613400)) (node (node (lf 88859811084653856798556166) (lf 981901275053113428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 66526963769417) (lf 7305793446681575456800) (lf 66526963769417) (lf 66526963769417)) (lf 3457383) (lf 6641602578033813061672)) (node (node (lf 3288703017) (lf 7305586267904576503816) (lf 3288703017) (lf 3288703017)) (node (lf 61029942616135) (lf 972874283515314224) (lf 61029942616135) (lf 61029942616135)) (lf 100067101294636) (lf 8633886968994110799916))) (node (node (node (lf 9961593105864873607174) (lf 8412634130898297126964) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15302492357) (lf 91266444738572) (lf 15302492357) (lf 15302492357)) (lf 1859795) (lf 128658162139236)) (node (node (lf 50031738724379) (lf 1035940071326974024) (lf 50031738724379) (lf 50031738724379)) (node (lf 14430150867) (lf 7305766419586253045782) (lf 14430150867) (lf 14430150867)) (lf 3522845) (lf 8412670144302153367576)) (node (node (lf 7046766631) (lf 8486529212276024311894) (lf 7046766631) (lf 7046766631)) (node (lf 1558295504352788506) (lf 7969786163542802956324) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3383707) (lf 8486313014205142695976)) (node (node (lf 3557072917) (lf 720650714149552136) (lf 3557072917) (lf 3557072917)) (node (lf 1108012517094375590) (lf 999903577860980798) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 117659824472116) (lf 954857684640268332))) (node (node (node (lf 83417800140907063963435012) (lf 8265123228703135580212) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 57729796874311) (lf 118754235842572) (lf 57729796874311) (lf 57729796874311)) (lf 16577781975) (lf 7822122132363240767512)) (node (node (lf 2080595991) (lf 119854821228616) (lf 2080595991) (lf 2080595991)) (node (lf 52232641372183) (lf 87965896540186) (lf 52232641372183) (lf 52232641372183)) (lf 3506491) (lf 8855491081263790243864)) (node (node (lf 792726454291169416) (lf 1026943868396666976) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 123160269373654) (lf 855775195645329446) (lf 123160269373654) (lf 123160269373654)) (lf 123155503644696) (lf 963862685005971496)) (node (node (lf 1107989974220062870) (lf 792708308187611144) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66528037642313) (lf 1071965570348154950) (lf 66528037642313) (lf 66528037642313)) (lf 12482838586) (lf 8634031084182186917932))) (node (node (node (lf 14362542231) (lf 954863182198407222) (lf 14362542231) (lf 14362542231)) (node (lf 99135754527527676485861384) (lf 81370839990292) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 3195139) (lf 7895981166252251250712)) (node (node (lf 123156108116120) (lf 954875279242330188) (lf 123156108116120) (lf 123156108116120)) (node (lf 9076798001593970114710) (lf 972891874627551258) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490133) (lf 8486313007608072929308)) (node (node (lf 24741897609229) (lf 792708304429219848) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709555343520) (lf 1071965570347876394) (lf 123709555343520) (lf 123709555343520)) (lf 131951865233436) (lf 8855446054063609479208)) (node (node (lf 1414164371814563866) (lf 8191327221019652587528) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 925797) (lf 15704342600) (lf 9371972904725949218860)))) (node (node (node (node (lf 79790579942186610048679940) (lf 8486340042399976734772) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 516129) (lf 87963749056524) (lf 516129) (lf 516129)) (lf 1974385) (lf 123159932829786)) (node (node (lf 88520954929289) (lf 1144014369366933558) (lf 88520954929289) (lf 88520954929289)) (node (lf 62127843418185) (lf 999881586956779542) (lf 62127843418185) (lf 62127843418185)) (lf 3211543) (lf 7822257240352062128152)) (node (node (lf 12215189671) (lf 8634103163766457532500) (lf 12215189671) (lf 12215189671)) (node (lf 123709622509781) (lf 936836688792600608) (lf 123709622509781) (lf 123709622509781)) (lf 3359091) (lf 8412490009113151242280)) (node (node (lf 11879678120) (lf 675614717875765256) (lf 11879678120) (lf 11879678120)) (node (lf 108203214782563847118798918) (lf 882809987549134910) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 117659287601196) (lf 819749695013699628))) (node (node (node (lf 2214731785) (lf 7896161325630509187124) (lf 2214731785) (lf 2214731785)) (node (lf 98530627489893313900199942) (lf 6979665932) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8523817079) (lf 128658296356966)) (node (node (lf 18143888236565) (lf 1008922871206674504) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531272257522516036) (lf 7305793441184017317910) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3227943) (lf 8265105198911463276568)) (node (node (lf 57727649128485) (lf 1053959968602800214) (lf 57727649128485) (lf 57727649128485)) (node (lf 1826911) (lf 8191246171619522560036) (lf 1826911) (lf 1826911)) (lf 983047) (lf 6863008542915004121128)) (node (node (lf 99517749035156) (lf 738665112659066888) (lf 99517749035156) (lf 99517749035156)) (node (lf 57731273498697) (lf 7969885260326791331908) (lf 57731273498697) (lf 57731273498697)) (lf 125356405981236) (lf 1053936877918814252))) (node (node (node (lf 98966516727957) (lf 8412724202890844700724) (lf 98966516727957) (lf 98966516727957)) (node (lf 57729259986953) (lf 7231799298206673846292) (lf 57729259986953) (lf 57729259986953)) (lf 2089087) (lf 8855139800492854706200)) (node (node (lf 6375596055) (lf 1144037459110920264) (lf 6375596055) (lf 6375596055)) (node (lf 119311441748119) (lf 972868784883023898) (lf 119311441748119) (lf 119311441748119)) (lf 3408193) (lf 8633832917002489233436)) (node (node (lf 58827026571307) (lf 8855473108646722584676) (lf 58827026571307) (lf 58827026571307)) (node (lf 139652943790294) (lf 999890383721447462) (lf 139652943790294) (lf 139652943790294)) (lf 10201530392) (lf 92367030386728)) (node (node (lf 991287) (lf 7969849198544423469064) (lf 991287) (lf 991287)) (node (lf 1925227) (lf 118754235842634) (lf 1925227) (lf 1925227)) (lf 125356808634426) (lf 8634040091381441675308))) (node (node (node (lf 18143619768341) (lf 7822338321638029361206) (lf 18143619768341) (lf 18143619768341)) (node (lf 12175328513094859710530) (lf 7231844334202947633172) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 3514795) (lf 6715425574329711493144)) (node (node (lf 2885984291) (lf 8486529206778466173004) (lf 2885984291) (lf 2885984291)) (node (lf 66526426882133) (lf 6494001599448057430048) (lf 66526426882133) (lf 66526426882133)) (lf 3359067) (lf 1008892084880998428)) (node (node (lf 11812577444) (lf 5903624711100845686792) (lf 11812577444) (lf 11812577444)) (node (lf 15504023779) (lf 118754235842602) (lf 15504023779) (lf 15504023779)) (lf 102265856147496) (lf 1026913082071089192)) (node (node (lf 1532061) (lf 81366679191564) (lf 1532061) (lf 1532061)) (lf 827437) (lf 119860458373196) (lf 9371999926323713490988))))) (node (node (node (node (node (lf 548869) (lf 7527091336166825705524) (lf 548869) (lf 548869)) (node (lf 4228341815) (lf 81370839941132) (lf 4228341815) (lf 4228341815)) (lf 69826438324327) (lf 117661971955796)) (node (node (lf 1677910025) (lf 963870383869182006) (lf 1677910025) (lf 1677910025)) (node (lf 13960323268) (lf 720657311219318804) (lf 13960323268) (lf 13960323268)) (lf 3195149) (lf 8043591147639215128600)) (node (node (lf 125905692598437) (lf 1035940072535146572) (lf 125905692598437) (lf 125905692598437)) (node (lf 66526426882073) (lf 792721500313878560) (lf 66526426882073) (lf 66526426882073)) (lf 3318163) (lf 8412724189696705167388)) (node (node (lf 3154468903) (lf 7305577260705321746440) (lf 3154468903) (lf 3154468903)) (node (lf 13134550210374361710628) (lf 7305793455477668479024) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 123156577386536) (lf 9371999924124690235432))) (node (node (node (lf 11275534473) (lf 981883680853655604) (lf 11275534473) (lf 11275534473)) (node (lf 46734143692867) (lf 972865486348091404) (lf 46734143692867) (lf 46734143692867)) (lf 974931) (lf 14630715482)) (node (node (lf 119307280490633) (lf 981886981401952314) (lf 119307280490633) (lf 119307280490633)) (node (lf 16107839692) (lf 747680008495218710) (lf 16107839692) (lf 16107839692)) (lf 3195163) (lf 1008889885857742872)) (node (node (lf 2751782949) (lf 1080980466855444564) (lf 2751782949) (lf 2751782949)) (node (lf 1008925627905638552) (lf 6494001601647080685604) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3449251) (lf 6715425583125804515368)) (node (node (lf 3959857203) (lf 6493974564656153624584) (lf 3959857203) (lf 3959857203)) (node (lf 135805726941383) (lf 972881979022852158) (lf 135805726941383) (lf 135805726941383)) (lf 131952938975276) (lf 819749698234925100))) (node (node (node (lf 1220629) (lf 954862085102796852) (lf 1220629) (lf 1220629)) (node (lf 15436792007) (lf 882809985133166604) (lf 15436792007) (lf 15436792007)) (lf 8523800631) (lf 15704457322)) (node (node (lf 1279039888305635340) (lf 981902372551442504) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 117112149942421) (lf 972859989864153110) (lf 117112149942421) (lf 117112149942421)) (lf 3309867) (lf 8412724187497681911832)) (node (node (lf 57727649128457) (lf 8855464095949909688410) (lf 57727649128457) (lf 57727649128457)) (node (lf 69825364451407) (lf 891803990382428198) (lf 69825364451407) (lf 69825364451407)) (lf 100065759117336) (lf 8264961092519480180776)) (node (node (lf 34638307581975) (lf 855758700152176648) (lf 34638307581975) (lf 34638307581975)) (node (lf 66527500754985) (lf 972885278631592004) (lf 66527500754985) (lf 66527500754985)) (lf 12080578612) (lf 8412634126500250615852))) (node (node (node (lf 1237015) (lf 8634112153373526245428) (lf 1237015) (lf 1237015)) (node (lf 48933166948361) (lf 747678904554307604) (lf 48933166948361) (lf 48933166948361)) (lf 140204310388927) (lf 756688305114120216)) (node (node (lf 53328528777241) (lf 126451891093576) (lf 53328528777241) (lf 53328528777241)) (node (lf 122609976631447) (lf 882809985133166618) (lf 122609976631447) (lf 122609976631447)) (lf 3457353) (lf 8855211860285916020764)) (node (node (lf 10994520702001000833058) (lf 1080989262948466788) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 123710025179345) (lf 882809985133166634) (lf 123710025179345) (lf 123710025179345)) (lf 10469572636) (lf 918826691014000680)) (node (node (lf 335897) (lf 882780300735184904) (lf 335897) (lf 335897)) (node (lf 15973834978) (lf 999917871512141912) (lf 15973834978) (lf 15973834978)) (lf 13690830920) (lf 8634085127377715462188)))) (node (node (node (node (lf 1409392645) (lf 8412535051706494795828) (lf 1409392645) (lf 1409392645)) (node (lf 96114251522628260181950494) (lf 2818785292) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 140203907735787) (lf 14228062292)) (node (node (lf 1677893641) (lf 8634103147273783115830) (lf 1677893641) (lf 1677893641)) (node (lf 5302214727) (lf 7231979442191768993812) (lf 5302214727) (lf 5302214727)) (lf 3162383) (lf 810731503863889944)) (node (node (lf 125356406571173) (lf 8634040113371674230868) (lf 125356406571173) (lf 125356406571173)) (node (lf 66526426865737) (lf 7231979448788838760480) (lf 66526426865737) (lf 66526426865737)) (lf 3514795) (lf 8855464061865049227292)) (node (node (lf 7449468967) (lf 5903633718300100444168) (lf 7449468967) (lf 7449468967)) (node (lf 125909249589412) (lf 972874282441457712) (lf 125909249589412) (lf 125909249589412)) (lf 131952670539816) (lf 7527082324569524437036))) (node (node (node (lf 9887797112474236461060) (lf 98964100153396) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 125908377247941) (lf 90166933094412) (lf 125908377247941) (lf 125908377247941)) (lf 2023651) (lf 15033368672)) (node (node (lf 972861642219094152) (lf 9371972912422530613306) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5839167571) (lf 792716004769005590) (lf 5839167571) (lf 5839167571)) (lf 3375389) (lf 918817894920978456)) (node (node (lf 26940786663433) (lf 8412724221582542372950) (lf 26940786663433) (lf 26940786663433)) (node (lf 1794139) (lf 972867685371428900) (lf 1794139) (lf 1794139)) (lf 3219847) (lf 7822230227550390878248)) (node (node (lf 12550856883) (lf 7674566185375712411656) (lf 12550856883) (lf 12550856883)) (node (lf 1108016365720846534) (lf 8191327250706466537534) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 12080185396) (lf 8855274919476792344620))) (node (node (node (lf 46732801155093) (lf 8486466143189543338036) (lf 46732801155093) (lf 46732801155093)) (node (lf 57729259987013) (lf 6979928076) (lf 57729259987013) (lf 57729259987013)) (lf 17114783975) (lf 6641530511643681980440)) (node (node (lf 2214846491) (lf 117655797940296) (lf 2214846491) (lf 2214846491)) (node (lf 117112082825364) (lf 855771894291628058) (lf 117112082825364) (lf 117112082825364)) (lf 3359035) (lf 8634103130781108699160)) (node (node (lf 97318121824393) (lf 1144034160576233562) (lf 97318121824393) (lf 97318121824393)) (node (lf 140202833862875) (lf 8781442903887011250214) (lf 140202833862875) (lf 140202833862875)) (lf 116558433779736) (lf 837761897721184296)) (node (node (lf 1107989974220161190) (lf 7305703361494888349704) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66527500738633) (lf 936857581124190278) (lf 66527500738633) (lf 66527500738633)) (lf 128655075131446) (lf 9371864818334892130348))) (node (node (node (lf 84023517546408279781031942) (lf 1144013269855305780) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 57729796874249) (lf 891794094777647124) (lf 57729796874249) (lf 57729796874249)) (lf 140204243140798) (lf 774702703623634968)) (node (node (lf 87046200935750735069642768) (lf 8412670172889455689804) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9076798002144061571222) (lf 104460584468506) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3375445) (lf 7822230220953321111580)) (node (node (lf 1417261) (lf 74768535617544) (lf 1417261) (lf 1417261)) (node (lf 123709958062288) (lf 972885277557686314) (lf 123709958062288) (lf 123709958062288)) (lf 125354795368476) (lf 963862687287787560)) (node (node (lf 1531963) (lf 936823494653067272) (lf 1531963) (lf 1531963)) (lf 876645) (lf 15033172040) (lf 8634103141776224976940)))) (node (node (node (node (lf 319495) (lf 819754096281436212) (lf 319495) (lf 319495)) (node (lf 17047216314) (lf 4966268940) (lf 17047216314) (lf 17047216314)) (lf 139654084813034) (lf 128657222615126)) (node (node (lf 88520954929301) (lf 1035927977907241014) (lf 88520954929301) (lf 88520954929301)) (node (lf 7449731143) (lf 972858890352525332) (lf 7449731143) (lf 7449731143)) (lf 3326223) (lf 8412535036313332006936)) (node (node (lf 88859811120685952419553286) (lf 8412724220483030745172) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 53332287234073) (lf 7674728328156437577760) (lf 53332287234073) (lf 53332287234073)) (lf 3285391) (lf 6715389554328785485864)) (node (node (lf 7583703085) (lf 7674521149379438624776) (lf 7583703085) (lf 7583703085)) (node (lf 61029942616103) (lf 7305793463174249873470) (lf 61029942616103) (lf 61029942616103)) (lf 102266124582956) (lf 8855247897879028072492))) (node (node (node (lf 1140957193) (lf 8633995059783214399540) (lf 1140957193) (lf 1140957193)) (node (lf 15302557893) (lf 104457765732364) (lf 15302557893) (lf 15302557893)) (lf 1859763) (lf 131956697071716)) (node (node (lf 10404224882845128286226) (lf 1053954470104891464) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 14698586323) (lf 7969849206241004863510) (lf 14698586323) (lf 14698586323)) (lf 3244321) (lf 8486457120597125791768)) (node (node (lf 57727112241161) (lf 8634103164865969160278) (lf 57727112241161) (lf 57727112241161)) (node (lf 1818843) (lf 792723701350400036) (lf 1818843) (lf 1818843)) (lf 3408255) (lf 8633886966795087544360)) (node (node (lf 1387137825643986964) (lf 6125057697579801018376) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108016365720617126) (lf 1071961172301643838) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 119858847760436) (lf 963864884029227052))) (node (node (node (lf 117108525703317) (lf 8412697181293080428596) (lf 117108525703317) (lf 117108525703317)) (node (lf 44535120453641) (lf 1071975465952673804) (lf 44535120453641) (lf 44535120453641)) (lf 16577781943) (lf 8412417942723020161048)) (node (node (lf 4228112411) (lf 1144034160575987784) (lf 4228112411) (lf 4228112411)) (node (lf 103367511432038939215151174) (lf 972865486348091418) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3522875) (lf 1053925883742339096)) (node (node (lf 92919873962120) (lf 9371972933313251541088) (lf 92919873962120) (lf 92919873962120)) (node (lf 1144037465621479638) (lf 7969930279830390702118) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 125354526933016) (lf 1026913080728682536)) (node (node (lf 450613) (lf 7231979435594699227144) (lf 450613) (lf 450613)) (node (lf 66528037642281) (lf 972891874627551306) (lf 66528037642281) (lf 66528037642281)) (lf 112162668904506) (lf 8855392013067104190508))) (node (node (node (lf 117659959230615) (lf 1008906378532159542) (lf 117659959230615) (lf 117659959230615)) (node (lf 58829979623499) (lf 6125039689778361270292) (lf 58829979623499) (lf 58829979623499)) (lf 3252619) (lf 8412490000317058220056)) (node (node (lf 123156108116120) (lf 8043744298613848326220) (lf 123156108116120) (lf 123156108116120)) (node (lf 1777753) (lf 999917870841004058) (lf 1777753) (lf 1777753)) (lf 3539285) (lf 810733702887145500)) (node (node (lf 3020251149) (lf 855758700151930888) (lf 3020251149) (lf 3020251149)) (node (lf 1859683) (lf 972891874627551274) (lf 1859683) (lf 1859683)) (lf 10469965852) (lf 1008898683561574440)) (node (node (lf 12752216242) (lf 972852293282758664) (lf 12752216242) (lf 12752216242)) (lf 925773) (lf 16107044936) (lf 1035922480349102124)))) (node (node (node (node (lf 79791760533807327459983364) (lf 837768494790950964) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 401441) (lf 855771894291628044) (lf 401441) (lf 401441)) (lf 132507191877809) (lf 125358956118106)) (node (node (lf 119307817394327) (lf 102262635036730) (lf 119307817394327) (lf 119307817394327)) (node (lf 62128917192777) (lf 7010483406417541988374) (lf 62128917192777) (lf 62128917192777)) (lf 3227927) (lf 837753101628162072)) (node (node (lf 15436415143) (lf 8855464092651374805076) (lf 15436415143) (lf 15436415143)) (node (lf 119311441764505) (lf 972865486348435488) (lf 119311441764505) (lf 119311441764505)) (lf 3506547) (lf 8633850937998068514856)) (node (node (lf 16107577516) (lf 720650709317664776) (lf 16107577516) (lf 16107577516)) (node (lf 108203214782563847118798886) (lf 8781532989073698357310) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 119858310889516) (lf 7527091331768779194412))) (node (node (node (lf 3288473609) (lf 8043735278220454035508) (lf 3288473609) (lf 3288473609)) (node (lf 98531217821735768159698950) (lf 855780690384781324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8121147495) (lf 131956831289446)) (node (node (lf 18143888236557) (lf 1026937269984591944) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531272257522515988) (lf 7674728322658879438870) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3260711) (lf 9371909843336049639448)) (node (node (lf 7046766629) (lf 1144031961552978006) (lf 7046766629) (lf 7046766629)) (node (lf 53332690034775) (lf 8191327236412815376420) (lf 53332690034775) (lf 53332690034775)) (lf 85772107743256) (lf 819747495990444072)) (node (node (lf 1499191) (lf 6494001586253917896712) (lf 1499191) (lf 1499191)) (node (lf 66528037642343) (lf 891820485338775620) (lf 66528037642343) (lf 66528037642343)) (lf 126455917625396) (lf 1080958476085690412))) (node (node (node (lf 116558702772373) (lf 8486511179185817124916) (lf 116558702772373) (lf 116558702772373)) (node (lf 48933703852101) (lf 7305586274501646270484) (lf 48933703852101) (lf 48933703852101)) (lf 69826438225983) (lf 702645112806801432)) (node (node (lf 6375858207) (lf 1053967664244621384) (lf 6375858207) (lf 6375858207)) (node (lf 122610110881991) (lf 104457765732378) (lf 122610110881991) (lf 122610110881991)) (lf 3522881) (lf 756690507358601244)) (node (node (lf 58826892337187) (lf 9371981942711529554020) (lf 58826892337187) (lf 58826892337187)) (node (lf 1843297) (lf 855780690384781354) (lf 1843297) (lf 1843297)) (lf 139648178307096) (lf 8265060171711282511912)) (node (node (lf 8120623129) (lf 855758702970912776) (lf 8120623129) (lf 8120623129)) (node (lf 7449960491) (lf 1071975465952673866) (lf 7449960491) (lf 7449960491)) (lf 128655343566906) (lf 963864886311043116))) (node (node (node (lf 13745439023113) (lf 8412634131997808754742) (lf 13745439023113) (lf 13745439023113)) (node (lf 1679437) (lf 7305631310497920057364) (lf 1679437) (lf 1679437)) (lf 3178761) (lf 6862999526919656341528)) (node (node (lf 2886000675) (lf 8634103159368411021388) (lf 2886000675) (lf 2886000675)) (node (lf 53332287348809) (lf 7969741125347505913888) (lf 53332287348809) (lf 53332287348809)) (lf 3391835) (lf 8412634117704157593628)) (node (node (lf 3288719403) (lf 6124985639985762959368) (lf 3288719403) (lf 3288719403)) (node (lf 15772459235) (lf 1071975465952673834) (lf 15772459235) (lf 15772459235)) (lf 11274879016) (lf 8855473075661373751336)) (node (node (lf 1482925) (lf 855765297221763084) (lf 1482925) (lf 1482925)) (lf 630829) (lf 125358016593996) (lf 1080958476622889004))))) (node (node (node (node (node (lf 286739) (lf 7822239241346715402292) (lf 286739) (lf 286739)) (node (lf 8523341883) (lf 972859988789870604) (lf 8523341883) (lf 8523341883)) (lf 69826438324303) (lf 119860995244116)) (node (node (lf 5972893719) (lf 981884782378696758) (lf 5972893719) (lf 5972893719)) (node (lf 13960323268) (lf 6494001592850987663380) (lf 13960323268) (lf 13960323268)) (lf 3244301) (lf 8412526029114077249560)) (node (node (lf 125906229469349) (lf 8855491109851092566092) (lf 125906229469349) (lf 125906229469349)) (node (lf 53332287332425) (lf 7969786161343779700768) (lf 53332287332425) (lf 53332287332425)) (lf 3342687) (lf 8634085118581622439964)) (node (node (lf 4228243499) (lf 7674512142180183867400) (lf 4228243499) (lf 4228243499)) (node (lf 125909316706469) (lf 7674728336952530599984) (lf 125909316706469) (lf 125909316706469)) (lf 125355600674856) (lf 1080956277599633448))) (node (node (node (lf 42333143932933) (lf 1008905279020531764) (lf 42333143932933) (lf 42333143932933)) (node (lf 46734412161093) (lf 999887084514967564) (lf 46734412161093) (lf 46734412161093)) (lf 974899) (lf 139652607492186)) (node (node (lf 119307817394313) (lf 1008908579166224442) (lf 119307817394313) (lf 119307817394313)) (node (lf 131956429430988) (lf 855766396733571094) (lf 131956429430988) (lf 131956429430988)) (lf 3244315) (lf 83570937364504)) (node (node (lf 22542605918217) (lf 8412697199984778100822) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311374647448) (lf 7969741127546529169444) (lf 119311374647448) (lf 119311374647448)) (lf 3473785) (lf 6862999535715749363752)) (node (node (lf 3959873587) (lf 7010483398720960593928) (lf 3959873587) (lf 3959873587)) (node (lf 135805726941351) (lf 104460584566846) (lf 135805726941351) (lf 135805726941351)) (lf 11543707692) (lf 9371765739143089799212))) (node (node (node (lf 46731190509587) (lf 8043744285419708792884) (lf 46731190509587) (lf 46731190509587)) (node (lf 15436792007) (lf 972881979022753804) (lf 15436792007) (lf 15436792007)) (lf 7986798679) (lf 16107110512)) (node (node (lf 1279038238836817932) (lf 1008923970718318664) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 119311307415701) (lf 999881587628425238) (lf 119311307415701) (lf 119311307415701)) (lf 3178801) (lf 8634085116382599184408)) (node (node (lf 7046766601) (lf 1026940569861783642) (lf 7046766601) (lf 7046766601)) (node (lf 69825364451359) (lf 1071947978161602598) (lf 69825364451359) (lf 69825364451359)) (lf 102264782405656) (lf 8486322021404397453352)) (node (node (lf 105015642841239) (lf 891787497708011528) (lf 105015642841239) (lf 105015642841239)) (node (lf 66528037642341) (lf 8781623064364780814404) (lf 66528037642341) (lf 66528037642341)) (lf 139650057355316) (lf 8633995055385167888428))) (node (node (node (lf 84022336846697872777953286) (lf 1035926878395613236) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 57729259970569) (lf 81366679240724) (lf 57729259970569) (lf 57729259970569)) (lf 140203773386943) (lf 8264898033328603856920)) (node (node (lf 2214830097) (lf 1080992560946430024) (lf 2214830097) (lf 2214830097)) (node (lf 122609976533143) (lf 104458571202586) (lf 122609976533143) (lf 122609976533143)) (lf 3490121) (lf 774704905868115996)) (node (node (lf 10994736874783114616866) (lf 1144040757646000230) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 123710025179297) (lf 972881979022753834) (lf 123710025179297) (lf 123710025179297)) (lf 116558702215196) (lf 7896161319033439420456)) (node (node (lf 991273) (lf 7674737322161552801800) (lf 991273) (lf 991273)) (node (lf 1949931) (lf 8781650096957661364312) (lf 1949931) (lf 1949931)) (lf 14227767368) (lf 8855446056262632734764)))) (node (node (node (node (lf 2483134469) (lf 8486322028001467220020) (lf 2483134469) (lf 2483134469)) (node (lf 140200551866551) (lf 104457765601292) (lf 140200551866551) (lf 140200551866551)) (lf 140203907735783) (lf 139652204838996)) (node (node (lf 2214797321) (lf 8855464076158700388406) (lf 2214797321) (lf 2214797321)) (node (lf 6375989323) (lf 7969849205141493235732) (lf 6375989323) (lf 6375989323)) (lf 3211535) (lf 9371756720948718764056)) (node (node (lf 1368103) (lf 8855401042256591503444) (lf 1368103) (lf 1368103)) (node (lf 48933972287513) (lf 7969849211738563002400) (lf 48933972287513) (lf 48933972287513)) (lf 3539297) (lf 1026906485001322524)) (node (node (lf 7449600047) (lf 7010438362724686807048) (lf 7449600047) (lf 7449600047)) (node (lf 15369535652) (lf 1071953475720003632) (lf 15369535652) (lf 15369535652)) (lf 11275272232) (lf 8412526040109193527340))) (node (node (node (lf 9887797121270329483268) (lf 7822338320538517733428) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 125358554316997) (lf 792724797103849484) (lf 125358554316997) (lf 125358554316997)) (lf 2023635) (lf 139653010145376)) (node (node (lf 972865490711134344) (lf 1144016568390189114) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 6107603027) (lf 8781442895090918227990) (lf 6107603027) (lf 6107603027)) (lf 3440925) (lf 8043735262827291246616)) (node (node (lf 57727649128487) (lf 8486511197877514797142) (lf 57727649128487) (lf 57727649128487)) (node (lf 52232909840411) (lf 90166933143588) (lf 52232909840411) (lf 52232909840411)) (lf 3416479) (lf 7896017203845363302440)) (node (node (lf 102266796671155) (lf 7969714090555602108424) (lf 102266796671155) (lf 102266796671155)) (node (lf 1108016365720846502) (lf 972881980096708670) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 112162266251316) (lf 9371783753541599313964))) (node (node (node (lf 46731190509573) (lf 963869284357554228) (lf 46731190509573) (lf 46731190509573)) (node (lf 40136939708425) (lf 114356189265932) (lf 40136939708425) (lf 40136939708425)) (lf 17114783959) (lf 6715317487938654404632)) (node (node (lf 2214846487) (lf 1144031961552699464) (lf 2214846487) (lf 2214846487)) (node (lf 118761551593620) (lf 882793492458504218) (lf 118761551593620) (lf 118761551593620)) (lf 3391803) (lf 8855464059666025971736)) (node (node (lf 97318121808009) (lf 8634103170363527299168) (lf 97318121808009) (lf 97318121808009)) (node (lf 140202833862871) (lf 7231979452087373643814) (lf 140202833862871) (lf 140202833862871)) (lf 117657945423896) (lf 9371783751342576058408)) (node (node (lf 1107989974220161174) (lf 7674638242969750470664) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66527500738601) (lf 8191327255104513048646) (lf 66527500738601) (lf 66527500738601)) (lf 12214796342) (lf 8265096202707324796972))) (node (node (node (lf 118209782161559) (lf 8412553067204515938358) (lf 118209782161559) (lf 118209782161559)) (node (lf 57730333745161) (lf 81368826724372) (lf 57730333745161) (lf 57730333745161)) (lf 140203706269886) (lf 7527046284777389129752)) (node (node (lf 123705863938201) (lf 8486457149184428113996) (lf 123705863938201) (lf 123705863938201)) (node (lf 9076770979996205891734) (lf 114354578604058) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3391829) (lf 8043591149838238384156)) (node (node (lf 26941055131685) (lf 720650709317550088) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709958062240) (lf 972886377069330474) (lf 123709958062240) (lf 123709958062240)) (lf 126454307012636) (lf 8634058103580927934504)) (node (node (lf 34638576050203) (lf 7969930263337716285448) (lf 34638576050203) (lf 34638576050203)) (lf 876621) (lf 15301640264) (lf 8855464070661142249516)))) (node (node (node (node (lf 581639) (lf 9371765743541136310324) (lf 581639) (lf 581639)) (node (lf 17047216310) (lf 118753161592844) (lf 17047216310) (lf 17047216310)) (lf 139654084813030) (lf 14362280022)) (node (node (lf 84122774184073) (lf 1053942376416755766) (lf 84122774184073) (lf 84122774184073)) (node (lf 1712209) (lf 855766396733440022) (lf 1712209) (lf 1712209)) (lf 3227925) (lf 819738703118647320)) (node (node (lf 88859811120685952352403462) (lf 1008922872817385556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 66526963769369) (lf 7674737335355692335136) (lf 66526963769369) (lf 66526963769369)) (lf 3309935) (lf 7527046293573482151976)) (node (node (lf 91882494582086001678942224) (lf 7969669054559328321544) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 57731273252903) (lf 7674728344649111994430) (lf 57731273252903) (lf 57731273252903)) (lf 11543314476) (lf 810742498980167724))) (node (node (node (lf 2214731789) (lf 8855355988668131672116) (lf 2214731789) (lf 2214731789)) (node (lf 125358554316997) (lf 4966400012) (lf 125358554316997) (lf 125358554316997)) (lf 1728691) (lf 15301804132)) (node (node (lf 10404368998033204142098) (lf 112158239719496) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 14698602707) (lf 8191210135125922136086) (lf 14698602707) (lf 14698602707)) (lf 3227941) (lf 954846691940007960)) (node (node (lf 3288670245) (lf 8634112172065223917654) (lf 3288670245) (lf 3288670245)) (node (lf 1794258) (lf 7231979450987862016036) (lf 1794258) (lf 1794258)) (lf 3506559) (lf 810740299956912168)) (node (node (lf 12148170901) (lf 6493992579054663139336) (lf 12148170901) (lf 12148170901)) (node (lf 62129454243941) (lf 891820483325509700) (lf 62129454243941) (lf 62129454243941)) (lf 1008905279020367879) (lf 1008900880974020652))) (node (node (node (lf 117110136316053) (lf 981883682867068980) (lf 117110136316053) (lf 117110136316053)) (node (lf 57730333745223) (lf 5903633724897170210836) (lf 57730333745223) (lf 57730333745223)) (lf 16577650871) (lf 8486204919017992585240)) (node (node (lf 6375596059) (lf 1026943867054456904) (lf 6375596059) (lf 6375596059)) (node (lf 103367511432038939215151126) (lf 999887084514967578) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244351) (lf 1143997876692516888)) (node (node (lf 96768366002312) (lf 1144037459111116896) (lf 96768366002312) (lf 96768366002312)) (node (lf 139653010940122) (lf 8191327237512327004198) (lf 139653010940122) (lf 139653010940122)) (lf 126454038577176) (lf 1035920280117641256)) (node (node (lf 450601) (lf 7305766411889671651336) (lf 450601) (lf 450601)) (node (lf 62129453998121) (lf 114356189265994) (lf 62129453998121) (lf 62129453998121)) (lf 119859250413626) (lf 954857687056285740))) (node (node (node (lf 14362787991) (lf 1026920777310076982) (lf 14362787991) (lf 14362787991)) (node (lf 58829979639883) (lf 720657307058569236) (lf 58829979639883) (lf 58829979639883)) (lf 3260675) (lf 8855211858086892765208)) (node (node (lf 15033704604) (lf 8412697194487219961932) (lf 15033704604) (lf 15033704604)) (node (lf 53332287348821) (lf 118754235842586) (lf 53332287348821) (lf 53332287348821)) (lf 3359063) (lf 819740902141902876)) (node (node (lf 26941055082509) (lf 74773770108936) (lf 26941055082509) (lf 26941055082509)) (node (lf 6913040483) (lf 114356189265962) (lf 6913040483) (lf 6913040483)) (lf 94569274638376) (lf 8486529186987256873000)) (node (node (lf 1532085) (lf 8781623031379431981064) (lf 1532085) (lf 1532085)) (lf 925741) (lf 983112) (lf 8855491092258906521644)))) (node (node (node (node (lf 11275534473) (lf 918833285130944564) (lf 11275534473) (lf 11275534473)) (node (lf 175926021586976) (lf 882793492458504204) (lf 175926021586976) (lf 175926021586976)) (lf 16175186128) (lf 126458467762266)) (node (node (lf 119307280507017) (lf 918836586618650682) (lf 119307280507017) (lf 119307280507017)) (node (lf 132506252353741) (lf 7969714098252183502870) (lf 132506252353741) (lf 132506252353741)) (lf 3277079) (lf 9371783742546483036184)) (node (node (lf 15436529831) (lf 1026937271326900308) (lf 15436529831) (lf 15436529831)) (node (lf 123709622509721) (lf 8191327234213792120864) (lf 123709622509721) (lf 123709622509721)) (lf 3252619) (lf 8855211866882985787432)) (node (node (lf 16107577512) (lf 855758700152045576) (lf 16107577512) (lf 16107577512)) (node (lf 131407143526599) (lf 7674737351848366751806) (lf 131407143526599) (lf 131407143526599)) (lf 125355869110316) (lf 8412535047308448284716))) (node (node (node (lf 1543675923) (lf 8265096207105371308084) (lf 1543675923) (lf 1543675923)) (node (lf 1753287) (lf 972874282441244684) (lf 1753287) (lf 1753287)) (lf 8121147479) (lf 15436021862)) (node (node (lf 15944730714125) (lf 1053958868151468104) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531270608053633044) (lf 7674737329858134196246) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3309863) (lf 8265123213309972791320)) (node (node (lf 57727112224777) (lf 8412724223781565628506) (lf 57727112224777) (lf 57727112224777)) (node (lf 69825498701915) (lf 972867686445547556) (lf 69825498701915) (lf 69825498701915)) (lf 94568200896536) (lf 7527091329569755938856)) (node (node (lf 4228309031) (lf 7969741112153366380552) (lf 4228309031) (lf 4228309031)) (node (lf 62129454243913) (lf 972885277557735492) (lf 62129454243913) (lf 62129454243913)) (lf 128654940913716) (lf 94566053642284))) (node (node (node (lf 116560313385109) (lf 1008905280631341108) (lf 116560313385109) (lf 116560313385109)) (node (lf 57729796874309) (lf 7969669061156398088212) (lf 57729796874309) (lf 57729796874309)) (lf 1720444884563640414) (lf 9371648634557661675544)) (node (node (lf 1318945) (lf 1080989262411497544) (lf 1318945) (lf 1318945)) (node (lf 122610110881943) (lf 972874282441244698) (lf 122610110881943) (lf 122610110881943)) (lf 3547567) (lf 8264916049926136627228)) (node (node (lf 58827831877675) (lf 8855491123045232099428) (lf 58827831877675) (lf 58827831877675)) (node (lf 1585320401457315920) (lf 972874282441244714) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 92369446043676) (lf 8412634124301227360296)) (node (node (lf 434217) (lf 7305793433487435923464) (lf 434217) (lf 434217)) (node (lf 7181262891) (lf 972891875701358672) (lf 7181262891) (lf 7181262891)) (lf 131953878499386) (lf 8412697176895033917484))) (node (node (node (lf 1677910037) (lf 918834387595395126) (lf 1677910037) (lf 1677910037)) (node (lf 42336231399437) (lf 720657309206052884) (lf 42336231399437) (lf 42336231399437)) (lf 3227913) (lf 810731500642664472)) (node (node (lf 1351717) (lf 8855464088253328293964) (lf 1351717) (lf 1351717)) (node (lf 66526963769431) (lf 747685506053357600) (lf 66526963769431) (lf 66526963769431)) (lf 3490139) (lf 8043735265026314502172)) (node (node (lf 3288719399) (lf 6493920521460625080328) (lf 3288719399) (lf 3288719399)) (node (lf 15772475619) (lf 122052770775082) (lf 15772475619) (lf 15772475619)) (lf 112161460944936) (lf 1035920281325846568)) (node (node (lf 1482909) (lf 891794094777597964) (lf 1482909) (lf 1482909)) (lf 1957999) (lf 128656551526476) (lf 1144008871808794668))))))
set_option maxRecDepth 524288 in
private def p15723 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13ac15d4c4987fa312262cc42d07d1315e205842098ab0fa4319858b0b7e041c1c54c53846a0a2a628c3f907de167c24385a2989f04140bd4b31863614aa51ec17302de28f2514ca2902e22cc253bc29f0511299e0af89fa869b0d3419a49fb94ce27ec05e80bf14ed27ee53389fb0176286a624c3f107f631222b3c2af057915362b38c4f0a8601442a64c4f809601242d845678a7a158c02685668997132c27a4c3f856a0cda56ec2b3063a0b2a2e4c00b003501de6278c41187e172403b82110b9e15d40d38add09aa07c405984930c492b7629c8c510c4a02cc56e81d50b4e07f42e24c51856e0d4419c86490676302256eca0f02ea2b72627cc410b9208142e74c4d879217da533ca0d1596030453345d1840a081c2e84c4b87d60fd41f98c498bfe121c2fe4c45863e30da1a8c2b706a20ce2566c59107e216fa53cc63b07e21682534ca690c860fdc2d14a6987d60fc42d24a1d943a0fcc1f68642943b18cc1f5863493fb29a44fe8a79017e2872534ca69159931060ed8c450b2607f46204c4587e20fec62285cc988f0aa41444c43867e0cc200ec00b003a11fc24a4c3f988630fa622c4870b95310e0ff8c4183b6078c2d44c3f83fe30f62e78c3b83aa171261cc099013a032a61bc34f06dd29a653480c1141d27f605d80bd13f930d605f8a248b9317242f04c33867e175a2e4c1db0b9130c603782b304820bba617c04308f905060a089d302622d2a0a0c143025605044e04c29879a0f1c471452d8a5a14821ccc3c317d22d641cc8bd0984730a4198448b82e200ac2458164983f11fc015447d802611f25b5c4550871100e0af840316d530761a08c2518370d8427f8536982f10cc1c44aeb856a0b2a55bc2b505992a6e10381f2952f115c1794a7f83561472500c457039d1cee219853384620e22295c2b30595147e0d581ba8a3b115c03781ce87c70df41f1451b88ae01bc18e82ec818f01440634519898e12b228bc37d0715145607480c48a270abc19940dd81ba034c28940dd81ba2a5c06d8aea81bb036406a80dd1535144e06b80d5156d14361bf83e28a171074209416b830a03f40f781c502d50e961cf83a50871141e1c084388a0b11442344503869e0db2279c4bf0695065e15982c882d7065c0b544df889e0d3c23644c9881a0f9a261c36901ed12f620b8415092f0dfc1f440fb801a05cc07d448786fa0fa2029c02b00a6125c24344b785ce08fa246c2dd047d065e24684c282cf05f40cb8166893313cc21541b38036126425e4103889e0d3c23440fb81f606cc0b38103096e130a246c4c90919074e03984570399072e0e5843103a500b601b802c841b0054106403b819e00ea089c185022509a613582688037004400d401d8022007211dc017047508f600b823c822f005408b4115802a0452036c01300d901a6009806880d7004c03544b78a3e12da24bc51f092d137626f84dc89ab137c26a44cb89be132a259c4df096513fe286850a89f3143427f44f38a1a13e2275c50d09e5139e28684e68963143425844e58a32144a270c51909c911de299847689b3136428344d78a0a145a25fc5150a0510ae28e842a88ef146c215400988ee0022246c015091912f60218013183901c604a8070897712ec05e80bb140112ee51180bf14fd124e15b8336841b062c06a81ef182e083425d851f09ad11d626c84ea8067124c0194067802a019a017c475005d124604b801e891b061460b447d8066307c034400580661234248852b0a3e11f4270801d000a08ea253c31b04611256005802e890312540194111840e1cea01dc081007604b40bf80110902141425f8111000e000c60d4481802212042508c2280cf010c06981ef038a02d40338c21094d11ce0048033097a11ca262c5050989138e26c84e288eb11d4019448f891e00ca616c011006a00ac00e847f88fe121a033c04300cd30ae0f781648a5f0ac419e8330899f14bc267448b898a1414245447b88f613ca614c53509fb14bc27e4c2789f2143429b44ef8a5e13ba612c4430682118a298c1a7041607c2296c5330a623032266c09b004913060b38033097a1302264c51f097511fe28f847e898f14cc26644b986d603e20cbc4c10992065a242c52d0909127626381968227005407e811302ce12e4241c52d098100b606680bd006600b423ac48d0a56120a089c0fd022511c6009803d02820214019848d092211c423a847d093a308e00d800100cd132629684c89843147c24e4c1f893a147c248476f865e1dba254c515095130760698066894b14b425244bd8a5a123a24fc49f0a2a12f260dc0670036126624c852b08f9306605e856088f311e425f4c1781fa0442263c033098e14ac2464c15887611845f6cbed08b111ae207846a88f711ec2944c1380de0742608c43d07861162607c0b30185303621d846285ab111c11c82d49817078c3c74c09888a118a603c35f09de14bc2844c0585660c7402a82ca8a4b12bc278c52509e113ee29984fa89ef14cc27b4c0385f2300615682ba97ff2ffc4f7825313d12ffe13489f104ae279a134c26904a227aa5fec0a100412fee04d80f097f310b421982ec97ef0da415442f1829e008a175c2f1085e0baa5fac107071d2fce17682eb08a609025f8c36906ad1446297851097df10dc217811903a12fb62908beb8a6614c2138c23904e1) (q (ReplayFast.packedGroup 6 0xb5e61382d6885310a419844f789ee1482428cc8f10a1325e0ed8742902f078c40b4c9590da075444d4c1388ae304a3fcc3fb07da1fe2649c1db0f3d30c60f18c3095d72bac41c4c6b98d6215a3d1c1db0f451f4e1fd83ed0fa5308e22182b10686308c2314c1b9836118a385c70b07d60fc41f687ee8d730cfc1a086b891870c544614c7d89f60cc2601c4f10575270621f89c1180523c61138c028f271e4c1fe83ef0fa51e4e47883f10f811e363c6879298ef0abc1984b6b86f62daa621c2af18850c3e187890a92430c2418683110d49236649083eb07e21f52392c1db03ce1c92187c30b061e2362444c889060e21e24c6c07117e525ee4a182af122d06060c0882d10be0c1c422418192f6060463e497b904e0c3441f488191020c3443a46a7931a20b40f086a69263075463b490b8d921a9c18386b6919b024c048897a8cf7077c33542f9991e19ea14ac2f9119a0a5464942f9921624c417c490b9216245c18088ba92630bec18688c685f3236417c89309927244417e88c290b30bfc41148518d1a076440a4847908e216419e8850908f0d0419f88468d470c5c17f83130d45324664883050632231a648c6a506021aea647c1e303aa078434b4c7783be1d221cfc39f07de0fc41f587c88f8f1f1c1f883eb0ff925a64b483ef07e21f2a4b4c7f907fa24224afc37b04811fde0f18c768fdb08fc1d947c792d20fdc3fc439f873e0fd41fb87c68e171c2c1fb83f30fd91c2e4af83fb0fed0d8607483608dc71c2c1fd86e2924f0cfc4934c8d8832107a645c3ef107132261a1833f12611cbe0f3872e990f076c40149ad80aa26b2496c34312590e261bd8388990b07543d2445388a610e2641c3ed07e21b820d6c1ad03e93206156892a8d1f07a43474c7f880a110422f473983be1dc223bc1e70e7111260f186f68737149c272839a8347068c224847698fb0c4c4104c7b835a11540e84c7988ae01bc1764c6f853e0dc247ec29f06d920d663788fc8f2720d41fe879298df0fb4637478d87e20fbc3c648fd91fa0fec1fc87c691fb1fb41fe88fc98df0fc41f787c4986b30d46378844986b078c61a4c7783aa2222636c1e318d92bae0ea887e952f2a5c575806f065531d60ef876498e7079c39548c985f60c344644c7197522e841248b9898df07544414c6d83be1dd2635c1d5110d1cde39b81d7102931a607480e30d891096212846298bb03a432c49278682249a43bc1db10ed1cb60f3872c911f076c4474c5183c21b5a61bc4450412118261ac1db100d30c60ed880a91730f4c22c429585fe0c4c45c4269852a09a2497c343125d30be0ef81e30f0530b61158c02985713ac2948b4298530be4474480d83b6203260fc3070612238251ec0e9018528a60f186b6919b0c1c18482f71199204e40981db10d519ee34681db0cf5205e0ed88168933079c39a4181860e0c2441640038522000a000c181000102d624c80b4934b28f45144985863a26123abc2970ead063612d818c9347268c4d2490783d2241a603c3b918512ffe0058c2c838f113c0e34bed8412302224ac03509292f7e1fe8c50977b08cc1644b15886a0eca57fc43703a1284e0f481e30cf924863e983f71241194e3298651061a19724c4ca13186a2b5226bc4d7132e01fc4c44967888e10fc221896691cb0f2457f475784aa09b21e0c3c1077a0f543ab43c18eb60f044724295852a2ffa4c6c1e303d219fa134c29513e209a44fa4295931a0a52589c1e70ebd2c2622b82e703a11d5657f88e107aa1d5257fc3d707a61dea00dc00b00352bee24f806a9517025c02e4a5788762fb422f401b806a307c00d4505842a14141084a218086034c23942bb855e0aea23ec29308f9285e15c84389427030405d8a1693a70c84078426d84da09841338bcc84db2ee41368bbc935b0e2421982cc93570acc16649a9935226b412489aa932b09244ca418d84a606324e8c34909b2128a4e0c47b08b1098e12b826313bd26964d28bbb04de2ef24d2c26504ce2f424d1c24f04b609645e2498d84b2095412d8bde930b115c618498393d6092c4f244e79626095458a4295852a09ac1368bd0852b2f2c1378bcc831b09344f0402d86f60e2a007c295031a003c01644c5886610b417743b5898a2702139c27309ce14a21d8c3b5085a0ec24b7c96f15a202fc510496f818202ec509496d81a630ba4b5c96d12f625ac05e897892db25b44b780bf133925b606080bb12d925fe4c282491305048e091812713a1021e043898c89d301740ff805e89af023c046808514ad131609189d28957268c09789a4893304d40a28afa89172a2c4bf8135150d122660382ba88130dec1d942d583fa042a13dc44709320b5205acb09025a2bfa015c65d03c61932003c041017e02da001c27b0812135c274400183de05c400180b50002001c2454003895612a426284891856000c015448b82fa122a036c0d3008601b2483c1e503c21cda1cfc90707fa1fda0e3c34f0206137c18d8b31186e317403881c705660ba4120839f0871319e26984f906613196207844d08d1318e21e845898c30acc22b8438968710ec22c4aeb88ae0ba2553c32115d518be31f83c10b1d13de27b82d68c4f2d0c0e18aa688d71134235461b8c5e186c1a086268c5f0cf41a1862e98bf0cec19a4c5d85660d3c22782ec98b7121c629442b8856) (ReplayFast.packedGroup 6 0x204653e80bd14d91dee53280bd14e91dde3bd881110a21de41de877690a30ee41e3877c90230f141e783d512b51dee408875b0ef60f243c34811902223ac1e8c3d112c920461eb83c0820318dc2d381010b8920160968a328123020c0478091132d01a6021806883870fdc1f987b8834f069c0f841c183860702384c14d0045197e32f870901c61b2a32fc0eb01d2197a3dac1db03c6201228ac06f015d123e20783ac890b041c01642ed886e10c4176448186fe0eba23ac1a70a2a08142568279898e07c20b2c89503aa219a018c221051a005c0698481091e11d4241848504f2059405980308e6b05ec2bb423b851a088411d473186ca0a8a389c40d0841054e0868152836700d400581b28a5f02cc29746a5834a07c20e0c1c116a118661278bc28c2b018405645c780a20b022cdc07d00f626ca296c23f0761149607180fa850b0414016418f80ae061e19082ca81f70abc02582bd0a4a303a04dc52d1685025619f8c08800707fc100800280cf0a7c1424003831e29dc0c7800300bf08b414540059346278c39a89f48007000c0024055823e2a5a002c05f0e61000e0c78003045a26b2001c0030516063a001c00308660cdc001838706f610b421a81fb00aa121c03c81210172257c10a841906ae28e4191829500ce073c002801b8c92078c2e3400586ae01e405c86a5174a026c04a80970036276c5d68b671742291c5878bb1002200d430d80d1051e062412d800481371c4c03c80b90196026c07d406786ae01dc08f80670c36166c1f886148007063c0fd8055090e09f41c5821517ba0d5c0c380028733078c0ea85ce830f0bd414a8a010f69000e1ab8215083620445958a01047e214420c84210292000c30d83990c31000e0018b79030e2eb2500c06f18f210dc5004b2b842a0c8c61c8b2b08ae220c21b811904820bca408c811165b19141f885a69023078c0ed878b07e220421ccc295064619ec0f1839880072de45e78be717ca2d5c5ec83970442000a40bc8171929063e100818e94ab0dec42849f79272273e2ad81e10b8924e60f481e30a85214622a81190fd91aee35d8b81043a2c3a423c1e3190d000601c8000831f121c0c743999272211c1cc885c88bb08c41c742f985f221420c7c78d12d1006e38989cf003611740c7401b94a2006c4f940fb8d4a2e9459689cf01f6063e4fb8a55003705cc00d40fb831e11741f08a5101f62a4a596c9db1742096c5c44b2b865621cc1914b07960e0c4c18b8548960f154c18c85ec957710d421681ce952f00840aa4967863e13121d3c3a70871230e19d836e8d23081c348487380de2aea1d9c45507651b0e43986c280ab080402a471396722cf45a0467b9912230c4a1467392ce19ca202cb3f13ea049c5ac405583fe1014389822d152e0b3402a86618cc219ea54bc22d182d19860f18660880b10140ff8889821200b2202c1ff080a0bd44448b070cf603bc1b9829f152d2c1e396830d0e53079c39447138e262a5e58383fd18ea20e2202c405090e2df2395c48712d1101623b81fb090e1012389c1e703c61c4c1fe872a947f109c2314a3583ae1e924d2c9a516ba28d40bb8b2a947310cc2168a9700ee0bca515ca2b16be28fc0b98b32945728ac0b78177147128ae515817116591e6610482070f312e965d28bd8984f081c0f84b3d88ba2cf25eec49306b20cd25d2cbdd08ba2e925ffc20318290e26118838880cf2eb45618b5715ea019c5bc4b89951e2ce452389db16ce02340b98bfe970f00fc034488180e60742439c881062621ca5bec86907e22c1e39081df0f2d2af608e8c12939f2df422e8b78922322bc102889a83a7074c0e5474b83ce076c3a5478587e21e12106c1c5041921d64e78b87049e2e2239ac24d13d11c9e4888c81122510160f1872703ce1cd4202873285c30b84054487390e621d41848878920f0a8c211476b8eb61dac1838774916f23a41f788b68e4f241c39382071829000e1f080028e53078c394474f8e9608143a7411184120442351c6a319211cb60f1872c8f1b078c3c647b38f6e0c243d94abb842a280245dc7bf0fd20c1c3eb42e385c60b6c21c466d8cda0c3a352cbe9175e11745f246a18d4a1a8418b88ba8d4b0c4418486a49273211c413492b96f62ebc0f78af68e5f078c397490b85320d8a461c34112550c3e187890b1186245a393c1e303ce1c9a392cc6d0e4911de23b81e303be1e223a1c743067e1d12498c3071139241e0f381e30e660f0c39448898302078c0c088c918da077c183875a910701bc0e5468f98a2078c34747b58302078c0ea86c39112220a35fcc370f6a118235dc21904362c1a34fc2050d3d1ae635c86bf06861aea35ec6c3067a1af233dcc2f120e19ea330c90703ce1982486c90d03ae0764335490d8d2e07943a4466383d2076c0f3866291931dac0ef884490bf08243dac20710e105060a08147028604cc4de47378876309a23bc47710d91cc607c80ca8e4b217c0f387308ce710f449c46718ce224c439b467183c61c92336c671061a0c4433646718f660c643384305860a1ed418c8672860b0c04182866c917f232445f83011219264655e899104aa2aea17cc1e905f130be483868c90d330bc4344c5198a221b264cc3cd079e0f1c3ac4c8f869e3192613c443088a2212488c2af05622442406c1e3101921264248301104d))) (q (q (ReplayFast.packedGroup 6 0x28240718558872f17540af85fe872b07dc1c985d50a9602cc0718aca872700a451b8a0d04ea02cc2ee437f83ee15442b585fb0b3a00a41ca80e314350cb62da85630b5e16fc13a82e682eb07bc0a9800b14ee05d42a1856300b616e418b8339065a16ec02f832a865b07bc00583cd0b5905d653b815300162c1c0ba85eb07b20f0c1e6837f0c3905d653b832d03ee054c1c985490aca174c07280b3159628240ba81fd0b2d0e4e0058a77065a2c1c0fb815307b20f0c1e6837f0ada18c42ed8555037e02cc072863315a60f7c565437f94ee017c02e832b0672157c242856e86732624428432d801617b41ec83c3079a161431584850c510c962c584870b0d0b9e25d82e715a6030450a42e7897629ba16ec49714390b6600585fd079e15fa0a9c153059324e400541ef83c6002a0aecc4917be16620a9c1ff01e103ce0f48546803301cc0e7400b8016054c00c80f30c4a05740f7420d987e13a20f7c55b0c5a30fc306830b01f203ac27480cb1502012c2ba415d987e0c9416c82dd067103ce079857503fe00644e740f3865a00642ad81530c5a02e407280f3041a19140f7864906ae0cfc5138ad7017e02cc0ae8a82841b00642ad81530c5a039405c80f30016083456582c903ee17840af81fd0b4d0b2605c855b0b8a016c0248a62841b156c31680e5017203cc106832d065e02cc2f081f70b8a016c0248a8306a60b742958a031501083605c8ad3016612ec0aec5e103ee016a00cc15d0c06006461f862502a618b400582a30bee08fc14c82b3063a301429582c90aea08cc243864504ea2bbc5ea8a4b04de02f44f680a11635057600c828902a6002c120823f05520acc18e81bf076a27fa00cc15d03de00640648153001609046328c46819319141f78602803300640ae81ef0c8a116c30681530c5a002c1bf80c90752103c23386470bee08fc154830707ae0a7417382dd15822dd45798ba9041a2d52064c0c90c8e18b42fb823f05520c1c14e82dd16ea2f841f08bd4819300b42468421096e0bc405780ad019203da1bfc15d03de19140a9862d001618dc1bf823f0c6e183416e85f7046a0c1c1158bc716da0f845df437f92a605720f7c487099218dc32383b70f2218fa0aec00b02ba0fa41bf8240839310cc1f4415d82a62f74322860d0c4a0abc3168649067e05720d6c28905160a5c111848882bb0fbc301828905160a5c11185f7060e12220adc135028a2a1a0a9c02714ee180c00c81bf07de1912019c40f020608fa013c26d0c8d0066120800b801607f42d3847311ae00cc00581fd090a00462d383fb0c6d002e61e80270066006400580110332313c31b89bb0232055a008cc3d004e00cc00c801108aa0464204810d02a900462d3863f08e622f2005cc3d004e00cc00880190c8e07bc2d3819d032a054c31f83b70c6e121c322841308022e3c5c58b6315c6290c24a828d0442057c0ad815d006a002c51085e1155e07240d6415388aa0464204815283df00cc32381ef020a00b41d9426d87e60fac31b84870c8907be626863682c3096c1364147826a051409f8b248067009c0a3858e804f0f242438027006607bc254811d02c214ec322863f0bc20e5c0b181fd035607fc2d3857502be12441c981cb03a2119420c4491892213344fd4397806607bc254858f023a05020b0c033095205821cac5d702be18821c9c397072a0e4c5a244a9879207bc62784a88a77083c20c8420872f2dcc1cb8b4683df0f240f7803307660664254c5a708e7121c1f88644876718fc32383bf0bed07be2c7819b03fa27e20a1c0bf143100ce1e4802706f60ecc019811903360f24013837b08e60eca019c033023200b40f78487021207dc322858f0bc2169c0af8143138511ce08c81ef83fa058e4fc858e8067046401140278792009c0198163033600b40838c3c80670f24019816383fa30f20b0c62f0c8d00ce08f8487187a07dc2e786450b4e178403b821102be08143134027804e2684108403192de2042013c3c9090e284429d85cf0c8a268403b85e103de08144cf89c512ea27644e4898f02c2057c0b18039051a08840698043006200cc23982750952009c05b49a18b9e07dc61d41ef938e07bc4d04a118b9e28440eb858e9423284408f814b005928462e78151020e30ea24acb4d072e2e2a1e4c637092a18fc2fb83c90c8e06fc1f68644941710c458a4a03861618324ffc64507da18da4fcc1df0b8926ee24a863e841f083c0d649ad85660c6c17740ed817a03b24adc3390c49177e2d2864302be177a0f7c1ef13ad254e2078c4d0c8d235e31f88bd8c6e12561dd85f688ff11fc24a486b83c616ca432c91f183e254a3a9c30d0ea5206e46b8c1f11791d4e18989148e071c0c02686f48d972494028886a8d7b0c343a946b98d721af4365479186fe0f9620883e4876b08b41644127824e0ed44dd41278f2204b40938b348f232ca409c8b4a8c9f1e4440d815f10c900f6008803d02fa00ca28dc2b30887115c03782ee85af110c16b84628a1b0acc28d421786fe04641f28411042d06fe205850c831706fc08a413d8cba076c3274137818202ec50541339642022c54a411583160452092c125028604f40998b24824b256c09281371695256e59a812b1651219e43380bf0176287a433ca1101822b3a408c81113fd1dee3bd89f890a3280c53880bd1501) (ReplayFast.packedGroup 6 0x784015457983c631ca2b9c85b01d21bc22b7c29f084515b60f188328a970a142a5456b83c621c22acc1d503b620722a5c54b0d9e0fb4369454b87e60fac36645498f6a2baa2a1c20103fa016a25bc4b70e0e038c363453b8ca203ac37d44cb820a0e3a0dac2c1099606d21d6c1e90d150e5e1cb83ac8a3b20a40f188e08a3728f428cc5190897081c35240d58e6e112c44d40cd8cf6253201bc0cd006d0166129805880030354000450d8752104a27bc09700b513a618e851a899b10ec33944bb8cc6243225cc8c511aa0d0446843c993a22e1a076cc3118d500de01b80ec80d3034c03443b7885e2bfa135c26b076e0964128824b13c109ae1e4826b04ca09744f3426b977209ac4ef43c987922eea25bc0eb18b912ae0c484c089530c8c35d449f89ee1162246c321091912760778370891b143459882b3091912661218bd087930f245e540c380a2030a24ac86903c61262248c81303aa078c44c448f86d60a8a246c98d06dd06d60d281b4891704740e842f785ee3072244c207184912060cc842088e73034232c535099e13f421481f0826b04d4232804b00a21a22232c6b50092210a22dc21108d90e6e180823907363042229c85f113511361fe83f90fbd102e33d8956881321e40ea882c82ef07dc10a404d809a1bfc024883c809b012c02686ee82df05dc5208a2d02de28ea200c929068225021ebc2cd064d0f561ea8aa1010a26c21eac08f010626621e7c42f086e073a1e4c3b704c227a2048c17d02e21272043c091010d06560718195160a2c2c1f08b0082b710d421681cc8127024c104815a82ef05dc5b08173166905de0bb8171165d0eae20e819c874f0df41c643a386ca0d4a1d0c3a3075610e20e2c3a1074d045e04e84b8822b071457d811480db045c24f806c8697116c1a543bd801628121dbc3b713c609545e043b78492093c4f7430f861e1a84490831906261ac20a2c14503c207a441c43b387f60fe43e6431786220c5c48a43ad9126081445643978412081c43743258f321e9c10287ae82b71a7c049c6910d31021e04389af010a2a7a043c093010d051e42f8910828b1ab40f18680803b00d400e413f8816120209ac6570e020134379412f827e04d44b9812f12e104d609a8145145d04fe520880512ed02d605a84ab136504ee09d80eb01c61b6209dc66701d2192a094c48b0252262c0968a888253056c097897c824f049c0948147064a049c0948147136d04a6093813b027e04a44de4325825e26d2065c3f90f61016612a824913c9002e0658397001601640f3838307e20c921cbc00b01960eb41cb8576875b079c005439783fa0b9e0f18578841b03a4607403386f6103c22680330759032e065805901e6121c005820d078629e4016810705b3078c566420d8b2e0fc42f941ef83c616f20d6c2b308a5054e0f185ae8173078c2d84059801602e402c83cd07f6165a05cc00b00b20f340f781fd0b59016600583b70196016405c800b02a607dc2ed81fd0b3e06ac0ff856d016606b426483f10c6506b62ed82150c7214741038c230c25054e0ed85ca8197054c065848714d1032e00580cb0bea0f541de857d050a17c2065c00b07b20f0c1e9858d050a18f205cc0cb03fa057406581ad05b202e20d6c1ad041a0b9c30e42d9866e10cc1f483b2841b06b4065800b0bd60f641e18583090a187a065c0cb05b201841068337040210cc1f4839714d10f1e0f18590872f01840d6820102b90cb60f185ac85b330fc10640cb8196083419682d9072e05721dbc1e30b750e5e10080f685b30e5c196834d066a0cdc1b4843307d205742118c8d033205e401682d907f20fbc319439780160e5c0f185c0872f0cb462542ff85fe0bec184861085ff181417f8608865b06b419a8bf7051106b619a833b066e0adc1558c3f001629dc5ee823f052a0e5419683c30bce06b42f64395886610bc247432d8c1606b431542e780160f342f540b98172002a106c1ef0b6903ce0cc8c4e8197032c00580f303c6158a079c0f3001627ec17381e3041a0f7c2df42c987d210cc19b4175855a0bec15e40f381e6054e16e832c81e7032c24380f30c8615cc4fd83df05cd03ce00583d303de16b205cc62307a617aa02cc2c901e60b240a9805903da0e5c243817503de002c0fe839507aa0ef41db80b88773032c2af857714ce0c921dbc37b03fa032c1c1802d18aa041c2af8a670aed02e6065856f0c76299c2d0405982ea07bc05c80590b8207fc2b94059817207bc00583d309d216b402c856481730e5c24381750172016c1d9c1fd14d10e5e0ba800b072e0f341e385f4872f002c0ba863507a617ba1cac0cb0ae6177c4fd432d80160cb431a83bd0c610cb6603800a82eb05d40ff82c8841b0cb4005417583de002c0ba820c865b121c0df85bb077216f2106c1e90a8505d60ba820d01e60cb40fe83370a7e10cc0af83e90ab10cb60f4800a81e7002c0fb80f2841b002c0a98175041a27ec0f4853c82eb05d41ca832c8727057c1c9439583fa05721bfc2070bb50cb61bf817503de054c005805b0b760cb41dc81bf0b790dfe0ba81ef02a6121c1bf805b06590dfe243817502a607f41bf839503fa158424383f10ae10e560fb8153072a16642d1853f0b2a09d405980e315a50e560fb8153072a0e5c01483b30a8e177413a80e314450ece0a980b302be)) (q (ReplayFast.packedGroup 6 0x4d422084630a6a133c27e802b02d201342148c26803b02bc037820101e206bc00381fd092605b4010806f00b60ef459888cd033e29ac4bc8265050600720d7c0a1000e0bd41b9829f03fa0804037805b166208c20cfc65301661a140f186c0830b001c17a81f904820bac1a7816788ae0bbc06ec215079d028606e816709d2090406e8167091a001c17a81971662071c0fc806f015e002c24b84bd042a061405083691106034e08c80230a2902860de81fd06e60a240508233050a067c23b8495040e2ed455c89dd1706060c20380d308e106160b380dd038e07e400382f5032e0854246800b030a0a241198285033e2bb410c8ae0830b0da456c821b15d9059e06e806f000e0bd40b3834f020631e41758bf907d214341db406d96962b845568b61030a01b20b3c1f3000e059c0fe8201092602bc0d7833b042215d40f186ed061a1baa108c2070422078c031883d061a2092108c26d0d950626059818883e707e406e800705ea085450041899226014442b41678312059c1a781af83fa006a0d3c9fd0ae9062e1f583ef106d0626057820702ce0d3c034800b03f20854548416783f2080406e806f000e0bd40fe8c7905d60bb45fc816710e505f642b8c0f0de9059e0378079037a040c00583e900c2104c28683bd17de008c539898b14c2067c09481b281bb001c17a820103fa037408ac585069e1a3a06ec1fd0402124c0578167040e03740258115067600ac026847302d302cc02641158402001c17a858481bb02bc0fe82010926001c0b382f501ba0cec2c240dd840e05f406e81690622045437640dd90ae1bd434680e301b905f60f181e10d6e197436080b3055e319c22541698c9a018c342411581c609e406ec2070166303c2568beb098e045206cca130b05035e05982af016f319c0d34063816611ca003c0af00c60c7c003850303f20c7c10a800b125502be0fe81f900d716ac0f185e080d308040fe806080870144451403d88921ba201bc56b1001001e0fc820100c607f401b8007007a0c7c03480430422137c574881710be081c10481e3100101a618f8c4515aa08540c4404380de130c1768c130e12185201ec00703f20804031831f00f20d741688adf007a06f40378a99043208745748ad509862bd406d806b15e2128c10a828f09b20d2a01ec063063e001c0fc8adf04320844574400780c603640038063031600dc10081fd01ba0c7c03c835d05a2002c0308be5152a2b145ed832f051e0f22003c00700c60c7c0c5807906ba0b440fc80af04222fe463c83e9007a0854081850b083a2fbc0cf403d97222e340f98aaa800f018c18f818b06de00dc1ae81f9015e001c0058bda800f01e4168821700862b0c06b832f051e06bc28084bf094a00f44cb80a114be001c503404385a201e410b817d17f20fa4249820103fa05b406980690936128c24184d9035e010c110827702d202cc2b8404380d2126c25280d3008602dc30385b500c20144549422192da00e4528421796f22aa40f9c0d7065e0a3c4e88068835f0cbc1478348800302fc000418b86d200dc031831f040207f406c8061015503660fc80ae806f018c0fe81f9006e02be0378076806f0c7c2468369038e0acc03c82d1015e008c090803715322b540c58241072206bc56d80d9042a2ba20c5c4e90426062610d8ae8806f0c7c24681c706d202bc01182b300f200dc5128a07031213a4109821b148d062609082d104820e440d78a3101b208545234037863e008c090848d06d2071c159807906ba0b440f98241072206bc01b8189042a072a01bc0690942308423c84b5006e2bf40c58215161d06be1d08119035d07ce18f848d06d2071c159807906ba0b444d684e90862084c0c480690946308427184b5006e2c745878b1903e6088411d823d102e217c1e18b208313084c55a821b153d00d601a85c882cf016c59840fd97e2059a026c04d0d5e0144342406d81fa01b2031c58b00c608040fe818900b60ce20f9c28d05222c6459183a50481062610080f082cf0acc5f940c581be230a031c20103fa00ac03181fd0636124c10081f902da059c10b86850d0619f4346867f055e081c059847306760d1c1a2866103ce062406282bb044608ac2658686831307f40fc867d040e19fc06f80e7031230541e983cd07861a2c343868918de0e220c4c1fd03f219f4103854102da0ffc0f98523099e06220f9c43b03fa22e4240868a8313309c0f981a903120f742604217842e164407180fb04f307a442b421783d221120b3c1e102ce078c02541679452078c360869d0ace069405984ed098e309a031c31b092608040fe81f902da162c031816700a2078c10b844f069e11b410181e10d8209e434e42178dae22bc292894c82cf0784514406380c621140f4868280c7018c2a68216818b02cc27684f509d613ec26384dd096614a419981f103e6087c06283df084e06a401c88b902cd085e34786610d4e113c1a7846d0b221634101812103d21a141578567016613b427584fb098e14a419981f318220f7c08986890b7e085c5324591942620722c6c8570a4a1a322c5c20103fa00aa13cc567034a02cc13c84ec8b0b03c41b7404b8b0a1c0c02580491089161635b865d00a21a322c1c81d03c21a7208aca3f184d036606c81148aff2a142cd8aa28afb0fcc41b402b805615f40f486f48afb) (ReplayFast.packedGroup 6 0x37e07284c90226039c0fe80de8227039428e81fd099203ee07d87b881970fec06540fd8336108207dc3f111b9039e1fd83ed0f75037e1f680de81cb03941f988eb07e60fec3de81e303fa20aa072c8df11c2070c0f181fd105103860f185be81bf16fc0f188e881b7266c0478aa281b3021404189b281af093c58b40d3816a030409740d1886e0b32063c20905ed03160e08ab2818708ac156842a815f0bec60040ad827226fa02cc05913e218645e640598eae01644f540ab976a2e9c1f08b688143028464c875511be0f643bc40a1814223ac1e88786814323943aa83cb0eb501c60a5802280db02cc611406980d2076c0eb876c80d31d040f3888480c711540d581ce80c3078c1d6405b8a0a11ba029c1e310550146042807f1301013e52c808d131d013645988ef045623ea025c92d12a9012619f833d119d011e18683090f6d005606880db1545004e0098015154901063f883f30ff90036006803902e2010405f8052807710c421a83ae806f00dc48083fd0fe100de1fd83f90f9500ae3fc801d8fe20fc44b0400985fa0ac419e827a800f08040048575000e00242498037005607e400e88a7128602cc0f087f70d92115c4c2891712f6014401d84d109a613c425884f9057e031c289822304fe0a2c47c403b81661a9422582030436255c2368c0f067631f4256401d8012124c01b803b0e72124c004803b11a6124c0fc80090076229401b801d00a20c1c02580490076011a025c0ff020a06d41158946809300741838493001200ec0748037009a252c14e83f306c6251c28483a709de088c2e340478012124c4a483ed07d6251c079894a8077011c00e80e9001207e4059803b09de142444e830712160d8c44f8297051100ee00481f9008e02cc00e803700a200ea023c03703c207e42498009006e03a400e8051018612bc27884ad09f6131c0ea804704060124229804b0ace31dc62182f50676280436b404b914a146c4a6404983f2124c004803701d2007402880c3096612bc27884ad09f6131c02382030a1e113c236833b18ee0d8418388d2808f1a94452803b9262159a00ec01d0012183200ec0090402124c01b802b03fa011c02481e1003a02cc076401d856603a400e80450a36075444d869710f2113c18e824105de01c427b803a8093002401b802b130a07842ad4047806e00ac00481fd03f2075406c898510e1010e072830b01f500ee568899d04b22b5201bc1fd00121712015c1fd001217140fc80090bc2002424986250056001c00480370c5a06940fe80b3041a146c0ea84ad098e07c40ef81e1040600ec3388817050a11ac44883f3092100ee004803b110604642c7403b83fa1a3c330879108d6152a01bc00700120804249802b03fa07e40228051009200ec0748043006e012c0c481a5001207f400e88c900de0a1408c81cb123e080c0f884cf09b60fcc1f6821f124a248c0c88c56808700ac0038009008a0144024803b01d20804249839103fa07e40b68add01ea1b0434e80b305f2077c330828502321b445648acb07da044a01dc91715ba1b22015c2010aea00260f181fd13ee00ac003849303fa080400481f90b7203dc2d585b503b603a405985a91596298c56983df00c216fc24b89848013001c10081fd03c600ec0c080090ac500ae0fe82010ac5002601d8007092607f410081e300560b440b68043017603a407380e1043620fc39288530b6e013c023882700b6018c00485231822116442e8427050a07c42b984d10456300a004c2af099e13bc27e81f10576144c19881a9044a0a3c279800880c7018c1a28b43182a148c26784fd184e2a6c28981a907be12aa02dc3cd0786216c142885c8087078c0158007092608040fe800b01ee16d40598ad8807707f40228add127100be1fc81448057078c0fe81f90b55007617c8add1869001e249820103fa07e40b68007003a00ac021805b03b60114598820505ea00ec10981d510da215c37a85c3108a111402780b301ae14c419d8347068a1354267836f0a72136c06f8ae7141e1afc10f82810072060c017405b8056010c0fc800705ea007401d8493040207f402d81d510da215c37a80b30a62134c26a84b10a7205f40628bec80b7076c015404d833205ea021c02b03f207f42ac4037903a010c37c402b83fa00740fc82010926001c01b803b102e081c026833b00b6078c37b8887016600ac225405b90161ba40318814809b0bd41b780df009a0114598805b007a014461a405b808a2cc440a8807061a200a026c207009a202c37488150166303c21d84ad17d6131c2308a9b07fe0f741f385be809b03b401e80b30a32303a01dc44f069e116a015c4d309aa13e429c84250661007600382f5009a0074015803b00de31e41b480aa805700ac01dc1fd13ed00ae00e800705ea00ac0378bef004602b200ec069015e016c10380a10056323c026829f072206f400382f509260b440fc8b31032e011400e80fd04660a1401680230a8605e400580d3042a01b44ee8b11157200ec5a9405b814200ac647804d053e001c17a805b032e08cc0fe828508ed016e050802b191e001c2fc860f061a1922026c00705ea028401581fd03f2140c10a89f700de220c0b383a9083d00ae0c2802b000e0bd40fe820100de0452015c18503fa0804037805b1662001c17a8585067602bc2498207003a)))) (q (q (q (ReplayFast.packedGroup 6 0x94c0df820d028e084c5fa814b01ca002c11f802104ed050e1068292819f07fc0fb821304a606fc055c20d028e069a049c25303ee06fc10681b703720b140e280aa810707fc0fb80210105010e0a18043054100fe17480928073030409e401795222e8c1248b9b04ee092c038814f149200845d78b53170600e403c80a7013e0d940bf8b1115722ecc01f82d3019e11f2007cb95173a2cdc5228ae5169e2c3400b800e84a707dc0fe82530532125c1284253841a094a18bcbaf049a2e82132c1e904c90afe0838516838b071454b425d83920b32128c20d057d01fe638807f172e09445ca407f849609745cf405180fe2ac2027c051009d097e5b28b3702e62912129c41504a502ae00582130c8a051c0554253842619142d385e10c92191c0a38402849309241298b9504be2e7a124cba304922eaa149c7f90039024614980908443206c3a988648093117c024804b04420eec1bb838482af0eac0ab430387860f3448c420587860f3410241758ace05d422688f4832f0c5c1fc83fb0f81032e0658196819b0c8c14a8355019a2eb2175c2eb0606247a18bc7d107fa23b216bc3cd07760bac16b43158052291216bca45120a1fd40148710803b083400e4155823e055206dcb9916ce036c17582d70607089c115890085d708a411588f282bf169c0af85e0834f03dc0d341d981c60762174c1e9028d08f607a8c1504790b6e5b48b8302e22922041c213187e020a124c2491735094e129824d172d06ce1ad836e812b2e644ed8267175d023e10681b2810701dc07a8357011e020c1ea85d10bb230cc2f1408f8a8a154c2ae85470a7a02542a840858cf20fc436a4083810a023c041898e810b2a7404289a6858f1b440ed869483b307a40ec86f683671b541f786ac80870fdc1f986750f521f443ef87e300861b820a1c14303650a8633b86e50f5a1f543f380430fc10a7662c81d08537318c5a186408533105c1f3416b97662b1c5ad8af902d62dfa131c26307ee0fd41f987c484c7098c3f783fd11fd098e1fc83fb0f91093e1fb83fb12c9033633d840b019a0cf449e41b387ee0fec367414387ee0fec386895111562474021894482572d640958b92826f0b6c0e8412d825a0bca044c059011209a2069c2a10532034c5278b7717ae050c5f1413192d604c409b414387c2050a069c1b301a504b604c82e882532f6c1818b7a81130b1c02e40818afe02240408a60800b00144d1826305ed00065c98af716f62ebc54a800114a5034e175878680f701ec096407d81a604a203dc07d135201ec18a4031806225ac1278867077a0a7405e8a6a80fb01f414d829c84ab098412a8b84862b25fc4c3429d94f6093c53e429b8112020452d824f14b90a6614d8299053a1d8a14dc77305361d72188c3110cd60c4c333431186320c543ba430b8b36266a17cc36b00b108b61528058825b264417c89951325048e116887c815b02b409189b9025a2cca056cb49015a2c9a184c5f30bca174c2cb8565072617aa06dc923044e242206cc0d901b50c1e45f893b1852248a181c3e117d1051616088d88093051425c804911b505864e58249139901660b0805885f309841278abe85ef268c4c142ef8cf20c0c3ee42ed97a62f241f08b7085d70efc3bf42d79142057c3e842bf83fa1f1a0c6c43f031908360ed85cd041a07f40ed83f10b2508360ed82d707e20fac24882bf04190b5e1f6880c81a303440dd42bf81e619c2157c2af061a0c0441d42af90460bec41042ad921e0c04460429f87e21e520c6c37903190a46083828f871e29dc118428d87e20fbc33741ad86f606b2142c95904722372141c3f107de1e72140c23916e1035621f80d4812300e4048418d87860e6a0b2c18d02c909fe0d58abc808f011c45d427b896e0fb413ccc690caa03ac38240478f66011c18987ce84ef2e8c4ee824f173508660fe821884cb08ac11486a884b30a94134423d8cbe2c4210cc48504321c2c0d58455023207340bb8119081e31941d88b090a5908ee1cb83fb064908b6115887a83bb077435542258826040a025c9270095050e36d871d00521d8209bc77b026e050c564422188020cfc497421983b608620c2c3170309086e08f8156843308643cf83ed0f4108661f883fb1119085e64186e284231f4c3e883f1123508360f1878a840b076c445404d844e01320c6c1e303b6203a07dc0fb0f620fbc3dd40fb87e20ff445a40e781ce03ea0b0c161031a277c12f89e683e707cc47383f10f7907ce1f583f70f7507c63c2872283530e1c0d4418b831616fa0efc37b0fd9028e051836c839f008c05841c380e6122a0e0c71f07e21e020d9c1b307821d641e288e283670f641e983c30ef9021e04386b914a227cc56181b315e906d62bc83ef092906be1f785be83530b0c21c419f845a305c1da41978f720ff4458418983c6193a0c2c6c506121aca0c1c21514fd06060f1884c8097012c49f417d856a10e2037c09d03a100ee0378c13110631ec01d840f042905ee08c840f0a5905a60fb82150399059e1a182b1039a0744101806505ad04be1a08c1a8227076c0f3873c812b082c04a833f01661192072c12f0226076c072812f03fa0fec3cd414b8636065a0a2c4b9067e0d0c463413980ae2a9a089c8e103fa044a09ac0570a3d04be4238408822b274c07b411387f61efa072c87711c1) (ReplayFast.packedGroup 6 0x14845f58c3f009a29e40478639009631fa048c057003a02341c0828b03fe06ac228843901ee0b0c19c821680a301540248051010b29dc14a405180aa012453b801d00160c8c10880510a4613bc042408f92c624d44a784891151021600e80e7010a090c04783f10fb21fac0c6823907ba2dba047c243001624d41428bd0810b0fb41fd8c2d0fb5014622c8c63087e24dc1f68932809b0fb41fd87e50ff61f6c24487aa8093007441a403f800a037a00ec1f702ba007404880ff011e01540468049007e05240ff8c53037215bc1f48375001614ac4d5842105ea088c1ff8177053608f42918511070a0dfc31c4049803a021201fc1ab08ae05a200ec091011e0154046800b012a133400e803f00ae01340e4828b059630fc17a84590a46149c290851109ca2fac024803907d1012611180ff021e024c1ff804907d20dd41c2839d12b900fe629801c807305dc0ad401d811a023c04a801d00ae08cc12e401d812206e4047808d03fe024402a81ab07ce0ffc00e823704820b2401c8051007e0a745fd81b2807f002c17a809f007e2ffc0e5403987fe055c00580cb04d60bd4191803f14ae305419d820306e202740e5401d83ee024402a81ff011e002c0a4807108460904117801d000a08542f385e905f6000200ec2410016123c19180a906ca0cd417a8117007e2d0c29184ef045e065c0658031014a00e400e40a5844e08ac37e409382921082043c355010d02460ae809107ce024c14440a380ba147a049c02101250216046808f010900fe1d9803e8123023428f808f00ae02546298090812b05dc53f4091811e1334046851f03fe015c164800b07ce0fa40bb835b15760244545809387560562048c0450122028c1b84091852a11640cb847b02e9023e2648054811b015400784c90419022e1c08c60810b05dc1f480731575020e15682fb061a232a040c1ff00b901fe172858480ef010c03ac34f0b09019e1c08439058a0a2a020c0eb0081015602a859f07ee18d202ac3f307f61692026c0570392061a023c04719260fdc447404787e60fec3d1404181c61b7a01fc90307fa1fca01cc19707f60fe415d87c2803b065c15d844d11ed005e4d484e704c2035a00ac24f0081004e040830b1315003e1298055001e0a44129800f00aa07dc10981fd03fe039411d801514ee08bc00e81f704a600e400780e503fe07f402a806714ee08bc11d8213002a011c12282490836048401f81b905e201c40098017009a2e5412b8b98802708bc12480a7013e1cc4009820505ae0134480870f062a1fc201fc03f023e0542033c253001e005402381f703fa015411d80e5042609140478074808f00540fb81ff03fa094c01c8055001e08ec072821314ee08bc023801d841a0bac00e82d71735011e120807712ce0fa201fc41d07cd00560fe8253037e050a009cbb3002a2e8c5b48a491706004c0488bb2801f0154007804f0109003e02a803903ee084c0fe81b900ce020c04b80a5001e145c1c58bdd041a257c26280cc801f01540fb80e5011600e404180a517fa025c0fe82530372019c01f827d0426090411a800f0d7608841fd8046801f01fc0a6841d001e0c5c361824b0189022e0fe8253037e12140a140838372020c0aa408598a600fa041c055007e12146294067828e083428b823a807f019c129803f00a206ec04181f703fa013c02a80e5047608bc1098085007e00e404f8055064607dc0fe80830482084c033804f01ca08ec117843708620bcc3988248810707dc0ff81fd04a6019c027823b042606fc10681a6807f07fc0fe81f70426094c02a8067009e08bc0728039007e08ec1208074807f03941178213037e08340a382eb13aa2e6c137803f012a03dc170832280cf015401c825303ee084c0fe81b908ba08bc0728067014a020c11d808584820a8c03f408381ca08bc10981bf041a051c17580db04be011a033c067010901d601f827680cf094c0fe81bf090a20d202ac25300aa29dc01c805704a6013c56e81f7042607f40ff812100ea020c0dd82f100e21084033800b00ee30fc07b835308320f6c11d816b13fa186c2b44083842610d41f480aa80eb07dc01c805703fe01dc07b80a880cf00e402b80ce80ab094c01c8057009e07fc0fb823300ae0344167807706420454054805185e2241a01cc253007229dc0fb81fd00a201d4027823b042607fc07a832b061e2a3c587808b027a0304523405184a600e453b8082809f041c1c58435037500e601c804f0466041c02a403997ea00e201fc03f13aa096c5ca403f84ce09344eb403983ee07fc0fe8253009e01d4049803f00ce039411d8213011a02ec16b804d151a00e41638bfb00a1013617583030786013205dc23b042602ec5cd408d80ce08ec10980bb151a27540468a45027a02fc57240bb81ca0bac1328197044e07740914039948a2a34586808b007100fe072821301ea0cac01f830f151e2e64587808b04f204f411580bb01821ac434d84750d25024e03a81f7042607fc12e82cf041a051c2ba811513f902160dc815480eb06e402a804f84a607dc0fe81ff037e013c03a80850126041c11a4093805a023e53b822e810b07f412981bf041a2fd41494075841a051c109832b01ea0c3c04281d9161d013e0fb8253037e08340a382130106052c0498021166206fc53b8075009e023a0a5c08303ee)) (q (ReplayFast.packedGroup 6 0x121c1c181b10272017c0c3819b01020c240118433084205041ff858918aa06342c04041800a003c020811d002a147c02b84510356074404c8097001e066c14a80ad0091010600a80050a3e015c147801383fa004c3c88a6880270054002800f04fe009400280130372003c00a84510356074404b81fd03420102009c01503fa147c0478013001e07f40d081b100ba0d34191800d801603dc14a800c80bb00540d584510a3e121c123801300aa01740fe800f0516008c12c830880bb00540d58451000a07f400781a100b70744037809f070607f4007814100b30ee42bd4055870e285a009c01503fa147c22881ab001e004c0be810b070e2ada009c0150a3e022c00780150356147c0fe845100be121c12382a50612008c13481a900b100160fb800500260136007807a802707f400a8013000a015402681ab035a017202ac1fd0106003c085800503fa0254534404f801e013a00fc01f0081012651587348083002c0204025801e0472002c00f023a009402e8004808707a41468668804b07f40158025000a005422881ab00ce20d2015c05f02b9009626481fd000a06e400780430056004c02a802500920684092831101bd01263bb81a10256024a012c02b0092004c0218055001e0684012830f024e024a02ac34f00b5012601580430026003c1a881c700be03d4024800b0826007c5838309080a034a021c015002611440d5802b00ee00ac0028013008608941954043802600540d5800f18c20d440e3805f12be009418482a9011100ae0028013090e017400781c7188e009406f8241054e0222002c1fd00e6005400984510356003c021805506a2001403a84c90a0e00ac0e882e500fa19b41fd818480fb03d413d8b1d15aa2c7c58181e707be1dba03ac07500250016009804300aa0d44039800f01e2007c002848700fa0c3c19c407d8ae20fc42b04005890e29dc1188241000a0c2203bc1370a0d0156039832b00260d440078013004a010c081840d14ee0c2412084a701e200c429e81e50abd010e0398013008601541a8807680ab004c0ae848700a9010e039801300fa023404883510085024662d8224811b098c03ec015002611440d581d105be0b8c234837d082501ce0fe800f0106042c00982b3002a06ac63083870599004e009800f00e6047403dc1fd009d01ce00a845103562202009c1fd002501363c8870a8027004c007802500e606840dc800b01e205bc06c853e808305bc0938734802707dc0fe807d0026024411f83948027004c6238040802701f40098041069a16140468073001e068401280df047e09a41b4810b00f60132046c05f057101060fe804080f7037c050816f060a0bba020c091001e0104027c40f01f9013619c84d70a7901060488791073d00365c98a9516f62bdc5908a53001a05c40204013865207f403e8013069a0ae2009c00f011a01f4219807301220ad416183e5004a08fc06f801318ca0d9c1d1803100f619641f686548027028402680130062013a046c08d00fa02440198095069a0c9c00782c3047e00941168308812b10441f14091802a11440d5800f0385023e007810a80fb01f400a851f0117003c16a407d802a06ac0078b6b023a024400a81ab08a210e404581fd16d6003c0418387011e090c0028095033603d405a807d0a75025633281e90eb5024e07a813b00162c82048c08b002a06ac228843916d60df41a681fd01060e1c0478243000a07cc53b8308811f003c012408d80be0c9a045c0150356114421c8083070e0f5a041c51f0029013e32a83f30cb500de0eb8894803b1d941f78782802b07f400a800f003a005e1068037002e0fc451a4017841a005a00ec00f0039005600a848704a1011e243820c802b011c00a4037841a1e0c1f88720803b066c389401783ae225a008c017043a21d412a8160801f07dc0ff8037011a004400e8c53001e013c0c1805c803b023400880370106007453b82950646002c0bb808a802300dc02f81fd003a0042046c1fd0106132400e8b2c811724ac2f0408383fa007400a801d020e145c3e3405b8826016a040c6450aea17842d3860307261892038c1fd12d100de01b81fd003a25a2028c23905d900de0fe801d057e00da024c19d0091013617c82ce809315d42ad85a70c8a191c2098194803b07f400e8049057e0862024c01d00922fd2025c30f0d750126028801d020e057402f8049009607fc0fb851f001601340c1807114ee03dc04040718106002c0228223099a01c2043c4cd00e2020e18383eb0105013600e815d020e0134025407188b2148c277814480a300745fa804b00920074083845102ba017c28f804503fe002c111824100a201c41c5843314ee0a2407b82970102110c09682f50676021c6318a78810f148c29484ef09fe0b041af860881030bfc1918af7167e2dec5298b2102e63062038c04914d101561128c4680a3041c026c51f00be0202025c20d00930afc00ec055003a06fc10c401d83ee007404681ab0096022c629804880970154024808d00a2012c53b82f503fe06ac35180570a3e0b2c21780f7016201c40e6817701be0c041898610809701240258a7700a9012e024808d00a207fc00e800b037a048402580f50652013461f802100e6021a026c1ab08a2037c121806717a204cc2a782390aad012e0288049003a002c04884cd08b2) (ReplayFast.packedGroup 6 0x15c02f83210612000402081e706021602020c00b0c9217842d3820705b50046015800500560104004800f007607fc0fe819b08aa05dc07b823f008e00ac007802303fa066c243801903fe03dc0fb81ab187e04d402b805f01620a8c18481a900210106015801903fe002400781fd033604740bb80f700460104023c2950951010600781fd03ee015c02c813103ce15d201dc58703ce18da015c02b007600240218487009603cc16c80090086121c02580f3165900ee0048043090e009c003803a805b091c005863f0c2e17dc0278280805700ac025802d0012010c079803994ee057201ac2470016191431f861700a217da016c04b0012010c52a8047004e002c0168049065a21ac05c84590a46149c27784e111e2054c144828b052e088c13881ee805700d40258009008603cc01c80090086121c079802b009a083c14a824700160c8c5e88b7b009e0cb4020886a809f057c322404d80560024021848708320a54243800b0646000c0948af714a603dc2b880bd164100ae004804301e600aa025c04d02c500d60238035090e002c154805b065a21ac05c804f0446089c03a4035801200d2023c04b090e017c023405b8c8a0fac323404b8012010e2dd81e30c6d00d631a8c47189500664fb81ff008627dc0fe800f0336016c00281770356115400c81ad06f62dac0fb80dd05c600d407c804a80b706ac007811d03a6014e0028176808f312c02383ef0c85010e004855503c207942dd800f0b0d007e007801e807703841f5803a808308e40c4403b81c2078c14f403988aa222408c81de804b322c2df401f83820fdc1f5871c80130e0c00f8009004a0b540fb85e1000a19240bb81fd040e01ec2d34035886606ac171807e804b002400f81628013003c4fb801f0012009453b83f90c05009600f83f30c8d002600f80250012001c1fd85a68013007c31f800f048e17dc30b862d0b8a0e0c11c800903f2083c080810d06b219241a08b3a80130bf422383770bc206940048625187e030c30640258232009401d86170c5a046422a85f702f608fc3f682fd06b21924505843302ce256a012c38305b9007e00f8025006a00e41c1810b0016066c0b740398aee07ac29f4025803e0e0c01a810b009a04d46298024806b003c00f83fb078d00be0f3804305f61af200fc1fd000e00d401c801f0cc206642b7802e8073007c0304035803e198401c84550232018409f805a803f007c24b805a803f001c02980410e5e01dc01a800b0e520914180823917a20c8439683ed04561254264801e80a701dc01a81990ade002c0338077006a06642b78421070601bc20c832100160e0c06f8153046621ac1808229178900d60248077001600d439787290602116429184ef008208e4029872d045602ba029c321093101060f181e70e6500d6024807700f205b400583830242010413e8c5305160a241908223052e21ac029830114a6116401a827280a70fcc0294077800e00e203ac28702a500e6100838300720fe4629815280730124005803908b2148c27e81e300e900660d58177003101861f9806080cf0fe4033407583f230fc2d985630b7216ac29785b480b7078c02d406f864207245de404183c6010202dc3ed0b7d00960068075004a016c0078b1280b7003403a856d004b00941fe8075001a016c0fc8c0a80b701d4006807703c6016c03784c910c501de03b800b00ea00340f1884b1032081c41483011686026c291834309de21544788c3f108101ee0cd89a480ef00940f18075001a0ff4003878e80eb01d4012c1fd001e00340f3802480eb0fe40a9406783c620bc40f8067106101ce0f181db101101be0d78832805300a413a8a4c80b7010402d40678456013a02dc86107ea20ca02ac2d101a901061fc857c804b0104012404f861a270201cc1e3007101360f382e6808f312c300400d801a145c026800d0a2e011c07981b4809b078c0c540478a2e011a024c43f087a0602023c00d0f19007e396872f003e11da021c75106021d9a01cc8490626216201ac47f006900b60f182ae801b07f40ff802d03ce011c002800d071a003c08e8038801b07dc00685170446011c002804300160124026851f009e01540c1808480ab002c02380430446145c024851f009e03ec1868792809f01140078b430a4613bc160871907e21da2026c0430146011a024c00f000a07c2006c043001e145c1118047000a002c006851f04fe0114043400d801e06840064043808e04d402f848703ce003c021404187f20fec38b403f83ae226a012c71b07fa1d7a00fcc2b015d005610580b3016d004e0c98b5c801b047400f400583fe07dc009804d000a0054006800f04fd00360fe8013009e07f4006808b001a00540d5800508a2147c01281d10132025c123803f002a0014006851f00ae08d2006c005001e010408e804900aa016c0dc800500ce003c0d8800c80b7005422881ab03a2026419181a9156d01560248041000a003c08e824700aa06e4007805a801b066c0064067801e015c02dc0f7039d015600a84510356001424381d100de027c19181ab08a2003c02f81a903360c241518010809301040dc80150356004c0208451001e002c24382470092016c1a68a7700aa008c18489a305ee27d202dc005002a003c08e819b00b5017621f849e80b711440d5805a809300140078013023a))) (q (q (ReplayFast.packedGroup 5 0x9201ac001001e00c464b402580621dc2008c1fd0065002602581fd001e004407e83ff00020094018800b000a00e40ed87150e8e1d141fe83c306261cfc52b8c150e8600d40044025800a0094008c0fd07fe001400880030016000401887490eea00b43908209186e14e429b84dd09fe087c0c88423052e0d8c1fe82f50ed6067c3b240178002005a019c0f3009500c60eb81e7008d00be1f98040805b1b74074877480571cdc02a893c800700140014029800200f2012c0010e95008e000806880430004076401d8082003c02687868017002c53b8337056a1cea008c789000200fa005c0130002002c53b8487041a01c4025400b890e29dc005842d0716083408289688017007453b83210a6600741908021005229dc243837b08ba002c24e8201000607fc23481090a16000410d400b8016007453b832104620dec18f8243090e0dd4008801d008a0c8453b831f05ea121c01b8727004606c401781b1057a13b40d18001009603cc1418896804700741908a77006e117424388b7003a0c8418f8a77090e06e42df8857107221144278275044e08e45db400b803a0c8453b8231063e121c010800b06f6090c00885f7006215d200ec029003900860148a7700160084011838f04620c841b74023804604140124029805629dc243804900a200a4019848703f60804008802c80a30d6c024c02b090e29dc1a78003005303cc014402b809200960128a770e5500962438010801b0004004400b804a0dac2118367001a121c53b833502f2066c007800113ee0834077800a804b0034243801d06d2009421140298022002e00585a70aea191430180290c4900960bc819b001e00aa00ec001090e0034106801d084205e400b800f1879007624388fd06da00740078487041a23f401281d5112e0fbc43f401d883a0834011811b02820072006c48714ee0034064404f8002152201cc0390eb501360eb8046809307f4025403585920cd419b8437056e08fc0fa8a7717ba0e541078467041a00d2023c0010b9d004e00989f68083000424840378002059401b800f0efd00de00080368027003c00940398002044a017c001186900ae000820d1879007e0008073109e07544424019800200143384013800212ea008c00104190026088874e80030064015800100a629fa000c02b001e07dc0028177001200ec24381fd0026007c0d5800b00020044017806316d6019415582b918be017200fc1e70b01004e0cd858f0c9217842d3804f040e004a008c02b001e0024008803b03fa121c01c800f023a008c0cd8141003d0006015800f00120064008803b03fa066c243800502ee07fc0fb800b187e) (ReplayFast.packedGroup 4 0xfc03283430029000e03a80030062057400e8011004a0fe4024400398a6000c003848700720fc401a4007804e01c4007800900e207f400780168007001c001400b83fe01c2001c48700720fc4005802f000600cc01e40038032000c00081fd009a016c023805500a601a4063402f890e00e41f88075005d002e243803907e201d4005802f805e0162004c1bf001100be0fe8040800b009400c8005005d010e021831d0025010e295801300ae0004021404f87de00e2024c049009d01e601d82ca80430cdc010402983aa00a2024c00f009101a6074806880c70fec01e4043873201c200cc019099200e200cc019000a0fc401ec0350085006600c80f307da009201cc00100c600c40ea803d001e16fa01bc039006d00d601c8034805700e4015402d807200b200ec0390039009e01c802680ef00e40a34075807209b2039c0390c0501c601c85c480df00e436e406980721b9a033c0391039019601c881480c700e444b406180721dd202ec0390f11016e01c87d680b300e43fe405580721fa2029c0390ffd014601c886c809b00e43d2404b80721d32024c0390ec9011e01c87dc808b00e43b6404380721e5a01fc0390de900f601c878280770ad401040398002310201bc201004a0fec01ac0011909009601d800f008500860108035001e)) (q (ReplayFast.packedGroup 2 0x13c03940018002002c01b8001800a0034012800100d607e403140018006010c002800d003e006c00081ed00ee0024003806d005100360018043000200ac0098031001e07dc02b802300ba012c0068011007601e40c782f5005a04bc03040118006010c022806d00dd0026001803b0041001e158805100ce) (ReplayFast.packedGroup 0 0x4001805f090e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15723 : (runProg 6 (evenMask 217) (s15723,get4 s15723 0) p15723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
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
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h64 h69 h79 h94 h96 h100 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have good : Claims4 f s15723 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5313,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z6895 u70 70) u101 101),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,Z2826,(R u69 Z4544 69)⟩,⟨⟨Z551,Z5466,Z551,Z551⟩,⟨(R u54 Z1934 54),Z7078,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z3357,Z4788⟩,⟨⟨Z882,(R Z5741 u124 124),Z882,Z882⟩,⟨Z2250,(R Z7423 u85 85),Z2250,Z2250⟩,Z3752,Z5016⟩,⟨⟨(R u7 Z1137 7),Z6739,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2556 u81 81) u97 97),Z7701,(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,(R u69 Z4156 69),Z5187⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R Z5353 u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u1 Z1672 1),(R Z6939 u70 70),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R u69 Z4636 69)⟩,⟨⟨Z583,Z5545,Z583,Z583⟩,⟨(R (R Z2077 u100 100) u103 103),Z7199,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3428,(R Z4839 u100 100)⟩,⟨⟨Z970,Z5783,Z970,Z970⟩,⟨Z2281,(R Z7484 u116 116),Z2281,Z2281⟩,Z3858,(R Z5071 u124 124)⟩,⟨⟨(R (R Z1234 u72 72) u96 96),(R Z6772 u77 77),(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨Z2652,Z7778,Z2652,Z2652⟩,(R u69 Z4236 69),Z5218⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5376,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R Z6990 u70 70) u116 116),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩,(R u57 Z3029 57),(R u69 Z4708 69)⟩,⟨⟨Z663,(R Z5669 u100 100),Z663,Z663⟩,⟨(R (R Z2162 u46 46) u58 58),Z7283,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3519,(R Z4881 u124 124)⟩,⟨⟨(R u28 Z987 28),Z5818,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2407,Z7563,Z2407,Z2407⟩,Z3985,Z5093⟩,⟨⟨(R u28 Z1347 28),(R Z6816 u116 116),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2673,Z7808,Z2673,Z2673⟩,(R u69 Z4304 69),Z5258⟩⟩,⟨⟨⟨(R (R Z491 u66 66) u73 73),Z5405,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨Z1831,(R Z7051 u116 116),Z1831,Z1831⟩,(R (R Z3233 u61 61) u64 64),Z4752⟩,⟨⟨(R u32 Z761 32),(R (R Z5696 u100 100) u124 124),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z2224,(R (R Z7351 u77 77) u116 116),Z2224,Z2224⟩,Z3645,Z4931⟩,⟨⟨Z1038,(R Z5858 u124 124),Z1038,Z1038⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7641 u85 85) u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,(R u69 Z4056 69),Z5144⟩,⟨⟨(R u32 (R u28 Z1406 28) 32),Z6858,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2735,Z7845,Z2735,Z2735⟩,(R (R u69 Z4416 69) u124 124),Z5289⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5318,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u32 Z1560 32),(R (R Z6917 u70 70) u77 77),(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2848,(R u69 Z4564 69)⟩,⟨⟨Z557,(R Z5492 u124 124),Z557,Z557⟩,⟨(R (R (R (R Z1974 u70 70) u101 101) u110 110) u118 118),(R Z7105 u116 116),(R (R (R (R Z1974 u70 70) u101 101) u110 110) u118 118),(R (R (R (R Z1974 u70 70) u101 101) u110 110) u118 118)⟩,Z3376,Z4794⟩,⟨⟨(R (R Z911 u66 66) u81 81),(R Z5748 u124 124),(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,⟨Z2254,(R Z7442 u116 116),Z2254,Z2254⟩,Z3759,Z5041⟩,⟨⟨(R u7 Z1145 7),Z6744,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7713,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,(R u69 Z4172 69),(R Z5192 u124 124)⟩⟩,⟨⟨⟨Z267,(R Z5357 u100 100),Z267,Z267⟩,⟨Z1724,(R Z6950 u70 70),Z1724,Z1724⟩,(R u57 Z2947 57),(R u69 Z4652 69)⟩,⟨⟨(R Z593 u92 92),Z5573,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z7234 u85 85),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,Z3446,Z4849⟩,⟨⟨Z974,Z5791,Z974,Z974⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z7499 u116 116),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3863,(R Z5076 u100 100)⟩,⟨⟨(R u57 Z1253 57),Z6785,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2658,Z7787,Z2658,Z2658⟩,(R u69 Z4256 69),Z5229⟩⟩,⟨⟨⟨Z452,Z5383,Z452,Z452⟩,⟨Z1819,(R (R Z7007 u70 70) u116 116),Z1819,Z1819⟩,(R u57 Z3033 57),(R (R u69 Z4732 69) u124 124)⟩,⟨⟨(R u94 Z690 94),(R Z5676 u100 100),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7294 u77 77),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3546,(R Z4887 u124 124)⟩,⟨⟨Z997,(R Z5833 u124 124),Z997,Z997⟩,⟨Z2423,Z7584,Z2423,Z2423⟩,(R (R u69 Z4004 69) u100 100),(R Z5100 u124 124)⟩,⟨⟨Z1384,Z6830,Z1384,Z1384⟩,⟨Z2678,(R (R Z7821 u101 101) u116 116),Z2678,Z2678⟩,(R u69 Z4316 69),Z5265⟩⟩,⟨⟨⟨Z515,(R Z5413 u124 124),Z515,Z515⟩,⟨Z1835,(R Z7059 u77 77),Z1835,Z1835⟩,(R (R Z3258 u125 125) u128 128),Z4764⟩,⟨⟨(R u32 Z774 32),(R (R Z5703 u100 100) u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z2236,(R Z7366 u77 77),Z2236,Z2236⟩,Z3668,Z4937⟩,⟨⟨(R Z1047 u5 5),(R Z5869 u124 124),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z2489,(R (R Z7658 u85 85) u116 116),Z2489,Z2489⟩,(R u69 Z4088 69),Z5153⟩,⟨⟨(R u32 (R u28 Z1413 28) 32),Z6865,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125),(R Z7851 u116 116),(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125),(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125)⟩,(R (R u69 Z4480 69) u100 100),(R Z5296 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5323,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R Z6924 u70 70) u77 77),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,Z2862,(R u69 Z4596 69)⟩,⟨⟨(R u28 Z565 28),(R Z5497 u124 124),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u7 Z1993 7),(R Z7143 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3385,Z4799⟩,⟨⟨Z938,(R Z5759 u124 124),Z938,Z938⟩,⟨Z2258,(R Z7459 u116 116),Z2258,Z2258⟩,Z3776,(R Z5049 u124 124)⟩,⟨⟨Z1182,Z6756,Z1182,Z1182⟩,⟨Z2613,Z7727,Z2613,Z2613⟩,(R u69 Z4192 69),Z5203⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5364,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),(R Z6967 u70 70),(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,(R u121 Z2957 121),(R u69 Z4676 69)⟩,⟨⟨(R Z598 u92 92),(R Z5657 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u57 Z2095 57),Z7257,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3456,Z4861⟩,⟨⟨(R u28 Z978 28),(R Z5800 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7513,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3880,Z5081⟩,⟨⟨Z1288,Z6790,Z1288,Z1288⟩,⟨(R Z2662 u116 116),Z7793,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R u69 Z4276 69),(R Z5247 u100 100)⟩⟩,⟨⟨⟨Z459,Z5389,Z459,Z459⟩,⟨Z1823,(R Z7031 u70 70),Z1823,Z1823⟩,(R u121 Z3057 121),(R Z4739 u100 100)⟩,⟨⟨(R u7 Z714 7),(R Z5680 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z2189,(R Z7300 u77 77),Z2189,Z2189⟩,Z3593,(R Z4892 u124 124)⟩,⟨⟨(R (R Z1018 u92 92) u116 116),Z5840,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2439,Z7598,Z2439,Z2439⟩,(R u69 Z4020 69),(R Z5128 u100 100)⟩,⟨⟨(R Z1391 u92 92),Z6835,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2682,(R Z7828 u116 116),Z2682,Z2682⟩,(R u69 Z4368 69),Z5271⟩⟩,⟨⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R Z5429 u124 124),(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨Z1839,(R Z7064 u77 77),Z1839,Z1839⟩,Z3318,Z4774⟩,⟨⟨(R (R (R Z805 u72 72) u79 79) u96 96),Z5713,(R (R (R Z805 u72 72) u79 79) u96 96),(R (R (R Z805 u72 72) u79 79) u96 96)⟩,⟨Z2240,(R (R Z7384 u77 77) u101 101),Z2240,Z2240⟩,Z3710,Z4946⟩,⟨⟨Z1079,(R Z6718 u70 70),Z1079,Z1079⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z7671 u85 85) u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,(R u69 Z4108 69),(R Z5170 u124 124)⟩,⟨⟨(R (R Z1470 u30 30) u61 61),(R Z6876 u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u62 (R u54 Z2781 54) 62),(R (R u69 Z4496 69) u100 100),(R Z5301 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z141,Z5334,Z141,Z141⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z6933 u70 70),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R (R Z2877 u87 87) u103 103),(R u69 Z4620 69)⟩,⟨⟨Z576,(R Z5506 u124 124),Z576,Z576⟩,⟨Z2041,(R Z7184 u77 77),Z2041,Z2041⟩,Z3422,Z4812⟩,⟨⟨Z952,Z5774,Z952,Z952⟩,⟨Z2262,Z7470,Z2262,Z2262⟩,Z3830,Z5063⟩,⟨⟨Z1221,Z6761,Z1221,Z1221⟩,⟨Z2632,Z7772,Z2632,Z2632⟩,(R u69 Z4212 69),Z5208⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5371 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1773,(R (R Z6978 u70 70) u85 85),Z1773,Z1773⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R u69 Z4692 69)⟩,⟨⟨Z652,(R Z5663 u100 100),Z652,Z652⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7263 u116 116),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3500,Z4868⟩,⟨⟨Z982,Z5810,Z982,Z982⟩,⟨(R (R (R Z2347 u77 77) u101 101) u125 125),Z7535,(R (R (R Z2347 u77 77) u101 101) u125 125),(R (R (R Z2347 u77 77) u101 101) u125 125)⟩,Z3886,Z5087⟩,⟨⟨(R u94 Z1331 94),Z6802,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2668,Z7798,Z2668,Z2668⟩,(R u69 Z4288 69),(R Z5252 u100 100)⟩⟩,⟨⟨⟨Z485,Z5396,Z485,Z485⟩,⟨Z1827,Z7044,Z1827,Z1827⟩,(R (R Z3092 u58 58) u64 64),Z4747⟩,⟨⟨(R u7 Z722 7),(R (R Z5691 u100 100) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2217,(R (R Z7305 u77 77) u116 116),Z2217,Z2217⟩,Z3613,Z4914⟩,⟨⟨(R (R Z1022 u92 92) u116 116),Z5853,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z7628 u116 116),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,(R u69 Z4036 69),(R Z5135 u100 100)⟩,⟨⟨(R u32 (R u28 Z1400 28) 32),(R Z6850 u101 101),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2686,(R Z7837 u101 101),Z2686,Z2686⟩,(R u69 Z4396 69),Z5279⟩⟩,⟨⟨⟨Z546,(R (R Z5452 u100 100) u124 124),Z546,Z546⟩,⟨(R Z1893 u5 5),Z7073,(R Z1893 u5 5),(R Z1893 u5 5)⟩,Z3326,(R Z4782 u124 124)⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),(R Z5736 u124 124),(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨Z2244,(R (R Z7395 u77 77) u116 116),Z2244,Z2244⟩,Z3722,(R Z4977 u124 124)⟩,⟨⟨(R u94 Z1113 94),(R Z6732 u77 77),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u57 Z2518 57),(R Z7682 u85 85),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R u69 Z4128 69),Z5180⟩,⟨⟨(R u126 (R u94 Z1535 94) 126),(R Z6888 u70 70),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R u62 (R u54 Z2789 54) 62),(R (R u69 Z4512 69) u100 100),(R Z5308 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5315 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1553,(R Z6897 u70 70),Z1553,Z1553⟩,Z2827,(R (R u69 Z4548 69) u124 124)⟩,⟨⟨(R u28 Z552 28),(R Z5471 u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u54 Z1943 54),Z7079,(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z3372,Z4789⟩,⟨⟨Z885,Z5742,Z885,Z885⟩,⟨Z2251,(R Z7430 u85 85),Z2251,Z2251⟩,Z3754,(R Z5019 u124 124)⟩,⟨⟨(R u7 Z1139 7),Z6740,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2560,(R Z7703 u116 116),Z2560,Z2560⟩,(R u69 Z4160 69),(R Z5188 u124 124)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R Z5354 u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z1712,(R (R Z6940 u70 70) u101 101),Z1712,Z1712⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),(R u69 Z4640 69)⟩,⟨⟨Z585,(R Z5549 u124 124),Z585,Z585⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z7200 u116 116),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,Z3430,(R Z4840 u100 100)⟩,⟨⟨Z971,(R Z5784 u124 124),Z971,Z971⟩,⟨(R (R Z2289 u100 100) u124 124),Z7485,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3859,Z5072⟩,⟨⟨(R u57 Z1239 57),Z6780,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2655,(R Z7780 u116 116),Z2655,Z2655⟩,(R u69 Z4240 69),Z5219⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5377,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),(R Z6991 u70 70),(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,(R u57 Z3030 57),(R u69 Z4712 69)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5670 u100 100) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z2164,Z7287,Z2164,Z2164⟩,Z3521,Z4882⟩,⟨⟨(R u28 Z988 28),(R Z5821 u124 124),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2413,(R Z7569 u85 85),Z2413,Z2413⟩,(R u69 Z3988 69),Z5094⟩,⟨⟨(R u28 Z1349 28),(R Z6818 u85 85),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2674,(R Z7810 u116 116),Z2674,Z2674⟩,(R Z4305 u124 124),Z5260⟩⟩,⟨⟨⟨(R Z492 u66 66),Z5407,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1832,(R Z7053 u77 77),Z1832,Z1832⟩,(R (R Z3234 u61 61) u64 64),Z4753⟩,⟨⟨(R u32 Z770 32),(R Z5699 u100 100),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z2225,(R Z7352 u77 77),Z2225,Z2225⟩,Z3651,Z4933⟩,⟨⟨Z1041,Z5859,Z1041,Z1041⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7642 u85 85),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,(R u69 Z4060 69),Z5145⟩,⟨⟨(R u32 (R u28 Z1407 28) 32),Z6859,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R (R (R Z2766 u101 101) u118 118) u125 125),(R Z7848 u116 116),(R (R (R Z2766 u101 101) u118 118) u125 125),(R (R (R Z2766 u101 101) u118 118) u125 125)⟩,(R u69 Z4420 69),Z5292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5319,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1566,(R (R Z6919 u70 70) u77 77),Z1566,Z1566⟩,Z2852,(R u69 Z4572 69)⟩,⟨⟨(R u28 Z558 28),Z5494,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R (R (R Z1975 u70 70) u101 101) u110 110) u118 118),(R Z7126 u116 116),(R (R (R (R Z1975 u70 70) u101 101) u110 110) u118 118),(R (R (R (R Z1975 u70 70) u101 101) u110 110) u118 118)⟩,Z3378,Z4796⟩,⟨⟨(R (R Z913 u66 66) u81 81),Z5754,(R (R Z913 u66 66) u81 81),(R (R Z913 u66 66) u81 81)⟩,⟨Z2255,Z7443,Z2255,Z2255⟩,Z3762,Z5043⟩,⟨⟨(R u7 Z1146 7),(R Z6746 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7717,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,(R u69 Z4176 69),Z5193⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z5360 u100 100),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1726,(R Z6955 u70 70),Z1726,Z1726⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R u69 Z4656 69)⟩,⟨⟨(R Z595 u92 92),Z5574,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z2083,Z7244,Z2083,Z2083⟩,Z3447,Z4853⟩,⟨⟨(R u28 Z975 28),(R Z5794 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z7503 u85 85),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3866,Z5077⟩,⟨⟨(R u121 Z1265 121),Z6786,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2659,(R Z7789 u116 116),Z2659,Z2659⟩,(R u69 Z4260 69),Z5231⟩⟩,⟨⟨⟨Z453,Z5384,Z453,Z453⟩,⟨Z1820,(R (R Z7022 u70 70) u101 101),Z1820,Z1820⟩,(R u57 Z3034 57),Z4733⟩,⟨⟨(R (R (R Z700 u70 70) u77 77) u110 110),(R Z5677 u100 100),(R (R (R Z700 u70 70) u77 77) u110 110),(R (R (R Z700 u70 70) u77 77) u110 110)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z7295 u77 77) u85 85),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3570,Z4888⟩,⟨⟨Z999,(R Z5835 u124 124),Z999,Z999⟩,⟨Z2426,(R Z7586 u116 116),Z2426,Z2426⟩,(R u69 Z4008 69),Z5101⟩,⟨⟨(R Z1388 u92 92),Z6831,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2679,Z7823,Z2679,Z2679⟩,(R u69 Z4348 69),(R Z5266 u124 124)⟩⟩,⟨⟨⟨Z518,(R Z5415 u124 124),Z518,Z518⟩,⟨Z1836,(R Z7060 u77 77),Z1836,Z1836⟩,(R (R Z3259 u125 125) u128 128),(R Z4766 u124 124)⟩,⟨⟨(R u32 Z777 32),(R (R Z5705 u100 100) u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z2237,(R Z7367 u77 77),Z2237,Z2237⟩,Z3670,(R Z4940 u100 100)⟩,⟨⟨(R Z1049 u5 5),(R Z6713 u70 70),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z2498,(R Z7659 u85 85),Z2498,Z2498⟩,(R u69 Z4092 69),(R Z5155 u124 124)⟩,⟨⟨(R u28 Z1414 28),(R Z6867 u116 116),(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u62 (R u54 Z2774 54) 62),(R (R u69 Z4484 69) u100 100),Z5298⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5324,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z6925 u70 70) u77 77),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R (R Z2874 u87 87) u103 103),(R u69 Z4600 69)⟩,⟨⟨(R u28 Z566 28),Z5498,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u7 Z1995 7),Z7167,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3386,Z4803⟩,⟨⟨Z940,(R Z5766 u124 124),Z940,Z940⟩,⟨Z2259,Z7461,Z2259,Z2259⟩,Z3789,Z5057⟩,⟨⟨(R u32 Z1193 32),Z6757,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2619,(R Z7728 u116 116),Z2619,Z2619⟩,(R u69 Z4196 69),Z5204⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z5367,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R Z6969 u70 70) u116 116),(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,(R u121 Z2961 121),(R u69 Z4680 69)⟩,⟨⟨Z609,(R Z5658 u100 100),Z609,Z609⟩,⟨(R u121 Z2112 121),Z7258,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3458,Z4862⟩,⟨⟨(R u28 Z979 28),Z5802,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7518,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3881,Z5083⟩,⟨⟨(R u28 Z1302 28),(R Z6791 u116 116),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2663 u116 116),(R Z7794 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R u69 Z4280 69),(R Z5248 u100 100)⟩⟩,⟨⟨⟨Z461,Z5390,Z461,Z461⟩,⟨Z1824,(R (R Z7032 u70 70) u116 116),Z1824,Z1824⟩,(R u121 Z3058 121),Z4741⟩,⟨⟨(R u7 Z716 7),(R (R Z5685 u100 100) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2207,(R (R Z7301 u77 77) u101 101),Z2207,Z2207⟩,Z3595,Z4898⟩,⟨⟨(R Z1019 u116 116),(R Z5841 u124 124),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z7603 u116 116),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,(R u69 Z4024 69),(R Z5129 u100 100)⟩,⟨⟨(R Z1392 u92 92),(R Z6837 u116 116),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2683,(R Z7832 u116 116),Z2683,Z2683⟩,(R (R u69 Z4376 69) u100 100),Z5273⟩⟩,⟨⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),(R Z5444 u100 100),(R (R (R Z541 u67 67) u73 73) u79 79),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨Z1844,(R (R Z7066 u77 77) u116 116),Z1844,Z1844⟩,Z3319,Z4775⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R Z5715 u124 124),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨Z2241,(R Z7388 u77 77),Z2241,Z2241⟩,Z3713,Z4947⟩,⟨⟨Z1082,(R Z6720 u70 70),Z1082,Z1082⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7672 u85 85),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,(R u69 Z4112 69),Z5175⟩,⟨⟨(R (R Z1471 u30 30) u61 61),Z6878,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u62 (R u54 Z2783 54) 62),(R (R u69 Z4500 69) u100 100),Z5302⟩⟩⟩,⟨⟨⟨⟨Z162,Z5335,Z162,Z162⟩,⟨(R u32 (R u28 Z1612 28) 32),(R (R Z6934 u70 70) u85 85),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2878,(R u69 Z4624 69)⟩,⟨⟨Z577,(R Z5508 u124 124),Z577,Z577⟩,⟨Z2042,(R Z7185 u77 77),Z2042,Z2042⟩,Z3424,Z4816⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u87 87),Z5775,(R (R (R Z964 u67 67) u81 81) u87 87),(R (R (R Z964 u67 67) u81 81) u87 87)⟩,⟨Z2269,(R Z7474 u101 101),Z2269,Z2269⟩,Z3833,Z5067⟩,⟨⟨(R (R (R Z1229 u72 72) u87 87) u96 96),(R Z6762 u116 116),(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨Z2634,(R Z7774 u116 116),Z2634,Z2634⟩,(R u69 Z4220 69),(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5373,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1787,(R (R (R Z6980 u70 70) u85 85) u116 116),Z1787,Z1787⟩,(R u57 Z3019 57),(R u69 Z4696 69)⟩,⟨⟨Z653,(R Z5665 u100 100),Z653,Z653⟩,⟨(R (R Z2157 u46 46) u58 58),Z7265,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3501,Z4869⟩,⟨⟨Z983,(R Z5812 u124 124),Z983,Z983⟩,⟨Z2401,Z7549,Z2401,Z2401⟩,(R (R u69 Z3966 69) u124 124),Z5088⟩,⟨⟨(R (R Z1338 u92 92) u122 122),(R Z6804 u116 116),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2669,Z7799,Z2669,Z2669⟩,(R u69 Z4292 69),(R Z5254 u100 100)⟩⟩,⟨⟨⟨(R (R Z487 u66 66) u73 73),Z5397,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨Z1828,Z7045,Z1828,Z1828⟩,Z3211,Z4748⟩,⟨⟨(R u7 Z723 7),(R Z5692 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2219,(R Z7328 u77 77),Z2219,Z2219⟩,Z3615,Z4917⟩,⟨⟨Z1027,Z5854,Z1027,Z1027⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z7630 u116 116),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,(R (R u69 Z4044 69) u124 124),(R (R Z5136 u100 100) u124 124)⟩,⟨⟨(R u32 (R u28 Z1401 28) 32),Z6852,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2719,(R (R Z7838 u101 101) u116 116),Z2719,Z2719⟩,(R u69 Z4400 69),Z5281⟩⟩,⟨⟨⟨Z547,Z5454,Z547,Z547⟩,⟨(R Z1894 u5 5),Z7074,(R Z1894 u5 5),(R Z1894 u5 5)⟩,Z3337,Z4784⟩,⟨⟨(R u1 Z817 1),Z5738,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2245,Z7412,Z2245,Z2245⟩,Z3733,(R Z4995 u100 100)⟩,⟨⟨(R (R (R Z1125 u70 70) u85 85) u118 118),Z6733,(R (R (R Z1125 u70 70) u85 85) u118 118),(R (R (R Z1125 u70 70) u85 85) u118 118)⟩,⟨(R u121 Z2535 121),(R (R Z7683 u85 85) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R u69 Z4136 69),(R Z5181 u124 124)⟩,⟨⟨(R u126 (R u94 Z1536 94) 126),(R (R Z6889 u70 70) u85 85),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R u62 (R u54 Z2790 54) 62),(R u69 Z4524 69),Z5309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5316,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u32 Z1554 32),(R (R Z6899 u70 70) u116 116),(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2836,(R u69 Z4556 69)⟩,⟨⟨(R u28 Z554 28),(R Z5479 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1971 u101 101) u110 110) u118 118),(R Z7080 u116 116),(R (R (R Z1971 u101 101) u110 110) u118 118),(R (R (R Z1971 u101 101) u110 110) u118 118)⟩,Z3373,Z4791⟩,⟨⟨Z903,(R Z5745 u124 124),Z903,Z903⟩,⟨Z2252,(R Z7438 u101 101),Z2252,Z2252⟩,Z3756,Z5036⟩,⟨⟨(R u7 Z1141 7),Z6741,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2584 u58 58),Z7705,(R Z2584 u58 58),(R Z2584 u58 58)⟩,(R u69 Z4164 69),Z5189⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R Z5355 u100 100),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z1714,(R Z6942 u70 70),Z1714,Z1714⟩,(R u57 Z2940 57),(R (R u69 Z4644 69) u124 124)⟩,⟨⟨Z587,(R Z5564 u124 124),Z587,Z587⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z7225 u116 116),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,Z3443,(R Z4842 u100 100)⟩,⟨⟨(R u28 Z972 28),(R Z5786 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z2291 u124 124),Z7490,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3861,Z5073⟩,⟨⟨(R u57 Z1242 57),Z6782,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2656,(R Z7783 u101 101),Z2656,Z2656⟩,(R u69 Z4244 69),(R Z5220 u124 124)⟩⟩,⟨⟨⟨Z440,(R Z5380 u124 124),Z440,Z440⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z7001 u70 70),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,(R u57 Z3031 57),(R (R u69 Z4716 69) u124 124)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5672 u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z2171,(R Z7288 u116 116),Z2171,Z2171⟩,Z3524,Z4883⟩,⟨⟨Z989,Z5825,Z989,Z989⟩,⟨Z2415,(R Z7571 u85 85),Z2415,Z2415⟩,(R u69 Z3992 69),Z5095⟩,⟨⟨Z1358,(R Z6820 u85 85),Z1358,Z1358⟩,⟨Z2675,(R Z7813 u116 116),Z2675,Z2675⟩,(R (R u69 Z4308 69) u124 124),Z5262⟩⟩,⟨⟨⟨Z493,Z5408,Z493,Z493⟩,⟨Z1833,(R Z7055 u77 77),Z1833,Z1833⟩,Z3255,(R Z4756 u100 100)⟩,⟨⟨Z771,(R (R Z5700 u100 100) u124 124),Z771,Z771⟩,⟨Z2228,(R Z7362 u77 77),Z2228,Z2228⟩,Z3656,Z4934⟩,⟨⟨(R Z1044 u5 5),(R Z5860 u124 124),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2485,(R Z7652 u85 85),Z2485,Z2485⟩,(R (R u69 Z4076 69) u100 100),(R Z5146 u124 124)⟩,⟨⟨(R u32 (R u28 Z1411 28) 32),(R Z6861 u116 116),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R (R (R Z2767 u85 85) u118 118) u125 125),(R Z7849 u116 116),(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R (R Z2767 u85 85) u118 118) u125 125)⟩,(R (R u69 Z4472 69) u100 100),Z5294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5321,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1579,(R (R (R Z6920 u70 70) u77 77) u85 85),Z1579,Z1579⟩,Z2853,(R (R u69 Z4584 69) u124 124)⟩,⟨⟨(R u28 Z560 28),Z5495,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u7 Z1990 7),Z7137,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3382,(R Z4797 u124 124)⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z5757,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨Z2256,Z7453,Z2256,Z2256⟩,Z3763,Z5044⟩,⟨⟨(R u7 Z1148 7),Z6749,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7719 u101 101),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R u69 Z4180 69),Z5197⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5361 u100 100) u124 124),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1755,(R (R Z6957 u70 70) u116 116),Z1755,Z1755⟩,(R u121 Z2955 121),(R (R u69 Z4668 69) u124 124)⟩,⟨⟨(R Z596 u92 92),Z5576,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u57 Z2086 57),(R Z7246 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3451,(R Z4857 u124 124)⟩,⟨⟨Z976,Z5796,Z976,Z976⟩,⟨Z2295,(R Z7508 u85 85),Z2295,Z2295⟩,Z3868,Z5078⟩,⟨⟨(R u121 Z1274 121),Z6788,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2660 u116 116),Z7791,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R u69 Z4268 69) u100 100),Z5232⟩⟩,⟨⟨⟨Z456,Z5385,Z456,Z456⟩,⟨Z1821,(R (R (R Z7025 u70 70) u101 101) u116 116),Z1821,Z1821⟩,(R u121 Z3055 121),Z4735⟩,⟨⟨(R u7 Z707 7),(R (R Z5678 u100 100) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7298 u77 77),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3589,Z4890⟩,⟨⟨Z1002,(R Z5837 u124 124),Z1002,Z1002⟩,⟨Z2430,Z7587,Z2430,Z2430⟩,(R u69 Z4012 69),(R Z5113 u124 124)⟩,⟨⟨(R Z1389 u92 92),Z6832,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2680,(R Z7825 u116 116),Z2680,Z2680⟩,(R u69 Z4356 69),Z5267⟩⟩,⟨⟨⟨Z519,(R Z5417 u124 124),Z519,Z519⟩,⟨Z1837,(R Z7061 u77 77),Z1837,Z1837⟩,(R (R Z3260 u125 125) u128 128),(R Z4772 u100 100)⟩,⟨⟨Z780,Z5711,Z780,Z780⟩,⟨Z2238,(R (R Z7368 u77 77) u116 116),Z2238,Z2238⟩,Z3707,Z4942⟩,⟨⟨Z1076,(R (R Z6715 u70 70) u77 77),Z1076,Z1076⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z7663 u85 85),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,(R u69 Z4100 69),(R Z5163 u124 124)⟩,⟨⟨Z1447,(R Z6869 u101 101),Z1447,Z1447⟩,(R u62 (R u54 Z2777 54) 62),(R (R u69 Z4488 69) u100 100),Z5299⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5325 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z6926 u70 70) u77 77) u101 101),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,(R (R Z2875 u87 87) u103 103),(R u69 Z4608 69)⟩,⟨⟨Z573,(R Z5501 u124 124),Z573,Z573⟩,⟨(R u7 Z1996 7),(R Z7168 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3390,Z4807⟩,⟨⟨Z942,Z5768,Z942,Z942⟩,⟨Z2260,Z7463,Z2260,Z2260⟩,Z3823,Z5058⟩,⟨⟨(R u32 Z1197 32),Z6759,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2620,Z7769,Z2620,Z2620⟩,(R u69 Z4200 69),Z5205⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5369,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R Z6973 u70 70) u85 85),(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,(R u121 Z2962 121),(R u69 Z4684 69)⟩,⟨⟨(R Z620 u5 5),(R Z5659 u100 100),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u121 Z2115 121),Z7261,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3471,Z4863⟩,⟨⟨Z980,Z5803,Z980,Z980⟩,⟨(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),(R Z7520 u116 116),(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125)⟩,Z3882,Z5084⟩,⟨⟨(R (R Z1313 u30 30) u58 58),Z6793,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2664 u116 116),(R Z7796 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R u69 Z4284 69),(R Z5249 u100 100)⟩⟩,⟨⟨⟨Z479,Z5391,Z479,Z479⟩,⟨Z1825,(R Z7033 u70 70),Z1825,Z1825⟩,(R u121 Z3059 121),Z4745⟩,⟨⟨(R u7 Z719 7),(R Z5686 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z2210,(R Z7303 u77 77),Z2210,Z2210⟩,Z3596,(R Z4899 u124 124)⟩,⟨⟨(R (R Z1020 u92 92) u116 116),Z5842,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R Z2450 u79 79),Z7623,(R Z2450 u79 79),(R Z2450 u79 79)⟩,(R u69 Z4028 69),(R Z5132 u100 100)⟩,⟨⟨(R u32 (R u28 Z1395 28) 32),Z6848,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2684,(R Z7833 u101 101),Z2684,Z2684⟩,(R u69 Z4380 69),Z5274⟩⟩,⟨⟨⟨(R (R Z543 u67 67) u73 73),(R Z5447 u100 100),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨Z1879,Z7069,Z1879,Z1879⟩,Z3322,Z4778⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z5717,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z2242,(R Z7392 u77 77),Z2242,Z2242⟩,Z3715,(R Z4950 u124 124)⟩,⟨⟨(R u54 Z1086 54),(R Z6722 u70 70),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2507,(R Z7678 u85 85),Z2507,Z2507⟩,(R (R u69 Z4116 69) u124 124),(R Z5176 u124 124)⟩,⟨⟨(R (R (R Z1499 u77 77) u85 85) u125 125),(R Z6879 u116 116),(R (R (R Z1499 u77 77) u85 85) u125 125),(R (R (R Z1499 u77 77) u85 85) u125 125)⟩,(R u62 (R u54 Z2786 54) 62),(R (R u69 Z4504 69) u100 100),(R Z5305 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z163,(R Z5338 u124 124),Z163,Z163⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z6937 u70 70),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2914,(R u69 Z4628 69)⟩,⟨⟨Z579,(R (R Z5530 u100 100) u124 124),Z579,Z579⟩,⟨Z2047,Z7193,Z2047,Z2047⟩,Z3425,(R Z4824 u124 124)⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u87 87),Z5776,(R (R (R Z966 u67 67) u81 81) u87 87),(R (R (R Z966 u67 67) u81 81) u87 87)⟩,⟨Z2272,(R Z7475 u101 101),Z2272,Z2272⟩,Z3840,Z5069⟩,⟨⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z6764 u77 77),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2635,Z7775,Z2635,Z2635⟩,(R u69 Z4224 69),Z5211⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5374,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1791,(R Z6983 u70 70),Z1791,Z1791⟩,(R u57 Z3020 57),(R u69 Z4700 69)⟩,⟨⟨Z654,(R Z5666 u100 100),Z654,Z654⟩,⟨(R (R Z2159 u46 46) u58 58),Z7267,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3503,Z4875⟩,⟨⟨(R u28 Z985 28),(R Z5816 u124 124),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2402,Z7561,Z2402,Z2402⟩,(R u69 Z3976 69),(R Z5090 u100 100)⟩,⟨⟨Z1341,Z6807,Z1341,Z1341⟩,⟨Z2671,(R Z7801 u116 116),Z2671,Z2671⟩,(R u69 Z4296 69),(R Z5255 u100 100)⟩⟩,⟨⟨⟨(R (R Z488 u66 66) u73 73),Z5398,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨Z1829,Z7046,Z1829,Z1829⟩,Z3231,(R Z4749 u124 124)⟩,⟨⟨(R u7 Z725 7),(R Z5694 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2220,(R (R Z7334 u77 77) u85 85),Z2220,Z2220⟩,Z3619,(R Z4919 u124 124)⟩,⟨⟨Z1030,Z5856,Z1030,Z1030⟩,⟨Z2454,(R Z7634 u85 85),Z2454,Z2454⟩,(R u69 Z4048 69),Z5141⟩,⟨⟨(R u28 Z1404 28),(R Z6854 u116 116),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u54 Z2723 54),(R Z7839 u101 101),(R u54 Z2723 54),(R u54 Z2723 54)⟩,(R u69 Z4408 69),(R Z5283 u124 124)⟩⟩,⟨⟨⟨Z548,Z5458,Z548,Z548⟩,⟨Z1924,Z7075,Z1924,Z1924⟩,Z3351,Z4785⟩,⟨⟨(R u1 Z823 1),Z5739,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2247,Z7419,Z2247,Z2247⟩,Z3735,Z5006⟩,⟨⟨(R u7 Z1132 7),Z6735,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2538 121),(R Z7684 u85 85),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R (R u69 Z4144 69) u100 100),Z5184⟩,⟨⟨(R u126 (R u94 Z1544 94) 126),(R Z6892 u70 70),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R u62 (R u54 Z2792 54) 62),(R u69 Z4532 69),(R Z5310 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5317,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u32 Z1557 32),(R Z6913 u70 70),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2839,(R u69 Z4560 69)⟩,⟨⟨(R u28 Z556 28),(R Z5486 u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R (R Z1973 u70 70) u101 101) u118 118),Z7096,(R (R (R Z1973 u70 70) u101 101) u118 118),(R (R (R Z1973 u70 70) u101 101) u118 118)⟩,Z3375,Z4793⟩,⟨⟨Z905,Z5747,Z905,Z905⟩,⟨Z2253,Z7440,Z2253,Z2253⟩,Z3757,Z5038⟩,⟨⟨(R u7 Z1143 7),Z6743,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2596,Z7707,Z2596,Z2596⟩,(R u69 Z4168 69),(R Z5190 u124 124)⟩⟩,⟨⟨⟨Z265,(R Z5356 u100 100),Z265,Z265⟩,⟨Z1723,(R Z6943 u70 70),Z1723,Z1723⟩,(R u57 Z2941 57),(R u69 Z4648 69)⟩,⟨⟨Z590,(R Z5570 u124 124),Z590,Z590⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z7229 u85 85),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z3445,(R (R Z4847 u100 100) u124 124)⟩,⟨⟨Z973,Z5790,Z973,Z973⟩,⟨(R (R Z2292 u100 100) u124 124),Z7497,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3862,Z5074⟩,⟨⟨(R u57 Z1248 57),Z6784,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2657,(R (R Z7785 u101 101) u116 116),Z2657,Z2657⟩,(R (R u69 Z4248 69) u124 124),Z5221⟩⟩,⟨⟨⟨Z447,Z5382,Z447,Z447⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z7005 u70 70),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,(R u57 Z3032 57),(R (R u69 Z4724 69) u124 124)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5673 u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z2177,(R Z7290 u116 116),Z2177,Z2177⟩,Z3545,Z4885⟩,⟨⟨(R u28 Z990 28),(R Z5826 u124 124),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2417,(R Z7577 u85 85),Z2417,Z2417⟩,(R u69 Z3996 69),Z5097⟩,⟨⟨Z1379,(R Z6822 u85 85),Z1379,Z1379⟩,⟨Z2677,Z7814,Z2677,Z2677⟩,(R u69 Z4312 69),Z5264⟩⟩,⟨⟨⟨Z514,(R Z5410 u124 124),Z514,Z514⟩,⟨Z1834,(R (R Z7056 u77 77) u85 85),Z1834,Z1834⟩,Z3257,Z4761⟩,⟨⟨(R u32 Z772 32),(R Z5702 u100 100),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z2233,(R (R Z7364 u77 77) u101 101),Z2233,Z2233⟩,Z3658,(R Z4935 u124 124)⟩,⟨⟨(R Z1046 u5 5),(R Z5868 u124 124),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2487,(R Z7656 u85 85),Z2487,Z2487⟩,(R u69 Z4084 69),Z5148⟩,⟨⟨(R u32 (R u28 Z1412 28) 32),Z6864,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R (R (R (R Z2769 u85 85) u101 101) u118 118) u125 125),Z7850,(R (R (R (R Z2769 u85 85) u101 101) u118 118) u125 125),(R (R (R (R Z2769 u85 85) u101 101) u118 118) u125 125)⟩,(R (R u69 Z4476 69) u100 100),Z5295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5322,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1592,(R (R Z6923 u70 70) u77 77),Z1592,Z1592⟩,Z2856,(R u69 Z4588 69)⟩,⟨⟨(R u28 Z563 28),Z5496,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u7 Z1992 7),Z7141,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3384,Z4798⟩,⟨⟨Z917,Z5758,Z917,Z917⟩,⟨Z2257,Z7457,Z2257,Z2257⟩,Z3764,(R Z5045 u124 124)⟩,⟨⟨(R u7 Z1149 7),Z6755,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7722 u101 101),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,(R (R u69 Z4184 69) u124 124),Z5202⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5363,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R Z1759 u97 97) u100 100),(R Z6960 u70 70),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,(R u121 Z2956 121),(R u69 Z4672 69)⟩,⟨⟨(R Z597 u92 92),(R Z5586 u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u57 Z2089 57),Z7247,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3454,Z4860⟩,⟨⟨Z977,Z5797,Z977,Z977⟩,⟨Z2310,(R (R Z7510 u85 85) u116 116),Z2310,Z2310⟩,Z3875,Z5079⟩,⟨⟨(R (R Z1282 u73 73) u81 81),Z6789,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R Z2661 u116 116),(R Z7792 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R u69 Z4272 69),Z5234⟩⟩,⟨⟨⟨Z458,(R Z5388 u124 124),Z458,Z458⟩,⟨Z1822,(R (R Z7029 u70 70) u116 116),Z1822,Z1822⟩,(R u121 Z3056 121),Z4736⟩,⟨⟨(R u7 Z710 7),(R Z5679 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7299 u77 77),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3591,Z4891⟩,⟨⟨Z1008,Z5839,Z1008,Z1008⟩,⟨Z2433,Z7597,Z2433,Z2433⟩,(R u69 Z4016 69),Z5114⟩,⟨⟨(R Z1390 u92 92),Z6834,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2681,Z7827,Z2681,Z2681⟩,(R (R u69 Z4364 69) u124 124),Z5270⟩⟩,⟨⟨⟨Z529,Z5425,Z529,Z529⟩,⟨Z1838,(R (R Z7062 u77 77) u101 101),Z1838,Z1838⟩,(R (R Z3261 u125 125) u128 128),Z4773⟩,⟨⟨Z797,Z5712,Z797,Z797⟩,⟨Z2239,(R (R Z7383 u77 77) u101 101),Z2239,Z2239⟩,Z3708,Z4944⟩,⟨⟨Z1077,(R Z6716 u70 70),Z1077,Z1077⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7669 u85 85),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R u69 Z4104 69),Z5168⟩,⟨⟨Z1461,Z6874,Z1461,Z1461⟩,(R u62 (R u54 Z2780 54) 62),(R (R u69 Z4492 69) u100 100),Z5300⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5326,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R Z6928 u70 70) u77 77),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,(R (R Z2876 u87 87) u103 103),(R (R u69 Z4616 69) u124 124)⟩,⟨⟨Z574,(R Z5504 u124 124),Z574,Z574⟩,⟨Z2030,(R Z7179 u77 77),Z2030,Z2030⟩,Z3415,(R Z4811 u124 124)⟩,⟨⟨Z943,(R Z5772 u124 124),Z943,Z943⟩,⟨Z2261,Z7469,Z2261,Z2261⟩,Z3824,Z5062⟩,⟨⟨Z1205,Z6760,Z1205,Z1205⟩,⟨Z2623,Z7771,Z2623,Z2623⟩,(R (R u69 Z4208 69) u100 100),(R Z5206 u124 124)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5370,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R (R Z6976 u70 70) u85 85) u101 101),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u121 Z2963 121),(R (R u69 Z4688 69) u124 124)⟩,⟨⟨(R Z621 u5 5),(R (R Z5661 u100 100) u124 124),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u121 Z2121 121),Z7262,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3491,(R Z4866 u124 124)⟩,⟨⟨(R u28 Z981 28),Z5807,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),Z7531,(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125)⟩,Z3885,(R Z5086 u124 124)⟩,⟨⟨(R u94 Z1320 94),Z6795,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2667,(R Z7797 u101 101),Z2667,Z2667⟩,Z4285,(R Z5251 u100 100)⟩⟩,⟨⟨⟨Z482,(R Z5395 u124 124),Z482,Z482⟩,⟨Z1826,Z7038,Z1826,Z1826⟩,(R u121 Z3060 121),Z4746⟩,⟨⟨(R u7 Z720 7),(R Z5687 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2212,(R Z7304 u77 77),Z2212,Z2212⟩,Z3609,(R Z4903 u124 124)⟩,⟨⟨(R (R Z1021 u92 92) u116 116),(R Z5852 u124 124),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R (R Z2451 u79 79) u103 103),Z7627,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,(R u69 Z4032 69),(R Z5133 u100 100)⟩,⟨⟨(R u32 (R u28 Z1399 28) 32),Z6849,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2685,(R (R Z7835 u101 101) u116 116),Z2685,Z2685⟩,(R u69 Z4392 69),(R Z5275 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R Z5448 u100 100),(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨Z1885,(R Z7070 u85 85),Z1885,Z1885⟩,Z3323,Z4781⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),Z5726,(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨Z2243,(R (R Z7393 u77 77) u116 116),Z2243,Z2243⟩,Z3716,(R Z4964 u124 124)⟩,⟨⟨Z1088,(R (R Z6729 u70 70) u116 116),Z1088,Z1088⟩,⟨(R u57 Z2509 57),(R (R Z7680 u85 85) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R u69 Z4124 69),Z5178⟩,⟨⟨(R u126 (R u94 Z1533 94) 126),Z6880,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R u62 (R u54 Z2787 54) 62),(R (R (R u69 Z4508 69) u100 100) u124 124),Z5307⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z5352 u100 100),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z6938 u70 70),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),(R u69 Z4632 69)⟩,⟨⟨Z581,(R Z5540 u124 124),Z581,Z581⟩,⟨Z2070,Z7198,Z2070,Z2070⟩,Z3427,Z4825⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R Z5777 u124 124),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨Z2275,Z7483,Z2275,Z2275⟩,Z3854,Z5070⟩,⟨⟨(R (R (R Z1233 u72 72) u87 87) u96 96),(R Z6770 u77 77),(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨Z2651,Z7777,Z2651,Z2651⟩,(R u69 Z4232 69),Z5216⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5375,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R Z6988 u70 70),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩,(R u57 Z3021 57),(R (R u69 Z4704 69) u124 124)⟩,⟨⟨Z657,(R Z5668 u100 100),Z657,Z657⟩,⟨(R (R Z2161 u46 46) u58 58),Z7273,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3505,Z4876⟩,⟨⟨Z986,Z5817,Z986,Z986⟩,⟨Z2404,(R Z7562 u116 116),Z2404,Z2404⟩,(R u69 Z3984 69),Z5091⟩,⟨⟨(R u28 Z1346 28),Z6814,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2672,(R Z7804 u101 101),Z2672,Z2672⟩,(R u69 Z4300 69),(R (R Z5256 u100 100) u124 124)⟩⟩,⟨⟨⟨(R (R Z490 u66 66) u73 73),(R Z5401 u124 124),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨Z1830,Z7049,Z1830,Z1830⟩,(R (R Z3232 u61 61) u64 64),Z4750⟩,⟨⟨Z758,(R Z5695 u100 100),Z758,Z758⟩,⟨Z2222,(R Z7349 u77 77),Z2222,Z2222⟩,Z3620,Z4930⟩,⟨⟨Z1032,Z5857,Z1032,Z1032⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7639 u85 85),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,(R u69 Z4052 69),Z5142⟩,⟨⟨(R u32 (R u28 Z1405 28) 32),Z6856,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u54 Z2729 54),(R Z7844 u116 116),(R u54 Z2729 54),(R u54 Z2729 54)⟩,(R u69 Z4412 69),Z5286⟩⟩,⟨⟨⟨(R u28 Z549 28),(R Z5462 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1931,(R Z7076 u101 101),Z1931,Z1931⟩,Z3353,(R Z4787 u100 100)⟩,⟨⟨Z864,Z5740,Z864,Z864⟩,⟨Z2248,(R Z7421 u116 116),Z2248,Z2248⟩,Z3739,Z5013⟩,⟨⟨(R u7 Z1135 7),Z6737,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2544 121),(R (R Z7685 u85 85) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R u69 Z4148 69),(R Z5185 u124 124)⟩,⟨⟨(R u126 (R u94 Z1545 94) 126),(R Z6894 u70 70),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2825,(R u69 Z4540 69),(R Z5312 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15723 ok15723)
