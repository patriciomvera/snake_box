import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s31944 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391829) (lf 999890383721447462) (lf 90117)) (node (lf 15235063971) (lf 8043735265026314502172) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 8412634134196832010298) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497435301) (lf 7010456383720266088468) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81000834017446539126980612) (lf 85771235885084) (lf 999906876395864132) (lf 81000834017446539126980612)) (node (lf 12550758563) (lf 1116994970222805032) (lf 12550758563) (lf 12550758563)) (node (lf 1495239061920104516) (lf 9150611993433217990732) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175177957) (lf 7969687076654419230742) (lf 16175177957) (lf 16175177957))) (node (node (lf 3557007381) (lf 116553870131211) (lf 3557007381) (lf 3557007381)) (node (lf 16174686381) (lf 8412553061706957799468) (lf 16174686381) (lf 16174686381)) (node (lf 6107603027) (lf 1117018059967332448) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 8781623039076013375510) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043618171440365453450) (lf 119855828156506) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548469) (lf 1035926877187522612) (lf 1548469) (lf 1548469)) (node (lf 1558297154224275482) (lf 7969687071156861091852) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3440925) (lf 7305658340891777351716) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204359) (lf 3342687) (lf 8191246178216592326704) (lf 1204359)) (node (lf 99517413499013) (lf 1080949679992864796) (lf 99517413499013) (lf 99517413499013)) (node (lf 127007083520195) (lf 9150611983537613340730) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526599) (lf 6789140490831622602772) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187979) (lf 116557561364520) (lf 999913473465630800) (lf 1187979)) (node (lf 130303739125901) (lf 1080976068271767592) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 981901275455766612) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911055) (lf 7231862349700968775702) (lf 16040911055) (lf 16040911055))) (node (node (lf 7822230220957683957892) (lf 102263910219834) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387139475112869908) (lf 1026915279752052780) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 121510330785941) (lf 1103490770289606676) (lf 121510330785941) (lf 121510330785941)) (node (lf 1810621) (lf 7969786158045244817434) (lf 1810621) (lf 1810621))) (node (node (lf 103914386186389) (lf 136348502573176) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819341489) (lf 102261024309302) (lf 12819341489) (lf 12819341489)) (node (lf 14832853205) (lf 7305658327697637818380) (lf 14832853205) (lf 14832853205)) (node (lf 3375405) (lf 792723701350400036) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483134469) (lf 3309935) (lf 8191237175415384080440) (lf 2483134469)) (node (lf 10847144907794660253730) (lf 954857684640038952) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 5973286981) (lf 981894676372734024) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243881) (lf 7969759133148945661972) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 139277) (lf 94567328907308) (lf 139277) (lf 139277)) (node (lf 3288719399) (lf 1117012562409111592) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 1035947767908483158) (lf 7449731143) (lf 7449731143)) (node (lf 132507124760752) (lf 7674638250666331865110) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 3825475607) (lf 1026932874287022156) (lf 3825475607) (lf 3825475607)) (node (lf 93696104730989123407855654) (lf 837768490630168628) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 6051198665889813790732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 7969732118148251156512) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 6641602571436743295004) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 1035944469373550646) (lf 5033730115) (lf 5033730115)) (node (lf 105784551419033653416149022) (lf 7674674273965792755724) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408183) (lf 1071946878650482724) (lf 3408183) (lf 3408183)))) (node (node (node (lf 598033) (lf 85764591550475) (lf 1071957873766760504) (lf 598033)) (node (lf 57727649128485) (lf 102258474139688) (lf 57727649128485) (lf 57727649128485)) (node (lf 99739700883462732043010058) (lf 1117002667207360584) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040960203) (lf 7674728321559367811092) (lf 16040960203) (lf 16040960203))) (node (node (lf 936845490254913676) (lf 98965375336500) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819226791) (lf 136347898544168) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 131949851967574) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 7305793441184017317910) (lf 1859795) (lf 1859795))) (node (node (lf 50031738724379) (lf 119855827861590) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 900818887963639860) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 6124994649384040972300) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326221) (lf 7674728328156437577760) (lf 3326221) (lf 3326221))) (node (node (lf 14966841503) (lf 954848888547098652) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 126450683084854) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876195) (lf 5682272796012252938260) (lf 1876195) (lf 1876195)) (node (lf 3260743) (lf 828753597881057318) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155659) (lf 3539285) (lf 972870984980430890) (lf 155659)) (node (lf 12013887651) (lf 9150539909450900865052) (lf 12013887651) (lf 12013887651)) (node (lf 8412670170696942895236) (lf 9150539925943575281722) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074083391570215076) (lf 6272613642368306118676) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 95118293049477) (lf 85771236130844) (lf 7969930297422576746566) (lf 95118293049477)) (node (lf 26941055131661) (lf 109956934729768) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323595) (lf 1080976069211586636) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906676909) (lf 6125039690877872898070) (lf 15906676909) (lf 15906676909))) (node (node (lf 46732801187861) (lf 119852807667723) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 7822338316140471222316) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 1117024657037197408) (lf 14295916691) (lf 14295916691)) (node (lf 16645021926) (lf 6272613645666841002010) (lf 16645021926) (lf 16645021926))) (node (node (lf 18143888236557) (lf 126450683084811) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058205) (lf 8412697181293080428596) (lf 12685058205) (lf 12685058205)) (node (lf 122610379350171) (lf 6272613637970259607564) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195173) (lf 8191102056431446442020) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3424613) (lf 8781623053369664536624) (lf 1335435)) (node (lf 810742502000967812) (lf 8855464061865049227292) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8486430125394151096454) (lf 8855355999663247949896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720846534) (lf 7674584206371291693076) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695889) (lf 9060483112) (lf 1071978764487688286) (lf 1695889)) (node (lf 103915728511117) (lf 116554675683368) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132620) (lf 1117009263874277460) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856913489) (lf 6494001593950499291158) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3691241495) (lf 102263910547514) (lf 3691241495) (lf 3691241495)) (node (lf 101716973740197) (lf 1026915279752134700) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307415701) (lf 1103483074916057126) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438225983) (lf 7674674281662374150170) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 103914654638229) (lf 810733698323644444) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819243169) (lf 954873077803057206) (lf 12819243169) (lf 12819243169)) (node (lf 14832803997) (lf 8781397853597086302220) (lf 14832803997) (lf 14832803997)) (node (lf 3178801) (lf 7969849213937586257956) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 3391859) (lf 7969885253729721565240) (lf 11074117765)) (node (lf 95668720124038) (lf 1116987273641295912) (lf 95668720124038) (lf 95668720124038)) (node (lf 7047094345) (lf 1080973869248675912) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642341) (lf 792714905257377812) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 270353) (lf 94567329153068) (lf 270353) (lf 270353)) (node (lf 4228243499) (lf 131948912312360) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 125351037239382) (lf 14966989007) (lf 14966989007)) (node (lf 974899) (lf 7010591492808599076886) (lf 974899) (lf 974899))) (node (node (lf 270357) (lf 116557292945492) (lf 270357) (lf 270357)) (node (lf 31339772813353) (lf 98962489393204) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348821) (lf 6789068428839538032652) (lf 53332287348821) (lf 53332287348821)) (node (lf 3383707) (lf 7674593220167616217120) (lf 3383707) (lf 3383707))) (node (node (lf 4228112407) (lf 810733698457960476) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 119852807929910) (lf 13356277955) (lf 13356277955)) (node (lf 122610177917086) (lf 7969849200743446724620) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440955) (lf 7305703377987562766374) (lf 3440955) (lf 3440955)))) (node (node (node (lf 106507) (lf 85765531074571) (lf 972881980096708670) (lf 106507)) (node (lf 7046832169) (lf 119852807667752) (lf 7046832169) (lf 7046832169)) (node (lf 120410416455883) (lf 9150539935839179931724) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040878251) (lf 7969885233938512265236) (lf 16040878251) (lf 16040878251))) (node (node (lf 10134659219) (lf 98962489376779) (lf 10134659219) (lf 10134659219)) (node (lf 26941189365801) (lf 7822230229749414133804) (lf 26941189365801) (lf 26941189365801)) (node (lf 132505178595529) (lf 1080983764853325914) (lf 132505178595529) (lf 132505178595529)) (node (lf 2040053) (lf 882787997316579350) (lf 2040053) (lf 2040053))) (node (node (lf 87421711769747) (lf 6443155467) (lf 87421711769747) (lf 87421711769747)) (node (lf 1414162721943142426) (lf 918833286473154612) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510288969) (lf 7010438364923710062604) (lf 6510288969) (lf 6510288969)) (node (lf 3293455) (lf 8191246169420499304480) (lf 3293455) (lf 3293455))) (node (node (lf 10625756950164884652048) (lf 7822257242551085383708) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907571876035) (lf 1080989262411497526) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007363) (lf 6272568606372032331796) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 855775195645329446) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548899) (lf 3490135) (lf 8191183127821809025072) (lf 548899)) (node (lf 29140078370853) (lf 1026906483659030556) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687899719) (lf 1080966172667199546) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616135) (lf 7305631310497920057364) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7526974222789667537028) (lf 9060139048) (lf 8191327255104513048646) (lf 7526974222789667537028)) (node (lf 1351104630041640972) (lf 1080973869248479272) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 112713566560397) (lf 1026937269984608340) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584177088541540430) (lf 7674566193072293806102) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 99516339626117) (lf 9328918582) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550840499) (lf 918828890439909420) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522516036) (lf 9150621013826612281444) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905775325369) (lf 8191075029336124031002) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1279039888305635348) (lf 136348770959456) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 69823216705591) (lf 1080962874132398132) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245066907) (lf 6125057699778824273932) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 7969759141945038684196) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597603) (lf 3359079) (lf 7453340390867895566392) (lf 1597603)) (node (lf 8412526040113556504708) (lf 9150666010240467468316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 954873078608461896) (lf 1646665) (lf 1646665)) (node (lf 1108016365720617126) (lf 6494001592850987663380) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1302663) (lf 9060728872) (lf 1302663) (lf 1302663)) (node (lf 6936768500368374268044) (lf 116556688949288) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465227) (lf 1026937271729553492) (lf 5436465227) (lf 5436465227)) (node (lf 62129454063665) (lf 7674593214670058078230) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 86871553228934) (lf 109957605818379) (lf 86871553228934) (lf 86871553228934)) (node (lf 9002857885867424759972) (lf 8855464070661142249516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9002984002601856041108) (lf 1103490773510832196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 991345) (lf 882790196339834906) (lf 991345) (lf 991345))) (node (node (lf 121506572181645) (lf 85767678656540) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416589985) (lf 1117002666804314166) (lf 12416589985) (lf 12416589985)) (node (lf 53332690034775) (lf 8191120057635816423436) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309873) (lf 882795693897973796) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 7674755362948341383224) (lf 13221798021)) (node (lf 1035923583015338118) (lf 954862082686615592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311039013063) (lf 8855464086054305038408) (lf 119311039013063) (lf 119311039013063)) (node (lf 66527500738601) (lf 7674674278363839266836) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5436088337) (lf 837768496066019380) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 1080989262411497512) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 8456503382) (lf 16040714443) (lf 16040714443)) (node (lf 1666396739890462770) (lf 8191183113528157863958) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 466977) (lf 981901276328181844) (lf 466977) (lf 466977)) (node (lf 66524279136297) (lf 1116991671687888948) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769431) (lf 7453151215494289850380) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260681) (lf 7969786161343779700768) (lf 3260681) (lf 3260681))) (node (node (lf 10805829783) (lf 810733700605444124) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 131948912230454) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 891789699013197836) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244351) (lf 792724800862027814) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1155211) (lf 918820095219302428) (lf 891820485338775620) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 131948911968296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698537163) (lf 1035940071327055948) (lf 14698537163) (lf 14698537163)) (node (lf 130857723248810) (lf 936830093333495828) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 10403111059) (lf 1080962874132037643) (lf 10403111059) (lf 10403111059)) (node (lf 91882494582086001678942224) (lf 954857684640120876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080978823360118984) (lf 9150612001129799385178) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2023543) (lf 891795196571336726) (lf 2023543) (lf 2023543))) (node (node (lf 120407060603027) (lf 131950455947350) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844221082) (lf 8412670159695316156468) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564360392) (lf 7969669056758351577100) (lf 14564360392) (lf 14564360392)) (node (lf 3408153) (lf 8191327234213792120864) (lf 3408153) (lf 3408153))) (node (node (lf 1335331) (lf 837755301054070812) (lf 1335331) (lf 1335331)) (node (lf 117111747322053) (lf 1117024657037197366) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 7674521155976508391444) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 7969885243834116915238) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 855780693203468336) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 85770363387932) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027736546106405347394) (lf 1080966172667281466) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 61029808136231) (lf 720657311219318804) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 109960223064104) (lf 8191291228506517274698) (lf 647185)) (node (lf 130304007577771) (lf 112155958018088) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 981901273442500692) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194343) (lf 6125057705276382412822) (lf 16175194343) (lf 16175194343))) (node (node (lf 810733704834072708) (lf 9329164342) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550824083) (lf 8486457131592242069548) (lf 12550824083) (lf 12550824083)) (node (lf 121510599237843) (lf 1117018060370149476) (lf 121510599237843) (lf 121510599237843)) (node (lf 136905573990584) (lf 7969732114849716273178) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 88521223397525) (lf 1080989262411497483) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325103) (lf 9150666023434607001652) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253867162) (lf 738667311682322444) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3457321) (lf 7010555471708161441828) (lf 3457321) (lf 3457321)))) (node (node (node (lf 172037) (lf 3342697) (lf 8781505964177399201848) (lf 172037)) (node (lf 30239724216359) (lf 94561624227880) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286983) (lf 109957605933128) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498697) (lf 747678908983590932) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695903) (lf 918828887084204043) (lf 1695903) (lf 1695903)) (node (lf 8707709974640019669132) (lf 136347495612456) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302214727) (lf 1080980467258097748) (lf 5302214727) (lf 5302214727)) (node (lf 132507057660081) (lf 6494019608349008805910) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214780949) (lf 109960223506504) (lf 2214780949) (lf 2214780949)) (node (lf 34638441930791) (lf 1035922480751755308) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775721031) (lf 134704670769240) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 6125057710773940551712) (lf 3195139) (lf 3195139))) (node (node (lf 8117414155484147122316) (lf 1035913683047612444) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 104465954111648) (lf 112158642372662) (lf 104465954111648) (lf 104465954111648)) (node (lf 69825498701855) (lf 792710507210866700) (lf 69825498701855) (lf 69825498701855)) (node (lf 3473717) (lf 936838889426518052) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1630343) (lf 3219847) (lf 8781587028970692018232) (lf 1630343)) (node (lf 57727649128487) (lf 1026919677798285352) (lf 57727649128487) (lf 57727649128487)) (node (lf 118760746303684) (lf 9150620998433449492552) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129453998121) (lf 8781478922788425629716) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14026940557) (lf 954862082686615563) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 1117019159478976552) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 125352782102614) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 7674701301061115166742) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 1026937272333533268) (lf 1269787) (lf 1269787)) (node (lf 8120639541) (lf 837768493180338228) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 666609717644263436) (lf 8120901719) (lf 8120901719)) (node (lf 3195149) (lf 8191183119025716002848) (lf 3195149) (lf 3195149))) (node (node (lf 12819095707) (lf 8855247889082935050268) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 1026940568519524406) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 7969930265536739541004) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 7453313359374526644262) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 85771235803164) (lf 8191291225207982391364) (lf 1155085)) (node (lf 11745468587) (lf 954865381221548072) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921925) (lf 1035940071327137868) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974509) (lf 6051225692985136201750) (lf 1974509) (lf 1974509))) (node (node (lf 14161240211) (lf 102263909990454) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 1116987273641377836) (lf 11879702701) (lf 11879702701)) (node (lf 1080978823360086160) (lf 1080983765792981082) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8121147447) (lf 936831192845123606) (lf 8121147447) (lf 8121147447))) (node (node (lf 120409073868947) (lf 9329164374) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548475) (lf 954862085505450036) (lf 1548475) (lf 1548475)) (node (lf 136354006204616) (lf 6125012663782550487052) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277083) (lf 6272640672762163413028) (lf 3277083) (lf 3277083))) (node (node (lf 6644097059) (lf 9150485866255372320796) (lf 6644097059) (lf 6644097059)) (node (lf 125907571875973) (lf 900822185827434554) (lf 125907571875973) (lf 125907571875973)) (node (lf 13134550210374361710628) (lf 6125012668180596998164) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3244369) (lf 936839988938145830) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 8781650069469870669862) (lf 155653)) (node (lf 11476983971) (lf 8412670146501176623132) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167502018) (lf 9150503897146556252218) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099008066820260036) (lf 7969687075554907602964) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 95118293082253) (lf 1026906486276390940) (lf 7674755370644922777670) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 102263037575208) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495239061920104460) (lf 9150621000632472748108) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175177933) (lf 8191048005539336503318) (lf 16175177933) (lf 16175177933))) (node (node (lf 5704491029) (lf 116557561364534) (lf 5704491029) (lf 5704491029)) (node (lf 132503030833297) (lf 9150422824656682041388) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107619411) (lf 125352782102624) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 999881587628425238) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618172539877081226) (lf 119856096591962) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548461) (lf 1080962874132316212) (lf 1548461) (lf 1548461)) (node (lf 1558297154224209946) (lf 8191048000041778364428) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3490077) (lf 7453232293481722200100) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335431) (lf 3514795) (lf 7969930285327948841008) (lf 1335431)) (node (lf 125906229502117) (lf 1116978477548699676) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007486189767) (lf 1080966173606936634) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805726941383) (lf 7010501419716539875348) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187975) (lf 9060401192) (lf 1071971067906293840) (lf 1187975)) (node (lf 103915728511141) (lf 1117004865827602472) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132676) (lf 1026937269984690260) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911023) (lf 7969732112650693017622) (lf 16040911023) (lf 16040911023))) (node (node (lf 954862087519248516) (lf 102263910301754) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11363446580124630417428) (lf 1035922479141011500) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 117112149942421) (lf 1103489670912180246) (lf 117112149942421) (lf 117112149942421)) (node (lf 134156258083004) (lf 7010591495007622332442) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 121506572230805) (lf 136347898544139) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819341473) (lf 1080966172666970166) (lf 12819341473) (lf 12819341473)) (node (lf 14832853197) (lf 7453232280287582666764) (lf 14832853197) (lf 14832853197)) (node (lf 3440941) (lf 8781442902787499622436) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630618117) (lf 3342703) (lf 882806689014251576) (lf 4630618117)) (node (lf 10847144912192706764834) (lf 94563771711528) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 7047028805) (lf 981894678385999944) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755017) (lf 6789194534027151147028) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2214731789) (lf 1026915282100977708) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 119855223881768) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 1080983764853276758) (lf 7449862223) (lf 7449862223)) (node (lf 132506990543024) (lf 7969786155846221561878) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 5972959255) (lf 1026932871938015243) (lf 5972959255) (lf 5972959255)) (node (lf 93696104730989123407855638) (lf 900818886352879668) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511405016791359471638) (lf 6124985642184786214924) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3350935) (lf 738678306798600224) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 7822194192156302082076) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 1080980466318344246) (lf 5033746499) (lf 5033746499)) (node (lf 14967062734) (lf 8191183108030599725068) (lf 14967062734) (lf 14967062734)) (node (lf 3424567) (lf 6789167522324991524902) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598057) (lf 85771235426332) (lf 7969885257028256448574) (lf 598057)) (node (lf 3825541157) (lf 112155286749224) (lf 3825541157) (lf 3825541157)) (node (lf 12175202411205714526218) (lf 954875277631717452) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040960171) (lf 7969876226739257507860) (lf 16040960171) (lf 16040960171))) (node (node (lf 1204243) (lf 981883680853491723) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 810742494550982700) (lf 16040452263) (lf 16040452263)) (node (lf 101553901283135817486237712) (lf 136347898544214) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859763) (lf 7453367393773962166294) (lf 1859763) (lf 1859763))) (node (node (lf 85231410240267290920763402) (lf 119852807929867) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 8486403092794760036404) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385289) (lf 6272568601973985820684) (lf 5973385289) (lf 5973385289)) (node (lf 3162383) (lf 882793494874718240) (lf 3162383) (lf 3162383))) (node (node (lf 8191210140627843104918) (lf 85767678771228) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042054213) (lf 131948912312374) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 5903633724897170210836) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 8781478932684030279718) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286731) (lf 3359063) (lf 7305739412282139934768) (lf 286731)) (node (lf 15235113123) (lf 954848891365916700) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 954865384040333370) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820014244) (lf 6493974571253223391252) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 112710479093893) (lf 98965106622504) (lf 8191291226307494019142) (lf 112710479093893)) (node (lf 24741897609229) (lf 109957605818408) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 1117004866230616140) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906480301) (lf 6789122477532624715798) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516339626131) (lf 119856096297014) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 918828888426643500) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 131949851967584) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 6789122479731647971354) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 131948912312331) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 981883683269722164) (lf 12684992669) (lf 12684992669)) (node (lf 121510733439179) (lf 6789122472035066576908) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162407) (lf 747687705076613156) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3457381) (lf 1071953475720249392) (lf 1597579)) (node (lf 1026919682631049378) (lf 9150611967044938924060) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1035937878814244998) (lf 9150503904843137646664) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1108016365720846502) (lf 7969732111551181389844) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1302667) (lf 6442778635) (lf 1302667) (lf 1302667)) (node (lf 130304007577741) (lf 1026937269984591912) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 116556689047636) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856913457) (lf 6789149499130388987926) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5838725143) (lf 918844284206678088) (lf 5838725143) (lf 5838725143)) (node (lf 101716973740181) (lf 1116987273641721900) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 1103496270263746616) (lf 121510330671253) (lf 121510330671253)) (node (lf 1040505) (lf 8191183115727181119514) (lf 1040505) (lf 1040505))) (node (node (lf 121506840682645) (lf 85765531172892) (lf 121506840682645) (lf 121506840682645)) (node (lf 12685090993) (lf 109956934729782) (lf 12685090993) (lf 12685090993)) (node (lf 14832738461) (lf 7305676342096147333132) (lf 14832738461) (lf 14832738461)) (node (lf 3211569) (lf 7674728330355460833316) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3506547) (lf 8191246182614638837816) (lf 13221601413)) (node (lf 1035923583015338118) (lf 94566456066088) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047159881) (lf 1117002666804510792) (lf 7047159881) (lf 7047159881)) (node (lf 62129454227529) (lf 7010591491709087449108) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 401425) (lf 98965106638900) (lf 401425) (lf 401425)) (node (lf 7449468971) (lf 136347495694376) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 126450683084886) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 7231952421693516349462) (lf 811091) (lf 811091))) (node (node (lf 5972959253) (lf 116554004594699) (lf 5972959253) (lf 5972959253)) (node (lf 3825655861) (lf 1026919677798301748) (lf 3825655861) (lf 3825655861)) (node (lf 48934106603593) (lf 7010429357724455305228) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178761) (lf 7969741125347505913888) (lf 3178761) (lf 3178761))) (node (node (lf 6375596055) (lf 6862999529118679597084) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 6443155510) (lf 13624713411) (lf 13624713411)) (node (lf 14966964382) (lf 7674728317161321299980) (lf 14966964382) (lf 14966964382)) (node (lf 3506491) (lf 7674638259462424887334) (lf 3506491) (lf 3506491)))) (node (node (node (lf 221195) (lf 85771235541020) (lf 7674737355146901635140) (lf 221195)) (node (lf 7046897705) (lf 6442893352) (lf 7046897705) (lf 7046897705)) (node (lf 13893214411) (lf 954875279644983372) (lf 13893214411) (lf 13893214411)) (node (lf 16040681643) (lf 891794097059708948) (lf 16040681643) (lf 16040681643))) (node (node (lf 10403094675) (lf 98965375418420) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672361) (lf 810742496698466348) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178579145) (lf 1117012562409160794) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007269) (lf 7674737329858134196246) (lf 2007269) (lf 2007269))) (node (node (lf 102815008792731) (lf 9328918614) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 918833288486420532) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120967257) (lf 7231799293808627335180) (lf 8120967257) (lf 8120967257)) (node (lf 3326223) (lf 891800694129475616) (lf 3326223) (lf 3326223))) (node (node (lf 10805829789) (lf 837755298369716252) (lf 10805829789) (lf 10805829789)) (node (lf 117111747289283) (lf 1117018059967332406) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 6789077440436839301140) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 7674728331454972461094) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 9518817198302440800260) (lf 3539287) (lf 828759095439196208) (lf 9518817198302440800260)) (node (lf 55528357437477) (lf 1035913683047989276) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687883331) (lf 1116994970223034426) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029942616103) (lf 7453205263087864905748) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7527046280383705464964) (lf 3624206347) (lf 972886378143219782) (lf 7527046280383705464964)) (node (lf 1351106279510409228) (lf 1117002666804314152) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121509793849485) (lf 1080980466318360660) (lf 121509793849485) (lf 121509793849485)) (node (lf 13503521126143398363182) (lf 7969714098252183502870) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 117108525670533) (lf 126452897726518) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170915) (lf 954857684774584364) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522515988) (lf 1035953267077333092) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905708437720) (lf 6272631660065350516762) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1279039888305635340) (lf 9060728928) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 69823216672815) (lf 1116991671688233012) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610245001371) (lf 6789140486433576091660) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 8191120070829955956772) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 7674701319752812838968) (lf 7158066364012550996100)) (node (lf 1026919682631049348) (lf 1080949680932519964) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259987013) (lf 9150539933640156676168) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870067985174806694) (lf 6789149498030877360148) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433735) (lf 8456044555) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 119852807929896) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465223) (lf 9150621005030519259220) (lf 5436465223) (lf 5436465223)) (node (lf 132507192107217) (lf 7969741119849947774998) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 86871553228934) (lf 1026930675263766600) (lf 86871553228934) (lf 86871553228934)) (node (lf 9002857885867424759956) (lf 9150611975841031946284) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 134703328591940) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 991329) (lf 936833391868379162) (lf 991329) (lf 991329))) (node (node (lf 6936696433977169445004) (lf 981870486713860124) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 104466222612656) (lf 109959619084342) (lf 104466222612656) (lf 104466222612656)) (node (lf 69825498701915) (lf 765688909446594572) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375413) (lf 7969885242734605287460) (lf 3375413) (lf 3375413)))) (node (node (node (lf 882795696851353733) (lf 3473785) (lf 7969930289725995352120) (lf 882795696851353733)) (node (lf 26940786663461) (lf 98961818288168) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311039013061) (lf 9150611991234194735176) (lf 119311039013061) (lf 119311039013061)) (node (lf 57731139051561) (lf 7969822183543728963604) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 5436219409) (lf 900818890580885556) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 1117018059967332392) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 1035953265466703958) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 828744801788035094) (lf 2023669) (lf 2023669))) (node (node (lf 729121) (lf 116557293027412) (lf 729121) (lf 729121)) (node (lf 8120639543) (lf 98964502659124) (lf 8120639543) (lf 8120639543)) (node (lf 6510288983) (lf 7674512144379207122956) (lf 6510288983) (lf 6510288983)) (node (lf 3293449) (lf 792721502327144480) (lf 3293449) (lf 3293449))) (node (node (lf 12819112095) (lf 810733701276532764) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 136347495612470) (lf 14161600707) (lf 14161600707)) (node (lf 6510338129) (lf 8781541968785162420236) (lf 6510338129) (lf 6510338129)) (node (lf 3277119) (lf 7010591501604692099110) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1269899) (lf 954848888546885643) (lf 7674755369545411149892) (lf 1269899)) (node (lf 10994466657705893576714) (lf 136347495350312) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698504387) (lf 1080976068271849548) (lf 14698504387) (lf 14698504387)) (node (lf 130857723052202) (lf 8191327227616722354196) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 12013723795) (lf 1116991672695062580) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 94563771793452) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 941365585509941392) (lf 1026940570264436826) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523817079) (lf 7674755344256643710998) (lf 8523817079) (lf 8523817079))) (node (node (lf 120409073885339) (lf 136348502523990) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844155546) (lf 8486457135990288580660) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16644776148) (lf 8191029985643268849676) (lf 16644776148) (lf 16644776148)) (node (lf 3522841) (lf 972865487422292000) (lf 3522841) (lf 3522841))) (node (node (lf 2617548835) (lf 7822320292945868685340) (lf 2617548835) (lf 2617548835)) (node (lf 125907840344261) (lf 131949851967542) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139018789) (lf 7969669061156398088212) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490125) (lf 8191246172719034187814) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 7674728336952530599984) (lf 1335429)) (node (lf 99517413499043) (lf 981870487116922908) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736550504854519879) (lf 1116994970223116346) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 108203214782563847118798918) (lf 6125057704176870785044) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 647199) (lf 109955994943499) (lf 936859780147445834) (lf 647199)) (node (lf 103915460059301) (lf 112156629106728) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301325) (lf 8412697198885266473044) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194319) (lf 6272631657866327261206) (lf 16175194319) (lf 16175194319))) (node (node (lf 954848892909928580) (lf 918836587893719098) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 837768498751226002) (lf 8855392013067104190508) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311307530437) (lf 9150666050922397696102) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007229) (lf 6789149501329412243482) (lf 2007229) (lf 2007229))) (node (node (lf 88521223397517) (lf 126452897923174) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325087) (lf 1080962875072053300) (lf 12819325087) (lf 12819325087)) (node (lf 999920078253801626) (lf 6272640659568023879692) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162411) (lf 7305703376888051138596) (lf 3162411) (lf 3162411)))) (node (node (node (lf 303109) (lf 3162479) (lf 7305793459875714990136) (lf 303109)) (node (lf 56628003282983) (lf 837764092583575592) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047028807) (lf 1080973869248593992) (lf 7047028807) (lf 7047028807)) (node (lf 57731273498665) (lf 6494019607249497178132) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695919) (lf 954857688331354156) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488437388) (lf 8456421416) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989323) (lf 1117009264277127252) (lf 6375989323) (lf 6375989323)) (node (lf 132507124990160) (lf 7969759134248457289750) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 188437) (lf 954875280248963148) (lf 188437) (lf 188437)) (node (lf 34638441930775) (lf 9150666019036560490540) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775720983) (lf 5534689831825006821388) (lf 52232775720983) (lf 52232775720983)) (node (lf 3219847) (lf 6493992592248802672672) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615890572) (lf 1080949679992406044) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103366442483872) (lf 981901273039798326) (lf 103366442483872) (lf 103366442483872)) (node (lf 69825364451415) (lf 7010591487311040937996) (lf 69825364451415) (lf 69825364451415)) (node (lf 3506485) (lf 8191327236412815376420) (lf 3506485) (lf 3506485)))) (node (node (node (lf 335877) (lf 3416479) (lf 972878681561825336) (lf 335877)) (node (lf 3825541159) (lf 1035926877187244072) (lf 3825541159) (lf 3825541159)) (node (lf 118761216090310) (lf 1035937873914544200) (lf 118761216090310) (lf 118761216090310)) (node (lf 66527500509225) (lf 7969849205141493235732) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11879587985) (lf 954862086377865268) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 126452293746728) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412365) (lf 1080990361923141718) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023651) (lf 7969849206241004863510) (lf 2023651) (lf 2023651))) (node (node (lf 32437673631771) (lf 1035944471588290644) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639529) (lf 9150422829054728552500) (lf 8120639529) (lf 8120639529)) (node (lf 53332287332425) (lf 8781316788803793485836) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244301) (lf 828750299346173984) (lf 3244301) (lf 3244301))) (node (node (lf 14966579355) (lf 9150395794262824747036) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 1035947767908483126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 8191327223218675843084) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 7674674288259443916838) (lf 3162439) (lf 3162439)))) (node (node (node (lf 42334217805837) (lf 981870486713761803) (lf 936856481612562500) (lf 42334217805837)) (node (lf 11611234467) (lf 102260353220648) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921869) (lf 1117004865827766348) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941733) (lf 6125012669280108625942) (lf 1941733) (lf 1941733))) (node (node (lf 7748434236364146507923) (lf 109960223064118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 94566456148012) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080978823225868432) (lf 1117012562812010586) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8523800679) (lf 8781587010278994346006) (lf 8523800679) (lf 8523800679))) (node (node (lf 6862900449933387776138) (lf 119853210615819) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107381) (lf 981883680853770292) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 6272586616372495335436) (lf 1794139) (lf 1794139)) (node (lf 3293467) (lf 6494001601647080685604) (lf 3293467) (lf 3293467))) (node (node (lf 11208532131) (lf 900805695837372444) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 900822186498523194) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603336999258325028) (lf 6272586620770541846548) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293521) (lf 8781587019075087368230) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 286725) (lf 3473749) (lf 7969786166841337839658) (lf 286725)) (node (lf 12013854883) (lf 8486457122796149047324) (lf 12013854883) (lf 12013854883)) (node (lf 7822338331541218279556) (lf 954865381355978810) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1099008066820260004) (lf 6051252713483388846100) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 112710479126669) (lf 1080949679992307723) (lf 7969903275824812474438) (lf 112710479126669)) (node (lf 1417261) (lf 918844280247222312) (lf 1417261) (lf 1417261)) (node (lf 1495237412451287052) (lf 1035940072937799756) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177901) (lf 693636812966674454) (lf 16175177901) (lf 16175177901))) (node (node (lf 3556941829) (lf 9060401206) (lf 3556941829) (lf 3556941829)) (node (lf 16174686353) (lf 900814489917128748) (lf 16174686353) (lf 16174686353)) (node (lf 14698586323) (lf 1117019159478976608) (lf 14698586323) (lf 14698586323)) (node (lf 7986667575) (lf 6051252716781923729434) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 125351037239307) (lf 1286173) (lf 1286173)) (node (lf 1548445) (lf 98964502921268) (lf 1548445) (lf 1548445)) (node (lf 1558295504352788506) (lf 6051252709085342334988) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522845) (lf 7674593222366639472676) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597575) (lf 3375461) (lf 8191327243009885143088) (lf 1597575)) (node (lf 125905692565637) (lf 85770363469852) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007486173379) (lf 1116994970625966138) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805726941351) (lf 7305649324896429572116) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302673) (lf 9328836648) (lf 999917871512141912) (lf 1302673)) (node (lf 97318390243469) (lf 112158642372648) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 1035944469373648980) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080995317645164718) (lf 8191093041535610290198) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1237015) (lf 1080966172666970123) (lf 1237015) (lf 1237015)) (node (lf 1387137825643986964) (lf 1080958476085805100) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510599237829) (lf 1103483074513403936) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523735103) (lf 7231952423892539605018) (lf 8523735103) (lf 8523735103))) (node (node (lf 121506572230797) (lf 136348771008632) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819308721) (lf 1116994970222805046) (lf 12819308721) (lf 12819308721)) (node (lf 14832853149) (lf 8191102043237306908684) (lf 14832853149) (lf 14832853149)) (node (lf 3457325) (lf 828752498369429540) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 7453376419664914595896) (lf 4630683653)) (node (lf 10847144912193109426215) (lf 94564442800168) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 57730333810761) (lf 1026930672914923592) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500754985) (lf 7010555462912068419604) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3288473613) (lf 1026915282369413164) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 125351037239336) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 1117012562409111638) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 8191147084731138834454) (lf 974947) (lf 974947))) (node (node (lf 466967) (lf 1080976068271767563) (lf 466967) (lf 466967)) (node (lf 93696104703966975552176150) (lf 954862082686631988) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215052822) (lf 6272559594774731063308) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3514795) (lf 6494001599448057430048) (lf 3514795) (lf 3514795))) (node (node (lf 4228112411) (lf 8412490002516081475612) (lf 4228112411) (lf 4228112411)) (node (lf 6644359235) (lf 1117009263874179126) (lf 6644359235) (lf 6644359235)) (node (lf 122610177917086) (lf 828739304229896204) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522871) (lf 6789194543922755797030) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1188989886728896516) (lf 810733698323546123) (lf 8191246185913173721150) (lf 1188989886728896516)) (node (lf 7046766629) (lf 116553870131240) (lf 7046766629) (lf 7046766629)) (node (lf 12175256455500821782538) (lf 8486457149184428113996) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 15906463915) (lf 882786897804951572) (lf 15906463915) (lf 15906463915))) (node (node (lf 1812111379) (lf 981883684142137396) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 6862999537914772619308) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461298454544) (lf 1026940568519573594) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1728691) (lf 7674728322658879438870) (lf 1728691) (lf 1728691))) (node (node (lf 85232590831888008332066826) (lf 119856096297046) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629418) (lf 900818889976905780) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8120901717) (lf 6493929530858903093260) (lf 8120901717) (lf 8120901717)) (node (lf 3211535) (lf 7674737335355692335136) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 85768349859868) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 136347495694390) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 6051207677487115059220) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 7969849215037097885734) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548875) (lf 3408215) (lf 7674674293757002055728) (lf 548875)) (node (lf 8338730055520019054755) (lf 981870486714236956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172896167501956) (lf 102261024538682) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892455) (lf 6789122476433113088020) (lf 1892455) (lf 1892455))) (node (node (lf 112711552966797) (lf 98959536488459) (lf 936857581124190278) (lf 112711552966797)) (node (lf 26941055082509) (lf 1026930672914726952) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 981901273039814740) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 7231844335302459260950) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 9060483126) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 8412634126500250615852) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 136347898544224) (lf 14698569875) (lf 14698569875)) (node (lf 8121032761) (lf 7010483408616565243930) (lf 8121032761) (lf 8121032761))) (node (node (lf 18143888187405) (lf 136348502524000) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 1026919677798645812) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 7010483400919983849484) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211559) (lf 7010528450110397169700) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3506533) (lf 7231979461982978293816) (lf 1335443)) (node (lf 1026915284114751620) (lf 1026906485403975708) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177416278150) (lf 918844283602698312) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1071983720075411622) (lf 8191093040436098662420) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433739) (lf 9328918568) (lf 1433739) (lf 1433739)) (node (lf 103915460010125) (lf 1080980466318344232) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 8855464092651374805076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856716849) (lf 7010510428015306260502) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5838921751) (lf 109960223178824) (lf 5838921751) (lf 5838921751)) (node (lf 103916265447573) (lf 94566456492076) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834406084) (lf 1103500668310323256) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1040497) (lf 8191210137324945391642) (lf 1040497) (lf 1040497))) (node (node (lf 103914654638221) (lf 900805692213231644) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685090977) (lf 109957605818422) (lf 12685090977) (lf 12685090977)) (node (lf 995415378645057692) (lf 7453250294686092181516) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3244337) (lf 7969876235535350530084) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 891813888269008952) (lf 11074183301)) (node (lf 126455045701766) (lf 98959670804520) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912455614661) (lf 109959619280968) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129454227497) (lf 7231952420594004721684) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 663569) (lf 98959670804491) (lf 663569) (lf 663569)) (node (lf 4228243495) (lf 8456503336) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 131948912312406) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 7305739397988488773654) (lf 811059) (lf 811059))) (node (node (lf 466965) (lf 116557561380948) (lf 466965) (lf 466965)) (node (lf 66524279136309) (lf 1035926877187260468) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882133) (lf 7231790286609372577804) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211529) (lf 8191102054232423186464) (lf 3211529) (lf 3211529))) (node (node (lf 6375858207) (lf 7379508363183486566428) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 125351037157430) (lf 14161584323) (lf 14161584323)) (node (lf 122610177917086) (lf 7453376395475658784780) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522875) (lf 7969786164642314584102) (lf 3522875) (lf 3522875)))) (node (node (node (lf 352267) (lf 837755301926486044) (lf 7969885260326791331908) (lf 352267)) (node (lf 89464347826477860678582308) (lf 125351036895272) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 13758980291) (lf 112156629188684) (lf 13758980291) (lf 13758980291)) (node (lf 15235375275) (lf 7969903248337021779988) (lf 15235375275) (lf 15235375275))) (node (node (lf 12013707411) (lf 1026919680415924276) (lf 12013707411) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 810742497369554988) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132505178579089) (lf 119855223930970) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007253) (lf 7969885235038023893014) (lf 2007253) (lf 2007253))) (node (node (lf 120407194837147) (lf 125353386082390) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816351084699) (lf 954862082821095476) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901705) (lf 7453160222693544607756) (lf 8120901705) (lf 8120901705)) (node (lf 3227927) (lf 7969930276531855818784) (lf 3227927) (lf 3227927))) (node (node (lf 10805813393) (lf 837755299040804892) (lf 10805813393) (lf 10805813393)) (node (lf 125907840311491) (lf 125352782102582) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859779) (lf 7010438369321756573716) (lf 1859779) (lf 1859779)) (node (lf 3342667) (lf 8191237165519779430438) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 8781478938181588418608) (lf 1106053)) (node (lf 55528894308389) (lf 1080949679992782876) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687948871) (lf 1026922976333529146) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273252903) (lf 7674566191972782178324) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7527046286980976582794) (lf 9328574504) (lf 999907975907491910) (lf 7527046286980976582794)) (node (lf 97318390292645) (lf 109959619084328) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 1117009263874195540) (lf 121510062301381) (lf 121510062301381)) (node (lf 13503584177088541343790) (lf 8191075027137100775446) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 117110136348821) (lf 9060728886) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170899) (lf 954857685445673004) (lf 12148170899) (lf 12148170899)) (node (lf 1531270608053633044) (lf 9150666049822886068324) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905708437688) (lf 6493992588950267789338) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1279038238836817932) (lf 8456503307) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732412989545260630046) (lf 98964503003188) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 120410684874907) (lf 7305649320498383061004) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326247) (lf 765702103586127908) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1089541) (lf 3228009) (lf 8191210153817619808312) (lf 1089541)) (node (lf 1368103) (lf 1116978477951549468) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 954873080621727816) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243941) (lf 7969741118750436147220) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695879) (lf 9329164328) (lf 1695879) (lf 1695879)) (node (lf 8707655931444491223180) (lf 6443155496) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6376005711) (lf 1035944470984310868) (lf 6376005711) (lf 6376005711)) (node (lf 132507192107185) (lf 8191102048734865047574) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10134634630) (lf 1035937874518523976) (lf 10134634630) (lf 10134634630)) (node (lf 9002857884217955877012) (lf 1026915281496997932) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834291348) (lf 1103500669249847366) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 925793) (lf 8191327230915257237530) (lf 925793) (lf 925793))) (node (node (lf 8117414157133615939732) (lf 85768349745180) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 104466222612640) (lf 112156629106742) (lf 104466222612640) (lf 104466222612640)) (node (lf 53332690001999) (lf 7969786150348663422988) (lf 53332690001999) (lf 53332690001999)) (node (lf 3391797) (lf 891802893152731172) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1237127) (lf 3506553) (lf 8191291218610912624696) (lf 1237127)) (node (lf 2751782949) (lf 981883680853491752) (lf 2751782949) (lf 2751782949)) (node (lf 972891882211819716) (lf 1026930674659786824) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 66528037642313) (lf 8191183112428646236180) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10805715085) (lf 900818890849321012) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 125352782102568) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 1080989262411497558) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 8781478923887937257494) (lf 2007267) (lf 2007267))) (node (node (lf 729145) (lf 116554675683339) (lf 729145) (lf 729145)) (node (lf 3825639465) (lf 7822257255745224917044) (lf 3825639465) (lf 3825639465)) (node (lf 66526426882121) (lf 7969660049559096819724) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326217) (lf 7231952427191074488352) (lf 3326217) (lf 3326217))) (node (node (lf 14966595743) (lf 8412526031313100505116) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 8456421430) (lf 15235342531) (lf 15235342531)) (node (lf 53332689952801) (lf 909804097522712588) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309887) (lf 7231952430489609371686) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1400971) (lf 954848892238331932) (lf 909834883848290372) (lf 1400971)) (node (lf 10994520702000933650442) (lf 8456159272) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8043708269824413548682) (lf 112158642454604) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 129757540335786) (lf 972858890352525332) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 14161207443) (lf 98965107228724) (lf 14161207443) (lf 14161207443)) (node (lf 11216124826914795094032) (lf 94564442882092) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8855378520966094717072) (lf 1035947769519194202) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8121147495) (lf 7969930271034297679894) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407194820755) (lf 9060728918) (lf 120407194820755) (lf 120407194820755)) (node (lf 846779546229620890) (lf 8855392017465150701620) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 136354006204616) (lf 675616916899020812) (lf 136354006204616) (lf 136354006204616)) (node (lf 3162395) (lf 999887085186564128) (lf 3162395) (lf 3162395))) (node (node (lf 2885984291) (lf 900805693824106524) (lf 2885984291) (lf 2885984291)) (node (lf 125908377215173) (lf 136347898544182) (lf 125908377215173) (lf 125908377215173)) (node (lf 1603338648727339076) (lf 675621314945531924) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3178833) (lf 891803992664358950) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 8191237171017337569328) (lf 1597573)) (node (lf 125905692565667) (lf 8855419025868775440412) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736550504854511682) (lf 102263037886522) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 108203214782563847118798886) (lf 6272631656766815633428) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 647215) (lf 112159514787880) (lf 972891875701358672) (lf 647215)) (node (lf 95119232770189) (lf 1026932871938015272) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 8855419056655101018196) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194287) (lf 6493992586751244533782) (lf 16175194287) (lf 16175194287))) (node (node (lf 954862087519248530) (lf 954865384912748602) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1482805) (lf 9150539918246993887276) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 1117019159881777254) (lf 119311307530389) (lf 119311307530389)) (node (lf 1941725) (lf 8191102050933888303130) (lf 1941725) (lf 1941725))) (node (node (lf 121506840682651) (lf 126452293746699) (lf 121506840682651) (lf 121506840682651)) (node (lf 105015844126878) (lf 1116991672091082804) (lf 105015844126878) (lf 105015844126878)) (node (lf 990912328639266970) (lf 6494001588452941152268) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195179) (lf 7453277329477995986980) (lf 3195179) (lf 3195179)))) (node (node (node (lf 565253) (lf 3244399) (lf 7453367412465659838520) (lf 565253)) (node (lf 56628540153895) (lf 900814488306286632) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729796874309) (lf 1117002666804428872) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642343) (lf 6789167512429386874900) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7600842271574581133446) (lf 981879286095626284) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433647) (lf 119853210615848) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 119853210615894) (lf 7449731147) (lf 7449731147)) (node (lf 132507124990128) (lf 8191120063133374562326) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5972877333) (lf 112159246434380) (lf 5972877333) (lf 5972877333)) (node (lf 31339772698647) (lf 1080958477025542188) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 5682263784414951669772) (lf 48934106488855) (lf 48934106488855)) (node (lf 3252619) (lf 6789140497428692369440) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 1116978477548240924) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 116554675683382) (lf 1597507) (lf 1597507)) (node (lf 69825364418639) (lf 7231952416195958210572) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522869) (lf 972867686445547556) (lf 3522869) (lf 3522869)))) (node (node (node (lf 598021) (lf 3383707) (lf 999900279326097464) (lf 598021)) (node (lf 7046766631) (lf 1116991671687872552) (lf 7046766631) (lf 7046766631)) (node (lf 118761216090308) (lf 9150666034429723279432) (lf 118761216090308) (lf 118761216090308)) (node (lf 108807751488355205487591464) (lf 7305793440084505690132) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14027071633) (lf 98965106901044) (lf 14027071633) (lf 14027071633)) (node (lf 12819226795) (lf 1117024657037197352) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 126452293746774) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023635) (lf 8191210135125922136086) (lf 2023635) (lf 2023635))) (node (node (lf 50029859676187) (lf 116557293273172) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622837) (lf 837768495193604148) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769429) (lf 5682272791614206427148) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260685) (lf 8781478929385495396384) (lf 3260685) (lf 3260685))) (node (node (lf 12819095703) (lf 810733703289798684) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 119855223881782) (lf 1613893) (lf 1613893)) (node (lf 6778806307) (lf 972854492306014220) (lf 6778806307) (lf 6778806307)) (node (lf 3211591) (lf 7969822193439333613606) (lf 3211591) (lf 3211591)))) (node (node (node (lf 80999653353768227677749252) (lf 981870490002604060) (lf 8191327254005001420868) (lf 80999653353768227677749252)) (node (lf 12550774955) (lf 102261024309288) (lf 12550774955) (lf 12550774955)) (node (lf 42336231399437) (lf 112158642536524) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941709) (lf 6789095455934860443670) (lf 1941709) (lf 1941709))) (node (node (lf 1220629) (lf 109960491499574) (lf 1220629) (lf 1220629)) (node (lf 16174686383) (lf 7822257251347178405932) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 1035953265466703968) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 8191327228716233981974) (lf 8523800663) (lf 8523800663))) (node (node (lf 8043492070650799079562) (lf 119856096346202) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107373) (lf 98962489655348) (lf 12685107373) (lf 12685107373)) (node (lf 52232909840411) (lf 7010456379322219577356) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326235) (lf 6789149506826970382372) (lf 3326235) (lf 3326235))) (node (node (lf 11476967587) (lf 918820094346887196) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 918836584336949306) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603338648727093284) (lf 6493947549655459119124) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3342673) (lf 8191327237512327004198) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 548869) (lf 3490133) (lf 792726999885283370) (lf 548869)) (node (lf 15235080355) (lf 8855392004271011168284) (lf 15235080355) (lf 15235080355)) (node (lf 8412634141899923931268) (lf 954865382027067450) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099004218327990436) (lf 6125039689778361270292) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112711552868493) (lf 85770362912779) (lf 8191264204709729747014) (lf 112711552868493)) (node (lf 26941055131685) (lf 954873077803057192) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 9150666036628746534988) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 6051252714582900473878) (lf 15906676941) (lf 15906676941))) (node (node (lf 5704687637) (lf 5771804683) (lf 5704687637) (lf 5704687637)) (node (lf 1080961229026328720) (lf 900814491930394668) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916739) (lf 126452293746784) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 6125039693076896153626) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236565) (lf 126452897726560) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685058221) (lf 981883681256456244) (lf 12685058221) (lf 12685058221)) (node (lf 122610379350219) (lf 6125039685380314759180) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277089) (lf 7969741127546529169444) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204363) (lf 3391845) (lf 972874283515314224) (lf 1204363)) (node (lf 125906229436549) (lf 8486529180390187106332) (lf 125906229436549) (lf 125906229436549)) (node (lf 927851487757353094) (lf 918844281589432392) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407143297191) (lf 7453223277486374420500) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433745) (lf 119856096297000) (lf 1071975465952804952) (lf 1433745)) (node (lf 130304007577765) (lf 116554004594728) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 1080980466318442580) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974385) (lf 738672809240461334) (lf 1974385) (lf 1974385))) (node (node (lf 5838659603) (lf 1116994971498381370) (lf 5838659603) (lf 5838659603)) (node (lf 1387139475112755220) (lf 94566456410156) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 121510599237781) (lf 1103483074781839396) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523604031) (lf 7305739400187512029210) (lf 8523604031) (lf 8523604031))) (node (node (lf 88521223348365) (lf 774704900767809564) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819308705) (lf 102263037575222) (lf 12819308705) (lf 12819308705)) (node (lf 14832804045) (lf 747674510937079820) (lf 14832804045) (lf 14832804045)) (node (lf 3506477) (lf 7453340379872779288612) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000375941) (lf 3359091) (lf 7674737348549831868472) (lf 10000375941)) (node (lf 10847144912193109418018) (lf 1035922479140667432) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5973352521) (lf 1035937872303882312) (lf 5973352521) (lf 5973352521)) (node (lf 57731273269289) (lf 7969786154746709934100) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5435957261) (lf 1080958476085461003) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 126450683084840) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 119855223881814) (lf 14027448519) (lf 14027448519)) (node (lf 974931) (lf 792716004769005590) (lf 974931) (lf 974931))) (node (node (lf 729111) (lf 1117004865827602443) (lf 729111) (lf 729111)) (node (lf 1515577) (lf 98961818304564) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 6493920523659648335884) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 6789149504627947126816) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 774704906270769180) (lf 6375596059) (lf 6375596059)) (node (lf 6644392003) (lf 116556688949302) (lf 6644392003) (lf 6644392003)) (node (lf 14967062686) (lf 7453340366678639755276) (lf 14967062686) (lf 14967062686)) (node (lf 3359035) (lf 7010555472807673069606) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1138699) (lf 810733704162213916) (lf 8191327250706466537534) (lf 1138699)) (node (lf 3825606697) (lf 5771804712) (lf 3825606697) (lf 3825606697)) (node (lf 12175256455500754599946) (lf 8855392030659290234956) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040878283) (lf 7674737328758622568468) (lf 16040878283) (lf 16040878283))) (node (node (lf 1812127763) (lf 98965106982964) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 7379508371979579588652) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 1035947767908532314) (lf 132505178595533) (lf 132505178595533)) (node (lf 1108019663920054450) (lf 7969876227838769135638) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85232590957989897410068490) (lf 9060483158) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629402) (lf 918833285802065972) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769417) (lf 6789077436038792790028) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 7969885240535582031904) (lf 3244303) (lf 3244303))) (node (node (lf 6509830173) (lf 85770363125788) (lf 6509830173) (lf 6509830173)) (node (lf 117111478853827) (lf 8456503350) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892579) (lf 6124994653782087483412) (lf 1892579) (lf 1892579)) (node (lf 3162443) (lf 8191210143922015158310) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286739) (lf 3424599) (lf 7969822198936891752496) (lf 286739)) (node (lf 1351717) (lf 85768350122012) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1026922976333447226) (lf 1630279) (lf 1630279)) (node (lf 57731273482279) (lf 7010483405318030360596) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 6346382602072256233604) (lf 98965375057960) (lf 8781587036667273412678) (lf 6346382602072256233604)) (node (lf 1351106279510458404) (lf 1035937872303685672) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130305886871749) (lf 116554675699796) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574823) (lf 7305631311597431685142) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136283283) (lf 6442893323) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 9150503889449974857772) (lf 3959873587) (lf 3959873587)) (node (lf 981901281160872082) (lf 8855473108646722584676) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 13872496543862660726840) (lf 7969714100451206758426) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10477894764999764770828) (lf 136347495694347) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 34638576148527) (lf 1035926877187604532) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245066955) (lf 7969714092754625363980) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227943) (lf 7453250307880231714852) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3539301) (lf 7305766438277950718008) (lf 1597587)) (node (lf 1026919682161262724) (lf 8855473069064303984668) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035941177349128326) (lf 954873077937373256) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108012517094375590) (lf 738671709728833556) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695883) (lf 131948911853579) (lf 1695883) (lf 1695883)) (node (lf 130303739076749) (lf 1117009263874179112) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 9150611997831264501844) (lf 1695823) (lf 1695823)) (node (lf 7584161873) (lf 7305658333195195957270) (lf 7584161873) (lf 7584161873))) (node (node (lf 10256777044239291965458) (lf 109960223260744) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 101716973625493) (lf 8486529189186280128556) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 1103503966845255736) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1040481) (lf 7674728324857902694426) (lf 1040481) (lf 1040481))) (node (node (lf 121506840682637) (lf 954848888546983964) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685025441) (lf 1080973869248479286) (lf 12685025441) (lf 12685025441)) (node (lf 1826911) (lf 7969759128750899150860) (lf 1826911) (lf 1826911)) (node (lf 3260721) (lf 8191237164420267802660) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 8781541992974418231352) (lf 13221666949)) (node (lf 126455515504774) (lf 918833285130780712) (lf 126455515504774) (lf 126455515504774)) (node (lf 119310502125765) (lf 8486529204579442917448) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500738633) (lf 7305739396888977145876) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288604689) (lf 98965375074356) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 1035953265466703912) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 136347495694422) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 7969822184643240591382) (lf 679987) (lf 679987))) (node (node (lf 729109) (lf 981901273039798283) (lf 729109) (lf 729109)) (node (lf 3825655849) (lf 1080962874132054068) (lf 3825655849) (lf 3825655849)) (node (lf 5973401685) (lf 7305577262904345001996) (lf 5973401685) (lf 5973401685)) (node (lf 3227913) (lf 747685506053357600) (lf 3227913) (lf 3227913))) (node (node (lf 10805829787) (lf 7822230220953321111580) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 126450683002934) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018385) (lf 7969885229540465754124) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162431) (lf 8191147093527231856678) (lf 3162431) (lf 3162431)))) (node (node (node (lf 614411) (lf 900805696709787676) (lf 8191246189211708604484) (lf 614411)) (node (lf 1400875) (lf 126450682740776) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 1026932871938097228) (lf 14698520779) (lf 14698520779)) (node (lf 130857723248842) (lf 909808495569223700) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 14161191059) (lf 1035926879670681652) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126824) (lf 810742499382820908) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 132505178546321) (lf 8855464095949909688410) (lf 132505178546321) (lf 132505178546321)) (node (lf 2007221) (lf 8191246163922941165590) (lf 2007221) (lf 2007221))) (node (node (lf 102814874558611) (lf 126452897726550) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844221098) (lf 954862083492184116) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 136903762026697) (lf 7674521151578461880332) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277079) (lf 936836690403262496) (lf 3277079) (lf 3277079))) (node (node (lf 88521290514576) (lf 9150422815860589019164) (lf 88521290514576) (lf 88521290514576)) (node (lf 125908377182403) (lf 126452293746742) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859747) (lf 7305586274501646270484) (lf 1859747) (lf 1859747)) (node (lf 3440973) (lf 7674737338654227218470) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 7969849220534656024624) (lf 1138821)) (node (lf 55528894341157) (lf 1116978477548617756) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027664488512367419458) (lf 1035930175722487866) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 56631493189671) (lf 7969714097152671875092) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 7527046286980775231620) (lf 102263909990440) (lf 8781650087062056714310) (lf 7527046286980775231620)) (node (lf 97318390292621) (lf 954875276826345512) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 116556688965716) (lf 130306155323589) (lf 130306155323589)) (node (lf 110621361578709332299202606) (lf 720658410730946582) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117110136283269) (lf 8456159243) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824099) (lf 8412670155297269645356) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522401300) (lf 1080989263351119972) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1121531563521802424) (lf 7453223280784909303834) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1279039888305586188) (lf 9329164384) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11732696719070564040734) (lf 1026919679543509044) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 999920078253867210) (lf 7969732107153134878732) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408169) (lf 6789194542823244169252) (lf 3408169) (lf 3408169)))) (node (node (node (lf 106501) (lf 3309929) (lf 855785091249979448) (lf 106501)) (node (lf 56627600613411) (lf 810742494416699432) (lf 56627600613411) (lf 56627600613411)) (node (lf 5436416071) (lf 981894675970048072) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755045) (lf 8191102047635353419796) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433759) (lf 810742500255236140) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486540) (lf 125351037157416) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449747535) (lf 9150666041026793046100) (lf 7449747535) (lf 7449747535)) (node (lf 132507191877809) (lf 747680008495218710) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10604437638) (lf 1117002667811340360) (lf 10604437638) (lf 10604437638)) (node (lf 9002857885867424645268) (lf 9150620983040286703660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587207) (lf 134703462809670) (lf 48934106587207) (lf 48934106587207)) (node (lf 3187075) (lf 972862188887408666) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615939724) (lf 1026906483658653724) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 104466222547104) (lf 1080976068271767606) (lf 104466222547104) (lf 104466222547104)) (node (lf 69825498701911) (lf 8191147079233580695564) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424565) (lf 8781559996377811468324) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1368199) (lf 3187075) (lf 936849884542795832) (lf 1368199)) (node (lf 3288670247) (lf 98962489376808) (lf 3288670247) (lf 3288670247)) (node (lf 114362699792580) (lf 8855473093253559795784) (lf 114362699792580) (lf 114362699792580)) (node (lf 66528037642281) (lf 828743702276407316) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879456909) (lf 918833289358835764) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 1080990361923141672) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 1117018059967332438) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 7305766419586253045782) (lf 2007251) (lf 2007251))) (node (node (lf 10330573028833030750228) (lf 116557561462868) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 66524279119913) (lf 837768492509249588) (lf 66524279119913) (lf 66524279119913)) (node (lf 5973401673) (lf 8191020978444014092300) (lf 5973401673) (lf 5973401673)) (node (lf 3178765) (lf 7969822190140798730272) (lf 3178765) (lf 3178765))) (node (node (lf 10671579287) (lf 8486313007608072929308) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 119853210615862) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 8781559983183671934988) (lf 53332287299617) (lf 53332287299617)) (node (lf 3350935) (lf 7305739406784581795878) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1663115) (lf 85767678558219) (lf 7969930296323065118788) (lf 1663115)) (node (lf 102816082665643) (lf 918836583665713192) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 981896875395989580) (lf 1679437) (lf 1679437)) (node (lf 130857051963562) (lf 999880488116797460) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 12013756563) (lf 102258474139659) (lf 12013756563) (lf 12013756563)) (node (lf 11216124826914660876304) (lf 1026915279751790636) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1080978823360118928) (lf 9150666044325327929434) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121147479) (lf 8191291199919214952470) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073901723) (lf 8456421387) (lf 120409073901723) (lf 120409073901723)) (node (lf 855786745484361882) (lf 9150539922645040398388) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16644776136) (lf 6051225687487578062860) (lf 16644776136) (lf 16644776136)) (node (lf 3195163) (lf 1071944679627227168) (lf 3195163) (lf 3195163))) (node (node (lf 2886000675) (lf 8486403079600620503068) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853765) (lf 7822320309438543102010) (lf 117111478853765) (lf 117111478853765)) (node (lf 1603338648727339044) (lf 6051225691885624573972) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3211601) (lf 8191291208715307974694) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 7969885249331675054128) (lf 1138823)) (node (lf 125906229436579) (lf 981870489130188828) (lf 125906229436579) (lf 125906229436579)) (node (lf 113812943986883) (lf 8855464078357723643962) (lf 113812943986883) (lf 113812943986883)) (node (lf 108203214755541699262988326) (lf 6493992585651732906004) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 9961593105864873607178) (lf 116557292929064) (lf 8781623070961850581072) (lf 9961593105864873607178)) (node (lf 103915460059277) (lf 1035940071326973992) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 9150566961834990714964) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192058031) (lf 6789140491931134230550) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954862087049461892) (lf 102260353220619) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1387139475112869924) (lf 954857687458938924) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 121510330785989) (lf 1117024657439916144) (lf 121510330785989) (lf 121510330785989)) (node (lf 1941693) (lf 7453250302382673575962) (lf 1941693) (lf 1941693))) (node (node (lf 86322065875085) (lf 131949851967499) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819341497) (lf 954865381221548086) (lf 12819341497) (lf 12819341497)) (node (lf 999919527894007962) (lf 6789149493632830849036) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309867) (lf 7969786163542802956324) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 7674728341350577111096) (lf 1409392645)) (node (lf 10846928735012546469922) (lf 918828887084204072) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 5436416069) (lf 109959619199048) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243913) (lf 7674611227969055965204) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1187857) (lf 94564442800139) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 1026940568519524392) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 1026940568519524438) (lf 6375989319) (lf 6375989319)) (node (lf 1085498367919390896) (lf 7305703369191469744150) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 270359) (lf 112159514869836) (lf 270359) (lf 270359)) (node (lf 34638307581975) (lf 1116987274044571692) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 5903624713299868942348) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 7231862355198526914592) (lf 3293443) (lf 3293443))) (node (node (lf 2214846487) (lf 85770363011100) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 1026937269984591926) (lf 4765294659) (lf 4765294659)) (node (lf 69825364418591) (lf 7453313345080875483148) (lf 69825364418591) (lf 69825364418591)) (node (lf 3359031) (lf 999889284209819684) (lf 3359031) (lf 3359031)))) (node (node (node (lf 335889) (lf 9060139019) (lf 8781650079365475319864) (lf 335889)) (node (lf 3288670245) (lf 98964502642728) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 1080973870188331080) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 7453367392674450538516) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14027202705) (lf 98961818288139) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 131949851967528) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192781) (lf 1117024657037197398) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 855766399552307222) (lf 2023603) (lf 2023603))) (node (node (lf 32437539397651) (lf 116557561708628) (lf 32437539397651) (lf 32437539397651)) (node (lf 16644513972) (lf 7822320306140008218676) (lf 16644513972) (lf 16644513972)) (node (lf 6510288981) (lf 6051207673089068548108) (lf 6510288981) (lf 6510288981)) (node (lf 3293453) (lf 7305793446681575456800) (lf 3293453) (lf 3293453))) (node (node (lf 14966579351) (lf 837755296490635292) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 125351037239350) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023779) (lf 1071933684510949388) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 8191183122324250886182) (lf 3227975) (lf 3227975)))) (node (node (node (lf 81000833945388945089052676) (lf 85768349646859) (lf 972885278631592004) (lf 81000833945388945089052676)) (node (lf 12550791339) (lf 1026922976333217832) (lf 12550791339) (lf 12550791339)) (node (lf 44535388872717) (lf 8855464088253328293964) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941677) (lf 7010456384819777716246) (lf 1941677) (lf 1941677))) (node (node (lf 3556941843) (lf 112159514787894) (lf 3556941843) (lf 3556941843)) (node (lf 11879686289) (lf 837764095133827116) (lf 11879686289) (lf 11879686289)) (node (lf 5839167571) (lf 1080989262411497568) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 972859989864153110) (lf 8523800631) (lf 8523800631))) (node (node (lf 8043618172539944263818) (lf 1080983764853276683) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107357) (lf 1026919677798563892) (lf 12685107357) (lf 12685107357)) (node (lf 1558297154224275530) (lf 7453178237092054122508) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375389) (lf 7010510435711887654948) (lf 3375389) (lf 3375389))) (node (node (lf 12013838499) (lf 954848888681562140) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 918836585008037946) (lf 125907840311429) (lf 125907840311429)) (node (lf 125909316706469) (lf 6789095454835348815892) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375445) (lf 972868785957175334) (lf 3375445) (lf 3375445)))))))
set_option maxRecDepth 524288 in
private def p31944 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa0e03a8282a16f01d485b452f8dda14ba214c059085104de02a8136812301c4048408f80e2023a04ac071012904d602a81348267015409946038dd6180a305c6eb0c15181e37586068c131bac30445358dda14d2298c6ed0a6114b6376852c8a671bb429943338dde0cca19bc6ef066d0cc637783308e2f1ba438b50b180e642c20bec07302f905ee039817a830301cc0c0442b80b210aa216c05908594786383910aa1c31bbc87050db87a2436a128c05704a10ab61568722a3bf17b401951dd8cfa1c8a8edc7b90f4b21143d251d98cf21b0a8ebc68b23ab0e0c15951d3830a07ba8c8c6870e4504c602a813083670e140d9514f8d160aca3ced14f0f3944ce34584a2885f016421747d5903e1f523c7c2cd038a46443c79132a3a31c841d9478f8f1e21343e847ed8fae1fb28e7c4eb094547363ab877590ae1dd28e5c069018a0a34020807ca39300bc20551c780e6076c8df51c581d600ca098c1d10261470e0e880bca2cb459413a51c181be131c05e51bf81be46f626480bca37710dc8dcc6ad09c546de3948adaa36b1f6c3a547658ba6139204fc09f0fd21d928d9c3c308cd1e2e3c5809ea3630b1c89951af81be46aa8d6c7dd0fd321643f451ab80ea0b4c05e4763813e1d8c42b874b00ca001442d4303860602f28d4c0db03dd469e02b82d50179469621f84e0a347071403580e7067e1db28d0c03701011cf606584b90e7943a612b82f521d244ca8cfc4b1078610dc20c47678ece027a8cec7f509c51d9e3b3919b8e9e01923b5c76b013d46662948578a197175486551978e9e1fe239ec26908761cf28cac763013d216e11982409093216c42486d0a327013486c519186c60e528c7c74f0f59449e05b80b1224d0e5e0de83968f171e2c12243978e520e5a3e9c83f0fa544fe009809f227e1ce23cfc81f0f3d463602a81df0265462e0fe82b6a31303a489247e58fae1f923a1c743013d461e024829d230b07f4114514186c6027c8a08162a197027c27290cb0ec5460e16c86baa3031c2c1af517f8e9e1d6a138c36304e145f63998c4ca2f7140c2d88580a2f316c4681517380ae45ca8bbc06d04e145d63fe87d70ec11d7e3cf881f0ebd452603880d7054a4522124c2d504911e663dc88450f311d163a28806a2e70b54893481790b6205a3b4c769013d200642d8800a2e30c34190516f861a0c7a8b6c1d9073944b606a912ca2d7132c05e516989ae1722892c0552249459e1978228a2cb027c89f879c8f37215c3cd516383ee18641235161909a1e3a3a7c84d0e9d1db604f876d025d1f1e42e87c6a2bf02e41ce515d8f3a453c178475990b21d628a5d12f05e144de368913710494526024808e8f2721643ce478ba2961e3a3a1c76310ae1d5a3a0c7e5013e1d0c3b547378f161e4c39b87410e961f8c8a447df8ece027a39ec09f0ec61d9c39b873d0e961f7c8a4d14900c9456e04f84190ece456642687dea2af1e4c40f87e2a2ab07dc1205153878614fc20e42f385e6027a8a8c07d05da1d648a7c8590f55453603b84c501791db63b6914b909a1d9a179c76905e61ec63a087b0a293001c20c512d80e2069c896514785c2451602b82488ef320fc3bc5139a2721e2a8a1c8570f151dde42c87768fb7215c3ed51418eee44fe42c87648e7705943bb873b227b1d9404f417f80e605fa89dc39d05ae0eea3b7c76f107e1e4289cc8570e9544de42e8846a26b1d043c942338f26027c3a08768845708ac00d8232830701cc0c1513383ee08fa0c1c0f1030544c6176912f813e1ea442b8762a25b011c047512b814a029c1ce512980ae0b84893c1fb049144960ee8130a2470074890c0310451447e03981828f8b1bb41f885a70a591d1e3a387c4a22f445c3e34207840a081c3734855847a3aca389c6e90ade1c4a3a2c74510a944760b081908f6b216c3da511b8176172a88cd0dd00651efe42e87bea22f21743d951158a02144a889c5a30e4544460968342902b1e04401c85110051dfe40a885d0efd1c563748714a21f03741dd47498e9220542bf481b809a08b23e5c81b10461f2a886c85d1029442e3748712a2131ffc405c85d1015441e19091058f021ede42887b6a2070c1417e80bca203140c2c050ff8e0a154c87ec12d0a8142ee36a90baa1f70e1439150f985ba0a0a27dc67d0b4611bc25144f189e202a427d50f78dd6180c38e852ca1eb13fc28850f3803200bc20250f183fe07f41ba50ef83fa0a6c14150ed8e4207bc0e983b2a18f0f4486350eb823200b411750e98f16215c3d450e786fa0dd23e7c8570f9d43961c18722a1c702a405c81ee884f016421347e18fc220fc3b750e186f60c4419850df815e02d401950dd83fe080437350db80b2133421350d9865e046286bc0590e261c1c21750d58d761b0c16c90d389ae02f2287c0ef0a1d43460ea85c4a19f07440f750cd865e048a38cc6e90e31432e42b87f4a1930b6435250c780ee133423a50c583aa07ba860c077079643022e3c4c700b211341e484288b87171c05c85c2a187075426485c8a183121c2628474a17f089c10f8032a17b1b5c85dc385217316ac39150b784060a0a85ac84f104f216c41350b38c4e0942858c0f902f942be37086dd0c5e18a417182488aa31544653854d199915462a8855d192542b628385090065094610182db04a142ae2d885030afd) (ReplayFast.packedGroup 6 0x2f2984c0db260f075405e530589aa10b2981c2d3052a4c060fe8282a5ff099c12d8fd0a5fb193c3248c56928318f4321863718a124ae97e892b07c6250297ec3e507be24ca97dc47b08f2353297ccd55028e34ea97bc6770cfa11d297ac0dd01aa354a8dac4b3086e46d420d52f3806e11ec03f52f18afa11823afc2890ebd4bbe223843f1dcd45de026811e8ebf01f43af9176a5db189c12552eb8386039c0b15197a32e138a974c07505ba02f2973c67d0ce11ce639c874ca5cb014401952e385fe0e0c3458087056d1e7615f82ed0f3a45da970c2bf03ea0a1c13952df8982184420c52dd83ae4b6e0788132a5b3134c216499d899a267296bc36b21f10aae15592d581ae024a969c3b503561c8a968c2b3056e4b3e0d782aca59b16ac04681baa5970b5c1ce527b871a49ea964c5db0bed4b1e27f85490a254b1630e92c390622092960c8270bed048e075817a823b048c00c811ca57f20540ca52bd8a0a1f1295dc5050a594ae633c8722933b0f442144989933a1cbc4c452b78d021b0a206c5e5043a1812201c403003a103295ac0d901254ace025849125630f2c20252afa2161b6c30252ad8f7a0c7a955c6e30c114aa62d085050a5d4a9e1888374a54b200441385f50d961442951c5050a654a861118334879b1b84302860300a20f34202529f87021c8a94ec38106654a6e1fd8608a53309f487352978bc219ba94ac5a308de165a949c5a502e61662948c3f521ed4a3e2d98582a51b17942f18032a51714142cb430385f60c0a944c37d0e454a1e08a8334a50b0c041db528384fa19c2940c5e10c0949fe13e836ea4fb0c341b4527b83ca0ed293cc5010b0949de16e836b22d949d63f19159226a1f7c0058240a4e701bc25e8822a4e301c406a80bca4df0064114526d8e3e1c84251526b8b461672934c3c9089e109a933c04b01214996197804d045d39fe73f81c324c939fe9338e7f03963cb2933c1c9038a07347415265838e071476e526384d249861e1843b237b10648dad1b500c921460ea80dd23791f8629f88510fc204ba92fc6ef0dd608ba92ec03d019609a42218064a4b7179c337525983ae03c40bd45918b2242c292bc051045a08ac01881150815495635486110d25494e07581cf033205ea928c22b045a0c4c199524f818e010c23f8080a42719ec909417f82f605fc07c8596a2bb0a1c0fa915ca4231adc27c51dfa4221a9284cc5ef23bd421e2bd85c2a107421c25a84bf2105421e84c84b3210d188631086230dcd49361d783b101b644b40d3804705560a94048921d0b4e1bb491f524b8e3e1aea924c5a90e450aa61548722a48f0cfc8f2524587aa0f4c373516580da0b248b2876b00221f9420b514180da0b248a0524387120cc28b2c06d05920d8c8b25139a2720902920c49b035e024291fc3af0e4548f62638428a477047c2d481b6a2af14042bf4243a2ae090a8edd1db051d48e6269842ea46f12d44115235804e04ca919c3c9241548c602a81dd017948be0168118a45b0eac391522ba2fe01fa914c67d0ce9489e2f08602a38701548e152258d721c8a911c5db0bf5488605d84f2a43f0e6c05e51bf85ae07848df50d383c2434a90ec11b024603b4198521b8d4a179c33a52198d3602f290bc051080947f626b91fca42b0b0430986ab0d25434e17290d2a427178433a5157a2ae106a908c5e70c5d483e33c867486cb0c341b2520d88fe01fa6eac5a70a5d37366e686151ba9482e2638426a41303640d8849b0121481e1e48404a40b00c42035203a1ba08b2900c6e90e4547fe29f812ea33b208c8ce51fd85ca1a9234ac81f0d2947ee1e4842ea3f3183421751f78b4e1c8a8fac0a5073947ce26a83c9085147c639f87b2a3df1ab417a51ed898e10ba8f5c67f056547a617282b589aa02f2158c2b50e3e0ac28f3c4eb0d85457615f915d04e520463fa84e08da3204436851c18cfe0ada8ddc0dd03dd46ce0d691a5835e1c8a157c3cf079a1b9a156c2af0559468e0e38822a3430c7c1a091958f7e1eca8b3c385036d454e160825322a30314020828d21d143b606e84f2a1d709148ab84188e7701bc39d50e980d2454286bc0d323751cf6037873ca19b0b04874427180da09c242ec0cd2349216603791b290af0b348d148518976454a426c6e921ad212e2d590ec908f16a48764845809a43aa421c0592381210603491a0907f01348b3483b809a43320b1c06b02c50206034808084e701b4139416580d605920b3c06b02cd01f6034807c88c701bc231446180de1182232c06f08c901fe034807e84eb01b413a446780de119a407c851101d1f0e42887c2905321444144835909a20d2411c85723291f9e42b883a8fb3215c3f347cd8fb21f323dec7d90f791e163ec87848ee71f643b9481190462042403c823100d1fce41187f28f07208c3c14833908a20ca3f8c8450fe120ae422882a8e7f217439f483190ba20c23ebc7d7108520e63eb883890431f5c41047fd8fae1ff240fc81f108120de40f88368f0f20fc3c3473990b21ce23c4c8590f111b4642586d08e7f211c36840138e7e004a39cc739002547961b181c505920e52124c0570491478e3838712a1f301d487c50ef80ea43ba23ac07708e9025e0388096812701c404946058dd6181219ac6ef066942ce02b90b2849b015c126424b80ae092a127c057049d)) (q (ReplayFast.packedGroup 6 0x74c974495f8e3e1c740db81b5008e024a4a8c5df0c052536302860300a24ac2494c315021e0cd2493c38b0d16023415b492387d20fe40194815832e205428a49218032472248ec04b012d2466956882e921701c403a868904460ae2481d13900c9219e43389031c02249a481c86311f21c5247ec7ff1016150247cc0af015a01dc03a86db0e0e22ea477c103267d23961c0833090cf21b4433899091131c7c44448db842617f2433c86712d61cbc4bc4889873a0eca433c88910ce16bc472807700e616942cd48cf919e35bc23c8d6a919f11ec23e8ee491830b1c411486790ce218c46789a5015e02b4055839d0b96230246ac7070e29230603a807311b623b41b1812d1d7922264338863134a02bc05680ab005201cc46085c511aa1c1c125839d11ca236c476839124c2058444448eda06a3b7419e8fe691cb23944be85b7130523962d885bb132d236e7958e83067a3c7246ac8630e2923466e18d73067a3692467c0ad00524512460c86311821c52464c3070775230605780ab00ee01cc36e85cb0b3d22f63408722917719d433b86790d4922de34c86bc916b4ca43dd48a78bee229641587b891430e0c038807506024c8a44ec30b02020c8244ac30b0641223e34b881f0ed1220670281891a8121f61ce83b690c7218c436899090f301d46fd88790312062c70448799bf601c403a8d45030e3622436c7330e56265a431c9a5015a01dc00b807500521ba41ae914510c60e1491d83b1074e219c43688d1111e21f411488b710f2084c90988ec90f301d443c487d87620e1403a888125a121b61ae838524760e9c1d886e9068e21b42d4872310fa2204460872f1191220600b8029246a1a24117487d802e00a4142822911021cbc49488b500ea21f2440c075124622b443ec21110f33c5443c83631efe095c7cc48799f1a3a6c19f8f7890df19342fb486d80e2009c00b8075005201cc08f81b90e3a169415b822910da229c4a888bd020e08446f28e1b067e388a436c30b10da247499a892290db0c2c43787bb10da201c45689571182041c28082110a26051c6f2486fa2e20c7c08388a1042222ea436c86d020e1cbc4af486d8f76201c3d987bf00ea01cc452894d10d7157c88a486792221cbc48c4863815a00a48a2835d134a2274433886310d60404467486b86ba225c08088d1111e23940b0886b025a2382435c0731cf608f403188ef23c62352431c89710d6218c4378879025a21e443e80af015622042e285530b623bf2433c027002e0d7408c8347134a01d4039889510d621b4433830f06421ecc3df8879114b0c3c9a0486f8ade018c437489780ee01cc2d0932c912b2254013801706ba04640568029228a269445288970156028449181ef03ce383a452c895004e005c1ae8119015a00a48a280a1134a02ac038807500e6236c09681ef11f2383c45248f983ce25aa44ac89d004e005c1ae8119068e23e44678895061a0c843dd878311fa079c48848fd83220584031890b11fa15bc954489d804e005c1ae8119068e2694038807500e621d449088f910d6233c481830d06421eec40388db12ca36340568029228a01dc03984fd0a02242c935889d1221236e6f48de1074e37b243ac8750206040446d487590ce041c43a49219242009c00b835d023202b40149145134a02ac050887503de4cf29a0c705025a37a41a1533d9142383c0f389569243009c00b835d023202b40149145068e269403a8073124221b44338863061e0c843d987bb0f7e201c4b28e0f061e04fc0a98de906861b1c2894e0f9c0e378c19f82571c1e0e947054965814202ac0f7492186ba0d1c4b288d106160c843dd8807124136360a385129243248c963892092cb009c00b835d023202b40149145068e26946c68964a223079c70b4de19bc234ec0c48de292cb0c3c03a8073267a0c843d991111bd204b419f896502c237e26f4cde906c6378299ec07311ca23840b0812d1bc1444618787bf0f8e0d9c0b089651c271c148884d8d86ba02b4014914500ee01cc6c6859b0b3a16bc27e830f004e005c08c8347015602840f78e13267a0c843dd88070abe144a709d33912d536360138017023202ac05085a303de384c6c6533f89fe153c2894d8d815a02ac1ce8d8d132d384e18780ad005245141a3933d06421eec403889c9b1b0e446c6489d80ee01c42af81e70a2e381c69f8e1308fa386412e889ca67b223c0f3933b9c0e097470c53398e0a04b42a781030a824cde8848512a66b14042af81072667144c998c321265f1ef4404523b80e2009c00b8073247606ca78ac07100ea01cc6bb8f1305123c52996c5050b394cae197835ea46b0e14038807500e60ac415c83b10e3a06da4d2c0ab246926464c8872f13494c8e34282b69e13084c9644dfb80e201d40398d7b1e1206346fd526193060e444854f0d897249826c6c07100e635f66be93231c1e062c6c64d7d9afa3c3294fc6ef253d4ca64038512a64f13e425453258e420eea700c733124535f6700818d1af94c8e0c381891a95363e0c58d8ea643110c13285f315194c7e16a9316a63b012c049531b95562a5c1f08a868413082410586e6a63301b415f8768a62f07ec125531581be13da989c06f0976208a988c26925fe3f82987c2cd039a1f7a14bc047052d3b660e981d11db10a5e06b829701254c3606d930b83a6) (ReplayFast.packedGroup 6 0x39da1cfc39f0e4539de77f91991dd13486690843b1e9239da708cfcb21523862690ce99086202d4051805900aa399c6f78d211cd613cc80184431cba1254318c723215204fc708462d8c621b6c3164f4d9e9a112c21c904c9e9b412421d905a9d973b2c09f8f549ddf3bbc2218f03886a4132777d03b0876410a74cc449088e10dc21880b300b215dc849495b80b20154747813b1c210aa624f82a8926b11bc3374933804a00543418681080d244e1e1846091f704b4469c34f113f08f47554899802200148de48919de2222e09f8f6a90bf1a04301441387060c041dd423b8b464a7a093c0551c1902ce7a6889f09b2016402b805500420054059856f08ae0f7444c871106ba047c445823b082609a40938eb68827015c02a84131bce3aa40a483b11d11104e02b813f02764ac41d88e3084773d34059856f00b2227c26c845707ba22641ae888b0e22008400a811f00aa097412b81271d8e37d41d8823782923a5a093c021002a047c02c8237024e04ec735423780ae04ec71c41279122008400a811f0046049c89c822f0276095471741278966224477b812d0256049c42f8913047608dc20980cd00b644fa44ccf4d0a8e015438a86f10e0e3d2444c909711a61854781814520b9234e489895b12de13fc09691ec8167227c059843700b20154224806311223bc244cc05900aa412c0a28eee8167016402b805511f64244059835d0e2a1c1c7a489351d6a3bbc30a8f0281673d3447d857100aa424437480b5016602c40518057002a008c469834b113224cc7558eb51d6e171413482650b423aa474c83ab239a0c1c117918f8d121c8a499c8d300aa00540118899047a24d43839139126608bc10a825d1d4d4246096892c9e9b424444f84d900b24d0c7a4918f00ae3d347fe5091a31e227c7a48059086e42429a2ceed027e3d9a9a1c45b1131463e44f84d900b2116c7ac4fc98a7a3a627c0cf8104be3f2248cc91925910bc68c782f0a67b3a8c09f8f40a26f095c0a78e1ea2273acc09f8f4a913f3d2444f4ff7861608542ed92c90e0644da7b4c1471d313d667ac89670ad224b27acc5530aae24ba7a4c0b50162172a44fc89f00ae01547a48efd1ffa22447a6c25d21493d2602b8055028e3ad444f934123c2154c4c3c90d130e08f44544ef792de241411e88a2913f02d405885cb113d38367068151027e05246f54e0d9dee38340a28de29def04ec0a68e8a825f091c3b7812e919702d405184f32006444a44fc89f0dd202c405180551ed23d643888f4d119607bc1ae85a90e46400c77b8f491121232e44f88ca9e9b42a4465c05700aa3d344658eb49e9b01647a64f599ed2227c37480b5014601547fb84f32006169c39190a91d2b3a54768813f1eb13a560a281511d2942a605880a3212b0e140f74ff79fee4152801c0b5014613e434184f29fef01549a24f69913e15c27a6c13f1e9a3dd47b4843b1131232e02c80551e063bbc21d825d1131227e05a80b10ade172c44f90030ade02c405a85cb212e1ba402c88d50e2a1b7c99e8ff7212a1adc35988cb016602c41dc83bb06f20e72465c0b1014601540f783850e4606ac19988cb1cab3b4409d8e54a00702c405a85cb200642a446a933ca15302c405a85cb0ade227e84b805521523c0c12e856f06ba222e45188a9113e4d0c7cc888aa15302c405a85cb0ade425c09d8021002a0d74448811f04ba39da84bc05700aa008400a8eb5028a04ec7ef8e3706ba047a801c0b50166016402b860d0d4a3fce84a90011fe618448015095a15242543099096a153185430c90a89fef016402b90a1211618547fb5345828a3bda9a1c90d0e5e24529a0c9750e5e259a99ec99b0e5e261a99dc723002a008c343868b04614b361c592cca3931ed41904fcb80b2015c02a813f0292379c6f786151be937c609f81491be13d2600a8023239208bc89c805700aa018c47d8935047a3fe47588269027e3f2c1d88f48a6671254391532d871242e2994c25d04d23d127a6c0571e9a09747ba532386f20eda461c211042a230a968c5a50e454ac602b933aa55b041c8b887bb100e4cfa930ce4904ba38c291ad32f22e13d2602b8f4904ba3dba8f6c541221214428e6c01500460c0411451c980ae47241328f8584ba3e128e4c0571ff209547dc4891914604b44484f9784ae09547cb519b8d12088c95583309197232c1a5834f1115232e4488355119544e602c80572017177c3174fe780b2095c8054de1820237827ccc4ff1f1a442487f4f8d820e4b1a7bcc58d08e919b6335866d0c513d4e160885a8e6f1cdc1204163818e071c0c5857d241a47340b14f1d8b4a06ea78ac2cf04813af62d4852c9cf71384712d19b0ff1383e00e8025005600c485685309c1313542144e019ea6095c7a7475f8d42179c3144491892209c61e5847482c703940c58164801f081c8a2400386c60a2413881630006003c3af42718ef61de43cf875d04e2001403e4dfb811e024c6f4c37f2171370e2be81668ebf0afc3af4d8d8386039c0974d8983961da26b7c3a7075a0dba6b5c0ed00360c4c08c4a03858e091a4d2c9a50202041c50149a593aa040c5b849979c4a38ac29e8de49307015c12580290179205603d881492fb0de4391497988b247b422e496b8ade1f12364c3e30a2e2014404882b0f7a17ec36683228d8f1b1c364933292cb))) (q (q (ReplayFast.packedGroup 6 0x1b4034821705221e8c41487b710de17dc31a86491312251c3838715068e0c7c1858892928f19f44a348b98cfa22e2478c107267d21be10a886e91d323a433c873511e14d0e36e910aa6770dec1b74f098c763c2299bc2d5049d4cce4138796a65b00b400c822ea5ef07ec12652c58dc618ba958c5e10cf618128f6d2f70ce146f60658736a3370c441bd8370a2a7036404a473791321cda501c1f714053c3e02681209b1f13fc6c7854d266d363e2a684ff0a8536066c08d8f1e1d19663258658a297192c31f86551a21436621b8d34a17b42f431e8657151d42f6549864118b1424632c8c530cae2a3232cc6590caa2b4a659c3e507c62a12641ccb307ca320a842c6350c96192462c494198a62504627505383e60b3411f504983fa08b280fc5050b3117ae2f580329f030e741bc837482c73e0412b81629fcf133c7e5c5930b913db61c3919a9e2b3c547b689c1042a27127b6c2110426275278ac9a7136e085c4d44e6584fa0aca6e5c5db25921a3c9624d238096023a4adc1451be51c6e2a785530ab232a211bc6191e2906a60d480551eda256c2188435086e10ec69182370e363be480187228e37015438d84951dd11c6e02a8ef8846f10c421d843700aa02d405184f31df106a67b6895b0352015421b843b1df210ec38d80550862399411b4d2380aa372c6914f9b80aa10d421b8ee49edb04ec0d44f678b4e14ca288c5010a213d662bd85c49e9b1a643164eef8b2605f2770c2290c1139de21a907a9b0306340c38d809ce302d405184f29a63121c279495b886234c46e581a912b6399409d805900aa3bac2248ef09a63256c02c84311a6234d4732c0b50162028c80181ef09e616ac7e54d359a6a10fc221908c9a6310c402c8dcb1a61256e0d48e6501fa256a732c149035134de01280150b4614942024d319a62110c69b416384aa3e6a061c18d018601fa022c04502c5397688586dd0a5d3846301892b8dc214ca196c431125506a672e832d088606a402c8e651a6e39ac7088f6a9cdf42f42d585329ccb0cb422181a900b2015409f8ef09cbb0cb4221843f035210c402c9003211925661468080865b06a4196805912b234d68a9906a92b3016419681a91cba01547708d310862400c09f8e111ebd18c63408950835318c421d8437086a0cb4218805512b239940d4893b827e3ba20d4c93b1cde34d47b08fab03523db4197933a9cdf24ec8018f631c233db47e5495980b23bba318c43b086e10d41968431016a028c279907a865b39dc21880b50146009400a8631065a10142948437087613cc738488b87020cd2196ce7708622564318888b00aa0cb429f843b1be90cb67a6888b0c6210c421d8477097e372c738832d092a121c73783c31eb2384420e4f598fba3d563f484629e9b10dc318c0590c623d347aa8e669e9b39dc2188529212118c673b843100b202d405184f312b201546f78495065a372c3184ecd90121ef41934e779e9a3b3421880b5014613cc24a8e771eb2016473484351cc539de766871d08623d3405a80a31cee13ca3d5c7ab1ecd3db605880a3035607ba766cecd1e9b1eac8de4ecd91163d347668f6d00ae015480f843b204e3ffc7f38efea03f3db421880b5014613cc23b84f90d4e016402b805500420054734901f1dda3fc480d80cb0396095c1608487093242146e7806f09764c4c01b914b0eae01fc146818521b23eca766c0591e9a222c02b80551d9a41247678fdd201e3f9e29f825711453b3602c888b00ae015421c8ecd1fae3f9c29d88a29edb10c47ac4f4d9e9a3db421d84391ce93db602c80551bde051c7344f4d91163db47a683ab20a53d3602c8f4d086202d4051805900ae01540d484f90d6e18b48f6843b08723ffc77f90a70a7e18644b751ed80b201548f6844b268947b602c805511213db67b680591e99414e02c91ed087210dc82951eda092111c823501ba03641b42259070a037110480d4f6d92763db28e6c435087610e483f4f6d8e460ec42189003239a015421b84391eda04fc77a51cd8862400c8dec0591ecd46660fb885aa2ab0c9c499c8a50bf91eae21c843b086e427227ac2c722a90cb605a80a3092e24cc27a41a98042005419681a902311e263c487aa9b97009400a86ed0dd610224acc5291b9614a484b493b8042005437786ed023d24ae495893b07c225628a9c44920e1425e012801508121a1c2025091804a005420484050d0e372a80dc4432125222e44580b3131a3fae39589929ecf3d9c223844921253d9e844844b21193d562248e6a9c23384439147458e8a1c3a74cc5df0c0939de2d38dcb8042005408f811b1a731bbc9964d358162028c02b8f611fd607bc1d881a7030a406c8a98dca9a671fa43c64d218e5e2682445cd211d3210c405a80a300b234cc445844b088634e473b8d3520da42247b384f3200642a49994e77816601648cc8d3120d63d7c2bc90030a4e3f2a69cc443086202cc02c80551a72466409f8ee09a73112c02c8055027e3bb2445c4310ad2016484690031a6e015477880b3212615e42938fcb111534ce6908e99086202cc05a80a300aa10d421d84391cee34e483f8d3320f613cc80185790b4e3f2c09f8f629a7310e421d8d211d3210c405980b50146466484e8d3909e6400c24a8f551ee63f2e85487229eab10e405984311a4210ec02a8435027e) (ReplayFast.packedGroup 6 0x2fba5bdcb7b171616c45c24b7b8b6e16cc5bd40b580b2028c05a93fe97371cbc5cd53ff89ee115a9fec09303754fee1b8837300ea4fca9fcc07300ea0dca9fbc5590ada30e29fac0a90b894fce18b831900654fc6039807103714fbe05d80a9060d4fb61b786690dcd22f637588bca7d71a0490053e982b20dc29f3c6dd0a36442a9f2c211063d4f8e317862b27c3135421353298d0e4ca29efc6eb0d0e37a29eed0dd04514f6e3da880c901f206440790fea7b3203c40c53d783ce06429eac68525114f4e45292c8a7a316c45ea53598b664d629c0c21727014f3e34f862d05aa1af29e6cceb0e5e33ea9e5c02f003a04629e4c5bb0b66333a1abc34d06ae29b29e3c6ed0d06169c4be53c58b7633229e1c6e306dd4f06185834b063d441e18581010696441c0ca53bf809e101a9dec5a10a0a4eee028804d0a653b863408ee0a6674ccc13653b98d021aea9dbc39b06dd4ed61088aaaa767140427f8cc4a7631a1435d53af8dbe1c529d6c1070a254eae1a4831ea75331843978c4aa6c73e9c9b152a587ca4a929d3cafb025a2c9a9d2c0d5011d4e8e081851291a301ec46846c98ac61b229d0c895265e145a998d3310a2d4e7e3998d02a36b0d1c8da8808a6cf4d9c416539d842a292a9cdc30b0e061cfa9ccc30b063d4e5e4528326a307460c36153659f6e4d929cad33111e14e4e09688090ee6055a9c8c73317294e3e27586baa71b085c579538b84222b129c4c68d0d7d4e1e0248096a70b0d2486c5383967e1cbc5955381842a29129bfc6e912f92c2e588872f16154df62ae8cc89dc300c400e8ee0a6f701ec2424fa78e663e9a631cc6b0e5e318a9bccb790e5e2dba9bbc9dd0e5e274a7dbc7331f6d4dd663d872f19154dce68c872f1a014dc65b5872f16d14dbe5cb872f17193b861ec83cb1dc14db60248090a6d70d048ca8894a6d303640485367900e145a7f3cfe70e5e1ccc65d5365946a1cbc5115363973a1cbc5c95241898a49029b0c21525914d7e1f290f4a50b0e0c942535d898a13e29adc65b0c862b3a8e2c0770a5a14bc1e591c4a6b316dc65f535781d6046265cccb90e5a1cac65b4cb999721cc465d5355a6aa1cb43978ca6a6ab32e439a8caaa6a34d449a9d3530e5a1cac6845353a6a2342c3988d0ca6a31cbc39a87331a3d4d3e9a58b91269b1cb45ca534b8e5e1cd45cd5349805e007408f5117803a08ba1b2d11706c94d1e403882ca6770f641e58602a673082c0fe8604a6530fcc4a8530d909e1ed440083210d9e144a97ec0dd09f14bb62ef9280a52f16c47cc52818e0e18a293ec5b30b6e3232931c5bb19954676069919ca4ab1b4c391524189a21afa906c72f0e663092904d27d222e45ba8f3c4111cd1473602884aca36b1ef444a43ff87fe08943045163839e02f25cccb990e5a1cc45ce5141983a1cac60d4cff9a061cb467f510d8dd24392874c2ff057543667668516a1af1cbc5bc50cd88a218b285bc35f07692e665cd872b1731406e2ad855d0a9230f27f3cca90e5632aa7dbc72b14493e9e3958b949f3b18d448c4e7b819a39ea001c2c300053e5e25c92629f2707148a04f8f818a43a26c7c6f71b1d372e31a8dca9c034ca47004f1f81a647ba78bc0cd23691f860e587e09e27130492a4eef896e435a732c0cb2199375e26c90d892b319fc7324041808225626e3c25b1f2d370e8e6901a9b63071c6e14dad8c6e4bf26bfc0c72419267e16b930c933313fc99c497f83aa172a492c68323cd242e25c885891d30b2c8b148c7840a093245fc1db1fcd030e0ed8eee807f00fc06148b98c6a4b22442c2e325d9210634092808fe7035492047a7818221023d0c31126751c9633d92968b230e1c485458583b616422c1c04724110a4616d90b6832723a4035806f00d201b445f86790cfe19ec4638999042e0a443d087c7131624942c281931b5a35fc331836b1bae1c946e341938b0a19e445f867b133223a445c806900de01b433f88c7042e0a443d087c713162494886847700d61e9c78f8f8f032601242d780970b0605cc4bf47a78b0a19e445f867b133223a4034806f00da19fc463821705221e843e3898b124a01ac3318281110a3edc78b836b1f4e1c96392899e8b0b19e445f867b133223a445c806900de01b433f88c7042e0a443d387f309061e84886806b0cca3c4c6bd85850b5e164c2c1897e8b0b01a40368db10ba61612789c6650cf222fc33d899911d201a4037806d0cfe231c10b82910f421f1c4c58925221a1c7c03581930b5e160c4bf85931e2643c4442c0490461064e0378069117201b446382910f4e1fcc24187a10f8e262c4928783221a11dc035858503263e744bf85d30b05064e035806900da221404b8193009217547c953458c321cda7cec71f0e3a05cc2cc86e506e9262e035806d24f9261626b895585be02f24a3c25504ae3e724a2c4d324d124c64c5872f133d22fe47487350b091e8e10b82908b0b22e438e806f00d201b433f867b117e261410b82910f461e843d387b7221a1fcc24283dd07c20f944aa85850a5a14cc49880fd131e0d64193458580d601bc27e85050b0a25ea4a1c1fb228924c64c2893107ca15bc4aa48b98cf622e44a1868313321cd44c248b9917219f433c89449173251c33f88b8928f01a4036821705221e8c3db93450d9a176c18f89890e620d1c46a8946a68b)) (q (ReplayFast.packedGroup 6 0x49240674043808635fa067c3850d021bac3918385019e1a042d58e6d03da07ac0d58579079a228418082b72976490449b80bd00aa152c4ad54bb81760b7ca5d49378602228413c9241126e02f21e6c3cd299117ae2f58b92a7ff256c9ff54338dc607fca1943cd9cda07b42d58681297a0f32a68c31106654906340869b24821c92a30c3a723360d7a4adc14d12b539b64208e6d28c253262d594c91081533e399835b159953363978be529970d3c56554c98d0217844a694b0a917076488f526f805a49baa30c841079a39b611194c4879b17842d586810dd639b418894610e4a1a641e6948aa8c317842d58681129939b62f085ab0b4a21043408e6d230a50960288602a5670f2c01951a586b651828c3d4c71c2e04fc6f94ee1955208f46524e6d8bc21a0433886750d363b8423a41a586020aea067c385019e1a043759248819f06948c383850d021bac06791a5044601241c286810dd61c8c1c285ab0126029c05280d710f9033ea5c81af0d023a640d29187070a1a9c2d285ab03620cd43718313062a231c304857900964acc202948d07920a14180854b0b8604d4a638e6d1cd212e406741a5a30e0e1434086eb062225f4a2d94250362069419a83332336088c1d292b50d85531e09d81491d25420e25d9082819f38d470b8e471cda39cc16081c1019e01bc17954c586be104a8c3c6eb0d020e149249186a987297c3958a5ca983035c98e860aa30f1a048c394b90b56502402594bf880a178c30254b3870a52ca8c3c681297216942d59187010652f61809496a97713cc9d8518780921a0411485e5230d52e61c288bca9671bac39143d787ae11d28c3d187009208a401894b30ce90f6e37286e307b5403e80782571fb94fd605293f4a95b0e24a5654b785c2092aa5ad4010b3905a60b481b503a203eaa59c093015211d2a58c5e10d021c9433a81fd294505b60b68598a95f1cbc5455491a922396aa56d0bf293a042c19954ab87925272a46c68129461c926e3d48d1b8e3df29fbc56b27ed52a6108826ca94f08448b754a58c0a1b8c19854a38cea1a7414154a1821600caa4fc5e10cea4614302549d86260c54019527d87120fbc93e548d84be5232a4dd0a720d21ca48525497a92e1b0a80cd01904ae3fa27e7c25d04d23f3aa4cc2e30495525e27984cb0d7949f608a9494998b16dc6624c99a4fa3262a4ac929066a0c4c0194993822a0cda4c0c993130216c44ba549392ba15244ba4c61a026095c7f0456782d206ca2b0c5a9215a00cc086852e8ab7156c2b085668ab7318465d855b1a1915862b0855d1899524609d8eda9933323c2dd8c98985f157c617548f8b6e16cc559548d9b8e3f12a45c7090dcd24de49b81a90e5624e297fc26b25fd03b607680ef0dcd522633f8722a8db1bcca36548784d209747e254858b4a165aa41c30d06162e8285cc38b0cfe42e29efd44f2402169423a51398a1a1662864c67f290a520c375827d0bc219fc33a867109a252049ef86df00ee0ffc493846d28b64fcc89c90c8a90b1bac2d2897ca90709f42f0867f0cea19c426880770dd611d4012827d071619fca40921f06e605ac05e82f9056e0694391521f8732487a9efc0770716439c1b7816b02e60e6405e802527be11d2a40c38b01060bfc15b547f996e153c66f493392660c7aa3ec35316a551ee0b9859c87b70f6c9f95479879210aaa3bc6391a3551d632786510c922a4249bc1a9126d43f62dd90fca8e7213c38750fd8a0643f2615c3e5185551c610a8a40a8df084c570546d8dfa1bfc5e9546b86ba0ed29ecc50327b130ae1f18c2aa8d316a4297435786ae0d4c5a55467a2060eea368c7050b62140c368546586be0eca2f5c355159517a62f485eaa39f1a0c1f891cea8c715947f3546186a629aaa25c051080e00c4116482990521edc193831f01fa1b34a258532a8bf1944525428f85ce0a3a288d3470a21517631b8651158d516e3418de8a7b31c149ec5459a65e14529ecc12d27b14e7610b939c99433284a2bc30b06964e52a2ac3e528a94f669ec8580a8ab0f8c61353db86424f6c2a046c9820e1b22a29c30b0696041c1905451825a3b4287fc35d0e291b4636890fea73b4e74577544f8b56511aa26c13b1d85512e1ee85faa89316cc2db8cc2a88f1a0c90054458f6a1dc230ec23d0c39510e00d802d023d4f669ec8540856b016415a54418c724b22407c5030b62203c8bd543f87ca14449a385fca87b33b439593cca8770f7442f54398e5a33a2a1bc30b06964cd2a1ac2e3001d50ce3018051045123f627f88fc985f15a42a98c2e8ac7158c2a78c38a86302a42e5542f8dba1c52a16c0b909e550ae07a8134a8534f648555427847a3ad2a12c111044e0cd2a11c35d284315c438c53ab861608449d5541fa80a012c0dc541d8a0616c487f541b9246180aa0cc3f90c0d4e560839394a82f07ec3175415a79a504e39594118e6633b2a07c10710d550362ef8606a8171a0474c54098d02182aa03c7f1100950160da81b901aa024aa01c01b006210122b3ccab0ace30d2234c4c908d2128aa00c4cf0b954c9e0388077014202bc993501ba13a3dcc2ea90a48aab4fcc1b7454b8a96406c2b5871b1929152e2aa94010a953e662db8f988aab323c6548555186150062a685611871152e625854b199d4ffe767813b1ca51bd637986f90dea) (q (ReplayFast.packedGroup 6 0x4722a9ac6ed0b421c8a95ac71d0e420ada77bc5a91ded2c0602492b495cb2c045728215147554ce027852ca9a7179ca6955318d0e182aa97c0eb01de1662a96c5a90a6554ae34c925aaa5301d416f94f2aa4f06340c38d78a05f40bc30a8fd2a1d7185416690eaa68b13049a24b0b851611f4585552581820192a91c26f02b20d8c1b98c089c0f131c2164dc7a5fe371a701c5a70a692bde57b8d429bf3355470181891c2d2bde6fc81891c0d231657b88c515a62b7431a8ad895ef548ca928ad10c7a2b3a571cae31696084457b4ae3842a084c5714a718e6229c2a92c6370c922b5aa91c6450ca2195c68748c5918a34543208d10918b18ec3268d1a9107194c68a4879910623141458878aa43095c6d3551f87020cbc1dd551d865e2112a8dc15302a204fc767551982a604fc761493982a624e2a8bc02b080d545601b807caa27039c0b2420984120a0aa88c1d906d605faa87c4cf04e137d609f8df4aa1b15ec0be550b816e0c1aa84c35d0e31541e2269232a9270064a494367861e0d9aa82c1df026d540654f807b148d08c6028803307de08c2897c2c5225e3c7a3cec1f5050e1e72a49c02f080d3586018802f06360aba0a0c13902823522517c2bf05e90ce66b083391acd27de4fb864b145d0f6e1ed836ea683080c16d9144a56713341e8842ea3ff49d420c800d801a004442d49538cf6254a8eac68523a94726237926aa37b03a409a51b985c6093a8bdc1dd026d43ee08391c8a153042444a42f181960bc403250978962138a118c0510461407e1bd8334a007040c28b4ff18b4a48027cec11525513e3633e9200895b169c2564f498bce18aa77bd0ad0a5937be390852e9bd311cc2cb47cb80a24aca2c0c7cb0b01375e30c86132099348616091bc93430dfc1b886d9131b19f46f4498781a646e24c0c207049925ce2178031049925c625c83c3082d082e141820b0cdd0e8e1d1872292c3072c8ff495d9aea09746b049538bc219c24a4c5a1203d24e609f8ea2922b23d48b8490d912a23d699792c691e7032c03248e7842a3e72093c8a90e66049a46ec5e72505049e9a088a911ba049c47948dd91ce237405888a900b2015c02a88f50e0a0c2c1a5812d0352243405985b7125a15bc4ae84ff020e3e346f78de70ffe1cfc2ec86170c5e266a47ac8a91a4222a448280b291cf23744548021002a047c4c685b712e623d42b7892d03520d5445848dd81622374473910b1341237639788a8914744140c848558dbe1b742cc872106e11b4e764853f205d123e1bf8370816322a439980b0865b05848bd40b1915202c447988dd024f02cc2db88f4816b041c6f940b19146243436e88a90162028c0128021002a02cc7a488550e22230c196811f024e42a40f785a5290a480405a848f0cf6102a05ac67900b2115c24480b4865b230c36986dd11520164496832d0b3224548019097119734d46eb843b1ced0cb636d86d300b21c743908d370b46232c301832d1a6a375c21d907a918722a44c085b70b66258242ac9050e0e015c010801510aa252477b811f0abe041c71a485580ae01542db89392926266c42a88b0914722a402c805700aa261c0d4890d01661c1c7a48905125a15bc45185b71272266c458823d12a63aca451c6d30dba25d44b788a31dee16cc4b085a10b324aec48a83f50cf219fc4b6897111861bea49cc05900ae16dc29f853b133622c411e8ff0925b24b42db89389d5f16a487d498791523abc4c34feb87ea217a757c9050692228c2db88b092e726842db8972931b22a44c3c0b31a412456058802112fa1c8c1c2817a920b24142db891492cf0cec19c8eb4925f239c486cd211151239e39988a88e731ce403248a9915224347f5898d2a0206a449789670166016402b8055025a239c8f18713130e54144a9c5391d5d239e7f5898d12ce2434096805700aa008400a89530a9e541438a835d11ce047c0838df504ba379aa82d5011fd6263402b80550e0e261c75587111d65540e34283010d7949fe1be927eaa030d3c486492b92561822a7fd28304fa4f0a941c67f250553f63408dcb87ea254237dc6fb1b953c7e1628f1ea10716bc84154d38cf2534aa3dc5a528f5473e2d391ce87ff1a2c1ff529b8d0e4a6a4acc37d12b10106062804082e316940b8440d8d121032a68c37b29a14aee2d092baa5a703a40985165838a45921cbc2d1072d44de1c292d2894f095489b44a5894e1c7425254fb85fe0be405e54f9809e43cc08d54f7821245c2a7ac3870e4553ce06e916aa23b44748829170a1d30b649844083810643a2a78c671052218caa77d49f060d53b60388077095553ae25d857d122553a636e86df01f5539e91287aaa9cb178c1f786028007031400154bfa97e182aa71c5010a2949f6200927ca9c31414284911ea9bf073c88f4ceb809e047a662d3c9198a33aaa6ec1d30365536e019816f27f553667de82551ffd52b611394aca9af013411454d587de141c29954d38d3219c2a64c07300ea0dd2959c077256552f60f083709b5f36bc8028db505163e7a6d7d4bd050e0a346d754bd9b2e0a247c854bb8992172a89cd0db0c5905c60b89138a93f0b4c16c8670a85b17843408e990d3249069818670a2430b4c1414e6d814a50b26bfc5e10c0a5094a4f48b78d0222da49bc051224210121e6c6810c09033e1c286810dd6) (ReplayFast.packedGroup 6 0x4e0c3958ae98e662cb24e1c9c305160a1c6b249c39abe0a2474e49c195d2270c08389c095d304040818ae882db16940b64d379d9605440a28e8c84eb0d8c13a4d35819a38945fb4c83877e4b7a630cc831a21309e028840a97f311e45fb8f550fed0486027812097ef11e484b4bab859e09743b14ba980e221c415c4a058e0e27ee34c8f4893eb275c7d282551fc1275e12e82651ef925be99b934129a5098e131826b1f15259e1a3896711d925b6502810713ad24f649e825d04d2367249ed5211b7113ee97f948718c113760af8e01127a137412b84fa927b097413481391d51235e083810313b9230ea19822a912f2d2457a821717bd2246132802584ba3ce200ac025221600542b8415fa4c2057c12b8e3889f704e476344dd82723ada10cc8d70431005600a84c90b96170c73681db2a6d00960128014835319e4a4f869d0d79009636e84c90b86172c73681db2391005633c86c303521c6400a83ab2a6a170a00ac0150cf21aec34d91830d8606a488588f926121b7c38c80250b5e1ba426e872322060c041d2830506ba077c0ed87890b863fc42d1811d012a13ec44889f5185e461a448c86d1afa22441c88bab0a9e2ea2448cbf90a9e2fda27dcc35187e2ecc4cc89fa89bb19e436181a907561c620d4c6790352009435d86990d36460c4bf85cb0b8602940ef81e109f615c4a9a88910e5e30e46139285070a2eb4582824f1516025426e89f4912330fc6169285070a2ecc583824f152a02544fd84dd825a01ec4ae41a98cf21aec34d84dd0351172694f8385023906a62e180150cf21aec34d91830d86224498488970352172429485cb03be383433c86e92459225e2928570804b19e435d869925b2009421d86790d761a6496c8025086e005433c86bb0d36460c361889711224c247b788c321aa077c496c13f1df1230e33c86bb0d3602942e548978cf21aec34c92d9004a10ec21b8e76804b005433c86bb0d361b0c69a8891004a440a448c0170056558444b8408804b00940ef81d51121009601287aa8b9311bc333829e89bb076c2e5429f929a100a0d4c59d27ce15c2012c0150cf21aec34d91830d86007c98486e91a6a11247b280250e4614940d485c903be04fc77541a98b4a168c8798403256201440a4811b1ccd02c624685872a1d009600a86790d761a6c8c186c3003e4c242248f651a6a009429481a8804b1c8400a86790d761a6c8c186c3003e4c247b280250806137420483cf079612a40189229053e02c226ec04f0353052473340b1880619e43748409079e0f2c25494a301ae37ea012c6790d864ac402882a3004a19e436192b105461c8494f8228804b4ac410f94031afe11bc2e1401580b2009400a8679115202cc0d4870701623c1449688c31ce21eac69b84071a6a137429f8f9a89bb25bc49e84dd12da0f8431c907a9a6f489c69b929e835302cc4548715068e06a44964f05816616bc36e92951185398622686029cbf04541c485a927e138fe03b8075241d37e627f854d0a25264634389909b0314049d1486d9b0237e200fc86d003d26462d383fb29d922ee03a8e290dc6534c45d4871802e00a41174867a54e219a00fc01f132117ce341938e803f55bc057802b003e10ba0afc25d04d238c200fc0af005655bc213956f015e007c03b80710056009c00b8075005201cc46a8de1109a478c1ae886306ea4fec2289269023e1b8c1d383a5094a06cc438815f10ea08a430385f296170a2c1448e1e8be72c2c2f94e2986f25322713c6df0dc618a26fbc0370cbe549441c87549bc30de44334d87a43619ca6c2c0371f1d22064408df683130624702493f9b0a3c140c58e04912f02bc05588970b89235e12e826904ca3dea0afd2a700e2005c03a80290562235c117415b82b6057c89f48ff8316361a46bc07100ea1a241be82b690f31b7c9624871802e009c08c80ab026601c403988ff127e21c446b812d1bc117ce0388073036601dc7138e5f0be621e46a84b0b80e24bec03b8071094a01d47148e3f1aa62c2c730556faae602b4055807500e622ec3718f812add22ee05780ad00ee01d445d5573815a02ac03a80732ade55cc36f8f80aae755bc05680ab00ea01ccab986e31f0155ce0568029228a18baab4d5692add55c6389840aaadf219cab6c07500e655ae1bc8372a54f01d4039837b254d55a605680ab00ea01cc7c05567806200bc18d55658d0e180aab1c685240124a61c08928a1cf1784017827d06324a0c90990e709a205e423a556180ea01dc909555f84fa0df44ac82b92abb035c048555ba1c25344026954c88d711ac33755598b2643429c5ca57171a084c5765381a7024e2c594431f8d9a0c7aaa8c45908b6554424cc49924cd555e2b58ca493b7282408389daaaab3f4435d555389de1b0aaa8c0d908b544be069912eaa9f179c338554d84fa0a04116554b8b4e3e3230ec7030c3955268dc93370d7952a60e791a88f331e64a5455478dda0e2c924554585c244a48a2820511c9550e170800ea40b006c9025541808e025aa9fc0470066043404b553d86260cc2a5ec6890c0943a62d383fb0a593f4626b90e88f13076ca5e42198432095c12a8fa084333e2c12f8fd083eb032c15f81f500760a1c12f82ed0f1208620f4c5d503d154ee38e871f036d155601880290046006c1bf8554aa7307ec93255378a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x4da163c2bd005a451416347d7a5ea5322232c02d22890bfe6d88d50858f350c1668d4b11e60b1c9728d56858f350c1638d45059e356c3358d51059a352c17f836b1a7a0d841608d47004e23cc010899f1a7e1f5c6a9809d01c615f46d8877d0fda119c23283c325f6353c93492fe85ff350c1608d470132009c15e88f3059a352c01080bd058e351401682ff21f123ce6a182cd1a960af404c839d059e356c2688d5109aa353c1e184d71aae0b1c6a282cd1a960274071836106d634f42be8db10efa1fb423347d7859e356c04c84cb235d1e561d28d468ec7070486542cb8c260b3c12e82410f2a1ff43eb9578804700b404c938f096e033430687630046350c1018d451ab201b416586a91755008e3b1802900460264479806d00de35146a882d3099a240ea7680bc91e70b3c25b80cd03e21f7c8b082470f370cf419f93f08ec700a401181cb037e07246ab8d3f1a96134c4cf441b859e14fc30c8d8c86ef095c479420585b245aa04cc2050132354c121c4491ab1081604c8d53040a12d4ac14205883634fc102806b1a7a075c1bb42058132354c0668243040a350c0de8d5904ba28ec3b1441b8132354c0668243040a350c0de81cf03a634f46a5806b059a0e5c3b142438c1a090c6a782051a8606f405c879b083610a44ce83c91aa23534037803d072e1d9a3cdc2051476350a20dc41b0486353c1028d43037a113c6ac8d4d04ba240c01e8d5b0ece09d6036806f0f363512121c2051a86090c69d81dd1a960b3404c8d5303a234fc0688437096609d439b839784ba3562121c243299109d6102913f1a85090e04c8d53096608146a181cf03aa074c69e8d571a96033429f8856813335641028d43013209d40648d3f03a234ec0ea8d5703a6352c1218d4f0196351c05c80a5072e106c6ad84512421090e19f825d0c2a10ec29f90eb0022090a13ac099040a350c12e81bd04ea353c30a843b23fe28ee16695811a9509d61028d4304ba02640de82751aa201bc51d83971ab656046a5957f1a764f840178134aaff0b3419f878b0c1a4c1213ac2751477114420d490384ba0b3c481427587a202e42134099840a350c12e957f1aae12ec6a880990862110c51d4099ab0a356c04c957f1aae12fc6a782750e9612ec6a88065083600f42288a3b94763532ac2c4c3097a355c0ef92f884eb450c04e82051a8609d430684f5048a3514ac28d3b067e352c0e994c8ab0b077c6ab84bb0f3719ac6a842758f3656046a582752b07355cabfc1df03aa55faac0c1d303ba55fe1bb8d3e84eb02741028d43097635444ce845125f2075c69e866b1a8a07dc13a521588a2381a51dc4871cd920f61629214840b081405b8f16840b02dc8a28d3b040a0dde09f8d3a840b07ec1018d45040a20f469f81cf03a6051469e83771a9635241b183b11a8a35046a382b1050e28ea41ec0b7228a07ec41e5537876234fa41ecd4104ca35623c8d1451a85106e6aa92f902a6074469f43979ab2106c69f81d1072e4be220dc1531aaa0e5e25e80b7072e350c20d8f171a7512f626084b7097a353c6a98d5108a2436a1cbc61304ba0b3c0de83971a76074469f80c9120610c421d84430892353c6a692331aa50e5e167813f1a7e07540e98d571a960cfc12287910fa60e5a20dc13f1a7e074c6a581d51aae1ca426181451a92049497c9581019a01846a98d592afe54dc41e91590836017c54a84511a9d106e29f841aab03074c6a582d103aa355c26181cf1a7a01ac0de876b0fae3564a9bc1d31a960b440ea8d570e52130cabf86970d5654daabfc0b70c1a093aabed34100da3512abdc295060d485635582f4a3d3016400f80bd25d20af417082d71a8a350c6a381f723d209043ca87d7242955e6167825d095e134c26384cd0d2e355c6a98d51089203347a485b909c955de0668766aaeb189cab9c4d5085d3c5e8a2802d02691f9e84b82650ecb45cc6a046af81b6470a348c4b30076112484b87550ffa1d2c3f387db019a1abc6ad86a90c22139478b919f1aa2133c6ab85b70d211abe259803b0892425c3aa87fd019a135c6ab86af0ec955be25883c108c554de1d88d46aa4310c42218429079235328f4c01f0c2a184c6a791e91ab504be30682db1a8a0b546a382e31ab60af498c881f025e1a5c3558d58825f02ec05b87292a1d0026004800b025d3636123876f1b194676356919caa1f172c6ab54ed81b6532609f8d3ea7e335249e4c3a51a954e8e09f938f826634ea9a2c7db216609446a7860d08364c2621d8d58a19712d486552ff82a63552972c1e10b954b661d28d48a58b44a46a052958c263562930c72b2791486e25984b51a9e3c7c6ab51af85820b1c6a391af1a89466626585caa3070abc972513f8c2a356286ad2f5086e097c01d9097819a01927f8c3b11a913e6e06986b109c93e3e03691989ef709646ac4f5781a60b3c12b843726893d5600f8d5897571da440f86929207184c5d580018002002c4814f4980de12c43b14f1f83aa134c2e54f1383924b7469d4f059e0a09a478f4f05858a1ea43f38f129dd71f8c3a992df000e0192765c4c10cce356a746c3a71a95257e341895e9cef10d421b90769ce3013408d4e679fce38969b1810926c937ee134825f1f79378e6f18f57028a3a4a6f1c14702aa3a2a6cecb3f165a157458f4d7d828e053c0a98de29acb) (ReplayFast.packedGroup 6 0xb1c1b08d43072e1e2a008c23306c2350c0048d5702ce34f41bb8d4f058e008430c82450fbe1e2c8ac91611ef6091c6a38011238e106421b8d52848b00246ab81671a7a0084013809900de3544267859327ea02f2119c0091aae059c69e8099017608cc0378fcb1aa108ce1198d4706c2350c16387df22c209146ad82df1a8a095c8d8424586ee353c16386191ef60912119c3611a860ddc6a782c705b20b4c6ad8d450c3201b41198a0286c300246ab846505b6351403682c705aa351c06588f31a760b846a581c90ed61fb417f80bb0132173217fc1671a7a0ddc6a7857b0b26242c6a8423789ae172a0a0c4d712fd04be267955881c700840138099017e033405e84c91aa5002601680091a86451c6a580091a8643ac6a380cb11e634ec0e5802d049a04bc8a2400991e634ec004833f06c2352a004c2371a8e0ddc6a781411ab6186417f88f31a76072c29f82c701c61f84004876c86c308dc6a388f31a760cf496c42ff86ee353c4798d3b01c60b4c16b8d451a960cfc3b78960828308dc6a388f31a76072c1bb8d4f0a7e0b1c07182d9175609d43b68141067e34fc1d48d4a828308dc6a382d9175623cc69d81cb06ee353c29f82c701c61db46c68140801b18647bd800c846f032c4798d3b03960ddc6a7853f058e095c89f800da4ea003420e416786ee353c4798d3b058e01ac0e186291a8608dc6a382ff019618340b38d570a7e12fc3b587e5083a004412b885a82cf08dc17f862911e60564a7483771a9e059c25c8d511d9618ba0b3c4671a96009c11b8d470836008404c80cb0ed202f44798d3b038601ac16380e3227a1ddc1ce836102ce15ec9fa4467846e351c3148d4311e634ec19f8466846f08dc6ad88f31a760084013809905b22eac4818769846e356c4798d3b038601ac1bb8d4f058e12bc26884d709961dac6a88d571aa61f943b442ff846e356c4798d3b038601ac1bb8d4f058e351c065878d0ed61f9417f84d109ae132c6a88d571aa61da61e1853f086e105a17fcd4711e634ec3148d430ed20cfc6a5841b02b200bc00c8021004e02643bd88f31a7608dc6ad8d4708361da43148d43067e352c9728d570196070c163806b0f1a44f43bb80e301320e74335836105fd1e364798d3b0c52350c3b4833f1a96351c20d82371ab605641bb8d4f005e00640108027013212e46a8866b0ef70e749f98f808ed3351c20d83771a9e23cc69d8021004e02644428d4708ce352c06582371ab623cc69d81c300d60ddc6a782c701c602643b6853f1aae47f48cc91d888cf106c06582371ab618a46a188f31a76070c03583771a9e0b1c04c8769227a215c51d87e90a7e35146ab88590cd635441e184668ed30ddc6a788f31a76008401380991109106e06582371ab618a46a188f31a76070c1bb8d4f01c6026417282df1a96351419f83630ef628ec0b384bf0af645a46ab42378c52350c4798d3b03860ddc6a782c70c32130411b841b1a8e032c457833f145e352a20dc23701760ddc6a786291a8623cc69d81c301c6026416982d71a8a352c0fb8363067e106c4748d570f1a1ddc7ac8166846f0ddc6a786291a8618644798d3b046e032c3f0879b1a8d08de1bb8d4f098218a46a1861911e634ec0e1806b058e1da43b591350fca22bc8d78d471ef608dc008812d083946be4798d3b0c52350c3cd88ae9b1b0cfc9e448af86ee353c26088f31a76070c163806b0ed61f943b491350c52350c30c878b048e004403184188fc30ddc6a788f31a76038c0108027013202fc06680bd1aa613242628d570fc23542314c629115d2fde1d48d3e947723cc69d806b03860b1c51d4885895e12cc3eb80bc8c5323cc1bb81590c520b8c2324629a9d2389c31486e101f51f562638d5286ef22146a188f31a761f541bb4a2f85ae0b746a38d450196095c7c74885910a36344798d3b005a189c1249341228a356c6ac8d471a8a0b8435580cb04d2352c0e493190f6228ba442c37711e634ec01692f9028a04fc25e8d491a7e356c4428bf69d1b23cc69d8021004e02648df80df1a96469c19f8d429b1b0ddc4798d3b028a04fc6a48d3f115e2fde6a1833f1d1922be016824c8fab0cfc19e8d4b0d2f35241d394c886ef23cc69d82c701c600bc1bb84af09a6133426384d51aae35446a98d5b039601bc066876b0eda1ff429d8d550d2e10ac218844f1a9a35643548bf68d2f0ddc2698d5711e634ec25781cb098e354c06680e3058e13346a8806f0eda1dac3fe8769103e13546ad860d1ab2112435484e50b6e1a5a1bbc02f0faa109a002c25706ee001411f47d591e634ec3ea81cb1b1a355a3eac7d51a9610c44798d3b058e00bc0108027085e183497c813f24d2114469f8d4d1aa635644cf803d019a486c45747d5886223cc69d82c7005e0724217860d25f204fc93484511a7e35346a98d59243600f406687d5115f45ac6a38d430d6209a431387670d8222ba8b5c25d00021e2a3eac8f31a760b1c017916b05aa0b5c1698d431a9635140e4806d0faa1f7c0668d53084e114497c476f8ede280a8b5c8f31a7600840138099120543ae16a84648fab45848fc8a028ef71dec3ea9246a19709a46ac4db1891a1c8a42cc4af09aa135c2688d4f1aae35442be885888cf3d642334d8d8132172a5d5c021004e026405f80cd017a132c6a94a3b8ed21f548f248f38132)) (q (ReplayFast.packedGroup 6 0x353c02c80271a86008c04c88f31a7607240e181cb1a9634f46ab92e900e6434c6a28d5b0d5a04a47324001825e354c04d800d1a9e016401180271a860b0412b80cb001202641228d450002353401e843f04061d9c3a5806f0016450c6a8823f099a4ba41024001848a351403a809b001a353c02c8023004e350c1608257019602641e482330fbe01bc6a884cd017a0b7c6ad82610c1a000421890da84c3009c6a19295131108ce0068d4f0466109c01180cb004e350c160800d1a9e13346a8825709a6355c98987a9025e354c26a91ef1ab509160978d53013600346a78023004e350c1608257019601b47c787df0c1a1d3c1018d4d079208cc704912f1ab508ce01180271a86095c0978d530e9e080c6a6800d1a9e113c1224203807a10fc84b412f813600346a780590046009c6a182c104ae032c04c84c7025e356400f80bd05be351403682030fbe3e3c3a7860d24ba171c6a64203825e00346a78059098e02646ac801f017a0b946a581c51e2634f2097cd59025e35446ad800d1a9e131c04d8023004e350c1608257019602648f4820324e61ea441e42039a96131c04c81cd2a1d04be0068d4f2566009c04c8009025e4334119412f801a436c6a7409b91e64be4257800d1a9e016404c84bd1ab6026c6ab84b50976354c6a88451229a267434f84f8813723cc69d800d1a9e3c7ca64400d80120264097809b001904a6004809902524e3a097c0230196009c6a182c104ae44fc1b08d58801b04cc01180271a860b0412b80cb1a7605146a4800d0c1a35641b0873d097e35446ab94c90406354c861812f0b0e0eb40dc90c4801b34ec01180271a860b0412b80cb04c2356c30c84c1001a2624096878a84c3080c6a98023004e350c16082571ab2132c30a873d1aa219ac6a284f522861d2c92e92f91a9a114c69842038046009c6a182c104ae032c21b84b3227e1cda013c20305b635141718d5b0046032c6ac82690d56009c8ae8d40804f008c10182e31ab635641348057019600240fd80270f96353492e82610ea5009e0fd802304060b6c17180bb015a015c004802724ba35340288033079e19da101c0230406353c86582748407080c6a980570132131c7aa80bc84eb4c241018d5300ae356401180cb0132007c05e84cb1ab63bac130c7b11079080e02b802305ce02646ac801f017a080c6ac844900461ac413484d905ce09846a7862708461b04548426180463c143508d5a8047351c0118d58840b352c19f938e83ef00f421f8d3483e70b4cabd41bf886e425a011c099003e008c30682ff037e350c02b82c7263e35040f98d4f0c22356c00882ca83e70b5413a87d4837f008c00f80990c2618546ad8d4f05b20ad2011c02300aa34ec0048099028a4e8ca9b8d488047008c12e82650eca350a011c2611ab6007c04c81f70046350c31682cf03e646ac05e8d45040a0b5c03684f51a9645840df88f31a764be40e4833f097a45aa0dfc443089635346aa8945097a4c3c6ab402383ee09846ad801f001202648d380231a9e45cc6a081bf06ed008e25782d5003e002404c884309a610942118d531aae0e5c01a802321bd0e5e16a801f0132210c6a984490d52033484b87530eaa20dc3fe865d09ca1c2c2e785771aa907de00f809903ee350c16382d5263e350410283771a9e210c13a8d5286ef00ec7868d51098a0b2e3488d5283ef09846ad8099059e07cc8d58d45040a13d48a1874b03ee353c260836083ef5484032803d11e6353497c83c9089e10a20f9c2cf003e026405d84af040a0d846a7884309a613346a98d571aa21aa42248f490596071c0e681f71a7a352c6a2836b260607cc6a0436188761cda0dfc133037d098600f809905b2098405e42ff84ba09946a1931f1a81098604c801f0022354c2688d5109aa353c8cf87e50eaa456403784d71aae12bc22480cd04c2350c3f3803b0ec909860048099261e352c9d18bf68407351c35880cb049607ec1018d411a8a09848ae427585fe355c25a80cd263e350401d827509aa13346ad8d511ab2112413286a900ca34d43aa8d4d0ffa0f2427285cf1aaa113c215427584ea02644c142ff8132134c17f82d504ea260a17fc4d31a8e10bc17f8d55088e033401883bd07920f446a68d51096252646ad86ad17f10bfe26989450486353421792b3007a00ac6a88d59058e351c13486b11a690b1e04c91a704eb002404c80db048f4e8c69f424580120264119c13325f1081647981bf819234fc0658d471a7605147f841678cfe0aea071c43b25bd009e04c80570ea61ec400f80bd234e0b8c6a38d5b019609a441e402183824c4a008c0df040900261bb8d4f02ce34f400484bf0972355c45f8d5080130d846a180091aae0ddc6a780990022033406580e31aa6351c05d8e8d05b20b4c2e28d5b1a8a18645018d3305fd00461bb8d4f11e634ec1b08d430012355c0108027002206fc0e48d3f1a9605046ad823310a2354c7ab83a91a8d08ce05d897e80230d846a183771a9e08cc6a5801105ae0b741728d471a8a356c03681f70c323dec7a94011848a23cc69d83611a86004419e8d490466352c1bb8d4f227e091c7bd8794848f0d846a181671a7a0b1c0168f8f10b635140f9836b25ae350498182852262351a008c3771a9e0d840088d4284670ddc6a788f31a760d846a1833f002300446ad8275227e) (ReplayFast.packedGroup 6 0x351606e8d44930f12dc4c34083870a020a001c1c50005244e12b8e9a897312e44894c4188a2310279cc4792add1d7636a875c9a6b037c69a4f1386024752787c0372a49069634281a49e1b1684945476f834e1dba782c67b244d3bae33c952a8307075c0c1449981b21262771c37f29b53b5633c94a29d9719e49ef46fd8dfa43f275cc31d27393a6e17393109d1b032c7cb41a587060692234c5a308d139de327935a9ccb0f241e985329883131c8764c37986e310c2db8c409bc7436c91984a892ab19bc33a84d512a936e61bc93fa9b5b03549334d8d809a44626b1c119023a013c95d4d5b8512545269fc1d925d1320e1d08722911f10cc6414729839a1ca444744399a7e10e473b4d3f9a7e1104223906a9a7f34fc836475d8db61b8c3ae45e9822604342f44d5985c2093a4a0c5db128218d49a384249aaf1a14aa34d5592d61b743894d53860a1a04aa949338d0a0c0449981a49aa31c1c976900b1d32353e17189429a9b11748fd845a859707541654d4b8716558a6a4c30f1c25351e34592888c3b176c30e4d458996026a6a1c68521c91dce3b988129a83191c11e8ff49a7f10fc8444d3d8a0a4ef490142b587060ad267cccf902c228ca69dcf5d027e3b5269ac4cb242134ce079831a9a6317840678ce787e6217a660c565192d32ce33a866f05be1a92617d5550d85158e61785631862155c64749c38b4e14b203cc0791386358a5fcd26f1e1d2c1eab39244960b2c143978b0697ef04b41a24769825a1da25d5c281041928ee1868324945f4e5c45c4a07842a280e31d89f5a7a60c9a4c1c35d275e23924b6cf47027e3aaa38bc38106ba0cc436f871692c319ec305495f861e212218fc217104e1ed418f85f692b7041c58b49418a924d7a49ad10300b924ce115822f0d0a462a48cd099241d242e3958ade92071cb457048f38e164d42474c1e1046d237635a8722917f0c3449948af870251aa442c3f32a61216631b891880b30164a55485782f606040ed8596907b233c77147d78fae1f9c54e407980f2270c74d828d1d7120de92284268fdb006c016811a8fcf4c6c3eb83df15191f8619791768faf32cc98d47d592da040c0808b728f3b035404a479b821243623cbc68126711e46863879108a91e561b1879c8f23131423a478d859a0954abb478b89764bc23c4c04d009206e23bec67f22191dee1c186852a691de602393688edf03543b6c04701211da6080834b02ae511444a4765a1c643b23aed24508551d163998c7c84eb1c74390827525560cd23a0c50d0a1642fa248c6ef293a1b9a15cc67505721344248473d998a343239bcbb3189a30fc4078c428d2f1a5c31a863f15191a5e547864b159d0036006914b0d2e193c3218d0e8d2f452c34b8d1484c727d412d82628d3f19f449a46978be2452ca3b4419842a106419346918bde04a232ec65d04be09547a2465d9e76095c79c4629990613043a046278d0a257a2fcc02d003208b22fad28d0c0d173633f827d06fa0ae22b5c5a7288d153633c884100a2489a012c54d04ca00942b585d51f0915ae12e8f888a9b15347a18fbf0baa3ee22a6c54d04aa3d3c2ea90008a9b09547fc44f58d322372264c68506021b0a25ec69d2431119e960879686a31c14328854d1bf20d443a24465870e527419a442587ca17d2211c3fd1ecd10762ef941888371a642f94419914a17e21dec3bd0206041c4ec43bd940e04045ba43618e360d842b2856b191d0e5e2b29556850f01dc2679306807b00f46dc8d99050e36ca1bbc71f07650d8638d8ccf0e36157c64a42ff8b62338216dccc10b6e339a167cce9289233e2051d3ff0146051c0a78dea8597438c2e542c78dd6463a15ac30107650a2ea8d8de284eb0fbc200852b292909861c3831502164a82123c6ef29e909161f88e0284871b6c36e9290847f0e24943420586fe0812119c5770a5d0816949947b0f125002101c1eb033a04dca74412f8cfe09f433a412988de48a2070c37f0dda4922051c15512b5027625a81cd1045026e172930a81330474706405d870a0eda003c4b5018e11ec2be81650efa1de43f6875d08c2001c03f403d807a401c1458fa0807b0a341448f94804f0764a6e402381a248da006c9411b5a421462e400b8d4a134433a40058cfa496a000c8f31a765324002800101b6351c15f8d45058a356c1608d43013a23cc69d800b1a9e00343a593450a7e05046ab400d8002036c6a3800b1a9e00141618d4b0582350c86a92c48017001415f8d45058a356c16090b31a8500164798d3b000253b4002800d09b2000490d80e080130c4480f4005800a23cc69d81450d2d00164798d3b0002008c8658001017e23cc69d8d4b0392002c3ef916110461d2c054809b1a9a00246a1833f0f160014006860d00ba06fc8fd8d4e8013002401d8d4103f600040539144801323cc69d8d4b0392000405f800b10461d2c053800901324e8c69f92f51286009c6a0400b9a9623cc69d8001014e028c004806d00de002c6a28d51007a35040fe87cb1a9a04a404d874b228604bc4a18d42825f0cfc11f41298002029c12b879081370004004809904064bd4123403d91e634ec6a5825f2afa350c19f8892804f097c00080bf04860192011d4ed1a8d00364798d3b0fae00060048099001a353c000802309a6355c0e5938e804700040978d53001a))) (q (q (ReplayFast.packedGroup 6 0x14cc8ce85090a0e088410d80329da73b4c97cc1d1026d4bd602582aaa5e305ac95052e98b524aa4297850923f14b6649c8dbf9e82051c74344b98afa12e202bc7050696015a41ec83d028a36f696c8dbf08f611e46de4dbfa07a11fc6df52d99b82414423e903ea3f347e40dc52c5828a3bfa7a8d5191ea10036006905aa583559c41b52bf847a38e2955c7ed0669419606b809480ab0154832498580aa261249fc055127d35b602a8d6c919f01544674d8d80aa36325aec05516b936e602a8db892ab01544aa458180aa16022f4c0550bd1351602a8d449a7f015469f4c2f80aa30ba48cc055123117d602a85f488cb0154232474180aa1d02143c055050d09d602a827489230154248493580aa24d225ec0550979460e02a91828f9701543e5401180aa004204dc05501354a3602a928ca54b0154a9f423180aa08c277bc0551ded4a8e02a952887b701541ed52a180aa53ea94dc05529e53f4602a8fd09dc70154771529580aa52b290fc055243d158602a8560a5270154a4e527d80aa49f2948c05529294a2e02a9466a51301549f9528780aa4fea8e2c0552389248e02a892292cb01544b2528380aa4ba24cfc055133d0c0e02a8302a4e30154938485180aa2142869c05521a5440e02a9102a17f015485f40bd80aa02f2019c055006542b602a90aca15f01548574633a1b618ca93ac6ef07124ae2939d2a528e54926345910ca48f0e14a275237914a3c2291ac3050d8536066c08103257d48ce2f394f0a1030e142d58f8ca0eb194431b8a8e951b19145464f31a10241d42be8f30a43709f49e1812ea433025c48e80470a65314e04b891d00922582615cc331856314a6f4c055119e37a401952118dce426602a9098a03f168c8ee5001a03e40028ffc64d189d172638f85c8a3fb19e435f51f9a9be06ea8fbc3eb138547be02a8111294104ce07481329d2f054474b51e984461a24a5251e58d0643a28eac30b064546768ce8334a38f045411f86e52a5946fe08a823f0dca14ba718cfbb04aa3ff24cdc2571d6d25d633f8670871f1a0c94f4239861e08e41c78340925f15940819006920b38c412a8e1e9163046c19a48a9865e461a059c1031bcd01564978055016622a43978905069e22c2093c2e700f60a4a02ac055125d015e096830b27b50156093805700aa235405988a90e5e24144cd88b112ea227e096889ea36319e494f412786ba049a7fbc63b1fed46be2d092a2a35b513472351ab82a619728d3c2551d5136be6d7814700f122464488f4304aa3d3a49ece01031a24f28d1c57b08e905962bd8164a33b1b942995199812606ca831c12d1d253b5e76b86151dbd3b768318edca31f0e2c046868b0575462e08a83892a5a45d63728332848f1a1412350cba1963fa28b5d0631db542c614083749a2314148584c59a2d645d4688865318b145d6323863b18a545ae5498ad30c722b62713c731121518be37186df0dca18bca1a8e26a2c719bc33a82df0411456e187830d1691384634383fb0b4e38421f9c3f32ac943f688586db0c0d42462d48534a0cf1b6c36e856f252137e60818df89eeb3dd41265029a32a0d127bac5e503f618126bbc47b0f4d31767ad813f1da53146395939e91034e049c54187830e220250dca1b141e16ec5124b878d521ac4814493f80e6458a0c3c93f031a061c6bb488396f643f45c346598cb251d48488c510cb62b4232cc65918ba220c56e46598cb242443268a928baf3dd42eb90a08b1f3c14aa643d78b1e133c1eb40218baa0082379c6f70de50206258847b09c245d40405065a15a14ca810c53d0a764082831d0650a7e14ec8315065a0ca14f48334ef38982456a644c72b0e6232226b6c6e7119f14342858032907b233c41e8d6d08fe3bca8b4c4b70d5a13928aec3830775453609784d1250528ee5c98a3b183515462a8947e9e9719fc2f7827b0ce1392e0a38f4a9bdb04ec0a28e4a829b37b40a68ec8a2970df48a1c27d238105e60bc913f8a1a03ea4c2c0751309204603591a2804312c40688021102144be5d68be108222f2a88cc0a5017213e287ecb950b762df2681d3c51a0543ae2d985b1187d43a637691f6a1ab0de41b750c3a1863dbc2e7901aa1970cf476f50c38ba2406a859ceb914be084c10a8aeea13f1b7436d85990e3a19c2844c4b723392c2e5858000a047427c3559022a10b32ec2af8d0c83bb07740e883b48307060c0d94f1d836606ec2d2948a83073c740c1506d80da0afc3ef506b81be13e280fd3f70aa6312a6d5c06d00d236aa25cc4b9235a25c25aec68916ba1034491500b84fa254a803c3e526ce1092800d3f7187a15a46674ff58a7214ec76b462b8dbe1b8c31544a38952348c2514ff18a1204627e5d0e90dc24a6a7dfc3f31e093e5e00b9516973f134423a4b79828e37b25aecb5d0c05235e46b8a0b02022de25aed28d044a182a2c0c40d28350d9e2c0836696832d044ef8109173d27c65ae89f10212302a3cac0cb0f293e560c580029f1f07140e18eda96ab04040818b549f1310c40324b77a46a44524edc9db020604045bb463d983218f460b4f859c3209a47054f7b9c3204ec74b4f578562094410c42c9859a0b247e14f5595c21cbc5654f5384a2092c17189529e93145c9978a3a90af215c2ce46f38df21bcc5ea4f458e5e338a79dd46d0e0a2fd274dccc519f5) (ReplayFast.packedGroup 6 0x2cf289cc0a7016e07ba481c90315b943aea8581ee989b1f2c1e5821f08112ebe3968bae986f44e461b90eb1899555e624872d0e6a3132614cc290e5a30b2a99c72f1a25545e2ab8ab8a93b4a9c43154178dc21b74a0b5291aa2e112421f9042884714a41f584228ad315a42ab8ccea1d30e04948800910c5429e1fd84f098bf1a1c8744c578dca14c25c3cb87214e409c356909c919302ec4644c4998be3122464c0a921c6232261dcc57175e30ec44f8a909ad71cd46684c95870245cc12488e51ad60cda17fd49d20ae10dc82642cf85fe0b3a625cccd0e5e338261ed345066530ce0968ab8978b04b45f54bb1992a04b45e249f98ac630f44fc8c3318962ec40f388ef02064e4a50bcccf03ce285aa24c12d17c90b3e6668d0b0b760b3a17fd44905fe0b3a62fc72f18bd457e05d915e9b970fd4a578dcb281a1c741979532aaab413c7f1861520c1554e87192fcaa2f415c221903ea597545c19b50bd87760ed496582d7217955361ae88d4aa7f18d4a9bc5db200d54ce10f8054aa5f1b2c28a4ba98d0a01d45d454d58d121bac9684f6d8a6a1c8419a492b8e421c7c4954591a9aa467420092908663088c2c883871eda0cc41f483f92525119610d84648847108c199552b842a4e62a94c12d1485549e8c58e5f07de4a52a92c3ef2525548e089810d25194e7e89493410f414b560808326a333040c08389cca2d33bfc09b91bd03a24b5279dc13725ba46f405281d1233105a609a813701e605a2211c6e5084531661c2939e951b2a3462c40d381a645a237bc6f71e75356e0608d5a83d303440f4537398a24dca93ed27d215f397c85754f19cbe53c2a51ce5f294522761a5889ca4370df490d51bf8b5246fa1f6c5e307d954860d585270239056e035815a85730ae4338478d80761e32101c1ab040542261629088a44f0e34a9143dba7f20f6a69ec6ed1a791f9e3439226838311dc3f340238382008a003c1c7000d546e33f955ea54b01c495241e9838207a2690c2571a4135fe33d8d7ea52b4a540885517809e4872a8ad1bd026a0c5494e527d9cbe49f2a87c2af29ff013c20554fb9cbe52ae8e394ed047d264e1c4899288470c4c9a2842325254b5673a81491ee535261c88d48a04750746494b87970e408a857c115238e54b411394aa854b0a9496a40f981f242fc01883d3215d53d60ee8136a95f089c20e5409861652ba9f9c30b17454d661fa9408a4c713ac2644d03a6b2340a91ad19b0f4205ac13f80bca3d30e0c34293f31e253c1e1c391e88c5f1b643174af789de48d247fcaf72a4e23fc78342db85b616cc93154f38dc60c4c18a94a59246217a2ffc3810dd64a74a52811b0bfe03b218cccb50aba341a0bcc31902f122c6018802f003a08b445854f1822a0e248c5833329db0fdc1f39292a9bf0d641a98a4ca4872f9c2ae8bc682230e24921833702224a4aa6ed1ef0669536e1c491ef25260cca2b3c21f217e47bc2b354c9814e029405481ed073a24d2394c4c30e5139c619883330bf239c2955c3132555522e22b89212915505ea0b90aea3a34d6c8e886c31a8a0eeaa03c11d1c414f6e8a993da890b501c24242b3a7e60acaa57c109266152b606a82b6a957087c85654a38b520454a6a91bf0a5e142485f54a190ae4aa267cc68b21d1308e67c8c22a93b112421d9046a93303649b654959cda0e72a45c04f023551ee08e8000a8ef52bc54a54758e561ccc5f354738e5651ae3998acca8cf297c3978a56a7eb1bac2ff93f4a8bf0e2c163544f81d654ea1f6c3ed2ac912a6076811a810f021c254544587f65592a1ac5e30a0e43daa19c359020e159486c53199246181a766c1071d9a23c232dc0310cb5182e303860b0dc24c622c0c6890b01506e05b90bd814a0c1a32dc02f003a448c344941a8cab029c05d84f68c87190c38590bd1522191462b46438cb619543218ad6a21f4c5488784f6a86302a46a6486da5ba21b2a0dc01f12464a3430153fba7f6116aa0cc69b04e150060538090a7ff1a64a8153fbaae61aea9fac51b0dcd4fce9b682b6a7e31b8ca198604a7bf16c468345cbaa0613246a282b489db139c361446988d2172a273c4ed09ce02f29bec4c90706125445e45598ab24df464853db923a11729e9c3e70ac14f26018801d04594f0e26586b709de24fc1db4e779cee4f0a9e2c7331a0d41d683a872b2785340e6818ce4a7872b543228d12a0eb1cac73bc6370ca22b6a546ce7720ea39dc546420b841619ca4fdc4f321da037c1dc48578a0a168442b80eb0b390a46a69869913f6540c14853a9814a50c2499c38312654e8e33c86990d754e7e0f681b4a73b1bb428286e6a72f13a427780bca71f517c59a538ba5ba466a8e2d36723894d1608b9344a6d3172c0ed859ca6230acc98882b6a6cf54cc297535b8e3a1af2660c5591981242e328864912154d16087803290db03a4436531b86fa53fa98cc71d0a594c4e075811aa2fb45f49d4525b8a0251648b8423b8d0608ea8bec72b22f944e661b85b30b7630e269cc6831a7131163978c448ebf4d0489c46a38d421a8c05e44cd8d421d7c266925a8c6718cc92d5311809208ba987c1d912914c2e87190ed09913abe1858858989f1bb47574a8d951a313a984c6ed0b520dfc95c476983ce154c3b44a8b869e2a2a983c67d21d14bfea978d62a3070ca48c152fb870e)) (q (ReplayFast.packedGroup 6 0x9245428a3d00f626b2124c26904ba40941248ffc830f061c12a88fe845b3be421f8ee881df1b9428380c3a68a0cd202cd0db01dd003600283810dde030c47283370dca1b7c371800d25722ebc293852b12c21cdc33c86990c650036002838101860cdc08b88e50dbe1b94a8a8983256219648be822d0a52219c02c862f175e098c2b6800c845b030c4c192b122fa19642c4889b018700141c086ef018619e495c822d0a3e14aca6883330dbe1b8c18a83130f96172c8b1422d818600141c086ef25723c141168577187a160c34c94d3022e540c824422d87021c543158718818700141c080c300a20b2c4338a7102fa01441c089f9289619642fc93c9045a412433e8691213219d4148872521821eaa165c005018605f402883810cfe088c10d858f0c8619641f592a906663e5c278872500b21eaa0bec3810e2a1c6436f85290665030e00295151e0a030c32c817d1e0a4f241c085770bfe4aec2c185e70e4a045c6e19049052105f633f86430ad2416a061cf05000a54541c087150e322354aa5957909e21b7c36d8333022e043c293877d240208b482493c91192025c14888cb18522a1c41e866108ea0b2c87880c302fa0d3c5448a3d11a226b20bec17d187607d48ff869695130d3c5458a890b6e2a52165d0bd24a60b2c84f4a8b95162eb22c7c0050a52043c33f8223043619642c787cb09e23e5c203909907921eac09788570e4930f62bb85fe975f0e043778c952a860eca549ca932b1e1aea549d20b2b1517fe1c085830e6e045c10f943510ce17fa543cbaf176515a62b490009387270c4c890ac94e3087c1f785fe93f30144294925091632a6c3978aa49137260c2bb478da2720ee22b6c56d2a2d0036962800c8e6f5424546873687d7169c1f593270bfd1cde95d87250ad2559a392d001186e170c8524643870215dc38a910d0c571b7c29383328bff4a4c61e45cb8b96104a2c7c52b07d64c9c9a24589aabe15a69fb85688b0745d4298415582aa3f740a38eaa82ab05540a28eb28aeb1cb46494415aaee1d9c0608dc08523436c9f0867683eb07d43098615209d07d67eb86111fc505f682b904308fe37120acce8f0c2a3a22077d3050ced00161c086ef01de4ae40028983256215d42a5815902fa4d6c34c91b9260a2a3410c91690b0622c46e18a9282fb03bc0028159293a260c2a5857507024aac958867906020c1412483a502fa1aec9d19305097a2a343d581bd29b23ef4849909d1ffe41a4544889b151e10543c6417da55609242ba817c82b3260c2ba83812596239487083370dbe45f490e82911b860074215400587021bbc07792b90cf207d4002835d076215d49ad86c30d361a6470390ed092a562a002c1f5070203bc33c80050d86561c1d9400583ea001407785cb070219e4981942129a605642ba93050d6e56320fac38103ea5624a8f83b70aea152cac141f587021bbc077830105fa56041ae83290aea07d435b92452b1907d62a5857512860cbc33c86bb271615d4980895302fb18ac8be415992a619c43718e7081df0e0418e80ef255605642ba854b25621964a6c8fbd02fa3dcc2c483a7076241a481381f520124d047ff858f067e4be477f458f94e229ca2c4c0ef02b2152c2ba92b12af505f60ac857501de152c958865922d246f4a85415981de260a07ccfd7086e3f6a077c6ef1b624a9c18894ef284615d42a58005065e5184acd8f0501de436ca3c872501f21882077cdb10dde53bc0029423273e15d42a5832f21f20ec4acd867b12fa51840e791bb1e0a089c0ac83470f5645a4077817913f21cac39b40ef8a9615d40be8c4d0b1227e4321860d01de46b454340ef9ce639a471a8e4721063482002d4230aea4e7c18883810dde5344026811b01d603bc8cd837507360ea4aad858f0cf617fca7c83a323761c2424680050c421eac80754ef9b62508c2ba854b2b020cbc9c5d0f9230d491692293048017002c33850f9a2f64e2a807c563201d36c687c94ef043e088c6d89139050553bea1194ef0a960cbcace54efa1f20e04acf8f07043e178433d94ef2b2e36c2a77c0db29dd567ea11854b0aea55ee32c957aa2430b7c14150f9a8460e04ac0832f2b3e087c1118db1224243e41db4db19e0a19ec2f083810dde36c2acfc54b2b3b15d4acdc65922d136c69098db1053d5666338867300ee4262543c9ad02062a1aacbd0f9076556261c0835d077554a6a948a38aafb44e48a24583899206942c18246a0ef41fc22490768c571bbc35b92252afa370c263842d0c5656228a3c249228e0edaacad59504aa095c7cf55959f9a097c7c344a9809e12a2458c32b009e22c4204559394961cbc52255919f76097c812558fa7c256363d5917cab17370c8be5589a416131c21686311161561e0e991baa35b561c12b91acab0f38d409d8eb2ab0b1b7c7385583a2f6461aac0d5150ae20a2a2e5c8a10b9549169f086238c464912abfc25d04d625b256dcac70e5e2b6aabec49508052a4e54a872b152531166228c54a01f51dc133d00f04b6099c7e648ed92ce23b4768833f1fbd3a5e0a28e96a9b33ef4a6c825f0492409a8b4d1691ce955eea8a905ba58a416aabcd17322520ecaab3d07f1b8610fc703909caacb0f243d55169827645a2ab1c02f003a046aaafd07f087e427488c9553026e55667b9950b827e3bfa59ec7310e56) (q (ReplayFast.packedGroup 6 0x12a62c190c71dd508ce377888b0e1208cc28784a92a1e0034ab185218ae625e2254c7090466222c28786ef0951143e08b9099273908ce0c0888b01fa55042ac85210b5a003447281350236558c1a3804f0a1e46c4119452191161c24377811707024d4495c8521242115664458559001a0e0495585732ac6248c4bc4559801a0fd44b045519e122c7a119c7090dde23144bc85470dce176444d88c50de615443878559109e209c40082330bed2c3e11f8b0f1a792a162fc8c1f23f201245424aa385d63e7a254c5e109522582524c097012a00645d849bd937a2a8c03d8a489867168c8c84c1f8f125012232ce5f022a4bec1fb83e708ca00ca5e2d33700b901561c481150b52015459891f9178a029488f8c58978b024c98e8bc4854b01241524c09955215946194bc58092471a598c5f91251015608a927d0b52015258ec63b287d2c3e93e9527294642bc19493f495bb53fc613833495b31a1405382fb05ba0acc15b849b0d7d283650689ff0a062802133c26706525652569c28326024aaa568ca1d0e1d2ae612692f72a792ab68bd813703a24a12550c73318f1283628084ff14192a269cb93b08ab315643988c7f195a33bc5988a29183e01ec5e245518e622a842a88aad24e62b42515d5611512258250ec733234927e610f8c28928319ec7ba48c9a1c6434244dc9411192226a170d337049e0b8460448db9e8604fc75348c9961e27e49d98513100a20ac50e88db1e123182119c731119208cc1099115163528765158cf118422c7450e4941955e2b745518acb15b22b4c4a08ab898672b1454d8aa928ba49ca615c0df09e530a694694a4981344e41db4a1d82c23a12059c23d025a02ca119ccc3193a37e450e4055843e089c02a90ad07ea08ca5f8cca907ca31ea5e2c1611b012cdea248cce966705d489f43df87be30aa421c843190d2c765e28cd6961f2c3c59b8b1d2a7e2cca5d8c0a502f526663b68779015226620dfc03b037d2ebe1f79344952704fc6f24a8d96163872545c57308b1267625e8670895b1a0c27583f10959226ea3f889a870f26748f9866e80b31d7402c424b8176092a0b3c38702cd01e609d80788e6f338c0968bf48853267421480310e6d2a262009524950f4d742554a85950a47e20a6cded02992a1604980a5223d29c60b985a50a1611cc2ce461b8bb6186c96185f69413029c05486a48e6f17b450447258e6e1c921efca71195e0f7c1f18c8094e30f841f18c68947b2fc40968cde885310a4704899d0176082a504c6791daa19ba4fcca0918122c746348c9f176201ec0b08d5c933310bc22a49938dc611b4949493da2f233ca49dcce31976266451a446d88da48a2496d37511ff1cac3a248d18e5e3412465d4b50b312326656911519dd226e6438d151a3654dc65b484387ca32da41ec16b0e791d7e74b8c5c8e7b0e6c8cd473785b633d42d88cdc8e4b0b6c6834717998a1cf474d85b119c51a4689583b68223044410d822129b5102620482468c875154618462b88da484a311d4731ea918863998bb48813559420445ffa7de41aa16ac2d5001d179691284f08b234cf412a911288973dec0a48df488831eac90382478882112c1234589a04e3cdc80490691cea3e546ee4569927a057a223c271196511061238441088e41ea13ac2750b21108e4968f6e87d724ec7b1417d9e3a0eda006c005001a0d741f5857102fa462a1f5d50900190cde9778ef4801b00349a842cb9dfa04ec7394247a0ee10fc221909c801b0014123857706ba0034a939420801b003400282470aee15c4148835d0702397c4c984231a96512a123d509048d0a462d485ab0805091e00680050702091c0678291022a46fc1f5852e85230014067800d071e100a123c00d000a16a42d580c3819e100a006c3810c4200142d48571000a0034a8480ce801b00342e5950901861c749e48a92801b542406180050b52158c2d585a50e3a1bbca4e8329001a45f46e185e50c4618aa061c717000a16a42b185a5001a17fc6e190db1dd5003654695670e490016006835d0aee030c1238051001a0cbc165800507020a44297850723ca22f42034291801a091c19780052552030c165835d0e3a169c19b821f07de088c2f2891d0b121eac2b4829122d11626002800d048e0d7419785a70ad239b409b8642866f15a4a49944b026a540c26484cb21da461a123c005001a24a409a80c3059652741ae83810dde15dc2b491e50b1203bc348852f117a4a7c1239345123a0f2434b958d0d6648943168a8d066d1a5eabe91468d230e04002800d0596030c1ae857723ca24a409a871d0a5645f434887ab07921792348c5690aee39b4321d1bb230d030e00680c3065e0b2c1ae80050aee383c29885350dc21c7442f85e5282e1cda061c00d06ba15a4061463389921de40d240c38702030c16586218dde4ae2061c381000a0034a4e82cb01860d74377871d0b4e16842bb87370bfe370c2f2862b0a0e383c19586208c571c749ad86bb05fa39b442145ff8b8615dc61b872520fa4c847dd45e5a4164f8435d458f8d323bac3af94d287d7141c02891e5080d030e1f580c28b130e048f2801b00624814874852b1179160e34c92328adb30cc53943eb8d02179430440c38d02182437185e301850cde6ee90271f7a3bfc1468dfb2a510b2e006835d26a10a462e18c371bb6) (ReplayFast.packedGroup 6 0x26720cac70b0e664d947f381950951143e789850f0349226e03d8d70800b016c1a382390e16219c87080048c3b18ec30e45ef8bde2eaa419c3fb13851f3e1a4952a8b931c842e4446d8bda11b23b1c50723ed1c4e83387128acf02ac2b3472985a21ca2314c4330c51034606887628f530c048f4476d918a37a22d7c5af21851d162d092ff25511bce3d487cf07290ae61c282b88d9715cc69642b983da0ae232bc35f25150a3e185830d14c1016e958805b051e0d4639583508b9b4c249a8428f8e5603bc02d867f1136173414795470c671d14a3586330cad173638593510e56226c077805b06023c4c4ac826f0b9a1dec32b946b0d1b1c2c10a92090e663edc0b0943c8caf1ccc60e45cd8e8a1734a3586338e16085445f83e51fcd173618e8a8313e2302c10a83e522a90a3e33f89590b9a020c0388089051e487c8a686e3213205bc94c450f88260ad487180d512c903be02d92b10e5603bc1a8ce7727fe143a077c70b26a23e9c00680ef29f61cac02d92b106023c4c9a08c5106a21594365821915490d463998caa81df1c2c9a8805b0cae3e9c31986f3113622840d28f1306021a14395838306a209e413d80ef0d7a1a3434c876d0a62151c56893c510a620cca3a861d28e51db63b7876d23ea4a12319c6330011195e44d870b11fe017e7f3805f1f6d143e2878656851f09f490d956b2636134497842338b524ae202dd2b10e16016c494801f04660a3c4fe890b00b624a400f870b256208cc14789fd0e56195e68b865715a927f61c086ef0bce3baca69867927462ec40d492b92a6a4e5c2ac8ad30b1a1cf2147c72b051e1944a35428fa71e2e5c56a8bed0422195c9d58d170f721a64a6986790f4a09bc14786bc925327f45168929026a226c3958ae90e662f9c5668cd1025a084c7534a2da8e64ac402d89fd18a21cac57487330e162e5463e8be727564d443dc87a529a619e41378c4f0f4601ec5124a2b8cf254d45d849fd8e161cac44d8fe70aca1d14365c73324e61be45f3452187ca0f8461a43158d960c52170c3e50bf9016ea39805b25621c2c39589fd0702003443394ab000a0024aa08c5115d24f14109873328ea3edc170852118f927f6628855d8e161ccca3a93631a0e3ae4757442193ba01ec5b5405ba56241d437a92b10e56016c6048ad515622a942ae927280b71c2ca31872b25621bd438593730e1e213c413805b084232124f7c38528c924ee6ac805c925f0de4881921f0765240e00e8978918b01cc03b859a913f41948a991d891374ac46284843842e291a040c0c701011b162f0867b0cea50644a946978dc2548ca9646598e420eda2c1ce2f04be39222acc38525a115463858731173232e41de83c487f30fe41f48ee28a870e2ca6a452180f608f46c844a982120f16363930d0e1d0d461c1830101660694789827924ce36b4052887c862b0424a2c90a885730d7c1dd423986b6537a0cacb95069a2f9a0adc35928f903a61be827d057102cea8d804b0b99017e49785650d8a49ca02dd2730e1e42d42a8400581d2016c0598005062a0c4c1c081350e5e4dd49b2937327061a5c59b8acb00f6084c6af90650431016e0598005062a0c246128a3519162cfc570807b00be016c09a85592a82292448e91af1845017e0598a3519162cfc03d8ae1184a0014184835100b7338c65d84ff17ea1c1451a8737069e24ec08188ef0a9e1ffc40487bf10161cfc3c28239068a150c1e2819503f212fc02d805f02b50d4651580048467163c32c40b3800a03a411980b3143a0c5409a872b26e61bcc66083510ca212a458195410a4112a6387884f100212a2290cb030f3a112a1a8c381118a389a059ca1d0626093418a813501660cac1a840b38de602cc3958e7719821c3c427882710021544254d27313fa23bc63a44219e122c42059c72b1962344c56a8cd9145a02cc5f6441d8e5e2b12119c233000a00341c0831329da1b7c20e9345084218ba20ed19d235e1c74254935084670014074800d062653b418a8135049a08cc1958a1d06a31ccc39594751a0e2b3444f8cd0846704d48d781810e561ccc9b9947526ca51cc60e8ced165a33440b0889a81d30014371831506264c640064005800a08cc1a88019012e00bc44580e9001a0e0495889210ab21074462852086a308cc0028019012e222c07e80e9001a23941a392b112420d422a8ccb519621544558423392520016119888b0b0627bcaa081350236013c00285590702231420ec72d1206345459d8a3d1086084c7504005883a00124f7c583111608ccaa080fd026a046c027800d11ca52bc1a383519516103c3958350918b179ca6981a915a50d463798cc114622c0c1a88bb9118a2fb21a8c9ef0ca20d449398c7493df27bc66c4b03941631ac64b8bc719622c7c03d812d0ca235d2518cab114ea2aec4f7c12d1b1d231632892728b07160c2d091b126a1156651a8c8b167e1cdc2ac8c3a8b07222c09a9541046606042c188c5184627bc3968bb1120633dc68a8a31167628f40b082131cf127be5d289ef1842304c5818c03150204b41098c3b80f6357a611cc25146a33ec39b855902c239e2462c233026a06042c188c517631a64a698eeb2682431c31648c59c4e2cf439587311a2e308c6708bf31137084c0968e788b0708cc0068dcb11c9156668c946f167d143e328864915bd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14e4812453d8dde0abc56e4539a0423b1429c8ebe82c714f40b1825f04ae3f22253c14f094e2a2e0a38de6951335f48c342539f7640941298ffc950f153c2a98aa88a7b058c29e91a71d3929267fa8edc948f46acaca4a3daaba0862203c1352856006401784069463390409d8eba945b10ec7af49fda68208623d5c24728f21eaa4f8d491029e2de2290cc550a4230b24f7c15f1387053c8d6492fa6824cdc158492994d604b455a4927a68614c2485cc571ed923fe34392ae91a3029c91048bfa15a14c2454ce1502763a42438c6ef2305216626586a490a70feca9848478cf61a7a418c5a5119520b64239324897f3f5c25f8fde8edb191c8494657882201ec6e7463387ea1a5c301435b8dd6195a1acc35b06b117ae31983b486b30d642f5470da95a0aca1adc72f0e660d6a37cc5a324911b6634086eb247d1b5e9cb808a8dab17ac397835b95c20d545ce435986b20d6a34fc5e1001519a6334866b29191a3688491148cfb1d74a3c86028caf16ac8c8441d883a2b52328ccff0e5e1cd468b408b8cf2022a327c6490e5e2b2c31d8d048c932b8431d8d1c8c6f44140cb4633a3520eca310c21504262b9a30fc72f1561143e28782ac8c3b2a1c278415182a2051474345f9821a06ea2b2c00116160a3471d455d8b662aea2adc72f14bd15469e58e648a1f1cd43968acc8a034d8c0838fe689571cbc46b44a98e5a35aa235cc190e5a3072233d2dd1195101e6ea84070a61106e86d8de309550f1664583e519750e5e4688d1c86b70d6c52b43518cf2267218fd5990cea134404d42f380ea01c415b42ad85e62b7a145c4bd151108e69e98ef681df1f147f88244811712f435d405f8b56022c8e64055943a016c02f85f100aa03bc93a85a50b562ec483a40ef92160156479805b001a1bbc02f83850e1603bc2a3828b1cbe16a408a930929f63e7411c92e9055a0152145c0ef0e56330211cc68307e239ba077c8f300b60c7402f8d3901de083c93a85a517621cac37a8ad1109e209c96493c482e316940b8876c82fb22a4145405b82fa1c340be85f104720d4402d423980be16ac0be8637070a1c2c11c91e525720d7c2b98d2d0a96106c1cb4239921605f611c817c863344ec1da42dda15a484215cc4a5034e3d9a136c26d1cfa072c795426d8386071c768417d80be05f42d5838504da0ae416e83a9124e463c85c927703fa1e2492f42dd84da1c2c1af82b526a10ae602f817d04da1c2c9a8808d0b56459c180928524ee249a136c70b26a205f433e805f0e1642ec71f826d057207ac0f6835f097a11ac49742b98cfa42ec71f838505720e6c16e80a90cad0b761cd8e3f0cfa487c25e846a857316ac1c292b90db227bc247830502d60c62136c05f02fa19f485d8e3f0e16532415c826d13de0bf416e82871fa219ba16ec05f02fa1c2c33e90bb057209b41e242b980be05f433e90bb1c7e53242f8822b0b560e1495c82dd057222fc1ce81eb23020eec6978d251a4e0c7c44085d51a550f161c290b6863f19f435b848b0cdd0c6633e90bb1c7e12f4235893485bb017c0be867d217638fca6485ab057222fc1ce81eb03b2459a15cc17d00be19f485d8e3f29921c2c4f782b903d612f423591028573017c1c2870b216d09b60f0839d05ba0b94973417d82fa23ca0edc031222d05f602f870b0be205f437685a900b6076c438830127aa27bc15c915f2a06026ca62417d8be2017c1c2826d17521a14180870b00b627bc18c949702fa1a6c395921f0c664e420bed32d070a2ea4342830127623d2c274822f2622487c044804d12ca05f218cc685299209f4a40426d8be2076e115805a80bf1caca67805e832b11bca5040879b4e18646e8405f810e1944327864900be17c43958195152a106c73b41958e66342a043c05f032a021c006870b24c64d420cac087001a1cac02f870b0e664d44a3a841b165a2b34683867d09d6084c2ed8f09047a119c412826d10620b9c9c4861c810f021c18f805f07064c1a043c31f010e3e9a084c1090aca0f12043c0870e1632e42b28550810f1cac02f83831142021c0ed870b0e663f9c0ca943d0ab6140420d8acd1fee0c620edc9e7248612a45e340878d16168c237901f0dae1b542cb926b0d3e076c34e84bd09ce021a18fc8f3063e3e9c02f93c70e56017c2ae87330bce1a64a698c1d28d61a7c137868c863f23cc7d3872b00be51d457486f9063e213c387870b0aba106c2ad446984fa49fc8a692e3243d0d36237867d0a0a0fc478691c903b611a202fc5f100bd0c5643389fd0019017e02f88fe85e71cbc564405f80be1944a39405f943a1c2c9a88315069a0a1435383810e161bbc002820f25724ffc39586f500be1684399947526ca50f456689951a0e08f42ed92c908ce2094416882b04da20c43c188530196187430f8ad109820b140a7815305e605740c8434d800a4e1c2fc872b026a1c2c399947526ca2cb403d8d75025a334202fc70b00bd0c5618a8c890a1e0c54002820f0c420c2c1a6885915421a64a81822a8c430c54310450f862a1ccc5b44315862a00141a8c35104550c5611c872b1f6e00143858fa726a208ac107873328ea0c54185877b10b22ec468343158e1651d47f383e5062a143a462c30d27e517be18b85ee8a2b0f9428a450fa1522294212400580b60d1c002850f11e522fe33c80b705ba) (ReplayFast.packedGroup 6 0xc341878a4c83c7078494141dd86ca45c2074c5e107fe09f4315928908d102ce34485e1219209f44b080e9025202ca0d0c30b047a40a49d541758bbe1c1c9f1894301760b8c21392ec82db1904175823d0f324eaa07bc6eb070a1a04968884121023c1402f86c481db19e41bc827d06023c4c8a59311265a076c0248201062e43c448c914d08d23de2058cc3f0e5e30e2051c5a3288d022e03b868101624cec0518475015202e404540a381624adc07680a30b1a02c434086eb01ee13242ac929f12fa48b491f8bf924b2383207bc0a30b1a1a04375897d01da4ef4051858d016201dc34086eb01ee492c26886671fd600342ac922d247e440c92c81750232383207bc0a30b1a22f2076c68101620f3433386ba81471a042f086050bc21a0405880770dd6028c390924b01da13442cc850d0e42440c91f813503c5028e34080b100ee1bac42f80f709a2237407692d12a6a162c9d1894d2206028c0588681267601441ee845f09920a94218931f0d021a9c37585f127f615cc385816d03ba0ed438a86df07ae0684210815b03fe35a40a28dba884310842408dbb1bee40da240c4810cbe20e43aa81451db235a401b90968903051476f4421854609ac86543d797f20532151cfd304ba40da0b6c71106ba4f72051c0770d024cec37580b110be0f7402880f701da4b44a9a84d111ba162c9d1894d1aa6440c05194f30922132498f82d9250e0a9422f83d708421c24457835d23860ccc07e816d02b607fc15184850a2d0a8e3978bbc82db0e44151816d090201ec3978bfe89031cbc57f44218a8e35321ebd31f2a6a0a940d0433b9982421219cd47517e90a8e19c833b067e367a0d0c4c927f61c242a38711115e0ccc0ee81e501fa06841eb81970f02200c28b8c9715620a8c5e343d7937e28644f382a3825a25720d0c29b03ae06845258afb16724e9c46941d798ea32145dc88fb1549068628b88050fe2120403d8a2513ce174c47640a389924c7c94382a5041e08a49378bf921ba028c9fd81350a8e1c440d088d70002075c14d90d91e920d54541429b94162c7c03d8c6a83af108457741a18342075c1c8872f16b1075e3978b488343068400081d702b607fe39781df93ca01ec57a41d791da0c2c1c883250f76201c28b8c070b6e30120d0c1a107222d540b641a18e5e041c5de415b8e5e2ed2051cbf926060a94107835f03ba056c0d0872b13b6028c0008547137a0d5486c8dff244e38f20d0c72b16b60e445a8415b91ae056c0d08aef28662c7a0adc8d7000210840d0815b198243647f341a1a10a2b5a0b6c72f13d903de34080b10d7503b61eb8587256202c403b86810dd61aec61788bd0cce0a8c33594d3070203b40ef8559245a230c3738709002a3fac04c40ed899e01dc88140b180ee13142f092b11e0a09c41e5805102da03dc0588f05256201442f080ec82f350ac2cc40f78e821242076c0f7251203b207bc6eb28561b9a076c1ff1a6502c60d086811e0a114c0b6910b256202c4262827109de075c2f08feb00a20f2c03b86eb01da0a6c3e588cf1ada05e424880f70b32162434092b10e42254c35b82b71185162633582f5a6061af214dcf05256203b410f835f014503b61e585e100ee1bac07690bf22ed075e028931d26da08740b8416d834213bc34085e11fd63c14229844d256201442628271016201dc35385f10dba2b9c7a6829b005a07f410f821d12a62674049869d0d6e05b409082f5039e075c54442f58dba01dc2cc88550e42196438489ef0e1610c44f882f5150e20ec533839114f50bd64f8858915be197c16188350f5a032c17a483b95762ac42a48acc8cb3470c1db429b889a3d3436e84ef08a60144262827100ee1f2c0b8829b0b3221540d4883b2386196435b9240907753a4384883b0e310a6e0ba829a95cf45cc0fd88b71ea5068695888d112861a0478283cb098a1bac2f092b104e20a7c28280b1129203dc2138f4d0b4243b496e870927d6068429487111c1906868e2821f12924aa40d087448b2700341af40f78dce437407b87ca816302c4a5d429b83524e5a058c4c51e0a09c42c992b10162178405b81d503be39b4229829b15cd2c063978aba95d34064134825d1f8d2b9e7f58681250a017494f8bf915112b5e5ce8c251e9232ea14dcf05256201442f086810dd61adc9128671053643bc99c919b045124f694283830e190966355861304b22b5a2f4cb17276a2dc2061c5e92a59017e06183f90d0613ac02f90490daf17846734669927a340c66c43f983fa030c1fc9049009a0124141827f0cf201d433481b325ae05ac49a93970d361aea334c1eb03da1b5a2b3c4e901150fe606181fd00ea3c1402883e90cd22c0427784e9050609fc1fc939712ca159c1144adfa04e37dc6da466981863c140fe807515be0fe498186690d812b7e061868100ea07f478283e900a24b5c35d869b0d860a944cf81b323de08a256ec247247a370a569c7892091030e0618add0b56033c93a822a81872b74141930901863c145694add8dd22b4c340828328b60384782854d080a00348914ad3801a08aa141c1fd05064c0c34e8ad18cf21af2516c44314592a86342830107060adc78993b10ce6122ca4c4a73842629ca54ac217244521769608426896308ac6c940c5818a41b223cc4b108f22172460c06d118124f6681893c8a73)) (q (ReplayFast.packedGroup 6 0x13c7f084fb003e112484b874d0eb2472c9798d5b00fa3df47ec8fc3050a0f2c042c1fd29b64612039cfc5037e3f840108fc51b3e031c01f8f47290e01cc2248821135a1d4c3aa87b10ffa43147ef84b509c601ec17b407388623f140118fd51b3e01a426c803f1e8e0084a43803700e6431422784bf03de06f40e9841505863f4a039c03f1e8e01167ee8155029e4b4c7194043806e425c3a68759018e474c03f4023887e367c23f83dd09b200fc7a3808500460ea40394023807e3d1c04080c700d20ea47e98043050a493c3ad87590e9e3c3c01191a9037a44f4164829504c5008e01f8f47075e0a1492787571fa6020469481eb2542008c16482d105323f8c39191371fa213440ce8e331fbe3f640228f1a80473f4c06380690045010e01f8f4707523f4c040847f018e01a4010809d030a010c3ab87610ffa138c3538307057a008e41181c9038a008a04ec03f1e8e020423f80c7004202743fc87f70ffa1d3c3ac8f0f008600fc7a383af1a520ea47e98069235252a40de81d128363c6c3b5815503160b241688e331fc6237413182830e7a548204ec4e30d4e43aa039cfd300e601d403b956d1e363f0c2528363123502167e28d9f01a211fc3ad87eb0ff21e9c4c382891fc63f0c335956f1fb1020625b84b51fc63f447ef403f83ca052471991bd12d900869d488391fb602a405280a71fbe12d401085d51e8e49c406d8d9f1f8a00fc22288391fb602fc7f088210d62465a01fc021007e3f5c05280a7015220e47ed8fdf0baa3d1c9388d9f0b9e3f7423f88c2807f029405380a910723f6c7ef85d51e8e49c46cf803701b63f14222803f1fb2020423b84df08fe03147ea8fe304e20b14042891305e102167ed847f1faa3f14146828900f63df47e1805103fa05c427d86c11375020601f8fd9014a029c05488391fb617547a392711b3e01a406d8fc5096a111404082891f8619ac7f182c50d5a422477785b90d2a1fea040c0a5014e02a441c8fdb0baa3d1c9388d9f01b63f1422287a701a21d6a01fc8391fb617547a380db1f8a029405380a924e2367c25a8445078611ec01f8d770eb61d5c8ac87d912e216c4230403f90723f6c23d8445017e118c3f587d90e9e1fd478782eb09c5008641c8fdb1fbe12d422280211b3e02147a380db1f8a00dc01f8fd908f6027404082e91cf500fe06d8fc5007e20e47ed84b5088a02fc06284e10fee1d643d382891075031606d8fc500d220e47ed84b5088a02fc052847f0cd63f547e182bf018a1e4c3cf913d1b12071c75592db1e35031614482bf04e64b840f88f7d0f96034406281c703963c6c0788eaa81a31d3c410408583ca1e6201fcfe30b8201a441c8fdb096a111405f82c501a61fd441188110396008e78d92dd1d5500860118fd71fbe111441c8fdb01ae03547e28f47007e3f6403780211fc60b1435680d080433f6406a8f4701ae3f1441c8fdb1fbe12d422280bf06ae3f540998477010a127c27080210fee0b0c15f87e91fa63f0ca7595111e350d5e23c87f70fd23ce2099cfd900de03547a380d71f8a20e47ed844502663f0c15f80d1037f1ac47f0413380963f6406b8fc5088a20e47ed80a1026606fc14e81fd123a412402f8fe109f635fc3588a9107d2536a0dfcdc7037e3df2099c8391fb612d422280bf0e961d543ed87fd233e139430686a7141100fe06b8fc510723f6c25a844510aa035441c8fdb096a02fc3fa835701ae04ca011cfdf007e008a099c1331f8900fe01f8fd9026617067e280db106904ce16282bf10763f8a01fc8391fb612d405285c10ff21fdc3a787590d5e3f1406b80db1b3e3d1c23d803f1c6604cc4b646af888a0b0c7e986af1b3e20864898f0e8d5f03547a3814912da462471945c1888a20e47ed80bf09c211ec6cf80d710aa3f12011c8391fb63f7c25a84450046367c06b80d51f8a215441c8fdb096a02fc3fa8357902225b496e8f1a804720e47ed8fdf096a111405f80a900d2008c75581cb10461dac3fa882109c211dc23f847b1faa3f64863857b0b8214ec9348fdc804720e47ed8fdf096a111405f80a9014e02840118f470d5e3f1401b835700ca1d543fe88559f363f8204ec0371f8a01a441c8fdb096a111405f80a708f602042708e7b050a0a243fa8dc71f86204404e93011e360dac7e9402380d220e47ed8fdf096a008c22288391fb602fc05487f509c211fc7ea926902a63f72222c8391fb621547ee84451fc1215641c8fdb015221547f0843d118749a47ea4855907203e241dc66b1f8520e606e88359e8e1e66052896d02921e623d6c74f24ba3f823ccc1331c650d5e4898fc480b7016c1ab474185d6084c1a7823d26663c22333c35d24aa1c5232fc9af0202294232cce2f04aa38e231bd49f056518ae69886c51e09036618083830992540c265921f01b2450a13bc277056d174e9cb84c88b1b040444e81e70c6d162e2fd88072a5d162652f834b14e9161e5ea834f157515969ca8a408a2f145c4e6810316bd145e8cc810113e5058e0b19594899f29248b5449184320cbc26e44858dc21b8c07d44818a5233aa116c12d045911a621894790856381c0178135066d08b6218846928f210ac703802f026a08b2234cef125f246f47b581491cd501e603c84218aca2a321ffc01b245d0f5e2bc854b1ca50d9649a81ed01790b8e02f83cc83ff) (ReplayFast.packedGroup 6 0x46c5b7821502660c0434280d502ab55247c5413395522ef408d8b6f06920c2c07a8ca501f2328c4738ca682372ef455480f51dc2031458a83831fce0d7455c80d081f3031458a8fe701f22dbc111898281f32aa45de8349061603d465287031dc2031458a89570bc203e42c08fbf2562323c873820f025a301c1a2919522dd03e65548063186103d69aa80c527fe2c5206acca51fce0354ac483b707762dbc1c68347177a1c0c770830b234103565548bbd1dc24bdc64792f9025a034e75b82691d51031e55c8006818b4d547f380c516de1ba455480c71946084c6558c8f177a1c141a7812d27820c2c0d087b3194a1efc405870723c20d0c1a28547071a0e4439382350a8a301c2a0840f06f213f4316887927d903161ae8715018a03545de40c795521a047f38bbd018e2dbcaa68ee12a92034a073c08b1afd031e18e8fe7050a039c5548bbd018e3292073c7072816039c891817481e34e5c18192b681cf442c071c6810c62113c6a840d595521c1c6528ee1018e2dbc069c35d01a30d3c00340c7991e1c141a4812d03410316383809f8cf2552204ed2dd2a0a05e2042ca5304262baa040c28f064101fe74f813f1e7901f6648855f199101ce039826904be3f02039d02b04ca3e8a038c5af0bae406a021c043000d013e7fc90a30c324232022cffb0c2a423a021cdd72aa901068179036807f4da42e14039842e51c201bc38b2911008e2bd90c08043047408d804d21c100461988306800f00fc7a380450072367c0608069000e3f6c01f8f47004200440f790c5037a074c0e88fdf1fa63aac011843108a2114c7f08fd7097e3f5429f83bf082e45643f287df0eaa0b4416182c91e1e3f8c7e289d70d6e07ca011c03f1e8e00840038fdb002207bc0e88eab027638cc0e991390072367c6948e6d2232003423b8683056a548491f897d1f8a008c3d3804105123df49808fc2804700fc7a38021000e3f6c00881ef1a520744755813b1c660034a9091191cda1a0c91f8fc5023a14a47ea87ad0eb500460038fdb0072367c01b80c100420614008802309f213c426384c5099611dc7eb8fd91fc601fc1e1875b22b2038c7f04023800e3f6c7f08023088610ec7ea95071fad008e0088185007e3d1c0038fdb0072008c0218c410b561a0c20d40439fc63f8400f86a70072367c0608069000e3f6c01f8f470c5a07d454784fb07523f4c3948fdf05fa2142011c0391b3e00dc06080071fb600fc7a38d3509963f14876882108ee48aa008c0391b3e00dc0038fdb007e3d1c010843108a2114c7f0801f00221a9c27584e900461adc04d8fc509f63f4c16182f1050a0a241468fc307f23df2011c6a71faa3f5c7f08431030a00e46cf8037018200fc7a38fe303ea130444787dd0fc61f943ac881f0eaa01f44108f0f050a3f144eb83a900be3f4c16486928023001c7ed84531faa11447eb83bf1fc2007c2188185007e3d1c01c8d9f018201a4010804f10423c3c7e289d70752010c0f981eb1fa63c6c1648011033206747f18e330c5204ec0e68eab00463f7a027c0391b3e00dc06080071fb600843a5874d0fb61d6496f807f1fc611dc26584f68087007c7eb80391b3e030403480071fb600fc7a383a903d63f4c00881c51fc607d41688ef28073001c7ed803909163f6424e803f1e8e013c0cd8f1b034e38cc07281af030a34a409d8eab0086008c1d1923f1fbe3f4c7e284bb0afa0b0c065873a807300fc7a3804f034e38cc0d681af000e3f6c0108d29029e00e47ee8c411fae01c427984f1098a132c9128fd91fc63f847e286111d1901c601f8f47009e06bc0d38e3302763aac0a78fdd000e3f6c0118fdf188207440388fe100e600441d482a51fc607d48668fd304c646da039c0071fb600fc7a3804f034e38cc0a78fdd18823f5c2298fd5077e3f8421881af02763aac01184bf03363c6c02181d1007201ac07280711f8a13ec06587390ece226415e929b03e9013e01f8f47004207bc0038fdb09323f5401f8f47037a073c0ea81d303a23c6c7ef8fd31d5601ac09d8e33249a1dbc7e284770916032c1618fd9078212ec04f878a804707440114043807e3d1c0e881c71fbe008e8c680f508ce170a003c007007e3d1c0218e33034e00848678007007e3d1c0218e330ede44b4345802309b200846948155009e124c872404fa25a011c0d3876f24da44cc293884b22924872021c03f00863d1a011c007007e3d1c69480231c66010e09d92f91d55008e3b7912d093e1284872400780463f540278007017205549348d9f007e3d1c00381cf1e3607547ef8fd709b203e40278eab0a7e02147ec81d31fa6010c0558081018e01a47f080731fa63c6c33591651f85021623d84b8800f013c003815480e73f8c0fa86a90e51001e021803f1e8e013c7558d290042008c7ea813b1c660ea47e981c91b3e031c0f78185033244dc78d80e700e63f7c25a80071f263f643328fc280e7031c0348021128a3f5c2598f931f860b4c4c282871fc63f64168874325e5013e01f92f91e8d010e02184491fc1010e03981851b3e00dc7e280431efa371c8e5917f212d010e03981851b3e008c7ea80371f8a031c02880431fb201dc1e588210e9a1d646ad807d1f860a140424043807e3d1c0278eab03a2367c010847b09f6010a027c073030a367c0118fd5006e3f14063813b1c66))) (q (q (ReplayFast.packedGroup 6 0x5612222c6db07e5110652c8a5b0c7210441168a4c865b187c06241d781c6143a0e4ca2d0659038e34084450e261b5c07195490882260c1ae886707f2088c10f82272a2a1c54a79802f29b61b6c94e885f01fa0f7439781d714962ac40e489be88831cbc52f872f14ea111439784410d021ba423085590ed226fa230d297158511063898ab085ff48b417f411b8882046a222c72f0d0229d40068a5f0ae21da462789be8883214c708828924de464a214c71328ed02ceab080b2840b38a4102416d869205b2212d2f7125d106e2d4846486a338fc1a844178cb6076a079c0f30269070e0e19512882b0b9456c440988621022207c43108810fe611389f887d319e421443cba54e48d2050c0a129910a8e08093d684d7157c21283e50a21096e151826b04b63fa218fc27325610a269be8f0481b3540c26484cb1142234473690ed250a03641ce4121a5ee094478940d382424d345c88b49155a2df409680d327fe2e3a069cb4914ae04849a68b9106021a14306823d2a92034a138c6a7269d071627a82708243295c0908b9107962e3c3208aed169208f43a08b8d12824ac45be926f025a04d475b412182422d840318a568243071452b86791f4e2e4c1e58b8f11d62d24aa4823d000e0fa42f08f05256215346738d7f01161c4c6a9828901ee499c0909185063e0e942b489d287d3295c1e58b8f169208f433c8b8d110208ac31d815487973e9c5c9870722162d245be812d15da295c7d38b93075e2e4417583cb171a2204115864d1d4e3e84a0d813687971c1c33d84cd01f10bee3408633019d09de1be82fb04ed0f0e33c86eb0bc20b8c2ac862a825f1cd417840b3825e02ca1d1cec702763922178c46b22820ebc53e8c1722820e8c60680c509fe2e841e08b5922823fdc1788c14878345041c08a7d2a9a0d7460b8ba11572034611e80d085e32e841a4823d0e061834a418c0d025a0d143e090fb018a1c4c1788bfa877f0e8c1df8c191742305c53e834f047a1d0457f838307822d64a4188e687830d7406342f187460efc60b8ba105e230321d1cba1182e0f0460a8c0d025a29f411e863b078615bca8483a32a062ab48dc8eb68787303460b8ba105e22fea1e0cc1717421a043898bfb0cfa30342088a7d2a9235021dfcc17183218f431a863f183630543898bfa875f19e434c8a0512de1af20bad1e10d0218c46a8844f079205d474c43a396b22bfc91b87ce869b0d344fb8a26869b18e431f8a28810f021c6ef4331982604b45d2432d9ed610d47b141bf8ade0cb49e683310b4246c42b793630ef64e0c2d085050dda19e419092b9069a313c4be937324324dd49b2821700f60404000885708be0e8c26c84830fde1edc414889d037e28ea1d1c56f27064d8c1909373042e19e41d18699072e4d8c10b83591eaa48dc19343a38d7e0eac1ac84b083e307c457c435387065222198c56f26a10cb62b793510ade0cb42d3833106a60e3c5c943538ade0cb41988ccf0a0615ec5f2856f0d06151c1a94331a39e117c2b7872f0662338c1c5d42928390cc6397856f17e90cb62b783310e5e2fd41c5856f0e5e15ec376936319c61c5c2e18737283a0e045d8867915c2203495c83970e12313c11e88170a3226049b2832d1d6a43e4612438b8e5e15bc67187690cf2313c9b2435780f61632198c57b0ade151c66785030cf22f941988b9306a7333c38b8057189e040451143318ade333c5f287050642340433c85030af6151c5d88d0d1a0a193c37e929f0bb620342938827109217dc184820f1115043e087811713f24d62190c5e11fd50c0e97c917b076d0bde5a0832685eb00341ac42f1882208b2174d4250c090b4609f8d66858b366412a8da6857f178c304429387364c8a144d26f079909ce33c82f512a509c6a1688b68013011c0248008844b035453a421d95c6293451c821714d9084e8598ad5166a08445cb4205a43e43520fac9471f0507c65398bea83bf0d3c08541c7a99a071c1a78ae082d346f4a158168839b0e143c641278216049c1a994ca824f049c1a5810a824f049c0e2c10b069e295a093c34702160d3c56688d50e2a1c64006838113061bfc56386dd0dbe1b6c2a3856f041e2ad419980c501fa13fc99f88050ffe1e9440586fd157a049c56285db0e5a1cfc564830f0b9629f41028e70824f0e0400688ad1e0e0fcc5228a9b0a1e22f434085a523a2049c4da410b837e46945f281bf14d606fc1a38be70e5a2f8c2e58af50e2a2f2c36f88d517c21c644888355169200341c08983253a2ae42b7820f01fa013406284fb267e0b9c402882b0f4a3c241498bdf13f2046c08581df176906fe39781c5037e0d1c0e38bed14ea003446a87150e32260c5f786df0ade083c2c3929d178e03f49638805105622e47848bf30b962bea0dfc1bf0e5e071ea678bf4837f071c1a38f0710ce003438a871313061b7c36d8227043e4a7407e83f3037e30a442f810b07ba1cbc5dc858715f62f1c4f381c989fe079c40a41c78e5e07165a983550b1106fe397873517e506f647e88f0835b51141fd89910d2d06764ed947a82f31cb45ea4171820604045a241338e5a2e0a097c5e1025e087411290e708e600ca08dc7150e321b6c67394450ae103e62ef860324d2354207ace2d04aa38da06ac72f14d5031655480c5162a2ef41c180f5194a3b8407c8ca30c76) (ReplayFast.packedGroup 6 0x1c44228347011e02440b7c3b113dd052e38c834706ba01f4047809100e2052c1c1868b0df20aec1d8816f28564b748de896b030e27444f18a13142228347fb416f8e32023c0a58383068e0d7403e809119f20aa20a5c719068e0d7403e808f012201c40a583b102de0aa41f8876312f105be96e91bd026e54140c3941b141e13ac012414b8e320d1c1ae807d011e02440b791bd25f2052a0b7c719068e0d7403e808f01221ba41548a470b4e0eb48ee4091a372094412692f7266e10942f9802d026a36bc591816f15d5023e03e8071081e023c128824d25ee093c99b801b014e0242207d10b2aa21b6c1f993db0d1252f4730943126d9023e38c807106ba023c422932d229204d44f7408f8e3201f4038835d081e023c15480ef848a011c07742a980e21c641ae811d02f32a241d88178811f1ba409a8137003200bc05280b9011e10bc1c1868b24920c0c154849b08a9103e038840f009628f2207c71900fa01c41ae840f0ad30ec410c440f8ad2103c4bc4581826a0c0c00c955c881f00bc2074569a79626622a8c21504222c3223fc47f04a209341278425229e006ca00454584a2231c6ac90d482e305c44f081071391068638181a08297052c32e4091811e475c0484541885651e47074511968e04044f144a78c0208aa038d1e100e2129666e872f1995080e10a83e506461ee43dd882b0b15052eaca814b08fd067e0a3814f1bc905e6253959482db1cd467e409f842a1292038c07100fb018c05840739ab22f12038c07100fa027c38c834722161b7436f86f100e605b4592872d164d05b60cf816d02f1067e5e88ce1040608f40d08029024a0e341c88c11091e066c0cf8a8882df2c94579816f164101ce38c807122161b6c36e860d06ba01cc1218511076207ac0cc8219106246e4128824d049e00c405d91ec80e71c6403e860d0a820ec497c89ef2372094497b807300f22c943478b268a8306cc96e8a888a231c641ae910b00e2183412184bf00fa183403893ef1a9a420498a44bf927608621e7d34912f253fc675944f0c09090e115926f04861f82179d3f910c5080e07e810728d2324a0b7c23d06161c0c2ed821510de209441787bf0f7a0d1409d84c080e319fc37490b900fa183438c8559189e170c0b783b1074a4cdc17c820300e22f441678c93199a08f42af8ffc80e319043478071179608f47a781531ffd01c63068071262a21642638ff31eee1744a4d420399c22f5464b8cd10c8208f42af8ffe82df442c1c286e92402313c85c86db00fa183438c835d06060bcc0b78f57084a0a442c082031c0212fc6708641079d0a460ed8c2712f105be0d881af151101f6148816f079a01f4180860d0e3a5524a818aad114212f40f58e01079e09a4a8c43cf82a655621e6c4ef060a476203ec16f0b521c7414892470c1a0f3c182807d263a240c049407d8c1a05bc38e85a9079e1c641d283b12216552436d86df013e0e1428883cd112201f496e848f0a8101f649c8591042a01f22a0d1bd0305144638c835d24de45dc207c13515110f3e38c9549070a0d74181821924de45dc4f740a18e32442ca5c835d1a9608ac1c29255248e1b7405083cf0062107c1268d4d0d7208621e7d2b3070a10bcab99239017213a4a4286c10762189c88f801901d64ff2148c60d05220f3c148801d0c1a00c401580b1248e51e47038ef7081d0f3e38c8031049a491c058838506ba1ba41e794b903b6539c10c43cf8e320d742d48dc308060f3c144912307990a463069247016205bc2d4871d05224abc90b8adc85231834058842b02de0a446e1416f870a1ba495c4143a65a1f8204fc60d0e320d742888b83013e1c641ae851117062d1c11e838502de0e9c1d2917b0a823ffc75b81431e9d150631d8b7f27d6034c2d28b7b0b863f3a0b7c71906ba2e148858b47047a05bc5ab83911fd23f94323863b01622dfc12180d30abe2db20b7c71906ba14445c1910b0db61b7c5a3823d11c2435424792dd02de14fc323863b01622dfc42f8797124514fe7ff81471d6d144638c835d0e5a2e12234c12d0822155c2348eed237a39a20e6c4b91ab2093c99b81cc89eb1cbc53a4349847a0d2400344e591021386397821289bf125c278424b885610b4018824a89b32fbc266c72f17c113061a491d4895312a462544bf8e5a1cbc666413382662e1225dc39115f912e66ac9337076512de39780d28967478418081212b2912c62a88426894b0844590448ba2e20bc2241c5b1143d11fe482825f04ae386a23dd55b260500860759253033200821f0ce4b1d110d56028920285c3018c55e4037863a2ed41aa8bdf006e2eb423d82e086ab1c4c5d6910b14d61b7436d8707179644bc87b8be10aae51e43b642e187c20b84535864d0c762f8c1d78be085c317f441787bd05c227941aa92d485c30b84535806317590b861aa86e9063a00dc0628bcb020e4ab499f82f1100a263441582e117690d561aa8a6a88f70854535403788f6034c02a8be514d6478c1aa821517c218ec01b89e5020227d201bc6ed0b5200da23dc0d30be22bd444b805517ca15bc53591e306aa2f84784882f0f7a0c9c07e810113ca51a423cd3e7212111ae2f089750d3e282431b402986164daa00bc029002e08a2233c5db0f9e085431d88a685130a2406c44658e6a0312231c65f0206041c4d444618b96)) (q (ReplayFast.packedGroup 6 0x87419387b9105604148f18a6f152a0f744bc41058e320d7452680fd00320d1c038811f002646f41ff93cb107e015c10e83270f7220ac536947728824784537405781fa47843898fcb28ee10ac952805714c628e432b8a6e80af04b423495011ae1004e08f80190e3201c41ae89ab025a004c07e91bd07fe015c41f8ea31e2a478438989b908d251da02bc0190e3226d403889ab00260d7407e89a901fe26cc28185b100ad03fe08f86e90b420d4a009c71900320d744d489ab061601c408f92a91366054c08280ff136a04b43828861068e5074368838b10260f1c3a38e13068a0b340fc8013226a090430685db0c2e183c4db822d0851054e95489b3135604b46f995051ce616c44da411f80321c64038835d023e26ac4d489b5135e3e644df411f80e21c64543835d0032118c08e8347023e04945328a6b11e24ab49ca81e7101229841848e170f0a0de41d393e9054504963b494570189047e52680d3025a079c6f992f91c2d011e09a92f90b0221b200cc07100322a1c2d4804708f214ba065d1d90a1d011e03880190aae51dc8f18553158e1c640388385022603f400c855728ee478c389855306ba0d1c0658047074e06641798ac501a608e41858031250e0efc8b887b30f7e384c1c88acc808f032c023871900e20e142d48169189e044c00c855728ee478c389855306ba0d1c91d82390062034c09284fd0a0614dc55e811f256648e4a424125958a176c07e939b0a1e1ecc342888123a9047e0a98e8e819701c400c855314d5011e03880190aa624a200cc019008e16a4a5c850e808f1c641ae9467008e0cb205aceff237a39d2023c0710e3200641a39395051e432407b850e806b1c043828a6e803307cc1c2871900e20d741a38035149e0064a15917b25ba46f4079837128d229dc9568a968033143c38c835d03e6032c01a811f0032011c6ab80b4823f2a74527822b147e085c75140b5949e047c05a8a96808f07cc38c803523c22a7c065835d149e0894038801d056e2a5c0838df308d253fc4bc9476806b0e14374850f0466049428781f301ca032c01a80470382100c77340478e3203948f0835d22161b6c544804d008e0f3a092c50f00321c640f980e5006a0d7409282b719d62a2215bc3850dd208ca150c469088207d64218ace824b143c00c81f301ca00d40928165a6863af2092c71906ba047c54440198e3207cc07291e101960d741c28035247600b400c802f0ac2248477389790fad039609a8aad00323cea065c1f500e101960968125043a4cf201ac71906ba07cc03886e9074e0ec497c81eb03da00d4032812d025624a406580e5035e352c28740e5834a143a065ca6311260a140c286e9259e05940728dc90276032c1618001226206ac25784db1a9613dc6ec4165a89a391c80b81992a7249947908fcd03fa1e3c80240e59b0a0af416082c312863f92032c285030a3b6c76182c300ca3a8c9678d851ae10196161818522a235c40d3819b23660a847408795146100d697c8185045607d47518edb1d86220416191511ae206bc0d3819b263a024c0cf8e810a6a3b9c01a80cb00d603947c787d708621d9c03284af0b6a1d2c77e877502ca17120fac12d09ea24a20f9d2470a1d067e1158df31c56065e096821c81e30e141ad407180e2024655d872f156901c68f08070811f4d046b7407d8e5a1482038c71906ba01c4078807d265a04d497b8845011e2a241d889c2811f023c38c834706ba01c4078807d041e024411e932d026a4bdc4228a8b1c6902465a3851114062f32047c71906ba01c4078807d108a2e045098101265a04d497b8a890762057a03ec0f10122023c038871906ba0d1c0f9819f01fa0adc5098b81179e31c46698895042a1eec3c1807d0c9a336c0d28b2300f624e40cb407d8e320d1c15b8bcf06ba2e040cf80fd00e2284c44a87bb0f061ee441580f119a608540488c7107fe093408e93cb00fa023c0f985fd07ba4aec49c87911b7e065c1d8847d03e90ade0cf80fd01e21c641a382b70576281c5e642bb847a1c641ae8071033e0ffc126808f01e207cc0a3856907c1051e0a38938856f1c641ae808f01e201c40f9819f07fe09345a3823d056e0694099414784be051caca83b10b21051e0a381531d120ec475442b796fe02147b48f86833f1c641ae8071011e024407881f3056e0e9c16382bb168e2d9c5bf823d0c760fc42078085033e04ec751440f884a14fa1f8c9d1000201ec57584251c710aee38c835d00e2023c04880f103e60adc1d382c7075a0ec41f88a1118de0404000807b16420aec38e877c87e3085431d819f1f790b1e5098b81179e31c46698101042a00046f28e2300f60cfc59184251c350ade38c8071011e03c454481f386ba45ec96e91bd026a4be40168019005e09346dc818713d627444f18a131422286411e821507223dfa078d2b10e320d74078926f026a4bdc03e80710e2604740f982a987622a220f9c11d13dd03c603e910b0dbe1c641ae80710e260474048808f07061a2416381f306024adc55688a116ba540c15b84e90b5a0b7c59980f083e71c6497b835d00e201f4389811d03e60ec497c89ee83e701f4344871301220e0c38c835d00e204745448137060602940f9846a812301f4048814b888a442a048c0710e320d740a58845265a04d4544871906ba052c996813500fa) (q (ReplayFast.packedGroup 6 0x1df493780ff23c200d4126816281ff1df437483ab2572506c46540f18b0a4d9c9ab852e814705bc544409da43e0dc2046c219002501ce03983ff049900fe162826504ba364200cc24f017625ca001c719007e5414374800315120eb48ee85ab0b462322001c71906ba000c2d585a70239000e01f85c30e320d74001868701e24dfc0ca811c8007000c38c835d01a600fca828018807f420401f401980321c641ae8003011a1cbc577408d8e3200641ae822b00e2154c04684e125b1023600c871900260ec48969595268236ba01fc719007e168c04e835d0006034c3748745023a4774038871906ba154c1d6804b0b6e235c88889dc807f1c6400c835d00e2000c0698553007e03c411585ab070a05a400980610b224784039406180e21c641ae80d30aa6004c1d888832b2100fe038871906ba000c06985530032004c01f91bd023a0ffc41f8fcb00c20ec489c91452b2901862a992d91e2a2b8c0f39062809739cc77e81391ee100fe038871906ba000c06985530032004c01f806115121d8c1228e030762438c21383fb110614e4115825f1f7500fe09a8137005a49bc05b8883228a38c200cc71906ba000c03886f9009616ac2d3803f0031018638c835d023a01c4069855311060b2a01fc6f90b85006608e80d30aa6220c2558e7280071c641ae8061011a000c0a5822a800702348f08061007e000c00c88ff014603fc2f984eb08b613546a640ff8e324cdc1d2835d00e2004c082941b026e015c7158fa91f0e3a8c19f817081470234030803f00060064492807100ae004c38c835d023e028a046c061007e000c00c801300e21c641ae856301fe02348f0811f1c5605c43ea8517082208f47d9824b1f0d047e10889c104be391a082cf1515c61da49c040a39c563e7c4e082eb0779023600c800300c203fc2b1871907620eac8858707266e2a2409b95052836028c04640ff8e320d74937813505521c641ae91e125ee49bc09a89ef00250186001801307060184885870725ee03fc18189ee81ff442c38386db0d160be4180800b852a002a079d42b01e61b9a030c68b0df200fc00180190b864abc030408d802638c40318c3680c3004c38c835d011a0184885408d934a235c10a910b02e21c1c3ea823d0c76055437d83bc80c31c1c1c1801300c211fc10a93370cd203d2030c0711c56015e2a785530189012e3458383008f4954885403f80061c641ae86e9070a16ac4c680f1007e4b3437c808d076247e4996918e807f1c641ae8013003203c41a38071000616ac374898d070a05a401f80470456041c06285531d46531c923812d07622bc45518bc2808f084410a895a807f08ac0238e2b132e379429d8e2d09a600d41e983d1007d00d6269884c8007006438c835d023a01c49238003006a15249aa40358a9e0312001c71906ba006408e85ab01e21ba44c680fd002601c41a380032492011a001c6e90e320d7401a80030239011e108821527022b9448a8b16806b04748bb90b924dd006638c835d210200d41ff8019106601347e540198e320d74840803507fe46f42d380190ec6004ca8e804724924b6410880631609011e00980710e320ec489c90e3228a109c0b140358b4e397200cd3430f89000e38c91bd1d460614009813f1e820e9c1d881a703323ea4aca8f9f1b2e3c649a080031f21004e038871906ba0d1c00c811f0026154c2ab94770e26478c01a8047257a034c0258a6a808f1c6403880130aa60d74069871900e2047c009855728ee478c01a87130aa600641a38225008e012e18589b5157a2b1c5628101112a140c2ed91f0808f089438c835d023e01c4009855300320d1c2d0850525764aa407f83dd01fa358c07588950b3a1ee422f87f1136a29149bd8a9a8027004c38c835d008e012c07f80fd00e20d1c11280570ed2225455e87b310161bf45664057825a295406981e7283a1dcc0ab404780960e0c009811f0032015ca158dd5008d015e08f92a900960e0c142801300321c64038835d00ae04b40e08df3074e0ec40808cf91db63b0c4468a5505860414a3b80610256062c0ae8d71226236b425790ed066d04ae40780d2820b01c438c835d023e004c02b812d00960e0c67c81c100321c4c49383f71b5a24cc28740578026047c38c807106ba29340808df30256015c8f181051c2e079c49441058e3229bc038811f00260d745268101020a29b49548a6900960a141a381e5074e0ec488e8e5b1c8e29841618545072a38d43e887d322c21ebc8298a2f05dd015e38c8071023e004c1ae8a4d0202012c6f9812b255229a4142834728ee2a240f283a70762018488e89f11c8e0b0c37982ec8097004c08f80190e3201c41ae805702a6012c5268101033e04168f0871314de51dc2a091e680971c640388019023e004c02b815306ba04b40828df3020207041d883ad1d8607cc6b8879d274a012c70141f380f60a345278ea318be08aa0e0cdf302023a4c0f380d282a750ac09a92f910da14c46ea891c820b28dc05ac7691489015e009811f00321c64038835d01fa46f41ff93cb107e015c082812d1d4602d4a3b91e1054102d61ff883f237a04b475193cb00ae478c05a81f514b502d68de812d07fe478c1268eb3279603f405a86150c263bb4ab98f00820b1c64038811f002646f41ae801907fe4f2c41f805701fa0d1c5268a3914da) (ReplayFast.packedGroup 6 0x5600a812f006e034c4ca890f22b6262c1c887c912d21f0c0518e12806f1cd400ac9310dd219e42ac8067002a0e041ae90ff2a6a118200ac6e90cf2156400180150ade0ebc1e680370b461be423784eb094500de4c486792a9204740378069006e021c0008da302e208f42314087812a4db4180821900db22cc39788aa806f4acc01b889f0f5219aca814037931201a40368087028e366c6d0866b0c2236a200ac6e90cf2156406c8015025200dc46a8715015a26241f486db0352093c09c8471131219e4035806900da021c0a38d791b3649dc33589fb0d7500de00a81290dd219e42ac800300d601a403687110b1e55244c483e9113e04e404381471af2366c2ca8036810f262409c806900da36cc3358086828f01a430986151ba619ac6d5413980de01a46e68da28253000c2378f0d0ae100de10482fd11a200da056c79d20ca02b404a40678dd219e42ac831f10821a7409c8067002a04a406cc6f901b104a62f0885f0cf20a0ca58812901160a7c987839c80cf178442f8841063e000c033806b00d201b436b8d5308a64db425e84c91afe0a0c04581d91af504e6033806b00d201b41c0800d06ba08eca79822307f2227c199828301d635ea095c72f1345047e4d1872f131d0416944837481ff06443bf910081bf00d41b240ada2560ee2051c10b0696049c0ef855a80ef122c069407580ea01dc05680af1b0d02866f888a880fb31f43958c7a80e701549b940658cfe08bc100827b00c901c63428301127901963388b9f0ce90186341935080af2b045578a8124b6297201bc2df23f900d60f5805c803f047400f88751cad00660d79324802751b437b8ce28007478401b80350006004c38c835d00ae0064030829104320eac0398065262a131c22c892119d605e2032c719000600d401b80570032004c1ae8061052208641d5807308b611741e494ff02f101862b1840309e2091c6228c490c9a01f483f4019a66e46e400c824d049e006c32a840908b631242b18b8680af00dc001806500ae0064127865508b5015e001803700ca015c038801300c20862038d3ef00e1015e032910b0db60e0c34494bd081a443497b805700e700dc0018137060602e4038d3151a99015e38c835d00e200d402b80370026028c08e81ab0b4a170caac8249059e19043924065a2161b6c01a80030e320d7403292f700c21a2430190f319d6047a032c719000600d4009835d21fa43cca018ceb026a09340bc4061806a1c641ae92f724de04d40324037806a000c38c835d006e1a0488592af0db60ba442f806128060a2411440618e3201c40098035006e1a04957910b00ae0d7402395490146172408e8243117a06ac180955904d23d42023c135155a49ba01bc03500061c641ae8037124204d467580610062011a030c71906ba000c01a8037124233ac09a840b0036011e12680a2806f00d4001871906ba00dc030807311a2093c023932d00cb45dc05140478e3201c4001803700c201cc70388d1049e00d42b1801306ba12cc0b183b1008e0192039c719000600dc030803506ba25e422c93490032028a030c135026e00bc4bc8e6c806f117401a800300261c641ae8247099208ac2b18c450c423eb4290872f0c8500d601a803702c9011e44085530b2100de0098003006a011c8858707256216a41c286e9006e4814039824d0f56179410c40378e3201c40098003006a011c885870725624f9ca34810d01fa16a41c293670de205a41ae834707ce02842e380df043212fc11a93410a8a35640cc81eb0ede0ac446594bb099e018407f8105006e1cbc6d78afa820b0c2c8ea87b30f7e2fda07fc21115c6084c1c88ae481bf00d42d493e726ce0e1488592550db61b7c02380030e320d7437483b101fe037c912923b09ee4fbc2b082990419028601a85a9070a442c92a87070db61b7c02380131a9a116c05d80a921be0064106821905320c1c98480a080e71c640098003006a011c885870725620e142d4816906ba4814622824d04320ec496c8891042a051c5b1823d1685011e01a85a9070a01cc9a1852d0c02011a07acda504ae36da046cfed04ae4072039c71906ba00d42d486e906a608aa01ac073011a1c641ae910b0e0e4bdc07a8035265a047a01ac08d27ce1c64039910b01ea14bc38e870725ee0d7401a87450e260414937811f826a028a082d10b0e0e1b6c00180d9014604dc05c84468147004c051871881eb0d741ff951d0a5620fc300910c811b01cc38c910b124e1b7436d90f72a3901ce0468927011a182c08f871900e246f4009803506ba1d1407a92d900e6041452340738e320d748f08072823f1c641ae83ff279601c48de8013076244e4871914523c210bc0b140f580e21c641ae80d31106154c77e812d1392079c0308f70811b000c38c835d006a1d140098071011a0ec407f811f0e260fdcaae80f525b2041406988830aa638c2082c215020a0c0432840f5a5ba46f40c380f5143616dc24140f59c62053c07a411f811a03fc095811f2856101c297871d255d04ae0018719011a0d7437493cb0a564efc33d922c823f004c0bc871881ff478499b408d811a1c641ae910b27ce1c1c6ac824f049a44e41ff8def076d00668f0801881e322040f38f14806b00d42d085c280cb01947514035a6861c641ae80f100e2541400993670a5e4f2c08c83ff0b86))))) (q (q (q (ReplayFast.packedGroup 6 0x43ec08d87ff0ee21f044c6873f02ae384c1a28c770bba176c0648393040605e20dec6ff282a000c2a3872f018a04b40de41f9823e505465f80030ade33942e18669193607e45c48f9917b107e665f941506ba2afc5ec951503be51420fad415008e50e20f9c63f01ed076e0ba898c80cb076c03240998bc202620f0c17521710416a0981052799043e782848d1afd0416087872f020904aea7a8ed0820b0414094c2e101ed0416001856f020a04a408f812b0381041608f8105096d07063978cbc82571cbc095410583820034a0a810507020d74001856f03af39c436f90fe820b0414a0a835d0b950756a478abc83830704082c1d5020a1cbc67441d58e5a04120e0d413008e4f3207cc23d01c100de02380030d12402c01b86a101f106d63978abc83530dec18887a1276e4a9c00683990ba5067e033893682ef4d04aa7417582ea05da0cac0c5020e034a0c7c5db083105de37486ef06b21bb41b086ca82eb1ba4377835e82b302e405485668283041c9c24127a65e130207bd17d01ee0ebcaab40f781ee45f409380472aad049e0068127096e2d92093cc4528ee119c5d6872f176500de03a837d219200da07bcc5b0e5e311a073d0db12aa179c3ae40e3862e42c2027c15f0276266c1d14045808a013a04cc2e30c55011e04c804701c608dc9dc4047808e02640f081d5115d038e07381a900050266001819f060a019c34085f10d4e039c21887130dae05d40c79549008e0d744c183812a2a43fc433822707f2199c36e86df0db600bc94e8603032a4a5498981b50282167c9dc84710116026c3af809903be049c07181d7028a079c0ac84a481330d74385957f1bee0b446c540478132011c4204099833e1a04073871301ee1b64a5986eb245a026208dc0c5255a0bc207bc0670d024fc4073819f060a1c840e08841002e440c07b81410236487c0bb83708237039c3898067038221049379177033e005c36b83051afe09cc045809b023503de03380f68383039c0cf8305015e02e42b3411b874a3832073c19f0d02039c00183a1074a1c54a1086db24aa149430140e7836e003408d80e6836f15c4001418b831651da0dac21f065e2ebc38c84532841067e00186810d86067c0d4c4531e09067e0d480670d021b0c0cf81b51e0a1254292854d080906d60d4868126fe06d434086c30352019c3f384871afd046e0d6811a836b1a0436188d1292a039a0d4c6810d86003422986030db643fa073c06701cd067e00e912329ca0fb4a5f4195aae611449dc4193818a13fc08388b522e1011602286130c223fba0a0c7130dae16b2033c067051102ce006835f1059019e26488a116ba172c059838300ce0984782845300060d7a059c3010706228434486eb0a8630cc1448b5d1aa6540c28682b3028249dc2a186890dd60e0c3918415186602cc335859e81670784059839c82830e0c3758c330a8601c494288a103262d7404584c92a06143416f93c30282167a0c9c3830dd630cc2a1930b250906461f782be831f0a94a60418b8142112422540b58c32412a03cc079146e28e44d380b51485038e07189b0802b00543b54187802a44f20bcc01510b505be781904282cb0f9410a81df04061b3436785fb268e14520b1c72f13b9057631d861a82ab104c180809b12ca1a149d884eb0e19054e1c083b321c211ec3d0406780ce22f20a7c735169d052e2d985bb1795051e397811e827b1a0c276413999f213c2097c82b00d904aea2b8bd682532eec50081251919047ea088cfb021f000c0828b8b17ba504467d810f188615bc6508cc6820b2f74561834f0209043e0318ac2820b2b0ca088cfb2a9a038411e8cf481c30e041ae954d018d002e46a85cb070612e40708715020a0a9c36d88d505f2172c00541058706235425c85cb01ff098c28740e981d24054358905881d31aa4355900c81c313ec28740d991ea0c9a058d05d0c2a412a056c385073605ac14981b5036e268414b956a812f15ec38b857b0b86025c0f28161038e3cac1d392f91e5a3a0c39b839117a603fc09e81bf1e69025e0b081851e22079c50b8be50a060d9c1c88d0c810f558404383f5012e087c11381bf117d025e4958274810f043c9a8406f86be0062036c63b26c101ae340837f02e629c42f082e905c60412004c009012d01a638f84a12a7606ec0758480802b005439580150e662652033c5e10642339c2d6403784fa03a42354015802a00dc095806907020d74aa68ab913121cbc033406980d201b4043819300de01ac05690ab251e25da056c06b103a1e143e682a31316000c03780d9015a15bc4a5838b120102b605680b081b310c4056894b123e038443b40ad800601bc1c5857111ee0384434406d80da021e03788df07162332036c06f00d649e440c8803281d01a64b188e300d2253c484876910f6064c627406991e220243de9453121100de00a898f12f6265448789690006151c03585bb27b1005608f8015006e1ba403681930ab2021c034888710ca21dc7cc886880d301ac03481e70206063c3c08803258e237c2c68906810f01ac03480d3121e441c43f406d802a00dc1bc806d010e0312036c015006e0de4374806d010f064ca9a406d80d2236448081930b1a1564439403786f200da033c91701a222ca00ac015070200de1ae954d0972262401b80d100d900de48b872f121d) (ReplayFast.packedGroup 6 0xc0401380dd0b264572013c30100320e0c01380350166089a01ad15f225633e42794027856a164c00cc38306024ffc17182f7003209f413c805b0172012412880270ef6355c06485c305aa0c0c0289285127e00d40e2829705d6509a028cd3f006a48341e04035812e4d92013c027099213ac496402780ce11dc9ff80190092094417b827900b609ec1c1824111420c0401385ad006a4a1415a81d10ae60d8438486232b2a099c110951d1666233c1394035870609042d6804905ee006413c805b01724ffc450830100ce1a140f192311a7e074c01a857306c22a240be877902cd00d635f866b0b3e1b74372850b0ae610bc29e8290804f012417b801904f2016c05c838304822284180803503d648c48ae8051053a4cac013405182ce06c42b98a8880930c0402883830482012403781a480a301441af82b480a3006417b827900b602e4450838306be0552024c2f7003209e402d8301053a01240268051004e00d202dc8a1051501461808019053a0124028892504f24ffc98b804d05c6019c9b9805b0ef6032416a85c326c624b431181bf01ea0234036853108fa209427e874880b7019c9ff8301124a0b8c9b9805b1cce188c032863b04ee0b7c0c740659cce188c31d872f01a60b740c7404980320a74033893280330bdc1c1824111420c040338685238247ac024801901f60acc131806481f70124249932d12310066180838323d6086c0d482f9017202dc8e0804905ee09044508685003213ac236899309261afc019920f0dc2048494282b5127e470c19780fa8243026c918916d2a3e0bfa00cd3ff02420be405c80b706020e0c8e082f70482228434282b3003208cc01a92310922188a17fc48521310be617b83830482228434284bd06a22a849d886730bda098c2d584e908e90bde3428af6835f0e0c0fc8035035e4a8c95a42ef8e5e0ce2002c005166d0bb60028f44812f001404b4087800a021a0e3c005038d004e002801280af001402b41f1800a07c2175c005066106fe00281be833b00140ce42e3800a0e5a170c0050c910b7e00283c485bb00145f842db800a0f7a16ac0050e2d0b460028736859f00142b642cd800a333a165c00514450b1e0028aca858b001457042c3800a2caa160c0051a110afe0028be4856f001468f42b1800a3092154c00519c50a6e0028d0c852f00145d24277800a2e720e2c005150107060028a34833f00145574101913a040445141478c7203da087c5050191037e342838303f2228490f83b701be1fcc13b40058552051c002870b078623ca084d341049a35642aa405595a65372002c147052e07047d381c128e6043c1158005021208440e08a1d00aa1c2c08e89a506be3882084c005021e0714a398a1d00aa2cbc4e28b170c8a0422002c1c1021e08ac0028061033d043e479810f056e07040028bf9270e51cc15882110bc22874385885f07ba1cac46b833b0002436414d42bba73245bc17b42b1967a0ac4002820f0bc2287438582b710be0f743958d9d138e1e6c58f42b78642067a158c10f16790abe01783f92791070639581c0837b02ec0de41c1838a51cc0e08645278907063859365028e17840e286f5143a1c2c0e0833b0e1e213c4008733018a1cc4801943b1a1507060e0800c847708ec06441c5828e23cc33d85e72816534c17481c5230a003499483148553051c14bc70b052d043e36b810e845f4eec11742a5a35e0322061c0c303e909861c285ab04c105de0bb80c8847f165c06441159292032204cc3890b522c3c11f8115150901ae03580988547018c07b41878eee061a150c10311de153c9c9429f8d0607e2076c0ed044d0a661c2824084c70e0c3428262852f019c9a84295a08240f42be8f248527085c19342918872115407b4289869a03da0bac17506a90a160ba82dc81e705d4079428382ea2c1a13fc17510b909d60ba8d4284e705d4908426382ea4b42130c17523b9097e0ba82d4849305d41cf424782ea3632122c1751a8d090e0ba8836848305d495c423982ea237211bc1751ac108260ba8208846705d48d9422d82ea2602113c17527a9088e0ba922c843f05d44be420782ea081a007c175001d08360ba9224840b05d4157420182ea43720fcc1750e4507d60ba86e683ab2d544f48107139501866aa806081df1c145fb4073a71a2f32030cfbf00e6169c030838f26a101869a884ad037e018407741c1864223ca02dc05b0da901860308c4e837b09fc1024039807217a20b7c0f7252205bc0dac4c70961067e08788f282ef05d42ac41298b460322087c14700ce163c0ba81471e0a05dc2f080f70d0204a40068387033e4adc08782fe833f05d478292b10d02121c24a897d296105de0a38177001a4ac40cf8f05028d05de0a38177001a4ac40ba86810bc23c146bf944505d2022c8c286c50b42320c4be912b292d05de03381478e1601ca094c70b05e9047e3128176823700340514105a61213c2064c1470252047c064872f03e9032608280c9071207e4a0a835d2a9a12e408d8bc915660344252417983be03e208dc11f0236077c0da411b823e170c08d8bd714d22f6c2db812b8c76417208dc4b90b8604b409581d501a20b6a064c11f096e047c064872f17ad0326a0a80030ade07e408f81c102ea1bfc18594150006151c08281bd0b6e16fc2de8c99014604b4478810709fe)) (q (ReplayFast.packedGroup 6 0x73c08b4181800a00340b094d1026a518408bc1bf1511031e016810f040102669e4881b048e00b408740198132058400281490e12219c1c08335022e00642a285ef05090066006800502921c240b0802300c2550408b809910ce004c29182728027003400281490e12058401193650032004c076810f058d0266006800502921c240b08023026a219c17181c7010e01841c08311062653b400c8099030255041958d67018e364c167823d03e10606002800d00c2021c0b081490e12008c188831310ce53b400c8099037e242a04cd365000a4e1c40d80130549008e002808700c2008ca7d841b29e20ca404c4161800a003404381d3166105260029351001a01841c08a2a80330014006806100f5004e09a8251210e06046b98d8302c20baa004c0b7223500160a48fe70026041c0029363052200241a380190c4635947f38211064e1eec403819d0522006433c83c304c205dc9b994e310d60b720cec0051cce4d941488fe7001200149b18347003235943118211064e1eec40388ef03c101ee6b2936500f624b2004c00505220064004822b0522001400c81c100122fe473380a307ae35949b286d718a6067449641c1852200640048005078608aa009c00526c5002600293630c460a4400c800904223592004c2910012004c03ec3850b560a7a009c62303be00147f38e25280d002631181df000a00242808e20801303f47f3892d02ca4ac49b94005800a188c1b081df2a2a15cc1628ece800b3f9c148801305360afc166871b0ae600140048251210e0aa477e81c11a720392004c29b000a15cc166871b057e00641a3823b00120bc46a487c10cf220040bb88ef26c9002603e82c3004643e4004889b05950aa62a7868d0df9070608182ca80270a4416a81030abe004c39781c106720aa401182b105b62034a0e82d085b713fc400895f21ea17641ee885f26e6098416f42d58e5e0b540e0833905a221ac3ff880b283a0aa216ac34703ce1cbc19c82a105510b460a8829880ef144c9978076858f06fc29642818a3a06640b6827a84cf438c25842539d3e04ec71041fd84420a52035c1fd00d508a68258f270afa411210bc4a50b764f7a101c20304cd07f6110822f207507e600c8d64839f073ca8641739e6642842be909a82b31d94225402d805a0c5c87881fd276e5432071d37326c60a04397862308ce0afa03ac201045101ae81f80f7208d015612093508097181c30182290e3a1e22011c04b0cf6008a025d35103a601d4035802383b64d44011937303f2012c984867902e63f9c12882ef0616015422f8eeb05c6119c3114055a2ae206431187b7012d008e9b981f90096085c18e81d3059a4d4c9848679018a0b740b984ff210e094411581591f5e0b8c77580232745012e2e6936303a60dfc188883d01ea15cc09b8361058e038c8cd8f81228a556ca3083a50096054402a404ba10e094477e804b059e0cbc12942c786c220f409b857302ce421c1288efd058b0b44397800484f3041c13c42c19e7e04fc75042818672119c1624159858e0afc7fb80d280ab4a9c188837f02ce0564071805506e900ce01982812b3219d415bc4d1234507e60e98d6480eb22ec03a417386fe05440fc415982b205cc0cf41d380324d420b6c16d20a103ae075950c803b10bc8fd802f003a17d20cec07b0339074672b81d11c9a51e41018e4e83a3074c0e88e511c0e393a159cfb9045e3ed214ec29d1eca080c7b7429d845e086c7b5416da0aa15f4794411faa0e047c0b687070006146c31785e703e90a5e24b93cf09cd0a46160872f056d047e08f935084f703b411f41e185da0b3208fc16d03c2113477594d30cf23d3408f866c83c716a414c41e183c64dcc0f0862283c705b4a7e940b08020064006918529a505b60b682e304f60b1417081e307ea4dca13dc16d05c61cbc13d83f526e618ec163427b8e5e05b417181e3058d05b613d816d028f0a2c148814715b50a46023841c8517078c0f080472a6633f20b6c16d04fa09ec13b850f03c2343a13ec3f5214d07ce3978bb8837b299c31d8bcc82db1a9c13d81f3037a13c41fd816c84f7114c00142798526229454a427783c6143a133c22f20ad098e26291a284a3498414d85b1055102d605a905e846710c427140f7886a03da117c43701ed088621f80f68437112407b4203887603da0f1c64701ed078632980f683a710f407b41d1886603da0e4c44301ed071620880f6837b192c07b41a98af6447a0c0c57b030103262cc80c88343166c064419f8b3a03220c7c59f019105f623780c882e711cc064416782e603220acc50b019105462d280c881db1684064406780ce03b203fc15100fd05560ef820282870cbc0a1409d86f202720a4c6a726a1016e023805a824302bc0ac40ad83d602b207dc1df034103d605381bc81bb378417940b3808e0bea04bc1df27c902360ef94a6810f1c4c043406f8f7a53da036c1c901ed0196448844b0292099454940638aca290a02dc031003655c490240578456224432c80f100a3097470d4049840208ba01ac30d06160a5a00cc0270032003407b806726e60e0c34282f50af2152c0fc80351cce047403194c3033e1b241f1820f1cc6069424f8402806b009c00c82f5001a03dc03393730602098c0f082db00c6530c0cf86c9020e083c4ac8056804f0c0434286c30032) (ReplayFast.packedGroup 6 0xac0238601005b0864287402b800a000c01087110a3608b400985a90ade0034024821903c6143a009c0050042000c29485a9070a15bc00683b10025008600280030ade2354a3c85a9070a14a400680a30016005426f8497041a4c24a0f88d122da0dda00ac203209a086c8234013837601a497a4011800a1c14096830b0012028c0018547020e43ec3b887c102ae49ec1a14009800a00240ef80110702553425c951500262b6c00a802100f63b5a010c1451d590056002800d000615bc1c083b500220534010954d25663c7c04c87150dba063a009c0090026077c2874013800a0034001856f0702011c38a83cd0b961b7c36d89831ce2017c009839b06a1004e002800d0e2a1b7c001856f008e0e042e58e711306017c43382af0db6457c765920e80130014009800911aa2b6a004c005130600548bd8009128613ec1d4957f18b9005604580150012093c05a8006802b022c56d8013801a001438c80090c1a093c00a95150026010a00ac015001218341278011005600b435280b909ae135409b86d3206900b6003860d008100ae002860d005a1c54090802b09de1adc47c809b2b1100b600288e90ade0024306824f0d4a282405c84d522be021ca684015800a0024306824f002a00b42b7809700621a9450480af017213548af94d121a6021e00280070e2a002c05886dd060e13ecac4808703de06ac01080c880630014016917b0ade002412780470e2a23e4015845309d61adc6a284fb154e2adc54c83e51a6d00ae00287150db61b7c0158031000a1c5436f80470ade0e044c1800b253a090422b8e71091a495a018c005008e4764907847b11c900ae002804709aa4accab991d9006200ac907899f2ab6104c8904097800e183400880c100831a9c02080972566113c90a9031205a07dc81940c18c1a004435284d500810056a8a80050012183412780150e32004e30680070022485406080132072184c81b4013800e031c3098f5b20ae0ea436084fb0026404a063d0611eba0ea412e86c101d20ab2060c1e50182184c69d40c183ca1d7a00ac0090c1a093c02140138d5a0ab2004c005002a0b94aa282d700265534ac480092272030456d800502a2553438a80430dba4acc11f40c1802a0b5caa284fa816b004404bc23504b500560088009206a02dc09b8ec90396004c15e80bb014e0e041da85eb076606141e582d92072130c6f681a724a636ec79180c1030e070a009c0052a9a001404b8015002603e410b4097810e005600980b701763d640538011206a0b5caa29011000e005484a94f51da2095c0968b01125100560028011206a0b5cac44013816e02ec7ac80cd002240d4aa2800705ae404412b8224802300141c683812a9a0ed41d980db002a4acc0098097018e033400882fd05b2143c0ef80e1016a1362008c0c70022033c07181df01a9038e002954d071a0e041da80150766036c0098097018e004406784cd019a4acc05880e0819f00141c68381076a0ecc06d80150026025c06380cd2a9a29d45f78bed03be04aa066c14b27a22f9a063c005071a0e041da83b301b60054009809729ea553425c88ed010e05e410b4097800a4ebc002809702a20e041c683b5253a0664a1780c8812f00141c68381076a0034001856f227200440eb8005130600141c6838107660a9c9008129012e00141c682b507020ecc1da80db001a000c87184f72a9a00549599139002215bca4540b3894a2f842db8bee802b00140068003071a0e041da8015227200442b780b30fda260c40d80bd80160012059c005012f4ebc94e4015800a00541c6838107660b6416987150db619da00ac005071a0e041da81eb2a9a219c006800329ea12e41d980db017a12bc0088153012e134c2279215083e260c38a811126061b7c183929d0d4e494c0d581a70342005404cc1df0216021c4b34015800a00341c094f5071a39fcaa684b9059236f40b680cd002a1ff41194097800a00441c68381076a07ac43383b301b6003404b8307248e43fc9cb86df1306115c92b929c812f00149d78005071a0e041d983b511ca4a7415381ab24010046002838d07020ecc1da80db001a011c008408b91aa0012043c0870aba2ad2043c5b10b762b3203dc33d021501867da80f71f61015607b8228806b0014389804709e100b638c8004804f1b949db8d1106e900668ed8324802f043c076819903da04540cf801380120a1a002d35103f2005c002801900264f1c775845f02fa0784281805526c50066002801700320de45154019800a009c0098019005a4dcc0fc801726c600d431180970f72534c3d2826f00f61e8a016c1e30009006600b800529fa163a00bc1d30032004c0029351005a018400b926f009a02cc08c406180324d44002935900c215dc7e54061a6a200640029359019e1a040c8842b005a0b8caa081e1038a004c6b2862326c6084403d8d9480ab09442bf88190f6e00d404b8622805b004c02a8017005901569588018805b4d4400c800500261a0478283f5019e100470894e524de08c48c2802d1afe254c34d808b056e4b9408a81d902f500b61bc821f005a03b2011c10f04f5006600980e305c5004e0e9800d000a052438481610046018400c9387010e0e0404c801302ea147c02a409980320014006808702921c240b08023026a219c1c0809929a2031c43882a50302))) (q (q (ReplayFast.packedGroup 6 0xac016c3b100ca062a015c005002a000c38880170a3608b410c813d0a1d009e24c8d23274a035c025818a802b001400580148043001400180170a4a1df200ac0050116000c2b7800d0146001400b8003002a047c009856f001a00840238005000615bc006822b002e14a400981d11f4a03c409d8ed31eb5008608f827d2aa608ac7ad80f11f49005600280030ade00340518005002e000c2b788d528f2005200bc005000615bc00680a30026005c36e86db0e0e1c4400580210e3a1c8407685270c0653d4843822b04a63954011c2130b662202010c0a30a6605bc1ff94d70092093407f4017800a000c2b78013001a1c5400b872107060de41d6805f004206d401384f100465114a988e110dc2013403a4023804601b2013c005000615bc38a8017075a0034009872106f2017c01081b500da0e0c0238023845603c401588da8043014c01680b921b6134c011817f0061005e0028715000615bc00980170e3a146407685a7004e0ec43b290e322724be44bf86c3001e00d40208043004100d686d8427006200bc0e74027800a005c2d380030a4e009c00280030ade39b409b84f1145601242254027800a169c07680030ade009c01a802d25ba5414079803107b2468a01ac0ed210e001401380030ade109c006871d04860f5413f90db01da00c41b68674804f0014001871d0ade02bc05480b9026e039c0164017800a004c001856f001a017c01a8017005a436c25884d3004602e402a803101d614ca00bc005006a005c001871500be15bc009800d0762438c89c8267008225fc010802723b2010a013d341004e003a021d1df0c5a011405984a5025a3be47608eb104b23bea01ac005002e004c001856f006a1d949e39552806b0014001856f002600349008017008612c402f806d1f1a0014001856f00260034258803509e2234411386b3045603c402e862d0092236a021c005000615bc009800d0176438c26384cb00da01743168043006a13c41138049045603c40304043800a000c2b7800d0d0e4f1c12293ef0085005e00280030ade004c900801721c601a48af83b70d7204e42ff4069800a000c009801721c602e402f856f00aa14cc091802d21b6134c018802280ab0014001801321c602e42b7810f0a3a3444843803121b601040504017800a000c02f856f00264804006801700aa014c4bf8069054a14cc28385092346073c0184069a796494c08a91a30061017e8de942b0a650176002824f001e1b849404055800a000c2b78013001a12c40208687249208ac2728fb903923eaa015c1c90581005e0028013000615bc00b944709f2554c8358690802f0014001856f11a239b48768c2b10f9004e00280030ade00341c285a9002605a40158711002e02e40f580ad00a64464a238e6c80a709fc016c04100a600b483d405383920152020c21b008100b607b908c802f014c01680170b520e140b48423000a000c2b780130b520e1400b816900a608841f54053800a00b400b80030ade16a41c281690026014c10d805480b3081c8a340559dca04fc7b04053800a000c2b781c8805b0014001856f005a076c082402d800a313c00b85a9070a000c2b7802d09e22344106839d00b900b6a5d80170b520e14244849d0046459c2fc81a8802f001401583a701ba07b40018711002600b400b862f0186001437086a32501005e002802d002e421c01580030ade1c44009800d21b6014c018920b1882076c1414053800a000c0158711002616a42b781990a66399437086e529c2023c9f140318062014c10d81c920e615f479740538436072483c402d800a005c843802b0762000c2b785a9002600b486d8e0708564c141258e650d8206640188277042e3f3c28740319e6208840b9402d800a005c00985a9070a000c2b78031005a14cc62781e309e2076c24e94e1037100b62d48385048200b2025c22d043101260a38004805b00140d3800303da00ac1d8856f0b52004c00684f125fa18740d680bb0d1608ac127802c802f004c00b82a48063001401583a7000615bc1c28013001a421c0108217189e00c4984854504ee01243308f050cfe198c115837307b606640cd805280930114020c221045e41c2018c00500560e9c001856f04c2004c2d4838501ba0ec4388800d03c600c408681130a3a0664116877d0082010e115802c80831a5c2fa8201009500c600985a90a66538400285a9005607b41d883850efa06e460f809300360934016402b800a004c1c280030ade003438a88d50dba00c401581db00860c6415c92b30081010e0028013000615bc01888d5001a02e42168041814601aa015c005006216a400987150dba14cc089838524aa2354001856f00560ed41dd82ab22ce49dc020805900d5010600280030ade046a015c005006216a400987150dba14cc001856f001a005c84380a3005500c600285a9070a1c5492a80030ade00c4a23820d2612234473688888063001446a8003242a16a400987150dba14cc1c292550ade0034278911903b61224a5d8319004606640518055052900ae002856f00d6436c0cc81fd050100860108221045e41ba010d07901ee422a009c0050b520e14900867b04c20014009800300421c44294851b0b520e142b7800d2926481433f85e7283e07d4317831b21b60f249f0836d0ced004e002800300421c4428d822d0026) (ReplayFast.packedGroup 6 0x59453d4043802a00345558a7f255a2ada008c00901460104254800d00824d5400a92ad070a005417880110e5e2e9a01dc005002a000c2a38009001a06545bb80c4804700140228005017a008c1c2800911aa09841da83bb05ae0e340208185002a0034a0d80a327de0c1c88780bf01ae459c0d9815101fa4d2402191891eb2468ca6b94b704da05b40038e9500fe12d412a803b1f121d2c3a8877511821e1c0ee81e91d164bac7854023800a002c002838500120ed41dd82d711aa0104025836b108e059c84392dd045601fc0118e9480970e141da83bb05ae45b2024c005008b0034a104041800a0e1403e871501ca172c3788041000a172c46a8047002a002400680a3097208ac02284a5009203445218aa7156e0f9413c404980e606f47d24045800a002405188d50972001c2e58047045600540068045043a3e947668bc114ca2efc30a861302b90116004822b014600540068011025a00e474f4041802a00340208c75177200446354041800a23540ad80410e5e31b2020c015001a00440968a9718ca03ec5844015801200549b8800901a61cd4004800d008a01049bc4045800a0024069804717350106004936f000a0104001854726be1ffc4058049001201145a94049809219fc020800901a650740bb804a809300249a7800901a6003402490d70097010400480a301a6012c0b14049800a002433c83af008e010406980150006151c00680e502ee421c2d88049025a2d145a5821d149a2c745a64049801208ac06984e11d490106002804100920ebc2524049800a00240068b6d002a2d9c020804716fe294c06980030a8e176c31d900704d619e4081817713a1005600a800901a601f49a54041801204ca00ac0050012003400a8017023a01240208047110a4bdc0268b6d13a22e0c2528a53168e040c32092be809b0024069800d009a273c5b98a5116ea2d140f38641025a08f47a792f91d6d013600480d302c6002405180d303ce0a840a740418012028c069800d0081012600480170146034c00a800d265201065bf8b7113aa01245a54015800a00540208009001a498c49280d3023a028c86b800902c600242f8822b03ce040c02580851c420ec4702404b83ce1cbc1508b528083002400680d3014601045c18b7513b2079c1508b4e8093079c1504045801212da021c009001a510a020c271001300141ae8008807f2bc425d8b1e807b160c13482651c3d00d638f8721000100c60028003030a003408e802d0e22097ca15803104ca112a018c185001a04740f38e04805b1964132805080570ec489c894302bd009e0c2800d023a079c2f880271c324cb41d891390262250c027402783ce38641d8858280430014006835d032a00141ae800d09550006002824904464dfc8869201075a000400bc005002b00340db4001800a0d74006811d068e005c00a800105e2079c7c28a7914f60a845304001800a005400b80dd06ba003408e800102be008401382690b05009e97b822b24de07ec49189508043057c9a08e491c8a38ec13283631c3e37f4937912702f50006002835d001a04741a380030a8e519c0008e0b03ce064c55a4001800a0d740ff800d023a0d1c04080630f661f1c2878047124a2bdc1158095161600041b4828d03110056002835d001a0d1c00a4017800a0d741a3800d002600560b881d508c6270418788d70dfe0e44574823506821f043da808d096d004e002800d06ba0d1c0099377000a0d74006811d068e0c2c44a87b30f7e00544ff89af01de08d40af4015800a0d1c44a87bb100e1ecc3df830b06ba003408e80030a8e1b1c28984ff136227ac0af823506820e4450c401393c227244ef89e5122a278a006c021000a003400180170ade004ca83862f2ad2005405380b70176234414b84f8802b001401380150006005c00680132a0e18bcab4811f0e2214a428d800f0c5a00b494d844a804f004c09b80b71e2e00b2009c005001a000c00993a30a1d004e002856f054500360108005000615bc00b9479002a1c44294851b0026003401380ab016e093c016803500560eac1d8941b0ad60a74023949301e204d4159828b031500ae00280030ade003400b851b002a1c4401380ab016e093c0168035005500b60028013002e029469180b70156000c2b780150e22149428d800d023e446473693c7288e00d410483ab007a0864ac94027800a005c001856f0a4a14a40098137004e4dfc016811f092e0562016c005000615bc0068017002a14949bf84a70a8a04dc294802d000a000c2b7800d002e14949bf84a70a8a00ae10c80ca804f001400a8003026e15bc00b87110a4a14a428d8013001a218c0139219005608b401880350432062c03c9139041100d69378201046100c6002801500061c4400b851b0ade04dc013802b045a149429483b10756088c0c580310c020192018c005002e000c2b7801528f20a74388800d0a3608b40098525243214a411580f100ae00fc159818d04820a22015c005002e000c2b785290026047c0ac4027800a00540018137002e14942948027023e125c90083ad0895009e00280030ade004c00b851b0a5200543889479026e0ff400683fb0456009c292822d005607bc14e818b01e2086402b803f075606341599447051100ae002801500061c4400b851b0ade08b42948137001a0fec1158863014e)) (q (ReplayFast.packedGroup 6 0x20243de802722e20dbc60880470025009e004800d0016047400091290079004e00280170016001c0018347002a151c00980270a262494404806f0089003e002800b0006001c38880592272003a013c005000e0d1c0018547002a003400580090d8e004c08e8001003a2f4466a8c1103ce00a4013810104d20d8c71d402d800a001c9a0800b006a0034000801d00061c4400483b1074a45cc12f933709fa1b94a06836f006600dc1de802d0062012c50a4037800a00340058007068e0054001854700120c0401b82bb0f76201c9d640378002001c1a38015042a08440204033801a007e0058015018a1cbc5e38a0b024a325a00dc005001a001c004800b023a000400d83b1003e008c02383010042015a00fc01f004b00b43978024805b002c00e8015001a2884666812517c50096005801d002a00345198bf3024a338200fc005000e0ec40068009001604740008015008e0c04083805680370034003800900160474000802102bd0066002800b000e0d1c00a80030a8e002410e803928123c52005c005001a002c9239355000a0064003800b248e076c00e8015118a0d1c9ca872f003a338200cc0050016001c923801d002a076c4628347272a3332005c00500320024003800b008e00cc1158001001a0ebc33c829902ee1aec00d8ad12a9200b41d282fd2692068c131866f04161b8c247401b800a001c0058009008e00cc115800101fa006c1d8896f00ca0394005401b80162b4400cc0050012001c0058047006608ac00f8385000200dc02182e707620e9418286b5247605dc00d83af097a1a6c4b7816b06e6027413783090076012400c80fd004a54140324019807200040038347002a003419180190f722c640978b168093001c1a39335002900ee00080150012003406281952702059400c8b288037001c00580430d6a05dc1a3801b00760bc200dc005070a002c003804304720c141d88009008e00cc1158001009206c4049801b228e03940324049800a001c00580430d6a05dc1d880370012011c019822b009200140048007008e00cc11583850002000c388800d00b608dca7f914703060192024c0050002000c003871100120a8c22b9087050655d40124043806e47640054037800a00240058047006608ac00086b704320ebc8dc4033800a011c000800700120034a818301005e050c9968d4f00660e9c89284dc80670c043429503099206bc942402f860200044fe8f128017001400f800d000200740038347002a00bc40487bd00162f0c083816522e22fa45d180370065002e01788090f7a003400580430189002e0008015005e20243de93ab0ffe202c00e800d0016010c58d945f20460542021d4530029002e0008015005e0c2c00f801d0086041c0aa800b19a9010e0008015005e20243de801d001a1f3c6564033800a000c00387110012558433d8f050bc24ac40bb93f1040a0ba49378032805f005400e8023020e4cfc625401f801a007400a801f18ce041c017933f18e500be00a801d000e2edc0068c67020e46d200fc02f05a2001400f8015008e00042a880030a8e010c0838127222900be00280470002000c0038347002a151c264950304ea1a1418084cb02a2010c0838b77005e083c10a81a50106300404480de80870034631402f800a000400a80030a8e041c88a88090f7a130400fc1f317690006002850f003e000492388b08003007c2878015009200bc3978a75154a50dc3418129000100be0178048803f00140248015000e041c2878047068e000c2a38009009a007c1c18ba900ce0a3c99883e50085007e0028049002a001c08384770a1e011c00183470a8e002400f872f04262b544df83e50f35013600280070a1e19e400a8049020e011c00183470a8e00240bb911510121ef4026804f0e5e084c8ea8a74809f0014003850f008e0d1c00a8ac505262912026c005000e0d1c00a81070006151c287867902ee2ddc1c2804700122ea403382f10e5e2a0a024c00d06590076006801d08c900e600a8009001a00e2000c001000d00be00a8a6b28ae2ad200fc005000e0d1c00a80030a8e2b1454d8a6b07ca4e8200ec72d0e6a00545f3945719a100460838014801720243de8007068e005419187ff0f7e09540774007811600440068009000e1f54231801502e2013c1a44007800a012400480a30022003408e808b002a0134028804f000e007c0058e5700a618543098e4f1cb255cc26a802f082e04d4710801d032e37aa029c9b9158e1da453740518012028c008800d023a022c0e8404f81160732026c08b00220024006811d0146395c134825d1c864cdc0034049800a002c0028049001a325c553804d0012028c008811d002a2c4c1088e210456011c2ba404d80120034008804c80930054083800500a6013c0458049094a024400480a30022003408e801500a21c540058e570db619041f98bd1199a2c941ab8c7280a3001400580910012028c008800d023a014400a4053800a024400480a30022003408e8015008e002c028c22b013e3882027c00501161294048800901460044006811d009e28540238a110c76395a027c0110e5a2862026c4ab0329012e28781df002a243406c821517d1010600a800916424ab45724023801a4d52008c0050022235400287150dbe008c0f680410212143c00580f5060e13ea022cbfd181e) (q (ReplayFast.packedGroup 3 0x2400a8007001e000400185470281001e003802500130014107800f008e00bc00c4007800a001c0058009001a05c40078347002a000c2a390d9003d003e1ee800b000e006c0168021000a001c00b800f0046249402380132682002c01a8009001a04740008027076e01c401580390f3a388c210803e801f00140098007001600d400784fd001a0d1c0018547001200440ca80768027001c0058035001e1b949a090d50042009a008c015020e0044003800b006a0024006811d00020d1c00a92c7004e20241db87bd0056160c13282ba80230014003800b006a003c37284fd268208d400e8347002a000c2a380110a26) (ReplayFast.packedGroup 0 0x3400f8005004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31944 : (runProg 6 (evenMask 217) (s31944,get4 s31944 0) p31944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h64 h76 h84 h91 h96 h107 h112 h116 h117 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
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
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31944 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R Z7630 u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z5013,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,Z5536,Z1758,Z1758⟩,⟨Z2605,Z7059,Z2605,Z2605⟩⟩,⟨⟨Z270,(R Z4096 u112 112),(R Z7815 u116 116),Z270⟩,⟨(R u117 Z1067 117),(R Z5113 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5741,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2809 126),Z7184,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4331 u91 91),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u96 Z1223 96),Z5229,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2089 57),(R Z5841 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),Z7289,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z650,(R Z4646 u127 127),Z650,Z650⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5385 u107 107),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6928,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3454,Z7494,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3757,Z7715,(R u65 Z25 65)⟩,⟨Z907,(R Z5039 u112 112),Z907,Z907⟩,⟨Z1794,Z5575,Z1794,Z1794⟩,⟨Z2651,Z7085,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z318 71),(R Z4152 u84 84),(R Z7846 u116 116),(R u71 Z318 71)⟩,⟨Z1112,(R Z5145 u84 84),Z1112,Z1112⟩,⟨Z1969,(R Z5767 u127 127),Z1969,Z1969⟩,⟨(R u117 Z2863 117),Z7207,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z491,(R Z4388 u107 107),Z491,Z491⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5279 u107 107),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2169,Z6142,Z2169,Z2169⟩,⟨(R u126 Z3209 126),Z7349,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z684,(R Z4730 u127 127),Z684,Z684⟩,⟨(R u96 Z1634 96),(R (R Z5424 u91 91) u112 112),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u126 Z2380 126),Z6964,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3527,(R Z7520 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,Z7745,(R u1 Z41 1)⟩,⟨(R Z940 u3 3),(R Z5063 u84 84),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u4 Z1833 4),(R Z5680 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2673,Z7114,Z2673,Z2673⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4228 u112 112),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u7 Z1135 7),(R Z5170 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R Z5791 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7243,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z552 12),Z4530,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1363,(R Z5313 u91 91),Z1363,Z1363⟩,⟨Z2212,Z6887,Z2212,Z2212⟩,⟨Z3326,Z7407,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z714 7),Z4921,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),(R Z5468 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2423,Z6996,Z2423,Z2423⟩,⟨Z3574,(R Z7566 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),(R Z4051 u84 84),(R Z7768 u116 116),(R u12 (R u4 Z159 4) 12)⟩,⟨Z983,(R (R Z5088 u84 84) u91 91),Z983,Z983⟩,⟨Z1893,(R Z5707 u127 127),Z1893,Z1893⟩,⟨(R u117 Z2748 117),Z7147,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4280 u107 107),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u71 Z1172 71),(R (R Z5192 u84 84) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,(R (R Z5815 u107 107) u127 127),Z2052,Z2052⟩,⟨(R u121 Z2961 121),Z7265,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z609,(R Z4590 u107 107),Z609,Z609⟩,⟨Z1447,(R Z5356 u112 112),Z1447,Z1447⟩,⟨Z2256,Z6904,Z2256,Z2256⟩,⟨Z3380,Z7463,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z751 71),(R Z4956 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,(R (R Z5489 u91 91) u112 112),Z1724,Z1724⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7037,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3647,(R Z7595 u116 116),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3715,(R Z7683 u116 116),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z5019,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1762,Z5549,Z1762,Z1762⟩,⟨Z2611,Z7070,Z2611,Z2611⟩⟩,⟨⟨Z290,(R Z4120 u127 127),Z7823,Z290⟩,⟨Z1079,(R (R Z5129 u84 84) u107 107),Z1079,Z1079⟩,⟨Z1953,(R Z5751 u127 127),Z1953,Z1953⟩,⟨(R u126 Z2816 126),Z7189,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z459,(R Z4339 u91 91),Z459,Z459⟩,⟨Z1235,Z5258,Z1235,Z1235⟩,⟨(R u121 Z2119 121),(R Z5850 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7295,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z654,(R Z4655 u112 112),Z654,Z654⟩,⟨(R u126 Z1545 126),Z5391,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2325,Z6934,Z2325,Z2325⟩,⟨Z3489,Z7498,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,Z7729,(R u65 Z29 65)⟩,⟨(R Z911 u84 84),Z5044,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1814,Z5660,Z1814,Z1814⟩,⟨(R Z2660 u116 116),Z7090,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4162 u84 84) u112 112),(R Z7852 u116 116),(R u71 Z322 71)⟩,⟨Z1116,(R (R Z5150 u84 84) u112 112),Z1116,Z1116⟩,⟨Z1974,(R Z5772 u112 112),Z1974,Z1974⟩,⟨Z2884,Z7216,Z2884,Z2884⟩⟩,⟨⟨(R u12 Z499 12),(R Z4420 u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1316,(R Z5292 u112 112),Z1316,Z1316⟩,⟨Z2177,Z6410,Z2177,Z2177⟩,⟨Z3231,Z7357,Z3231,Z3231⟩⟩,⟨⟨Z690,(R Z4905 u84 84),Z690,Z690⟩,⟨(R u96 Z1640 96),(R Z5444 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u126 Z2393 126),Z6970,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3545,Z7535,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,Z7750,(R u65 Z67 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5071 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u4 Z1837 4),(R Z5690 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2677,(R Z7126 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4252 u127 127),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5175 u84 84) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),(R (R Z5796 u107 107) u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2941 57),Z7248,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R Z4554 u107 107),(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨Z1396,(R (R Z5320 u91 91) u112 112),Z1396,Z1396⟩,⟨Z2243,Z6891,Z2243,Z2243⟩,⟨Z3341,Z7418,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z722 7),(R Z4937 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R (R Z5473 u91 91) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7005,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3593,Z7581,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4063 u91 91),(R Z7792 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u4 Z989 4),(R (R Z5094 u84 84) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1899,Z5715,Z1899,Z1899⟩,⟨(R u117 Z2758 117),Z7154,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4287 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1183,Z5198,Z1183,Z1183⟩,⟨Z2062,(R Z5820 u112 112),Z2062,Z2062⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7270 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z626,(R (R Z4595 u107 107) u112 112),Z626,Z626⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5366 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u12 Z2260 12),Z6908,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3388,Z7471,Z3388,Z3388⟩⟩,⟨⟨(R Z782 u32 32),Z4969,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1741,(R Z5496 u91 91),Z1741,Z1741⟩,⟨(R u121 Z2547 121),Z7041,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,(R Z7603 u116 116),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3722,Z7694,(R u1 Z17 1)⟩,⟨Z875,(R Z5023 u107 107),Z875,Z875⟩,⟨Z1773,(R Z5556 u107 107),Z1773,Z1773⟩,⟨Z2619,Z7075,Z2619,Z2619⟩⟩,⟨⟨Z295,(R (R Z4130 u84 84) u91 91),Z7827,Z295⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5135 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1957,(R Z5755 u107 107),Z1957,Z1957⟩,⟨(R Z2846 u53 53),Z7197,(R Z2846 u53 53),(R Z2846 u53 53)⟩⟩,⟨⟨Z483,(R (R Z4344 u91 91) u112 112),Z483,Z483⟩,⟨(R u121 Z1268 121),(R Z5267 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5855,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3107,Z7304,Z3107,Z3107⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4668 u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1566,(R Z5400 u112 112),Z1566,Z1566⟩,⟨Z2334,Z6946,Z2334,Z2334⟩,⟨Z3503,Z7508,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,Z7735,(R u65 Z33 65)⟩,⟨Z915,Z5054,Z915,Z915⟩,⟨Z1818,(R Z5665 u112 112),Z1818,Z1818⟩,⟨(R Z2664 u116 116),Z7096,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4186 u84 84) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1123,(R (R Z5156 u84 84) u127 127),Z1123,Z1123⟩,⟨(R u7 Z1981 7),(R Z5778 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2897,Z7222,Z2897,Z2897⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4487 u112 112),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1336,Z5300,Z1336,Z1336⟩,⟨Z2186,Z6602,Z2186,Z2186⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7375 u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z696,(R (R Z4912 u84 84) u107 107),Z696,Z696⟩,⟨(R u96 Z1649 96),(R Z5452 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2402,Z6979,Z2402,Z2402⟩,⟨Z3550,(R Z7544 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,Z7754,(R u65 Z71 65)⟩,⟨(R Z969 u91 91),(R Z5078 u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1849,Z5695,Z1849,Z1849⟩,⟨Z2681,Z7132,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z343 7),Z4260,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R Z5180 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),(R (R (R Z5801 u107 107) u112 112) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7254,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 (R u4 Z563 4) 12),Z4560,(R u12 (R u4 Z563 4) 12),(R u12 (R u4 Z563 4) 12)⟩,⟨Z1403,(R Z5325 u91 91),Z1403,Z1403⟩,⟨Z2248,Z6895,Z2248,Z2248⟩,⟨Z3355,Z7440,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z736 71),(R Z4943 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R (R Z5478 u91 91) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,(R Z7020 u116 116),Z2461,Z2461⟩,⟨Z3609,(R Z7586 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4080,(R Z7801 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,(R (R Z5099 u84 84) u91 91),Z1044,Z1044⟩,⟨(R u117 Z1911 117),(R Z5720 u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7165 u116 116),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4303,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1205,(R Z5212 u91 91),Z1205,Z1205⟩,⟨(R Z2077 u112 112),Z5826,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z3018,(R Z7276 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z632,(R Z4610 u107 107),Z632,Z632⟩,⟨(R Z1496 u125 125),Z5376,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6913,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3433,Z7483,Z3433,Z3433⟩⟩,⟨⟨Z811,(R Z4978 u127 127),Z811,Z811⟩,⟨Z1749,(R Z5506 u91 91),Z1749,Z1749⟩,⟨Z2560,Z7048,Z2560,Z2560⟩,⟨Z3675,Z7614,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R Z7703 u116 116),(R u65 Z21 65)⟩,⟨Z885,(R (R Z5028 u107 107) u127 127),Z885,Z885⟩,⟨(R Z1788 u3 3),(R Z5569 u112 112),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2632,(R Z7080 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),(R Z4142 u84 84),Z7834,(R u7 Z306 7)⟩,⟨Z1106,(R (R Z5139 u84 84) u107 107),Z1106,Z1106⟩,⟨Z1963,(R Z5761 u112 112),Z1963,Z1963⟩,⟨(R u117 Z2852 117),Z7202,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4368 u91 91) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1280 121),Z5272,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2163,(R Z5862 u127 127),Z2163,Z2163⟩,⟨(R (R Z3123 u116 116) u128 128),Z7316,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z679,Z4683,Z679,Z679⟩,⟨(R u96 Z1581 96),Z5415,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2344 u125 125),(R Z6957 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3512,Z7513,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3800,Z7740,(R u4 (R u1 Z37 1) 4)⟩,⟨Z922,(R (R Z5058 u84 84) u91 91),Z922,Z922⟩,⟨(R u4 Z1827 4),(R (R Z5673 u107 107) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2669,(R Z7105 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z331 71),Z4211,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1127,(R (R Z5163 u84 84) u107 107),Z1127,Z1127⟩,⟨(R u7 Z1990 7),(R Z5787 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2920,Z7227,Z2920,Z2920⟩⟩,⟨⟨(R u12 Z547 12),(R Z4510 u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1346,(R Z5306 u127 127),Z1346,Z1346⟩,⟨Z2194,(R Z6694 u116 116),Z2194,Z2194⟩,⟨Z3319,Z7398,Z3319,Z3319⟩⟩,⟨⟨Z703,(R Z4916 u84 84),Z703,Z703⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5463 u91 91) u127 127),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2411,(R Z6990 u116 116),Z2411,Z2411⟩,⟨Z3568,(R Z7559 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,Z7762,(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,(R Z5082 u84 84),Z977,Z977⟩,⟨(R (R Z1868 u68 68) u116 116),Z5700,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2685,Z7136,Z2685,Z2685⟩⟩,⟨⟨(R u71 Z364 71),Z4275,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),(R Z5185 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,(R (R Z5806 u107 107) u127 127),Z2030,Z2030⟩,⟨(R u121 Z2953 121),Z7260,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z599,Z4566,Z599,Z599⟩,⟨(R u12 Z1410 12),(R Z5333 u112 112),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u12 Z2252 12),(R Z6899 u116 116),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3373,Z7450,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z745 71),Z4949,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R Z5482 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,Z7027,Z2507,Z2507⟩,⟨Z3620,Z7591,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z247,(R Z4088 u107 107),Z7809,Z247⟩,⟨(R u117 Z1053 117),(R Z5105 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1925,(R Z5733 u112 112),Z1925,Z1925⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7174,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4316 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1210 96),(R Z5220 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2081 u112 112),(R Z5836 u127 127),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z3022 57),(R Z7285 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z644,(R (R Z4620 u107 107) u127 127),Z644,Z644⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5381 u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6919,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3446,Z7489,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z827 1),Z5000,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1754,(R Z5523 u107 107),Z1754,Z1754⟩,⟨(R Z2584 u58 58),Z7055,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3691,(R Z7625 u116 116),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,Z7631,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z5015,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1759,Z5540,Z1759,Z1759⟩,⟨(R Z2607 u116 116),Z7064,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z287,Z4100,Z7818,Z287⟩,⟨Z1070,(R (R Z5114 u84 84) u127 127),Z1070,Z1070⟩,⟨(R (R Z1948 u46 46) u54 54),Z5745,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2812 126),Z7185,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4332 u91 91),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1224,Z5233,Z1224,Z1224⟩,⟨(R u57 Z2095 57),(R (R Z5842 u112 112) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),(R Z7290 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z651,(R Z4648 u127 127),Z651,Z651⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5387 u107 107),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6929,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3456,Z7495,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,Z7723,(R u65 Z26 65)⟩,⟨Z908,(R Z5040 u112 112),Z908,Z908⟩,⟨Z1797,(R Z5585 u127 127),Z1797,Z1797⟩,⟨Z2656,Z7086,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4154 u84 84) u107 107),(R Z7848 u116 116),(R u71 Z319 71)⟩,⟨Z1113,(R Z5146 u84 84),Z1113,Z1113⟩,⟨Z1971,(R Z5768 u112 112),Z1971,Z1971⟩,⟨(R u117 Z2864 117),Z7211,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4396 u112 112),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1312 u58 58),(R Z5280 u107 107),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2171,Z6202,Z2171,Z2171⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7353,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z685,(R Z4731 u127 127),Z685,Z685⟩,⟨(R u96 Z1635 96),(R Z5428 u91 91),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u126 Z2382 126),Z6965,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3530,Z7521,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R Z7746 u116 116),(R u1 Z42 1)⟩,⟨(R Z941 u3 3),(R (R Z5064 u84 84) u107 107),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u4 Z1834 4),(R Z5686 u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2674,Z7118,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z336 7),Z4230,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),(R (R Z5171 u84 84) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z5793 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7244,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z553 12),Z4531,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1364,(R Z5315 u91 91),Z1364,Z1364⟩,⟨Z2213,Z6888,Z2213,Z2213⟩,⟨Z3328,(R Z7409 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z716 7),Z4927,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z5470 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6998,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3575,Z7568,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),(R Z4052 u84 84),Z7778,(R u12 (R u4 Z161 4) 12)⟩,⟨(R u4 Z984 4),(R (R Z5091 u84 84) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1894 u53 53),(R Z5710 u112 112),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2749 117),Z7148,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z387,Z4283,Z387,Z387⟩,⟨(R u71 Z1174 71),(R Z5193 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2053,(R (R Z5816 u107 107) u127 127),Z2053,Z2053⟩,⟨(R u121 Z2962 121),Z7266,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z620,(R Z4591 u107 107),Z620,Z620⟩,⟨Z1461,Z5358,Z1461,Z1461⟩,⟨(R u12 Z2257 12),Z6905,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3382,(R Z7466 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z754,(R (R Z4957 u91 91) u107 107),Z754,Z754⟩,⟨Z1726,(R (R Z5491 u91 91) u112 112),Z1726,Z1726⟩,⟨(R u121 Z2541 121),Z7038,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,Z7596,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3716,Z7690,(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z5020 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,(R Z5550 u127 127),Z1763,Z1763⟩,⟨(R Z2612 u116 116),Z7071,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z291,(R Z4126 u84 84),Z7824,Z291⟩,⟨Z1082,(R (R Z5131 u84 84) u112 112),Z1082,Z1082⟩,⟨Z1954,(R Z5752 u127 127),Z1954,Z1954⟩,⟨(R u126 Z2818 126),Z7192,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z472,(R Z4340 u91 91),Z472,Z472⟩,⟨(R u57 Z1239 57),(R Z5261 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),(R (R Z5851 u112 112) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,Z7297,Z3071,Z3071⟩⟩,⟨⟨Z657,(R Z4663 u112 112),Z657,Z657⟩,⟨(R u126 Z1546 126),(R Z5396 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2326,Z6936,Z2326,Z2326⟩,⟨Z3498,(R Z7499 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,(R Z7732 u116 116),(R u65 Z30 65)⟩,⟨(R Z912 u84 84),Z5045,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1815 u107 107),Z5661,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2661 u116 116),Z7091,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4163 u84 84) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1118,(R Z5151 u84 84),Z1118,Z1118⟩,⟨Z1975,(R (R Z5773 u112 112) u127 127),Z1975,Z1975⟩,⟨Z2885,Z7217,Z2885,Z2885⟩⟩,⟨⟨(R u12 Z500 12),Z4470,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1317,(R Z5296 u112 112),Z1317,Z1317⟩,⟨Z2180,Z6550,Z2180,Z2180⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7359,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z691,(R (R Z4906 u84 84) u91 91),Z691,Z691⟩,⟨(R u96 Z1643 96),(R (R Z5445 u91 91) u107 107),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u126 Z2394 126),Z6975,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3546,Z7541,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3840,Z7751,(R u65 Z68 65)⟩,⟨(R Z966 u84 84),(R (R Z5072 u84 84) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u4 Z1838 4),(R Z5691 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2678,Z7128,Z2678,Z2678⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4254 u91 91),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5176 u84 84) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),(R (R Z5797 u107 107) u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),Z7249,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4555 u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u12 Z1397 12),(R Z5321 u91 91),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2244,Z6892,Z2244,Z2244⟩,⟨Z3351,Z7419,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z723 7),Z4938,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R (R (R Z5474 u91 91) u107 107) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z7011,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3595,Z7583,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4064 u91 91),Z7798,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u4 Z990 4),(R (R (R Z5095 u84 84) u91 91) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1900 117),(R Z5716 u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2761 117),(R Z7156 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4288 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1195,(R Z5199 u107 107),Z1195,Z1195⟩,⟨Z2068,(R Z5821 u112 112),Z2068,Z2068⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7273,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z628,(R (R Z4596 u107 107) u112 112),Z628,Z628⟩,⟨Z1487,(R Z5372 u127 127),Z1487,Z1487⟩,⟨(R u12 Z2261 12),Z6909,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3390,(R Z7472 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u96 Z787 96),(R Z4970 u107 107),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1743,(R Z5497 u91 91),Z1743,Z1743⟩,⟨(R u121 Z2548 121),Z7043,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,Z7607,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3724,(R Z7695 u116 116),(R (R u1 Z18 1) u3 3)⟩,⟨Z877,(R Z5024 u107 107),Z877,Z877⟩,⟨Z1779,(R Z5557 u107 107),Z1779,Z1779⟩,⟨Z2620,Z7076,Z2620,Z2620⟩⟩,⟨⟨Z296,(R (R Z4131 u84 84) u91 91),(R Z7828 u116 116),Z296⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5136 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1959,(R Z5758 u107 107),Z1959,Z1959⟩,⟨(R Z2848 u53 53),Z7198,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z484,(R Z4350 u91 91),Z484,Z484⟩,⟨(R u121 Z1270 121),(R Z5268 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5856 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7308,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4670 u112 112) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1571,(R Z5401 u112 112),Z1571,Z1571⟩,⟨Z2336,Z6949,Z2336,Z2336⟩,⟨Z3505,Z7509,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,Z7736,(R u65 Z34 65)⟩,⟨(R Z916 u84 84),(R Z5055 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1821,Z5670,Z1821,Z1821⟩,⟨Z2665,Z7097,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4187 u84 84) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1124,(R (R Z5157 u84 84) u107 107),Z1124,Z1124⟩,⟨(R u7 Z1984 7),Z5781,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2907,Z7223,Z2907,Z2907⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4490,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1337,Z5301,Z1337,Z1337⟩,⟨Z2187,(R Z6622 u116 116),Z2187,Z2187⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7390 u116 116),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z699,(R Z4913 u84 84),Z699,Z699⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z5453 u91 91) u127 127),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2404,(R Z6980 u116 116),Z2404,Z2404⟩,⟨Z3563,Z7548,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3862,Z7759,(R Z87 u68 68)⟩,⟨Z971,(R (R Z5079 u84 84) u107 107),Z971,Z971⟩,⟨Z1855,Z5696,Z1855,Z1855⟩,⟨Z2682,Z7133,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z344 7),Z4266,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R Z5181 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),(R Z5802 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2949 121),(R Z7255 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R Z4562 u112 112),(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨(R u12 Z1404 12),(R (R Z5326 u91 91) u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u12 Z2249 12),Z6896,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3357,(R Z7442 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z739 71),(R Z4945 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R (R Z5479 u91 91) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2462 64),Z7021,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3610,Z7588,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4083,Z7803,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1046 u53 53),(R (R Z5100 u84 84) u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1914 117),(R Z5722 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7167,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4306,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1206 u32 32),(R (R Z5213 u91 91) u107 107),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2078 u112 112),(R Z5827 u127 127),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3019 57),Z7278,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z635,(R Z4614 u107 107),Z635,Z635⟩,⟨(R Z1497 u125 125),Z5377,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6914,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3439,(R Z7484 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u1 Z814 1),Z4992,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1750,(R (R Z5507 u91 91) u127 127),Z1750,Z1750⟩,⟨Z2576,Z7049,Z2576,Z2576⟩,⟨Z3677,Z7615,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,Z7707,(R u65 Z22 65)⟩,⟨Z895,(R Z5029 u112 112),Z895,Z895⟩,⟨(R Z1790 u3 3),(R Z5570 u112 112),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2634,Z7082,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z315 7),(R Z4143 u84 84),(R Z7835 u116 116),(R u7 Z315 7)⟩,⟨Z1107,(R (R Z5141 u84 84) u112 112),Z1107,Z1107⟩,⟨Z1965,Z5762,Z1965,Z1965⟩,⟨(R u117 Z2854 117),Z7203,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R Z488 u76 76),Z4380,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1282 u91 91),Z5274,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2164,Z5866,Z2164,Z2164⟩,⟨(R u126 Z3206 126),Z7322,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z680,(R Z4706 u127 127),Z680,Z680⟩,⟨(R u96 Z1582 96),(R Z5416 u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2345 u125 125),Z6959,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3517,Z7515,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3818,Z7741,(R u4 (R u1 Z38 1) 4)⟩,⟨Z924,(R Z5059 u84 84),Z924,Z924⟩,⟨(R u4 Z1828 4),(R Z5677 u107 107),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2670,Z7107,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z332 71),Z4216,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1128,(R (R (R Z5164 u84 84) u107 107) u127 127),Z1128,Z1128⟩,⟨(R u7 Z1992 7),(R Z5788 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2925 u116 116) u128 128),Z7234,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),Z4514,(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨Z1347,Z5310,Z1347,Z1347⟩,⟨Z2196,Z6884,Z2196,Z2196⟩,⟨Z3320,Z7400,Z3320,Z3320⟩⟩,⟨⟨Z704,(R Z4918 u84 84),Z704,Z704⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5465 u91 91),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2413,Z6992,Z2413,Z2413⟩,⟨Z3569,Z7561,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z155 4) 12),Z3875,(R Z7764 u116 116),(R u12 (R u4 Z155 4) 12)⟩,⟨(R u4 Z978 4),(R Z5083 u84 84),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1869 u68 68) u116 116),(R Z5701 u127 127),(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨Z2686,Z7141,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z368 71),Z4276,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R (R Z5186 u84 84) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2032,(R Z5808 u107 107),Z2032,Z2032⟩,⟨(R u121 Z2955 121),Z7261,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z602,Z4570,Z602,Z602⟩,⟨(R u12 Z1414 12),Z5338,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2253,Z6900,Z2253,Z2253⟩,⟨Z3375,(R Z7451 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z746 71),Z4950,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,(R Z5483 u91 91),Z1706,Z1706⟩,⟨(R u57 Z2509 57),Z7031,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,Z7592,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z267,Z4091,(R Z7810 u116 116),Z267⟩,⟨(R u117 Z1056 117),(R (R Z5106 u84 84) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1928,(R Z5736 u112 112),Z1928,Z1928⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7175,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z436,(R Z4322 u91 91),Z436,Z436⟩,⟨Z1212,(R (R Z5221 u91 91) u127 127),Z1212,Z1212⟩,⟨(R Z2082 u112 112),(R Z5837 u127 127),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z3029 57),Z7286,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z646,(R Z4623 u112 112),Z646,Z646⟩,⟨(R u126 Z1533 126),(R Z5382 u107 107),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2295,Z6920,Z2295,Z2295⟩,⟨Z3447,Z7490,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z840 65),(R Z5001 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,(R Z5525 u112 112),Z1755,Z1755⟩,⟨(R (R Z2585 u54 54) u58 58),Z7056,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3694,Z7626,Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3712,Z7639,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z5016,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1760,(R Z5542 u107 107),Z1760,Z1760⟩,⟨(R Z2608 u116 116),Z7068,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z288,Z4111,Z7819,Z288⟩,⟨Z1076,(R Z5127 u84 84),Z1076,Z1076⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5746 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2813 126),(R Z7186 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u12 Z454 12),(R (R Z4334 u91 91) u107 107),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u96 Z1228 96),(R Z5251 u112 112),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2115 121),(R Z5845 u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3034 57),Z7293,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z652,(R Z4651 u112 112),Z652,Z652⟩,⟨(R u126 (R u96 Z1542 96) 126),(R (R Z5389 u107 107) u127 127),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6932,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3458,Z7496,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3775,Z7727,(R u65 Z27 65)⟩,⟨Z909,(R (R Z5041 u112 112) u127 127),Z909,Z909⟩,⟨Z1803,(R Z5586 u127 127),Z1803,Z1803⟩,⟨Z2657,Z7088,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4156 u84 84) u107 107),(R Z7849 u116 116),(R u71 Z320 71)⟩,⟨Z1114,(R (R Z5147 u84 84) u127 127),Z1114,Z1114⟩,⟨Z1972,(R Z5769 u112 112),Z1972,Z1972⟩,⟨(R Z2876 u127 127),Z7212,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z493,Z4411,Z493,Z493⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5282 u107 107),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2173,Z6310,Z2173,Z2173⟩,⟨(R u64 Z3220 64),Z7354,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z687,(R Z4732 u127 127),Z687,Z687⟩,⟨(R u96 Z1637 96),(R Z5429 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u126 Z2384 126),Z6968,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3531,(R Z7529 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,Z7748,(R u1 Z44 1)⟩,⟨(R Z942 u3 3),(R (R Z5066 u84 84) u112 112),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1835,(R Z5687 u112 112),Z1835,Z1835⟩,⟨Z2675,Z7119,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z337 7),Z4232,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R (R Z5172 u84 84) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),(R Z5794 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2939 57),Z7245,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 (R u4 Z554 4) 12),Z4543,(R u12 (R u4 Z554 4) 12),(R u12 (R u4 Z554 4) 12)⟩,⟨Z1365,(R Z5317 u91 91),Z1365,Z1365⟩,⟨Z2214,Z6889,Z2214,Z2214⟩,⟨Z3337,Z7412,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z719 7),Z4931,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1675 1),(R Z5471 u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6999 u116 116),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3579,Z7578,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4059,Z7779,(R u4 (R Z164 u3 3) 4)⟩,⟨(R u4 Z986 4),(R (R Z5092 u84 84) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1895 u53 53),Z5712,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2755 117),(R Z7150 u116 116),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4284,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),Z5194,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2055,(R Z5817 u112 112),Z2055,Z2055⟩,⟨(R u121 Z2963 121),Z7267,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z621,(R Z4592 u107 107),Z621,Z621⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5362 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u12 Z2258 12),Z6906,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3384,Z7469,Z3384,Z3384⟩⟩,⟨⟨Z758,(R (R Z4959 u91 91) u112 112),Z758,Z758⟩,⟨Z1729,(R (R Z5492 u91 91) u112 112),Z1729,Z1729⟩,⟨(R u121 Z2542 121),Z7039,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,Z7601,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3718,Z7692,(R u1 Z14 1)⟩,⟨Z859,(R Z5021 u107 107),Z859,Z859⟩,⟨Z1764,(R (R Z5552 u107 107) u112 112),Z1764,Z1764⟩,⟨Z2613,Z7072,Z2613,Z2613⟩⟩,⟨⟨Z293,(R Z4127 u84 84),(R Z7825 u116 116),Z293⟩,⟨Z1088,(R Z5132 u84 84),Z1088,Z1088⟩,⟨Z1955,(R Z5753 u107 107),Z1955,Z1955⟩,⟨Z2825,Z7194,Z2825,Z2825⟩⟩,⟨⟨Z473,(R (R Z4342 u91 91) u112 112),Z473,Z473⟩,⟨(R u57 Z1242 57),Z5262,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),(R (R Z5852 u112 112) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3089 64),Z7298,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z663,(R Z4666 u112 112),Z663,Z663⟩,⟨Z1553,(R Z5397 u112 112),Z1553,Z1553⟩,⟨Z2330,Z6937,Z2330,Z2330⟩,⟨Z3500,Z7503,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3782,Z7733,(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R Z5046 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1816 u107 107),(R Z5662 u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2662 u116 116),Z7092,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4164 u84 84) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1119,(R Z5154 u84 84),Z1119,Z1119⟩,⟨Z1976,Z5776,Z1976,Z1976⟩,⟨Z2888,Z7218,Z2888,Z2888⟩⟩,⟨⟨(R u12 Z503 12),(R Z4478 u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1326,(R (R Z5297 u112 112) u127 127),Z1326,Z1326⟩,⟨Z2183,Z6554,Z2183,Z2183⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7367,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z692,(R Z4909 u84 84),Z692,Z692⟩,⟨(R u96 Z1644 96),(R (R Z5447 u91 91) u112 112),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2396 u112 112),Z6976,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3547,Z7542,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R Z7752 u116 116),(R u65 Z69 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5073 u84 84) u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1845,(R (R Z5692 u112 112) u127 127),Z1845,Z1845⟩,⟨Z2679,Z7129,Z2679,Z2679⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4255 u91 91),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5177 u84 84) u112 112) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),(R (R Z5799 u107 107) u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),Z7250,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 (R u4 Z560 4) 12),(R Z4556 u107 107),(R u12 (R u4 Z560 4) 12),(R u12 (R u4 Z560 4) 12)⟩,⟨Z1398,(R Z5322 u91 91),Z1398,Z1398⟩,⟨Z2245,Z6893,Z2245,Z2245⟩,⟨Z3352,Z7420,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z725 7),Z4940,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R (R Z5475 u91 91) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7016,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3596,Z7584,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4068,Z7799,(R u7 (R u1 Z206 1) 7)⟩,⟨Z992,(R (R Z5096 u84 84) u91 91),Z992,Z992⟩,⟨(R u117 Z1903 117),(R (R Z5718 u107 107) u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2764 117),Z7159,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4292,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u32 32),(R Z5201 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2072,(R (R Z5822 u112 112) u127 127),Z2072,Z2072⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7274,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z629,(R Z4598 u107 107),Z629,Z629⟩,⟨Z1490,(R Z5373 u107 107),Z1490,Z1490⟩,⟨(R u12 Z2262 12),Z6911,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3425,Z7479,Z3425,Z3425⟩⟩,⟨⟨(R u96 Z798 96),(R Z4972 u112 112),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1744,(R (R Z5498 u91 91) u127 127),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7044,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3670,Z7609,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,Z7696,(R u65 Z19 65)⟩,⟨Z879,(R Z5026 u107 107),Z879,Z879⟩,⟨Z1782,(R Z5566 u112 112),Z1782,Z1782⟩,⟨Z2623,Z7077,Z2623,Z2623⟩⟩,⟨⟨Z297,(R (R Z4132 u84 84) u91 91),(R Z7830 u116 116),Z297⟩,⟨Z1103,(R (R Z5137 u84 84) u127 127),Z1103,Z1103⟩,⟨Z1961,(R Z5759 u107 107),Z1961,Z1961⟩,⟨(R Z2849 u53 53),Z7199,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z485,(R (R Z4366 u91 91) u127 127),Z485,Z485⟩,⟨(R u121 Z1271 121),(R Z5270 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5860,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7309,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4671 u112 112) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1574 u32 32),(R (R Z5402 u112 112) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2339,Z6952,Z2339,Z2339⟩,⟨Z3506,(R Z7510 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z35,Z3795,Z7738,Z35⟩,⟨Z917,(R Z5056 u127 127),Z917,Z917⟩,⟨(R u4 Z1822 4),(R Z5671 u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2667,Z7103,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4188 u84 84) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1125,(R (R (R Z5158 u84 84) u107 107) u112 112),Z1125,Z1125⟩,⟨(R u7 Z1986 7),(R Z5782 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2908,Z7224,Z2908,Z2908⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4494,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1339,(R Z5302 u127 127),Z1339,Z1339⟩,⟨Z2188,Z6638,Z2188,Z2188⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7392,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z701,(R (R Z4914 u84 84) u112 112),Z701,Z701⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z5457 u91 91) u112 112),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2406,Z6988,Z2406,Z2406⟩,⟨Z3564,(R Z7550 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3863,Z7760,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u4 Z973 4),(R Z5080 u84 84),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1866 u68 68),(R Z5697 u127 127),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2683,Z7134,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z362 71),Z4268,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R (R Z5182 u84 84) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),(R Z5804 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),Z7256,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 (R u4 Z566 4) 12),(R Z4563 u112 112),(R u12 (R u4 Z566 4) 12),(R u12 (R u4 Z566 4) 12)⟩,⟨(R u12 Z1408 12),Z5330,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2250,Z6897,Z2250,Z2250⟩,⟨Z3359,Z7445,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z740 71),Z4946,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),(R (R (R Z5480 u91 91) u107 107) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2463,(R Z7025 u116 116),Z2463,Z2463⟩,⟨Z3611,Z7589,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4084,(R Z7806 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1049 u53 53),(R (R (R Z5101 u84 84) u91 91) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1919,(R (R Z5724 u107 107) u127 127),Z1919,Z1919⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7168 u116 116),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4310 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1207 u32 32),(R (R Z5215 u91 91) u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2079,(R Z5831 u127 127),Z2079,Z2079⟩,⟨(R u57 Z3020 57),Z7283,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z638,(R (R Z4618 u107 107) u127 127),Z638,Z638⟩,⟨(R Z1498 u125 125),Z5379,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6915 u116 116),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3441,(R Z7486 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z817 1),(R Z4995 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1752,(R (R Z5508 u91 91) u127 127),Z1752,Z1752⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7051 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3689,(R Z7616 u116 116),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,Z7709,(R u65 Z23 65)⟩,⟨Z897,Z5033,Z897,Z897⟩,⟨(R Z1791 u3 3),(R (R Z5571 u112 112) u127 127),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2635,Z7083,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z316 7),(R Z4148 u84 84),(R Z7844 u116 116),(R u7 Z316 7)⟩,⟨Z1108,(R Z5142 u84 84),Z1108,Z1108⟩,⟨Z1966,Z5765,Z1966,Z1966⟩,⟨(R u117 Z2855 117),Z7204,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R Z489 u76 76),Z4384,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1288,Z5275,Z1288,Z1288⟩,⟨Z2166,(R Z5868 u127 127),Z2166,Z2166⟩,⟨(R u126 Z3207 126),Z7329,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z682,(R Z4707 u127 127),Z682,Z682⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5417 u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2346 u125 125),Z6960,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3519,Z7516,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3821,Z7742,(R u4 (R u1 Z39 1) 4)⟩,⟨Z926,(R Z5061 u84 84),Z926,Z926⟩,⟨Z1830,(R Z5678 u107 107),Z1830,Z1830⟩,⟨Z2671,Z7108,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z333 71),Z4224,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1129,(R (R Z5165 u84 84) u112 112),Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R (R Z5789 u107 107) u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7235,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4518 u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1349,(R Z5311 u127 127),Z1349,Z1349⟩,⟨Z2198,Z6885,Z2198,Z2198⟩,⟨Z3322,Z7401,Z3322,Z3322⟩⟩,⟨⟨Z705,(R Z4919 u84 84),Z705,Z705⟩,⟨Z1659,(R (R Z5466 u91 91) u112 112),Z1659,Z1659⟩,⟨Z2418,Z6993,Z2418,Z2418⟩,⟨Z3570,(R Z7562 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),Z3881,(R Z7766 u116 116),(R u12 (R u4 Z156 4) 12)⟩,⟨(R u4 Z980 4),(R Z5086 u84 84),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z1870 u68 68) u116 116),Z5705,(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,⟨Z2691,Z7145,Z2691,Z2691⟩⟩,⟨⟨(R u71 Z369 71),(R Z4278 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),(R Z5190 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,(R (R Z5810 u107 107) u127 127),Z2041,Z2041⟩,⟨(R u121 Z2956 121),Z7262,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z603,(R Z4586 u127 127),Z603,Z603⟩,⟨(R u96 Z1433 96),(R Z5339 u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2254,Z6901,Z2254,Z2254⟩,⟨Z3376,Z7452,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z748 71),(R Z4951 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R (R Z5487 u91 91) u127 127),Z1712,Z1712⟩,⟨(R u57 Z2516 57),(R Z7032 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3644,Z7593,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z268,Z4092,Z7812,Z268⟩,⟨(R u117 Z1058 117),(R (R Z5108 u84 84) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1931,(R (R Z5737 u112 112) u127 127),Z1931,Z1931⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7178,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z440,(R Z4324 u91 91),Z440,Z440⟩,⟨(R u96 Z1217 96),Z5225,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2083,(R Z5838 u112 112),Z2083,Z2083⟩,⟨(R u57 Z3030 57),Z7287,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z647,(R Z4624 u112 112),Z647,Z647⟩,⟨(R u126 Z1535 126),(R (R Z5383 u107 107) u112 112),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2310,Z6923,Z2310,Z2310⟩,⟨Z3449,Z7491,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z843 65),(R Z5011 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,(R Z5533 u107 107),Z1756,Z1756⟩,⟨(R (R Z2586 u54 54) u58 58),Z7057,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3696,Z7627,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3713,(R Z7641 u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z5018,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1761,(R Z5544 u112 112),Z1761,Z1761⟩,⟨(R Z2610 u116 116),Z7069,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z289,(R Z4119 u127 127),Z7820,Z289⟩,⟨Z1077,(R Z5128 u84 84),Z1077,Z1077⟩,⟨Z1951,Z5750,Z1951,Z1951⟩,⟨(R u126 Z2815 126),Z7188,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4335 u91 91) u107 107),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1231 u84 84),(R Z5257 u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2117 121),(R (R Z5846 u112 112) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),Z7294,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z653,(R Z4654 u112 112),Z653,Z653⟩,⟨(R u126 Z1544 126),(R Z5390 u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2323,Z6933,Z2323,Z2323⟩,⟨Z3472,Z7497,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,(R Z7728 u116 116),(R u65 Z28 65)⟩,⟨Z910,Z5042,Z910,Z910⟩,⟨(R Z1813 u107 107),(R Z5656 u112 112),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2658,Z7089,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z321 71),(R Z4160 u84 84),(R Z7851 u116 116),(R u71 Z321 71)⟩,⟨Z1115,(R (R Z5148 u84 84) u107 107),Z1115,Z1115⟩,⟨Z1973,(R Z5771 u112 112),Z1973,Z1973⟩,⟨Z2878,(R Z7213 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u12 Z497 12),Z4416,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5284 u107 107) u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2175,Z6362,Z2175,Z2175⟩,⟨(R u64 Z3221 64),Z7355,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z689,(R Z4904 u84 84),Z689,Z689⟩,⟨(R u96 Z1638 96),(R (R Z5430 u91 91) u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u126 Z2391 126),(R Z6969 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3533,Z7533,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,Z7749,(R u65 Z66 65)⟩,⟨(R Z943 u3 3),(R Z5068 u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u4 Z1836 4),(R Z5688 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2676,Z7124,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z338 7),Z4243,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),(R (R Z5173 u84 84) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),(R (R Z5795 u107 107) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2940 57),(R Z7246 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),Z4547,(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨Z1394,(R (R Z5318 u91 91) u107 107),Z1394,Z1394⟩,⟨Z2242,Z6890,Z2242,Z2242⟩,⟨Z3339,Z7413,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z720 7),(R Z4936 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1678 1),(R (R Z5472 u91 91) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z7003,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3589,Z7579,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z194,Z4060,Z7791,Z194⟩,⟨(R u4 Z987 4),(R (R (R Z5093 u84 84) u91 91) u107 107),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1897 u53 53),Z5714,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2757 117),Z7153,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4286 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,Z5196,Z1182,Z1182⟩,⟨Z2059,(R Z5818 u112 112),Z2059,Z2059⟩,⟨(R (R u121 Z2964 121) u125 125),Z7268,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z625,(R (R Z4594 u107 107) u112 112),Z625,Z625⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5364 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2259,Z6907,Z2259,Z2259⟩,⟨Z3385,Z7470,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z4965 u91 91) u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1740,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1740,Z1740⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7040,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3661,Z7602,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,Z7693,(R u1 Z15 1)⟩,⟨Z864,(R (R Z5022 u107 107) u112 112),Z864,Z864⟩,⟨Z1765,(R Z5553 u107 107),Z1765,Z1765⟩,⟨Z2617,Z7073,Z2617,Z2617⟩⟩,⟨⟨Z294,(R Z4128 u84 84),Z7826,Z294⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5133 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1956,(R (R Z5754 u107 107) u112 112),Z1956,Z1956⟩,⟨Z2830,Z7195,Z2830,Z2830⟩⟩,⟨⟨Z476,(R (R Z4343 u91 91) u112 112),Z476,Z476⟩,⟨(R u57 Z1248 57),Z5266,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2131 u107 107),Z5854,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3095 u58 58),Z7303,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4667 u112 112),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1564,(R Z5398 u112 112),Z1564,Z1564⟩,⟨Z2332,Z6942,Z2332,Z2332⟩,⟨Z3501,Z7506,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3783,Z7734,(R u65 Z32 65)⟩,⟨(R Z914 u84 84),Z5048,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1817 u107 107),(R Z5663 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2663 u116 116),(R Z7093 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4179 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1121,(R Z5155 u84 84),Z1121,Z1121⟩,⟨Z1977,Z5777,Z1977,Z1977⟩,⟨(R u64 Z2895 64),Z7220,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4486 u112 112),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1328,Z5298,Z1328,Z1328⟩,⟨Z2185,Z6558,Z2185,Z2185⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7372,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z693,(R Z4911 u84 84),Z693,Z693⟩,⟨(R u96 Z1646 96),(R Z5451 u91 91),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2401,Z6978,Z2401,Z2401⟩,⟨Z3548,Z7543,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,Z7753,(R u65 Z70 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5077 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1846,Z5693,Z1846,Z1846⟩,⟨Z2680,Z7130,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z342 7),(R Z4256 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R Z5178 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),(R (R Z5800 u107 107) u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),Z7253,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),Z4559,(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨(R u12 Z1402 12),(R Z5324 u91 91),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u12 Z2246 12),Z6894,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3353,(R Z7421 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z733 71),Z4942,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R (R Z5476 u91 91) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2459,Z7018,Z2459,Z2459⟩,⟨Z3606,Z7585,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4076,Z7800,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R (R Z5097 u84 84) u91 91),Z1023,Z1023⟩,⟨(R u117 Z1905 117),(R Z5719 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7161 u116 116),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4296,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1204 u32 32),(R Z5207 u127 127),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2075,Z5825,Z2075,Z2075⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7275,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z631,(R Z4602 u107 107),Z631,Z631⟩,⟨(R Z1495 u125 125),(R Z5375 u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2282,Z6912,Z2282,Z2282⟩,⟨Z3427,(R Z7481 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z4977,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1746,(R (R Z5502 u91 91) u127 127),Z1746,Z1746⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7046,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3674,Z7613,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,Z7701,(R u65 Z20 65)⟩,⟨Z882,(R Z5027 u107 107),Z882,Z882⟩,⟨(R Z1787 u3 3),(R Z5567 u112 112),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2629,Z7078,Z2629,Z2629⟩⟩,⟨⟨Z298,(R Z4136 u84 84),Z7831,Z298⟩,⟨Z1105,(R Z5138 u84 84),Z1105,Z1105⟩,⟨Z1962,(R (R Z5760 u107 107) u127 127),Z1962,Z1962⟩,⟨Z2850,(R Z7200 u116 116),Z2850,Z2850⟩⟩,⟨⟨Z486,(R (R Z4367 u91 91) u127 127),Z486,Z486⟩,⟨(R u121 Z1279 121),Z5271,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5861 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z7314,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4672 u112 112) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1578 u32 32),(R Z5407 u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2342 u125 125),Z6955,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3509,Z7512,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3799,(R Z7739 u116 116),(R u4 (R u1 Z36 1) 4)⟩,⟨Z921,(R Z5057 u84 84),Z921,Z921⟩,⟨(R u4 Z1825 4),(R Z5672 u107 107),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2668,Z7104,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z330 71),Z4192,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1126,(R (R Z5159 u84 84) u107 107),Z1126,Z1126⟩,⟨(R u7 Z1987 7),Z5786,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2914,(R Z7225 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4506,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1340,Z5305,Z1340,Z1340⟩,⟨Z2191,(R Z6646 u116 116),Z2191,Z2191⟩,⟨Z3318,(R Z7393 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z702,(R Z4915 u84 84),Z702,Z702⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5461 u91 91),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2407,Z6989,Z2407,Z2407⟩,⟨Z3566,Z7556,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R Z7761 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u4 Z976 4),(R (R Z5081 u84 84) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1867 u68 68) u116 116),Z5699,(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,⟨Z2684,(R Z7135 u116 116),Z2684,Z2684⟩⟩,⟨⟨(R u71 Z363 71),Z4272,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R Z5184 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),(R Z5805 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),Z7258,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4564 u112 112),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1409,(R Z5331 u107 107),Z1409,Z1409⟩,⟨(R u12 Z2251 12),Z6898,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3372,Z7449,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z742 71),Z4947,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R (R Z5481 u91 91) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,Z7026,Z2472,Z2472⟩,⟨Z3613,Z7590,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4087 u107 107),Z7808,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1051,(R Z5104 u84 84),Z1051,Z1051⟩,⟨Z1924,(R Z5725 u112 112),Z1924,Z1924⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7170 u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4315 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1208 u32 32),(R Z5216 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2080 u112 112),Z5835,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z3021 57),Z7284,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z641,(R (R Z4619 u107 107) u127 127),Z641,Z641⟩,⟨(R Z1499 u125 125),Z5380,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6918,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3443,(R Z7488 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z823 1),Z4997,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1753,Z5522,Z1753,Z1753⟩,⟨(R (R Z2582 u54 54) u58 58),Z7054,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3690,Z7624,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,Z7714,(R u65 Z24 65)⟩,⟨Z899,(R Z5035 u127 127),Z899,Z899⟩,⟨Z1792,Z5574,Z1792,Z1792⟩,⟨Z2637,Z7084,Z2637,Z2637⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4150 u84 84),Z7845,(R u7 (R Z317 u3 3) 7)⟩,⟨Z1110,(R Z5143 u84 84),Z1110,Z1110⟩,⟨Z1968,Z5766,Z1968,Z1968⟩,⟨Z2858,Z7205,Z2858,Z2858⟩⟩,⟨⟨(R Z490 u76 76),(R Z4387 u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5276 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2167,(R Z5872 u127 127),Z2167,Z2167⟩,⟨(R u126 Z3208 126),Z7337,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z683,(R Z4727 u127 127),Z683,Z683⟩,⟨(R u96 Z1633 96),(R Z5421 u91 91),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2347 u125 125),Z6961,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3524,Z7518,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,Z7743,(R u1 Z40 1)⟩,⟨(R Z938 u3 3),(R Z5062 u84 84),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u4 Z1831 4),(R (R Z5679 u107 107) u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2672,Z7113,Z2672,Z2672⟩⟩,⟨⟨Z334,(R Z4227 u112 112),Z334,Z334⟩,⟨(R u7 Z1132 7),(R Z5166 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R Z5790 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2928 u128 128),Z7241,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R Z4520 u107 107),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨Z1358,(R Z5312 u127 127),Z1358,Z1358⟩,⟨Z2207,Z6886,Z2207,Z2207⟩,⟨Z3325,Z7403,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4920 u84 84) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R Z5467 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2420,Z6995,Z2420,Z2420⟩,⟨Z3572,(R Z7564 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),(R Z3915 u91 91),Z7767,(R u12 (R u4 Z158 4) 12)⟩,⟨(R u4 Z982 4),(R (R Z5087 u84 84) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1871,(R Z5706 u127 127),Z1871,Z1871⟩,⟨Z2692,Z7146,Z2692,Z2692⟩⟩,⟨⟨(R u71 Z370 71),(R Z4279 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),(R (R Z5191 u84 84) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2044,(R Z5814 u107 107),Z2044,Z2044⟩,⟨(R u121 Z2957 121),(R Z7263 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z605,(R Z4588 u127 127),Z605,Z605⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),Z5353,(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨(R u12 Z2255 12),Z6903,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3378,Z7461,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z749 71),(R Z4952 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,(R (R Z5488 u91 91) u112 112),Z1723,Z1723⟩,⟨(R u121 Z2535 121),(R Z7036 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,Z7594,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z269,(R Z4095 u112 112),(R Z7813 u116 116),Z269⟩,⟨(R u117 Z1064 117),(R Z5109 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1937,Z5740,Z1937,Z1937⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7179,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4328 u91 91),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u96 Z1222 96),(R Z5228 u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2086 57),(R Z5840 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3031 57),(R Z7288 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z649,Z4639,Z649,Z649⟩,⟨(R u126 Z1536 126),(R Z5384 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6926,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3451,Z7492,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z845 65),(R Z5012 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,(R Z5535 u112 112),Z1757,Z1757⟩,⟨Z2596,Z7058,Z2596,Z2596⟩,⟨Z3707,(R Z7628 u116 116),Z3707,Z3707⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31944 ok31944)
