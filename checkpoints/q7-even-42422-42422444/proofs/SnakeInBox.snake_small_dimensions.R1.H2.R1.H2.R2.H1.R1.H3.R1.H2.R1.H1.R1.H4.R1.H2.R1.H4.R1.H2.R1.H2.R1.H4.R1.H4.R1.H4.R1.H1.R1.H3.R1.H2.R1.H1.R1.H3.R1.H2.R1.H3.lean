import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s25728 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 704552) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 98963563397172) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 6051225687487578062860) (lf 44535388921925) (lf 44535388921925)) (lf 3244301)) (node (node (lf 614411) (lf 136352327729216) (lf 614411) (lf 614411)) (node (lf 12148170915) (lf 102262098280506) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 7969885237237047148570) (lf 66526426882133) (lf 66526426882133)) (lf 3457357)) (node (node (lf 14295474323) (lf 9150503880653881835548) (lf 14295474323) (lf 14295474323)) (node (lf 1414164371814629402) (lf 1117009263874195540) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 13208400238163494748198) (lf 6789194546121779052586) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 1138728)) (node (node (lf 8338730055520019054755) (lf 1026937269984591912) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840344261) (lf 7305631303900850290696) (lf 125907840344261) (lf 125907840344261)) (lf 811091) (lf 100064618741814))) (node (node (node (lf 1335431) (lf 126455380754476) (lf 1335431) (lf 1335431)) (node (lf 130304007577741) (lf 864791191529979958) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 7674593209172499939340) (lf 121509793800333) (lf 121509793800333)) (lf 3178785)) (node (node (lf 112711552966797) (lf 136353133035596) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622771) (lf 954868679890862144) (lf 12416622771) (lf 12416622771)) (node (lf 1810645) (lf 6494001601647080685604) (lf 1810645) (lf 1810645)) (lf 3359067)) (node (node (lf 12215050374) (lf 1035922479140667432) (lf 12215050374) (lf 12215050374)) (node (lf 12953575611) (lf 128650377510998) (lf 12953575611) (lf 12953575611)) (node (lf 15504023753) (lf 7674737344151785357360) (lf 15504023753) (lf 15504023753)) (lf 1138774)) (node (node (lf 810742502000967812) (lf 810742496698466348) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127007083520195) (lf 6789149491433807593480) (lf 127007083520195) (lf 127007083520195)) (lf 2007269) (lf 954873081494143048))) (node (node (node (lf 9463472261) (lf 136351522422836) (lf 9463472261) (lf 9463472261)) (node (lf 7449600047) (lf 1116992771199778870) (lf 7449600047) (lf 7449600047)) (node (lf 12396576851988690042896) (lf 6272586621870053474326) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3260721)) (node (node (lf 1140957193) (lf 15704342618) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841255) (lf 1116998268758130752) (lf 105015642841255) (lf 105015642841255)) (node (lf 1859683) (lf 7969786163542802956324) (lf 1859683) (lf 1859683)) (lf 3424615)) (node (node (lf 10805813389) (lf 864793387331960872) (lf 10805813389) (lf 10805813389)) (node (lf 106115624272048) (lf 1103490769484300296) (lf 106115624272048) (lf 106115624272048)) (node (lf 131407546245291) (lf 7969876249829001691198) (lf 131407546245291) (lf 131407546245291)) (lf 1116978478823964700)) (node (node (lf 1035923583015338118) (lf 8633995055385167888428) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852041) (lf 7674638242969750470664) (lf 48933703852041) (lf 48933703852041)) (lf 2039929) (lf 9329049686))) (node (node (node (lf 1237127) (lf 116560715481146) (lf 1237127) (lf 1237127)) (node (lf 62126769446953) (lf 8633977048683239768122) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 7969885235038023893014) (lf 1744981) (lf 1744981)) (lf 3506491)) (node (node (lf 14026940553) (lf 85769423487004) (lf 14026940553) (lf 14026940553)) (node (lf 66524816023605) (lf 9150611991234194735176) (lf 66524816023605) (lf 66524816023605)) (node (lf 195719848542244) (lf 7453277330577507614758) (lf 195719848542244) (lf 195719848542244)) (lf 3473779)) (node (node (lf 12953329809) (lf 105560632983592) (lf 12953329809) (lf 12953329809)) (node (lf 14161633475) (lf 7969624018563054534664) (lf 14161633475) (lf 14161633475)) (lf 1067481769849749676) (lf 94567060389932)) (node (node (lf 1400875) (lf 7084387492795500675124) (lf 1400875) (lf 1400875)) (node (lf 119311039013001) (lf 7674737322161552801800) (lf 119311039013001) (lf 119311039013001)) (lf 925761) (lf 105563585773596)))) (node (node (node (node (lf 155659) (lf 15704342568) (lf 155659) (lf 155659)) (node (lf 26941055082509) (lf 1053941276368257076) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495239061920104516) (lf 6789095450437302304780) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3211535)) (node (node (lf 1663115) (lf 13422510152) (lf 1663115) (lf 1663115)) (node (lf 12282388627) (lf 1026922977138868282) (lf 12282388627) (lf 12282388627)) (node (lf 1549287205854937160) (lf 6493992592248802672672) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3244369)) (node (node (lf 14295670941) (lf 9150539909450900865052) (lf 14295670941) (lf 14295670941)) (node (lf 105015911211163) (lf 1035944470044786772) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007335) (lf 7453313361573549899818) (lf 15504007335) (lf 15504007335)) (lf 12080734260)) (node (node (lf 55528357437477) (lf 7516897320) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172896167502018) (lf 6272631650169745866760) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2023669) (lf 1053944576715079738))) (node (node (node (lf 1597579) (lf 100067638165556) (lf 1597579) (lf 1597579)) (node (lf 1062946280693907596) (lf 900819987072614454) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707800064226900869260) (lf 7969759128750899150860) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3326241)) (node (node (lf 7527046286980976582794) (lf 126458065109076) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1499191) (lf 954868681635692608) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 7453232293481722200100) (lf 14832803997) (lf 14832803997)) (lf 3490139)) (node (node (lf 102814874558611) (lf 819754091852234792) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309487) (lf 1117019159478976602) (lf 105015911309487) (lf 105015911309487)) (node (lf 16644882660) (lf 7305793459875714990136) (lf 16644882660) (lf 16644882660)) (lf 15436144742)) (node (node (lf 8412526040113556504708) (lf 819749697698054188) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126457260597382) (lf 7674593206973476683784) (lf 126457260597382) (lf 126457260597382)) (lf 8121147495) (lf 1053952273028038728))) (node (node (node (lf 1155205) (lf 112162400469046) (lf 1155205) (lf 1155205)) (node (lf 16040468655) (lf 9150611981338590085174) (lf 16040468655) (lf 16040468655)) (node (lf 14027432081) (lf 6494001593950499291158) (lf 14027432081) (lf 14027432081)) (lf 3473717)) (node (node (lf 2214731785) (lf 15301738596) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925142) (lf 954873077937373256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504023779) (lf 7305793448880598712356) (lf 15504023779) (lf 15504023779)) (lf 3391851)) (node (node (lf 4228128799) (lf 102260353220648) (lf 4228128799) (lf 4228128799)) (node (lf 106115221553312) (lf 1103483074916057126) (lf 106115221553312) (lf 106115221553312)) (node (lf 129207851638955) (lf 7969885260326791331908) (lf 129207851638955) (lf 129207851638955)) (lf 100064618266664)) (node (node (lf 26940786663461) (lf 9150539918246993887276) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512069) (lf 7453313342881852227592) (lf 13490512069) (lf 13490512069)) (lf 16711884985) (lf 136348770959450))) (node (node (node (lf 9740061023700435124228) (lf 126456320278586) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 106114751766673) (lf 918836586081779770) (lf 106114751766673) (lf 106114751766673)) (node (lf 186922882998340) (lf 6493992588950267789338) (lf 186922882998340) (lf 186922882998340)) (lf 3178821)) (node (node (lf 7674638256168252833928) (lf 9150359765465805717532) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106115288719541) (lf 9150539935839179931724) (lf 106115288719541) (lf 106115288719541)) (node (lf 15906676963) (lf 7305739406784581795878) (lf 15906676963) (lf 15906676963)) (lf 3375481)) (node (node (lf 2885984291) (lf 109956934729768) (lf 2885984291) (lf 2885984291)) (node (lf 46734412161093) (lf 6789077433839769534472) (lf 46734412161093) (lf 46734412161093)) (lf 13503521126143666798638) (lf 819754097288069172)) (node (node (lf 102815948431523) (lf 7379562419573154644020) (lf 102815948431523) (lf 102815948431523)) (node (lf 1663051) (lf 7969903241739952013320) (lf 1663051) (lf 1663051)) (lf 3350935) (lf 125354795368476)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100067101294636) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351106279510409228) (lf 7822257256844736544822) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130306155323595) (lf 6125039685380314759180) (lf 130306155323595) (lf 130306155323595)) (lf 3326223)) (node (node (lf 81000833945388945089052676) (lf 13422690376) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 9150639005135377612858) (lf 1482805) (lf 1482805)) (node (lf 16711885013) (lf 7231952427191074488352) (lf 16711885013) (lf 16711885013)) (lf 3424597)) (node (node (lf 116560313417874) (lf 9150611967044938924060) (lf 116560313417874) (lf 116560313417874)) (node (lf 104466155389082) (lf 1117009263874408532) (lf 104466155389082) (lf 104466155389082)) (node (lf 16577781959) (lf 7674728333653995716650) (lf 16577781959) (lf 16577781959)) (lf 12886007872)) (node (node (lf 88253503491431971867082756) (lf 126451354222632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 7231862342004387381256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2023651) (lf 900825483422728203))) (node (node (node (lf 7158066364012550996100) (lf 112162266251316) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719403) (lf 918834387058524214) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 7453313345080875483148) (lf 5436465227) (lf 5436465227)) (lf 3309863)) (node (node (lf 81605370723245044590002182) (lf 737366) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 93696104703966975552176150) (lf 1116998268757917760) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810593) (lf 6789167521225479897124) (lf 1810593) (lf 1810593)) (lf 3375461)) (node (node (lf 102264984453258) (lf 918833285130780712) (lf 102264984453258) (lf 102264984453258)) (node (lf 864796144299327662) (lf 1053967664647323748) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 16644866248) (lf 7674737348549831868472) (lf 16644866248) (lf 16644866248)) (lf 1138800)) (node (node (lf 88858040197222780681601030) (lf 7822284272944942678060) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964805) (lf 6789167505832317108232) (lf 48933166964805) (lf 48933166964805)) (lf 7986798647) (lf 1117002667811340360))) (node (node (node (lf 1613957) (lf 125356540198966) (lf 1613957) (lf 1613957)) (node (lf 12819226791) (lf 9150639002936354357302) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 7305703369191469744150) (lf 5839167571) (lf 5839167571)) (lf 3408183)) (node (node (lf 5436088337) (lf 136354877866086) (lf 5436088337) (lf 5436088337)) (node (lf 1515577) (lf 1035937872303800392) (lf 1515577) (lf 1515577)) (node (lf 15772475619) (lf 7969903257133114802212) (lf 15772475619) (lf 15772475619)) (lf 3162479)) (node (node (lf 1318945) (lf 102262098051112) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 1103500669920936016) (lf 5033746499) (lf 5033746499)) (node (lf 1062978719843958954) (lf 8781623064364780814404) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 125353386082344)) (node (node (lf 26940786663433) (lf 1116987273641672748) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502125705) (lf 7231979435594699227144) (lf 119310502125705) (lf 119310502125705)) (lf 1941725) (lf 1117019160754192486))) (node (node (node (lf 79174032212100) (lf 112163071557696) (lf 79174032212100) (lf 79174032212100)) (node (lf 105564995960976) (lf 8412670162993851039802) (lf 105564995960976) (lf 105564995960976)) (node (lf 14564368581) (lf 7231871359099246788634) (lf 14564368581) (lf 14564368581)) (lf 3227975)) (node (node (lf 1466515) (lf 7822239228152575868956) (lf 1466515) (lf 1466515)) (node (lf 105565532897460) (lf 1117004865827717196) (lf 105565532897460) (lf 105565532897460)) (node (lf 15906676933) (lf 8781478932684030279718) (lf 15906676933) (lf 15906676933)) (lf 3473785)) (node (node (lf 11476967587) (lf 954875276826345512) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 7969669054559328321544) (lf 55531042086981) (lf 55531042086981)) (lf 16040911023) (lf 98963563118599)) (node (node (lf 129204361715875) (lf 8633941016587685855284) (lf 129204361715875) (lf 129204361715875)) (node (lf 99739700883462732043010058) (lf 5903633720499123699724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3178761) (lf 11543085096)))) (node (node (node (node (lf 1335429) (lf 112161729380396) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 9150422830154240180278) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 7453223273088327909388) (lf 112713566560397) (lf 112713566560397)) (lf 3293463)) (node (node (lf 112710479126669) (lf 125358016593996) (lf 112710479126669) (lf 112710479126669)) (node (lf 1387139475112869924) (lf 8633977051981774651456) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 190221619183690) (lf 7969876233336327274528) (lf 190221619183690) (lf 190221619183690)) (lf 3359063)) (node (node (lf 10256632915856606773254) (lf 864785690750451752) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356244535) (lf 136347495645270) (lf 35738356244535) (lf 35738356244535)) (node (lf 135805726941383) (lf 7969822198936891752496) (lf 135805726941383) (lf 135805726941383)) (lf 13691314252)) (node (node (lf 99517413499013) (lf 6715425585324827770924) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687899719) (lf 7969732104954111623176) (lf 56630687899719) (lf 56630687899719)) (lf 1859763) (lf 1053947874981527616))) (node (node (node (lf 4630585349) (lf 125356405981236) (lf 4630585349) (lf 4630585349)) (node (lf 3154468903) (lf 9150539923744552026166) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 7674728317161321299980) (lf 7449731147) (lf 7449731147)) (lf 3162411)) (node (node (lf 1433739) (lf 917590) (lf 1433739) (lf 1433739)) (node (lf 101717107957911) (lf 9150611986836148224064) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832836817) (lf 7010555471708161441828) (lf 14832836817) (lf 14832836817)) (lf 3506533)) (node (node (lf 156132798865420) (lf 954863182198259752) (lf 156132798865420) (lf 156132798865420)) (node (lf 106115691389105) (lf 9150639029324633423974) (lf 106115691389105) (lf 106115691389105)) (node (lf 1630363545429098538) (lf 7969930289725995352120) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 918820094950866972)) (node (node (lf 127005338427555) (lf 9150449846254446313516) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933166964745) (lf 6789194527430081380360) (lf 48933166964745) (lf 48933166964745)) (lf 16712130743) (lf 116557293158484))) (node (node (node (lf 188423) (lf 136351656640566) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 7822320309438543102010) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 7453367393773962166294) (lf 5839151123) (lf 5839151123)) (lf 3359035)) (node (node (lf 11879456909) (lf 774704900767809564) (lf 11879456909) (lf 11879456909)) (node (lf 35737953558569) (lf 1053952271081750600) (lf 35737953558569) (lf 35737953558569)) (node (lf 15772442787) (lf 7010528451209908797478) (lf 15772442787) (lf 15772442787)) (lf 3482023)) (node (node (lf 1297071879269629968) (lf 105558888153128) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 15235326147) (lf 7231754255613330292744) (lf 15235326147) (lf 15235326147)) (lf 15906726061) (lf 810742500255236140)) (node (node (lf 31338833158153) (lf 1116987273641852972) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564270277) (lf 7453367386077380771848) (lf 14564270277) (lf 14564270277)) (lf 1958079) (lf 136348770959472))) (node (node (node (lf 109960827576454) (lf 125357211287616) (lf 109960827576454) (lf 109960827576454)) (node (lf 3959857203) (lf 9150539925943575281722) (lf 3959857203) (lf 3959857203)) (node (lf 47834326425623) (lf 6789167515727921758234) (lf 47834326425623) (lf 47834326425623)) (lf 3162443)) (node (node (lf 14161207443) (lf 9150449837458353291292) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1053954470507790412) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 7674737338654227218470) (lf 1892455) (lf 1892455)) (lf 3416479)) (node (node (lf 12013854883) (lf 112157702848552) (lf 12013854883) (lf 12013854883)) (node (lf 125907571876035) (lf 6051252706886319079432) (lf 125907571876035) (lf 125907571876035)) (lf 1657386792661942320) (lf 1116991672695062580)) (node (node (lf 8633859947400709554314) (lf 900818889037381684) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128656552321162) (lf 7231799293808627335180) (lf 128656552321162) (lf 128656552321162)) (lf 3293449) (lf 12885426216))))) (node (node (node (node (node (lf 155653) (lf 737320) (lf 155653) (lf 155653)) (node (lf 26941055131685) (lf 1026919677798596660) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 6125012663782550487052) (lf 44535388921869) (lf 44535388921869)) (lf 3260685)) (node (node (lf 1155211) (lf 112163608428616) (lf 1155211) (lf 1155211)) (node (lf 12148170899) (lf 1116994970223067194) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882121) (lf 7674755346455666966554) (lf 66526426882121) (lf 66526426882121)) (lf 3490125)) (node (node (lf 14295670931) (lf 954848888681562140) (lf 14295670931) (lf 14295670931)) (node (lf 1414162721943142426) (lf 116555749474388) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13208400242012120989734) (lf 7010555475006696325162) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 11543830572)) (node (node (lf 1351717) (lf 1053958868151468072) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 7674566185375712411656) (lf 125908377215173) (lf 125908377215173)) (lf 811059) (lf 100064887177270))) (node (node (node (lf 1597575) (lf 128654404042796) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 9150449851752004452406) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 7969741114352389636108) (lf 130305886822541) (lf 130305886822541)) (lf 3211553)) (node (node (lf 6346382602072256233604) (lf 14227783764) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170917) (lf 954868680159297600) (lf 12148170917) (lf 12148170917)) (node (lf 1810637) (lf 6789149506826970382372) (lf 1810637) (lf 1810637)) (lf 3391835)) (node (node (lf 1269787) (lf 1053936877918584872) (lf 1269787) (lf 1269787)) (node (lf 106115691372719) (lf 136347495825494) (lf 106115691372719) (lf 106115691372719)) (node (lf 16711999689) (lf 7969885249331675054128) (lf 16711999689) (lf 16711999689)) (lf 1106010)) (node (node (lf 1026919682631049378) (lf 810742496966901804) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 109964519030918) (lf 7231871349203642138632) (lf 109964519030918) (lf 109964519030918)) (lf 2007253) (lf 109960223178824))) (node (node (node (lf 1122437) (lf 102266795671606) (lf 1122437) (lf 1122437)) (node (lf 11879702699) (lf 100063075057718) (lf 11879702699) (lf 11879702699)) (node (lf 101553901283135817486237712) (lf 6125057705276382412822) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3375413)) (node (node (lf 2214731789) (lf 917594) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841239) (lf 8633995070778330677320) (lf 105015642841239) (lf 105015642841239)) (node (lf 6913040483) (lf 7453313358275015016484) (lf 6913040483) (lf 6913040483)) (lf 3457383)) (node (node (lf 990879889489084556) (lf 900822184887795752) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115624272032) (lf 1103496267042521096) (lf 106115624272032) (lf 106115624272032)) (node (lf 131407411962059) (lf 7969885257028256448574) (lf 131407411962059) (lf 131407411962059)) (lf 94567060045864)) (node (node (lf 1035927981061849222) (lf 918828889500385324) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12101460473106039095364) (lf 7969786148149640167432) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1693419988264353848) (lf 125353386082394))) (node (node (node (lf 1368199) (lf 12482953274) (lf 1368199) (lf 1368199)) (node (lf 62125695639569) (lf 918836584605384762) (lf 62125695639569) (lf 62125695639569)) (node (lf 1531272257522516036) (lf 7674755344256643710998) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3522875)) (node (node (lf 11879587985) (lf 1116978477548240924) (lf 11879587985) (lf 11879587985)) (node (lf 66524279119913) (lf 1053952271484534856) (lf 66524279119913) (lf 66524279119913)) (node (lf 1603336999258325028) (lf 7969786164642314584102) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506547)) (node (node (lf 105563922071696) (lf 1116998268757737512) (lf 105563922071696) (lf 105563922071696)) (node (lf 15235375299) (lf 6051207670890045292552) (lf 15235375299) (lf 15235375299)) (lf 1957999) (lf 94567060602924)) (node (node (lf 58827831877675) (lf 7527109350565335220276) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027399305) (lf 7969885227341442498568) (lf 14027399305) (lf 14027399305)) (lf 3195139) (lf 109961632350236)))) (node (node (node (node (lf 548875) (lf 917544) (lf 548875) (lf 548875)) (node (lf 1351106279510458404) (lf 9150639001836842729524) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495237412451287052) (lf 7231817308207136849932) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3244303)) (node (node (lf 1155085) (lf 125357748158536) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 9150611983537613340730) (lf 12550824099) (lf 12550824099)) (node (lf 1549304248486510664) (lf 6494001599448057430048) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3342673)) (node (node (lf 14295670917) (lf 85767947468828) (lf 14295670917) (lf 14295670917)) (node (lf 102816351084699) (lf 9150621005030519259220) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577847527) (lf 7674674290458467172394) (lf 16577847527) (lf 16577847527)) (lf 12214919222)) (node (node (lf 55528894308389) (lf 7516930088) (lf 55528894308389) (lf 55528894308389)) (node (lf 7822338331541218279556) (lf 6493992579054663139336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2007267) (lf 102263910432826))) (node (node (node (lf 1335443) (lf 102266661453876) (lf 1335443) (lf 1335443)) (node (lf 1062944631225090188) (lf 900819988549009462) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132620) (lf 7010555458514021908492) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3195173)) (node (node (lf 7527046286980775231620) (lf 128657088397396) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339772698647) (lf 9150539929242110165056) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832738461) (lf 7969741127546529169444) (lf 14832738461) (lf 14832738461)) (lf 3539291)) (node (node (lf 85772310036618) (lf 837768490630152232) (lf 85772310036618) (lf 85772310036618)) (node (lf 12819325111) (lf 128650377511002) (lf 12819325111) (lf 12819325111)) (node (lf 15436906696) (lf 7453367412465659838520) (lf 15436906696) (lf 15436906696)) (lf 15436177510)) (node (node (lf 1026919682631049348) (lf 9150404810258172526636) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 126457193447558) (lf 7969741112153366380552) (lf 126457193447558) (lf 126457193447558)) (lf 8121147479) (lf 1053952273296474184))) (node (node (node (lf 11074117765) (lf 116560447045686) (lf 11074117765) (lf 11074117765)) (node (lf 11745452199) (lf 1035927977370370102) (lf 11745452199) (lf 11745452199)) (node (lf 14027399313) (lf 6789149499130388987926) (lf 14027399313) (lf 14027399313)) (lf 3506485)) (node (node (lf 3288473609) (lf 136354743648356) (lf 3288473609) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 954873079682203720) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772459235) (lf 7674728330355460833316) (lf 15772459235) (lf 15772459235)) (lf 3441003)) (node (node (lf 2080595991) (lf 102260621656104) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 1103490773510832196) (lf 1597507) (lf 1597507)) (node (lf 1071986469458690250) (lf 8781541999571487998020) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 102263909990440)) (node (node (lf 31338833174565) (lf 94564040491052) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 7674674271766769500168) (lf 110514274869385) (lf 110514274869385)) (lf 1121531563521802424) (lf 125353654616164))) (node (node (node (lf 9740205138888510980100) (lf 12483166266) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 864788446912544912) (lf 9150503897146556252218) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564368595) (lf 7969732114849716273178) (lf 14564368595) (lf 14564368595)) (lf 3195205)) (node (node (lf 1812127763) (lf 7084360458003596869660) (lf 1812127763) (lf 1812127763)) (node (lf 136901614297269) (lf 112157702930508) (lf 136901614297269) (lf 136901614297269)) (node (lf 15369789637) (lf 7453313359374526644262) (lf 15369789637) (lf 15369789637)) (lf 3408249)) (node (node (lf 3422871587) (lf 109957203165224) (lf 3422871587) (lf 3422871587)) (node (lf 55530505183301) (lf 7231799291609604079624) (lf 55530505183301) (lf 55530505183301)) (lf 16040943847) (lf 864790093561856052)) (node (node (lf 129204227498147) (lf 7822284277342989189172) (lf 129204227498147) (lf 129204227498147)) (node (lf 50033081294923) (lf 7969930263337716285448) (lf 50033081294923) (lf 50033081294923)) (lf 3482023) (lf 128653330300956)))) (node (node (node (node (lf 1106053) (lf 102266124582956) (lf 1106053) (lf 1106053)) (node (lf 97318390292645) (lf 837769592020877366) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 7969714092754625363980) (lf 114912724082829) (lf 114912724082829)) (lf 3162391)) (node (node (lf 81000834017446539126980612) (lf 136352864600136) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638579237) (lf 1116994970223247418) (lf 31339638579237) (lf 31339638579237)) (node (lf 136903762026697) (lf 7969822190140798730272) (lf 136903762026697) (lf 136903762026697)) (lf 3473749)) (node (node (lf 116560313335940) (lf 9150638988642703196188) (lf 116560313335940) (lf 116560313335940)) (node (lf 102816283967642) (lf 126450683035734) (lf 102816283967642) (lf 102816283967642)) (node (lf 15503777959) (lf 7969876238833885413418) (lf 15503777959) (lf 15503777959)) (lf 12886040640)) (node (node (lf 99517413499043) (lf 128650377510952) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172896167501956) (lf 7305649318299359805448) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 2023635) (lf 954868683179196480))) (node (node (node (lf 1089541) (lf 116560312827956) (lf 1089541) (lf 1089541)) (node (lf 3288719399) (lf 9150503894947532996662) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 7969822179145682452492) (lf 5436465223) (lf 5436465223)) (lf 3408169)) (node (node (lf 1187979) (lf 15301640278) (lf 1187979) (lf 1187979)) (node (lf 93696104730988573316399126) (lf 1053947873035239488) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777873) (lf 7010528450110397169700) (lf 1777873) (lf 1777873)) (lf 3391845)) (node (node (lf 1286173) (lf 98961818288168) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 9150639028225121796196) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 7969885253729721565240) (lf 1925227) (lf 1925227)) (lf 16644104312)) (node (node (lf 88859811084653856798556166) (lf 864785692495446060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 7231889363602151653384) (lf 40136939708425) (lf 40136939708425)) (lf 7986667575) (lf 112159514902604))) (node (node (node (lf 13221798021) (lf 126456051843126) (lf 13221798021) (lf 13221798021)) (node (lf 16040452263) (lf 1116992771199991862) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 7969786155846221561878) (lf 6107603027) (lf 6107603027)) (lf 3522871)) (node (node (lf 5436219409) (lf 15704391786) (lf 5436219409) (lf 5436219409)) (node (lf 35737953558581) (lf 1053952271081717832) (lf 35737953558581) (lf 35737953558581)) (node (lf 15504007363) (lf 7969930278730879074340) (lf 15504007363) (lf 15504007363)) (lf 3285391)) (node (node (lf 10625612834976808796176) (lf 1116994970222805032) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13356277955) (lf 6051162634893771505672) (lf 13356277955) (lf 13356277955)) (node (lf 1071985919098699946) (lf 7969903275824812474438) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 9060614184)) (node (node (lf 31338833174537) (lf 1026915280557473836) (lf 31338833174537) (lf 31338833174537)) (node (lf 119311039013061) (lf 7305766411889671651336) (lf 119311039013061) (lf 119311039013061)) (lf 16376496348) (lf 128651921064042))) (node (node (node (lf 900799099506311300) (lf 116561118134336) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105564995944592) (lf 8486457139288823463994) (lf 105564995944592) (lf 105564995944592)) (node (lf 14832804037) (lf 7453232287984164061210) (lf 14832804037) (lf 14832804037)) (lf 3260743)) (node (node (lf 1728659) (lf 819740899860201500) (lf 1728659) (lf 1728659)) (node (lf 1116998273120780468) (lf 1026932872743518284) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15906676901) (lf 7305793449980110340134) (lf 15906676901) (lf 15906676901)) (lf 3539321)) (node (node (lf 12013838499) (lf 112155958018088) (lf 12013838499) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 6051225685288554807304) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 131407344877742) (lf 98965107114036)) (node (node (lf 129205167055019) (lf 864790092018352180) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291179273090748661770) (lf 6051207673089068548108) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3211529) (lf 12080021544)))) (node (node (node (node (lf 1597573) (lf 116559775957036) (lf 1597573) (lf 1597573)) (node (lf 130303739125925) (lf 7379562420672666271798) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323589) (lf 7969732107153134878732) (lf 130306155323589) (lf 130306155323589)) (lf 3162395)) (node (node (lf 112711552868493) (lf 126457528238156) (lf 112711552868493) (lf 112711552868493)) (node (lf 169328347856932) (lf 900825486107148352) (lf 169328347856932) (lf 169328347856932)) (node (lf 190221619183642) (lf 7674737335355692335136) (lf 190221619183642) (lf 190221619183642)) (lf 3178841)) (node (node (lf 10256777031044682629126) (lf 918828887084204072) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576148527) (lf 125351842578518) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805726941351) (lf 7305793455477668479024) (lf 135805726941351) (lf 135805726941351)) (lf 14228185172)) (node (node (lf 125906229502117) (lf 6862999537914772619308) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 8781388844198808289288) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1728691) (lf 105562445316160))) (node (node (node (lf 2483134469) (lf 126455917625396) (lf 2483134469) (lf 2483134469)) (node (lf 4228243499) (lf 100061598629942) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 7969876222341210996748) (lf 7449731143) (lf 7449731143)) (lf 3440941)) (node (node (lf 1433735) (lf 16643981398) (lf 1433735) (lf 1433735)) (node (lf 105015777091751) (lf 9150620994035402981440) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832836769) (lf 7231916400593078714404) (lf 14832836769) (lf 14832836769)) (lf 3539301)) (node (node (lf 10805813403) (lf 1026920777309929512) (lf 10805813403) (lf 10805813403)) (node (lf 106115691389089) (lf 1117019159479058534) (lf 106115691389089) (lf 106115691389089)) (node (lf 1630363545428901930) (lf 8781587028970692018232) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 918820095219302428)) (node (node (lf 127005875298467) (lf 900814489246040108) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852101) (lf 7231916385199915925512) (lf 48933703852101) (lf 48933703852101)) (lf 2023655) (lf 116557561593940))) (node (node (node (lf 319495) (lf 105565599039546) (lf 319495) (lf 319495)) (node (lf 35737416605737) (lf 900822185827434554) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916739) (lf 7674728322658879438870) (lf 14295916739) (lf 14295916739)) (lf 3391803)) (node (node (lf 14026940557) (lf 810733698323644444) (lf 14026940557) (lf 14026940557)) (node (lf 66524816023607) (lf 109958679707720) (lf 66524816023607) (lf 66524816023607)) (node (lf 8634112179769926238370) (lf 6789194543922755797030) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359091)) (node (node (lf 106113677893777) (lf 105559156588584) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624729795) (lf 7305541231908302716936) (lf 13624729795) (lf 13624729795)) (lf 15906676941) (lf 864785695515344940)) (node (node (lf 31339370061833) (lf 7084369478396991160372) (lf 31339370061833) (lf 31339370061833)) (node (lf 119310502109321) (lf 7674728314962298044424) (lf 119310502109321) (lf 119310502109321)) (lf 16510730430) (lf 10469310492))) (node (node (node (lf 106507) (lf 126456722931776) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 102260621885498) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419557713788998) (lf 7305703371390492999706) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3244363)) (node (node (lf 12013756563) (lf 7822320292945868685340) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 9150639015030982262860) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029808136231) (lf 7969885243834116915238) (lf 61029808136231) (lf 61029808136231)) (lf 3383707)) (node (node (lf 15235080355) (lf 1117004865827602472) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 6125039683181291503624) (lf 117111747289283) (lf 117111747289283)) (lf 974947) (lf 1116991672963498036)) (node (node (lf 8633913991695816810634) (lf 918833287546896436) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1053954476615417994) (lf 7453160222693544607756) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 3326217) (lf 13422362664))))) (node (node (node (node (node (lf 286725) (lf 15301640232) (lf 286725) (lf 286725)) (node (lf 26941055131661) (lf 98963563429940) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 6272586616372495335436) (lf 42336231399437) (lf 42336231399437)) (lf 3326221)) (node (node (lf 1269899) (lf 116561655005256) (lf 1269899) (lf 1269899)) (node (lf 12550856883) (lf 8486529196882861523002) (lf 12550856883) (lf 12550856883)) (node (lf 66526426865737) (lf 7969903251635556663322) (lf 66526426865737) (lf 66526426865737)) (lf 3178833)) (node (node (lf 12147990661) (lf 954848888949997596) (lf 12147990661) (lf 12147990661)) (node (lf 105015911276715) (lf 1117009263874228308) (lf 105015911276715) (lf 105015911276715)) (node (lf 16040911075) (lf 7305703380186586021930) (lf 16040911075) (lf 16040911075)) (lf 11543863340)) (node (node (lf 55528357404707) (lf 116555749425192) (lf 55528357404707) (lf 55528357404707)) (node (lf 125907571875973) (lf 7969714090555602108424) (lf 125907571875973) (lf 125907571875973)) (lf 679987) (lf 1116992772206690358))) (node (node (node (lf 1204363) (lf 11543642156) (lf 1204363) (lf 1204363)) (node (lf 792728653582860428) (lf 7822320307239519846454) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898132676) (lf 6789167508031340363788) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3244321)) (node (node (lf 7526974222789667537028) (lf 14227816532) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416622757) (lf 8486457142587358347328) (lf 12416622757) (lf 12416622757)) (node (lf 1810589) (lf 7010510435711887654948) (lf 1810589) (lf 1810589)) (lf 3440987)) (node (node (lf 50031738724379) (lf 94565516541992) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575607) (lf 125351842578522) (lf 12953575607) (lf 12953575607)) (node (lf 16711983305) (lf 7969930285327948841008) (lf 16711983305) (lf 16711983305)) (lf 15301927012)) (node (node (lf 1026915284114751620) (lf 810742498443296812) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035937878814244998) (lf 7305658325498614562824) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2007221) (lf 109960491614280))) (node (node (node (lf 11074084997) (lf 105565330604086) (lf 11074084997) (lf 11074084997)) (node (lf 11879702695) (lf 1116992771199811638) (lf 11879702695) (lf 11879702695)) (node (lf 12396716465226540187664) (lf 6272631657866327261206) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3391797)) (node (node (lf 3288473613) (lf 16643981402) (lf 3288473613) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 918844282663174216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181475939) (lf 7969822192339821985828) (lf 7181475939) (lf 7181475939)) (lf 3539303)) (node (node (lf 2214846491) (lf 918836583665713192) (lf 2214846491) (lf 2214846491)) (node (lf 106115624206496) (lf 1103500665089097736) (lf 106115624206496) (lf 106115624206496)) (node (lf 131407411962027) (lf 7453376426261984362564) (lf 131407411962027) (lf 131407411962027)) (lf 94567328481320)) (node (node (lf 1035927981531652230) (lf 9150503889449974857772) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455614661) (lf 7231952413996934955016) (lf 114912455614661) (lf 114912455614661)) (lf 16712130777) (lf 9060614234))) (node (node (node (lf 1630343) (lf 12482986042) (lf 1630343) (lf 1630343)) (node (lf 91880723694654925561987088) (lf 8486421110491804434490) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 186922882998354) (lf 6125057707475405668378) (lf 186922882998354) (lf 186922882998354)) (lf 3350935)) (node (node (lf 14027071633) (lf 6641602571436743295004) (lf 14027071633) (lf 14027071633)) (node (lf 66524816023593) (lf 9150639012831959007304) (lf 66524816023593) (lf 66524816023593)) (node (lf 1603336999258325028) (lf 7010591501604692099110) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539315)) (node (node (lf 1335331) (lf 918844280247222312) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 6124994647185017716744) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 62129856929895) (lf 94567329038380)) (node (node (lf 90068884478223274941366282) (lf 837768492777685044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564270217) (lf 8781541966586139164680) (lf 14564270217) (lf 14564270217)) (lf 3227907) (lf 112160655638556)))) (node (node (node (node (lf 286739) (lf 16643981352) (lf 286739) (lf 286739)) (node (lf 1351106279510458380) (lf 1116991671688364084) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1495239061920055308) (lf 7453178237092054122508) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3260687)) (node (node (lf 42334217805837) (lf 126457259802696) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824083) (lf 8634112156672061128762) (lf 12550824083) (lf 12550824083)) (node (lf 1549304248486494280) (lf 6789149504627947126816) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3375445)) (node (node (lf 98966516678788) (lf 85769423863836) (lf 98966516678788) (lf 98966516678788)) (node (lf 104466155454634) (lf 1053958868554301524) (lf 104466155454634) (lf 104466155454634)) (node (lf 16040911047) (lf 7969822195638356869162) (lf 16040911047) (lf 16040911047)) (lf 12214951990)) (node (node (lf 55528894341157) (lf 136347495645224) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 6789140484234552836104) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2007251) (lf 1116994971498381370))) (node (node (node (lf 1597587) (lf 105565196386356) (lf 1597587) (lf 1597587)) (node (lf 1062946280693858444) (lf 7822338321638029361206) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854107422429315212) (lf 7969786150348663422988) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3162407)) (node (node (lf 385041) (lf 14227996756) (lf 385041) (lf 385041)) (node (lf 34638307581975) (lf 105559156768832) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810649) (lf 8781397866791225835556) (lf 1810649) (lf 1810649)) (lf 3318163)) (node (node (lf 102265051635850) (lf 864790088797028392) (lf 102265051635850) (lf 102265051635850)) (node (lf 12819325103) (lf 1117021358502264922) (lf 12819325103) (lf 12819325103)) (node (lf 136354878750920) (lf 7674728341350577111096) (lf 136354878750920) (lf 136354878750920)) (lf 15704580202)) (node (node (lf 1368103) (lf 837764096207568940) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 8781397851398063046664) (lf 1646665) (lf 1646665)) (lf 8121147447) (lf 109960223391816))) (node (node (node (lf 13221601413) (lf 12214517814) (lf 13221601413) (lf 13221601413)) (node (lf 12819226795) (lf 9150620988537844842550) (lf 12819226795) (lf 12819226795)) (node (lf 114912656949392) (lf 6494019608349008805910) (lf 114912656949392) (lf 114912656949392)) (lf 3522869)) (node (node (lf 5435957257) (lf 128658296356966) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651826838) (lf 9150539933640156676168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789635) (lf 7674737337554715590692) (lf 15369789635) (lf 15369789635)) (lf 3457387)) (node (node (lf 4228112411) (lf 1026922976333217832) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 1103500669115629636) (lf 4765294659) (lf 4765294659)) (node (lf 1071986469458690218) (lf 7969903274725300846660) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 112159514787880)) (node (node (lf 22542605918217) (lf 94565516886060) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399367) (lf 7969822176946659196936) (lf 14027399367) (lf 14027399367)) (lf 2007277) (lf 1117018061242564708))) (node (node (node (lf 79791760605864921497911300) (lf 136351925076026) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105564995961004) (lf 954865381355978810) (lf 105564995961004) (lf 105564995961004)) (node (lf 14832804051) (lf 6272640667264605274138) (lf 14832804051) (lf 14832804051)) (lf 3227973)) (node (node (lf 1237139) (lf 8412526031313100505116) (lf 1237139) (lf 1237139)) (node (lf 136902151184567) (lf 1117004865827684428) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789605) (lf 7674674288259443916838) (lf 15369789605) (lf 15369789605)) (lf 3424633)) (node (node (lf 6644097059) (lf 1026930672914726952) (lf 6644097059) (lf 6644097059)) (node (lf 42336097181701) (lf 7305586267904576503816) (lf 42336097181701) (lf 42336097181701)) (lf 131407411994799) (lf 900818890580885556)) (node (node (lf 129205167038635) (lf 864790090541957172) (lf 129205167038635) (lf 129205167038635)) (node (lf 50032947060803) (lf 8781623031379431981064) (lf 50032947060803) (lf 50032947060803)) (lf 3547567) (lf 10469900316)))) (node (node (node (node (lf 1138821) (lf 105564659515436) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 8486340043499488362550) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849541) (lf 7010501415318493364236) (lf 121509793849541) (lf 121509793849541)) (lf 3227927)) (node (node (lf 95117487743109) (lf 116561923440716) (lf 95117487743109) (lf 95117487743109)) (node (lf 1387139475112869924) (lf 7822320312737077985344) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16711885001) (lf 7305793446681575456800) (lf 16711885001) (lf 16711885001)) (lf 3490133)) (node (node (lf 954862087519223940) (lf 1116978477548830748) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 855786745484361882) (lf 128649974726742) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 131407143526599) (lf 7231952435987167510576) (lf 131407143526599) (lf 131407143526599)) (lf 13422878792)) (node (node (lf 125905692565667) (lf 1117021358502264872) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 7453223270889304653832) (lf 1630279) (lf 1630279)) (lf 2023603) (lf 105562176667712))) (node (node (node (lf 872488965) (lf 12080300084) (lf 872488965) (lf 872488965)) (node (lf 4228259887) (lf 8412670160794827784246) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 7969849200743446724620) (lf 7449747535) (lf 7449747535)) (lf 3457321)) (node (node (lf 1187975) (lf 15435874390) (lf 1187975) (lf 1187975)) (node (lf 105015777091763) (lf 1116998268757950528) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777825) (lf 7969759141945038684196) (lf 1777825) (lf 1777825)) (lf 3424613)) (node (node (lf 18143888236557) (lf 98962086723624) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 1117018059967430756) (lf 35738356162593) (lf 35738356162593)) (node (lf 61030076604459) (lf 7674755362948341383224) (lf 61030076604459) (lf 61030076604459)) (lf 16644137080)) (node (node (lf 88859811120685952352403462) (lf 8633941012189639344172) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 7674611221371986198536) (lf 48933703852103) (lf 48933703852103)) (lf 2040055) (lf 112159515082828))) (node (node (node (lf 1105927) (lf 128655075131446) (lf 1105927) (lf 1105927)) (node (lf 16040583343) (lf 7822284280641524072506) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 7969822184643240591382) (lf 6107619411) (lf 6107619411)) (lf 3178809)) (node (node (lf 9731940489) (lf 136355146301546) (lf 9731940489) (lf 9731940489)) (node (lf 31339772813353) (lf 109958679674952) (lf 31339772813353) (lf 31339772813353)) (node (lf 15504007331) (lf 8781623046772594769956) (lf 15504007331) (lf 15504007331)) (lf 3441009)) (node (node (lf 1297054836638056464) (lf 900825483422728232) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 13624713411) (lf 6272523563778688778248) (lf 13624713411) (lf 13624713411)) (node (lf 15906726117) (lf 7969930297422576746566) (lf 15906726117) (lf 15906726117)) (lf 9329049640)) (node (node (lf 31339370061861) (lf 1053936878321745964) (lf 31339370061861) (lf 31339370061861)) (node (lf 14027399365) (lf 7969849198544423469064) (lf 14027399365) (lf 14027399365)) (lf 2023663) (lf 128652189499498))) (node (node (node (lf 900799099506311300) (lf 12885606464) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466419) (lf 8634031091878768312378) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 7969741122048971030554) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3342663)) (node (node (lf 10403111059) (lf 9150404801462079504412) (lf 10403111059) (lf 10403111059)) (node (lf 136351858475188) (lf 9150611993433217990732) (lf 136351858475188) (lf 136351858475188)) (node (lf 15369543845) (lf 7674728331454972461094) (lf 15369543845) (lf 15369543845)) (lf 3187075)) (node (node (lf 15235063971) (lf 1026932871938015272) (lf 15235063971) (lf 15235063971)) (node (lf 97926681079912863791333380) (lf 6125012661583527231496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7584211025) (lf 98963563118603)) (node (node (lf 129205167022243) (lf 9150449850652492824628) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206375243971) (lf 6272568601973985820684) (lf 129206375243971) (lf 129206375243971)) (lf 3227913) (lf 12214255656)))) (node (node (node (node (lf 1138823) (lf 11543429164) (lf 1138823) (lf 1138823)) (node (lf 97318390243469) (lf 7822284278442500816950) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 6789149493632830849036) (lf 114912724033677) (lf 114912724033677)) (lf 3244315)) (node (node (lf 95118293049477) (lf 128656551526476) (lf 95118293049477) (lf 95118293049477)) (node (lf 169328549208100) (lf 918839884616663104) (lf 169328549208100) (lf 169328549208100)) (node (lf 190221619118106) (lf 7969885240535582031904) (lf 190221619118106) (lf 190221619118106)) (lf 3227993)) (node (node (lf 100065692762246) (lf 954857684640038952) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115691405495) (lf 126451354222678) (lf 106115691405495) (lf 106115691405495)) (node (lf 9076870067985174806694) (lf 7674728336952530599984) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 14228217940)) (node (node (lf 125905692565637) (lf 7084360466799689891884) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 6272640657369000624136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1108019663920054450) (lf 1116998269764829248))) (node (node (node (lf 4630618117) (lf 128654940913716) (lf 4630618117) (lf 4630618117)) (node (lf 4228243495) (lf 1035927976699150390) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 7969885229540465754124) (lf 1712209) (lf 1712209)) (lf 3457325)) (node (node (lf 95667176423558) (lf 15301640282) (lf 95667176423558) (lf 95667176423558)) (node (lf 105015777091735) (lf 1053947873438023744) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564335777) (lf 7305703376888051138596) (lf 14564335777) (lf 14564335777)) (lf 3359079)) (node (node (lf 10537361549) (lf 100063074762792) (lf 10537361549) (lf 10537361549)) (node (lf 106115691323553) (lf 1117021358502314090) (lf 106115691323553) (lf 106115691323553)) (node (lf 1630361895557480490) (lf 8781623057767711047736) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 85771235835932)) (node (node (lf 127005875364007) (lf 900814489514475564) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 7305703361494888349704) (lf 44535120437257) (lf 44535120437257)) (lf 2023607) (lf 1117009265149542484))) (node (node (node (lf 581639) (lf 109963645616186) (lf 581639) (lf 581639)) (node (lf 62125695672361) (lf 900822186095870010) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916691) (lf 7969876227838769135638) (lf 14295916691) (lf 14295916691)) (lf 3440955)) (node (node (lf 10805715081) (lf 864776894657396764) (lf 10805715081) (lf 10805715081)) (node (lf 66524279136297) (lf 1117002666804461640) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876069) (lf 7231916401692590342182) (lf 1876069) (lf 1876069)) (lf 3391859)) (node (node (lf 10805813393) (lf 1026926274868150312) (lf 10805813393) (lf 10805813393)) (node (lf 14161600707) (lf 7453115184498247565320) (lf 14161600707) (lf 14161600707)) (lf 15906676909) (lf 864785695783780396)) (node (node (lf 10920724719606218145828) (lf 819754093999734836) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 13490495625) (lf 7969876220142187741192) (lf 13490495625) (lf 13490495625)) (lf 991345) (lf 98966515908636))) (node (node (node (lf 221195) (lf 128655746220096) (lf 221195) (lf 221195)) (node (lf 12282405043) (lf 1026922976333447226) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 7231952423892539605018) (lf 1777753) (lf 1777753)) (lf 3375437)) (node (node (lf 14161240211) (lf 900805694897848348) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 1117004865827897420) (lf 32439015923739) (lf 32439015923739)) (node (lf 13208400242012121219142) (lf 8781541983078813581350) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 1105931)) (node (node (lf 12013887651) (lf 116554004594728) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 6493974564656153624584) (lf 125908377182403) (lf 125908377182403)) (lf 974931) (lf 864791193073483830)) (node (node (lf 8633913990596238000266) (lf 9150503893848021368884) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128656485138570) (lf 7674521151578461880332) (lf 128656485138570) (lf 128656485138570)) (lf 3178765) (lf 13690830888))))) (node (node (node (node (node (lf 548869) (lf 15435874344) (lf 548869) (lf 548869)) (node (lf 24741897609229) (lf 1026919678603984948) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 6493947545257412608012) (lf 44535388872717) (lf 44535388872717)) (lf 3162383)) (node (node (lf 1400971) (lf 13422477384) (lf 1400971) (lf 1400971)) (node (lf 12282388643) (lf 8634103149472806371386) (lf 12282388643) (lf 12282388643)) (node (lf 12691900403601495457864) (lf 6125057710773940551712) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3211601)) (node (node (lf 14295474309) (lf 954848890426392604) (lf 14295474309) (lf 14295474309)) (node (lf 105015911276699) (lf 1026937270790029396) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007367) (lf 7969786166841337839658) (lf 15504007367) (lf 15504007367)) (lf 12080701492)) (node (node (lf 29140078370853) (lf 6040502312) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377247941) (lf 6125057697579801018376) (lf 125908377247941) (lf 125908377247941)) (lf 1666396739890462770) (lf 1116992772475125814))) (node (node (node (lf 1335435) (lf 136350985551916) (lf 1335435) (lf 1335435)) (node (lf 1062946280693907620) (lf 900819986804178998) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8117504253868195217548) (lf 7453250294686092181516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3277089)) (node (node (lf 7527046280383705464964) (lf 125358553464916) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1098979476296319140) (lf 8634031095177303195712) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832804045) (lf 7305658340891777351716) (lf 14832804045) (lf 14832804045)) (lf 3473755)) (node (node (lf 85231410240267290920763402) (lf 1116987273641295912) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575599) (lf 1117018059967332442) (lf 12953575599) (lf 12953575599)) (node (lf 136354878750920) (lf 7969849224932702535736) (lf 136354878750920) (lf 136354878750920)) (lf 15301959780)) (node (node (lf 1026919682161262724) (lf 819749696221659180) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035937878814244998) (lf 7453232278088559411208) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2023543) (lf 109960223211592))) (node (node (node (lf 13221568645) (lf 109963377180726) (lf 13221568645) (lf 13221568645)) (node (lf 12819243183) (lf 1026920778115612726) (lf 12819243183) (lf 12819243183)) (node (lf 14027432137) (lf 6493992586751244533782) (lf 14027432137) (lf 14027432137)) (lf 3424565)) (node (node (lf 5435957261) (lf 128658162139236) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 9150503904843137646664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181492323) (lf 8781478931584518651940) (lf 7181492323) (lf 7181492323)) (lf 3359083)) (node (node (lf 2214846487) (lf 954865381221548072) (lf 2214846487) (lf 2214846487)) (node (lf 869299194036617376) (lf 1103489671851704356) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407411765419) (lf 7674737355146901635140) (lf 131407411765419) (lf 131407411765419)) (lf 98965106622504)) (node (node (lf 8486322024707295297670) (lf 954857686519414828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125765) (lf 7305739390291907379208) (lf 119310502125765) (lf 119310502125765)) (lf 16712130745) (lf 9329049690))) (node (node (node (lf 1122313) (lf 125356808634426) (lf 1122313) (lf 1122313)) (node (lf 106114751783085) (lf 8633995063081749282874) (lf 106114751783085) (lf 106114751783085)) (node (lf 186922681647172) (lf 6272631660065350516762) (lf 186922681647172) (lf 186922681647172)) (lf 3547567)) (node (node (lf 14027202705) (lf 8412490002516081475612) (lf 14027202705) (lf 14027202705)) (node (lf 11511308769138242388008) (lf 954875278705459276) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 195719848296484) (lf 7231952430489609371686) (lf 195719848296484) (lf 195719848296484)) (lf 3252619)) (node (node (lf 2617548835) (lf 954873077803057192) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 6493929528659879837704) (lf 1613893) (lf 1613893)) (lf 62129856897103) (lf 1116987274916986924)) (node (node (lf 102816082665643) (lf 837768494254080052) (lf 102816082665643) (lf 102816082665643)) (node (lf 7969930299079227113608) (lf 7674755336560062316552) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3318163) (lf 116558702215196)))) (node (node (node (node (lf 548883) (lf 98967589650476) (lf 548883) (lf 548883)) (node (lf 1351104630041640972) (lf 7527109351664846848054) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724082885) (lf 6051252709085342334988) (lf 114912724082885) (lf 114912724082885)) (lf 3293455)) (node (node (lf 80999653353768227677749252) (lf 128656283091016) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6863008549520194945170) (lf 1053944574903140410) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14564368585) (lf 7674593220167616217120) (lf 14564368585) (lf 14564368585)) (lf 3391829)) (node (node (lf 116558702723204) (lf 1026906484464451612) (lf 116558702723204) (lf 116558702723204)) (node (lf 104466155454618) (lf 9150639019429028773972) (lf 104466155454618) (lf 104466155454618)) (node (lf 16040911015) (lf 7305793452179133595690) (lf 16040911015) (lf 16040911015)) (lf 12483387450)) (node (node (lf 55528357404677) (lf 125351842578472) (lf 55528357404677) (lf 55528357404677)) (node (lf 8412670170696942895236) (lf 7010501413119470108680) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2007219) (lf 900825487650652224))) (node (node (node (lf 1597603) (lf 109963242962996) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 8412634131997808754742) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 7231952416195958210572) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3211559)) (node (node (lf 647199) (lf 136353669906516) (lf 647199) (lf 647199)) (node (lf 93696104730989123407855654) (lf 105560633163840) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810641) (lf 6494019616045590200356) (lf 1810641) (lf 1810641)) (lf 3514795)) (node (node (lf 837755303000948874) (lf 900818886352863272) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12819292335) (lf 136347495825498) (lf 12819292335) (lf 12819292335)) (node (lf 16644882632) (lf 7969876246530466807864) (lf 16644882632) (lf 16644882632)) (lf 1106032)) (node (node (lf 56628540153895) (lf 7379562415175108132908) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453701) (lf 6494019600652427411464) (lf 44535120453701) (lf 44535120453701)) (lf 7986798679) (lf 109960491827272))) (node (node (node (lf 1351813) (lf 12214550582) (lf 1351813) (lf 1351813)) (node (lf 16040452267) (lf 1053942375879884854) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 7231916392896497319958) (lf 1728595) (lf 1728595)) (lf 3359031)) (node (node (lf 3288604689) (lf 15435956326) (lf 3288604689) (lf 3288604689)) (node (lf 9076653868811560468630) (lf 1026930672914841672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789603) (lf 7969885242734605287460) (lf 15369789603) (lf 15369789603)) (lf 3506539)) (node (node (lf 4228112407) (lf 1035930175722176552) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 1103500669249847366) (lf 5033730115) (lf 5033730115)) (node (lf 1071986469458493610) (lf 7969930296323065118788) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 9328869416)) (node (node (lf 31339370061863) (lf 94565516918828) (lf 31339370061863) (lf 31339370061863)) (node (lf 14564270279) (lf 8781478916191355863048) (lf 14564270279) (lf 14564270279)) (lf 2007261) (lf 126453166243942))) (node (node (node (lf 9740205152083120300038) (lf 109964048269376) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 97318457409680) (lf 954865381624414266) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916741) (lf 6789149501329412243482) (lf 14295916741) (lf 14295916741)) (lf 3162439)) (node (node (lf 1269907) (lf 810733702350274588) (lf 1269907) (lf 1269907)) (node (lf 136902151184565) (lf 112157702963276) (lf 136902151184565) (lf 136902151184565)) (node (lf 130307497681061) (lf 7969822193439333613606) (lf 130307497681061) (lf 130307497681061)) (lf 3449251)) (node (node (lf 11208532131) (lf 1053952271081603112) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 7674521149379438624776) (lf 55531042054213) (lf 55531042054213)) (lf 16040943791) (lf 1053941278180196404)) (node (node (lf 102816082649251) (lf 8486367063997741006900) (lf 102816082649251) (lf 102816082649251)) (node (lf 58829979623499) (lf 5682272791614206427148) (lf 58829979623499) (lf 58829979623499)) (lf 3383707) (lf 136349911810076)))) (node (node (node (node (lf 1204357) (lf 109962706092076) (lf 1204357) (lf 1204357)) (node (lf 130304007577771) (lf 837769593765707830) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871749) (lf 7231862344203410636812) (lf 130305886871749) (lf 130305886871749)) (lf 3277079)) (node (node (lf 95118293082253) (lf 13690912844) (lf 95118293082253) (lf 95118293082253)) (node (lf 169328549208114) (lf 900825484362317888) (lf 169328549208114) (lf 169328549208114)) (node (lf 136354006204616) (lf 7674728328156437577760) (lf 136354006204616) (lf 136354006204616)) (lf 3539285)) (node (node (lf 116560313417860) (lf 819749693805658152) (lf 116560313417860) (lf 116560313417860)) (node (lf 1564735) (lf 7516930134) (lf 1564735) (lf 1564735)) (node (lf 131407143526567) (lf 7305739412282139934768) (lf 131407143526567) (lf 131407143526567)) (lf 13422911560)) (node (node (lf 125906229436579) (lf 136347495825448) (lf 125906229436579) (lf 125906229436579)) (node (lf 47834058006599) (lf 7674584199774221926408) (lf 47834058006599) (lf 47834058006599)) (lf 1859795) (lf 105562176700480))) (node (node (node (lf 2483101701) (lf 12080332852) (lf 2483101701) (lf 2483101701)) (node (lf 7449485359) (lf 954863184077553718) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 7305793435686459179020) (lf 5302214727) (lf 5302214727)) (lf 3522857)) (node (node (lf 1433745) (lf 15704342614) (lf 1433745) (lf 1433745)) (node (lf 101717107957927) (lf 1026926275673751616) (lf 101717107957927) (lf 101717107957927)) (node (lf 1712289) (lf 6789194542823244169252) (lf 1712289) (lf 1712289)) (lf 3457381)) (node (node (lf 1279039888305635340) (lf 98963563118632) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35737953509409) (lf 1053968764158951526) (lf 35737953509409) (lf 35737953509409)) (node (lf 1630363545429098570) (lf 7969903268128231079992) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 85771235426332)) (node (node (lf 100617059360931) (lf 864785693971841068) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535120453641) (lf 7969759126551875895304) (lf 44535120453641) (lf 44535120453641)) (lf 16712130791) (lf 1117004867103031372))) (node (node (node (lf 73735) (lf 12214730806) (lf 73735) (lf 73735)) (node (lf 8781505959783715651750) (lf 9150449853951027707962) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839151171) (lf 7305793441184017317910) (lf 5839151171) (lf 5839151171)) (lf 3277113)) (node (node (lf 10805715085) (lf 16643981424) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136309) (lf 1117002666804428872) (lf 66524279136309) (lf 66524279136309)) (node (lf 15772442819) (lf 6789167522324991524902) (lf 15772442819) (lf 15772442819)) (lf 3457393)) (node (node (lf 10625612834976808796176) (lf 954868679756480552) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161584323) (lf 6493884492663606050824) (lf 14161584323) (lf 14161584323)) (node (lf 15906726093) (lf 8781623065464292442182) (lf 15906726093) (lf 15906726093)) (lf 136348770959400)) (node (node (lf 26940786647049) (lf 9150638997438796218412) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455598217) (lf 7305793433487435923464) (lf 114912455598217) (lf 114912455598217)) (lf 2023615) (lf 1117021359777448042))) (node (node (node (lf 109960357789828) (lf 12885639232) (lf 109960357789828) (lf 109960357789828)) (node (lf 3691421747) (lf 954865383100809274) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 6494019610548032061466) (lf 48934106488855) (lf 48934106488855)) (lf 3408201)) (node (node (lf 12013723795) (lf 9150422815860589019164) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 1035940071998275660) (lf 136352328261814) (lf 136352328261814)) (node (lf 9003074083391570215076) (lf 7969876236634862157862) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3219847)) (node (node (lf 11476983971) (lf 1035940071326973992) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853827) (lf 7674539163777948139528) (lf 117111478853827) (lf 117111478853827)) (lf 62129856716849) (lf 98965375549492)) (node (node (lf 6862972516324592599178) (lf 900818887292551220) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112163810721930) (lf 6493929530858903093260) (lf 112163810721930) (lf 112163810721930)) (lf 3260681) (lf 12482723880)))) (node (node (node (node (lf 1204359) (lf 125355869110316) (lf 1204359) (lf 1204359)) (node (lf 130304007577765) (lf 864791190053584950) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 7231871351402665394188) (lf 130306155323533) (lf 130306155323533)) (lf 3440925)) (node (node (lf 112711552835717) (lf 13691125836) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973740197) (lf 9150503900445091135552) (lf 101716973740197) (lf 101716973740197)) (node (lf 1558295504352788506) (lf 6272640672762163413028) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277145)) (node (node (lf 10134634630) (lf 94564040146984) (lf 10134634630) (lf 10134634630)) (node (lf 106115691405487) (lf 1117019159478976598) (lf 106115691405487) (lf 106115691405487)) (node (lf 16711999717) (lf 7969876242132420296752) (lf 16711999717) (lf 16711999717)) (lf 1106006)) (node (node (lf 125906229436549) (lf 7527082324569524437036) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821732469624815622) (lf 6494001586253917896712) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2040053) (lf 1116998270033264704))) (node (node (node (lf 4630814725) (lf 12080513076) (lf 4630814725) (lf 4630814725)) (node (lf 7449468967) (lf 100063075024950) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 7969930265536739541004) (lf 62127843418185) (lf 62127843418185)) (lf 3522861)) (node (node (lf 1187857) (lf 15435874394) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 9150639008433912496192) (lf 101717107859607) (lf 101717107859607)) (node (lf 120960776274080) (lf 7453277329477995986980) (lf 120960776274080) (lf 120960776274080)) (lf 3408231)) (node (node (lf 14832345243) (lf 1116992771199516712) (lf 14832345243) (lf 14832345243)) (node (lf 106115288670369) (lf 1103489669972656136) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407546245323) (lf 7305793463174249873470) (lf 131407546245323) (lf 131407546245323)) (lf 85771236016156)) (node (node (lf 819750800901554310) (lf 900814490990870572) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166948361) (lf 7453277314084833198088) (lf 48933166948361) (lf 48933166948361)) (lf 16577781943) (lf 9060614230))) (node (node (node (lf 1122439) (lf 112162668904506) (lf 1122439) (lf 1122439)) (node (lf 62126769446957) (lf 8412616119798322495546) (lf 62126769446957) (lf 62126769446957)) (node (lf 116562394103954) (lf 7674737329858134196246) (lf 116562394103954) (lf 116562394103954)) (lf 3473723)) (node (node (lf 11879456905) (lf 1026906483658653724) (lf 11879456905) (lf 11879456905)) (node (lf 35737953542185) (lf 1026930673720262728) (lf 35737953542185) (lf 35737953542185)) (node (lf 195719848542276) (lf 7305703377987562766374) (lf 195719848542276) (lf 195719848542276)) (lf 3424627)) (node (node (lf 12953329821) (lf 1053947873035026472) (lf 12953329821) (lf 12953329821)) (node (lf 15235342531) (lf 7674476113383164837896) (lf 15235342531) (lf 15235342531)) (lf 15906480301) (lf 900814492534374444)) (node (node (lf 10920724719606218129416) (lf 819754095744565300) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14564335817) (lf 8781532959386884407304) (lf 14564335817) (lf 14564335817)) (lf 991297) (lf 100066027552796))) (node (node (node (lf 352267) (lf 12885819456) (lf 352267) (lf 352267)) (node (lf 12550840499) (lf 1053944574500323386) (lf 12550840499) (lf 12550840499)) (node (lf 48934106603593) (lf 7969822186842263846938) (lf 48934106603593) (lf 48934106603593)) (lf 3440973)) (node (node (lf 12147990675) (lf 918820093407363100) (lf 12147990675) (lf 12147990675)) (node (lf 1414164371814629418) (lf 116555749441620) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 13208400242012121219110) (lf 7969930279830390702118) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 1105960)) (node (node (lf 15235113123) (lf 116554273030184) (lf 15235113123) (lf 15235113123)) (node (lf 117111747322053) (lf 7231844327605877866504) (lf 117111747322053) (lf 117111747322053)) (lf 974899) (lf 900819990092513334)) (node (node (lf 8633913991695749628042) (lf 954862084565925940) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1679437) (lf 7969669056758351577100) (lf 1679437) (lf 1679437)) (lf 3195149) (lf 14227767336))))))
set_option maxRecDepth 524288 in
private def p25728 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ec04743f381020fca1cdc05d073506d602d81b48367016c0d9411b80b2046a1f8c08107e1024603d809080e3018403846c18dde1b7a35ac6ef0d811abe37786b480231b9c008469d8dce1a72303c6f50c0d19e637a86d08ccf1bd433c46638cce198a326c6670c9918fe333863e8c6f199c31b46a98d5e1aa234ac6af0d291a0e35786828d8f1b6436646c38db21b0a340c6d90d011ade36c86b68bcb1bec2f246bd8df61b1a345c6fb0d791996332868a8d3f1b4c34f46578da6195a313c6d30c4d19ae37b866a8c571bdc31545878dca161a370c6e30b0d1b6e37085868bcb1b6c2c340118bca00426f6c0eb00b237b270ac0631c2936b60438dac9b4f021c6d34da9810e36a2055c0830155029e04180a6837f018c0df43fb81120fea0e3c063038d070e03181c28383018c0e041c580c607120ffc08703fd07de04381f683f3021c0fc4d67810e359a0fec08703f90486030812080f3017c03c40a581060292051c083014502a604180a889ef168427b44758b4611d203ac05f00e90a9e2d282a68b97167c2e540fd810a03f2095c085025504be042812e874f01941d343a980ca0ea26c8c5a51b2139161ad83a29aff03846bf4e3b828238ea721c4d7006139062ab85d29c7f083c71ec6490c7b1b6431e4e3b81ae020c0528d65014538e62af822684cb08d4067833504c938de2af8424875701941d54e3581ca113230dc6f50c3538ce03d80c5041200ec0474e3182de387612980631c3938be071824504dd38b601783909c5705bc0d24d69810e35a2306c05f00e102c630680b09bd3010402f8de89c5301146c3411980b60462713c0e70179389630880929c4709241384e218aee110a70fc33502a5387628781c08dbb19bc2f845e980ae02042f486dc9beb186435f4df1810e090c05e43f981120fe26f3c0571bcd37ae0588df10235379e0358007073536361de84408df300d404946dd8862015c1a883b707391ab602b811a8c6317d434446078c0e02c230ec2fb10b507ee0fd81b28c331be436e85868bf3013c6c6400d80ae073401b8068800b03240e8823300ae17e43568631036200340028de68bf3015c2fc86191be90466075814b00fe0bec15681270232185430e45e3802202c46f585e2823f018408f466d8dce19b2308c6110161182630480b09bdf05bc6f74e1b8b820bd208ec061023918062fa8600823303ac08c4dd780c6375a32dc6f90cb5380602f8e009c17017c7054e1981b208741374e178d1619943024df98106036410e8df89c2b09140df4e1383ba18d632486d90c69375e1228dd68263021407781308d471be43514e11879a1132376c6ef0dd9183e30780b08d1f1be43474e0f84f20a5a706c2790601382e06f80709c13057c1a24e0784f20a526edc0d71bb537f60928dfc9c0b0a940d04dfd84f237f231cc6f50c71366e0228d9a9c07017c07083e300f1380606e80709bff18942fac6e70be937f614a8dc70601196637d86588bff1bdc2ff4dfb89c237962c38de50d6137e602580a28ceb057c1a446118c0e1bd42fe45e98cea02c42f486108c17182c05846718dce19c26fbc99303c625426fac069000604626bfc0451afd01c602180709be7010c03946158dce18526f8c6150dce182a6edc0830282376a309c6f50c25377603480b11bba17c26f7c25100c60aec0df4ded82960462316c6f50c5919be37a866e9bd71bdc304412d810a04b26f4c0d500e1379e08c80690c261bd42f84de58df61b6a0d5c08703550ff604483fc8bcf179c31846c98df21b226f1c2471bc3036413741fb8c6202c42f3860e835709340fd41a3834600640d543db87b601da6efc08501ea04c26eec6f50c0d376e02480a29bb3018c1288dd782de06fa03bc05f00ed1b5e031825102de07022f5c5eb0dad375600d802f03410f5e02383d69ba7207424188169ba3021409846538b460dfc25384748bdb17b43294dc79b8e19626e7c17902f616726d5c4ab1b55373604c842e8c8b1be43224dcb8b72167c17685ca9b93363c018464f8df6193a6e3c6fb0c85371622984648dbf1b7c2c346918dde1a42350c5b50bb517be2f786a10931370e2e484be9b83126c18086618d521abc3304dbf8d1a36f637d86a09b77057c25f4db9893636de2c386a50dde1b7a34cc6fb0d3136d61878311051607e2323c6ef0c8d36ce22a849a9b6300ac01684da9b5f12ac04c815d028536b60bf824f03f136ae0ad8099028536a612681f69b4f092c0fc4da588fe368e22884629b43005c016838a9b3f0c3c189808702e209340fc4d9d86420c3a6cdc05f07ca01da6ccc35b07ed365e044835b07f93656086802b034d01ce02f80dd00e5185e3698616874b0e946c9c5070a2216726c8c27f054d363e0b981750b390e8e03283a29b1b0a940864d8b81e6117a6c4c4a30855361e06e8d8580be01c26c1c0ed021d3606251842e9aff017c1f180749afb157c2e94d7b8b3e16d42e54d798a6214ac2db85ca9aef038c19f82709aeb16d42dd852687ef02241fb4d73895e174a6b8c4b10ba535be04483551add0f5e02f80e107ae01ca6b7c40f07ed35b60cf8197006135ae25585d29ad3093c0fd4d6782ee07da29dc3ef0a751ace37c86b29acb157c6b1c4a30ba535861f7849e9abf112c05e40fd81fa04aa6aec45b08ba00c26adc4550931356616d82e51279) (q (ReplayFast.packedGroup 6 0x2e3c39d4bef8112020c01480151c96109a39dc5b50b96124479241c7971e1c3439d86e31cde1d9c3a081c70f921d9c5c787410172021c0138085024a2fbc3eb81e318f2310415581bf18d92fbe0448083010e39542ab8d890aa2111c2688526838f39bc05c80890106021c01380850f6e023460581e30fae1f240928bef038e3096268856b0aa5302e0418087010a301409287c897fb06bc6fa4bf998162ff42008bf89817100c2028c5a9807009c0df473b8e7617743c1473b8dc63ccc39d8b8f18ce168c6018c098942174a601c5dd010602143e381251806078c3ea85570f6a02346058c0898071774043808518491cee7998b8f0e76319c3718e6f1806177404380850e7a1f1c3ea812503c6309663c8c0b85ba1d52601c5dd017202240418029010e009c04287b50f8e02340928c0517de078c0e387d50ad61344776854e8f67111c25f473d8112021c72a8083005200542ab8f308e771b8c7998b8f0112021c2518c0303c61ecc39e873b07de3c2468447b383c6021c0428c0b0f6631e416e874c981702240418087011a309c61283ef05ba1d3a601cf33171e128c6054bef98122fbc1558c02981702240418029002a021c04285dd0e7e1f543dd87c70f6a3954092808d07221f2c1b88c0a9e730dc4370c6e11e6f1a542314f35895610aa371c6e31e5e1cd2799c5dd0ec93cc6216842b088e0e3a797c5dd0e613cb624784749e4f13842f1c6b70c910fb613b829687d70fac1f685e29857081c1018c2a8f671cec09287b2982b30541028cb8994b06247874c678bba1cfa603c083010e0214092808d18ce301c1018c04971f020c04284a502be050a17dc18905f51b8e3718f2685f7021c17d46e385de057c37142fb98ce3cb417d8ca5171e074465c4f2d996631141568c9e9e5713140f185389e530fbc24c4f27804a0bbc00a810c9e4b009400a810e9e4713140f183ef0a793c862328f1f852e3c7632686968dc7020c0128015010a1b8a633c083010e02146008c67040a31a278dc4551ac13c66282859c9e2f020c00a8087004e174c74c822a9e2b078c18185390cbf1b1c32f4f138d6e137a788c1891da13c3e26284e09e1b02e4059826e9e17196c3284f0985ba1cda368c5a50ba5180601a806b0c021b424c0c24b02ee07024b3c98112e20dac4b34f078af6160423d417f82fa05fc2ce4f0582de070220bc4a3082e174a781c0e301793c06121826e9dff090c1098efd82e207da77dc247067a0cc277cc02d1dbe35740874ef7898a139277ac0531cad3bce77280bd010a0c4a778c5e116793bbe2f08b2e9d1f3a3c1cd4eed8aa6155c1fb4eeb806a100c0484ee9809e044a093c14b01d6049a773c24706613b96043824d01793b8e07d8dd09bd701646f54ee180a600c276fc4d31dbb16fc2ce4edb84d2157c04d822883cb13dc2ad855d015505a611881690406079276cc309049a0cc276bc5b905d6172a139c22101b2029a136c273016e09b276ac31d050a0c32769c3491cbe12fa768c4c309c13b3e34586b09bf7130c6fd4117894211d2088c117002e0442766c2eb05910e4e26f86af0d950e261c4801b07253b2e06d80a69d93193414a4ec78b3213da762c27f06253b0e34786b309be16042314ec1870e13da75fc4cb0a953af60af83429d771a9434884649d73133c26680309d6f057405e413782a204da75ac1ed0a993ace0f6830c9d631a043534eaf84f20c0a756c17103f11bb637686ca9d57131429e4ea988a6127a753c0810872181a752c08301ae02f2751c28f1d43005c0d04dab895636ac05e808302850f1e1a983c7074537d66fa84fe9d3f01340524e9d87f20ff41aa8d809d370a9402781a69d3316942d081a69d2f13442a54e95818a101401e80929d270314202803d03f53a4601c83b3073a3a3e36e806a9d1b3a2c69183bf1a353a2e1d983b91a3d3a2604280bd003e04aa72cc08f1cb20552743c353074539562aa8e549c8701141f2807487c30f8403c451981ce09ba26cc4d91c85145601680f101e60eac28a85190b393a1626d859c9d07129c740c5a30ba539fe25485d29cfb111c03a435f86be0d742ce4e7b848e0ce473846f984421be273cc6c10d4a126273bc453093139d612485da9ce709f415343d187a201d271ece3d041539c607382709cdf009408e4e6d80560432735c0ed023d39a601a83bd080e399e0358601012109ae124826a9ccb09241374e6381ce1132730c2850625397e1238e269cbb043c08b80f1054d396e26885509cb317fc3114e5786b20e3a72ac4cb0aa137fe6ff81549ca700d40344e5184f20bfa727c407012139362e482f69c970e3c2ad8d889c930f241d1429f853e069a723c0d702c538ee017838c9c4b363c0d24e058b3e174a6cac6630b0d110e06583c1088536362f286428df70d341ce46f9883e029a37bc0db083a029a37ac353071d1bbe2ac822886b30d641ab859c8dcf012c1118423014d110e2bb843508851b9611185d28dc7044c36fc4a902850b360248e3a858b0b142ca82cc83f701ec712405b80b607ea1d2c065074917a621b85e88db303346c646d3809e3652356c1470d5900160a380048da301ec37c46cd809e3812036c05700d901a602b806880d7015c035406f80ae01ba093c07d024d06c602d81b0812701ec04941e580fe07921cfc05d073d0e7602e839c811f) (ReplayFast.packedGroup 6 0x2ec05a806300c2017c1d88ba316d62dfc5c88167028e174c1cb855b0abe107c5ec852b04de2d64040843709f22eec06181c900b51c660098021054a3d1c74c8d728dfb018c02f823304622e72374c3ad0d3308e42f5c41b1ae511ee102820917110db62b585da8473008c00985a30b420e3a0dac41b089902c625980b082d708140fd40b1816205ac1d684b5095a0db41d7805f0046004c23d8239036a2f1223dc06300be008c00981b5174508e611c847b016a017c00985eb0b9214c42ad855d09e6029c5c8803b16b108e6030805f08f617ac5b58b7f028e03442e4843300be015434c8bb300fe08e430385fd0dd214c405a805f0046004c2ad855d09e6029c1fd8b9116b22f64103840301251a6605d80210d3207e4374c5550a611a662ae85308bd711c47aa447b8da2007c00985d30b46044a1b6c4ad0162017c5a185d30162017c5e585c9075a3db41b643eb97ce10145af436d8162017c5e5847b08e22f6c25a8b8300460fdc5f385eb0e32017c01183f717ce02040308b6f028e018c5d480b500aa004c1b5836d080a2d7c09e8273014e2ddc5e082230aba03ac11980cf172e1f0c0b383ea8bd702ec05a805f00263a240528b7716be04d4202873888f717241d6849682d71c7c058805f00ca2f1c2e4847d02d510462de8f4082d7104439940b188fa02c41d9816b09221ccc38f84118b56170c374869908f611543914397816a1044226416b87660ef41b384b300ca018c030801f00263d8c67c8c5f096a044c0878c9b054a04cc06481471ea23332058c4b3075a01940118013016206d47ab8d2c816312cc25a8f73095a11f468885a3092211c438f85d30e6616ac37e80c900ca018c03080551872351c62d8cf507320e5c23c85c30de21ba42f5816b016208fc11985790e5d30e62d583b70b861bac37486b30d323c1c26f872509e630e2688c0c9075a01940318061003e004c089810f0b4a0a9409985d31eaa3dd41db8c5719e634446644f758192018c0308c5b19ea332c688c1471ea130e605d80b5002600842ad855d0aaa1c6439780a70e0607e421f8c391a22081c6654f73875a01940118013036a325e64a83b7192d06d623881b49edb156c2984f519bfe0032307c10f0bcf16842ad8d6a836b0e3c1c5855b1ed905b6032806319f63d4467c40b1828e02c430786270bce051c0da82a905ee0ccc0ac416b82da05ac2f24f718b8617943744f6f88ee1c7a004c6730ce2185c305800902353db600f80130226043c2d28d6a9ed714c429784c909ed3da60e686fe9ecf13d474d4f658c8a0a727b1cd311ec30ecc6964f5f89e2174a7aec18d09cd3d6e7ab8bc68cd700e403583750cd617ca7acc4c309bd3d5e1db83bd1a513d56011801309e20e3a7a9c55d0ba5310e23b8c429d230d347484ca7994e075c66f4f5180ca018c02f83b507822e927a7cd8d05293d360c58c0a9e9707240e68bc29817302c7684f4984ee062c2618ed10b6237927a2c6ff1e8a1c2a7a3c0130042156c2af81a89e8b06bc3944f4386420d127a0c06300c20cac14282ce9e7f1ca438a83990e3d32de0e881cd196d3cf62ae819b1d8f3b1c1534f3b80c6018419282c487cb0f9403c4de78bee19cc1db8de680b708cc02d4f338b2e166c0c04e439c8607fa798c34d07620e6a486c113021a12a423a4041808224321edc04707b53c8626885529e130d541fb4ec98b7a176a737c237018a182a72dcdcf037d2ed6100820503f22ed2725c3630b39384e078801905020432575c0b501660d540288030921b035403a47c18262050a367c36307f51a9e36386a68d531af4321457d823e0b3a2bdc5a90b5616b42d3857d0af617742ef8e130d9e1aa451f8aaf0f7e1f0458e83250bb62c5c2b8856b0936126405e8b2102460fbc5758daf121a04945408e43850a0c3a709ca3f155e1efc3e08b1d064a176c58b85630ae215ac05e8b210a6e14e41f781e115d63b6c4e681e31daa2a02684c64d0de6170a63cc061023e009405e4c6d80c6070401380bc8fa309ec0928db88f9f010c03b469786de11a434986970d6e193427282998b060a623ddc36f0f5f131426f457f8afa15fc79047ab82860124053478788121dbe34186b8872713141c985368eaf131435886bd0a6d1d562b284c70a6d1cae1bc83850061153e04480871cb50ace380870d0e561c3c13d86e3038e1d5c159859f0172009c0df80b30112020c0148025010e16c40d7854f1caa157439d875504560a3c2e584f51c86149427683a70b3a113c3b78565098e37d23b7c76f0f560b543c1cba119ce0ecc674454f8dc61d5c2a787558b6a1d5a2a7c5cb092a14aa159c089010e1e0c3aa87cf04f606bc2d887870f960acc26185590b6a153c2e585630a56124c6fa87c108a21eea159c7cb0f9e1d5404180870faa131c15986b11da2137c0c1818b04561ddc2af82a70f6a16541b8836b0b961eec24987ae85671f3c3ea84c7017215cc2d88755035e193c34585e50a021a8418b82b308f21f023c3c083010e157439d822904561ddc12c818305aa384c70347578172009c0df81c70dc6022404385291caa1cec2b987570f061d543e787d90faa0b740d78cd719d614d467847578172009c0df85dd0fa21e1c3ab87d70ef606bc2b282d519e1319e26284e118173b2435d473b8106021c2ae819b0455071e38781c70dc6))) (q (ReplayFast.packedGroup 6 0x3e662298f9786de1eec79bcf370d713dce1b88f729f2b114458c4919831a062c48c4dcd895637327c9c3711aad2b0e1b8836f15853e4616a82949d870dc47614f8f86e23de67bc869308c53e3606b80a29f1707847554f1f9e3e11a27b9cf731ded3db67b686b89f130dc426f4f878d6e3b427c2c2770b6217927c1c39919bd3e0613b82949eff16fc1654f27898a3c9a7bec27705a60a527bdc27705a6063414a4f798d6e1eba7b3c40b0ede1eba725c3611c9519fe7b3867e841f0634046820e9eef0a1418e830e9eeb113c23245e38bc60a6a7b9c6b90d76193434a829b0b0b16142334f6f81b602927b6c69508d13da616a89629ecf1abc26f4f6386e2368a7aac5b70a393d4608080308d971b2c3d8c6af0f5d1e163d8878505a60032640c79d0efa32043c74f478cc20c0a505ca0b0bbe27c27a0c02d0036044a796c6c71d553c1e00d81a69ddb3c742314ebf8bbe2af2753c36307f93a6e07281429d33128c7024dc79b8e3942745c4671ce31a5435c4e6f8d4e127a734c5bb0a3939660928ea89c9f0b246f3c0f5025536b637586450d1e0a5c2c284649b4f13145b84d679b1616726abc4531d5236fc2314d538b12174a6a6c0190225352e01080bb03fd3516134822c9a532c342f08aa69a4b27ac2f089fe89fb0e6427e453d8d821b2c29e4d2386de3692689c51d0a460e8a688c38109ed343e16b83ec997f19341f64cb793e217845044ca785ae0b8c3fa4c9585ea0d0a640c2d700191bb6376853c98c312943e04c3f818639623b0c0cd0ec130ae0668de6982b30ac60a4c3d80f639ba2f4c0cd0bd11a662ac8698816300ec0584c3b83a632da5f7c4a317dd30e60638e4e986f031c7344be789423cb225cc0d909712f1e1248d768e7b128c39e46f981b61be25dfc27f06192ed62aa8ebe8a8b15146d64b838496359a5c0c24f01792dfe5bf8b9503a232fa5bfc1c9039a2efa5bbc48f097d05be0b781be96e3062c2704b5f8ba22d7a5b7c5b516d312442e54b5f88ea164c2e54b5b8642176a5a8c3251d912d3e12281c48c671acc3194b4d8056005c0d34b4b82de070a0b3c2ab02cd2d161fb8e5496873bb42a64b418b360b2a59fc27f061d23b606d80a88363093c2a3857282cf059c0e581b091cf013c08a48df8e6a1c74240872091b7232444f83711159236643782e1105d1f0e1b8836f12c91d861e084448e87010c6c1473989ea1c8e0b881a48e33135401847038a1a0e9a37ec1771b4d1ba627a8053034a086c11c41b5994e07440da44d7819201a21fac55709ae0fd42a546cd8d9a1ba4472818b11cd1ba60c3818911d91b3646c88df031a236a34cc1ed044d12e610a804d01450f9606f83e488f7114c231441388be16721cbc5930b360b3a156c4910a6108e625c85d2836b073465e416d96fe2e0c1d78b80816b0ebc5b74005855a0012058c2090125018639980558bba1cba01fc03f178e0efc694403f87720ec45e2400d875a02ec058803f001a0edc1d983b902da01540308d391aee12fa030c3ad076e0ecc1dc816d00c202ec05a8703089905b623d84af1a9d015601f800d016201520b5c5e309cd01561d683b30772018402a816c80c308e45a6405587720ecc1d680bb016a018c03080550042174c0da8c5d19ee3a2c25b8397019608cc64c844d1a9a051c1ff855f0aae107c21b81f9187605ac689416d87720ecc1db83ad0046004c0108b511a9e34e469285d31ece13c4669838d0abe108c37e8c3e801b02c401f8065004200340b68413077e0f046a38d311ece3da4666441380ca0eb405d8023002600846998d55169e0ef46a4847b1ece12fc66785d309e235dc1c68d230abe108c37e8c3c801b00fc05880650d3212dc64e80c9169e018c67d8d33095e0084209800d199e1b347a98e9a882701840328c61096e32740a380c900c633ec05d80b500aa008c2f885f70c4e05540ac8133066639c46918233066a350c2ec8e891aae320475381351aa630f420983f6836b02d40da4699807e0efc05884b7095e0eb405d80b500ca113434c8c9516961ba474687039afa09ba374c06500c2315c0a380c900c633cc00282ad1a7e01940318cf304662d2c05a844d07fe02ec02a80210bb2352c2e983970abe155c20f8d4503f230dc21c8d0f02d700d40b54699816a0eb434c844c80b7106c2e9403f81620eb4032805f007e016c3748be317c20eec5eb805f00ca00847b38b9308f62d0405d8023002612fc2e984f11aee0e345de84230abe1bf45ad46e980b6017c1d680bb0046004c01086e9168a2fac1d78bdd08f63d9c5cc84bf0ba613c46bb838d1786108c2af8b610dfb082438146e980b6017c1d68061076a0ec45b78bdb08ee11ec02f8b430176008c0098021097e174c2788d77071a2f04211855f0aae1d845da8b5e88f7008c009847309460e2a02dc06500be2f1c5e683b5179500fe058806500c2017c01f8bc716d23dbc5e6403f807e016a0fdc3b11779016e05a83ad089900fe05886e9007e019402f8b4516820ec459f403f8e320ffc25b84af075a02ec05a806500c2017c02a802100b62f8c5b88b8517322f740a3803f0ba60e5c2af8557083e2fa413781f916c210dc5e186fd018611ec0fd405b8e3212dc257805b1ae6017c0328b9300c62e9405d80b50042157c2ab841f04de07e45ad8bbd08f607243a1405b875a) (q (ReplayFast.packedGroup 6 0x48c1fe904506ce2314829849b0d4a1a4423d88ae88c7139423146db852217843df44e58b6a13942f0888089cb16d446b44638db61d8c231905309ca1e547d0879d13ae2afc57d8a5106e23bb47bd479d898a355c54f89c515da1ee45194795960227245878aab098a1ee47d08a3889cb1b6c3b18463094a1df427285a5200d13964fe8d571415118e5968b0513a22c6457884c508a20dc423186930d6e13940c4898c8ec712942b08e048db71b6c3b190530f2a16943cc879d0bc23e843df47d3898a1ee23dfcb3d13b22c8c81d8a53098a409a3dcc5b3204a3dea3cec76320a61e542d28799157e2ac4262905902463e8451183f10d4a126a3ccc9f50bc228323cac77d1f8604a47ff90470ec6414c3ca87978bc2235a3cac59d0982413419681231f861294560879d157e414477b8fcb157615947bc9013027a408a3becaab0bc22c423b1ceef15691d6e52290271f511b6e0948fc30b3e3ec47ff9047209a167419687970db61ee414889ef0eb617843b187bf0fa640a43c0475b8eb61e643be90290f2927be2cf8fb11f8641447e589eb09b600641c7904a8f73114c2cf859d0f7217843b9904913de28223b9c0210026008c3b984db0a46413c16887ac93df3ec482489eb1f2e27e24f5c49520051ee62cf859d0f1e41244f987b913e11e3e010801300461dac26d8523209e1e3c168800c8f73114c2cf859d0982413419681231f8641248288fcb20aa27ba36dc7971f8604a42cf8fff208e3ec43dc86db139f271c2f089b08db73f0c09490470b3a13040c686db0f27178451b8f7d15fd1b6e7e18129208e1674260904d065a1e4c50e8aa120a216cc13b84551f961b6c7c38aa48f73273c2f089ff0f7241224e7c793209227aa3cbcfc30252167c7ff90471f62417c3cb8a1f0f8a06344d985e1139d287e55985e116551f163e285e1162e3ac452147c5943e3ac455647978f2e17843e2904914091e5e3cb904913d9417e55185e116054176190904d0b4a044a82dc59f0b6a41323c2c7850f3941661878f9f062636bc82bc0211dc941562b28f7920260d9c1f490449f9713547e58ea700a24112829c45308aa2c02828c35906c64112827c1a5054d41362a285daa09316942ce8fc3201a4122825c3fd2089412677b85a5094a041409d84bf092a3a9c72b9044a08f164c22f802306b20d848228fb9865a3ee41865045894a3bdc213809901793bde22480bc8d4f1a9c6b0493b927620e22f1c18d0bc63bda821c3211b6a04ec64a50418a6e1a9c24e503788aa40da38cc2f50681134e2698718a07316b481c4fa59f4a00c281fc02f034938f60f0830906860d1416882591c7a0a527ecc27f02523b5417486fd1fb140f66f28ed09c2f385c220503b941a3dec5294d4d9a9a07e2365c6cb204140e613b82d71ee140de13b82d71e9d40d61688f4ea0671a3c232503185ee3642817d00908ca0d9c34984270d8e0fa4755502d9e3a119a7f6cfed0c853ed67da80bca053063475841df8c6e077a758c277098a11442d990289ce339c477b44099d6210222f7c5ef0d6104a601581289efb063413b84550b6636347be502b831a09dc814c5e50d623c3a813c5b3204b09dc6c6467b86de1b821f8c2770b661b02008c011087219ec1f8502386ce0fa42134fc789861862169cfc705a60b7c3fa5021898a14e280fc63f0d7540760c487f2a037041c1bd8fc8a03306346335017898e16c42b29015835e13fa809cea920231a9c29b500f805e117a806c32d0d42093c5df500b8c1a0f9a804c4671ce21eba803c5610ba540161f784089f1706247fe4d5787de0dc423d8d570d26048c3638f8b0625400e2da8fba9fff3e7c189802b1ffd40061af83aa9fff00bc22f817e9ffb0dc47fdc47b1ff339c42734ff788fa11926cfc27f05de367a7fac43f08113fce0a1804902253ede0178fb69fe316ec2ed47ad801a1eb27f7cdbd02463f926cfcd9f054d3fb66de849a9f2309dc0c38f909fd7131c1b486e08f5300343d44fb186563ec26dac3211b693fa61b48da49b6f36dc6b04fe788121a0634086929fcb114c6b04fe3803200bc1c54edd8b42132476e49db93b60b6c41649db92520b944ed4fe184ba082a00ec30f062200741458fd09fbf0b8417187f89fbb0b7c4064f699ed220a441682db10813f3e00687148edb00343b6401d810a00747e74fb78056117c7db4fdb9f920c327e8cfd11f953f0e04280271f3d3da67e08fc31ed13f6618e8fd7823e0b127eac4c70aca14e27e9c5ad0b5627727e8c0bb03f137861868345048637827e7c30f0622021c7e44fcd810a021c1884f5f8b423d7a7e5cfc9006204a60948f9e9f433ebc094811f1f413f26145828d00613f1e42282d50ff136d6188830f010e16546da4fc385c23f0a7e2c32106853f0e16988589ed33da45114fc185ae0b844224fbf87fa10b27dec24303f13eee17885ca9b6b0c846da83111f73093c2ed4fa1850a0cac2de8fa1059d151618685450b393ede2d0828b099e16727dac15b06893ece0c382948343363c0d04fb18b720a14186830f0dfa04a42be4faf850a0cac1874fad850a0cac1864fab8092028a7d4c9d1156a3dec5224fa7805a006c0864fa58b7e3e8e26a859c9f431bf41864f9f86260c3c12681f892770b5c171893a9f3b16641864f9b80a20e32194c28506520c32319c63303b9) (ReplayFast.packedGroup 6 0x261e17287f291b3220442c82d910191efe16987f28f5b16e43bf47a9894a38123c7c0f101e616723bfc289058d1df675b80bd012e31823bdc5a10ee51de60f68fac863f0c7c05e47738ab21db625285d28ebf21cc437847f10e90b6e439848110e9008645284811161007600e847d00420b6c3df801d08fa00843af85c12086057c5c78321068a2efc12187a88ebf0074010847d0ebe12940af84bf08920c841a290431cca1a823afc4a508fa057c25f844705b610443aec5b505de172a094ca01090627e2010c01d004211f409447599156120445b44e589ca22aa208c411115d19ee74e8d8882530a147e18fad06563b2412787a88043007409480208bc71214451412988fa04a42f187ad1ba61d6445b85c10cf51d6624188d9111e211c3ce882e8bc704a42f1881b090220722f1c5e30b82120445b867b906a21347b4879c8bc717744564129821211f409485dd0bbe2a6c557847f155104a613f84a5088e12fc0ae813b0bc500860108759104d0086010801d0eb211f4094867a8bc70c3c7cf9057062504a625281290b3609d432984750ef20d9c80d87d70bc61dea3acc021003a11f480144e5916e11fc44741298efe261a010c4a50b4a174c13f802102120a4400e847d0eba12fc20f81430eb204a42da84e50b3a1dcc2f0878e8ebb169413f81090eba16d409d8ffe8ebb0084084801d0eb31df4208c89308fe22ea010c01d08fa09fc7e185a5021204a401080238f2e2202010c27f0b4a16d480685230b3a275c010802309b504a60948fc3208d0c1e0b5829485e7316c5b583b718ad06a616a880c803b129418385a3003a174c4d7856105b63e840d442db894a168c2e9815f097e106c23a859b0642261a0d4c49120850076183801d082212942cd876d08ea0b6c2e089af050a0bcc145810703523f04662818d0eb2168c25290068eb30a147e0837f0eb21d7c80d47598bbe1d7216dc307135e007420884a50b361db423a85c1050a0bcc4ed828b020e06a4662875905b6168c80342db850a0dfc16d901a8eb3021c04187591a1a081c61944178af6170a208c3070eda10444f4876d003a170418385a3094a174c2b089b50f5a3204170841693d31db418389e90823168c2528411136a401a4f4c3070b461294803876d003a26bc18387ad05b626d67e18987065a275a3d6c37f088e194c22d84a5097e05041fe84268edb0c1c00e848f0ed71704298475f801a1d7a3b4c5dd1d7d105e2ee87ac85b71da43b682db0ed500764da84a5060e168c2e98561082e261c2cd8475020e0dec20d801d027612fa4c3c4a51f860c343d481ef049e176c2c98475020e0dec7e847a9930e275a20bc4a5060e168c2e98561136a26bc195877f0b360c1423a84170bb21ea41798f691a1a235469e85351a6d1ea62ca8fba8f2b32d4668853519a91dfe196832b094a168c2e98fc313ae00847cf813b097e111c20d877908ea2d7c22782d10eda00343d4877f0f461e543af49d7894a3bdc4e8ceb7097d272e1b28fc8939332c46638535198526de2478530936b0c1c24782ac935f0424183479382be0c8464a43078f260c1c3e9c5dd11a51efe1428fd90fa51e4e18385dd098a1e4c6da857b1f42048c3df827504fe26bc4d38db9139126be4e38a3713fe2c0c57f818d206d1efe3c9815f06420d146da8fa1060e17745c7830d048607e4010802f136a26dc4d389c91aae20fc3df8a3107fa26a4822818d06ce26ba4e4ca050f7e290a4dbc9c7146e27fc13b818d1c7926d63c98321061a057c1a2824303f200840f083070bba2e3c25286d10ac2378477b88ad205e269e2298451162d261e01081f88fa704a40af8ed5063a0d141218d4c8f8b11444c347bf898a40e23cec27720311e6637585c28f271d6c18347858bbe17744db475b8bba177c43f46db88a6114455644638bba2c32183c463060e163c2529007050a09fc2ca82750db621043ad8b8f02be36d419083450bb60d0c2b1824905a2235409184c50f0a414c809849b07d21a94348847b06ce1ccc822478593a22c64522818d08a216cc7a7475b850a09d458089c9161e28e40c684c50b66057c1908b050686414c81a46db850a09fc33dc7850f3219ec262875b20a61b6c440475b963211443ad467b960227245878a3915562c1422a87d2860f12947028561060e0a1413f85950cf6057c19087928cf71efc6948cb7143e19ec4ea85e1136919ee0c6867b15c6293c55e836f1ef63c7423d467b8bc22a641b78ffa860f0a3433d815f0f3a0c1c3c9c343068a1294350824904de11246e1467b8cf61e4a3dfc4951f7519ee262828504fe09d44f587c508a6269c3df85e1139a26fc33d89a8934f269c0c689af06de272c4e7c5e11121272e54b8eb11435269e22984c5134e28044fc89df0cf716cc33d49a78bc23e5c4f447c5898a1f144e589a7137a11442d98de50f751f164e7818d0f89273e4f685e114091e4e142827f0f2513f62b284fc8f27273c82f84c51a4a1e4c5508a1d08aa1e524d9c1e10d9526be738847a8f7f26cc7cc89ae8f0b3bc455f47798f0a1de23cac5b30f291ee680f82108f670bbc1a1479d82be12946cf8ff28f2b13148154763892a1eca272c59f0b6a413419683210b3a41244f7446382523f0c252846302be36d41908345061a090c0fc8019004200bc22f905b09ca41742c4900689cb)))) (q (q (ReplayFast.packedGroup 6 0x146a836c3cd074541ae12480bca0d30324035400980120e6a833c66508810e760358007073941960bf81fe9ef7032c7bd43f3842609ba1a7c431069e0fca831c55d0a513c6619a815881f303dc07c4235829208d4303423b80fe08ec3054ee186b23b82132c3dd155d01b6066806c82af099419a814902ad142e2858f189a9f14842ae8f6a97ef0f243814beb97d62f741db8d4e97d70ebc1d98bea97e70a9c280c04f021d081e261850084072fcc103820317ed2fce5f98205188d418622a9010a0bf050408a4ebb86e2114480446018182180208ac049022938b602881149bd716842d180191c59309e06683c1088a18c4035400f9bd60024007839a8933114c75d8498975f03ec097495d925a24644ae47b585aa1fea20ac4151e111e26228848108c91d963b28baf0f121ed2389c55b0e2530160f187898112020c0438085011a309c60283ef024a1e225b5c4a10da11b7e04180850dbd1c4e253838716d50b8638482e10e25417600a8027034d1e6e2ef85dd0f35416e1748325059140461f79011093105be0b782248a9f15642a74f218abe35aa730c089010e3c82114c083010e08a40418015010e009c2ae81a704492d5e04380851cc12d565aa905b16a6080c5ab505b840a081c5c54bad8172071c1984b9d973a14d45d65059826a05523ecc471071d1e7e3cf85e10fb13b1604380851d892ebe3b287d503c61e2a5aacb55171208245d7428f805e00b41475037899240da7d1c5bb1f45352e115822d1a9637c282bc08701123952824c22b01b202927a9c5a11ea51dbe6c8804f20911b161718804881b10343b784e68bdb17b43624fb59a0e3ed236ec6dd06a132de12a8cb6a0ab07b476a4de59bca137a829c5dd107d2b3656585dd159919a63378668a0a3107474f46ad819a1ab2827c841031a232a826c0db097d39be2df82ce8a7741041f7853b0b0239ba820c3ef2081412e2ac84d10a9941260f681f50349411e62b8b50a02b16c480a49f185de316a31ac63513e1316e1908c5b0d410c2e18580fd0a89316e62d8fc4a08b1344821c56b0a9940ee077812a9cff168c73f503983160b5413b8c668583147472d82c10b3905e61288dd9037e05e415350378496147272dc2511cb50d861b083fca06b1e3c018502f86420d02815c31705fd40a66e79028999b2e5c1dc8ccc9c77006471d502984a20b040df5027809202aa812c56b16a1408e253838708e9407e0d7827b055d406e2e881429c7b12a471e49c1880a081c4e0501380963b2a7ffc21704d917be22984c506e2137c1f785ee9ff7014423a4fdf88aa3ca27eec1ed062232c41864fd984a206fa7e8c24f03fd34a62d881af1a51263e2ee898e9f97177449e4fc38bba25420d0c0450341300e60180bc9ef700dc7bd4fc1806e01aa320c2a50da5055e0ab86270c813eee54c810c98a7314c5b383b918a13ec6014838c823700d404740eb81d6046a7d4c3d5097d3e863c7810c9f3b05fc0fb4f9982fe36a27cac0b708993e1e284859c9efb0e34016810c9ef7075c034448988ee12227bcc3c51d0d3a062508e809ed300d40354f4f91263cc62ee88909df302344134eed802e3bb2778c27b06013bbe6f88bbf1daa0bd2776c02d07193b7e017802d051e0d62760c3d7097d0f8607083e09d7f15643d44eb581a20552125c177049606fa758c0f5023d3a8602181129d3b0ed42204e8f86aa0fea6a6c5551a9939c612981c495f7169457d4e678aae381271ecd5d08e938861748e728cc3198424d4de18abe09b26e1c0d31c4136e609e812a8e8b021c04182250e8936ce21984771e61367e06e84be86a310dc1a8839a9aaf0efc2028e669a9b132c2a646778d1e19da690c4d11a4135162a383fa9a7b04946d94d398b7a0bd2694c27b06320aba693c5a308d61672692cd2103da3e72690c5591d6934762e682cc8ec7128c3b140c58ab63b02058c0c5016130ae1e68e62885300bc77c400980b20022213c4290ba2109a356c3bd007201aa001cc2b076e185c356800f00063a3a686c0451b91341e1348267017933560288da1021d3346190834504d236d2663c5bb0ae2176a662c1250935330e028838a996f039405e4cb58bb6093c7dc8311196303ec0954c9582c230ea640cc3b18ff176c1a18c5b8682315e1248f0298770c9c05e4c39864e176c1248e089853025c6a24b8d8a9a2e0c28e4b6b81060224216451b8a361672233c45308cd2d7e0a180ef1dd12c66028811294130a246e849af935e261e5048fdf130d2bee13e8ede8417078c10546a983c627bc354853895db02140438312949f02245274abd957a341c616820719812af655e8203041230a255ecc1b040a32d2559c24303ed2abe0238076955b00f461c4a9b82e207f254cc02b1d41293e1aa8030943f09340ff4a1d86c20fda50dc11f0595272e2cd8599139528365e68d1903a233ba505c251038128267ef882c93fb0ef433549f9978234741d98d2093eb414c7ca8b0493e716fc2f4859c936b26d45c68c3b194527c60c381dc93df061c70349eb859603e607c859c93d303fc01849db85ee0a9a4ebc281050600c22f4c2870bd11bde02686f6936b275c4da45e9851200c211fc2530381053669c8d3719de349c6998bcd1a7a31fc11f84fb029a17a24ebc1d703922e8216dc2db110126d666d8c3b177126be4208fdd1101) (q (ReplayFast.packedGroup 6 0x84200fc7531e760b743c0400d80c23f3c0068013892a35ea006cfcf001a1c4417782ed0a461c7c38d870b08a2149439480130dfd00367e784931af63f3c29187290e220bbc7e785250926372c006801f0ea21d243a384c304ee3e143218296803f1c441778fcf0a4a124c6e5800d0e16004e3838f490e49003600687a30926113c388801f002612845f38d7b07aa0bbc25f815f02191e8e3d184550f4d31260e68c488e231c44397511d8aba39fa2c2c585052d38be0508e2e8e231784388511b8aaa35ec248801f00261ea40875119977607ec5e15117839e2e2a88ac5b70b9535561b88d54a2270194031911189a215ac73450bf83ae2eaa843c6bb0c9a421a828c3211f9a42fa127c54b0aa2093c7ce46fb849a4142334c5a30f1e11bc5f5463f8942117a03ac0b300e90dd631f820a801f416c234400b880e00f41d7834d0df619a41ba4009801e002c0044c0d80f60204606510f943a1672886ca09061a37423cfc79b0f3d2cd655c85e116693a4e0a38e92a2172cc45928b071fca2bca7c9c3ef1f25442612d826113b112661f78498a20f3c3c35b86f1082d318e505823f1d912a8e22a8aa297f7294c560831915252fe62ef85dd1539259e5fc896717f6101c63151058abe424a12fc997124e097c4b15103886a15dc222501188de362a716c4c70aca4042473c8e71c5a13da210c4211d3d44061b58ff4a1ff120c45c46ef83da1bba87ec48111592e060438b80a1f7032c02b823708763772839c0e720e63992271c4c30316138a81ac3210619017e02f80432069182e42588590902213203fc07f0462182a87cc341192a0d223dcc25b03121ee26d2c3711eda3e2233bc455024a14da1e1c47f1b4a19dc1e150f783d60602870c32f198d408e854851c9e17408c2cb80c493db0e0429748eb93da23ac09289e085b3438478582d8a1eb07842b5904aa1e715ac74b4fb1802a3ec2878c4c9210943be1c090bca1db020c1124245838226041228224a1d7009408650e983c2412a873c12508a63fb470746158c2a1892330c6611de12d06848825116811c0e1e687028c2b185407550e59b4238b2729c0c11ca5438e2f08a92a1c30c6477850df84f2319a82cd05910f1434643f880b05be20fa866c3c909ed3c762348f1d2199416e78e829aa0b3201416f8838a0a316542c7859b20c93da607b811c9eb715ac5a14be3828a2f8a6e4c4d121a103d614480f49a5316f482d49f19d8a27c216cc2d91a51370e21a8dc2803b137400e434f88020d3a5bdc4a316f509ae073826a9a8f03047b44c878282321a689c0db20a110a601484288dd305c43744cb5865a32d2686c05f1a1927ae14489ea8bc716dc68942e185c21cd2208c5e3082106a616b81a897d7013c6e44be381864162075c14b01d52f8625184be8237081408d4bdb849e151c7564b418b262d025ebcbd717d60ee41da83b117b52f5e5f18bd7077e0eec5f04bd79a8e0f045eb4be397c63522698cf5b1a614376251855b088e0e0421250db84a207126aac4c30902355280fc15b0691368e2d8901e9aab35546d150d98376060286bcd551a453b4e2528ed31d7936ee2528dba9c6f391471b50d58992031280ac4c320293c4e1978ec89aab3c4c3494be397c63552869c1870312281a868c56b1d2e154c2ac8b82988b16f450d44d589a213540ff45e3988a120c2f14c45910a12044434bf5894e11d23ecc0510fb1080e622820317e9433e190856b0d41433613c829aa1970b24165825120f14326278852aa18f0bbc15385950b9543162368e04a0eb155422d845d1ada11bc83a453787de1a9c29b50c3824a3bc2860c4c31f110b1e19282c69ad7155c6b550bf864231fa85ec55520e942ee13d8618a173063414c50b785b220b285ac371215d42ce4e7886e800710cc00150b1828e05522c3c4c30b5e161a857c279060d31662878e70989b315c2ed497597b6100c5ec496797f231623e1c7c312ce25d2622c08b040631141048c4ca15b211c16c886ea15700d401d803d172142a61af83a2a14f0064015810ea14b02dc0b1496792ce1f0c1b4896ca147041407f84d2a143014472b47c38f86259a054c0d70151427e1288330a13b01240a1509b816e0cc2804c1e31fa93e961b890088bdb407c2f690148cbf14e432f82fe9edf15647024afb84fa2bec7d24c8b9d72066c8424c8980923dba643c0d7014b01240524b7d8492090c5a14b7b8b1235f25bccb7916f62df40e68c8a96f7075c0e48b7a96f332245bc81d1190d4266015801703491ee63dc84e085331acc322829909c103d67bb8ed5063a03d44c082cea12f013c7104e2f8abe08b2163c27d05d20d041a18e2f058d425637e8e6ea127111c6c04a09850a2822848c5930b360b22281c3990a052f8e5f583bd17c5423e26884cb0a4d42362dc908b9d620b22844c55f089910261f784091fbd421e13c818d053542162ae84f6a10712047b1508181b6028a6dcc0ef1b7141de067907687a3010c1e84f01809a293a10ac0d9042a3c02724c3531c9141fe28683a8853f014c27a829f1dc141ce22690731af941f6207844c87e7090c1f9406d876e01b283dc4dd0a5541e66e781c0a0ef08dc3054077808a01da37dc433075e1bea83ac4cb09ed3c660a48f1897ef0d4c5fb507389461132838c559045941be1248e268a3712b42e945178a2e) (ReplayFast.packedGroup 6 0x1e8c1908fcd0e92272c7a18b5d0d4209244e84b5da1661e8c163874913963d0c7e2832109522d7425f844919352d7685987a30e92272c7a183211f9a37c24e5c32102b604ec6ce83110b2a25b65c085da8e930b1c2488748925f0c847e68bf48e931e8c16384a90b4624bc4de8748925f42cc3d183211f9a0b1c25485a30ba624bc2b0815f1f8a0404084810708e211ac26c8d3906423f342ed859d0ad614fc1d489ca925f1e8c85982c70952168c2e98b5d1f8a3d0c10b81091f5a0bd23d1d0b3058e12a42988c310cc61e8c6178dcb1af60b4417788171a5624ba4a1ccc7017924be4b6892f128625bc13c9018989b0cf46264c31858e42cc29885b5185e30c2695c88b105e211c81c888e98633b347694c2f855a0b1a5aec15f21651c5638a8403080230ba38acd2b080e30c21f5c71507d610042038b5c9dcb0c945d68be49dc32e3c04c80bd17ca30e469c8ebc9dbf37440a14ed3821212a42d185d30ac2057c08081071da6374423581431d9612fa769cb8f09b2174c61c815f1f3a167476f828f1dc60c947694edf971e13640af8b431dc61764769c14304e63822766cb8f02be37c41a28eb9864e1df275bc2f50ce93a9613882249cbf2b843dc438d9dbe0e32668c28f21511c6e2cb859b20450b1e16390b3064214c435085b50b3e3f3472f8cb5017a05841a28bf5051a1c6c6684e5f858e42cc19085311f9a316c2da8c391c1217244e840f58b7a3ddc07a812a9c7b165481a4e278bba2b526f8c4a513a23e5425f454582c212fa146c0fd02560a342a249d194c21ee625289d08cd302343dc400d801a19a25c0c00d170132060068c809b5700348284beb801a2faa626c00d1899369e00690f89aeb003483a4c5b801a316a65bc00d196d35b60068ed298ff003463f4c8b801a322a269c00d09a5357e00690a295f7003457d4d5d801a3c0269ec00d1dc10a7e006829e9a4300348374d07801a41aa67ec00d1f6927ce00689f299c3003475c4c9b801a3bba64ac00d208d27c600689f098af003471e4c3b801a3f6a601c00d18052fd60068d0697cb003461d4b8d801a32525acc00d18ad272e00689ca949f0034527431f801a0c7a572c00d1ea1275e00689d695c3003477b45e9801a17a23bec00d0ef92b7e0068fc88e5700343954add801a37c2214c00d08512b6e0068f0295b300347724acd801a3bca565c00d1d492b260068eb6958f00346d54a95801a397a530c00d1c4d297e0068d6c817b003405e4a5d801a357a018c00d006129660068d5c94531b2435f4a2584fe16d41958ecc93d3157c36849d1801a27424decd7d1ad600724bac6950f1125ae722851c91f7130c2d7903c841b078c106465f83c6197a15ec2bd02411e6676187988f4f076c5d147a38abe38123d0c5a504fa42a216cc12505b107fe0ff8fd1049a176a3c0c4d117190b1e16388848cc712ac73343638aae410a163c3630a621e0442e82c71116128c73386628e3715ac2954663902e20bc44787fb210e369a163c3630a6242cc3c0885d1116003417785b5058e071c63f83170b3e1c6c4de8a2904f6198c56c87878aae358a331c1e305fe197435786631e1d1c6e00682ef0b6a0b1c0e38c7f062e1c6c22984a31cce211c13d88870fc6223c2d98125098a1b0432e8ef08e37114c2da82c7038e003417785b518fe1c6c423478186c614c43a9c55f1d310dd61ba8f0e8ea33fdc76b471b801a0c9c18b815f0cc2048c6d546e18b7a0b1a355c55f014208aa1bac3750d75198e0c4896a85fb13141f7845306e23e4c7b186e10d260bf4796439387de0e4a1b1c363110514de0068c811a0e407a1b1c88911160d8c38d87510f0213142f787a11596178454a875311f6049429b8455159114de29b8d610ac61aac3508b510cc60c5c7788a248f030d8c4474753801a16d43d4856118721df23a8ca6114be29642f78a5c8e371d4c56683630e921c6c56d85ef15c51c6e3a883630e920dc42e683ef0f5e0e4c2ba87868b9b17745724301862e0c021b1c3630b1a164c2cb859b0a622874295856b21e6372438d835f0bc5162e092808d1801149e015900e86c70d8c2e885270a5613448798d990b15149e1b185cf0ba2149c2dd84d10ad643cc2ed85419b320b021b1c5411b3214c41fb83630a56162e2cf85b50b3a15ac7aa90290d4115062a08c250a5515062c585cd0b3e1a842a085d28b9b162c293836d8b760db22c5c24d0b1617342ac8d751f391d4e56385dd15891d462ee8adc8e932b842ee8ade8b1738142e9858b0a9615ac2934747851a09fc08644d9801a1362399c56b1a411cbe2b785da83e700341908fcd20a240bc7e285951e0607cc81a472d8576092a394c00d010604540188d5d0e4b0dec5fa471f801a04144f440f981f2047a38dc4d10ab2154c5c18f548e2b25d45ac4711876633d227ec4c709f90dce1a683728e17156c383c4a30da11bfe6de8d3c80ab2dfc6548ce103ae2e9a006c055001a1cca00fc4951b95003600f800d01770b4400940638766326a00fc00d05a21c4403185dd003d018e00682d100c61c4479d870a80cb0e642b28be480c71ccc38f82a9001a0b446bd849108fa1c5438d845100c6147c88987251f2e1cb2031c00d05a235ec248871b0e5e1c5405d806500c63cfc39486ff0e4a446c7a2872d0ae6159467e46ff86de130c86b4061811a))) (q (q (ReplayFast.packedGroup 6 0xbfe22885b505de27c46bd91371f2e0bfc28f8da70e4e22641c48c81087e0da40b08d2c85ff0acc2958c7f119a41ac18b84fd05fe214c561884889fb217c561886885ff09ec7b681e305fe13f432e4f6d8fe2450441044fd8d221ad427e465f916a20744268863098e159432f471d9fd60bbc2da89f1226e212c38e886118fe0c5c3ff8f6d114e147c8a088a89edb16d4177871d18fe35ec89b84dd0a56369c1c4889519022e3421f836b1a5b0d240738d2c8f770dbc7b687ba9fd7224445688b9226e27c4228886b10ae09ec2d98f971192147c83588cf1fd6227a7abcf57075e2f128a0c4c70aca17b289fc5d905813cf643e90c91e79360e153804f1b0544f651f84bf12870cec4a1513b849215ca89cc5bb147e31fc5c684bea19323547fcc2ef00252f365e683b31a65348e1b78ff91a452aa627a8aa89e7b21f40bc88d4939713cc27889cb054d31f663e8530992313cc2954c7d88e23cf2466cf3d033644ba0bcc2ef02f235ea1f2c2ef0b9616dc2c984a1022e4324368417991a61244455817907ca22dc447889d119a2b0e21f9134881b10fc1e1c36907850f96835852a82f31244455851f118e0bbc28f849122720e2489b8ac3096a0d241a18c9107ca0c840bc82c7178a04b46738c7d0fd622744048135087e07342065139892244dc6d3c4a305de147c2db84910b4a35f44f88501038e166c2cc8c7f1b4e320422480d90bb20b0472283c7084d44de17785a504fa16e45f990a701e603b47c982cb0b3a1424505513586d20e641e151338e42120c38b5033921e049459240a39bb6028c22484be9fa312043cc4cbf810e020c1154bcf8b8640cc3754bc9997e1aea5d8c5951fa21bec2ed4aa197922f3c29a8bb093af066c39d8f3d054e0de41c289d68db71b6c550428b898a37920f4c28b03d2440e81d8312a11b15743684d1d8ab63daa329c4a10ca60dfc2238e8308b612fc68e83fd084d40461c18f68a0132aa479e4ff783163e02554d079054d2a9612d89cc953b2aa43cc8a9c94ab429c13f8d911f3e067c77749b1838626d24cec107020233824aecdd904962efa48cc91912ba06244ce489b93622aa4552900914a913f67f4889f09fa226a389c0c50e263fda7b4c1030216322a11ac0c104693b961908ee4937b12ac4de40d381a6440a08dc0c102353a760688e9c80070324001435786ae4042694c27d1a51303603e8c0c8df70c1437d42c385863da264dc31f19353776176908c8bdb16c42f64d5780ae377257dc5a515f52fce13e8bf2846b00f46ab40cf819e08d2898cfcf11a13a762198e9c9aeb415c6ba4c8b8e76322a61dcfcd187513f62d784fca25f014472e512d88a240ca895c8610902218a894c5930e35055e6a08d1f02ae3262893c5dd212944961ac912380a20e427a8c5bb1ea128862ee8a20a24316741ac846f1985447e8898be6945b0dbc5164f5189a63d4288dc45521752b3623e84be95470cb45664aa195462a82889c3771e0543f623a90f988b63c0a86bc15f094a03bc0a150a3891e428a7bacf750b39428e17a8d6c9ab3215c16e880a944335644b082dd1441250e0b0894292af17844ab5095a1fa22e251fc44b17ca331c52e45ab8b5616b451f509184ee285a217c37f085d3c562638f148d03131c1f7853c8b5316a43404f2988a63ca2653cca70fe528f6153810513ad140615390990a0104de09181368cbf09ec32f453d84f614f2340c5ab0b5a28f2205c6810815127e13d849ea117157c741508785ea3af283cc37d20eb0a04781506f8bbe1fe2835c5a120b7156c6b150518246022c0a14ef384f23bca4bace0f12ea192a823ceb114120b3a821cecb203540f6115822701b2029259fc5bd06563eb44c08b3ea0531e3c087457d8b7a15f24adcbf502c20d1246ec8dd128204944ad50238b7a30c42ed8253059d40864fd883d07de28126fbcdf71249407e4c284811311403e1a18a95097d3fde26684cf1e053fb62c882ce8c7f18fc25f43158b7a3eb437e83149fb7047c1644fcf9152120445a4ae586ee2b927e4c02f1f6b006c0d240a7802e029a7cad09120f13e4e13e82e905913e1673582ca9ea329642ce4f479eee3b546f390948d8b1b1441c4f458b4629644f94f3f865e02f2214c01b08512cfe13e8b3f059d3cee24188009e07042c7814f2d850a422c1874f238ba212fa2a2ca5d0a8a02f2727c285063a393c7bb4f03820600c218ac28506560b3c758811f062a00ac7214f0194ba12fa55bc5dd0bbe2ada77bceb1059d15c62b880bc93d727ac50d4ef388a2416c2324ef181b219d2777c0ef021d370622a8dc08cc3049422a86609da706241ba4ecd894627a26b6c15f171e35b274bc56d017925ae4b58e969c7b09ec6f8c1e3093d35860bf81fc944b0cac5128b3f9d622cfa69cc2df105d0c2e19085bd06162d42695c4c51a550c2e1858ed49a57421c2704d098d4a358229ec1e30a791a9e09284550d4d222e13b8c0a893f0fbc22a81251e8e127a3a4cd0905391a9e3538f22858f34ac16390b30a621d2425084911af60b4444587e315ba2174417888711121fec0c58455024a3fb47034add86423f342da8321196a02f40b08add097d34ae16390b30a620bbc5b74add868a039c5308add1c7a32d2618c5730bb530be35886bd20412d762dd8daa9397166c08b47a38b76134c2ce4749a166) (ReplayFast.packedGroup 6 0xcf619e80e30b4a171425d8f930ba63dbc6eb85551cca14ac2688f551c8a154a460ce651a9901a60058069118214c429790a703360d146d489438ad63532460c2ef069101a60058eff1182125c298806909ea39547228bd71e9d23061778d7b0f660bbc3dd8eff0016171452a88c112862a842ec8d4c954314ac2b58bec94ab16942ac851a941b38547ec83449397272c7a58b9903a233024e5cce3217e32aa4bdc051205125965cc8cd3076e333a466c051071d231e26286768cab19545d5489d809e363c2ce8beb099a069232accf7077a33fa2f1c4f514a907ee23e8e8d03f6272a2e6c5cd17520ed45d245cd87720f0467c41db941a076c0e781d31785076e5d581db19c514d64bd8baa89f72eac67d83b719fd0fae68b8d1507662ee20ccccdd0766337a005c7cf0015019632a8bb28017002c19983eb00ca066486385310a5e002c89789651cba006c208817883330664298852f033e13b429a43eb85a21f4c79e419980ca1d720bcc5cd15c50196005849705de05e40cc8e21214e44bc72e801b0092178c0e18065074e13ec1fc880907d6223a2f1c8c70332125c1778e5d00360a9c2cc8e21113a1ecc1a08161179a178a463c49705de23342958ac3113b066424b82ef1cba006c15385950b32166c71085a50bb22fc20ccc19909e6125c1778b9c8333125c17787bb033217144608183113a14aa2f1ce650bc5227624b847d0016369c44e48c185de425c13e82cb0592429c0d2851f1415066625a8198913b22ac46388c11ffa22720ccc49705de17140cc834904d2125c177810f004a32021f5c65707d6227252ad03f071d28c62ee89929287375c6ec8340913300b400d810e8e2b3134807400b801622642e0852f0ed61c2c38a84c9214e335429784970dc63dac2e889430b76169417484bf1cc611341a280b70bb206fc6988e6893fb16941508f749393177440545118a2242a24bdccf7076633ea44cc00b0ed6170429784c9092e1694466889914aa071c38a82a71cba25942cd8595003601447b585d1097e31341a083a3227d1c56005876b033e170429784c90a6b16941b2c5bb2051059e1a583650a1a1c540b3853503962a8238acbd91a16272438a81cd13fa339a4bbc5dd1461127e2ee8df71312262c4708951093e25e23ddc12104fa360a208c3a317ad0bfe2df8f848017002c298852f05fe0b442d287bb054e36442cd859512ca397424b8411119a005402880491ac23b1c2e884bf189a2af4413497387d6059c29a81cb12f5259615385950b3613242d28e5d002a006c02883a31a3a398c1a48341196e0b023ddc00b0a620bfc16884f30f761b4425883488f77002c29884f309ea37e40348d8111261eec46b48998b4a2262034c5310e16398a005c7cf00150196385852a80170bfc1688ba7054e39cc6c88595181e14ac159800b18fe0c9c2b9403383b607640e98ca08017431c56184dd06660bfc16882a7050239cc0e190c705220b0c37d8e5d0e16006c0198051009213ec25a83a707f601a4005816707d6072c4bb896512f201944b9406997b201a227dce63097a0d22005cb9317362d4c5c38b97172213ec0054535972a2e6c29a8b8898232e4c5cb83af1721303e5d390c7181e17645614bb397662ea2607c2ff05a2397400d8e73218e0a9c2cc85950b3616945618bf19cb6178a5ecc1d903a632b464f853519512e9e17f82d1174e16dc2e58bd9096a0d225ecc2ff05a22e9c2db85cb15860bfc5d385d905a216dc2e5851f17b21ecc25d86d1043e2f7e151850097b3147c2db82d117b22f7c5f6c5010b320a047da85e297bf087c16885b70b9612b43684bd985a216946ec85090f1e2fca3abc7571e1d2ece5d183af17492e9e17f82d10a5613cc5cecd7b095a3812388c4bb0ba5195e0e986558caa0ef41db8cf28cab1c4467c462d98420ef460f44d7976e2fb429a8be885cf2eec1d78bbc82cf2e745d340ad81920562034c2e70caa195c31685f709ae01a472980ad181e2fc40b38c1093972ecc5ef853517b10f961de83b318bd079617f83e51a5a272c69d847d054a042c08b845d08b6165c2c9880d0f9e0ba429785311a9e34740f28ed30746398c0958cc9104e2d547099036999311f41df83b91d1a075c6644ed3822e164c3e78d3517ad34ee2508c2b985614c2696c2ff07ca272c69382e90b4a14bc29884c91a5a0a947b48d1d11da0a847318d3b0b26116c23580fd104e2af470983a3206d384e6da8d689a7716ec2ce4d2785fe0f943e789cb0a5e14c46968d270a2234d62d28d31854242a2693cbd709920a842dd8d269a5b1284615c4f10da1272e69684a10da21694297853113961c2c27984e9097a0a9c1a483430b3616548398c2b058134b625087cf0da214bc298870b1ea613c42798bcb054e3644722850d050207f40858d0b01561c544504bcb9a623d5c7b08bca9a1734ec69a85351a150f9624883e4979b375c70a8e13054d2b0e25a87b28cbf16641b242ff85fe11f43ae841085ff0bfc32f889291332fcc2df878e8cbf197c17f853120d61eee45788bb1142231421f83691fd20fbc7f3471d979a34ba32fc2ff11ad13f612e8ed285ff3fac177913713e216d417f82c7119a147c0e38c7f062e223442387fb2282217217fcfeb0e3a0bfc17785b513e244dc3908c7f062e13f428f87bb116513f629588cd0cbd)) (q (ReplayFast.packedGroup 6 0x2a9e59e8afd14a62c8c4ec8915165e38f45494aa18aca19da54ec73b19c1295652e8acc947b321c64484be835735a40d585da8e5f07dc6d4872e945f2764516c5e1137128ae2f08a9e882715643d9855100360fda036cfbf009242047538424800b304c6168b6118462ffc0028c34806f00dc036435986b2104a2eac5d507ee152a4e2c4db1acd270657b8b1d21062c2244dc89b154d26fe2ee85df0af62a7455b49738ad616ec84f85da92cf177452549178b7613446b3416d8aae3a0a031c16d192e0ef4031490186e23a2c7c448fda12a235a460d0ab183600dc5b0489d889612fa3ddc163097d1d76085875c8d4f22743dd86a6913b34fc5e883b91a811eee1df83b117a5197e2cd865e816b2f2c05a80648f674124113424fa17a1554527824e8f2b111c2ab8d808ebb296488f46a797aa0ecc6a1465591aa1fbc45d88c510da232c45086a7104d17162738ed106e22bda2a9c909160a29e45748677160114665838dc5164913662688b4289af0894116855920c9127e51e81930e3d11ce2b28f1487cb1774492406980d219521dbcdd120350e3e2d280ff020a0a84670859c86fb398c25f437b91920dbc4564349877a0edc68d42f3805a0e3a0bcc2f305de0d240bc855b173905e600582f306920bbc1bd8ebd0cea091c70c800b02f20bcc1a482ef021204141bd86750956399c75e8247054603fc5c785a515c23b342e28e57113a0d84213437b85de3af433a8247171e12ac7338a3d1b220a9c0178a1f0d563b8c6d7826e8693002c17985a5094a0dec517810506910dee005810501fe0bcc0bc82ef0cea12945c785a506920a8c2e9821f0ac2136424885c50cea12942e9859d043e3f2422f434985de19d40af8d91054e1ea41398ee320350bce00581790212125a0bcc75d001636ec298800b02be12943858e63089a036c86b814302ef3d0c6e8400b8f9e002a0b3c27f015740ec7cf400b8156059c1778d3b001502ae055800b02ce0ba41798281005e0bbc298852f032e353c38984cf217a13dc2e88179069211d42c9888906f641b407e837d02ee0c4c449885d0bba28ac56289bf11fa38f456a437d8302384c28e437b82ce0bbc29884cf032e13dc2e8800b08ea164c297828105d234d425f833b02c2079462c8ff083cb06045c0851c8157059c17982ef0156065c29840ab8016059c055847305de30aa055c2f3050200bc00c816705de0ba400585310a5e3dac6a78713217a174405581e5069211d41fd837b02ee144c62c8bd71cc603f4189837d07ca33245aa8dd287cb2af41f28bdd176e135c5f48b6113822e621f2ce8d03ae1e54411437d945a2af4491849f122d0dee0b382ef1ed61744005834908ea0bcc0178531217a14bc6a784e9050206041d185930a3a03f4709434982ce0bbc00582f30a5e0a042d2846b1f450cce2ee899085e7002c08181670dc60bbc2d2852f02160a847a841e582ce0b4419981e51e79059e3e78166855b415c55490bc82cf002c0b382ad0a6215545b542ad82ce002c3d9852b0aaa12847024167855a388400587bb15420a9c0b3907909421b441408f0306f615820b3c2ad02ce23041a441678f760ab47108aa1054e165463f832704de036405f800b1b22166c08b837d07ca12441408f0303fa1664298852f09ba1c4c1fc82f30ff6059c44742f380161eec1568e211b220a9c2cd811706fa0f942ca8aa1092214c438983f909ba14bc63f832704de036405f82811e0607f42cc82f31016059c46942f380161eec1568e211b220a9c2cd811706fa0f942ca8aa1092214c438983f909ba14bc63f832704de036405f85d9175e0a0478181fd0b3204842a9851902ce1fd42ee82f312e5230600582a70c5b166c25a81168aa717742a9451994aa20221f2c4bd0a310df615682a70b36165471085a5179a396c1a0436586ca2e82179c2f305561fbc4508827011a18b2179c967120229ac4e28af103c6049462040b585560bcc1f280b4855b1eec00582ad11822a841be800b055a11c42d28d7891830ab427a800b055a11c476b8530855b002c15688c095433b140e348c1822e164c2e584a11181295642a82dd11a90ab600584a10b4a0ab4517c4f30ba5230629884f30da114661a182470a3102d605a8b6c86fb065c1be8f028f77002c3dd84a11ea6230486385308caf195c6084a2d9e7620324f8c5dd1ab11eee3dd819b0a5523062488c7c8f77002c0cd85310f6716dc5b445538666349c79e42c1974a0ec45d1406980d22ea41df8cf480d30f041dd8ba280171f3c00582c10a6201a485e908f0a5e16942dd897a858301a48538e210016169417790c7054e364489785c50b36166472e90bd002a006c29587b3097605847b78e9705822fc472283411566154a160cf55058238541a047b380d2002c177912f217a14ac72e801b218e0a9c2cc859b0b8a38842d287b30ad62fc21b2cce9076e33b20cfce450a1a2ed2034c7bb09da067c2d2806906ca14ba034c9f100d11eee00585a50a6214ac26885b7009e40a2388ca2d145d0cf64e4880c80d3002c03487110a6214bc0cb819b067a0cec4a18cc703ed0cf603487110a6213cc0cd81970016423c297833d0ad615346d483408e230bbc6bd80690b4a1eec27987108f770bbc00584bb1ede2f7a19ec00b067e038c77f88c10a6214ac2db87bb067a172a460c19b1181) (ReplayFast.packedGroup 6 0x3b3401082510eb605e429081eb0f310ab6156890308aa2412128cecd0b76169426885590ad643cc7f88a1d0a8107ae010875b02f2123c2508f2f049d008e3ac81eb04a2008c40688d513ea235c46585ab11d213f447b45ab898a22ec462886d10b216cc3e8425180461d640f587af0bba16ac6ac909511a6170c37586b311923c3c0c482508f5f07ac2ee857b1ab242544c287c5179d1e664f884170dd6177435986a311a61e6446d87ae8f332a24819910a80470084011852102f11d6601181eb00421bc62dd856b0bb613440e381790b4a2e340f8802f0742283473441f189a216ec7ad872f03e23e74015845e833f067c29844d98de2136451646f193b22a4c48a8b3d15822cbc0f1812504b631da26cc25d0bc223e452b8abf0eb22ad20f5c021094213640f54653891e194a0f5c6f103d600842dd81ab025a097c13682f711b21d7646b87d70bc226e455f825d03c6340212fc26d124e26544a988e304be26343acc1e3024a31da0f5c1eb00411bc601084a10eb613660bc81c705b3123c127d13d227107ae2dd856b03d6093c2b58e611fe212840bc8a3f171a2dda127c5bb0ad63fc42688973066214c428e824d074213620f5c555176a1e042908e44804300840f5875d0f32093c76682d911a91b0e3aa8a29202d0b6643689f50502234426382d90f92290216cc27b035e131c6fa856511ad0086294824f03d61e6416c81790eba252476685a913ae0b443ac87ed0042182c2e186eb0d1e1e246e28a3a80431b0c898802108a6242a361c5c30dd61bc434786c30f1237145899017162d1fb689385dd0b52170c37586a316062c043f647598b521d642e186eb0d1e22ac6e2878916292526766912b0b5225244a58283129a253e2ee8a16929b0b742e186eb0de21b0c4a68a851d8629924a6d01710d5252e53a8a8714ce2a346aa8a7e929316a44eb82d10b861bac378868f0d8625244a587891b8a29ea4a5ca771422405c539494994ea1e2453f475d901a3f2c12782d91d9a07ac3cc8a310b5205e44a4875d131e19744a584510bba26224a5c27b05160dc43fe475d8eba25324a4ca3113ae0b447e1865d0f8a242c19947c588a61f12485c4c721761b062ee86eb212a105a32ec5dd13090b663cc81eb049e3b343ad828113ea242c16c86c1098e19745208a190f9323d45298a331542291232ec7d704f61972360caa9167519760d784c71bea1b042b2865d0f91242e3ad8b6a8f33093c23985288e77099c19f8f0088e71cec808819b00160bdc80442ad88a6114448542838bba29da0f5c2ad0b4a1e1c0f5828310da232c42c828113ea09ec561913109863794457837111410a0e0f585a50f0e0ab42d482830e5611cc30589f1128a1e644bb49458bba28da239d12708e60b744a289478bba25e24a2c5dd130a26246aa899088e709ec2e186eb0d1e11cc2ee89c1134e3f1a239c5dd0d1e2704581847315fd1cae2ee88c8850716943c384130eba0a0c5088a13142a355450742838b5216943c3872b05ba09d489582828ebb251c4a789491aaa2512141c2830b861bac3ae84530f3218642618a648ebb29cc3ae8a6c8e5716943c3912b0e560b4416e82a7128e252c4a281831ff91cae89585a90b4a1e1c2e185dd0dd629dc7618a6888271774544428394de29ec7e88a6283d716941278787055a15640cd84cb217a104c0f5828302f20de459c4283833642f439d89f905061cac29749f98336276a489c2a703263c0a156c24f055a14a23aec4551f8d11ce261911a855b40440cd800b05ee0ab2140c281148216bc52642818b6216cc58f4251938e44b44e6424f8a52093c1518250849f0944141824f004605e40e3859b05021cac5f3859909ee156c239424f85060a042cc85950b36169485e824f070a14ba385d0bd070614ba16cc75b14a22afc16c891284a314a40118179038e094415381970eba1c2c2d2889913f211ce58e8aa708e6235258ec9f1163927e6265855513f21edc6a28b4496d72dac4cb4b6d93da42f25a9c27b0515094612885288a33177428c489d9c0222746c24251854a169483582f704a22db40bc82d1163a2d4c8644b6d913241ac2658555217a2ce62ea897a84a305e437182a50b4a040c0858c090eba0e0c670855517ce164c0d58181038a39c412842d995222cb416c8b3884a309442ed4b6b8bc2258a5b0cac311952d4e55384738fde23444368859118a11cc4134b1d963a177447e4b1d8b52170c37586a30bba1fb43e988c307de227a580cb0d07de2b9a3f6c8ad118621ac72c87ec93f315546a68eff1b5235c41a2495792ae2612011c75b00452116265852888130f9c6cf87ba8693111c1fb433794a62c8c59e8b110f9209ec22885b3098a365217ecb350f2e288c54f8ab114ae2ad455f82db155616cc17e42e7887e102205ac5bb0ab2134488790f280c7018c05a884480c70b9c031833717950b9e4fc834905cd2bc65708d88938b226485389c486b30d6427b47d7a1c6295a3e4c91515262fec52990c3165d11ce13d812508e51e56251837f091e194c05187948f6f15442a5856f1df91d9e2de8fda8e831f5c3a0878d0ece1edc60287c895872164436827b15852b8e2528acd1d960eda562c9b914462aec54f8a570db62ad455f85b10d012b0e42c88a111a222ec45785b10986114479c4ab388aa38b2554c5e11575))))) (q (q (q (ReplayFast.packedGroup 6 0x32944b0449b8f361d0224cd05703e111ce2cb827d0b4a27ac5a081c088c7123c29744118f0a28ba12bc32f04ad0d6619782ce861b104416342db937e195213fcdf30433380c25f40a9815223b425f4047808e361c76041eba0de097a0efc2db0bc223f2055c8c507de2282005c00b04fe169405590350642077c0f5876d042f085c70441eb801602ac0ef832102f216940f584ab0bce35ac00e810902be3af422382d1159a232c20b86eb0d1e14620f5c00b04fe02ac6ce81df0642048c81a81791d8a1294084815f1c123af41218a55043207ac16888c3061a1bac20b8b3d1622126457e430d8d1e1a8c6e28b01093907ae0ef800b015605e41908e0904fe40d410c8fbd1d8a16943b6856102123edc2dd815f094a090c52a8d9d0246078411985dd13ea07ac23286930d1a1b1c6de849b165a3f5459442338bba203210cc00b01560c840ef85a50eda1554109c36d0a51077e005827f03be02aa0f3c1b5174a07245de41dfa07636720b8c4d112d5059e268856b1b2639a2055c00b0b4a02ac3b6816704fe276c4ae8ec502e2041410d8193061a03fc01885290b76357c1af85d90a3905c600585a50156059c13f89db1d8a3f2408481050e3e362c3918d8f0bae0c320b3c00b04fe02ac4ed85a509e61db2055c0ab0b4a35940ef800b04fe440c0f3816702e240c20f3c00b05ee1dba0efd06b0157002c13f9103015614f4109821904360a94027818308c61ccc3ad85a50b760d640f48473224a079c12582012052048477784c10d9e141c187800b11b214c413f8ec50b4a174c52e8aa3096212b446588d7046603a427082db00ce1aec406826103bd11ce13f8ec50b4a042c0818f5086b316942ae819b099211cc3c783588a8330bc787453da062002a29dca9f1f4a2aaa0f5cb0503d62ba224fca9f157e0fbc55a42339a3234cc6498d2f1a6e33bc6198c550466017421b8e9288c7002c17b8d910156066c29440ab80160bdc6c8827f220605c402785a50e4602ac2658463205235d42ce4463801609fc17b91031b22013c39181710156132c2aa85a5181222642ea42819b1e3a120f8c56f0179067e5a783448017067c00581f105020cdc199c15f07410a06005846303e107ae51c8b11161607ac58741f1833e002c5c781f105020cdc3be428180161694831876c83e3002c08481f1050228cc51c8a450c160ccc24c8a50866707c44d58a450016042451c893f0b4a1db42aa8f8b14910a0600581f1033e05e4084886d101a16943b683330ac2148413d89f50502231446a88d1098e42ec73c86bf07de405c57e43b7960a2c445858ae91c5a2c3a199c00b03e2067c0af84a502f22e3c08485a50eda1554378833314aa2d82199cc390ade085419941f1833e002c0f8815f076e002c0f884638bce14a21dbc337074304c456341f183e2067c00585a50eda2e3c08483a1066e1df43788560874307c429442158b22175c704821504e6006c5a1433382be435c1db41f1833e05e429081f085fb25f44c189711fbe25fa141c6eb0d1e37120f8c00b021216943b685550b52157417e828303e2259c1998fcf05ba105c375868f0bba269c23243338bba2c220f8c1f1066621544bb84c70c1617744d48a431ab2078c1f786ed082d0cce16e87d30bba269c48541f183e2177457341f1928a118c2ee84c715fe2c0c0f889c6850716943b685550aba0bf4141894f05ba17745408481082e1bac347878885fb3f0c19989470b520bf47e587c50b520f942ee89930d02262a17ec983123a24e44bf897d098e07c61f784550a79067e005819f0eb607c417e85bb11b20bdc2d2876d1d9a06ac6f083a085fb127c0058109033e1d6c17e449f8016067c3ad81f10b76236417b84a51ea609b40d583a18eba2daa0f8c52920d6002c17b8109033e1d6c2a087971589067e005810905ee169429d85bb09a215ac4b98e610a3a067c1d0849f03e115064eb852e8a77002c2d2876d09fb15542944421824a14ea1f4ced11d9e40520ffc17f03fd0cde1938cc685b309ec5fe41eb87de1b0a011d0110a5d00860f083e91ca9002e00582d903d600840118ecd04a202542a08421066e23542a988fd098a05e41288ecd07f213f42f788c489fb04b427e4541952229e45418a6b0bde2a2a005c0210046094476683f905b207ac4fa800b08420cdc0bc88d50aa63e3c2a08b108aa73b344504541898a04b44fa8f8f09fb1ef44848b050aa628fc09283ef0aea320a19bc541066d1086010802304a23b3416c809503d6232a04ac5bb0aba066c290908d1a9e3f8c0ff822b0f660254210400b93ea2a4453c8a6b1f1e2a2c290800b0fad0b66010802303d611cc25084fd08fa1d6416c85ab0f1a2cbc529891516462fec330478d80463b3401082510a8317842a045ab804212842d581788a83150451147598f9a2cd4127853089fb07ac0118ecd0042094423983f9025a13f43ac82d9165e294c48a8b23167a2bf4092845504f616cc2628db68eb307ac0118ecd004204b412883f908e613f416c8021025a008c1288ecd07f217843ac885511ea29145198a23024a0fbc0bc848f19091d66250802100460944766854102f2123c2d5c735049d150613d8a2b11f22ac455f8ab50b66131409284551b6d0b66250878d0fae0b640bc44fd96662a2c4888b2715ea04941f789b7190907ae0f591270046) (q (ReplayFast.packedGroup 6 0x3b7a106c20d09b3155424fc5a11811083617e9057041a0e161928b5112b607c21bcc3250b7a31fa185c3d91f51083617e85a1099642f482b85c1061608341c283790bd22d1419285bd01f22e0c167420d899615542978fe3041a15b478481f70aa10c2e2aa85a105fa1db41858f7685fb091416e82fd08e7177442b42fd88e60bf4122847d0eb6386c6b644738bba16b42e186eb048a20fc235c64507d9118e4ce908488bf15542d0876c881317744fd43b78bba27fa1c7c57f1b5a170a1b1d02d07d90bf617e8359848a044217ec75b048a177417e8383091e42f45f3857b089e164c2cb845d0a4242141ac83631e1a12842e082f50e290d8e2e08d5905ea043400c804313610d6649e89371322264c13b8d0f098e363217ec4a11ea627c417e42dd994e0b74171882885fb1774122857b10160bf432686f3054e170a17ec825107e3e4442b42e584f2285a16dc5dd054f43fc448425f899a133c38f42518b8214ba122c5c1004508367848bb483fb340c65981c919b1077e40282e510f1059e04b8e9a8047077c00585bd00460cac7d78ff10a1e411a011c02302ce077c00590e10efa2e3c3cf416783fa077c00590e1004608340b390991ba2013c6d781a5004e02f20b3c00b004609f407f81090b7a16943b681df03fa08342ab81ab0dc237848708dd11b5e183405e808308be406c2ce88df0a1212d40b3420d8b4a1db413e81090ac243842de84d1025e167429381f683fb077c2908023001609f42d2876d0b7a15740ef84c920d604143c78edd0212438424b8dd108be2b2482187b883bf14a40ef81970046002c2de827d0b4a1db4277859d054a39ac23941df80162cfc0ef41eb865630c20efc5290046077c2ae85a50ed9077e294800b0b7a008c2d2876d04fa04240ef85a508be13a42ce41df801616f401185a50eda155413e80ff023e408c1978105054e37442f384a5071e3384564844f02862b8c04581df004616943b68555001609f42de82a70bce042471081eb076e27f43eb86930c7a1b1c0fe8ac115762afc24f875483fb178488489d9041a2cf20f5c2d1082e1bac364868f13fa177c44d41df8046002c13e82a705a2042471085bd03be1bac20b8b6a83bf1a3c35189fd05f9059e04189cb02cd04be2688363025d060611f85271b9d059e55e8744814737a470184268047169400585bd004609f459f832b1f5e3ac416780fd1f0d02560c0859c8047002c2de827d0b4a008c0518095009e0a948148d830a123dfa04ac00b0b4a09f42de8023014607ac04a800b1c42028c01190a70b7a09f42d281670812077c2af8e390456027c04d810f04e203b41ac41df8016388401181df0b4a002c13e8023014602540b38e210e0e156c2de8e6b1efe0b448538409025a09b427084d904bd059e44c8d8b02cd02562d2800b04fa16f40518095004607ae44c81c19b163e1a097c4d10a32167204ac00b004607040978e7305a23884051809503be26fc4fa8b3511ae23542f0853a838304bc12880a2825f002c71080a30046429c2de827d0b4a04bc0e088991cd6362c7bf8edd05b5070628c8166825f36a40fe40a38046002c2de827d0b4a028c02782a5021e360c07990ca8147002c0518023025e16f413e85a50e0e156c4e2412f8016008c44c85bd04fa16946c588450b39028e01190a7014604bc0e08245016e0292097c00b0146008c85385bd04fa04bc20481eb0a51102650f81fd9cd60b3a0f5c55d207904be00585bd0b4a14a4265897b2179028e0058023214e318c0058e210b7a09f42d2812f01e603b41678f9903d603bc13680a283d7169400585bd025e21143c7412f825e14a20cdc72f03f904be01190a71132043c028855303fa002c710826d025e028e0f5875b09b1008e051908b0b4a002c13e80230852028c08184090326066c78144098b4a002c13e80230852042c08180a31c42104457d84d31e8a06ec87b83fb21b204b423684091812126c7ff875b0fae11ac2f088f912c62ad424f812508c511ae59e8997122a2cbc57e812507de118e5bf8c728823021c04180b301723a92204c0230216040c005827d0b4a11ac3d1819b823e34a43cf4023814614a40858103001616f413e85a500462a740cd90111916435489040a38216028c20487950a61102620485a50146042c25090070016169413e84290dc20fdc813812d184a1c8c3ad846313722ae447c8a9f12c6295c2088ab488c71f5c59a85e113b2265c48a8b2f15fa10460c4858a81471694005827d081210a425084630216040c76e83570aa61044051855b1f7d1046813800b0b7a040c2d2827d081210a42318edd06ae154c0d584c90dc214842ba90d9082214f478145758b4a13cc6044409881214a224dc89d0f9d1026835800b0b7a1694370846304fa4004081811f0216126c2ba835708b6154c811832f094214bc204879f14b915d62ce8117099633841c1853c8937409c00585bd0b4a1b84231827d2002040c08f810b0936165c1ab845b0aa606ac811832f0aea0a9436b89ea8aeb12841368abd0a5e1e14204874114b9154e82b8a5f2179126e00586e10b7a09f42d2859d0996126c6704463801609f4235848f08c63b74298445f804a00a422f42db85a2077c16d453da2661d02208c26d157a10420c0c18114b1146650e8c2489c3177c20b86eb0d661e142ee8769156e) (ReplayFast.packedGroup 6 0x14ec2d58c67052a2c845958a8f0dfe190a2d5c2792121071e2a781830bba068c2bd85ab0b8a215c13b8f8118ce192432686b70de6139c2e18371161a15ac39981c68b8b2c245258bc90b8916ae2ee8c0b1da209dc35c86bb146e1a5432683710b09162e2c5860b0b16177c2a781830fbe16ac13b8c670fd5177e2ef860b85ae1f7a2efc54f0306177c7c085dd0c921adc2738371120d177e478837109ce1ae434a908311e516ae2a785190345162e2ee88ee8b0307c479f8ec88aff13444f9454f8a9e1d6a2bec2771bc915d60c6808d182d153e2a78e21014e0b8e82982e31391153e4f880a68a9b3fec7be8474892f137424b412f8b7604ba254c17d1761120616a8ff688bb289401143f188b61c921f2d00d00450d8e0118ee0856702cc4ad429980921ca210ac3250af902a65c789d0814f029c10a80a908ba0a641348b51049217042548b8f0ef90a665a8856b049209bc18a80d909c1085605383251c1202a2109c5c10263008c17a40a784260c8405380a90262085477d845d05320c845f280850106406c6a542998a9e2fd2110c4e104421db210ac0a9014e084c19081310b82008c1148be48263056c61480970262406a109c0a90b8203d60119086814f029c07a85d90b82008c38c8f0d227616ec17a8c7e81eb08341f280a78b82083405480f50ac2029c0f9c5db0b121db207ac0a90b8203d4053c321175a008c27082f51de2029a07ac0230bb616243c984e1042a1db2054c20d042603d45a88563064a02a439582b303e617744a888e112f2264c4c488c71315084e10980f516a20c9405485c1004608340f985dd0532062c15983630f16437c3ea4363864a256c05e90e10a510ace2ac8385010e00543d94299864a2d440f985630eee27ec47789e7140a0e14092883d098a4102109c20d0e5507ce5ab8ed512b62e0207ac0a9041a07cc4c7821301ea177449e895111c225e414c8519132626244c584c508aa04941f88d08853326141f683710c920d8c35b858109bd084e2e080230b1507ce10681f30a9a16a40c585dd04260a6425082b30dd6105c23e82e510aa1f5459082770906302c163824f166d0b960c5903905ca319a159c18b0d66191478782b28533062c42b9039161a2be485a8a8e8427083405481f30a9a16a42ee818b0b820a6437584170426071e28c85c1038e0c5c24082791c0e302c321864b0cb21a5472890e913810a660c5829885673fdc42a41c79fe20acc0e3454d81ea02a2242c485071d104e4ad80bc87cb1704109c56b0a5107ce10680a90a9a03d42e085dd08261f2c58d8279038e0c5c8198dc11649071e0118bf50e3103d62e0892f0a7502a60e38b510ac60c940f980f5025a15d410983e52172063437585dd082e262c4a888e112f211f480f8125011a1284054421383e6071c1928b510ac603d42ba85c1041a177410985290b561cfc3b287c68427071c192820d0b82084a2bac5c100460834109857481eb2d4407a856b0afd15d641e84c50aea177c3668189126224cc49a86771255177e2a0875703c6278c1f789e48aeb267c47289a1134619dc4cd41c783e615d40e3845d0b5216ac2ef84a1025a0f9485c818d0dd6177420b895111c225e44c5847d011a0494054c0a91801177e1f2818d0bba26144a890b512f116ae19b820d0b8207cc2ee85ab0942209485c86eb082e11f42a285308b5707cc2e085dd031616ac85c86eb11fa105a240ca81090229da2d5c9c3135a42d44e345a98b82008c8294593831a222a2c5c5dd126d15d62e08321041a084c2b641f3841a07cc2a685750afe104c13c85dd13a62cc4579890f163637c4592457f864a0a147a380f48aeb08342a681f30b82008c2b6898f082617744e98b3115e6243c52390d31f22078c0468e3e8adb0c846da853b025600ac00b802d1f7a30ea2a9c48108a23dc229dc02305ea40ba0f9c20d0b8207cc192821283e708342a681f30a7612842e081c708ba0cdc1b68b8d05fa14c229dc53b0bba2c6c4ba8b0683e70c841b680f50b82008c17a81f28a9b170401185dd140d14ee5388a7d09020e3a10bce7f063a085c76a45198b461564604449f8316269224bc36b058d05ee0bd854c814f15b418f80a684ab09541a2428f851e392a22ec20d06731704294430f850a3bdc187420d841a1d6a191c1b503ce2e4a106c3390a42083217ec48f1e01083617e8325041a0bf4191913b16a10c8e704832286b33b547bb89810a750c8e19c82fd048a16841ac83830942123c5f385210b26165c2cd845d092e0c8c0868019002a282c780833b13d5125e19c835907062f9c2cd8521041a0bf4735902286730b6c10682fd0b42127c2a983250b7a2d441248497223a15cc1378f0d062a146406c833918fd125e24f85530b82125a254c5bd16ae326c6d54497894a057c24b837c867312a419c833f0286040488640a79ba2029c270456d82be12943d54553893e0bf412884c90aa6157413490851d3e08ac0438d0716a1154e12884c9093e083417e82450b420c945a88f0d192a143c1a182d1082e1bac32286a30b7e03e47378275052e17748108a011ab6281229ec78f11cd14ee6f382c4893f127c17e83251c11127e17e825106b20c945a884c90b4216fc07c849f0b7e143c167862d0689127e278849e8a3316fc37e8d690e363582277c77f1fad13860af84a521ae))) (q (q (ReplayFast.packedGroup 6 0x10a40e041bb83260b440e5827d05fe06ec2d284291e05064e0c980230395064e0c981cb05a216e413e82c9032e39ca0c9c1cb0b160624168819303be232a0c9c27d0b72064c08185c51ce50886505823f0d4101960328656832b1574267819509ed07562cf8f208397072c2e08292839716f421581d505a226bc2e58b6f05be125428f822121a2072c22b839908ba103422c445da0d6075222cc7fd0c3220c216fc801106a0b7c43a4457900e21ec16f883a88570b445a883250b7a00ac70e84ee85fb128417e41818a7216e45a88325030214ea162c0f90589075622b842b0312232c16881d488af14ac2158189003e232a215c18920b10d666fc83468607012c7c642218a021ffa0e5c2210ff501960e580648597293c21541898312008c0c484090e6a0b2a180c3590b7e393a165c1890527162c4d741898312020c0128015010a16e41688293021e12942e584b502850a4e2dc8b68844334e4437419384fa163c16481931ce5062616885b90b96125426e852b05260624110827d059603fc50d81bd837a11743be42218526062416885b90b9611f42cf8301060643442a9822108ae11943468dbd08d2116450244698316182a22cc9e7198a23ba181c2d10526062418085b90b96125426e852b08fa162c181845921c21df2181c45709ba0b44163845906de3e5c23486930d1a178435b865909be139c2c1818b11d620f44f090f50605115e229845111610c0616885b90b9612441bc850083130b442dc85cb09220624168830083130b442dc85cb0922125423e84dd08ae11cc2d6862d0312140422982c71a460dbc41a8f371eb9140641982df10e5115e16885b90b961244088429385a216e42e5849509ba14ac248829302f2115c739818305963afc4ab87c50ea21a4c35b84e71e1e0dbc4b742cb8b72172c13e84910b3e2fcc6c180f31f0e0b2a22bc5b90b961244180c27d09ba0d8c280429385a216e42e58491092a11f422b82931d7e0c0431687ff0ff6114c7cb88088603167c2a98221844219d2149c2d10b72172c24a84dd0a56124423e858b21a218b43ff87fb08a60dbc7cb84690d261a3435b86590bc2139c496895f052611641b6894111ba0c02239c55308e5115e16885b90b96124424a84dd0c7a43443ff85e1058e115c2ef463d8b72172c24a84dd03aa14aa316c803106e0b7c43b461985be21c2305c8b91de621aa2efcd2312b1127e2ef849f1249177e0c4818d126d163e13e83630b1d171650d86d71fb50d8e13e8e73020a03fc7158a1a8513166c14382891ff60d8c08645ad902a0b7c407458fa14e0b261648a0b1f090b2673582c88b170b441bc42c58b72167c7ca82c483ab2d44192850f0a7500ce0ea803283b31ff41b887fe806700cc88b8b8683ab07540e581d9173d11ae23587f10316203a015c02b050e1d9a2c4c6490c8618f432c821120a238322b6c0f91b62047a2a9c285063a37747bb453b8f5a3f5a29cc4911b9512e60c68d2a83d70a143bc8fb903d510b67228e870859120e799847488e719d475e8de309c111ae0c6901c88b316f41958f2c88af137448c44258abe087c2a744098b82008c17143b7810e43b21b1cae518ad0b9605084ab05ca050a16bc75b043b091400541ed843a07b2005c2dd001508760ad85570956354c64041ed85ae0d0a005c1ed0b46087400585c1137a0d8c27043618956157c78b8d531afa163c1b080a10f810d861908fb919f90b960778b1885af0c8416b80991dc90b5e25587c083e72fd437741ed801608740f980a10abe071c259867b03da13820f9c00b0b8207cc00e84e101323b9484341f3971e155c0f980990892373486b8b1883e73b940f881f2843b137400880a70016170410e8e7f043e3ada10ec00b09ba004405385c10439071e0e3826701510a0e0178f06843b057c25282f516be087433a41c782be2e3c0c7ce091e863ae2008c1a3014d002e00582dd00221d6a0c2c27b1051004600580108253111c251837f091e2f9c25f83611bb6109a005c5c1001500460e382d70b4600442af8c0880230a0c29985c10ada177414180110b560b9480c892480230a0c29985c10ada071c14182d709ba14cc32982c70bba0edc7e984c507fe1dd44d28a0102521dc44f38417220e078c13d86eb031e061430c86c908ae116422a853900223aaa1dbcfd313322774241842485af0edc0e383211f9a0b5c5bd8cb508250ede14183b708e640e432e82770b5a13142a985dd11710ede14184c508d60edc2d685dd13ce1024500446b8bba277a212c5c30dd624a43598ca4881309ec2a94283838e10242af8e83050617748938417071e1bac2358a3683db157c251873d0ba6163c0f64409838e0b5c26e90530812194c16384250bba2752212d0b90bba1bac5908483082d10260b681c6863f128c72085890b1e155c1908d9d206a3ee42ed8e890a8e2b840b08af1084a12e41a242d785060b5c89385dd071e271a16bd0b90d810a0e89385dd082e27fc1418a0483db07b47598edb063d071e26e85c100461d6c20481c70a760b5c2a7818312ee09dc2ee8c6715f114ee20481c70a760b5c2a781830bba23fc1b6831706422bbc6fe8a688a7710240e3853b05af0b5c4bb453b8a9e060c4bb82771816177457b44098812071e3ad82dd0b16414c2a781830bba17040e385a30942068c28c85d3043e) (ReplayFast.packedGroup 6 0x26d2051c0a3037506f628883a68373156c68841b599a20e8a0d9c447085d06ae41381e310d9069680982231ae506467d88eed1c760a7a025c04b0dca06920b3c43108021b620b2c03900d61ab40648c8e820b149c6c740a382ce059440a4087837a021c05181c903ce11dc5b240a3972611dc5b14087836a075c0e88c4280bf17242e380050a4a148c17782a1054a017c57680871c1618341f183dd016e1ee402185a51132429c77790290626130426d86990a92028c1568105100a1ffc40081b30ff904160c88105114e225443986691035041622881050bc221e44808870820b2324480889e810f0a8402f8aed0b92171c00285250a4616941f2900114ba1ee41f391250946429c44c912512f6390426d405f8b92001402f8105037e021a0b3c25d04b621fa043c05f02420a9415085c90b8e0014292852305de16940dc81bb01fe374425287a9038204140438763097e406c1398ecb13963afc0b381ab037a0984439887910fa21c436d8fa4837b0a4c23b8c4718922d9a0d5c1bd11a5059e45988a3116222dc2f78896810f1ea40e080ff0b4a05040b383e706ce44940ea80870f0e37844e581910356208440f881b1022204c41185af08a22d4a0dfc4a5113906f6456889f1d7623220dcc3c906be41b4081d00107cd017e09082a50b92171c00285250a460bbc2d282d11132429c0e18f25075606e4705860d1bd20f7402f80b7025a165c26084db0662135c35081f70ac6150c05181bd157a080c0dd8103032211dc0df825d0bc2341430e8c7a837f236c0ef8cf2837b1164412410383fa305408141b9800a148c2e3889907563c9485381c302420a9415085c90a4a0bbc2d28d8b0b3a130426d8787224a0f9c2258c89017239ec838872f0376272c0c881ab103e206c40c81b388a224020d5cb55040611dc0da41919172055e2f088748207208440885ed102502e60f886a0804f087c136400582f20bdc2e4817905ee06f400282a50542147c01382ff0206316428980b8825f427c35040b98b4a16dc3e7810921422f5c12580ff0f5202e420f844902ce2a8c7f840b98b4a02e4097856082070bfc28f81090b6e169485080ff0f9e1ea408181570892107c790808702ce2a8c5df41679ba212dc80d40878b4a1294720808703560f9472f416584b6098441241578b4a16dc3e781092142129408190a90f5204cc0bc91111c6a11342b080b3017e059c10080b91abe3b640f0851d0d4e158c0b287c302ae1394365880482cb272c214875e820742a45eb40b9844a025c2264027800a04240bc82f7037a16dc15085a50a3e42843e7826d1e4242a41b18e6317ad00163e78121054a06f40bc82f7000a3b1401380b9037e0cc4059841104e2147c386870f0e021c9c17d8704800b05e417b85c902f20bdc0de82a1054a048428f82df0b4a16dc081810b09a6167487c82c7218a11b423787cf05c2001488181e903de07d42b08ae1039500162d281030216134c2ce845b08da11bc87c87cf05e612fc1d1800508922b840dc81e4800b16942ce845b08da12fc1d1812d21f20594237810b0f9e13e40bc8291147a113405b80bf0662176c1b686a70ac631642b080950402078418c88c1139614d4002825f047a06cc31785ff0c56023c0c8813518d50c6621084290fee0c643fa442996f20cd418644218fc2216c43e8871084221da186ccc905260ec45dd42f3874612dc5eb42e182f2378417942df82f20bdc0de82a1054a048416f851f0b6e16948508899214e1f3c1b183e51b16245c81d83fd037e02f41d1830d0a16036c07280e70892303417089cb1182097c3e18c5d17ba352468f8d51028e43ea156c2ad0fca1fa448087e686c705e417b81bd05ff147c16342f386fa42946bb42df8a3e16dc2d288990f9e05e416382df094627a41368d8b0b3a14240dd89cb05c30b843af41cb97ae072c722842685bf169485088990f9e05e46c5830d0a16113484d8ff0837b06f40bc82f71d8a02e419885c70a56415c618425f993232741d98b84837b06f429541fb802e0bca0fcc0e11b3d072e6ed8be1204d06f60bc82f70b4a16d40e081bd05be0a8415290bd0852179c07f810504be322c2ce844f02f209b408281090f9e0ea41fc852706c63b2c22682ff016e07e42b981cb13962af448d89250856248a0e5c26d0ebe13940fd81bb0396098423f88ac86c71f3c1d48362848f091c350442985be0a94150817905ee06f42da81210b4a10a425b84571132362c2ce84e91ae5115e85e906b0f9e07041d4817909423da41be82ff0376272c22b887f1172233c41281df04b63e0a22bc45708b3178440a445784ba1784629829308ee21d2215c91f1c5a2482214c1bd07521f3c16f8bd720d60a9485e82fe86c72f5c17fc88f111a221c44488911566220a170c5e1115a11fc45c42df82f20bdc2da85a509d613d4150805122421e3c389860e85930ed45e0429383ce32f20efc857035e233a0e5c2611549070686d8e710d4106f60bc8e4c83771fe40c9c5e1101500fe01f871c831316f419284ee8227413c41340258226008c012851f0311009613e8193017202cc01282d118da3112089c42b03260b8400a802505a235ec24881128313064c0c48726832706ec0c981cb0a3e008a0ddc1930b7e072c13e82d103760d8c0de82fe8377072c0c985bf04fa169416882ff0376)) (q (ReplayFast.packedGroup 6 0x2ab430186050c4e199422080af1d69001e0038ce916920d4c1e581bc800f035460e805d19de023c676809319ce0b940478ced08660374646805d19de016474e86890d0e19c42ff809b000e0e6c0a9c47705ed026e06a8c1d01ba08ec646409381ba323406a8c1d00b2023c67680bf080e00f474e86890d0e19c433685ff1b660dcc0488c4b08c204cc3a1405d82a633a404d8c1d046a0c24673808f19da101c06f8cdb00b201746788dc30d0e17fc049405d80ba023c6768433080e0c0406e8c8d01be336c03d80cf0bfa024a184c3db04690c161ec84f5058d08d604d815319d202c660e8ba1011e33b42198059017e02c4344823519ce1104172c3ff08060a7e7848cea847702fc1798090846b10cc20384408137054c674808f19da035406c823119ce013411a803707b211c4149809b0bc508d60a9823119ce17c411a805907b2224211ac15301ae08c46738c8d01b2336c0478ced19d210cc02e80590aee33c41ec8301062e0cd406783470f2108c606b8c8d01b2336c06a8ba1011e33b4674843300ba016405f80b700723a4403584f90be217ec2fa86670cca08c42bb8cf10bb215cc6728533029208ec1a78cd70a8e33aa118c08f19da10cc02c80bf0889076e83b8ce50bb233c20a9cb49079e14441d440e1840208241028ca319ae014c39c40b180b217d46a34037974200cc01b8ca280e701640478ced017e11041ff8d9880b3023c676805919de0ed467483bb19ce0eb4743405981620eb483f8cf1011e33b421a80b1075a02fc1e38e4519ce33ac1d183bd01021004016801b174201cc06f80d5023e323466d8c1d1896024c11b8059028e1842058c3ad011e33b41b28ce9075e2abc67340938162366c651408f817e2d2407380db01ca038466d8c1d191a2e8403d803500ae054c678808f1ef601ac7298ca3075a0c1411a81db05ca33a43c1809309ea1ba42ff8cd7053e08c467584370c110b960a98cf101c22e8406d8c1d011e00d405f830900d5023e0a98cf101c2023c5d0823505c90c261d6907e846b0efc1dc8ce717ee33a2047c5f30bfe054c67880e11742036c60e803501ca32340738cdb017e08d4179808f1c66046c1008308863304ac63743138c0202c410082050613328c5ed8cd6846b33ac1848ce9079a33ac184823519d10c262f8815319e203845d0805701b6307403d80e5191a039c66d8437019e0c0211acceb0be617fc0a98cf101b630740738cdb0ff62fdc673823511210c160a483018bb2339217dce1f19c90bde7358c4a82a7054c172c4b319dd08d612e8e9482a702fc07380e101b630740728c8d05ca339c5d08035077e41a417b85f70c4e17cc2ff85f500ae336c05b8b4905f631bc09a8145046a046c048808f02a630f46758cd707fe080419a843b143a3bf46728ce9060a0d6c17fc3cd07490bee2f985ff0be2039c66d823701c22e8402b80db183a01ec0728c8d017e0bec067860719ca051c6258de71bbe04cc08d830919ad0bee05b80b3087610e46748ceb15c2366217bc5f30bfe336c6518e3305e704cc09a82e9a07631ba172c0e719b608dc0708ba100ae036c60e803500f6039464680bf1ef233a421d82e919de0ee483485f105ca181a174cf7919d210ec0738cdb046e03845d0805701b6307403d80bf07a60ba430485ff05e6024e01a84f50fb23f24100809307fe11c414942f380f62e8401a80331aad0ba60728c8d05cb05140a38c6f1d62312a065c6850c42032c0ac82610ec106ce21980cd08821a2433885f507390286766815f0142157c25181b305ca4412005c025001624ea0f1c279031a3c3c0f1837518ce1ac412c82d10cb240ac1a042e195b225b2010ce0f0c8636f432c8ea900423aba16fc279030e3ecc12e858885a7009442c429f881e41f471d8eed15d50a4e27a8388810f021c4e5426988e22c62133c5e1107d097e00c8e6c84b7173427d413fa04a154c09f85a10a5104fe09f85d3204a154c27e413f9eee04fc7bb812b0b9e0a1457680fd002e00b42bf85530a523ddc82a831d0256005c18085cf050a2bb407e802d0afe0ba454c85530e160442113c22702f220bc3da8025108d089e4e78025215a2552111cdc71c1d080e1768378830306044fb817904be2a5a0fec2eb0009060656a825f152e088c513818105da07f20c0cad50406097c54b8223144e096c56785a10bba060456b422395aa089c4dd822304060a4c5684227844e389c56b422795aa080c568822715a6131c14f8267062e296c11185650bda25a2113c25f152e0a7c133831704b62b3c2ae8a5b04ee088c1018ad112d2368c32886450cb60a54728818303c2353411382690931099e12f8a9704ce0acc3d280b884cf097c54b825b159e099c1698f52853f097c54b825b159e0c8414f89bb1ea60ab413382d389620d12133cad504be2a5c1018267186217742da8ad6855b1dec7ee429f84062b441118ad5052725a4148c25d035e18d47c8425f8bc22b5212dc4dd040614aa11ec18b1fc218ec32386af1f66160c5b841718ab2412c1258170844725a401282d5144d080e56a82c70a3e07f62ee8ad683eb0cac2ed41e992ca33341e083b51725079e01282d3105242dc3f941e5971632f41dc8cc083bf438405e4075802a01d20ebc02505a501be064806e8397009451088d8837f050c0778ea0825f316409740338066) (ReplayFast.packedGroup 6 0x1240998001006a1074057805707ae2e8202bcce9169203240aa86250bea015c6518fc11ef60ee466d8cef0df208e202bc41d1692069201ac003183a0504252803517420f6c25f4035800630740a08c8d027a31bc0a2813319da03440aa86250bea00045a480351f82328c373876c809b0ffc20c81bd088100d60338003183a050403d40038266000c673804d1742015c646803519da01ec0564035806a31bc02b8c8d009a2e840018ce716920214677847107a608e420d84f10711021604280c10266000404880af19d20ee46a385f30bee17fc31381550292339456c8a9519ae046c66d40af878a1132048cb490bd500d602b8c8d009a2e8401a80c10006339c099800117c6189431185f50bfe351c04883ad07fe113403dc4a5097e0f1c1b24057809a000c67381330276057c63782f7096e2e84060805700f633b406180af086610c46748ceb07923912061cced174203042fe85f11dd6351c67583ad1c8a0d92057c14b0c26186c3038ded024e08bc18d82a905f20cc4672404d809a02bc0018ce707b612940a884be815f000c1eb8ce6807b0f5c676400380060304061804d1741000e0998001015e33bc7358c4b007a0f841e8807919da33a41d68433000500f601e8367026600045d08c3719da12f464690b10c4a188c2fa85ff1a8e02443c183ff1c2102fe63783bf186e351c67685f70c4e2f8c25b8c8c815f0bdc23e80af08ee33a401e8367011604cc5a480bf07fe024430186272162323425b87871b2e109a05fcd6d019635ec5fc88a0815f11f46b6803d026602fc3398603015e024467480cb87fe10146cc8cea817f04cc30b862701d642c4637813b191902be1a683b1007a36cc1cf839b06a233b427c80af087633ac25b8cf1191a30fc100826b19b608140d88cd681630d4c1d540ad81a200d46a385f30bfe024477583ff053d026e5d080938086001a047c00107fe101c0528c1c8103148c1d5407f87b2339a03ec4eb0f1d01ce0a9805907ee33aa037c60d174101767228cea80b30ee436e8d46809b3804646403b822204340798474806f0f7c6764031886a2d64678400780023612001c4071c2e2ab2000c00100b2023c05f8031191a00ec0018ce7006e2e840b285f70c4e05540018ce700b2023c0188037174205942fd86650bee189c0008c8d007633b405f8007183a036466d80d302b2026c67840078062001c6468001026a32c46374037800e00c4646800101aa307401b813518de2ebc0218746800f000c67380010062323401d8059011e33b405f8133000e04cc0018ce7000200c4646803b00b2023c05f8ba11bfe059201bc00319ce00040188c8d007601640478ced017e001e06f80d519b630742038aad0c06181431386651b8633c42ec82fa8007000c5d0800700062e8406a8c1d0062323417980031742035460e80010062323401d808f19da3ad43148665009a00dc1a9835519d233ac2018e9c809b023c6768031191a000401d8eb50c4617fc0018ba101aa307406f8cdb017e30fc048807308060d54675403b8292051c67282c3189500de06a8c1d000216542cd80b3169200ec65180f11a19000e0188c8d011e33b40378c4b006e33bc0018e4919d1000e23b8002806f00c4646806f1896051c03380570002023c67680bf078e33a421980b101b2013466d80370bea01fc66b817d00ba020403e8ceb18de03ec6ae405d80ce00c464683c719d202c406c8cdb00ae01bc6258147011e33b4219804d006e17d404981da806f019c000808f19da00dc0b984f500b9024e0338031191a0f1c67480b101b2336c0478ced0866015c02c80cf0be20c1401b406f800203dc08f403180de339c05980b715b6336c5658c1d01ba2e8400085950b3601640478ced1692351c2f8863901c20ffc2018ceb06aa0fec29980f100a200c45f5817d194605a466b4073800202dc0598201041208146518cd702e6014c56f81f680df02cc05b8adb19b62b2c60e80dd174200042ca859b00b2023c67680bf1692101c30082010412328c078804f17d638941a584dd0cd5017615181a6800f0f6c677400180ba33bc0038ba10126307406b8c8d011e33b406c8cdb00ae016405f807319d210cc0378cf1046e15dc0698c270d0a000430381451b7231ba037c08f19da01cc67484330126307402e8cef000e2e8406b8c8d01b2336c02c80ad20d201bc000830100ae052406780ca815b024c60e80d7191a036466d80bf0bee189c2ec8f1919c901ce0398e4919cd01ce0038ba10126307406b8c8d011e33b406c8cdb00b208c40b285f70bf6189c33280d302ce33c46758073015e02b404dc3350601024e11a8ce7013602cc05b8093191a2b6c66d8007174201746778059011e33b46a386010be217ec1008209040a199c3328ca319ae110c7568cf10a66151c1a78cea846b026c05980b70126323456d8cdb000e2e84070c05901c218020dec43119d5026e05980b70126323456d8cdb000e2e8402c808f19da0ffc201840719d6339c7478533013633c421a82370aee351c2f886790ad1026e1ff808f19da100c675840719ce3a3c20a853f1692174a049c007174200d402c808f19da41a42f985ff0126339c172823a8127001c5d0803500b241a42f985ff011e33b41798aac800f035406e8c1d191a0bcc06a8c1d011e33b40038ce7080e03746468059017e)))) (q (q (ReplayFast.packedGroup 6 0x7e41c8059003e00dc0248833017e20a4052882f06d620ac13d83ff106a16cc25085190922071c2a6883d089e0a2a052c0491066148c41f883b0986146441e8837106a159483040498b6a031c052401f80b220ac3f988390182030c0648833101e0dc402484e70ac61ac435e8f2b107a15ac41d80ab003e20a2060c0590182015c29540c190721fcc060883f105e0dac21f84e70d721a0c28c883d200a20da052c5b508c2029402b883a819301642da8839018620cc063c0a50a4620ea061c0590b6a20ac3f98839017e124c29188290b9620ec13d82d10b6206bc7688dfb0d62193c34582b1040e11e441a40c180b202fc41485b51072203c01b80c1105e124c291883f0b9620ec12e82d1035e18cc76840c1806e203c0d18059017e16d42d18709075a1284248827f107e14ac12e833700fe06d405e81e501ce12fa05fc709040502be1ff80af0ef23eb45a88553107a07842b188410a82060c2a740af9052087442087f3015a0dac41784930942071c56e40ad86421a842b180ab1076433c41e8393106d02ae80a8ecf1eb1029626183711f121ac434580a510560c842ed8563015a02ac41440ad8ef23eb44d9883c814b1c240568379107e0bb405240ad898620a42d8827b0bca114441a40aba02a1fca052c5dd1081026e1c184a1091e013c01d409385720472048c889111e0fbc441408f81562352044c04f1f75021626386a88107228477c87ee80430494010403788d600da03fc161066e02f203dc5e11059000e0a1909d01b6000a03cc02505ba21040d4885880e701040df40398b4215ac19b85bb007101c62e08b6d041901be19082ac80d743bc10640678892373202ec36b05cd0166829884080af20cc28f8839106a20bc2da845108fe015c4188f8f1a4620f4235856b204a05c202bc59f094635f42358d2280930124419883b106a015c41585af08a2080441f85e108d620b46fd8b510309015e3508321009b099c4164049906620d4100846b1a4600f6291882e807313242aa89430f022e0c7ce8efd219a44a201bc81f1072061c4024035994232bc65c8119188d00c61378be51ce9005e5b98c6503a231a2003c12b025a005c0168c3a8007107c8448eca800300f46748b49000200b407880f300060bfc676400381262e84000803d19d200dc6738b49000e10d428a8cf0800300dc673803519de000400183ad077e01e45d04003809a31bc018809b191a00dc67380350006000401c85f70c4e2f8c60e808300923eac052810f021a0fc483a8912806300dc6738035000600045a484b7096233b40478e01174200c40038c1d086a3eac0528cf11d9a1b945c0905f09060a62026c037006a000c07e812d022e0444087804f1b2100e601c9068807b00dc673803519de000c1d8803d08c2128423a80f3009a312c23b84890d36184c0758318809b00f42508037006a11d4079811e807b000c0008057007a30747d5804d189603b47668114809b015c000803519de00dc67383b1072a11dc0c08447201500f602b803519de00dc67383b1007a33b4223804d189611dc0c040578002000c0528c1d007a33b401a8cef009a312c23b84b7191a0ba430a8be2809b00f4676803519de00dc67380030e862e8425b8de7191a0bcc05f403d806a33bc01b8ce70762000c0008433011e031c003844117421a2403886711b66312a01bc03519de000c7248ce9006e33b46898c1d009a33ac01e8ba102a6016201ec0370079013601b8ced1c9233a401a8cef07ae2e841dc803719da0f5c5d08355081e000c6898c1d1c9233a46a385f70d3e013423083d51985013601a8cef09120bda01bce4919d200d4677800300020ed401b86890bea015c675804d183a351c037404d8832029201bce4919d2013402e803519de0ed4219805101262e840668037088230741ff8d47072217dc34f84f50a9e054c245405d8006226202bc03519de0ed4338815306a1013601a80030002015c016835507e233ac74f8c1d080600c40268ba080af1184674803519de0ed40018001009a2e8406680570d1217d434e8d471f82123460e8ca30b82029427a837f0a61015e066803519de0ed42198037088230741ff8072809b33a401a8cef076a054c1ee8180806300d467783c11a8e17ec33285f70c4e17cc2ff80c10006110421a843119e233ac0958089062631bc66d8be30062323201bc0031a2633b400080a5006a33bc06683c1009900d601a803700ce015c673805108e20d4c37a8cc30946156c216405780ae019c01a80010c1a2e84003843100b9019e1e78034806f00dc02bc4b319d900de0008003014a128c7d58035087a00dc24784711c6d00de0008003014a128c7d589e9022100d6000860d174233a401a84b319da0d9421980cd000e339c238803707fe06cc22084f90d1217d46a38fc1183a328c21184a309ea38142964037800e339c066800300023a7c6618c1d06aa351c67585fb0806419a01acce9006e00043068ba1086601fc003c003011e1ab431886d8800704cc0018c1d0092050409e8c8d18de051401a8ce700ae33b406881550c4a17d435680071741015e01a8ce7000630740a08c8d027a31bc0a2813300022d2402b8ba1007203240aa86250bea01ac1d683bf19de113420f823880af000c60e8049000239f400083e3089900d60018c1d0282323409e8c6f028a) (q (ReplayFast.packedGroup 6 0x73c3d340f381e20aac5b383b318a103c60cc8b9e81d70fac00081d1178903567469118819f05b432940c7994a007a054c4a1222643f2048c0cf0152007c063886701e600f404880d50316218443485230042348c43140d5818e219c387803d03163b4435d864d0902080c42140c790d6031c436870f0bc2216c292802102f2218c01e809110c211fc28f82030a4a0084431886907320ea400f8843038202340d780010b9233ea048c03d0122219c063886d10d6178442d84a11ea614e440988430a3e007c069886881230244067c86d018f17744354091807a02a400f870f0a72024443188651086217c22a80ab1e9221a2054c85b0bc221aa048c18b0e1e12842488b6f0a72218c432884308aa09dc06088fb004244f4434408d85aa007a037c8751a4621ca010c2c71e62224c2cf808d111e1c5c26588910bc221bc2da851f02f2223401e801f0042205c06988470b020bb419280b70589008644885e110de0234447845f0fc605e401e8889044e01bc28c885d00422212046c091108e007c448808d102e3d3c2f0886f058e05e401e80d30a3e2232048c8911e9e14cc2f0886f058e0c941768dcb0a3e2d4489d84b5068d02367a787172166080c42382c70aba3d3c448801f0b3e14cc6b180910a3e1b0c446407d9e160832019c033003d01460288fa7021a01f47cd407b816e0cbc2c0902280bb36ec0af86f70285007e19e801f0ffe023402e88070a461fec23f880080bb023423e805d0b960b4406380eb100a007c0ec87ff0ffa03c401e90c10d721aec34a864d0b09017606380eb100a007c0ec87ff01e200f42d385b70b72201c40087f5098611442be401f901603ac40280c70ffa01ec19e801f100e02a42d1808d08fa03c401e85e10a461fe43fd84a115ba0dac400854d10061fdc2cd805d215e202405a80368153023423e80c70ffa03c4075880505a201e488a801f100d01ee405808d08fa031c2ee85e1101a1fe42da81c71872057c03d80a91e85023606387fd01e203ac402808d00f2035429180ce81ab03c404680d500f20b4406387fd007a03ac40287010ff60dac07b85b7222a36ac24887f70ffe044478e8537006d03de07880790ffa03ac40280cf900e130c6d2801f0ffd02364e4880d018e1ff4078803d019e1f6c088808d0922202c2f087f90942146456e8803101203143fb408d81e2044407586d30fb61ff401e88050fe200dc813808d1836123c23887fb06d615d2067c9c9101a031c078803d01d6033c01b829d0c96193434a81930ff203c401e870104061fd413b859f0ffa03ac402876d1002200c7b184550ffe161c0838491100e01a48678560819f06ec4e4880d018e03c401e80eb100a033c3ff81d91e3e09e413b87f70aa61fd2067c491038d031e0dd89c9101a031c3a987f0818f272440685b50b3e03dc3808201018e1fdc19086a1063e033c6da40c793922034078803d04f20be40758805031a08042da88031002115447d84b9100e2024291856b018e155c1d1878081ef03dc331833c81ef03ac40280f7003a1fdc07887f11012078c01e40f7901617740ea880c81e303c40c987f901e73fe40bc40f1848a2032076c4a51ea503ae40582330a4a03ac403880320d61ff4405880108aa1fec21f839907861ffc71684d9101103ae40585dd0a3e203200fc8011016200c22a8e2d10122dbc16885e10ff20bbc00f85190a721fc42c987f481c344742ae8ee9163213da06bc58d2251035601287be81a70b54148409381ee024a068c00b130d033e146812c8087010c24d40cd8b221752065c31d1daa04fc10b8e091f7a07bc18a40c98b6a07aa01cc56b0b762d6c01c40c78ad60fd2062c3ef024a383c3218dbd0939030e0c5830681830dac0c5816b090102fe36f8dbb1a423822057c29d0536009413b8858815b031410640a5804a08740e5407b88fa041c034cdbb1d96138202cc32102be0d147e68dbb015234841be824306521a84851403d807a20e402bc0570ab63a6402c405780ae20e401ed053007a210202bc83f00ae20c42ee88410a4a20bc21f851f00d2029403d883b105e1fcc384883507520e641928327038233e47018a610645029641885dd108201a4292882f087e147c41d87f30d42158c41a85af0a061afc35a868f0daa3fa42bc883304ba12847a9880e80d3147c41d87f3035a06bc414807b05da062202bc07b0bba2104292807709ea13cc28f883b105e1fcc3848057105206bc5a580a518b638142e484af00d102962ee88410a3e149441784f500ee015c5a587f3107620a40d784f3106210fc2d080a5092220cc89a8834814b20ac417876d0fba20dc096812516ea31c41df8c7480af00946e582ed075201362598bca807b013400fc4dd0b3e1fcc01e883b003e20c4052856300ae0bb441490150d7e1acc7888d65101d015e052856300ae20bc3f9803d1076130c3848c5b1af620ac2498835106616bc22882d910520c94015c189005608fa052c4dd00ae20bc00f883100261a8419d8762807b00f402bc4dd0e120eb4052883b00ae007c41880ab894e0cdc248807f15c212fa052c4f9075a41ea024c6a1065e0cac3be401f90720ffc00f8049108201e410e80a71f5a2d4409f818303c2158c2a0883c8093007c19087f31072154c35088290ac6012401b80ad06d620bc29183e91075012605780491065) (ReplayFast.packedGroup 6 0x114c46240978f2e220426e8023007a1cd4190813f10b209dc04b811301d60b44605836d11a103ae3cb80811101030e32386af1f023b441688b5d11a1025e19081f31a4a025c0f840c183162032000c03d003e0bd4000898102f6070a05fc5dd107e15ec3a440ab8846406c077826881370ad43504095802a43aa040c15f1f8901be0f4825b039207344e582c9064501a60fa81fe80b70a5441f40318cbe17a2004c0810745000e6bd8003094200c43e780091b96048400f805b067e3814034851f07520704648808680d300c46bd805b0dc601fc295405b80d235ec00184a10062372c02d82ef097e0df422680b700de036c1598f530bb2153429580d7049605ba037c003094212fc018805b089a02dc6bd80091b9604843e7806905de01641be801f00de147c0e28087153217e2037c003094200c402d859f1af600246e581210f9e01a4177805906fa007c2a681a3143a021c0e08add1b92401a034c003020e057c250803100b60df40e38f4300d1000e01880c1094a057c6dd805b0b3e1db41be800301de05da018cd7b05de00c4252804389420442018cd7b05de010c25f844b0a4a00c40d1905d1c0a087c5f283448063026c03780430012372c6bd81210a46007c2e38095010e1b8c01840959b96025204dc043043100c602184bf089635ec39d803080df010c25f844b00b63842021c52502be35ec19f8dcb00120484291801f05de010c7d3825f0da6070c040808680b7167c2518d7d1af6128c177859f0136016c72081290221016e6bd809b05de04440378d7b013641ac25182ef00b600ec00a80ab0a55016e251859f00b501be05f806f1b9635ec00484a30242007c25f833b067e05846f980871806094c35040bf9af6026c1778058813741ac04d8dbb0a5616dc5c78c3915c101f60f1809080df35ec177906b034501b62cf85b52001002600f8dcb1af60b44004851f00da01bc1b3884d00fa22ca037cd7b00de002428f86410a461f3c1778fa700da06041688dcb01d602fc42688b304ee030c1d983bf0746333a075c00900da147c0c588b2817f2e645c883b107462e4a004c0bf0a4a35ec05f82ef05a2372c1d6803d109a22d445980091171037601e8223012103066bd82ef022102fe1d48dcb109a22d40d781c1030202fc3e78064817f35ec16882ef007a01bc6e5884d07da192435b88b506ce138c4598d7b05de167c08885c7070e0142052c4d10a1a36642a5409b82be1d8a037c09b00de148c45a409b9af60bbc1688dcb0136198c05280a989563812052c55f0ab600f4426881d11661e7445b409b830201bc6bd82ef1b9622d428f803d109a225c06088b280fb09dc061406f8b3e13e403e806f0a5615743b6406f80da372c0374095a1b6067a03ec06d038e149403e882500da14946bd81c71b960b441d6807d1022002440f407d9af60b446e5807d01a602547d989ef04ea2144048823d03c240d204ac0d30c921adc788885080fb215c7c886490d6e3c44464406f91722134069881c801306bc13b85b10986062c5b886b10d76193c3458637055e0ac427f820703ba053c120856704c60022036cd7b05de00f2000c1af05aa0002032c53505820efc1dc8cf280bf436c5a7834080b33e9c1d1402f838e00ba013c2db00b2009c3954059a24e194c250800508fa01f4027809b1ea61d6c017c4a1000a016403440278fa6177415382d7224e128426e847d0ca600bc2a7805f004e1d6c002905d049d017e002883e805f11f43ad832516a2057c05f402785ae16f426e91270b4600142e080a508fa153c0c1804f18ce00ec13a827906ee0a0407e8faf0121004e7d3806c800b004c1528023002600142e482ef05d6170401384610942042409081fd075a033c01787bb1c060f541e6805f17ce287402a80651d8a1d1439b874f0e96301c3a64065804e004c01181fd0b6a0bbc2e48109094200bc3dd83d517ce165c08582a1000a16941708094805f008c01380130b9207f429180cf075a0bac0908461000a170405980b701520bf40178d7701ba0eac1fb801f00ab272c1918087090e1a6c337835100a9017e011801305de39ec71186a0809b230c025c5e110ed009e009802305d6017a002c02300260bac0e085230009004e0138e73004635ec00980270f9e00945b785b502320b1c07b87a10099009e0118b6f1af616d42d28065009e0a8c0258027205203cc88184ed09761c8c10d86d0804f012c762802700ca0a8c01185b50b4a2dbc082818300261f3c0bc811d02421ea407f871f09e642a469e8fc9058e3b3400f80eb021a03c4037826106f5012e03280230b6a16945b781051af612d407984a50f5203fc2798dd10096050a079c02700ca013c01180130f9e05e408e85b502422dbc6bd85a5113240a408784ed03f60b1c1d184b300c5009e0328023002605e46bd85a5004e146a032c02300261f3c0bc811d16de35ec6c880f31d9a03ec7318ee70d4212b483f908d058e0e2403240fb8046004c0bc87cf023a00ca079c023002605e43e7811d04da00ca037c06f10f103c61f580f101e603ea092c249048d0476011812f12ba364208dc1af0b92000208cc02305d6147c13e85b50b4a065c276822113d504560e48b9081ef169413e90a080cb2f2c032801e81d703dc075410d8e22125c1b48a3481f70aac62740f781ee2eec0e98cdc81ef))) (q (q (ReplayFast.packedGroup 6 0x179c00889ed0ab6170427b8303212614ba008c5bd000e156c2f385bb0b22170400285d7002213dc297909305ea0d62008c5bb000e0e041284007800e2e3c0af801117ea063a008c007000a0344008807d064e0c84199407d8b82001c07a8007000a00941928b51171e057c704801d01062fd41d08010800f001c03e9025067101f610e872a801700140678110800f0ce4003876b000a01f4192821d004e0204329800b0119016e13a85dd00b501f62dd85db000a01f403f82b30ae101fe114905d084a32fa03ec005066e1dac068807d00fe009c17e84170dd6177441f808b093e3d9203ec0050129001e03e8007207636d2003c321011e001c6d5408f85a201f400283211f9a0c7c008407d80fa0ce2046c5dd011720fc1c78b068103001401386c50101020e12482548103153c0c1805c80fb0cdc1908fcd0825017600284170dd61774322805d107d003e007801e80d716a402f86eb0c8a0094835820d03060a7202fc75b00be1774012857b0b8611f40139095054e00145a884a1019e15bc00890570a89017e2ee8731004a15ec2e18385004d015e2d0853c807f009415f803e805f065485e8a1e801f0014171803d00ae0094168800f0a3e02ec113859f05aa214c42b8b6f109621341cc840d20b62122007c2d5004a21440eb80bb058e00bc0c582d11af611f416a8025001e1244425400f804a0c84421827906de003a02bc2d505a5012e2e48bca8057012c002802b00ae280a015c003009622f428f802b117e200c42781c1011a046a025c8c30bc2007c0258005007a229443b805f004a0b54427405f80be062c001847d0d2d012e461804b0922000a02fc05f118501860358061041a13341fe90dc80bf017c2ee800080bf17844448877092a000a015c32516a20bb4015405d8b56016a003c5bb0b6a14a42da800120d60d042dd85bd0686057c071805f00ba029c1f98e29000e01f42588f5280fb038c2dd859100ba00141378dd504922df41fc83ab004e12dc25a814c80c306e4106405d800a01e4017c00503ce16d41688025000a007c01e82d50e1a31fa011c00505e100765a883250b7a3b5409f82851f722e0415983148003008c00e8001005e020402e8083104e023c030803d204e30640c3880c80bb000400e808f118a22843cb888111aa1cd402e84a100fa232c26288d70116123c45d8455049e38b4468408b80420dac33f910081033e9c1fd407d89423d4a02ec8c5003a228401787ef00c2000446a87971102008c01e88af00ba232c03c855d018a024404b86470d220fb414b846710b209d41b3831d1eee3b5427b90f11302379c7f6405d915e008c00e88a10002235401e80c11ee500be01788d7003a2284030800111aa008c01e88c500ba22bc03e808111a214848788021104e007c1b4843f04ba061c65d8e63199502062298e2c80fb231402e88af08a6000400e808f11ae1e5c440815f094a228446a80230e6a0d9c03e8f291c5a1a94468869108f611f4127407d86ce00846d08ff51fe63fbc33e405d80020074047802f11ae1e5c44084a511422354011807d06ce0e0c0108ff50cfa36f435e80a10eaa048c46884c9020209a4070805c80fb00bc00e8061000223543cb888100461cd4231899d09ee041c03e81ab09c209cc7048675062e0b4406e407d8102032c17a402f8f2e220400e88a1119601f4083808b06d6224c247802e8117000446a88cb0f2e22040af84a5003a228404780af0286022c7b340af8002232c46a812301421ec435240a180020074047849d118901f646587971102057c252801d1142000446a88af06e201f40458143024623142338dbf1fc901f600e88cb114222bc1b888a100022314047840b08cd00763cb888100022354011803d015e0284413906b1196007403e40a18bce028429840af8046030c00088d520d6232c011803d104e044c05786490d6e031a061d08b0221018600088d500c2232c0c18023007a3c9c05740618306008c01e80610c8e02ba030c061012f157446286a5000241ac740808f1cee22ba030c6a50b42060c00088d50f2e22044138097012241ac45080610eda057c061808b2036048c4628f1b1175030e3cb888102be18ec10882591e85018645088270c76187c3cb88810fde020c030813904b205447a14097904e18ec00088d511ae060c105825d1019000604b8001119615542d080230086174a04bc00108be232a000c7971102008c01e873509ba000404b885901a602441908fdd0226030c30f863b063e008c26e8113104e1e5c44083210fde00f44508083041e01840f08259062204dc7a140d3812e216400087ef01a615ac2dd85db062e231433088ba81a7008c01e809710b209dc468801f00f23d3204bc7971102008c01e8025204a04fc468809104f23d3440640018f2e2204011803d012e024413c8001004a40944688f4d003d0006011803d11ae2164000882701d62344069880c81d70004413809701221e5c44088d700461cd42b585bb0bb60c5c07585d117ca00f40ad801f00f20b7a075c5bb0f2e220419b813100461cd400081ed1142137408980971cfe411487988af03ee3bf450e837102fe37ac5a3400182621e5c4408735000216ec29b40018f2e22042ac8e7f115e216404b809100461cd446885b101d622841b0815b03e20002075c4c3004600f413c83711bca) (ReplayFast.packedGroup 6 0x149401084f51baa147c1d380a301a9001e0038009001612bc02d400b800e001400e8d7b004a002c350800920ba16d46f78e7b004e2974001824d04ae0bc2013c04f034e013406b852a804b001c00484af01da007427a819d000a00ea005c009095e3d4c2ec8009095e002c00e80071c6235ec00185b5000a41741418b4d023e009429585710892025c013802b072e400a015c1170221009e630802b009e086c61d4025800e00746bd800500120a0c381905d000616d42918a5d07aa0d242b7804f0061002e25b8009800e0014005800d05060022006c51f0a4a0ea2005c025000e00742da80050052014c27a905d0506069c0ba817300160eb40068088801700740128029000e014c27a8005050616d40d3817520ba0084005800d0721002e013800a80532f5c1f38020804b001c00e85b5000a38a40228d7f097e128404781a70a4a01da00ec007092a01dc2598495003a0ea428f8007092a0074002828307450076003801d00b6128c24a80210922001c00782930095007600385b50922023c24a8021003a0094007804a804b0e2402981fb0946157c165401d800e1254010800f09ea012a003c025003a124424a8005000e00567a083a2800f007424a8021000a001c00a800f0922039c06f804b1b4209a200ec007002a036407380e301be02cc09287b917c212fc79184a104560074292852300520eac89183e68053128444c401d9e462f8400e83a91d0e00e200ec021097e12845f0800521ca2f5a00ac007024a00540018270802b001c25684950042124400e8015005201d41d1806b0716003c226804a803b049405e40078b6a00cc11282e10066014403181f9000e112c03d8033076e018c6bd8003016e089400282f100b203243be80070896018c0198225016e35ec03d800500060bc402c852b019203942da802f0d4215cc00e90bc805f14ac002801d005d01662da8059010201e42ec872d01ae01a203cc5b50d42141428780791cdd016614382b514120db4721400780c635ec00180b7076e00cc11280050f720bc4003807f0aba15640418523004201645eb40838b6a032429584a9011901fe03183b7016e1ee401980071af6001400182f100f6014411285b5007201fc1f3808d07560a247a0407f80420ea45eb407b80c600cc717855f0892001c6c04063896a011c01984b301d1011e24a87ce806700cc020c4a50942004a01cc523004216d45eb850d014a141c28986a101ae1bec01c403380d6011c24a8041092212cc03183891fc6147c11085c90065018e010800f00960ea42e485130065015e24a80210b6a001429581df0ae202f425a81210d420cdc196909f05e2022c0314047876e000c6bd807f016e011c00281df05e1011e1db807f016e01ec2da82e10d56011c04183f9013a03b46bd80030a56015c1e68031800a0214018405780ae12fa024c8a71e9a22a2023c3b70b6a01fc05b82e11af6000c002804706520bc2023c07b013a03b41db85b500fe02dc17086ab0092011c00f40498b6a001429181df0141011e023807b076e16d403f80b705c21aac04183f901da00442e0852b01620eb404280230092094c02ac08700aa225c45985ef116d01fe565904d0179019603289cb06460c3466483b1022901ee001800500fe344c06d8095075a113404f803a80630bc4018807a812b000c03f8021088e28f203fce47097d001e0018051097e429400380210b6a008c29180c906ae01fa028c5d10459001e01185b500a20cac7d780c90d4203f4003405180460eb42da822505c202dc7438d7b00a2135403c80950ad6143c2ec84a9059d025635082bb1ea9014613283ad044a3a1c4c0806f003d008e6bd80030045007604a805115c22f82003c00700390286003838c80d3001c0344051800e014204bc0070321023e0038104811b001c081408b800e06d2044c0071de90216003856c8107001c3b94081800e02d203fc00709ad01f6003897a80f3001c07c4071800e358a035c0071af9018600390a880bf001c0d0405d800e1e3a02dc0070dc9015e00382cc809b001c6c74039800e1672015c0070ba5009e0038f20802300440264025800e3592008c02b0021001e2cf80018002001c3ad401d850a145c1874019916a2a0459080851399004600080078022001c7a984a101da004e002811080230014003805d0bce00440128013003a00e403581b9004e0b8c20b86eb0c8a3cc42ee883f101616ac7d980188073001c26480250b82018429740138ab602b4253838700250096003805d0bce00140444011800e01742e0800500720044012805f16a21bac2b78b6d0c8a060c54c8f0500b60852008c01100ba001c82b85e7063d00460038011007201c200cc485138d00460038057099601742d080110032179c0028fa080af001c82b807900ae013c52c4057800e132c02e85e7000a00442ad805680f3001c26580110b420014751859c80bb004400385a1000a083400e807900ba155426587b7051e0fda02ec027000e007403c820d0306102402e407980d6001a00ec0111b5600741094011800e004410680051baa01fc0038011041a16f42e0800505ea02047e28eff00f201f2040c5d7068d01fe0038011041a13cc0038011041a057c2ca85c1000a375454c80790256367403e80cd153501f61068183000a2d1401380be8023001c2dd85910b82)) (q (ReplayFast.packedGroup 4 0x84144807c800f007c00686a11af6002c13280090b6a129400884b7178e05741708fad002e01bc04380210a4635ec00188750d42158c1688007000a00f439080b90bc2006200bc6a10a1e0072008c01f001a1a8400582650012000c00385b5000a12fc185826b1ade008401e80a303ca00dc0c3851f09d62074043825309e226042a88c30801b35ec15d800b057a0024001800704ca09b400f808702ae0092005cd7b000a000c17885b5001a002c01583a88017003400f8007000609b46bd800505e2002c00482d1002216d4292852300da166c13a8287056e024c15a82851dc6045c0cd8037007a024405180170092439c01a400d8036007c003800304da35ec00282f10016002400885b50b8200a400680210a4a148c223844b003a009c789856f010a0fe402a40278042112c63c808702ad006e6bd800500060bc42da80270036148c015c50d0136018200dc027000a0eac016801b06ba2432013c01f000e000c1368d7b000a0bc400580090b6a00a400680210a4a148c225801d004a31e4042856f1e25009613680871171007611081b718d900366bd800500060bc41d68065007e0aec15b80790a5642f4811400b9c02380c02084be8013001c2da8005153237540d184f5001200340148e290c7e017a004cd7f000e000c00281a304da) (ReplayFast.packedGroup 3 0x4007800b0012000c00384950042124400280150095002e023800280130024001849509220e242568f5e801300240058125016e000c2488007092a2fbc25684b5000a0034054855b00e6015a006c003096a001405580708017000c2488007092a2fbc25a85b5000a02f40048099001602ac79a867b06aa233413484cb00b9002e04c842700ce3d042ab83fc8013000c2488012800f12cc001c023001639247358005000e000c02180108007001c00686a1000a000c287825f047d000e6bd8003000e058c059800d0d422f1c25884b7003e002c13280090b6a0014167806f0b32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25728 : (runProg 6 (evenMask 217) (s25728,get4 s25728 0) p25728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h79 h84 h94 h111 h112 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2433 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u48 := (R u112 Z2454 112)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25728 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1076,(R (R Z5387 u107 107) u120 120),Z1076,Z1076⟩,⟨Z1925,Z6918,Z1925,Z1925⟩,Z3375⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4836 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1270 121),(R (R Z5556 u107 107) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,Z7379,Z2245,Z2245⟩,Z3675⟩,⟨⟨(R u74 Z473 74),Z5010,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5759 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2637 u52 52),Z7633,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨Z859,(R Z5151 u84 84),Z859,Z859⟩,⟨Z1750,Z6786,Z1750,Z1750⟩,(R u57 Z2945 57),(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4779 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1118,(R Z5440 u120 120),Z1118,Z1118⟩,⟨Z1968,Z6966,Z1968,Z1968⟩,Z3469⟩,⟨⟨Z293,(R (R Z4857 u12 12) u76 76),Z293,Z293⟩,⟨(R u74 Z1317 74),(R Z5608 u107 107),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7490,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3733⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z5068 u84 84),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R u127 Z1583 127),(R (R Z5811 u107 107) u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u116 Z2695 116),Z7713,(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R (R (R Z4016 u12 12) u76 76) u107 107)⟩,⟨⟨(R Z911 u84 84),(R Z5199 u107 107),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1794,Z6808,Z1794,Z1794⟩,(R u126 (R u121 Z2996 121) 126),Z4476⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4797 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1149 7),(R Z5479 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2052 u48 48),Z7176,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3548⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4879 u12 12) u76 76) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1378,(R Z5650 u120 120),Z1378,Z1378⟩,⟨Z2507,Z7518,Z2507,Z2507⟩,Z3787⟩,⟨⟨(R u74 Z689 74),(R Z5102 u84 84),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6002,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2749,Z7772,Z2749,Z2749⟩,Z4116⟩,⟨⟨(R Z966 u84 84),Z5264,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1836,Z6834,Z1836,Z1836⟩,Z3071,(R (R Z4612 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4816 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1200,Z5528,Z1200,Z1200⟩,⟨Z2136,Z7274,Z2136,Z2136⟩,Z3595⟩,⟨⟨(R u71 Z367 71),(R (R Z4918 u84 84) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1407,Z5696,Z1407,Z1407⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7582,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3839⟩,⟨⟨(R u112 Z804 112),(R (R Z5124 u84 84) u120 120),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u65 Z1703 65),Z6727,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2821 u120 120),(R Z4218 u107 107)⟩,⟨⟨Z1023,Z5327,Z1023,Z1023⟩,⟨Z1862,Z6864,Z1862,Z1862⟩,(R u64 (R u62 Z3279 62) 64),(R (R Z4738 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1088,(R Z5412 u120 120),Z1088,Z1088⟩,⟨(R (R Z1945 u46 46) u54 54),Z6922,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3384⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4841 u12 12) u76 76) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5574 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2264 u12 12) u48 48),Z7400,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3691⟩,⟨⟨(R u74 Z485 74),Z5019,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1487,(R Z5780 u120 120),Z1487,Z1487⟩,⟨(R u116 Z2643 116),Z7646,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨Z877,(R (R (R Z5162 u84 84) u107 107) u120 120),Z877,Z877⟩,⟨Z1759,Z6794,Z1759,Z1759⟩,(R u121 Z2949 121),Z4408⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4784 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1126 u94 94),(R Z5446 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1973,Z6978,Z1973,Z1973⟩,Z3475⟩,⟨⟨Z297,(R (R Z4863 u12 12) u76 76),Z297,Z297⟩,⟨Z1341,(R Z5614 u120 120),Z1341,Z1341⟩,⟨(R u126 Z2393 126),Z7495,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3739⟩,⟨⟨Z631,(R Z5073 u84 84),Z631,Z631⟩,⟨Z1590,(R Z5830 u109 109),Z1590,Z1590⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z7741,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨Z915,(R Z5219 u120 120),Z915,Z915⟩,⟨(R (R Z1816 u103 103) u107 107),Z6813,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,(R u57 Z3020 57),Z4498⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4802 u12 12) u76 76),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u71 Z1165 71),Z5497,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u112 Z2071 112),Z7216,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3568⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4891 u12 12) u76 76) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1390,(R Z5663 u107 107),Z1390,Z1390⟩,⟨(R u121 Z2535 121),Z7539,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3803⟩,⟨⟨(R u7 Z713 7),(R (R Z5106 u84 84) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6410,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2764,Z7799,Z2764,Z2764⟩,(R Z4130 u84 84)⟩,⟨⟨Z971,Z5275,Z971,Z971⟩,⟨(R u116 Z1847 116),Z6842,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u116 Z3117 116),(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4821 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1222,(R Z5539 u120 120),Z1222,Z1222⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z7309,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,Z3632⟩,⟨⟨Z386,Z4935,Z386,Z386⟩,⟨Z1421,Z5715,Z1421,Z1421⟩,⟨(R u116 Z2587 116),Z7590,(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3858⟩,⟨⟨(R u1 Z817 1),(R (R Z5129 u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1723,Z6754,Z1723,Z1723⟩,(R Z2849 u63 63),Z4254⟩,⟨⟨Z1054,Z5340,Z1054,Z1054⟩,⟨Z1871,Z6870,Z1871,Z1871⟩,Z3328,(R (R Z4745 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4769 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5421,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1953,Z6933,Z1953,Z1953⟩,Z3390⟩,⟨⟨Z269,(R (R (R Z4846 u12 12) u76 76) u120 120),Z269,Z269⟩,⟨Z1288,Z5582,Z1288,Z1288⟩,⟨(R u112 Z2280 112),Z7445,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3710⟩,⟨⟨(R (R u74 Z489 74) u76 76),Z5045,(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5786 u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u116 Z2647 116),Z7662,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R (R Z3998 u12 12) u76 76)⟩,⟨⟨Z885,(R (R Z5184 u84 84) u120 120),Z885,Z885⟩,⟨Z1763,Z6798,Z1763,Z1763⟩,(R u121 Z2955 121),Z4423⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4788 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1132 7),(R Z5461 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),Z6995,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3505⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z4868 u12 12) u76 76) u107 107) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1365,(R Z5623 u107 107),Z1365,Z1365⟩,⟨(R u112 (R u111 Z2484 111) 112),Z7502,(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,Z3775⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5077 u84 84),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1600 u79 79),(R Z5857 u120 120),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z7749,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩,(R (R (R Z4040 u12 12) u76 76) u120 120)⟩,⟨⟨Z938,Z5237,Z938,Z938⟩,⟨Z1820,Z6819,Z1820,Z1820⟩,(R u57 Z3033 57),Z4506⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4807 u12 12) u76 76),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u71 Z1172 71),Z5504,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),Z7241,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3574⟩,⟨⟨(R u7 Z343 7),(R (R Z4896 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1394,(R Z5675 u107 107),Z1394,Z1394⟩,⟨(R u121 Z2544 121),Z7553,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3818⟩,⟨⟨Z758,(R (R Z5112 u84 84) u120 120),Z758,Z758⟩,⟨(R u1 Z1672 1),Z6674,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2770 u125 125),Z7814,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4166 u84 84)⟩,⟨⟨Z976,(R Z5290 u109 109),Z976,Z976⟩,⟨Z1853,Z6848,Z1853,Z1853⟩,(R u126 Z3207 126),Z4704⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4827 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5545,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u74 Z2177 74),Z7324,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3645⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4956,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5730 u109 109),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u116 Z2598 116),Z7596,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3862⟩,⟨⟨(R u65 Z843 65),(R Z5138 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,Z6760,Z1729,Z1729⟩,(R u127 Z2869 127),(R Z4301 u120 120)⟩,⟨⟨Z1062,Z5348,Z1062,Z1062⟩,⟨Z1893,Z6902,Z1893,Z1893⟩,Z3351,(R (R (R Z4751 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4773 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,Z5429,Z1108,Z1108⟩,⟨Z1957,Z6953,Z1957,Z1957⟩,Z3428⟩,⟨⟨Z288,(R (R Z4853 u12 12) u76 76),Z288,Z288⟩,⟨(R (R Z1312 u10 10) u58 58),Z5594,(R (R Z1312 u10 10) u58 58),(R (R Z1312 u10 10) u58 58)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z7464,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3716⟩,⟨⟨(R Z514 u12 12),(R Z5060 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1554,(R (R Z5794 u107 107) u109 109),Z1554,Z1554⟩,⟨Z2656,Z7693,Z2656,Z2656⟩,(R (R Z4006 u12 12) u76 76)⟩,⟨⟨Z907,Z5193,Z907,Z907⟩,⟨Z1773,Z6802,Z1773,Z1773⟩,(R u121 Z2962 121),Z4454⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4793 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1141 7),Z5471,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z7011,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3517⟩,⟨⟨(R u71 Z325 71),(R (R (R (R Z4873 u12 12) u76 76) u107 107) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1370,Z5641,Z1370,Z1370⟩,⟨(R u112 Z2491 112),Z7513,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3782⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R Z5092 u84 84),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1637,Z5864,Z1637,Z1637⟩,⟨(R (R Z2741 u54 54) u61 61),Z7759,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4078⟩,⟨⟨Z956,Z5245,Z956,Z956⟩,⟨Z1827,Z6829,Z1827,Z1827⟩,(R u121 Z3048 121),(R Z4578 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4811 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1182,Z5522,Z1182,Z1182⟩,⟨(R u57 Z2099 57),Z7266,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3589⟩,⟨⟨(R u71 Z363 71),(R Z4904 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1399,(R Z5683 u109 109),Z1399,Z1399⟩,⟨(R u121 Z2551 121),Z7569,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3830⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z5118 u84 84) u107 107),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u65 Z1695 65),Z6723,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2807 126),Z4192⟩,⟨⟨Z984,(R Z5310 u120 120),Z984,Z984⟩,⟨(R u116 Z1858 116),Z6857,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u127 (R u111 Z3257 111) 127),(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4832 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u57 Z1242 57),Z5549,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2204,Z7333,Z2204,Z2204⟩,Z3661⟩,⟨⟨(R u65 Z428 65),Z4989,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R Z5747 u120 120),Z1447,Z1447⟩,⟨Z2613,Z7613,Z2613,Z2613⟩,Z3875⟩,⟨⟨(R u65 Z851 65),(R (R Z5145 u84 84) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1741,Z6779,Z1741,Z1741⟩,(R (R Z2901 u52 52) u54 54),Z4306⟩,⟨⟨Z1072,(R Z5360 u120 120),Z1072,Z1072⟩,⟨(R (R Z1921 u103 103) u109 109),Z6909,(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,Z3357,(R (R (R Z4755 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1077,(R Z5391 u109 109),Z1077,Z1077⟩,⟨Z1928,Z6919,Z1928,Z1928⟩,Z3376⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4838 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1271 121),(R Z5564 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2250,Z7383,Z2250,Z2250⟩,Z3677⟩,⟨⟨(R u74 Z476 74),(R Z5012 u107 107),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5765 u109 109) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2638 u52 52),Z7634,(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R (R Z3982 u12 12) u76 76)⟩,⟨⟨Z864,(R Z5153 u84 84),Z864,Z864⟩,⟨Z1752,Z6788,Z1752,Z1752⟩,(R u57 Z2946 57),(R Z4360 u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4780 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1121,Z5441,Z1121,Z1121⟩,⟨Z1969,Z6967,Z1969,Z1969⟩,Z3470⟩,⟨⟨Z294,(R (R (R Z4859 u12 12) u76 76) u107 107),Z294,Z294⟩,⟨(R u74 Z1322 74),(R Z5609 u109 109),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z7491,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3735⟩,⟨⟨Z599,(R Z5069 u84 84),Z599,Z599⟩,⟨Z1584,(R (R Z5814 u107 107) u120 120),Z1584,Z1584⟩,⟨(R u116 Z2700 116),Z7714,(R u116 Z2700 116),(R u116 Z2700 116)⟩,(R (R (R Z4018 u12 12) u76 76) u109 109)⟩,⟨⟨(R Z912 u84 84),(R Z5200 u109 109),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R (R Z1813 u103 103) u107 107),Z6810,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4799 u12 12) u76 76),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u71 Z1158 71),(R (R Z5485 u109 109) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2053,Z7202,Z2053,Z2053⟩,Z3563⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z4880 u12 12) u76 76) u109 109) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1379,Z5659,Z1379,Z1379⟩,⟨(R u57 Z2509 57),Z7525,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3789⟩,⟨⟨(R Z702 u94 94),(R Z5103 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6010,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2757,Z7778,Z2757,Z2757⟩,(R Z4122 u84 84)⟩,⟨⟨(R Z967 u84 84),(R Z5265 u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1839 u52 52),Z6835,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R (R Z3095 u52 52) u58 58),(R Z4626 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1201,(R Z5534 u109 109),Z1201,Z1201⟩,⟨(R (R Z2157 u46 46) u58 58),Z7278,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3596⟩,⟨⟨(R u71 Z368 71),(R Z4919 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1409,(R Z5702 u120 120),Z1409,Z1409⟩,⟨(R (R Z2584 u52 52) u58 58),Z7584,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3840⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z5125 u84 84),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u65 Z1704 65),Z6750,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2825,(R Z4242 u120 120)⟩,⟨⟨Z1032,Z5329,Z1032,Z1032⟩,⟨(R u116 Z1863 116),Z6865,(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z3319,(R (R Z4739 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5413,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6924,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3385⟩,⟨⟨Z247,(R (R Z4843 u12 12) u76 76),Z247,Z247⟩,⟨(R u121 Z1279 121),Z5575,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2267 u12 12) u48 48),Z7412,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,Z3696⟩,⟨⟨(R u74 Z486 74),(R (R Z5021 u107 107) u109 109),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1490,Z5781,Z1490,Z1490⟩,⟨(R u116 Z2644 116),Z7647,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨Z879,(R (R (R Z5169 u84 84) u109 109) u120 120),Z879,Z879⟩,⟨Z1760,Z6795,Z1760,Z1760⟩,(R u121 Z2951 121),(R Z4412 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4785 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1127 u94 94),(R Z5451 u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1974,Z6983,Z1974,Z1974⟩,Z3489⟩,⟨⟨Z298,(R (R Z4864 u12 12) u76 76),Z298,Z298⟩,⟨Z1349,Z5615,Z1349,Z1349⟩,⟨(R u126 Z2394 126),Z7497,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3741⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z5074 u84 84),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u127 Z1592 127),(R (R Z5832 u109 109) u120 120),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z7742,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩,(R (R Z4032 u12 12) u76 76)⟩,⟨⟨(R Z916 u84 84),Z5220,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6814,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u57 Z3021 57),Z4500⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4803 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1167 71),(R Z5500 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u112 Z2074 112),Z7217,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3569⟩,⟨⟨(R u7 Z340 7),(R (R Z4892 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1391,(R Z5669 u120 120),Z1391,Z1391⟩,⟨(R u121 Z2538 121),Z7541,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3805⟩,⟨⟨(R u7 Z716 7),(R (R Z5107 u84 84) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,Z6602,Z1659,Z1659⟩,⟨(R Z2766 u125 125),Z7802,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4136 u84 84)⟩,⟨⟨Z972,(R (R Z5277 u107 107) u109 109),Z972,Z972⟩,⟨Z1848,Z6843,Z1848,Z1848⟩,(R Z3120 u128 128),(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4823 u12 12) u76 76) u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1229 u84 84),Z5540,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u74 Z2166 74),Z7316,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3633⟩,⟨⟨(R u1 Z398 1),Z4939,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1424,(R (R Z5722 u107 107) u120 120),Z1424,Z1424⟩,⟨(R u116 Z2589 116),Z7591,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3859⟩,⟨⟨(R u1 Z825 1),(R (R Z5130 u84 84) u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1724,Z6756,Z1724,Z1724⟩,(R u127 Z2862 127),Z4262⟩,⟨⟨Z1056,Z5342,Z1056,Z1056⟩,⟨Z1873,Z6874,Z1873,Z1873⟩,Z3335,(R (R Z4747 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4770 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1103,(R Z5422 u107 107),Z1103,Z1103⟩,⟨Z1954,Z6942,Z1954,Z1954⟩,Z3422⟩,⟨⟨Z270,(R (R Z4847 u12 12) u76 76),Z270,Z270⟩,⟨Z1290,(R Z5584 u120 120),Z1290,Z1290⟩,⟨Z2282,Z7449,Z2282,Z2282⟩,Z3712⟩,⟨⟨(R (R u74 Z490 74) u76 76),Z5052,(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5791 u107 107) u109 109),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u116 Z2649 116),Z7663,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z4000 u12 12) u76 76)⟩,⟨⟨Z895,(R (R Z5187 u84 84) u120 120),Z895,Z895⟩,⟨Z1764,Z6799,Z1764,Z1764⟩,(R u121 Z2956 121),Z4430⟩⟩,⟨⟨⟨Z35,(R (R Z4789 u12 12) u76 76),Z35,Z35⟩,⟨(R u7 Z1135 7),Z5462,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),Z6997,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3509⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1367,(R Z5628 u109 109),Z1367,Z1367⟩,⟨(R u112 (R u111 Z2485 111) 112),Z7503,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,Z3776⟩,⟨⟨Z652,(R (R Z5079 u84 84) u107 107),Z652,Z652⟩,⟨Z1606,Z5858,Z1606,Z1606⟩,⟨Z2719,Z7750,Z2719,Z2719⟩,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨Z940,(R Z5239 u109 109),Z940,Z940⟩,⟨Z1822,Z6821,Z1822,Z1822⟩,(R u57 Z3034 57),(R Z4524 u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4808 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1174 71),(R Z5506 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),Z7244,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3579⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4898 u12 12) u76 76) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1395,(R Z5676 u107 107),Z1395,Z1395⟩,⟨(R u121 Z2547 121),Z7557,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3823⟩,⟨⟨(R Z779 u12 12),(R Z5113 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1689 65),Z6717,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2771 u125 125),Z7819,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4178 u84 84) u120 120)⟩,⟨⟨Z978,(R Z5300 u120 120),Z978,Z978⟩,⟨Z1855,Z6849,Z1855,Z1855⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z4710 u120 120)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4828 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5546,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u74 Z2180 74),Z7326,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3647⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4957 u107 107),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1443 u76 76),(R Z5740 u120 120),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u116 Z2599 116),Z7605,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3864⟩,⟨⟨(R u65 Z845 65),(R (R Z5139 u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1734,Z6765,Z1734,Z1734⟩,(R (R Z2874 u103 103) u120 120),(R Z4302 u120 120)⟩,⟨⟨Z1064,(R Z5349 u120 120),Z1064,Z1064⟩,⟨Z1894,Z6903,Z1894,Z1894⟩,Z3352,(R (R (R Z4752 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4774 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1109,Z5431,Z1109,Z1109⟩,⟨Z1962,Z6955,Z1962,Z1962⟩,Z3441⟩,⟨⟨Z289,(R (R Z4854 u12 12) u76 76),Z289,Z289⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),(R Z5595 u120 120),(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z7469,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3725⟩,⟨⟨(R Z515 u12 12),(R Z5062 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1564,(R (R Z5804 u107 107) u120 120),Z1564,Z1564⟩,⟨Z2657,Z7705,Z2657,Z2657⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨Z908,Z5194,Z908,Z908⟩,⟨Z1787,Z6805,Z1787,Z1787⟩,(R u121 Z2963 121),(R Z4460 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4794 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1143 7),(R (R Z5473 u107 107) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z7012,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3530⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1372,Z5645,Z1372,Z1372⟩,⟨(R u112 Z2493 112),Z7514,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3783⟩,⟨⟨(R u74 Z679 74),(R Z5096 u84 84),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1638,(R Z5866 u120 120),Z1638,Z1638⟩,⟨(R (R Z2743 u54 54) u61 61),Z7762,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4080⟩,⟨⟨Z958,(R Z5249 u107 107),Z958,Z958⟩,⟨Z1829,Z6831,Z1829,Z1829⟩,(R u127 (R u121 Z3055 121) 127),(R Z4580 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4813 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1193,(R Z5523 u107 107),Z1193,Z1193⟩,⟨(R u121 Z2117 121),Z7267,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3591⟩,⟨⟨(R u71 Z364 71),(R Z4905 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1401,(R (R Z5684 u109 109) u120 120),Z1401,Z1401⟩,⟨Z2556,Z7578,Z2556,Z2556⟩,Z3833⟩,⟨⟨Z798,(R (R Z5119 u84 84) u109 109),Z798,Z798⟩,⟨(R u65 Z1698 65),Z6724,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2815 126),Z4202⟩,⟨⟨Z987,Z5314,Z987,Z987⟩,⟨Z1859,Z6858,Z1859,Z1859⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R (R Z4733 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4833 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5551 u107 107) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u47 47),Z7346,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3665⟩,⟨⟨(R u65 Z430 65),Z4992,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,Z5748,Z1461,Z1461⟩,⟨Z2632,Z7614,Z2632,Z2632⟩,Z3881⟩,⟨⟨(R u65 Z853 65),(R Z5146 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,Z6780,Z1743,Z1743⟩,(R u57 Z2939 57),Z4308⟩,⟨⟨Z1073,(R Z5370 u120 120),Z1073,Z1073⟩,⟨(R Z1922 u109 109),Z6911,(R Z1922 u109 109),(R Z1922 u109 109)⟩,Z3359,(R (R (R Z4756 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1079,(R (R Z5394 u109 109) u120 120),Z1079,Z1079⟩,⟨Z1931,Z6920,Z1931,Z1931⟩,Z3380⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4839 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1274 121),Z5572,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2256,Z7384,Z2256,Z2256⟩,Z3689⟩,⟨⟨(R u74 Z483 74),(R Z5013 u109 109),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1484,(R Z5766 u109 109),Z1484,Z1484⟩,⟨(R u116 Z2640 116),Z7636,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨Z871,(R (R Z5154 u84 84) u120 120),Z871,Z871⟩,⟨Z1754,Z6789,Z1754,Z1754⟩,(R u57 Z2947 57),Z4362⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4781 u12 12) u76 76) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1123 u94 94),Z5444,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1971,Z6972,Z1971,Z1971⟩,Z3471⟩,⟨⟨Z295,(R (R (R Z4860 u12 12) u76 76) u109 109),Z295,Z295⟩,⟨(R u74 Z1328 74),Z5612,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7492,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3737⟩,⟨⟨Z609,(R (R Z5070 u84 84) u120 120),Z609,Z609⟩,⟨(R u127 Z1586 127),(R (R Z5825 u109 109) u120 120),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u116 Z2706 116),Z7723,(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨(R Z913 u84 84),(R Z5205 u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1814 u103 103),Z6811,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4480 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4800 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1161 71),(R Z5486 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2055 u48 48),Z7203,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3564⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4881 u12 12) u76 76) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1388,(R Z5660 u120 120),Z1388,Z1388⟩,⟨(R u57 Z2512 57),Z7527,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3792⟩,⟨⟨(R u7 Z707 7),(R Z5104 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6014,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2758,Z7797,Z2758,Z2758⟩,(R Z4124 u84 84)⟩,⟨⟨(R Z968 u84 84),Z5266,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1845,Z6840,Z1845,Z1845⟩,(R u116 Z3105 116),(R (R Z4638 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4818 u12 12) u76 76) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1203,Z5537,Z1203,Z1203⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z7307,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,Z3613⟩,⟨⟨(R u71 Z369 71),Z4921,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1412,Z5703,Z1412,Z1412⟩,⟨(R (R Z2585 u54 54) u58 58),Z7588,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3841⟩,⟨⟨Z811,(R Z5127 u84 84),Z811,Z811⟩,⟨Z1706,Z6751,Z1706,Z1706⟩,Z2826,(R Z4244 u120 120)⟩,⟨⟨Z1046,(R Z5332 u109 109),Z1046,Z1046⟩,⟨(R u116 Z1864 116),Z6868,(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z3321,(R (R Z4740 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5415 u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6926,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3386⟩,⟨⟨Z267,(R (R Z4844 u12 12) u76 76),Z267,Z267⟩,⟨(R u121 Z1280 121),Z5577,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2268 u12 12) u48 48),Z7413,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,Z3707⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R (R Z5026 u107 107) u120 120),(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5783 u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u116 Z2645 116),Z7648,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R (R Z3992 u12 12) u76 76)⟩,⟨⟨Z882,(R (R Z5170 u84 84) u109 109),Z882,Z882⟩,⟨Z1761,Z6796,Z1761,Z1761⟩,(R u121 Z2952 121),Z4416⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4786 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1128 u94 94),Z5454,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1975,Z6988,Z1975,Z1975⟩,Z3498⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4865 u12 12) u76 76) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1358,(R (R Z5617 u107 107) u109 109),Z1358,Z1358⟩,⟨(R u112 (R u111 Z2481 111) 112),Z7500,(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,Z3756⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z5075 u84 84),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u127 Z1594 127),(R Z5833 u109 109),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7743,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R (R Z4034 u12 12) u76 76)⟩,⟨⟨Z917,(R Z5232 u120 120),Z917,Z917⟩,⟨Z1818,Z6817,Z1818,Z1818⟩,(R u57 Z3022 57),(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1169 71),Z5501,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2079 u103 103) u120 120),Z7227,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3570⟩,⟨⟨(R u7 Z341 7),(R (R Z4894 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1392,Z5670,Z1392,Z1392⟩,⟨(R u121 Z2541 121),Z7547,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3806⟩,⟨⟨(R u7 Z719 7),(R Z5109 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),Z6614,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2767 u125 125),Z7804,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4148 u84 84)⟩,⟨⟨Z973,(R (R Z5282 u107 107) u120 120),Z973,Z973⟩,⟨(R u116 Z1850 116),Z6844,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u126 Z3204 126),Z4688⟩⟩,⟨⟨⟨Z164,(R (R Z4824 u12 12) u76 76),Z164,Z164⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5542 u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u74 Z2169 74),Z7320,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3635⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4946,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1427,(R Z5723 u107 107),Z1427,Z1427⟩,⟨(R u116 Z2590 116),Z7592,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3860⟩,⟨⟨(R u1 Z827 1),(R Z5132 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1725,Z6757,Z1725,Z1725⟩,Z2864,Z4266⟩,⟨⟨Z1058,(R Z5344 u109 109),Z1058,Z1058⟩,⟨Z1876,Z6880,Z1876,Z1876⟩,Z3339,(R (R (R Z4748 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4771 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1105,Z5426,Z1105,Z1105⟩,⟨Z1955,Z6950,Z1955,Z1955⟩,Z3425⟩,⟨⟨Z285,(R (R Z4849 u12 12) u76 76),Z285,Z285⟩,⟨(R (R Z1310 u30 30) u58 58),Z5588,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u112 Z2285 112),Z7461,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3713⟩,⟨⟨(R u74 Z491 74),(R Z5054 u120 120),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1499 u125 125),(R (R Z5792 u107 107) u109 109),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2651,Z7689,Z2651,Z2651⟩,(R (R Z4002 u12 12) u76 76)⟩,⟨⟨Z897,(R Z5188 u84 84),Z897,Z897⟩,⟨Z1765,Z6800,Z1765,Z1765⟩,(R u121 Z2957 121),(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4790 u12 12) u76 76) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1137 7),Z5467,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),Z7005,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3512⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1368,(R Z5630 u109 109),Z1368,Z1368⟩,⟨(R u112 (R u111 Z2487 111) 112),Z7508,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,Z3778⟩,⟨⟨Z654,(R (R Z5080 u84 84) u109 109),Z654,Z654⟩,⟨Z1614,(R Z5860 u120 120),Z1614,Z1614⟩,⟨Z2735,Z7754,Z2735,Z2735⟩,(R (R Z4044 u12 12) u76 76)⟩,⟨⟨Z943,Z5243,Z943,Z943⟩,⟨Z1823,Z6824,Z1823,Z1823⟩,(R u127 (R u121 Z3045 121) 127),(R Z4544 u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z4809 u12 12) u76 76),Z88,Z88⟩,⟨(R u71 Z1175 71),Z5511,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),Z7253,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3581⟩,⟨⟨(R u71 Z361 71),(R (R Z4899 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1396,(R (R Z5677 u107 107) u120 120),Z1396,Z1396⟩,⟨(R u121 Z2548 121),Z7563,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3828⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5115 u84 84),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u65 Z1692 65),Z6719,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2803 126),Z7823,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4180 u84 84) u120 120)⟩,⟨⟨Z981,(R Z5307 u120 120),Z981,Z981⟩,⟨(R u116 Z1856 116),Z6852,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u127 (R u111 Z3254 111) 127),(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4829 u12 12) u76 76) u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1235,Z5547,Z1235,Z1235⟩,⟨Z2183,Z7328,Z2183,Z2183⟩,Z3651⟩,⟨⟨(R u65 Z424 65),Z4964,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5741,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u116 Z2602 116),Z7607,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3866⟩,⟨⟨(R u65 Z847 65),(R Z5142 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1735,Z6766,Z1735,Z1735⟩,(R u64 Z2886 64),(R Z4303 u120 120)⟩,⟨⟨Z1067,Z5350,Z1067,Z1067⟩,⟨Z1903,Z6905,Z1903,Z1903⟩,Z3353,(R (R (R Z4753 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4775 u12 12) u76 76) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,Z5433,Z1114,Z1114⟩,⟨Z1963,Z6961,Z1963,Z1963⟩,Z3445⟩,⟨⟨Z290,(R (R Z4855 u12 12) u76 76),Z290,Z290⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),(R Z5605 u120 120),(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z7470,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3727⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5063 u84 84),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1580,(R (R Z5808 u107 107) u120 120),Z1580,Z1580⟩,⟨Z2665,Z7707,Z2665,Z2665⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨Z909,Z5195,Z909,Z909⟩,⟨Z1788,Z6806,Z1788,Z1788⟩,(R (R u121 Z2964 121) u125 125),Z4462⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4795 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1146 7),(R Z5476 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,Z7018,Z2030,Z2030⟩,Z3531⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R Z4877 u12 12) u76 76) u109 109),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨Z1373,(R Z5647 u120 120),Z1373,Z1373⟩,⟨(R u112 Z2498 112),Z7515,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3784⟩,⟨⟨(R u74 Z683 74),(R (R Z5099 u84 84) u120 120),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1640,(R Z5869 u120 120),Z1640,Z1640⟩,⟨(R (R Z2744 u54 54) u61 61),Z7765,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4092 u109 109)⟩,⟨⟨Z961,(R Z5250 u109 109),Z961,Z961⟩,⟨Z1831,Z6832,Z1831,Z1831⟩,(R u127 (R u121 Z3057 121) 127),Z4584⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4814 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1195,(R Z5524 u109 109),Z1195,Z1195⟩,⟨(R u121 Z2119 121),Z7268,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3593⟩,⟨⟨(R u71 Z365 71),(R Z4908 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1403,(R Z5685 u109 109),Z1403,Z1403⟩,⟨Z2560,Z7580,Z2560,Z2560⟩,Z3835⟩,⟨⟨(R u112 Z799 112),(R Z5121 u84 84),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u65 Z1700 65),Z6725,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2816 126),Z4204⟩,⟨⟨(R Z992 u52 52),(R Z5318 u107 107),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u116 Z1860 116),Z6859,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u64 (R u62 Z3275 62) 64),(R (R Z4735 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4834 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1265 121),(R Z5553 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2242,Z7354,Z2242,Z2242⟩,Z3671⟩,⟨⟨(R u65 Z431 65),(R Z4999 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1464,(R Z5750 u120 120),Z1464,Z1464⟩,⟨(R Z2634 u52 52),Z7617,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),(R (R Z5148 u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,Z6782,Z1746,Z1746⟩,(R u57 Z2940 57),Z4318⟩,⟨⟨Z1074,Z5371,Z1074,Z1074⟩,⟨(R (R Z1923 u103 103) u109 109),Z6912,(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,Z3372,(R (R (R Z4757 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1082,(R Z5405 u120 120),Z1082,Z1082⟩,⟨Z1937,Z6921,Z1937,Z1937⟩,Z3382⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1276 121),Z5573,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2263 u48 48),Z7398,(R Z2263 u48 48),(R Z2263 u48 48)⟩,Z3690⟩,⟨⟨(R u74 Z484 74),(R Z5018 u120 120),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1485,(R Z5776 u120 120),Z1485,Z1485⟩,⟨(R u116 Z2642 116),Z7639,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨Z875,(R (R (R Z5157 u84 84) u107 107) u109 109),Z875,Z875⟩,⟨Z1755,Z6793,Z1755,Z1755⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4364⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4782 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1124 u94 94),(R Z5445 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1972,Z6976,Z1972,Z1972⟩,Z3472⟩,⟨⟨Z296,(R (R Z4862 u12 12) u76 76),Z296,Z296⟩,⟨(R Z1336 u94 94),Z5613,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 Z2391 126),Z7494,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3738⟩,⟨⟨Z620,(R Z5071 u84 84),Z620,Z620⟩,⟨(R u127 Z1588 127),(R Z5826 u109 109),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R u116 Z2713 116) u120 120),Z7737,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩,(R (R Z4028 u12 12) u76 76)⟩,⟨⟨(R Z914 u84 84),(R Z5214 u109 109),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1815 u107 107),Z6812,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3018,(R Z4482 u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4801 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1163 71),(R Z5496 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u112 Z2067 112),Z7204,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3566⟩,⟨⟨(R u7 Z338 7),(R (R Z4890 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1389,Z5661,Z1389,Z1389⟩,⟨(R u57 Z2518 57),Z7530,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3801⟩,⟨⟨(R u7 Z710 7),(R Z5105 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1657 u128 128),Z6370,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2761,Z7798,Z2761,Z2761⟩,(R Z4126 u84 84)⟩,⟨⟨Z969,(R Z5274 u120 120),Z969,Z969⟩,⟨Z1846,Z6841,Z1846,Z1846⟩,(R u116 Z3106 116),(R (R Z4640 u109 109) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z4820 u12 12) u76 76),Z141,Z141⟩,⟨Z1210,Z5538,Z1210,Z1210⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z7308,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,Z3620⟩,⟨⟨(R u71 Z370 71),Z4931,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1420 u12 12),(R Z5714 u120 120),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7589,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3854⟩,⟨⟨(R u1 Z814 1),(R Z5128 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z6753,Z1712,Z1712⟩,Z2831,Z4248⟩,⟨⟨Z1051,(R Z5337 u120 120),Z1051,Z1051⟩,⟨Z1866,Z6869,Z1866,Z1866⟩,Z3326,(R (R Z4741 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4768 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5420,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1951,Z6932,Z1951,Z1951⟩,Z3388⟩,⟨⟨Z268,(R (R Z4845 u12 12) u76 76),Z268,Z268⟩,⟨Z1282,(R Z5581 u120 120),Z1282,Z1282⟩,⟨(R u112 Z2279 112),Z7418,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3708⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z5044 u120 120),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5784,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u116 Z2646 116),Z7660,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨Z883,(R (R Z5180 u84 84) u120 120),Z883,Z883⟩,⟨Z1762,Z6797,Z1762,Z1762⟩,(R u121 Z2953 121),Z4422⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4787 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,Z5458,Z1129,Z1129⟩,⟨Z1976,Z6993,Z1976,Z1976⟩,Z3500⟩,⟨⟨(R u7 Z315 7),(R (R Z4866 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1363,(R (R Z5622 u107 107) u120 120),Z1363,Z1363⟩,⟨(R u112 (R u111 Z2482 111) 112),Z7501,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,Z3763⟩,⟨⟨(R Z650 u109 109),(R Z5076 u84 84),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u127 Z1597 127),(R (R Z5835 u109 109) u120 120),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z7744,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩,(R (R (R Z4038 u12 12) u76 76) u120 120)⟩,⟨⟨Z926,Z5235,Z926,Z926⟩,⟨Z1819,Z6818,Z1819,Z1819⟩,(R u57 Z3032 57),(R Z4504 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R (R Z4805 u12 12) u76 76) u109 109),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u71 Z1171 71),(R Z5503 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z7240,Z2083,Z2083⟩,Z3572⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4895 u12 12) u76 76) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1393,(R Z5674 u107 107),Z1393,Z1393⟩,⟨(R u121 Z2542 121),Z7548,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3808⟩,⟨⟨(R u7 Z722 7),(R Z5110 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),Z6638,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2769 u125 125),Z7808,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R (R Z4160 u84 84) u109 109)⟩,⟨⟨Z975,(R (R Z5289 u109 109) u120 120),Z975,Z975⟩,⟨(R u116 Z1852 116),Z6847,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u126 Z3205 126),(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4826 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5543 u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u74 Z2171 74),Z7322,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3642⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4949 u120 120),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1433,(R (R Z5729 u109 109) u120 120),Z1433,Z1433⟩,⟨Z2593,Z7593,Z2593,Z2593⟩,Z3861⟩,⟨⟨(R u65 Z840 65),(R Z5134 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1726,Z6759,Z1726,Z1726⟩,(R u127 Z2866 127),Z4300⟩,⟨⟨Z1060,Z5347,Z1060,Z1060⟩,⟨Z1879,Z6901,Z1879,Z1879⟩,Z3341,(R (R Z4749 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4772 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1106,(R Z5428 u120 120),Z1106,Z1106⟩,⟨Z1956,Z6951,Z1956,Z1956⟩,Z3427⟩,⟨⟨Z287,(R (R (R Z4850 u12 12) u76 76) u107 107),Z287,Z287⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),(R Z5589 u107 107),(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨(R (R Z2292 u76 76) u107 107),Z7463,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3715⟩,⟨⟨(R (R u74 Z492 74) u76 76),(R Z5058 u84 84),(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨Z1553,(R (R (R Z5793 u107 107) u109 109) u120 120),Z1553,Z1553⟩,⟨Z2652,Z7690,Z2652,Z2652⟩,(R (R Z4004 u12 12) u76 76)⟩,⟨⟨Z899,(R (R Z5190 u84 84) u120 120),Z899,Z899⟩,⟨Z1770,Z6801,Z1770,Z1770⟩,(R u121 Z2961 121),(R Z4438 u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4791 u12 12) u76 76) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1139 7),(R Z5470 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),Z7009,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3515⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4872 u12 12) u76 76) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1369,(R Z5640 u120 120),Z1369,Z1369⟩,⟨(R u112 (R u111 Z2489 111) 112),Z7512,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,Z3780⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5085 u84 84) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1623,(R Z5863 u120 120),Z1623,Z1623⟩,⟨(R (R Z2740 u54 54) u61 61),Z7755,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4052 u84 84)⟩,⟨⟨Z954,(R Z5244 u120 120),Z954,Z954⟩,⟨Z1825,Z6825,Z1825,Z1825⟩,(R u121 Z3046 121),Z4548⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4810 u12 12) u76 76) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1177,Z5519,Z1177,Z1177⟩,⟨(R u57 Z2097 57),Z7265,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3585⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4901 u12 12) u76 76) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1398,(R Z5678 u107 107),Z1398,Z1398⟩,⟨(R u121 Z2550 121),Z7568,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3829⟩,⟨⟨(R Z782 u48 48),(R Z5117 u84 84),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u65 Z1694 65),Z6720,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2806 126),Z7829,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4184 u84 84)⟩,⟨⟨Z982,Z5308,Z982,Z982⟩,⟨Z1857,Z6856,Z1857,Z1857⟩,(R u127 (R u111 Z3256 111) 127),Z4716⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4830 u12 12) u76 76) u109 109),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u57 Z1239 57),(R Z5548 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z7332,Z2198,Z2198⟩,Z3653⟩,⟨⟨(R u65 Z427 65),Z4977,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5744 u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2611,Z7608,Z2611,Z2611⟩,Z3868⟩,⟨⟨(R u65 Z849 65),(R Z5143 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1740,Z6774,Z1740,Z1740⟩,Z2888,(R Z4304 u120 120)⟩,⟨⟨Z1070,(R Z5354 u107 107),Z1070,Z1070⟩,⟨(R (R Z1919 u103 103) u109 109),Z6906,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,Z3355,(R (R (R Z4754 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4778 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1115,(R Z5435 u109 109),Z1115,Z1115⟩,⟨Z1966,Z6963,Z1966,Z1966⟩,Z3454⟩,⟨⟨Z292,(R (R (R Z4856 u12 12) u76 76) u120 120),Z292,Z292⟩,⟨Z1316,Z5606,Z1316,Z1316⟩,⟨(R (R Z2320 u46 46) u61 61),Z7489,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3729⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z5065 u84 84) u109 109),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1581,(R Z5809 u107 107),Z1581,Z1581⟩,⟨(R u116 Z2694 116),Z7708,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R (R Z4014 u12 12) u76 76) u107 107)⟩,⟨⟨Z910,Z5197,Z910,Z910⟩,⟨Z1789,Z6807,Z1789,Z1789⟩,(R u126 (R u121 Z2992 121) 126),Z4464⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4796 u12 12) u76 76) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1148 7),(R (R Z5478 u107 107) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2042,Z7027,Z2042,Z2042⟩,Z3534⟩,⟨⟨Z334,(R (R (R Z4878 u12 12) u76 76) u109 109),Z334,Z334⟩,⟨Z1375,Z5648,Z1375,Z1375⟩,⟨(R (R u112 Z2506 112) u128 128),Z7516,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,Z3786⟩,⟨⟨(R u74 Z685 74),(R Z5100 u84 84),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1649,Z5998,Z1649,Z1649⟩,⟨Z2748,Z7769,Z2748,Z2748⟩,(R Z4112 u120 120)⟩,⟨⟨(R Z964 u84 84),(R Z5255 u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1833,Z6833,Z1833,Z1833⟩,(R u121 Z3059 121),(R (R Z4610 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4815 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1197,Z5526,Z1197,Z1197⟩,⟨(R (R Z2131 u107 107) u109 109),Z7273,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3594⟩,⟨⟨(R u71 Z366 71),(R Z4915 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1405,(R Z5695 u120 120),Z1405,Z1405⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7581,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3837⟩,⟨⟨(R u112 Z800 112),(R Z5123 u84 84),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u65 Z1701 65),Z6726,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2818 126),Z4206⟩,⟨⟨(R Z996 u52 52),(R Z5324 u120 120),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u116 Z1861 116),Z6862,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u64 (R u62 Z3277 62) 64),(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4835 u12 12) u76 76) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1268 121),(R Z5555 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2244,Z7358,Z2244,Z2244⟩,Z3674⟩,⟨⟨(R u74 Z472 74),(R Z5009 u120 120),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5758 u107 107) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2635 u52 52),Z7623,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨(R u65 Z856 65),(R (R Z5149 u84 84) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1749,Z6785,Z1749,Z1749⟩,(R u57 Z2941 57),Z4322⟩,⟨⟨Z1075,(R Z5379 u120 120),Z1075,Z1075⟩,⟨Z1924,Z6913,Z1924,Z1924⟩,Z3373,(R (R (R Z4758 u12 12) u76 76) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25728 ok25728)
